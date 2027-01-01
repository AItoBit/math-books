import Math3.A1

/-!
# Linear algebra — formal edition

Coordinates give us a way to calculate, while linear maps explain what survives a change of basis. Begin with vectors, then use elimination to connect systems of equations to rank and dimension. The later chapters return to the same maps through orthogonality and approximation.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A1 Chapter 1: Vectors

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch01Vectors.lean) · 24 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 1 of A1 Linear Algebra. A vector with `n` entries is a function
`Fin n → ℝ` (`Math3.A1.Vec n`). The dot product is `dotProduct` of Mathlib, written `u ⬝ᵥ v`,
and the cross product is `crossProduct` of Mathlib, written `u ⨯₃ v`.

Mathlib puts the sup norm on `Fin n → ℝ`, which is not the length of the book. So the book has
its own `Math3.A1.length v := √(v ⬝ᵥ v)`, and `length_eq_norm` proves that it is the norm of the
same vector in `EuclideanSpace ℝ (Fin n)`. The proofs of Cauchy-Schwarz, of the triangle
inequality and of the angle go through that bridge to the theorems of Mathlib on inner product
spaces.

```text
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Math3.Core

 

namespace Math3.A1

open Matrix

 

@[book "def:vector"]
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

 
@[book "def:sum-and-multiple"]
def vecAdd (u v : Vec n) : Vec n :=
  fun i => u i + v i

 
@[book "def:sum-and-multiple"]
def vecSmul (c : ℝ) (v : Vec n) : Vec n :=
  fun i => c * v i

 
theorem vecAdd_eq (u v : Vec n) : vecAdd u v = u + v :=
  rfl

 
theorem vecSmul_eq (c : ℝ) (v : Vec n) : vecSmul c v = c • v :=
  rfl

 
theorem add_apply_and_smul_apply (u v : Vec n) (c : ℝ) (i : Fin n) :
    (u + v) i = u i + v i ∧ (c • v) i = c * v i :=
  ⟨rfl, rfl⟩

 
@[book "prop:vector-arithmetic"]
theorem vector_arithmetic (u v w : Vec n) (c d : ℝ) :
    u + v = v + u ∧ (u + v) + w = u + (v + w) ∧ v + 0 = v ∧ v + -v = 0 ∧
      (1 : ℝ) • v = v ∧ (c * d) • v = c • d • v ∧ c • (u + v) = c • u + c • v ∧
      (c + d) • v = c • v + d • v :=
  ⟨add_comm u v, add_assoc u v w, add_zero v, add_neg_cancel v, one_smul ℝ v, mul_smul c d v,
    smul_add c u v, add_smul c d v⟩

 

 

@[book "def:linear-combination"]
def linComb {k : ℕ} (c : Fin k → ℝ) (v : Fin k → Vec n) : Vec n :=
  ∑ i, c i • v i

 
@[book "def:span"]
def span {k : ℕ} (v : Fin k → Vec n) : Set (Vec n) :=
  {x | ∃ c : Fin k → ℝ, linComb c v = x}

 
theorem span_eq_submoduleSpan {k : ℕ} (v : Fin k → Vec n) :
    span v = (Submodule.span ℝ (Set.range v) : Set (Vec n)) := by
  ext x
  simp only [span, linComb, Set.mem_ofPred_eq, SetLike.mem_coe,
    Submodule.mem_span_range_iff_exists_fun]

 
@[book "prop:span-closed"]
theorem span_closed {k : ℕ} (v : Fin k → Vec n) :
    (0 : Vec n) ∈ span v ∧ (∀ i, v i ∈ span v) ∧
      (∀ x y, x ∈ span v → y ∈ span v → x + y ∈ span v) ∧
      (∀ (c : ℝ) x, x ∈ span v → c • x ∈ span v) := by
  simp only [span_eq_submoduleSpan, SetLike.mem_coe]
  exact ⟨Submodule.zero_mem _, fun i => Submodule.subset_span ⟨i, rfl⟩,
    fun _ _ => Submodule.add_mem _, fun c _ => Submodule.smul_mem _ c⟩

 

 
@[book "def:dot-product"]
def dot (u v : Vec n) : ℝ :=
  ∑ i, u i * v i

 
theorem dot_eq_dotProduct (u v : Vec n) : dot u v = u ⬝ᵥ v :=
  rfl

 
theorem dotProduct_eq_sum (u v : Vec n) : u ⬝ᵥ v = ∑ i, u i * v i :=
  rfl

 
theorem dot_self_nonneg (v : Vec n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

 
@[book "prop:dot-product-rules"]
theorem dot_rules (u v w : Vec n) (c : ℝ) :
    u ⬝ᵥ v = v ⬝ᵥ u ∧ (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w ∧ (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) ∧
      0 ≤ v ⬝ᵥ v ∧ (v ⬝ᵥ v = 0 ↔ v = 0) :=
  ⟨dotProduct_comm u v, add_dotProduct u v w, by rw [smul_dotProduct, smul_eq_mul],
    dot_self_nonneg v, dotProduct_self_eq_zero⟩

 
@[book "def:length"]
noncomputable def length (v : Vec n) : ℝ :=
  √(v ⬝ᵥ v)

theorem length_nonneg (v : Vec n) : 0 ≤ length v :=
  Real.sqrt_nonneg _

theorem length_sq (v : Vec n) : length v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dot_self_nonneg v)

 
abbrev toEuclidean (v : Vec n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 v

theorem toEuclidean_add (u v : Vec n) : toEuclidean (u + v) = toEuclidean u + toEuclidean v :=
  rfl

theorem toEuclidean_smul (c : ℝ) (v : Vec n) : toEuclidean (c • v) = c • toEuclidean v :=
  rfl

theorem toEuclidean_injective : Function.Injective (toEuclidean (n := n)) :=
  WithLp.toLp_injective 2

 
theorem inner_toEuclidean (u v : Vec n) : inner ℝ (toEuclidean u) (toEuclidean v) = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

 
theorem length_eq_norm (v : Vec n) : length v = ‖toEuclidean v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_toEuclidean, length]

 
@[book "prop:length-rules"]
theorem length_rules (v : Vec n) (c : ℝ) :
    length (c • v) = |c| * length v ∧ (length v = 0 ↔ v = 0) := by
  refine ⟨?_, ?_⟩
  · rw [length_eq_norm, length_eq_norm, toEuclidean_smul, norm_smul, Real.norm_eq_abs]
  · rw [length, Real.sqrt_eq_zero (dot_self_nonneg v), dotProduct_self_eq_zero]

 
@[book "def:orthogonal"]
def Orthogonal (u v : Vec n) : Prop :=
  u ⬝ᵥ v = 0

 
@[book "prop:pythagoras"]
theorem pythagoras {u v : Vec n} (h : Orthogonal u v) :
    length (u + v) ^ 2 = length u ^ 2 + length v ^ 2 := by
  rw [length_sq, length_sq, length_sq, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm v u, show u ⬝ᵥ v = 0 from h]
  ring

 

 

@[book "thm:cauchy-schwarz"]
theorem cauchy_schwarz (u v : Vec n) :
    |u ⬝ᵥ v| ≤ length u * length v ∧
      (|u ⬝ᵥ v| = length u * length v ↔ (∃ r : ℝ, u = r • v) ∨ ∃ r : ℝ, v = r • u) := by
  refine ⟨?_, ?_⟩
  · rw [length_eq_norm, length_eq_norm, ← inner_toEuclidean]
    exact abs_real_inner_le_norm _ _
  rcases eq_or_ne u 0 with rfl | hu
  · exact iff_of_true (by simp [length]) (Or.inl ⟨0, by simp⟩)
  rcases eq_or_ne v 0 with rfl | hv
  · exact iff_of_true (by simp [length]) (Or.inr ⟨0, by simp⟩)
  have h := norm_inner_eq_norm_iff (𝕜 := ℝ) (x := toEuclidean u) (y := toEuclidean v)
    (fun h => hu (toEuclidean_injective h)) (fun h => hv (toEuclidean_injective h))
  rw [Real.norm_eq_abs, inner_toEuclidean, ← length_eq_norm, ← length_eq_norm] at h
  have e : ∀ r : ℝ, toEuclidean v = r • toEuclidean u ↔ v = r • u := fun r => by
    rw [← toEuclidean_smul]
    exact toEuclidean_injective.eq_iff
  simp only [e] at h
  rw [h]
  constructor
  · rintro ⟨r, -, hr⟩
    exact Or.inr ⟨r, hr⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · have hr0 : r ≠ 0 := by
        rintro rfl
        exact hu (by simpa using hr)
      refine ⟨r⁻¹, inv_ne_zero hr0, ?_⟩
      rw [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    · have hr0 : r ≠ 0 := by
        rintro rfl
        exact hv (by simpa using hr)
      exact ⟨r, hr0, hr⟩

 

@[book "def:angle"]
noncomputable def angle (u v : Vec n) : ℝ :=
  Real.arccos (u ⬝ᵥ v / (length u * length v))

 
theorem angle_eq_innerProductGeometry_angle (u v : Vec n) :
    angle u v = InnerProductGeometry.angle (toEuclidean u) (toEuclidean v) := by
  rw [angle, InnerProductGeometry.angle, inner_toEuclidean, length_eq_norm, length_eq_norm]

theorem cos_angle (u v : Vec n) : Real.cos (angle u v) = u ⬝ᵥ v / (length u * length v) := by
  rw [angle_eq_innerProductGeometry_angle, InnerProductGeometry.cos_angle, inner_toEuclidean,
    length_eq_norm, length_eq_norm]

theorem angle_nonneg (u v : Vec n) : 0 ≤ angle u v :=
  Real.arccos_nonneg _

theorem angle_le_pi (u v : Vec n) : angle u v ≤ Real.pi :=
  Real.arccos_le_pi _

 
@[book "thm:triangle-inequality"]
theorem triangle_inequality (u v : Vec n) : length (u + v) ≤ length u + length v := by
  rw [length_eq_norm, length_eq_norm, length_eq_norm, toEuclidean_add]
  exact norm_add_le _ _

 
@[book "prop:parallelogram-law"]
theorem parallelogram_law (u v : Vec n) :
    length (u + v) ^ 2 + length (u - v) ^ 2 = 2 * length u ^ 2 + 2 * length v ^ 2 := by
  simp only [length_sq, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm v u]
  ring

 

 

@[book "def:line"]
def line (p d : Vec n) : Set (Vec n) :=
  {x | ∃ t : ℝ, x = p + t • d}

 
@[book "def:plane"]
def plane (nv : Vec 3) (c : ℝ) : Set (Vec 3) :=
  {x | nv ⬝ᵥ x = c}

 

@[book "prop:point-plane-distance"]
theorem point_plane_distance {nv : Vec 3} (hn : nv ≠ 0) (c : ℝ) (q f : Vec 3)
    (hf : f = q - ((nv ⬝ᵥ q - c) / length nv ^ 2) • nv) :
    f ∈ plane nv c ∧ (∀ x ∈ plane nv c, length (q - f) ≤ length (q - x)) ∧
      length (q - f) = |nv ⬝ᵥ q - c| / length nv := by
  have hpos : 0 < nv ⬝ᵥ nv :=
    lt_of_le_of_ne (dot_self_nonneg nv) fun h => hn (dotProduct_self_eq_zero.mp h.symm)
  have hL : 0 < length nv := Real.sqrt_pos.mpr hpos
  have hqf : q - f = ((nv ⬝ᵥ q - c) / length nv ^ 2) • nv := by
    rw [hf, sub_sub_cancel]
  have hfc : nv ⬝ᵥ f = c := by
    rw [hf, dotProduct_sub, dotProduct_smul, smul_eq_mul, length_sq]
    field_simp
    ring
  refine ⟨hfc, fun x hx => ?_, ?_⟩
  · have hx' : nv ⬝ᵥ x = c := hx
    have horth : (q - f) ⬝ᵥ (f - x) = 0 := by
      rw [hqf, smul_dotProduct, dotProduct_sub, hfc, hx', sub_self, smul_zero]
    have hsplit : q - x = (q - f) + (f - x) := by abel
    apply Real.sqrt_le_sqrt
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm (f - x) (q - f), horth]
    linarith [dot_self_nonneg (f - x)]
  · rw [hqf, (length_rules nv _).1, abs_div, abs_of_pos (pow_pos hL 2)]
    field_simp

 

 

@[book "def:cross-product"]
def cross (u v : Vec 3) : Vec 3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

 
theorem cross_eq_crossProduct (u v : Vec 3) : cross u v = u ⨯₃ v :=
  (cross_apply u v).symm

 
theorem cross_def (u v : Vec 3) :
    u ⨯₃ v = ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] :=
  cross_apply u v

 

@[book "prop:cross-rules"]
theorem cross_rules (u v w : Vec 3) (c : ℝ) :
    v ⨯₃ u = -(u ⨯₃ v) ∧ u ⨯₃ u = 0 ∧ (u + v) ⨯₃ w = u ⨯₃ w + v ⨯₃ w ∧
      (c • u) ⨯₃ v = c • (u ⨯₃ v) :=
  ⟨(cross_anticomm u v).symm, cross_self u, by rw [map_add, LinearMap.add_apply],
    by rw [map_smul, LinearMap.smul_apply]⟩

 

@[book "prop:cross-orthogonal"]
theorem cross_orthogonal (u v : Vec 3) :
    (u ⨯₃ v) ⬝ᵥ u = 0 ∧ (u ⨯₃ v) ⬝ᵥ v = 0 ∧
      length (u ⨯₃ v) ^ 2 = length u ^ 2 * length v ^ 2 - (u ⬝ᵥ v) ^ 2 ∧
      length (u ⨯₃ v) = length u * length v * Real.sin (angle u v) := by
  refine ⟨by rw [dotProduct_comm, dot_self_cross], by rw [dotProduct_comm, dot_cross_self], ?_, ?_⟩
  · rw [length_sq, length_sq, length_sq, cross_dot_cross, dotProduct_comm v u]
    ring
  · have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm (toEuclidean u) (toEuclidean v)
    rw [← angle_eq_innerProductGeometry_angle, inner_toEuclidean, inner_toEuclidean,
      inner_toEuclidean, ← length_eq_norm, ← length_eq_norm] at h
    rw [mul_comm (length u * length v), h, length, cross_dot_cross, dotProduct_comm v u]

 

@[book "prop:triple-product"]
theorem triple_product (u v w : Vec 3) :
    u ⬝ᵥ v ⨯₃ w = u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 0 * v 2 * w 1
        - u 1 * v 0 * w 2 - u 2 * v 1 * w 0 ∧
      u ⬝ᵥ v ⨯₃ w = v ⬝ᵥ w ⨯₃ u ∧ u ⬝ᵥ v ⨯₃ w = w ⬝ᵥ u ⨯₃ v := by
  refine ⟨?_, triple_product_permutation u v w, ?_⟩
  · rw [cross_apply, vec3_dotProduct]
    norm_num
    ring
  · rw [triple_product_permutation, triple_product_permutation]

 
theorem triple_product_eq_det' (u v w : Vec 3) : u ⬝ᵥ v ⨯₃ w = Matrix.det ![u, v, w] :=
  triple_product_eq_det u v w

end Math3.A1
```
-/

/-!
## A1 Chapter 2: Systems of linear equations

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch02Systems.lean) · 24 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 2 of the volume A1. A system of `m`
equations in `n` unknowns over a field `K` is a matrix `A : Matrix (Fin m) (Fin n) K` and a
right side `b : Fin m → K`; its solutions are the vectors `x` with `A *ᵥ x = b`.

* `RowOp` is a row operation and `RowOp.apply` applies it. An operation gives a row-equivalent
  matrix, in the sense of Mathlib's `Matrix.RowEquivalent`.
* `rref` computes a reduced echelon form by Gauss-Jordan elimination. It is a function one can
  run with `#eval`. Its result satisfies Mathlib's `Matrix.IsReducedRowEchelon` and is
  row-equivalent to the input, and it is the only such matrix.
* `pivotRank` counts the pivots of `rref A`, and it agrees with Mathlib's `Matrix.rank`.
* The rest are the statements of the chapter on solution sets, and the operation counts of
  elimination.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Math3.Core

 

open Matrix Finset

namespace Math3.A1

variable {K : Type*} [Field K] {m n : ℕ}

 

 

@[book "def:linear-system"]
abbrev LinearSystem (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K × (Fin m → K)

 
def LinearSystem.IsSolution (S : LinearSystem K m n) (x : Fin n → K) : Prop :=
  S.1 *ᵥ x = S.2

 
@[book "def:homogeneous-system"]
def LinearSystem.IsHomogeneous (S : LinearSystem K m n) : Prop :=
  S.2 = 0

 
theorem LinearSystem.IsHomogeneous.isSolution_zero {S : LinearSystem K m n} (h : S.IsHomogeneous) :
    S.IsSolution 0 := by
  rw [LinearSystem.IsSolution, h, mulVec_zero]

 

 
@[book "prop:mulvec-linear"]
theorem mulVec_add_smul (A : Matrix (Fin m) (Fin n) K) (x y : Fin n → K) (c : K) :
    A *ᵥ (x + y) = A *ᵥ x + A *ᵥ y ∧ A *ᵥ (c • x) = c • A *ᵥ x :=
  ⟨mulVec_add A x y, mulVec_smul A c x⟩

 
@[book "prop:homogeneous-closed"]
theorem mulVec_add_smul_eq_zero {A : Matrix (Fin m) (Fin n) K} {x y : Fin n → K}
    (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0) (c : K) :
    A *ᵥ (x + y) = 0 ∧ A *ᵥ (c • x) = 0 := by
  rw [mulVec_add, mulVec_smul, hx, hy, add_zero, smul_zero]
  exact ⟨rfl, rfl⟩

 

 

@[book "def:row-operation"]
inductive RowOp (m : ℕ) (K : Type*) [Field K] where
   
  | swap (i j : Fin m)
   
  | scale (i : Fin m) (c : K) (hc : c ≠ 0)
   
  | addMul (i j : Fin m) (c : K) (hij : i ≠ j)

namespace RowOp

 
def toMatrix : RowOp m K → Matrix (Fin m) (Fin m) K
  | swap i j => Matrix.swap K i j
  | scale i c _ => Matrix.rowScale i c
  | addMul i j c _ => Matrix.transvection i j c

 
def toGL : RowOp m K → GL (Fin m) K
  | swap i j => GeneralLinearGroup.swap K i j
  | scale i c hc => GeneralLinearGroup.rowScale i (Units.mk0 c hc)
  | addMul i j c hij => GeneralLinearGroup.transvection i j hij c

theorem toMatrix_eq_toGL (e : RowOp m K) : e.toMatrix = (e.toGL : Matrix (Fin m) (Fin m) K) := by
  cases e <;> rfl

 
def apply (e : RowOp m K) (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  e.toMatrix * A

 
theorem rowEquivalent_apply (e : RowOp m K) (A : Matrix (Fin m) (Fin n) K) :
    A.RowEquivalent (e.apply A) :=
  ⟨e.toGL, by rw [apply, toMatrix_eq_toGL]; rfl⟩

end RowOp

 

@[book "def:row-equivalent"]
def RowEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop :=
  A.RowEquivalent B

 
theorem rowEquiv_iff (A B : Matrix (Fin m) (Fin n) K) : RowEquiv A B ↔ A.RowEquivalent B :=
  Iff.rfl

 
theorem RowOp.rowEquiv_apply (e : RowOp m K) (A : Matrix (Fin m) (Fin n) K) :
    RowEquiv A (e.apply A) :=
  RowOp.rowEquivalent_apply e A

 

 

@[book "def:echelon-form"]
def IsEchelon (A : Matrix (Fin m) (Fin n) K) : Prop :=
  A.IsRowEchelon

 
theorem isEchelon_iff (A : Matrix (Fin m) (Fin n) K) : IsEchelon A ↔ A.IsRowEchelon :=
  Iff.rfl

 

@[book "def:pivot"]
def IsPivot (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) : Prop :=
  A.IsLeadingEntry i j

 
theorem isPivot_iff (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    IsPivot A i j ↔ A.IsLeadingEntry i j :=
  Iff.rfl

 
def IsPivotColumn (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : Prop :=
  ∃ i, IsPivot A i j

 

@[book "def:reduced-echelon-form"]
def IsReducedEchelon (A : Matrix (Fin m) (Fin n) K) : Prop :=
  A.IsReducedRowEchelon

 
theorem isReducedEchelon_iff (A : Matrix (Fin m) (Fin n) K) :
    IsReducedEchelon A ↔ A.IsReducedRowEchelon :=
  Iff.rfl

 

@[book "def:free-variable"]
def IsFreeVariable (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : Prop :=
  ¬ IsPivotColumn A j

 

 
@[book "def:augmented-matrix"]
def augment (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) : Matrix (Fin m) (Fin (n + 1)) K :=
  Matrix.of fun i => Fin.snoc (α := fun _ => K) (A i) (b i)

theorem augment_mulVec (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (y : Fin (n + 1) → K) :
    augment A b *ᵥ y = A *ᵥ Fin.init y + y (Fin.last n) • b := by
  funext i
  simp only [mulVec, dotProduct, augment, of_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.init]
  ring

theorem augment_mulVec_snoc (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (x : Fin n → K) :
    augment A b *ᵥ Fin.snoc (α := fun _ => K) x (-1) = A *ᵥ x - b := by
  rw [augment_mulVec, Fin.init_snoc, Fin.snoc_last, neg_one_smul, sub_eq_add_neg]

 

@[book "thm:row-operations-preserve"]
theorem solutions_iff_of_rowEquivalent {A A' : Matrix (Fin m) (Fin n) K} {b b' : Fin m → K}
    (h : (augment A b).RowEquivalent (augment A' b')) (x : Fin n → K) :
    A *ᵥ x = b ↔ A' *ᵥ x = b' := by
  obtain ⟨g, hg⟩ := h
  have key : A' *ᵥ x - b' = (g : Matrix (Fin m) (Fin m) K) *ᵥ (A *ᵥ x - b) := by
    rw [← augment_mulVec_snoc, ← augment_mulVec_snoc, mulVec_mulVec, ← hg]
    rfl
  constructor
  · intro h0
    rw [← sub_eq_zero, key, sub_eq_zero.2 h0, mulVec_zero]
  · intro h0
    have h1 : (g : Matrix (Fin m) (Fin m) K) *ᵥ (A *ᵥ x - b) = 0 := by
      rw [← key, sub_eq_zero.2 h0]
    have h2 := congrArg (fun v => ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ v) h1
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h2
    exact sub_eq_zero.1 h2

 

 
def colOp (i : Fin m) (u : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b => if b = i then u a else if a = b then 1 else 0

@[simp] theorem colOp_apply_self (i : Fin m) (u : Fin m → K) (a : Fin m) :
    colOp i u a i = u a := by
  simp [colOp]

theorem colOp_apply_of_ne {i b : Fin m} (hb : b ≠ i) (u : Fin m → K) (a : Fin m) :
    colOp i u a b = if a = b then 1 else 0 := by
  simp [colOp, hb]

theorem colOp_mulVec_apply (i : Fin m) (u v : Fin m → K) (a : Fin m) :
    (colOp i u *ᵥ v) a = (if a = i then 0 else v a) + u a * v i := by
  have h : ∀ b, colOp i u a b * v b =
      (if b = i then u a * v i else 0) + (if b = a then (if a = i then 0 else v a) else 0) := by
    intro b
    by_cases hb : b = i
    · subst hb
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Ne.symm hab]
    · by_cases hab : b = a
      · subst hab
        simp [colOp, hb]
      · simp [colOp, hb, Ne.symm hab, hab]
  simp only [mulVec, dotProduct, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

theorem colOp_mul_colOp (i : Fin m) (w u : Fin m → K) :
    colOp i w * colOp i u = colOp i (colOp i w *ᵥ u) := by
  ext a b
  have h : (colOp i w * colOp i u) a b = (colOp i w *ᵥ fun k => colOp i u k b) a := rfl
  rw [h]
  by_cases hb : b = i
  · subst hb
    simp only [colOp_apply_self]
  · have hib : i ≠ b := Ne.symm hb
    simp only [colOp_mulVec_apply, colOp_apply_of_ne hb]
    by_cases hai : a = i
    · subst hai
      simp [hib]
    · simp [hai, hib]

theorem colOp_single (i : Fin m) : colOp i (Pi.single i (1 : K)) = 1 := by
  ext a b
  by_cases hb : b = i
  · subst hb
    rw [colOp_apply_self, Pi.single_apply, Matrix.one_apply]
  · rw [colOp_apply_of_ne hb, Matrix.one_apply]

 
def pivotVec (i : Fin m) (u : Fin m → K) : Fin m → K :=
  fun a => if a = i then (u i)⁻¹ else -u a / u i

theorem colOp_pivotVec_mulVec {i : Fin m} {u : Fin m → K} (hu : u i ≠ 0) :
    colOp i (pivotVec i u) *ᵥ u = Pi.single i 1 := by
  funext a
  rw [colOp_mulVec_apply, Pi.single_apply]
  by_cases h : a = i
  · subst h
    simp [pivotVec, hu]
  · have h2 : -u a / u i * u i = -u a := div_mul_cancel₀ _ hu
    simp only [pivotVec, h, ↓reduceIte, h2, add_neg_cancel]

theorem colOp_mulVec_pivotVec {i : Fin m} {u : Fin m → K} (hu : u i ≠ 0) :
    colOp i u *ᵥ pivotVec i u = Pi.single i 1 := by
  funext a
  rw [colOp_mulVec_apply, Pi.single_apply]
  by_cases h : a = i
  · subst h
    simp [pivotVec, hu]
  · have hp1 : pivotVec i u i = (u i)⁻¹ := by simp [pivotVec]
    have hp2 : pivotVec i u a = -u a / u i := by simp [pivotVec, h]
    simp only [h, ↓reduceIte, hp1, hp2]
    ring

 
def pivotGL (i : Fin m) (u : Fin m → K) (hu : u i ≠ 0) : GL (Fin m) K where
  val := colOp i (pivotVec i u)
  inv := colOp i u
  val_inv := by rw [colOp_mul_colOp, colOp_pivotVec_mulVec hu, colOp_single]
  inv_val := by rw [colOp_mul_colOp, colOp_mulVec_pivotVec hu, colOp_single]

theorem pivotGL_mulVec_self {i : Fin m} {u : Fin m → K} (hu : u i ≠ 0) :
    (pivotGL i u hu : Matrix (Fin m) (Fin m) K) *ᵥ u = Pi.single i 1 :=
  colOp_pivotVec_mulVec hu

theorem pivotGL_mulVec_of_eq_zero {i : Fin m} {u v : Fin m → K} (hu : u i ≠ 0) (hv : v i = 0) :
    (pivotGL i u hu : Matrix (Fin m) (Fin m) K) *ᵥ v = v := by
  funext a
  change (colOp i (pivotVec i u) *ᵥ v) a = v a
  rw [colOp_mulVec_apply, hv, mul_zero, add_zero]
  by_cases h : a = i
  · simp only [h, ↓reduceIte, hv]
  · simp only [h, ↓reduceIte]

theorem swap_mulVec_of_eq_zero {i j : Fin m} {v : Fin m → K} (hi : v i = 0) (hj : v j = 0) :
    Matrix.swap K i j *ᵥ v = v := by
  rw [swap_mulVec]
  funext a
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [hj, h1, hi]
  · rw [hi, h2, hj]
  · rfl

theorem swap_mulVec_single (i j : Fin m) :
    Matrix.swap K i j *ᵥ Pi.single j (1 : K) = Pi.single i 1 := by
  rw [swap_mulVec]
  funext a
  simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_right]

 

def stepGL (i i₀ : Fin m) (c : Fin m → K) (hc : c i₀ ≠ 0) : GL (Fin m) K :=
  GeneralLinearGroup.swap K i i₀ * pivotGL i₀ c hc

theorem stepGL_mulVec_of_eq_zero {i i₀ : Fin m} {c v : Fin m → K} (hc : c i₀ ≠ 0)
    (hvi : v i = 0) (hv0 : v i₀ = 0) :
    (stepGL i i₀ c hc : Matrix (Fin m) (Fin m) K) *ᵥ v = v := by
  rw [stepGL, Units.val_mul, ← mulVec_mulVec, pivotGL_mulVec_of_eq_zero hc hv0]
  exact swap_mulVec_of_eq_zero hvi hv0

theorem stepGL_mulVec_self (i i₀ : Fin m) (c : Fin m → K) (hc : c i₀ ≠ 0) :
    (stepGL i i₀ c hc : Matrix (Fin m) (Fin m) K) *ᵥ c = Pi.single i 1 := by
  rw [stepGL, Units.val_mul, ← mulVec_mulVec, pivotGL_mulVec_self]
  exact swap_mulVec_single i i₀

 
def initCols (R : Matrix (Fin m) (Fin (n + 1)) K) : Matrix (Fin m) (Fin n) K :=
  R.submatrix id Fin.castSucc

omit [Field K] in
@[simp] theorem initCols_apply (R : Matrix (Fin m) (Fin (n + 1)) K) (i : Fin m) (j : Fin n) :
    initCols R i j = R i j.castSucc :=
  rfl

theorem initCols_mul (M : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin m) (Fin (n + 1)) K) :
    initCols (M * A) = M * initCols A := by
  ext
  rfl

section Decidable

variable [DecidableEq K]

 

def rrefAux : (n : ℕ) → Matrix (Fin m) (Fin n) K → GL (Fin m) K × ℕ
  | 0, _ => (1, 0)
  | n + 1, A =>
    let p := rrefAux n (initCols A)
    let c := (p.1 : Matrix (Fin m) (Fin m) K) *ᵥ fun i => A i (Fin.last n)
    match (List.finRange m).find? (fun i => decide (p.2 ≤ i.val ∧ c i ≠ 0)) with
    | none => p
    | some i₀ =>
      if hi : p.2 ≤ i₀.val ∧ c i₀ ≠ 0 then
        (stepGL ⟨p.2, lt_of_le_of_lt hi.1 i₀.2⟩ i₀ c hi.2 * p.1, p.2 + 1)
      else p

 
def rref (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  ((rrefAux n A).1 : Matrix (Fin m) (Fin m) K) * A

end Decidable

theorem forall_lt_castSucc {c : Fin n} {P : Fin (n + 1) → Prop} :
    (∀ j < c.castSucc, P j) ↔ ∀ j < c, P j.castSucc := by
  constructor
  · intro h j hj
    exact h _ hj
  · intro h j hj
    have hjc : (j : ℕ) < c := hj
    exact h ⟨j, Nat.lt_trans hjc c.2⟩ hjc

theorem isLeadingEntry_castSucc_iff {R : Matrix (Fin m) (Fin (n + 1)) K} {i : Fin m}
    {c : Fin n} : R.IsLeadingEntry i c.castSucc ↔ (initCols R).IsLeadingEntry i c := by
  unfold Matrix.IsLeadingEntry
  exact and_congr (forall_lt_castSucc (P := fun j => R i j = 0)) Iff.rfl

theorem isLeadingEntry_last_iff {R : Matrix (Fin m) (Fin (n + 1)) K} {i : Fin m} :
    R.IsLeadingEntry i (Fin.last n) ↔
      (∀ c : Fin n, R i c.castSucc = 0) ∧ R i (Fin.last n) ≠ 0 := by
  unfold Matrix.IsLeadingEntry
  exact and_congr ⟨fun h c => h _ (Fin.castSucc_lt_last c), fun h j hj => h ⟨j, hj⟩⟩ Iff.rfl

theorem col_eq_single {R : Matrix (Fin m) (Fin n) K} (hR : R.IsReducedRowEchelon) {i : Fin m}
    {c : Fin n} (hc : R.IsLeadingEntry i c) : (fun k => R k c) = Pi.single i 1 := by
  funext k
  rw [Pi.single_apply]
  split_ifs with hk
  · subst hk
    exact hR.eq_one hc
  · exact hR.eq_zero_of_ne_of_isLeadingEntry hk hc

theorem isReducedRowEchelon_initCols {R : Matrix (Fin m) (Fin (n + 1)) K}
    (hR : R.IsReducedRowEchelon) : (initCols R).IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂ hlt j₂ hj
    exact hR.isRowEchelon hlt ((forall_lt_castSucc (P := fun j => R i₁ j = 0)).2 hj)
  eq_one := by
    intro i c hc
    exact hR.eq_one (isLeadingEntry_castSucc_iff.2 hc)
  eq_zero := by
    intro i₁ i₂ c hlt hc
    exact hR.eq_zero hlt (isLeadingEntry_castSucc_iff.2 hc)

theorem isReducedRowEchelon_of_initCols {R : Matrix (Fin m) (Fin (n + 1)) K}
    (h0 : (initCols R).IsReducedRowEchelon)
    (h1 : ∀ i₁ i₂ : Fin m, i₁ < i₂ → (∀ c : Fin n, R i₁ c.castSucc = 0) →
      R i₂ (Fin.last n) = 0)
    (h2 : ∀ i : Fin m, (∀ c : Fin n, R i c.castSucc = 0) → R i (Fin.last n) ≠ 0 →
      R i (Fin.last n) = 1 ∧ ∀ i' < i, R i' (Fin.last n) = 0) :
    R.IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂ hlt j hj
    induction j using Fin.lastCases with
    | last => exact h1 i₁ i₂ hlt fun c => hj _ (Fin.castSucc_lt_last c)
    | cast c =>
      exact h0.isRowEchelon hlt (fun j hj' => hj _ hj' : ∀ j < c, initCols R i₁ j = 0)
  eq_one := by
    intro i c hc
    induction c using Fin.lastCases with
    | last =>
      obtain ⟨hz, hne⟩ := isLeadingEntry_last_iff.1 hc
      exact (h2 i hz hne).1
    | cast c => exact h0.eq_one (isLeadingEntry_castSucc_iff.1 hc)
  eq_zero := by
    intro i₁ i₂ c hlt hc
    induction c using Fin.lastCases with
    | last =>
      obtain ⟨hz, hne⟩ := isLeadingEntry_last_iff.1 hc
      exact (h2 i₂ hz hne).2 i₁ hlt
    | cast c => exact h0.eq_zero hlt (isLeadingEntry_castSucc_iff.1 hc)

 

def ElimInv (R : Matrix (Fin m) (Fin n) K) (r : ℕ) : Prop :=
  R.IsReducedRowEchelon ∧ r ≤ m ∧ (∀ i : Fin m, r ≤ i → ∀ j, R i j = 0) ∧
    ∀ i : Fin m, (i : ℕ) < r → ∃ c, R.IsLeadingEntry i c

theorem ElimInv.le_of_zero {R : Matrix (Fin m) (Fin n) K} {r : ℕ} (h : ElimInv R r)
    {i : Fin m} (hz : ∀ j, R i j = 0) : r ≤ i := by
  by_contra hlt
  obtain ⟨c, hc⟩ := h.2.2.2 i (not_le.1 hlt)
  exact hc.2 (hz c)

theorem elimInv_snoc {R : Matrix (Fin m) (Fin (n + 1)) K} {r : ℕ} (h : ElimInv (initCols R) r)
    (hlast : ∀ i : Fin m, r ≤ i → R i (Fin.last n) = 0) : ElimInv R r := by
  obtain ⟨h0, hrm, hz, hl⟩ := h
  have hge : ∀ i : Fin m, (∀ c : Fin n, R i c.castSucc = 0) → r ≤ i :=
    fun i hi => ElimInv.le_of_zero ⟨h0, hrm, hz, hl⟩ hi
  refine ⟨isReducedRowEchelon_of_initCols h0 ?_ ?_, hrm, ?_, ?_⟩
  · intro i₁ i₂ hlt hi
    exact hlast i₂ (le_trans (hge i₁ hi) (Fin.lt_def.1 hlt).le)
  · intro i hi hne
    exact absurd (hlast i (hge i hi)) hne
  · intro i hi j
    induction j using Fin.lastCases with
    | last => exact hlast i hi
    | cast c => exact hz i hi c
  · intro i hi
    obtain ⟨c, hc⟩ := hl i hi
    exact ⟨c.castSucc, isLeadingEntry_castSucc_iff.2 hc⟩

theorem elimInv_snoc_single {R : Matrix (Fin m) (Fin (n + 1)) K} {r : ℕ} (hr : r < m)
    (h : ElimInv (initCols R) r)
    (hlast : ∀ i : Fin m, R i (Fin.last n) = (Pi.single (⟨r, hr⟩ : Fin m) (1 : K) : Fin m → K) i) :
    ElimInv R (r + 1) := by
  obtain ⟨h0, hrm, hz, hl⟩ := h
  have hge : ∀ i : Fin m, (∀ c : Fin n, R i c.castSucc = 0) → r ≤ i :=
    fun i hi => ElimInv.le_of_zero ⟨h0, hrm, hz, hl⟩ hi
  have hne : ∀ i : Fin m, (i : ℕ) ≠ r → R i (Fin.last n) = 0 := by
    intro i hi
    have hir : i ≠ ⟨r, hr⟩ := fun he => hi (congrArg Fin.val he)
    rw [hlast]
    exact Pi.single_eq_of_ne hir _
  have hone : R ⟨r, hr⟩ (Fin.last n) = 1 := by
    rw [hlast, Pi.single_eq_same]
  refine ⟨isReducedRowEchelon_of_initCols h0 ?_ ?_, hr, ?_, ?_⟩
  · intro i₁ i₂ hlt hi
    exact hne i₂ (lt_of_le_of_lt (hge i₁ hi) (Fin.lt_def.1 hlt)).ne'
  · intro i hi hi0
    have hir : (i : ℕ) = r := by
      by_contra hir
      exact hi0 (hne i hir)
    have hieq : i = ⟨r, hr⟩ := Fin.ext hir
    subst hieq
    exact ⟨hone, fun i' hi' => hne i' (Fin.lt_def.1 hi').ne⟩
  · intro i hi j
    induction j using Fin.lastCases with
    | last => exact hne i (by omega)
    | cast c => exact hz i (by omega) c
  · intro i hi
    by_cases hir : (i : ℕ) < r
    · obtain ⟨c, hc⟩ := hl i hir
      exact ⟨c.castSucc, isLeadingEntry_castSucc_iff.2 hc⟩
    · have hieq : i = ⟨r, hr⟩ := Fin.ext (show (i : ℕ) = r by omega)
      subst hieq
      refine ⟨Fin.last n, isLeadingEntry_last_iff.2 ⟨fun c => hz _ le_rfl c, ?_⟩⟩
      rw [hone]
      exact one_ne_zero

theorem elimInv_step {A : Matrix (Fin m) (Fin (n + 1)) K} {E : GL (Fin m) K} {r : ℕ}
    {i₀ : Fin m} (h : ElimInv ((E : Matrix (Fin m) (Fin m) K) * initCols A) r) (hri : r ≤ i₀)
    (hr : r < m) (hci : ((E : Matrix (Fin m) (Fin m) K) *ᵥ fun i => A i (Fin.last n)) i₀ ≠ 0) :
    ElimInv (((stepGL ⟨r, hr⟩ i₀ ((E : Matrix (Fin m) (Fin m) K) *ᵥ fun i => A i (Fin.last n))
      hci * E : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * A) (r + 1) := by
  have hzero := h.2.2.1
  refine elimInv_snoc_single hr ?_ ?_
  · convert h using 1
    ext k j
    rw [initCols_mul, Units.val_mul, Matrix.mul_assoc]
    exact congrFun (stepGL_mulVec_of_eq_zero hci (i := ⟨r, hr⟩)
      (v := fun k => ((E : Matrix (Fin m) (Fin m) K) * initCols A) k j)
      (hzero ⟨r, hr⟩ le_rfl j) (hzero i₀ hri j)) k
  · intro i
    rw [Units.val_mul, Matrix.mul_assoc]
    exact congrFun (stepGL_mulVec_self ⟨r, hr⟩ i₀ _ hci) i

section Decidable

variable [DecidableEq K]

theorem rrefAux_spec : ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) K),
    ElimInv (((rrefAux n A).1 : Matrix (Fin m) (Fin m) K) * A) (rrefAux n A).2
  | 0, _ => by
    simp only [rrefAux]
    refine ⟨⟨?_, ?_, ?_⟩, Nat.zero_le _, fun _ _ j => j.elim0, fun _ hi => absurd hi
      (Nat.not_lt_zero _)⟩
    · intro _ _ _ j
      exact j.elim0
    · intro _ c
      exact c.elim0
    · intro _ _ c
      exact c.elim0
  | n + 1, A => by
    have ih := rrefAux_spec n (initCols A)
    simp only [rrefAux]
    split
    · next h =>
      refine elimInv_snoc (by rwa [initCols_mul]) fun i hi => ?_
      have := List.find?_eq_none.1 h i (List.mem_finRange i)
      simp only [decide_eq_true_eq, ne_eq, not_and, not_not] at this
      exact this hi
    · next i₀ h =>
      split
      · next hi => exact elimInv_step ih hi.1 (lt_of_le_of_lt hi.1 i₀.2) hi.2
      · next hi =>
        exfalso
        have := List.find?_some h
        simp only [decide_eq_true_eq] at this
        exact hi this

 

@[book "thm:rref-exists"]
theorem rref_isReducedRowEchelon (A : Matrix (Fin m) (Fin n) K) :
    (rref A).IsReducedRowEchelon :=
  (rrefAux_spec n A).1

 

@[book "thm:rref-exists"]
theorem rowEquivalent_rref (A : Matrix (Fin m) (Fin n) K) : A.RowEquivalent (rref A) :=
  ⟨(rrefAux n A).1, rfl⟩

end Decidable

 

theorem exists_mulVec_eq {T : Matrix (Fin m) (Fin n) K} (hT : T.IsReducedRowEchelon)
    (u : Fin m → K) (hu : ∀ i, (∀ c, T i c = 0) → u i = 0) : ∃ y, T *ᵥ y = u := by
  have h1 : ∀ i, ∃ y, T *ᵥ y = Pi.single i (u i) := by
    intro i
    by_cases hz : ∀ c, T i c = 0
    · exact ⟨0, by rw [mulVec_zero, hu i hz, Pi.single_zero]⟩
    · push Not at hz
      obtain ⟨c₀, hc₀⟩ := hz
      have hne : T i ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
      obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.1 hne
      refine ⟨u i • Pi.single c 1, ?_⟩
      have hcol : T.col c = Pi.single i 1 := col_eq_single hT hc
      rw [mulVec_smul, mulVec_single_one, hcol]
      funext k
      simp [Pi.single_apply]
  choose y hy using h1
  refine ⟨∑ i, y i, ?_⟩
  rw [mulVec_sum]
  simp only [hy]
  exact Finset.univ_sum_single u

theorem last_eq_zero {R : Matrix (Fin m) (Fin (n + 1)) K} (hR : R.IsRowEchelon)
    {i₁ i₂ : Fin m} (hlt : i₁ < i₂) (hz : ∀ c : Fin n, R i₁ c.castSucc = 0) :
    R i₂ (Fin.last n) = 0 :=
  hR hlt (fun j hj => hz ⟨j, hj⟩ : ∀ j < Fin.last n, R i₁ j = 0)

theorem eq_of_isReducedRowEchelon : ∀ (n : ℕ) (R S : Matrix (Fin m) (Fin n) K)
    (g : GL (Fin m) K), R.IsReducedRowEchelon → S.IsReducedRowEchelon →
    (g : Matrix (Fin m) (Fin m) K) * R = S → R = S
  | 0, _, _, _, _, _, _ => by
    ext _ j
    exact j.elim0
  | n + 1, R, S, g, hR, hS, hg => by
    have hT : initCols R = initCols S :=
      eq_of_isReducedRowEchelon n _ _ g (isReducedRowEchelon_initCols hR)
        (isReducedRowEchelon_initCols hS) (by rw [← initCols_mul, hg])
    have hTS : ∀ (i : Fin m) (c : Fin n), S i c.castSucc = R i c.castSucc :=
      fun i c => (congrFun (congrFun hT i) c).symm
    have hgT : (g : Matrix (Fin m) (Fin m) K) * initCols R = initCols R := by
      rw [← initCols_mul, hg, hT]
    have hgT' : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * initCols R =
        initCols R := by
      conv_lhs => rw [← hgT]
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hgu : (g : Matrix (Fin m) (Fin m) K) *ᵥ (fun i => R i (Fin.last n)) =
        fun i => S i (Fin.last n) := by
      rw [← hg]
      rfl
    have hgw : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
        (fun i => S i (Fin.last n)) = fun i => R i (Fin.last n) := by
      rw [← hgu, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    have huw : (fun i => R i (Fin.last n)) = fun i => S i (Fin.last n) := by
      by_cases hu : ∀ i, (∀ c, initCols R i c = 0) → R i (Fin.last n) = 0
      · obtain ⟨y, hy⟩ := exists_mulVec_eq (isReducedRowEchelon_initCols hR) _ hu
        rw [← hgu, ← hy, mulVec_mulVec, hgT]
      · by_cases hw : ∀ i, (∀ c, initCols R i c = 0) → S i (Fin.last n) = 0
        · obtain ⟨y, hy⟩ := exists_mulVec_eq (isReducedRowEchelon_initCols hR) _ hw
          rw [← hgw, ← hy, mulVec_mulVec, hgT']
        · push Not at hu hw
          obtain ⟨i, hzi, hui⟩ := hu
          obtain ⟨i', hzi', hwi'⟩ := hw
          have hli : R.IsLeadingEntry i (Fin.last n) := isLeadingEntry_last_iff.2 ⟨hzi, hui⟩
          have hli' : S.IsLeadingEntry i' (Fin.last n) :=
            isLeadingEntry_last_iff.2 ⟨fun c => (hTS i' c).trans (hzi' c), hwi'⟩
          rw [col_eq_single hR hli, col_eq_single hS hli']
          rcases lt_trichotomy i i' with h | h | h
          · exact absurd (last_eq_zero hS.isRowEchelon h
              (fun c => (hTS i c).trans (hzi c))) hwi'
          · rw [h]
          · exact absurd (last_eq_zero hR.isRowEchelon h hzi') hui
    ext k j
    induction j using Fin.lastCases with
    | last => exact congrFun huw k
    | cast c => exact congrFun (congrFun hT k) c

 
@[book "thm:rref-unique"]
theorem existsUnique_rowEquivalent_isReducedRowEchelon (A : Matrix (Fin m) (Fin n) K) :
    ∃! R : Matrix (Fin m) (Fin n) K, R.IsReducedRowEchelon ∧ A.RowEquivalent R := by
  classical
  refine ⟨rref A, ⟨rref_isReducedRowEchelon A, rowEquivalent_rref A⟩, ?_⟩
  rintro R ⟨hR, hAR⟩
  obtain ⟨g, hg⟩ := (rowEquivalent_rref A).symm.trans hAR
  exact (eq_of_isReducedRowEchelon n _ _ g (rref_isReducedRowEchelon A) hR hg).symm

 

section Decidable

variable [DecidableEq K]

theorem rank_eq_card_of_isRowEchelon {R : Matrix (Fin m) (Fin n) K} (hR : R.IsRowEchelon) :
    R.rank = (Finset.univ.filter fun i => ∃ c, R.IsLeadingEntry i c).card := by
  let l : Fin m → WithTop (Fin n) := fun i =>
    if h : ∃ c, R.IsLeadingEntry i c then ((Classical.choose h : Fin n) : WithTop (Fin n)) else ⊤
  have hl : R.IsPivotedBy l := by
    refine ⟨hR, fun i => ?_⟩
    by_cases h : ∃ c, R.IsLeadingEntry i c
    · have hc := Classical.choose_spec h
      have hli : l i = ((Classical.choose h : Fin n) : WithTop (Fin n)) := by simp [l, h]
      rw [hli]
      refine ⟨fun j hj => hc.1 j (WithTop.coe_lt_coe.1 hj), fun c hc' => ?_⟩
      rw [← WithTop.coe_inj.1 hc']
      exact hc.2
    · have hli : l i = ⊤ := by simp [l, h]
      rw [hli]
      refine ⟨fun j _ => ?_, fun c hc => absurd hc WithTop.top_ne_coe⟩
      by_contra hj
      exact h (row_ne_zero_iff_exists_isLeadingEntry.1 fun h0 => hj (congrFun h0 j))
  rw [hl.rank_eq]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  by_cases h : ∃ c, R.IsLeadingEntry i c
  · have hli : l i = ((Classical.choose h : Fin n) : WithTop (Fin n)) := by simp [l, h]
    rw [hli]
    exact ⟨fun _ => h, fun _ => WithTop.coe_ne_top⟩
  · have hli : l i = ⊤ := by simp [l, h]
    rw [hli]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

 
@[book "def:rank"]
def pivotRank (A : Matrix (Fin m) (Fin n) K) : ℕ :=
  (Finset.univ.filter fun i => ∃ c, (rref A).IsLeadingEntry i c).card

 
theorem pivotRank_eq_rank (A : Matrix (Fin m) (Fin n) K) : pivotRank A = A.rank := by
  rw [pivotRank, ← rank_eq_card_of_isRowEchelon (rref_isReducedRowEchelon A).isRowEchelon, rref,
    rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units _)]

end Decidable

 

 

theorem rank_add_finrank_ker (A : Matrix (Fin m) (Fin n) K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun K]

 

@[book "thm:rank-nullity"]
theorem special_solutions_basis (A : Matrix (Fin m) (Fin n) K) :
    ∃ v : Fin (n - A.rank) → (Fin n → K), (∀ i, A *ᵥ v i = 0) ∧
      ∀ x, A *ᵥ x = 0 → ∃! c : Fin (n - A.rank) → K, x = ∑ i, c i • v i := by
  have hk : Module.finrank K (LinearMap.ker A.mulVecLin) = n - A.rank := by
    have := rank_add_finrank_ker A
    omega
  let b := Module.finBasisOfFinrankEq K _ hk
  refine ⟨fun i => (b i : Fin n → K), fun i => ?_, fun x hx => ?_⟩
  · rw [← Matrix.mulVecLin_apply]
    exact LinearMap.mem_ker.1 (b i).2
  have hxk : x ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.2 (by simpa using hx)
  refine ⟨b.repr ⟨x, hxk⟩, ?_, fun c hc => ?_⟩
  · have h2 := congrArg Subtype.val (b.sum_repr ⟨x, hxk⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  · have h3 : (⟨x, hxk⟩ : LinearMap.ker A.mulVecLin) = ∑ i, c i • b i :=
      Subtype.ext (by simp only [Submodule.coe_sum, Submodule.coe_smul]; exact hc)
    rw [h3, b.repr_sum_self]

 

@[book "thm:solution-structure"]
theorem mulVec_eq_iff_exists_add {A : Matrix (Fin m) (Fin n) K} {xp : Fin n → K}
    {b : Fin m → K} (hp : A *ᵥ xp = b) (x : Fin n → K) :
    A *ᵥ x = b ↔ ∃ xh, A *ᵥ xh = 0 ∧ x = xp + xh := by
  constructor
  · intro hx
    exact ⟨x - xp, by rw [mulVec_sub, hx, hp, sub_self], by abel⟩
  · rintro ⟨xh, hh, rfl⟩
    rw [mulVec_add, hp, hh, add_zero]

 
@[book "cor:consistency"]
theorem exists_mulVec_eq_iff_rank_augment (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∃ x, A *ᵥ x = b) ↔ (augment A b).rank = A.rank := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range (augment A b).mulVecLin := by
    intro v hv
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hv
    refine LinearMap.mem_range.2 ⟨Fin.snoc (α := fun _ => K) x 0, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, augment_mulVec, Fin.init_snoc, Fin.snoc_last,
      zero_smul, add_zero]
  constructor
  · rintro ⟨x, hx⟩
    have heq : LinearMap.range (augment A b).mulVecLin = LinearMap.range A.mulVecLin := by
      refine le_antisymm ?_ hle
      intro v hv
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hv
      refine LinearMap.mem_range.2 ⟨Fin.init y + y (Fin.last n) • x, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, augment_mulVec, mulVec_add, mulVec_smul, hx]
    rw [Matrix.rank, Matrix.rank, heq]
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq hle h.symm
    have hinit : Fin.init (Pi.single (Fin.last n) (1 : K) : Fin (n + 1) → K) = 0 := by
      funext j
      simp [Fin.init, (Fin.castSucc_lt_last j).ne]
    have hb : b ∈ LinearMap.range (augment A b).mulVecLin := by
      refine LinearMap.mem_range.2 ⟨Pi.single (Fin.last n) 1, ?_⟩
      rw [mulVecLin_apply, augment_mulVec, hinit, mulVec_zero, Pi.single_eq_same, one_smul,
        zero_add]
    rw [← heq] at hb
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hb
    exact ⟨x, hx⟩

 

@[book "cor:three-cases"]
theorem solutions_trichotomy [Infinite K] (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∀ x, A *ᵥ x ≠ b) ∨ (∃! x, A *ᵥ x = b) ∨ {x | A *ᵥ x = b}.Infinite := by
  by_cases h : ∃ x, A *ᵥ x = b
  · obtain ⟨xp, hp⟩ := h
    by_cases hk : ∃ v, v ≠ 0 ∧ A *ᵥ v = 0
    · obtain ⟨v, hv, hAv⟩ := hk
      refine Or.inr (Or.inr (Set.infinite_of_injective_forall_mem
        (f := fun t : K => xp + t • v) ?_ ?_))
      · intro s t hst
        exact smul_left_injective K hv (add_left_cancel hst)
      · intro t
        change A *ᵥ (xp + t • v) = b
        rw [mulVec_add, mulVec_smul, hAv, smul_zero, add_zero, hp]
    · refine Or.inr (Or.inl ⟨xp, hp, fun y hy => ?_⟩)
      by_contra hne
      exact hk ⟨y - xp, sub_ne_zero.2 hne, by rw [mulVec_sub, hy, hp, sub_self]⟩
  · push Not at h
    exact Or.inl h

 
@[book "cor:more-unknowns"]
theorem exists_ne_zero_mulVec_eq_zero (A : Matrix (Fin m) (Fin n) K) (h : m < n) :
    ∃ x, x ≠ 0 ∧ A *ᵥ x = 0 := by
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fin_fun K, Module.finrank_fin_fun K]
    exact h)
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).1 hk
  exact ⟨x, hne, by simpa using hx⟩

 

 

def forwardOps (n : ℕ) : ℕ :=
  ∑ j ∈ range n, j * (2 * j + 3)

 

def backOps (n : ℕ) : ℕ :=
  ∑ k ∈ range n, (2 * k + 1)

theorem forwardOps_succ (n : ℕ) : forwardOps (n + 1) = forwardOps n + n * (2 * n + 3) :=
  sum_range_succ _ _

theorem six_mul_forwardOps (n : ℕ) : 6 * forwardOps n = (n - 1) * n * (4 * n + 7) := by
  induction n with
  | zero => simp [forwardOps]
  | succ k ih =>
    rw [forwardOps_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

 

@[book "prop:elimination-count"]
theorem forwardOps_eq (n : ℕ) : forwardOps n = (n - 1) * n * (4 * n + 7) / 6 := by
  rw [← six_mul_forwardOps, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

 

@[book "prop:elimination-count"]
theorem backOps_eq (n : ℕ) : backOps n = n ^ 2 := by
  induction n with
  | zero => simp [backOps]
  | succ k ih =>
    rw [backOps, sum_range_succ, ← backOps, ih]
    ring

 

 
#guard_msgs in
#eval rref !![(1 : ℚ), 1, 1, 6; 2, 1, -1, 1; 1, -1, 2, 5]

 
#guard_msgs in
#eval rref !![(1 : ℚ), 3, 0, 2, 1; 2, 6, 1, 7, 4; 1, 3, 2, 8, 5]

end Math3.A1
```
-/

/-!
## A1 Chapter 3: Matrices

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch03Matrices.lean) · 23 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 3 of the volume A1. An `m × n` matrix over a
field `K` is `A : Matrix (Fin m) (Fin n) K`, and its map is `x ↦ A *ᵥ x`.

* The product: the column `j` of `A * B` is `A` times the column `j` of `B`, and the product is
  the composition of the maps. The rules of the product are those of Mathlib.
* Inverses: `IsInverse A B` says `A * B = 1` and `B * A = 1`. For square matrices one side is
  enough.
* Elementary matrices are the matrices `RowOp.toMatrix` of Chapter 2. `invertible_tfae` gives
  four equivalent forms of invertibility, one of them a product of elementary matrices.
* The transpose and symmetric matrices, and the product by blocks.
* `IsLU A L U` is an LU factorization. `exists_isLU` builds one by elimination when no pivot is
  zero, and `isLU_unique` shows that it is unique for an invertible matrix.
* Permutation matrices, and the powers of the adjacency matrix of a graph, which count walks.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Matrix.Block
import Math3.A1.Ch02Systems

 

open Matrix Finset

namespace Math3.A1

variable {K : Type*} [Field K] {m n p q : ℕ}

 

 

@[book "def:matrix"]
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

 

theorem matrix_eq_iff {A B : Matrix (Fin m) (Fin n) K} :
    (A = B ↔ ∀ i j, A i j = B i j) ∧ (A = B ↔ ∀ x, A *ᵥ x = B *ᵥ x) := by
  refine ⟨⟨fun h _ _ => h ▸ rfl, fun h => Matrix.ext h⟩, ⟨fun h _ => h ▸ rfl, fun h => ?_⟩⟩
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

 
theorem mulVec_single_one' (A : Matrix (Fin m) (Fin n) K) (j : Fin n) :
    A *ᵥ Pi.single j 1 = fun i => A i j := by
  ext i
  simp [mulVec, dotProduct, Pi.single_apply]

 

 

@[book "def:matrix-product"]
def matMul (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    Matrix (Fin m) (Fin p) K :=
  Matrix.of fun i j => (A *ᵥ fun k => B k j) i

 
theorem matMul_eq (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    matMul A B = A * B := by
  ext i j
  simp [matMul, Matrix.mul_apply, mulVec, dotProduct]

 
theorem mul_col_eq_mulVec (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (j : Fin p) :
    (fun i => (A * B) i j) = A *ᵥ (fun k => B k j) ∧
      ∀ i, (A * B) i j = ∑ k, A i k * B k j := by
  refine ⟨?_, fun i => Matrix.mul_apply⟩
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

 

@[book "thm:product-composition"]
theorem mul_mulVec_eq (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (x : Fin p → K) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) ∧ (A * B).mulVecLin = A.mulVecLin ∘ₗ B.mulVecLin :=
  ⟨(mulVec_mulVec x A B).symm, LinearMap.ext fun y => (mulVec_mulVec y A B).symm⟩

 
@[book "def:identity-matrix"]
def identityMat (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j then 1 else 0

 
theorem identityMat_eq (n : ℕ) : (identityMat n : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  simp [identityMat, Matrix.one_apply]

 
theorem one_apply_and_mulVec (i j : Fin n) (x : Fin n → K) :
    (1 : Matrix (Fin n) (Fin n) K) i j = (if i = j then 1 else 0) ∧
      (1 : Matrix (Fin n) (Fin n) K) *ᵥ x = x :=
  ⟨Matrix.one_apply, one_mulVec x⟩

 

@[book "prop:product-rules"]
theorem product_rules (A A' : Matrix (Fin m) (Fin n) K) (B B' : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin p) (Fin q) K) (c : K) :
    A * B * C = A * (B * C) ∧ A * (B + B') = A * B + A * B' ∧
      (A + A') * B = A * B + A' * B ∧ c • (A * B) = (c • A) * B ∧ c • (A * B) = A * (c • B) ∧
      (1 : Matrix (Fin m) (Fin m) K) * A = A ∧ A * (1 : Matrix (Fin n) (Fin n) K) = A :=
  ⟨Matrix.mul_assoc A B C, Matrix.mul_add A B B', Matrix.add_mul A A' B,
    (Matrix.smul_mul c A B).symm, (Matrix.mul_smul A c B).symm, Matrix.one_mul A,
    Matrix.mul_one A⟩

 

 
@[book "def:inverse-matrix"]
def IsInverse (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  A * B = 1 ∧ B * A = 1

 
theorem IsInverse.eq_inv {A B : Matrix (Fin n) (Fin n) K} (h : IsInverse A B) : B = A⁻¹ :=
  (inv_eq_right_inv h.1).symm

theorem exists_isInverse_iff {A : Matrix (Fin n) (Fin n) K} :
    (∃ B, IsInverse A B) ↔ IsUnit A := by
  constructor
  · rintro ⟨B, h1, h2⟩
    exact ⟨⟨A, B, h1, h2⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩

 
@[book "thm:one-sided-inverse"]
theorem isInverse_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) K} (h : A * B = 1) :
    IsInverse A B ∧ B = A⁻¹ :=
  ⟨⟨h, mul_eq_one_comm.mp h⟩, (inv_eq_right_inv h).symm⟩

 
@[book "prop:inverse-product"]
theorem inverse_product {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (A * B) ∧ (A * B)⁻¹ = B⁻¹ * A⁻¹ :=
  ⟨hA.mul hB, Matrix.mul_inv_rev A B⟩

 

 
@[book "def:elementary-matrix"]
def IsElementary (E : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ e : RowOp n K, E = e.apply 1

theorem RowOp.apply_one (e : RowOp n K) : e.apply 1 = e.toMatrix :=
  Matrix.mul_one _

theorem RowOp.isUnit_toMatrix (e : RowOp n K) : IsUnit e.toMatrix := by
  rw [RowOp.toMatrix_eq_toGL]
  exact Units.isUnit _

 

@[book "prop:row-operation-product"]
theorem rowOp_apply_eq_mul (e : RowOp n K) (A : Matrix (Fin n) (Fin p) K) :
    e.apply A = e.apply 1 * A ∧
      (∀ i j : Fin n, (RowOp.swap i j : RowOp n K).apply A = A.submatrix (Equiv.swap i j) id) ∧
      (∀ (i : Fin n) (c : K) (hc : c ≠ 0),
        (RowOp.scale i c hc).apply A = A.updateRow i (c • A i)) ∧
      (∀ (i j : Fin n) (c : K) (hij : i ≠ j),
        (RowOp.addMul i j c hij).apply A = A.updateRow i (A i + c • A j)) := by
  refine ⟨by rw [RowOp.apply_one]; rfl, fun i j => ?_, fun i c hc => ?_, fun i j c hij => ?_⟩
  · ext a b
    simp only [RowOp.apply, RowOp.toMatrix, submatrix_apply, id]
    rcases eq_or_ne a i with rfl | hai
    · rw [swap_mul_apply_left, Equiv.swap_apply_left]
    rcases eq_or_ne a j with rfl | haj
    · rw [swap_mul_apply_right, Equiv.swap_apply_right]
    · rw [swap_mul_of_ne hai haj, Equiv.swap_apply_of_ne_of_ne hai haj]
  · simp only [RowOp.apply, RowOp.toMatrix, rowScale_mul]
    rfl
  · ext a b
    simp only [RowOp.apply, RowOp.toMatrix]
    rcases eq_or_ne a i with rfl | hai
    · rw [transvection_mul_apply_same, updateRow_self]
      simp
    · rw [transvection_mul_apply_of_ne (ha := hai), updateRow_ne hai]

 
theorem isUnit_prod_toMatrix (l : List (RowOp n K)) : IsUnit (l.map RowOp.toMatrix).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons]
    exact e.isUnit_toMatrix.mul ih

 
theorem diagonal_eq_prod_scale (D : Fin n → K) (hD : ∀ i, D i ≠ 0) :
    diagonal D = ((List.ofFn fun i => RowOp.scale i (D i) (hD i)).map RowOp.toMatrix).prod := by
  have h : (RowOp.toMatrix ∘ fun i => RowOp.scale i (D i) (hD i)) =
      (⇑(diagonalRingHom (Fin n) K) ∘ fun i => Pi.mulSingle i (D i)) := rfl
  rw [List.map_ofFn, h, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn,
    Finset.univ_prod_mulSingle]
  rfl

 
theorem isReducedRowEchelon_one : (1 : Matrix (Fin n) (Fin n) K).IsReducedRowEchelon := by
  have lead : ∀ i c : Fin n, (1 : Matrix (Fin n) (Fin n) K).IsLeadingEntry i c ↔ c = i := by
    intro i c
    constructor
    · rintro ⟨h0, h1⟩
      by_contra hci
      exact h1 (one_apply_ne' hci)
    · rintro rfl
      exact ⟨fun j hj => one_apply_ne' hj.ne, by simp⟩
  refine ⟨fun i₁ i₂ hlt j₂ h => ?_, fun i c h => ?_, fun i₁ i₂ c hlt h => ?_⟩
  · rcases lt_or_ge i₁ j₂ with hj | hj
    · have := h i₁ hj
      simp at this
    · exact one_apply_ne' (lt_of_le_of_lt hj hlt).ne
  · rw [(lead i c).mp h, one_apply_eq]
  · rw [(lead i₂ c).mp h]
    exact one_apply_ne hlt.ne

variable [DecidableEq K] in
 

@[book "thm:invertible-elementary"]
theorem invertible_tfae (A : Matrix (Fin n) (Fin n) K) :
    [IsUnit A, ∀ x, A *ᵥ x = 0 → x = 0, rref A = 1,
      ∃ l : List (RowOp n K), A = (l.map RowOp.toMatrix).prod].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [← mulVec_injective_iff_isUnit]
    exact injective_iff_map_eq_zero A.mulVecLin
  tfae_have 1 → 3 := by
    rintro ⟨u, rfl⟩
    have h1 : (u : Matrix (Fin n) (Fin n) K).RowEquivalent 1 :=
      ⟨u⁻¹, by
        change u⁻¹ • (u : Matrix (Fin n) (Fin n) K) = 1
        rw [Units.smul_def, smul_eq_mul, u.inv_mul]⟩
    exact (existsUnique_rowEquivalent_isReducedRowEchelon (u : Matrix (Fin n) (Fin n) K)).unique
      ⟨rref_isReducedRowEchelon _, rowEquivalent_rref _⟩ ⟨isReducedRowEchelon_one, h1⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨g, hg⟩ := rowEquivalent_rref A
    have hg' : g • A = 1 := hg.trans h
    rw [Units.smul_def, smul_eq_mul] at hg'
    exact (isUnit_iff_isUnit_det A).mpr (isUnit_det_of_left_inverse hg')
  tfae_have 4 → 1 := by
    rintro ⟨l, rfl⟩
    exact isUnit_prod_toMatrix l
  tfae_have 1 → 4 := by
    intro hA
    obtain ⟨L, L', D, hLD⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
    have hD : ∀ i, D i ≠ 0 := by
      intro i hi
      have hdet := (isUnit_iff_isUnit_det A).mp hA
      rw [hLD, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (mem_univ i) hi, mul_zero,
        zero_mul] at hdet
      exact not_isUnit_zero hdet
    let f : TransvectionStruct (Fin n) K → RowOp n K := fun t => RowOp.addMul t.i t.j t.c t.hij
    have hf : ∀ L : List (TransvectionStruct (Fin n) K),
        L.map TransvectionStruct.toMatrix = (L.map f).map RowOp.toMatrix := by
      intro L
      rw [List.map_map]
      rfl
    refine ⟨L.map f ++ List.ofFn (fun i => RowOp.scale i (D i) (hD i)) ++ L'.map f, ?_⟩
    rw [hLD, List.map_append, List.map_append, List.prod_append, List.prod_append, hf L, hf L',
      ← diagonal_eq_prod_scale D hD]
  tfae_finish

 

omit [Field K] in
 
@[book "def:transpose"]
def transposeMat (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j => A j i

omit [Field K] in
 
theorem transposeMat_eq (A : Matrix (Fin m) (Fin n) K) : transposeMat A = Aᵀ :=
  rfl

omit [Field K] in
 
theorem transpose_apply' (A : Matrix (Fin m) (Fin n) K) (i : Fin n) (j : Fin m) :
    Aᵀ i j = A j i :=
  rfl

 
@[book "prop:transpose-rules"]
theorem transpose_rules (A B : Matrix (Fin m) (Fin n) K) (c : K) :
    Aᵀᵀ = A ∧ (A + B)ᵀ = Aᵀ + Bᵀ ∧ (c • A)ᵀ = c • Aᵀ ∧ (1 : Matrix (Fin n) (Fin n) K)ᵀ = 1 :=
  ⟨transpose_transpose A, transpose_add A B, transpose_smul c A, transpose_one⟩

 
@[book "prop:transpose-product"]
theorem transpose_product (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin n) (Fin n) K) (hC : IsUnit C) :
    (A * B)ᵀ = Bᵀ * Aᵀ ∧ IsUnit Cᵀ ∧ Cᵀ⁻¹ = C⁻¹ᵀ := by
  refine ⟨transpose_mul A B, ?_, (transpose_nonsing_inv C).symm⟩
  rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  exact hC

 
theorem mulVec_dotProduct_eq (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) (y : Fin m → K) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

 
@[book "def:symmetric-matrix"]
def IsSymmetric (A : Matrix (Fin n) (Fin n) K) : Prop :=
  Aᵀ = A

omit [Field K] in
 
theorem isSymmetric_iff_isSymm (A : Matrix (Fin n) (Fin n) K) : IsSymmetric A ↔ A.IsSymm :=
  Iff.rfl

 

theorem isSymm_iff' (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin n) K) :
    (A.IsSymm ↔ ∀ i j, A i j = A j i) ∧ (Bᵀ * B).IsSymm :=
  ⟨⟨fun h i j => (IsSymm.ext_iff.mp h j i), fun h => IsSymm.ext_iff.mpr fun i j => h j i⟩,
    isSymm_transpose_mul_self B⟩

 

 

def block {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}
    (A : Matrix (Σ I, Fin (a I)) (Σ J, Fin (b J)) K) (I : Fin r) (J : Fin s) :
    Matrix (Fin (a I)) (Fin (b J)) K :=
  Matrix.of fun i j => A ⟨I, i⟩ ⟨J, j⟩

 

@[book "prop:block-product"]
theorem block_mul {r s t : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {c : Fin t → ℕ}
    (A : Matrix (Σ I, Fin (a I)) (Σ L, Fin (b L)) K)
    (B : Matrix (Σ L, Fin (b L)) (Σ J, Fin (c J)) K) (I : Fin r) (J : Fin t) :
    block (A * B) I J = ∑ L, block A I L * block B L J := by
  ext i j
  simp only [block, of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma]

theorem block_mul_two {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin n₁) K) (A₁₂ : Matrix (Fin m₁) (Fin n₂) K)
    (A₂₁ : Matrix (Fin m₂) (Fin n₁) K) (A₂₂ : Matrix (Fin m₂) (Fin n₂) K)
    (B₁₁ : Matrix (Fin n₁) (Fin p₁) K) (B₁₂ : Matrix (Fin n₁) (Fin p₂) K)
    (B₂₁ : Matrix (Fin n₂) (Fin p₁) K) (B₂₂ : Matrix (Fin n₂) (Fin p₂) K) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) :=
  fromBlocks_multiply _ _ _ _ _ _ _ _

 

 

@[book "def:lu-factorization"]
def IsLU (A L U : Matrix (Fin n) (Fin n) K) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ A = L * U

 

def elimStep (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

 

def NoExchange : (n : ℕ) → Matrix (Fin n) (Fin n) K → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, A => A 0 0 ≠ 0 ∧ NoExchange (n + 1) (elimStep A)

 
def luL (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (L' : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → K) (Fin.cons 1 0)
    fun i => Fin.cons (A i.succ 0 / A 0 0) (L' i))

 
def luU (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (U' : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → K) (A 0) fun i => Fin.cons 0 (U' i))

theorem isLU_step {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h0 : A 0 0 ≠ 0)
    {L' U' : Matrix (Fin n) (Fin n) K} (h : IsLU (elimStep A) L' U') :
    IsLU A (luL A L') (luU A U') := by
  obtain ⟨hL, hL1, hU, hA⟩ := h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · change i < j at hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simp [luL]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => simpa [luL] using hL (Fin.succ_lt_succ_iff.mp hij)
  · induction i using Fin.cases with
    | zero => simp [luL]
    | succ i => simpa [luL] using hL1 i
  · change j < i at hij
    induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [luU]
      | succ j => simpa [luU] using hU (Fin.succ_lt_succ_iff.mp hij)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero => simp [luL, luU]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [luL, luU, div_mul_cancel₀ _ h0]
      | succ j =>
        have hij := congrFun (congrFun hA i) j
        simp only [elimStep, of_apply, Matrix.mul_apply] at hij
        simp only [luL, luU, of_apply, Fin.cons_zero, Fin.cons_succ]
        rw [← hij]
        ring

 

@[book "thm:lu"]
theorem exists_isLU : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), NoExchange n A →
    ∃ L U, IsLU A L U
  | 0, A, _ => ⟨1, 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by ext i; exact i.elim0⟩
  | 1, A, _ => by
    refine ⟨1, A, fun i j h => ?_, fun i => one_apply_eq i, fun i j h => ?_,
      (Matrix.one_mul A).symm⟩
    · exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
    · exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  | n + 2, A, ⟨h0, h⟩ => by
    obtain ⟨L', U', hLU⟩ := exists_isLU (n + 1) (elimStep A) h
    exact ⟨_, _, isLU_step h0 hLU⟩

 
theorem det_unitLower {L : Matrix (Fin n) (Fin n) K} (hL : L.IsLowerTriangular)
    (h1 : ∀ i, L i i = 1) : L.det = 1 := by
  rw [det_of_isLowerTriangular L hL]
  simp [h1]

 
@[book "thm:lu"]
theorem isLU_unique {A L₁ U₁ L₂ U₂ : Matrix (Fin n) (Fin n) K} (hA : IsUnit A)
    (h₁ : IsLU A L₁ U₁) (h₂ : IsLU A L₂ U₂) : L₁ = L₂ ∧ U₁ = U₂ := by
  obtain ⟨hL₁, hL₁1, hU₁, hA₁⟩ := h₁
  obtain ⟨hL₂, hL₂1, hU₂, hA₂⟩ := h₂
  have dL₁ : IsUnit L₁.det := by rw [det_unitLower hL₁ hL₁1]; exact isUnit_one
  have dL₂ : IsUnit L₂.det := by rw [det_unitLower hL₂ hL₂1]; exact isUnit_one
  have dA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have dU₁ : IsUnit U₁.det := by
    rw [hA₁, det_mul, det_unitLower hL₁ hL₁1, one_mul] at dA
    exact dA
  let := invertibleOfIsUnitDet L₂ dL₂
  let := invertibleOfIsUnitDet U₁ dU₁
  
  set X := L₂⁻¹ * L₁ with hX
  have hXU : X = U₂ * U₁⁻¹ := by
    calc X = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv U₁ dU₁, Matrix.mul_one]
      _ = L₂⁻¹ * (L₂ * U₂) * U₁⁻¹ := by rw [← hA₁, hA₂]
      _ = U₂ * U₁⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul L₂ dL₂, Matrix.one_mul]
  have lowX : X.IsLowerTriangular :=
    (blockTriangular_inv_of_blockTriangular hL₂).mul hL₁
  have upX : X.IsUpperTriangular := by
    rw [hXU]
    exact hU₂.mul (blockTriangular_inv_of_blockTriangular hU₁)
  have offX : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact lowX (by simpa using h)
    · exact upX h
  have hL : L₁ = L₂ * X := by
    rw [hX, ← Matrix.mul_assoc, mul_nonsing_inv L₂ dL₂, Matrix.one_mul]
  have diagX : ∀ i, X i i = 1 := by
    intro i
    have := congrFun (congrFun hL i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [offX k i hk, mul_zero])
      (fun h => absurd (mem_univ i) h), hL₁1, hL₂1, one_mul] at this
    exact this.symm
  have X1 : X = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagX, one_apply_eq]
    · rw [offX i j hij, one_apply_ne hij]
  have hL12 : L₁ = L₂ := by rw [hL, X1, Matrix.mul_one]
  refine ⟨hL12, ?_⟩
  calc U₁ = L₂⁻¹ * (L₁ * U₁) := by rw [hL12, ← Matrix.mul_assoc, nonsing_inv_mul L₂ dL₂,
        Matrix.one_mul]
    _ = L₂⁻¹ * (L₂ * U₂) := by rw [← hA₁, hA₂]
    _ = U₂ := by rw [← Matrix.mul_assoc, nonsing_inv_mul L₂ dL₂, Matrix.one_mul]

 

@[book "def:permutation-matrix"]
def IsPermutationMatrix (P : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, P i = (1 : Matrix (Fin n) (Fin n) K) (σ i)

 
theorem isPermutationMatrix_iff (P : Matrix (Fin n) (Fin n) K) :
    IsPermutationMatrix P ↔ ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix K := by
  have key : ∀ σ : Equiv.Perm (Fin n), ∀ i j,
      σ.permMatrix K i j = (1 : Matrix (Fin n) (Fin n) K) (σ i) j := by
    intro σ i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, by ext i j; rw [h i, key]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun i => funext fun j => key σ i j⟩

 

theorem permMatrix_mul_eq (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin p) K) :
    σ.permMatrix K * A = A.submatrix σ id ∧ (σ.permMatrix K)ᵀ * σ.permMatrix K = 1 := by
  refine ⟨PEquiv.toMatrix_toPEquiv_mul σ A, ?_⟩
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

 

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
 

@[book "def:adjacency-matrix"]
def adjMat : Matrix V V ℕ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

omit [Fintype V] [DecidableEq V] in
 
theorem adjMat_eq : adjMat G = G.adjMatrix ℕ := by
  ext i j
  simp [adjMat, SimpleGraph.adjMatrix_apply]

omit [Fintype V] [DecidableEq V] in
 

theorem adjMatrix_apply' (i j : V) :
    G.adjMatrix ℕ i j = if G.Adj i j then 1 else 0 :=
  SimpleGraph.adjMatrix_apply G i j

 
@[book "thm:walks"]
theorem adjMatrix_pow_apply (k : ℕ) (i j : V) :
    (G.adjMatrix ℕ ^ k) i j = Fintype.card {w : G.Walk i j | w.length = k} :=
  G.adjMatrix_pow_apply_eq_card_walk k i j

end Math3.A1
```
-/

/-!
## A1 Chapter 4: Vector spaces and subspaces

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch04Spaces.lean) · 18 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 4 of the volume A1.

* `RealVectorSpace V` is the definition of the book: a set with an addition and a scalar
  multiple by real numbers that obey the eight rules of Chapter 1, in the order of the book.
  `RealVectorSpace.toModule` turns it into a Mathlib `Module ℝ V`, and
  `RealVectorSpace.ofModule` turns a module back into the eight rules. The first consequences
  (one zero, one negative, `0 v = 0`, `c 0 = 0`, `(-1) v = -v`) follow from the eight rules alone.
* `IsSubspace K S` says that the set `S` is the carrier of a Mathlib submodule. The subspace test
  turns this into three conditions: `0 ∈ S`, and `S` is closed under sums and multiples.
* `spanOf K w` is the set of the combinations of the vectors `w i`. It is `Submodule.span`, the
  smallest subspace that holds the vectors.
* `columnSpace A` and `nullSpace A` are the span of the columns and the kernel of `mulVecLin`.
* `FieldRules F` lists the rules of a field, and each Mathlib field obeys them.
* `subspaceSum U W` is the set of the sums `u + w`, which is `U ⊔ W`. The intersection is
  `U ⊓ W`. `IsDirectSum U W` says that each vector of `U + W` splits in one way only, and the
  criterion says that this holds when `U ⊓ W = ⊥`.
* Over the field `ZMod 2`, the Hamming code is the null space of a `3 × 7` matrix whose columns
  are the seven nonzero vectors of `(ZMod 2)³`. One error shows up as the column at its place.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Math3.A1.Ch01Vectors
import Math3.A1.Ch03Matrices

 

open Matrix Finset

namespace Math3.A1

 

 

@[book "def:vector-space"]
structure RealVectorSpace (V : Type*) where
   
  add : V → V → V
   
  smul : ℝ → V → V
   
  zero : V
   
  neg : V → V
  add_comm : ∀ u v, add u v = add v u
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_zero : ∀ v, add v zero = v
  add_neg : ∀ v, add v (neg v) = zero
  one_smul : ∀ v, smul 1 v = v
  mul_smul : ∀ (c d : ℝ) v, smul (c * d) v = smul c (smul d v)
  smul_add : ∀ (c : ℝ) u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ (c d : ℝ) v, smul (c + d) v = add (smul c v) (smul d v)

namespace RealVectorSpace

variable {V : Type*} (S : RealVectorSpace V)

theorem zero_add (v : V) : S.add S.zero v = v := by
  rw [S.add_comm, S.add_zero]

 
theorem eq_zero_of_add_self {u : V} (h : S.add u u = u) : u = S.zero := by
  calc u = S.add u (S.add u (S.neg u)) := by rw [S.add_neg, S.add_zero]
    _ = S.add (S.add u u) (S.neg u) := (S.add_assoc u u (S.neg u)).symm
    _ = S.zero := by rw [h, S.add_neg]

 

@[book "prop:zero-unique"]
theorem zero_unique {z : V} (hz : ∀ v, S.add v z = v) : z = S.zero ∧
    ∀ v w, S.add v w = S.zero → w = S.neg v := by
  refine ⟨?_, fun v w h => ?_⟩
  · calc z = S.add S.zero z := (S.zero_add z).symm
      _ = S.zero := hz S.zero
  · calc w = S.add w (S.add v (S.neg v)) := by rw [S.add_neg, S.add_zero]
      _ = S.add (S.add w v) (S.neg v) := (S.add_assoc w v (S.neg v)).symm
      _ = S.add (S.add v w) (S.neg v) := by rw [S.add_comm w v]
      _ = S.neg v := by rw [h, S.zero_add]

 
@[book "prop:scalar-rules"]
theorem scalar_rules (c : ℝ) (v : V) :
    S.smul 0 v = S.zero ∧ S.smul c S.zero = S.zero ∧ S.smul (-1) v = S.neg v := by
  have h0 : S.smul 0 v = S.zero := by
    apply S.eq_zero_of_add_self
    rw [← S.add_smul, _root_.add_zero]
  refine ⟨h0, ?_, ?_⟩
  · apply S.eq_zero_of_add_self
    rw [← S.smul_add, S.add_zero]
  · apply (S.zero_unique (z := S.zero) S.add_zero).2 v
    calc S.add v (S.smul (-1) v) = S.add (S.smul 1 v) (S.smul (-1) v) := by rw [S.one_smul]
      _ = S.zero := by rw [← S.add_smul, add_neg_cancel, h0]

 
@[reducible]
def toAddCommGroup : AddCommGroup V :=
  letI : Zero V := ⟨S.zero⟩
  letI : Add V := ⟨S.add⟩
  letI : Neg V := ⟨S.neg⟩
  { add_assoc := S.add_assoc
    zero_add := S.zero_add
    add_zero := S.add_zero
    add_comm := S.add_comm
    neg_add_cancel := fun v => by
      change S.add (S.neg v) v = S.zero
      rw [S.add_comm, S.add_neg]
    nsmul := nsmulRec
    zsmul := zsmulRec }

 

@[reducible]
def toModule : @Module ℝ V _ S.toAddCommGroup.toAddCommMonoid :=
  letI := S.toAddCommGroup
  { smul := S.smul
    one_smul := S.one_smul
    mul_smul := S.mul_smul
    smul_zero := fun c => (S.scalar_rules c S.zero).2.1
    smul_add := S.smul_add
    add_smul := S.add_smul
    zero_smul := fun v => (S.scalar_rules 0 v).1 }

 
def ofModule (V : Type*) [AddCommGroup V] [Module ℝ V] : RealVectorSpace V where
  add := (· + ·)
  smul := (· • ·)
  zero := 0
  neg := (- ·)
  add_comm := _root_.add_comm
  add_assoc := _root_.add_assoc
  add_zero := _root_.add_zero
  add_neg := add_neg_cancel
  one_smul := _root_.one_smul ℝ
  mul_smul c d v := (smul_smul c d v).symm
  smul_add := _root_.smul_add
  add_smul := _root_.add_smul

 

theorem toModule_ofModule :
    (letI := S.toAddCommGroup; letI := S.toModule
      ∀ (c : ℝ) (u v : V), u + v = S.add u v ∧ c • v = S.smul c v) ∧
    ∀ (W : Type*) [AddCommGroup W] [Module ℝ W] (c : ℝ) (u v : W),
      (ofModule W).add u v = u + v ∧ (ofModule W).smul c v = c • v :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

 

@[book "prop:function-space"]
theorem function_space (S : Type*) :
    ∃ T : RealVectorSpace (S → ℝ), ∀ (c : ℝ) (f g : S → ℝ),
      T.add f g = (fun s => f s + g s) ∧ T.smul c f = fun s => c * f s :=
  ⟨ofModule (S → ℝ), fun _ _ _ => ⟨rfl, rfl⟩⟩

end RealVectorSpace

 

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
 

@[book "def:subspace"]
def IsSubspace (S : Set V) : Prop :=
  ∃ W : Submodule K V, (W : Set V) = S

 

@[book "thm:subspace-test"]
theorem isSubspace_iff {S : Set V} :
    IsSubspace K S ↔ (0 : V) ∈ S ∧ (∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) ∧
      ∀ (c : K), ∀ v ∈ S, c • v ∈ S := by
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨W.zero_mem, fun _ hu _ hv => W.add_mem hu hv, fun c _ hv => W.smul_mem c hv⟩
  · rintro ⟨h0, hadd, hsmul⟩
    exact ⟨{ carrier := S
             add_mem' := fun hu hv => hadd _ hu _ hv
             zero_mem' := h0
             smul_mem' := fun c _ hv => hsmul c _ hv }, rfl⟩

 

theorem union_isSubspace_iff (U W : Submodule K V) :
    IsSubspace K ((U : Set V) ∪ W) ↔ U ≤ W ∨ W ≤ U := by
  constructor
  · intro h
    obtain ⟨-, hadd, -⟩ := isSubspace_iff.mp h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨u, huU, huW⟩ := IsConcreteLE.not_le_iff_exists.mp hne.1
    obtain ⟨w, hwW, hwU⟩ := IsConcreteLE.not_le_iff_exists.mp hne.2
    rcases hadd u (Or.inl huU) w (Or.inr hwW) with hs | hs
    · apply hwU
      simpa using U.sub_mem hs huU
    · apply huW
      simpa using W.sub_mem hs hwW
  · rintro (h | h)
    · exact ⟨W, (Set.union_eq_self_of_subset_left h).symm⟩
    · exact ⟨U, (Set.union_eq_self_of_subset_right h).symm⟩

 

theorem union_ne_univ (U W : Submodule K V) (hU : U ≠ ⊤) (hW : W ≠ ⊤) :
    (U : Set V) ∪ W ≠ Set.univ := by
  intro h
  have hs : IsSubspace K ((U : Set V) ∪ W) := ⟨⊤, by rw [h, Submodule.top_coe]⟩
  have hall : ∀ x : V, x ∈ U ∨ x ∈ W := fun x => by
    have hx : x ∈ (U : Set V) ∪ W := by rw [h]; exact Set.mem_univ x
    exact hx
  rcases (union_isSubspace_iff U W).mp hs with hle | hle
  · exact hW (eq_top_iff.mpr fun x _ => (hall x).elim (fun hx => hle hx) id)
  · exact hU (eq_top_iff.mpr fun x _ => (hall x).elim id (fun hx => hle hx))

 

variable (K) in
 

@[book "def:span-subspace"]
def spanOf {ι : Type*} [Fintype ι] (w : ι → V) : Set V :=
  {v | ∃ c : ι → K, ∑ i, c i • w i = v}

 
theorem spanOf_eq_span {ι : Type*} [Fintype ι] (w : ι → V) :
    spanOf K w = Submodule.span K (Set.range w) := by
  ext v
  exact (Submodule.mem_span_range_iff_exists_fun K).symm

 

@[book "thm:span-smallest"]
theorem span_smallest {ι : Type*} (w : ι → V) :
    (∀ i, w i ∈ Submodule.span K (Set.range w)) ∧
      ∀ W : Submodule K V, (∀ i, w i ∈ W) → Submodule.span K (Set.range w) ≤ W :=
  ⟨fun i => Submodule.subset_span ⟨i, rfl⟩,
    fun _ hW => Submodule.span_le.mpr (Set.range_subset_iff.mpr hW)⟩

 

variable {m n : ℕ}

 
@[book "def:column-space"]
def columnSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin m → K) :=
  Submodule.span K (Set.range A.col)

 

theorem mem_columnSpace_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (b ∈ columnSpace A ↔ ∃ x, A *ᵥ x = b) ∧ columnSpace A = LinearMap.range A.mulVecLin := by
  have h : columnSpace A = LinearMap.range A.mulVecLin := (Matrix.range_mulVecLin A).symm
  refine ⟨?_, h⟩
  rw [h]
  simp

 
@[book "def:null-space"]
def nullSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) :=
  LinearMap.ker A.mulVecLin

theorem mem_nullSpace_iff (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    x ∈ nullSpace A ↔ A *ᵥ x = 0 := by
  simp [nullSpace]

 

@[book "thm:null-space-subspace"]
theorem nullSpace_columnSpace_isSubspace (A : Matrix (Fin m) (Fin n) K) :
    IsSubspace K {x | A *ᵥ x = 0} ∧ IsSubspace K {b | ∃ x, A *ᵥ x = b} := by
  refine ⟨⟨LinearMap.ker A.mulVecLin, ?_⟩, ⟨LinearMap.range A.mulVecLin, ?_⟩⟩
  · ext x
    simp
  · ext b
    simp

 

 

@[book "def:subspace-sum"]
def subspaceSum (U W : Submodule K V) : Set V :=
  {v | ∃ u ∈ U, ∃ w ∈ W, u + w = v}

 
theorem subspaceSum_eq_sup (U W : Submodule K V) : subspaceSum U W = ↑(U ⊔ W) := by
  ext v
  simp [subspaceSum, Submodule.mem_sup]

 

@[book "prop:sum-intersection"]
theorem sum_intersection (U W : Submodule K V) :
    IsSubspace K (subspaceSum U W) ∧ IsSubspace K ((U : Set V) ∩ W) ∧
      (∀ X : Submodule K V, U ≤ X → W ≤ X → U ⊔ W ≤ X) ∧
      ∀ X : Submodule K V, X ≤ U → X ≤ W → X ≤ U ⊓ W := by
  exact ⟨⟨U ⊔ W, (subspaceSum_eq_sup U W).symm⟩, ⟨U ⊓ W, rfl⟩, fun _ hU hW => sup_le hU hW,
    fun _ hU hW => le_inf hU hW⟩

 

@[book "def:direct-sum-two"]
def IsDirectSum (U W : Submodule K V) : Prop :=
  ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W, u₁ + w₁ = u₂ + w₂ → u₁ = u₂ ∧ w₁ = w₂

 

@[book "thm:direct-sum-criterion"]
theorem isDirectSum_iff (U W : Submodule K V) :
    (IsDirectSum U W ↔ U ⊓ W = ⊥) ∧ (IsCompl U W ↔ U ⊓ W = ⊥ ∧ U ⊔ W = ⊤) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    have := h x hx.1 0 U.zero_mem 0 W.zero_mem x hx.2 (by simp)
    exact this.1
  · intro u₁ hu₁ u₂ hu₂ w₁ hw₁ w₂ hw₂ hsum
    have hx : u₁ - u₂ ∈ U ⊓ W := by
      refine Submodule.mem_inf.mpr ⟨U.sub_mem hu₁ hu₂, ?_⟩
      have : u₁ - u₂ = w₂ - w₁ := by
        rw [sub_eq_sub_iff_add_eq_add, hsum, add_comm]
      rw [this]
      exact W.sub_mem hw₂ hw₁
    rw [h, Submodule.mem_bot, sub_eq_zero] at hx
    subst hx
    exact ⟨rfl, add_left_cancel hsum⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]

 

 

@[book "def:field"]
def FieldRules (F : Type*) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] : Prop :=
  (∀ a b : F, a + b = b + a) ∧ (∀ a b c : F, (a + b) + c = a + (b + c)) ∧
    (∀ a b : F, a * b = b * a) ∧ (∀ a b c : F, (a * b) * c = a * (b * c)) ∧
    (∀ a b c : F, a * (b + c) = a * b + a * c) ∧ (0 : F) ≠ 1 ∧
    (∀ a : F, a + 0 = a) ∧ (∀ a : F, 1 * a = a) ∧ (∀ a : F, a + -a = 0) ∧
    ∀ a : F, a ≠ 0 → a * a⁻¹ = 1

 
theorem fieldRules_of_field (F : Type*) [Field F] : FieldRules F :=
  ⟨add_comm, add_assoc, mul_comm, mul_assoc, mul_add, zero_ne_one, add_zero, one_mul,
    add_neg_cancel, fun _ ha => mul_inv_cancel₀ ha⟩

 
theorem fieldRules_zmod_two : FieldRules (ZMod 2) ∧ (1 : ZMod 2) + 1 = 0 :=
  ⟨fieldRules_of_field _, rfl⟩

 

def hammingCheck : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j => if (j.val + 1).testBit i.val then 1 else 0

 

@[book "alg:hamming"]
theorem hamming_syndrome :
    IsSubspace (ZMod 2) {c : Fin 7 → ZMod 2 | hammingCheck *ᵥ c = 0} ∧
      (∀ c : Fin 7 → ZMod 2, hammingCheck *ᵥ c = 0 →
        ∀ j, hammingCheck *ᵥ (c + Pi.single j 1) = hammingCheck.col j) ∧
      Function.Injective hammingCheck.col ∧ ∀ j, hammingCheck.col j ≠ 0 := by
  refine ⟨(nullSpace_columnSpace_isSubspace hammingCheck).1, fun c hc j => ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, hc, zero_add, Matrix.mulVec_single_one]
  · decide
  · decide

end Math3.A1
```
-/

/-!
## A1 Chapter 5: Independence, basis and dimension

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch05Dimension.lean) · 21 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 5 of the volume A1.

* `LinIndep K v` says that only the trivial combination of the list `v` gives zero. It is
  Mathlib's `LinearIndependent` for a list indexed by `Fin n`.
* `exchange` is the exchange lemma: an independent list inside the span of `n` vectors has at
  most `n` vectors. The proof goes through Mathlib's `finrank`.
* `IsBasis K v` says that `v` is independent and spans the space. Two bases have the same length
  (`dimension_well_defined`), and that length is `dim K V`, which is Mathlib's `Module.finrank`.
* `IsFiniteDim K V` says that a finite list spans `V`; it is Mathlib's `Module.Finite`.
* `coords b x` lists the coordinates of `x` in the basis `b`.
* `rowSpace A` and `leftNullSpace A` complete the four subspaces of a matrix. The row space and
  the column space have the same dimension (`row_rank_eq_column_rank`).
* `stdBasis K n` is the list of the vectors `e i` of `K^n`.
* The dimension of a sum, the subspace bound and the count of `n` vectors in an `n`-dimensional
  space are Mathlib's results in the words of the book.
* `oddtown` is the Oddtown theorem of the exercises, proved by independence over `ZMod 2`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Math3.A1.Ch04Spaces

 

open Module Submodule

namespace Math3.A1

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

 

variable (K) in
 

@[book "def:linearly-independent"]
def LinIndep {n : ℕ} (v : Fin n → V) : Prop :=
  ∀ c : Fin n → K, ∑ i, c i • v i = 0 → ∀ i, c i = 0

 
theorem linIndep_iff {n : ℕ} (v : Fin n → V) : LinIndep K v ↔ LinearIndependent K v :=
  (Fintype.linearIndependent_iff).symm

 

@[book "prop:independence-criterion"]
theorem independence_criterion {n : ℕ} (v : Fin n → V) :
    ¬ LinIndep K v ↔ ∃ i, v i ∈ Submodule.span K (v '' (Set.univ \ {i})) := by
  rw [linIndep_iff, linearIndependent_iff_notMem_span]
  simp only [not_forall, not_not]

 

@[book "prop:add-vector"]
theorem add_vector {k : ℕ} {v : Fin k → V} {w : V} (hv : LinIndep K v)
    (hw : w ∉ Submodule.span K (Set.range v)) :
    LinIndep K (Fin.snoc v w : Fin (k + 1) → V) :=
  (linIndep_iff _).mpr (linearIndependent_finSnoc.mpr ⟨(linIndep_iff v).mp hv, hw⟩)

 
theorem sum_smul_col {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (c : Fin k → K) :
    ∑ j, c j • A.col j = A.mulVec c := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

 

@[book "prop:independence-test"]
theorem independence_test {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) :
    (LinIndep K A.col ↔ nullSpace A = ⊥) ∧ (LinIndep K A.col ↔ A.rank = k) := by
  constructor
  · constructor
    · intro h
      rw [eq_bot_iff]
      intro x hx
      rw [mem_nullSpace_iff] at hx
      rw [Submodule.mem_bot]
      funext j
      exact h x (by rw [sum_smul_col]; exact hx) j
    · intro h c hc j
      have hmem : c ∈ nullSpace A := by
        rw [mem_nullSpace_iff, ← sum_smul_col]
        exact hc
      rw [h, Submodule.mem_bot] at hmem
      simp [hmem]
  · rw [linIndep_iff, linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols,
      Fintype.card_fin]
    exact eq_comm

 

 
@[book "thm:exchange"]
theorem exchange {m n : ℕ} (u : Fin m → V) (w : Fin n → V) (hu : LinIndep K u)
    (hw : ∀ i, u i ∈ Submodule.span K (Set.range w)) : m ≤ n := by
  classical
  have h := linearIndependent_le_span' u ((linIndep_iff u).mp hu) (Set.range w)
    (Set.range_subset_iff.mpr hw)
  rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at h
  exact h.trans ((Fintype.card_range_le w).trans (Fintype.card_fin n).le)

 

variable (K) in
 
@[book "def:basis"]
def IsBasis {n : ℕ} (v : Fin n → V) : Prop :=
  LinIndep K v ∧ Submodule.span K (Set.range v) = ⊤

 
theorem IsBasis.exists_basis {n : ℕ} {v : Fin n → V} (h : IsBasis K v) :
    ∃ b : Basis (Fin n) K V, ⇑b = v :=
  ⟨Basis.mk ((linIndep_iff v).mp h.1) h.2.ge, Basis.coe_mk _ _⟩

variable (K V) in
 
@[book "def:finite-dimensional"]
def IsFiniteDim : Prop :=
  ∃ (n : ℕ) (v : Fin n → V), Submodule.span K (Set.range v) = ⊤

 
theorem isFiniteDim_iff : IsFiniteDim K V ↔ Module.Finite K V := by
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  rfl

 

@[book "prop:unique-combination"]
theorem unique_combination {n : ℕ} (v : Fin n → V) :
    IsBasis K v ↔ ∀ x : V, ∃! c : Fin n → K, ∑ i, c i • v i = x := by
  constructor
  · rintro ⟨hli, hsp⟩ x
    have hx : x ∈ Submodule.span K (Set.range v) := hsp ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    refine ⟨c, hc, fun d hd => ?_⟩
    funext i
    have h := hli (d - c) (by simp [sub_smul, Finset.sum_sub_distrib, hc, hd]) i
    simpa [sub_eq_zero] using h
  · intro h
    refine ⟨fun c hc i => ?_, ?_⟩
    · obtain ⟨c0, -, huniq⟩ := h 0
      have hc0 : c = 0 := (huniq c hc).trans (huniq 0 (by simp)).symm
      simp [hc0]
    · rw [eq_top_iff]
      intro x _
      obtain ⟨c, hc, -⟩ := h x
      exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c, hc⟩

 

@[book "thm:basis-exists"]
theorem basis_exists :
    (∀ s : Set V, Submodule.span K s = ⊤ → ∃ b ⊆ s,
        LinearIndepOn K id b ∧ Submodule.span K b = ⊤) ∧
    (∀ s : Set V, LinearIndepOn K id s → ∃ b, s ⊆ b ∧
        LinearIndepOn K id b ∧ Submodule.span K b = ⊤) := by
  constructor
  · intro s hs
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K s
    exact ⟨b, hbs, hli, hspan.trans hs⟩
  · intro s hs
    obtain ⟨b, -, hsb, hub, hli⟩ := exists_linearIndepOn_id_extension hs (Set.subset_univ s)
    refine ⟨b, hsb, hli, eq_top_iff.mpr ?_⟩
    rw [← Submodule.span_univ]
    exact Submodule.span_le.mpr hub

 

 
@[book "thm:dimension-well-defined"]
theorem dimension_well_defined {m n : ℕ} (u : Fin m → V) (w : Fin n → V) (hu : IsBasis K u)
    (hw : IsBasis K w) : m = n :=
  le_antisymm (exchange u w hu.1 fun i => by rw [hw.2]; exact Submodule.mem_top)
    (exchange w u hw.1 fun i => by rw [hu.2]; exact Submodule.mem_top)

variable (K V) in
 
@[book "def:dimension"]
noncomputable def dim : ℕ :=
  finrank K V

 
theorem dim_eq_of_isBasis {n : ℕ} {v : Fin n → V} (h : IsBasis K v) : dim K V = n := by
  obtain ⟨b, -⟩ := h.exists_basis
  simp [dim, finrank_eq_card_basis b]

 

@[book "prop:subspace-dimension"]
theorem subspace_dimension [FiniteDimensional K V] (W : Submodule K V) :
    dim K W ≤ dim K V ∧ (dim K W = dim K V → W = ⊤) :=
  ⟨Submodule.finrank_le W, Submodule.eq_top_of_finrank_eq⟩

 

@[book "cor:n-vectors-basis"]
theorem n_vectors_basis [FiniteDimensional K V] {n : ℕ} (hV : dim K V = n) (v : Fin n → V) :
    (LinIndep K v → IsBasis K v) ∧ (Submodule.span K (Set.range v) = ⊤ → IsBasis K v) := by
  have hc : Fintype.card (Fin n) = finrank K V := by simp [← hV, dim]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    exact ((linIndep_iff v).mp h).span_eq_top_of_card_eq_finrank' hc
  · intro h
    refine ⟨(linIndep_iff v).mpr ?_, h⟩
    exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hc

 

 

@[book "def:coordinates"]
noncomputable def coords {n : ℕ} (b : Basis (Fin n) K V) (x : V) : Fin n → K :=
  fun i => b.repr x i

 
theorem coords_spec {n : ℕ} (b : Basis (Fin n) K V) (x : V) :
    ∑ i, coords b x i • b i = x ∧ ∀ c : Fin n → K, ∑ i, c i • b i = x → c = coords b x := by
  refine ⟨b.sum_repr x, fun c hc => ?_⟩
  funext i
  rw [coords, ← hc, map_sum]
  simp [Finsupp.single_apply]

 

@[book "prop:coordinates-linear"]
theorem coordinates_linear {n : ℕ} (b : Basis (Fin n) K V) (x y : V) (c : K) :
    (coords b (x + y) = coords b x + coords b y ∧ coords b (c • x) = c • coords b x) ∧
      ∀ d : Fin n → K, ∃! z : V, coords b z = d := by
  refine ⟨⟨?_, ?_⟩, fun d => ?_⟩
  · funext i; simp [coords]
  · funext i; simp [coords]
  · refine ⟨∑ i, d i • b i, ((coords_spec b _).2 d rfl).symm, fun y hy => ?_⟩
    rw [← (coords_spec b y).1, hy]

 

variable (K) in
 

@[book "def:standard-basis"]
def stdBasis (n : ℕ) : Fin n → (Fin n → K) :=
  fun i => Pi.single i 1

 
theorem stdBasis_isBasis (n : ℕ) : IsBasis K (stdBasis K n) := by
  have h : stdBasis K n = ⇑(Pi.basisFun K (Fin n)) := by
    funext i
    simp [stdBasis]
  rw [h]
  exact ⟨(linIndep_iff _).mpr (Pi.basisFun K (Fin n)).linearIndependent,
    (Pi.basisFun K (Fin n)).span_eq⟩

theorem dim_fin_fun (n : ℕ) : dim K (Fin n → K) = n :=
  dim_eq_of_isBasis (stdBasis_isBasis n)

 

variable {m n : ℕ}

 
@[book "def:row-space"]
def rowSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range A)

 
theorem rowSpace_eq (A : Matrix (Fin m) (Fin n) K) : rowSpace A = columnSpace A.transpose := by
  simp [rowSpace, columnSpace, Matrix.col_def]

 

@[book "def:left-null-space"]
def leftNullSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin m → K) :=
  nullSpace A.transpose

theorem mem_leftNullSpace_iff (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) :
    y ∈ leftNullSpace A ↔ Matrix.vecMul y A = 0 := by
  simp [leftNullSpace, mem_nullSpace_iff, Matrix.mulVec_transpose]

 
@[book "thm:row-rank-column-rank"]
theorem row_rank_eq_column_rank (A : Matrix (Fin m) (Fin n) K) :
    finrank K (rowSpace A) = finrank K (columnSpace A) ∧
      finrank K (columnSpace A) = A.rank := by
  have hc : finrank K (columnSpace A) = A.rank := by
    rw [Matrix.rank, (mem_columnSpace_iff A 0).2]
  refine ⟨?_, hc⟩
  rw [hc, rowSpace_eq, ← A.rank_transpose]
  rw [Matrix.rank, (mem_columnSpace_iff A.transpose 0).2]

 

theorem four_subspaces (A : Matrix (Fin m) (Fin n) K) :
    finrank K (rowSpace A) = A.rank ∧ finrank K (columnSpace A) = A.rank ∧
      A.rank + finrank K (nullSpace A) = n ∧ A.rank + finrank K (leftNullSpace A) = m := by
  obtain ⟨h1, h2⟩ := row_rank_eq_column_rank A
  refine ⟨h1.trans h2, h2, ?_, ?_⟩
  · exact rank_add_finrank_ker A
  · rw [← A.rank_transpose]
    exact rank_add_finrank_ker A.transpose

 

 

@[book "thm:dimension-of-sum"]
theorem dimension_of_sum [FiniteDimensional K V] (U W : Submodule K V) :
    dim K ↥(U ⊔ W) + dim K ↥(U ⊓ W) = dim K U + dim K W :=
  Submodule.finrank_sup_add_finrank_inf_eq U W

 

theorem matrix_rank_add_le (A B : Matrix (Fin m) (Fin n) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  unfold Matrix.rank
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

 

 

theorem oddtown (club : Fin m → Finset (Fin n)) (hodd : ∀ i, (club i).card % 2 = 1)
    (heven : ∀ i j, i ≠ j → (club i ∩ club j).card % 2 = 0) : m ≤ n := by
  classical
  let v : Fin m → (Fin n → ZMod 2) := fun i k => if k ∈ club i then 1 else 0
  have hdot : ∀ i j, ∑ k, v i k * v j k = ((club i ∩ club j).card : ZMod 2) := by
    intro i j
    simp only [v, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    congr 2
    ext a
    simp
  have hcast : ∀ k : ℕ, (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := fun k => by
    rw [ZMod.natCast_mod]
  have hli : LinIndep (ZMod 2) v := by
    intro c hc j
    have h := congrArg (fun x : Fin n → ZMod 2 => ∑ k, x k * v j k) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] at h
    simp only [Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    simp only [mul_assoc, ← Finset.mul_sum, hdot] at h
    rw [Finset.sum_eq_single j] at h
    · rw [hcast, Finset.inter_self, hodd] at h
      simpa using h
    · intro i _ hij
      rw [hcast, heven i j hij]
      simp
    · simp
  have := exchange v (stdBasis (ZMod 2) n) hli fun i => by
    rw [(stdBasis_isBasis n).2]
    exact Submodule.mem_top
  exact this

end Math3.A1
```
-/

/-!
## A1 Chapter 6: Linear maps

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch06LinearMaps.lean) · 31 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 6 of the volume A1.

* `IsLinear K T` says that a function `T : V → W` keeps sums and scalar multiples. Such a
  function is a Mathlib `LinearMap`, and from then on the module works with `V →ₗ[K] W`.
* `kernel T` and `image T` are the sets of the book. They are the carriers of `LinearMap.ker T`
  and `LinearMap.range T`, so they are subspaces, and `T` is injective when the kernel is `{0}`.
* `nullity T` and `rankOf T` are the dimensions of the kernel and the image. The rank-nullity
  theorem says that they add up to the dimension of `V`.
* `matrixOf T` is the matrix of a linear map `Kⁿ → Kᵐ`, column by column, and it equals
  `LinearMap.toMatrix' T`. `matrixIn b c T` is the matrix in the bases `b` and `c`, and it equals
  `LinearMap.toMatrix b c T`. The matrix of a composition is the product.
* `changeOfBasis b b'` holds the coordinates of the new basis `b'` in the old basis `b`. The
  matrices of one operator in two bases are similar, and `Similar` is an equivalence relation
  that keeps the trace and the rank.
* `IsIsomorphism T` says that `T` is bijective. Spaces of finite dimension are isomorphic exactly
  when they have the same dimension. The invertible matrix theorem lists seven equivalent
  statements for a square matrix.
* `homog v` gives homogeneous coordinates, and `affineMatrix A t` is the matrix of the affine map
  `v ↦ A v + t`. In Lean the extra coordinate has the index `Sum.inr ()`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.A1.Ch03Matrices
import Math3.A1.Ch04Spaces

 

open Matrix Module

namespace Math3.A1

section Maps

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

 

variable (K) in
 

@[book "def:linear-map"]
def IsLinear (T : V → W) : Prop :=
  (∀ u v, T (u + v) = T u + T v) ∧ ∀ (c : K) v, T (c • v) = c • T v

 
theorem isLinear_iff_isLinearMap (T : V → W) : IsLinear K T ↔ IsLinearMap K T :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.map_add, h.map_smul⟩⟩

 
theorem isLinear_linearMap (T : V →ₗ[K] W) : IsLinear K T :=
  ⟨T.map_add, T.map_smul⟩

 
def IsLinear.toLinearMap {T : V → W} (h : IsLinear K T) : V →ₗ[K] W where
  toFun := T
  map_add' := h.1
  map_smul' := h.2

 

@[book "prop:linear-map-rules"]
theorem IsLinear.rules {T : V → W} (h : IsLinear K T) :
    T 0 = 0 ∧ (∀ v, T (-v) = -T v) ∧
      ∀ (n : ℕ) (c : Fin n → K) (v : Fin n → V), T (∑ i, c i • v i) = ∑ i, c i • T (v i) := by
  refine ⟨h.toLinearMap.map_zero, h.toLinearMap.map_neg, fun n c v => ?_⟩
  change h.toLinearMap (∑ i, c i • v i) = ∑ i, c i • h.toLinearMap (v i)
  simp only [map_sum, map_smul]

 
@[book "prop:composition-linear"]
theorem IsLinear.comp {S : W → U} {T : V → W} (hS : IsLinear K S) (hT : IsLinear K T) :
    IsLinear K (S ∘ T) :=
  ⟨fun u v => by simp only [Function.comp_apply, hT.1, hS.1],
    fun c v => by simp only [Function.comp_apply, hT.2, hS.2]⟩

 

@[book "prop:map-from-basis"]
theorem existsUnique_linearMap_basis {n : ℕ} (b : Basis (Fin n) K V) (w : Fin n → W) :
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i :=
  ⟨b.constr K w, fun i => b.constr_basis K w i,
    fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩

 

 
@[book "def:kernel"]
def kernel (T : V →ₗ[K] W) : Set V :=
  {v | T v = 0}

 
theorem kernel_eq_ker (T : V →ₗ[K] W) : kernel T = (LinearMap.ker T : Set V) := by
  ext v
  simp [kernel]

 
@[book "def:image"]
def image (T : V →ₗ[K] W) : Set W :=
  {w | ∃ v, T v = w}

 
theorem image_eq_range (T : V →ₗ[K] W) : image T = (LinearMap.range T : Set W) := by
  ext w
  simp [image]

 

@[book "prop:kernel-image-subspaces"]
theorem isSubspace_kernel_image (T : V →ₗ[K] W) :
    IsSubspace K (kernel T) ∧ IsSubspace K (image T) :=
  ⟨⟨LinearMap.ker T, (kernel_eq_ker T).symm⟩, ⟨LinearMap.range T, (image_eq_range T).symm⟩⟩

 
@[book "prop:kernel-injective"]
theorem injective_iff_kernel_eq (T : V →ₗ[K] W) :
    Function.Injective T ↔ kernel T = {0} := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h
    ext v
    simp only [kernel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨h v, fun hv => hv ▸ T.map_zero⟩
  · intro h v hv
    have hk : v ∈ kernel T := hv
    rw [h] at hk
    exact hk

 

@[book "prop:fibers"]
theorem apply_eq_iff_sub_mem_kernel (T : V →ₗ[K] W) {v₀ : V} {w : W} (h : T v₀ = w) (v : V) :
    T v = w ↔ v - v₀ ∈ kernel T := by
  simp only [kernel, Set.mem_ofPred_eq, map_sub, h, sub_eq_zero]

 

 
@[book "def:rank-of-map"]
noncomputable def rankOf (T : V →ₗ[K] W) : ℕ :=
  finrank K (LinearMap.range T)

 
@[book "def:nullity"]
noncomputable def nullity (T : V →ₗ[K] W) : ℕ :=
  finrank K (LinearMap.ker T)

 

@[book "thm:rank-nullity-maps"]
theorem finrank_eq_finrank_ker_add_finrank_range [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K V = nullity T + rankOf T := by
  rw [nullity, rankOf, add_comm, LinearMap.finrank_range_add_finrank_ker]

 

@[book "cor:dimension-bounds"]
theorem finrank_le_of_injective_of_surjective [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] W) :
    (Function.Injective T → finrank K V ≤ finrank K W) ∧
      (Function.Surjective T → finrank K W ≤ finrank K V) := by
  refine ⟨fun h => LinearMap.finrank_le_finrank_of_injective h, fun h => ?_⟩
  have hr := LinearMap.finrank_range_le T
  rwa [LinearMap.range_eq_top.mpr h, finrank_top] at hr

 

@[book "cor:injective-iff-surjective"]
theorem injective_iff_surjective_of_finrank_eq [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] W) (h : finrank K V = finrank K W) :
    Function.Injective T ↔ Function.Surjective T :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

 

variable {m n p : ℕ}

 

def matrixOf (T : (Fin n → K) →ₗ[K] (Fin m → K)) : Matrix (Fin m) (Fin n) K :=
  fun i j => T (Pi.single j 1) i

 
theorem matrixOf_eq_toMatrix' (T : (Fin n → K) →ₗ[K] (Fin m → K)) :
    matrixOf T = LinearMap.toMatrix' T := by
  ext i j
  rw [LinearMap.toMatrix'_apply, matrixOf]

 

@[book "thm:matrix-of-map"]
theorem matrixOf_spec (T : (Fin n → K) →ₗ[K] (Fin m → K)) :
    (∀ x, T x = matrixOf T *ᵥ x) ∧
      ∀ A : Matrix (Fin m) (Fin n) K, (∀ x, T x = A *ᵥ x) → A = matrixOf T := by
  refine ⟨fun x => ?_, fun A hA => ?_⟩
  · rw [matrixOf_eq_toMatrix', ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  · have hT : Matrix.toLin' A = T := LinearMap.ext fun x => by rw [Matrix.toLin'_apply, hA]
    rw [matrixOf_eq_toMatrix', ← hT, LinearMap.toMatrix'_toLin']

 

@[book "def:matrix-of-map"]
noncomputable def matrixIn (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (T : V →ₗ[K] W) :
    Matrix (Fin m) (Fin n) K :=
  fun i j => c.repr (T (b j)) i

 
theorem matrixIn_eq_toMatrix (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (T : V →ₗ[K] W) :
    matrixIn b c T = LinearMap.toMatrix b c T := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

 

@[book "prop:matrix-coordinates"]
theorem repr_apply_eq_mulVec (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (T : V →ₗ[K] W)
    (v : V) : ⇑(c.repr (T v)) = matrixIn b c T *ᵥ ⇑(b.repr v) := by
  rw [matrixIn_eq_toMatrix, LinearMap.toMatrix_mulVec_repr]

 

@[book "thm:composition-matrix"]
theorem matrixIn_comp (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (d : Basis (Fin p) K U)
    (S : W →ₗ[K] U) (T : V →ₗ[K] W) :
    matrixIn b d (S ∘ₗ T) = matrixIn c d S * matrixIn b c T := by
  simp only [matrixIn_eq_toMatrix, LinearMap.toMatrix_comp b c d]

 

 

@[book "def:change-of-basis-matrix"]
noncomputable def changeOfBasis (b b' : Basis (Fin n) K V) : Matrix (Fin n) (Fin n) K :=
  fun i j => b.repr (b' j) i

 
theorem changeOfBasis_eq_toMatrix (b b' : Basis (Fin n) K V) :
    changeOfBasis b b' = b.toMatrix b' := by
  ext i j
  rw [Basis.toMatrix_apply]
  rfl

 

@[book "prop:change-of-coordinates"]
theorem changeOfBasis_spec (b b' : Basis (Fin n) K V) (v : V) :
    ⇑(b.repr v) = changeOfBasis b b' *ᵥ ⇑(b'.repr v) ∧
      changeOfBasis b b' * changeOfBasis b' b = 1 := by
  refine ⟨?_, ?_⟩
  · have h := repr_apply_eq_mulVec b' b LinearMap.id v
    have hm : matrixIn b' b (LinearMap.id : V →ₗ[K] V) = changeOfBasis b b' := by
      ext i j
      rfl
    rw [hm] at h
    exact h
  · rw [changeOfBasis_eq_toMatrix, changeOfBasis_eq_toMatrix, Basis.toMatrix_mul_toMatrix_flip]

 

@[book "thm:change-of-basis"]
theorem matrixIn_changeOfBasis (b b' : Basis (Fin n) K V) (T : V →ₗ[K] V) :
    matrixIn b' b' T = (changeOfBasis b b')⁻¹ * matrixIn b b T * changeOfBasis b b' := by
  have hinv : (changeOfBasis b b')⁻¹ = changeOfBasis b' b := by
    rw [changeOfBasis_eq_toMatrix, changeOfBasis_eq_toMatrix]
    exact Matrix.inv_eq_left_inv (b'.toMatrix_mul_toMatrix_flip b)
  rw [hinv, changeOfBasis_eq_toMatrix, changeOfBasis_eq_toMatrix, matrixIn_eq_toMatrix,
    matrixIn_eq_toMatrix, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

 

@[book "def:similar"]
def Similar (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P ∧ B = P⁻¹ * A * P

 

@[book "prop:similar-equivalence"]
theorem similar_equivalence : Equivalence (Similar (K := K) (n := n)) where
  refl A := ⟨1, isUnit_one, by simp⟩
  symm := by
    rintro A B ⟨P, hP, rfl⟩
    have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    refine ⟨P⁻¹, (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det P hd), ?_⟩
    rw [Matrix.nonsing_inv_nonsing_inv P hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P hd, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hd,
      Matrix.mul_one]
  trans := by
    rintro A B C ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, hP.mul hQ, ?_⟩
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]

 
@[book "prop:similar-trace"]
theorem Similar.trace_rank_eq {A B : Matrix (Fin n) (Fin n) K} (h : Similar A B) :
    B.trace = A.trace ∧ B.rank = A.rank := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  constructor
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hd,
      Matrix.mul_one]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det P _ hd,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det P hd)]

 

 

@[book "def:isomorphism"]
def IsIsomorphism (T : V →ₗ[K] W) : Prop :=
  Function.Bijective T

 

@[book "prop:inverse-linear"]
theorem IsIsomorphism.exists_inverse {T : V →ₗ[K] W} (h : IsIsomorphism T) :
    ∃ S : W →ₗ[K] V, S ∘ₗ T = LinearMap.id ∧ T ∘ₗ S = LinearMap.id := by
  let e := LinearEquiv.ofBijective T h
  refine ⟨e.symm.toLinearMap, LinearMap.ext fun v => ?_, LinearMap.ext fun w => ?_⟩
  · exact e.symm_apply_apply v
  · exact e.apply_symm_apply w

 

@[book "thm:isomorphic-iff-dimension"]
theorem exists_isomorphism_iff [FiniteDimensional K V] [FiniteDimensional K W] :
    (∃ T : V →ₗ[K] W, IsIsomorphism T) ↔ finrank K V = finrank K W := by
  rw [← FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq]
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨LinearEquiv.ofBijective T hT⟩
  · rintro ⟨e⟩
    exact ⟨e.toLinearMap, e.bijective⟩

end Maps

 

section Invertible

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

 

@[book "thm:invertible-matrix"]
theorem invertible_matrix_tfae (A : Matrix (Fin n) (Fin n) K) :
    [IsUnit A, ∀ x, A *ᵥ x = 0 → x = 0, LinearIndependent K A.col,
      Submodule.span K (Set.range A.col) = ⊤, A.rank = n, rref A = 1,
      ∃ l : List (RowOp n K), A = (l.map RowOp.toMatrix).prod].TFAE := by
  have h0 := invertible_tfae A
  have hsurj : Submodule.span K (Set.range A.col) = ⊤ ↔ IsUnit A := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top, ← Matrix.mulVec_surjective_iff_isUnit]
    rfl
  tfae_have 1 ↔ 2 := h0.out 1 2
  tfae_have 1 ↔ 6 := h0.out 1 3
  tfae_have 1 ↔ 7 := h0.out 1 4
  tfae_have 1 ↔ 3 := Matrix.linearIndependent_col_iff_isUnit.symm
  tfae_have 1 ↔ 4 := hsurj.symm
  tfae_have 4 ↔ 5 := by
    rw [Matrix.rank, ← Matrix.range_mulVecLin]
    constructor
    · intro h
      rw [h, finrank_top, Module.finrank_fin_fun]
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fin_fun]
  tfae_finish

end Invertible

 

section Graphics

variable {K : Type*} [Field K] {n : ℕ}

 

@[book "def:homogeneous-coordinates"]
def homog (v : Fin n → K) : Fin n ⊕ Unit → K :=
  Sum.elim v fun _ => 1

 

def affineMatrix (A : Matrix (Fin n) (Fin n) K) (t : Fin n → K) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
  Matrix.fromBlocks A (Matrix.of fun i _ => t i) 0 1

 

@[book "prop:affine-matrix"]
theorem affineMatrix_spec (A B : Matrix (Fin n) (Fin n) K) (t s v : Fin n → K) :
    affineMatrix A t *ᵥ homog v = homog (A *ᵥ v + t) ∧
      affineMatrix A t * affineMatrix B s = affineMatrix (A * B) (A *ᵥ s + t) := by
  constructor
  · rw [affineMatrix, homog, Matrix.fromBlocks_mulVec]
    ext (i | i)
    · simp [homog, Matrix.mulVec, dotProduct]
    · simp [homog]
  · rw [affineMatrix, affineMatrix, affineMatrix, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp
    · simp

end Graphics

 

section Exercises

variable {K : Type*} [Field K] {m n p : ℕ}

 
theorem rank_mul_le_min (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (A * B).rank ≤ min A.rank B.rank :=
  Matrix.rank_mul_le A B

 

theorem sylvester_rank (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    A.rank + B.rank ≤ (A * B).rank + n := by
  simpa using Matrix.rank_mul_ge A B

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 

theorem comp_eigen_swap (S : W →ₗ[K] V) (T : V →ₗ[K] W) {c : K} (hc : c ≠ 0) {v : V}
    (hv : v ≠ 0) (h : S (T v) = c • v) : T v ≠ 0 ∧ T (S (T v)) = c • T v := by
  refine ⟨fun h0 => ?_, by rw [h, map_smul]⟩
  rw [h0, map_zero] at h
  exact hv ((smul_eq_zero.mp h.symm).resolve_left hc)

end Exercises

end Math3.A1
```
-/

/-!
## A1 Chapter 7: Determinants

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch07Determinants.lean) · 25 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 7 of the volume A1. A square matrix over a
field `K` is `A : Matrix (Fin n) (Fin n) K`, and its determinant is Mathlib's `Matrix.det`.

* The axioms: `IsDetLike f` says that `f` is linear in each row, is zero when two rows are equal,
  and takes the value 1 at `I`. `isDetLike_iff` shows that `Matrix.det` is the only such function.
* Elimination: `RowOp.detFactor` is the factor by which one row operation multiplies the
  determinant, and `det_eq_of_rowOps` computes `det A` from the pivots of an echelon form.
* The sign of a permutation is `(-1)` to the number of its `inversions`, and the determinant is
  the sum over all permutations of the signed products.
* Cofactors: `minor` and `cofactor`, the expansion along any row or column, and the recursive
  algorithm `cofactorDet`, which gives `Matrix.det`.
* The product rule, the adjugate, Cramer's rule, and the volume: the map `x ↦ A x` multiplies the
  volume of each set by `|det A|`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Math3.A1.Ch03Matrices

 

open Matrix Finset Equiv

namespace Math3.A1

variable {K : Type*} [Field K] {n : ℕ}

 

 

@[book "def:parallelepiped"]
def parallelepipedOf (v : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ x = ∑ i, t i • v i}

 
theorem parallelepipedOf_eq (v : Fin n → Fin n → ℝ) : parallelepipedOf v = parallelepiped v := by
  ext x
  rw [mem_parallelepiped_iff]
  simp only [parallelepipedOf, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨fun i => (ht i).1, fun i => (ht i).2⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, fun i => ⟨h0 i, h1 i⟩, rfl⟩

 

 

@[book "def:determinant"]
structure IsDetLike (D : Matrix (Fin n) (Fin n) K → K) : Prop where
   
  add_row : ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (u v : Fin n → K),
    D (A.updateRow i (u + v)) = D (A.updateRow i u) + D (A.updateRow i v)
   
  smul_row : ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (c : K) (u : Fin n → K),
    D (A.updateRow i (c • u)) = c * D (A.updateRow i u)
   
  eq_rows : ∀ (A : Matrix (Fin n) (Fin n) K) (i j : Fin n), i ≠ j → A i = A j → D A = 0
   
  one : D 1 = 1

 
theorem isDetLike_det : IsDetLike (Matrix.det : Matrix (Fin n) (Fin n) K → K) where
  add_row A i u v := det_updateRow_add A i u v
  smul_row A i c u := det_updateRow_smul A i c u
  eq_rows _ _ _ hij h := det_zero_of_row_eq hij h
  one := det_one

namespace IsDetLike

variable {D : Matrix (Fin n) (Fin n) K → K}

 
def toAlternatingMap (hD : IsDetLike D) : (Fin n → K) [⋀^Fin n]→ₗ[K] K where
  toFun v := D (Matrix.of v)
  map_update_add' v i x y := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    exact hD.add_row (Matrix.of v) i x y
  map_update_smul' v i c x := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    exact hD.smul_row (Matrix.of v) i c x
  map_eq_zero_of_eq' v i j h hij := hD.eq_rows (Matrix.of v) i j hij h

end IsDetLike

 

@[book "thm:det-unique"]
theorem isDetLike_iff (D : Matrix (Fin n) (Fin n) K → K) : IsDetLike D ↔ D = Matrix.det := by
  refine ⟨fun hD => ?_, fun h => h ▸ isDetLike_det⟩
  have key := hD.toAlternatingMap.eq_smul_basis_det (Pi.basisFun K (Fin n))
  have h1 : Matrix.of ⇑(Pi.basisFun K (Fin n)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    rw [of_apply, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  funext A
  have h : hD.toAlternatingMap (fun i => A i) =
      hD.toAlternatingMap ⇑(Pi.basisFun K (Fin n)) * A.det := by
    conv_lhs => rw [key]
    rw [smul_apply, Pi.basisFun_det_apply, smul_eq_mul]
    rfl
  change D A = D (Matrix.of ⇑(Pi.basisFun K (Fin n))) * A.det at h
  rw [h, h1, hD.one, one_mul]

 

@[book "prop:axiom-consequences"]
theorem det_axiom_consequences (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hij : i ≠ j)
    (c : K) :
    (A i = 0 → A.det = 0) ∧ (A.submatrix (Equiv.swap i j) id).det = -A.det ∧
      (A.updateRow i (A i + c • A j)).det = A.det := by
  refine ⟨fun h => det_eq_zero_of_row_eq_zero i (fun k => by simp [h]), ?_,
    det_updateRow_add_smul_self A hij c⟩
  rw [det_permute, Perm.sign_swap hij]
  simp

 

 
@[book "prop:triangular-det"]
theorem det_triangular (A : Matrix (Fin n) (Fin n) K) :
    (A.IsUpperTriangular → A.det = ∏ i, A i i) ∧ (A.IsLowerTriangular → A.det = ∏ i, A i i) :=
  ⟨det_of_isUpperTriangular, det_of_isLowerTriangular A⟩

 

def RowOp.detFactor : RowOp n K → K
  | .swap i j => if i = j then 1 else -1
  | .scale _ c _ => c
  | .addMul _ _ _ _ => 1

theorem RowOp.det_toMatrix (e : RowOp n K) : e.toMatrix.det = e.detFactor := by
  cases e with
  | swap i j =>
    rw [toMatrix, detFactor, Matrix.swap, det_permutation, Perm.sign_swap']
    split_ifs <;> simp
  | scale i c _ =>
    rw [toMatrix, detFactor, rowScale, det_diagonal, Fintype.prod_pi_mulSingle']
  | addMul i j c hij =>
    rw [toMatrix, detFactor, det_transvection_of_ne _ _ hij]

theorem RowOp.detFactor_ne_zero (e : RowOp n K) : e.detFactor ≠ 0 := by
  cases e with
  | swap i j => rw [detFactor]; split_ifs <;> simp
  | scale _ c hc => exact hc
  | addMul _ _ _ _ => exact one_ne_zero

 
theorem RowOp.det_apply (e : RowOp n K) (A : Matrix (Fin n) (Fin n) K) :
    (e.apply A).det = e.detFactor * A.det := by
  rw [apply, det_mul, det_toMatrix]

 
theorem det_listProd_mul (l : List (RowOp n K)) (A : Matrix (Fin n) (Fin n) K) :
    ((l.map RowOp.toMatrix).prod * A).det = (l.map RowOp.detFactor).prod * A.det := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, det_mul, ih, RowOp.det_toMatrix,
      List.map_cons, List.prod_cons, mul_assoc]

 

@[book "thm:det-elimination"]
theorem det_eq_of_rowOps (l : List (RowOp n K)) (A U : Matrix (Fin n) (Fin n) K)
    (hU : (l.map RowOp.toMatrix).prod * A = U) (hT : U.IsUpperTriangular) :
    A.det = ((l.map RowOp.detFactor).prod)⁻¹ * ∏ i, U i i := by
  have h0 : (l.map RowOp.detFactor).prod ≠ 0 :=
    List.prod_ne_zero (by simp [RowOp.detFactor_ne_zero])
  rw [← det_of_isUpperTriangular hT, ← hU, det_listProd_mul, inv_mul_cancel_left₀ h0]

 
@[book "thm:det-invertible"]
theorem isUnit_iff_det_ne_zero (A : Matrix (Fin n) (Fin n) K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

 

 
def inversions (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ σ p.2 < σ p.1}

theorem sign_eq_signAux (σ : Perm (Fin n)) : Perm.sign σ = Perm.signAux σ := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Perm.sign_mul, Perm.signAux_mul, ih, Perm.sign_swap hxy, Perm.signAux_swap hxy]

theorem signAux_eq_neg_one_pow (σ : Perm (Fin n)) :
    Perm.signAux σ = (-1) ^ (inversions σ).card := by
  rw [Perm.signAux, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  refine Finset.card_nbij' (fun x => (x.2, x.1)) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Perm.mem_finPairsLT] at hx
    simp only [inversions, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hx.1, lt_of_le_of_ne hx.2 (fun h => hx.1.ne' (σ.injective h))⟩
  · intro p hp
    simp only [inversions, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Perm.mem_finPairsLT]
    exact ⟨hp.1, hp.2.le⟩
  · intro x _
    rfl
  · intro p _
    rfl

 

@[book "def:permutation-sign"]
def permSign (σ : Perm (Fin n)) : ℤ :=
  (-1) ^ (inversions σ).card

 
theorem permSign_eq_sign (σ : Perm (Fin n)) : permSign σ = (Perm.sign σ : ℤ) := by
  rw [permSign, sign_eq_signAux, signAux_eq_neg_one_pow]
  simp

 
@[book "lem:sign-exchange"]
theorem permSign_mul_swap (σ : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    permSign (σ * Equiv.swap i j) = -permSign σ := by
  rw [permSign_eq_sign, permSign_eq_sign, Perm.sign_mul, Perm.sign_swap hij]
  push_cast
  ring

 
@[book "thm:det-formula"]
theorem det_eq_sum_perm (A : Matrix (Fin n) (Fin n) K) :
    A.det = ∑ σ : Perm (Fin n), (permSign σ : K) * ∏ i, A i (σ i) := by
  rw [← det_transpose, det_apply']
  simp [transpose_apply, permSign_eq_sign]

 

@[book "thm:det-formula"]
theorem isDetLike_sum_perm :
    IsDetLike (fun A : Matrix (Fin n) (Fin n) K =>
      ∑ σ : Perm (Fin n), (permSign σ : K) * ∏ i, A i (σ i)) := by
  have h : (fun A : Matrix (Fin n) (Fin n) K =>
      ∑ σ : Perm (Fin n), (permSign σ : K) * ∏ i, A i (σ i)) = Matrix.det :=
    funext fun A => (det_eq_sum_perm A).symm
  rw [h]
  exact isDetLike_det

 
@[book "prop:det-transpose"]
theorem det_transpose' (A : Matrix (Fin n) (Fin n) K) : Aᵀ.det = A.det :=
  det_transpose A

 

 

@[book "def:minor"]
def minor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) : K :=
  (A.submatrix i.succAbove j.succAbove).det

 
@[book "def:cofactor"]
def cofactor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) : K :=
  (-1) ^ (i + j : ℕ) * minor A i j

 

@[book "prop:cofactor-expansion"]
theorem det_eq_sum_cofactor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) :
    A.det = ∑ k, A i k * cofactor A i k ∧ A.det = ∑ k, A k j * cofactor A k j := by
  constructor
  · rw [det_succ_row A i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cofactor, minor]
    ring
  · rw [det_succ_column A j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cofactor, minor]
    ring

 
@[book "alg:det-cofactor"]
def cofactorDet : (n : ℕ) → Matrix (Fin n) (Fin n) K → K
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      (-1) ^ (j : ℕ) * A 0 j * cofactorDet n (A.submatrix Fin.succ j.succAbove)

 
@[book "alg:det-cofactor"]
theorem cofactorDet_eq_det : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), cofactorDet n A = A.det
  | 0, A => by simp [cofactorDet]
  | n + 1, A => by
    rw [cofactorDet, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cofactorDet_eq_det n]

 

 
@[book "thm:det-product"]
theorem det_mul_and_inv (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).det = A.det * B.det ∧ A⁻¹.det = (A.det)⁻¹ := by
  refine ⟨det_mul A B, ?_⟩
  rw [det_nonsing_inv, Ring.inverse_eq_inv']

 

 

@[book "def:adjugate"]
def adjugateOf (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => cofactor A j i

 
theorem adjugateOf_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : adjugateOf A = adjugate A := by
  ext i j
  rw [adjugateOf, of_apply, adjugate_fin_succ_eq_det_submatrix, cofactor, minor]

 
@[book "prop:adjugate"]
theorem mul_adjugateOf (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    A * adjugateOf A = A.det • 1 ∧ adjugateOf A * A = A.det • 1 ∧
      (A.det ≠ 0 → A⁻¹ = (A.det)⁻¹ • adjugateOf A) := by
  rw [adjugateOf_eq]
  refine ⟨mul_adjugate A, adjugate_mul A, fun _ => ?_⟩
  rw [Matrix.inv_def]
  simp [Ring.inverse_eq_inv']

 

@[book "cor:cramer"]
theorem mulVec_eq_iff_cramer {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0)
    (b x : Fin n → K) : A *ᵥ x = b ↔ ∀ i, x i = (A.updateCol i b).det / A.det := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hx : (fun i => (A.updateCol i b).det / A.det) = (A.det)⁻¹ • cramer A b := by
    ext i
    rw [Pi.smul_apply, cramer_apply, smul_eq_mul, div_eq_inv_mul]
  constructor
  · rintro rfl i
    have := det_smul_inv_mulVec_eq_cramer A (A *ᵥ x) hu
    rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec] at this
    have h := congrFun hx i
    rw [h, ← this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hA]
  · intro h
    have : x = (A.det)⁻¹ • cramer A b := by
      rw [← hx]
      exact funext h
    rw [this, mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]

 

 

@[book "thm:det-volume"]
theorem volume_image_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (s : Set (Fin n → ℝ)) :
    MeasureTheory.volume (Matrix.toLin' A '' s) =
      ENNReal.ofReal |A.det| * MeasureTheory.volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']

 
@[book "thm:det-volume"]
theorem volume_parallelepipedOf_cols (A : Matrix (Fin n) (Fin n) ℝ) :
    MeasureTheory.volume (parallelepipedOf fun j => A.col j) = ENNReal.ofReal |A.det| := by
  have h : (parallelepipedOf fun j => A.col j) =
      Matrix.toLin' A '' parallelepiped (Pi.basisFun ℝ (Fin n)) := by
    rw [parallelepipedOf_eq, image_parallelepiped]
    congr 1
    funext j
    ext i
    simp [Pi.basisFun_apply, Matrix.toLin'_apply]
  have hbox : parallelepiped (Pi.basisFun ℝ (Fin n)) = Set.Icc 0 1 := by
    rw [parallelepiped_basis_eq]
    ext x
    simp [Set.mem_Icc, Pi.le_def, forall_and]
  rw [h, volume_image_mulVec, hbox, Real.volume_Icc_pi]
  simp

 
@[book "thm:det-volume"]
theorem volume_parallelepipedOf_rows (A : Matrix (Fin n) (Fin n) ℝ) :
    MeasureTheory.volume (parallelepipedOf fun i => A i) = ENNReal.ofReal |A.det| := by
  have h := volume_parallelepipedOf_cols Aᵀ
  rw [det_transpose] at h
  simpa [Matrix.col, Matrix.transpose_transpose] using h

 

 
theorem det_vandermonde' (x : Fin n → K) :
    (vandermonde x).det = ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i) :=
  det_vandermonde x

 
theorem det_eq_zero_of_skew_odd (A : Matrix (Fin n) (Fin n) K) (hA : Aᵀ = -A) (hn : Odd n)
    (h2 : (2 : K) ≠ 0) : A.det = 0 := by
  have h : A.det = -A.det := by
    conv_lhs => rw [← det_transpose, hA, det_neg, Fintype.card_fin, hn.neg_one_pow]
    ring
  have : (2 : K) * A.det = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

 
theorem det_smul' (A : Matrix (Fin n) (Fin n) K) (c : K) : (c • A).det = c ^ n * A.det := by
  rw [det_smul, Fintype.card_fin]

 
theorem det_blockTriangular' {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin p) (Fin q) K) (D : Matrix (Fin q) (Fin q) K) :
    (fromBlocks A B 0 D).det = A.det * D.det :=
  det_fromBlocks_zero₂₁ A B D

end Math3.A1
```
-/

/-!
## A1 Chapter 8: Eigenvalues and eigenvectors

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch08Eigenvalues.lean) · 29 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 8 of the volume A1. A square matrix over a
field `K` is `A : Matrix (Fin n) (Fin n) K`, and vectors are functions `Fin n → K`.

* `IsEigenvector A v` and `IsEigenvalue A c` are the notions of the book. They agree with
  Mathlib's `Module.End.HasEigenvector` and `Module.End.HasEigenvalue` for the map of `A`.
* `charPoly A` is `det (X I - A)`, which equals Mathlib's `Matrix.charpoly`. Its roots are the
  eigenvalues, its coefficients are signed sums of principal minors, and similar matrices share
  it. `traceOf A` is the sum of the diagonal entries.
* `eigenspace A c` is the null space of `A - c I`. Eigenvectors for distinct eigenvalues are
  independent, and so are bases of distinct eigenspaces put together.
* `IsDiagonalizable A` says `A = P D P⁻¹` with `D` diagonal. The criterion: a basis of
  eigenvectors, or eigenspaces whose dimensions add up to `n`. `algMult` and `geomMult` are the
  two multiplicities, and the geometric one is at most the algebraic one.
* Complex eigenvalues: the trace and the determinant are their sum and product, they come in
  conjugate pairs for a real matrix, and a `2 × 2` real matrix has a real form.
* Recurrences `u (k + 1) = A u k` and two-term recurrences, the Rayleigh quotient `eigRayleigh A x`,
  and the convergence of the power method.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Topology.Instances.Matrix
import Math3.A1.Ch01Vectors
import Math3.A1.Ch05Dimension
import Math3.A1.Ch06LinearMaps
import Math3.A1.Ch07Determinants

 

open Matrix Polynomial Module Finset Filter Topology

namespace Math3.A1

variable {K : Type*} [Field K] {n : ℕ}

 

 

@[book "def:eigenvector"]
def IsEigenvector (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Prop :=
  v ≠ 0 ∧ ∃ c : K, A *ᵥ v = c • v

 

@[book "def:eigenvalue"]
def IsEigenvalue (A : Matrix (Fin n) (Fin n) K) (c : K) : Prop :=
  ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = c • v

 
theorem isEigenvector_iff (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    IsEigenvector A v ↔ ∃ c, Module.End.HasEigenvector (toLin' A) c v := by
  simp only [IsEigenvector, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    toLin'_apply]
  exact ⟨fun ⟨h0, c, hc⟩ => ⟨c, hc, h0⟩, fun ⟨c, hc, h0⟩ => ⟨h0, c, hc⟩⟩

 
theorem isEigenvalue_iff (A : Matrix (Fin n) (Fin n) K) (c : K) :
    IsEigenvalue A c ↔ Module.End.HasEigenvalue (toLin' A) c := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨by rwa [Module.End.mem_eigenspace_iff, toLin'_apply], hv⟩)
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨hm, h0⟩ := Module.End.hasEigenvector_iff.mp hv
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hm
    exact ⟨v, h0, hm⟩

 
theorem smul_one_sub_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) K) (c : K)
    (v : Fin n → K) : (c • (1 : Matrix (Fin n) (Fin n) K) - A) *ᵥ v = 0 ↔ A *ᵥ v = c • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

 
@[book "prop:eig-zero-singular"]
theorem isEigenvalue_zero_iff (A : Matrix (Fin n) (Fin n) K) :
    IsEigenvalue A 0 ↔ ¬IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff]
  simp [IsEigenvalue]

 
theorem pow_mulVec_of_eigen {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {c : K}
    (h : A *ᵥ v = c • v) (k : ℕ) : (A ^ k) *ᵥ v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

 

@[book "prop:eig-powers"]
theorem eig_powers {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {c : K} (hv : v ≠ 0)
    (h : A *ᵥ v = c • v) (d : K) :
    (∀ k : ℕ, 1 ≤ k → (A ^ k) *ᵥ v = c ^ k • v) ∧
      (A + d • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ v = (c + d) • v ∧
      (IsUnit A → c ≠ 0 ∧ A⁻¹ *ᵥ v = c⁻¹ • v) := by
  refine ⟨fun k _ => pow_mulVec_of_eigen h k, ?_, fun hA => ?_⟩
  · rw [add_mulVec, smul_mulVec, one_mulVec, h, add_smul]
  · have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
    have hinv : A⁻¹ *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul A hd, one_mulVec]
    have hc : c ≠ 0 := by
      rintro rfl
      rw [h, zero_smul, mulVec_zero] at hinv
      exact hv hinv.symm
    refine ⟨hc, ?_⟩
    rw [h, mulVec_smul] at hinv
    calc A⁻¹ *ᵥ v = c⁻¹ • c • A⁻¹ *ᵥ v := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • v := by rw [hinv]

 

 

@[book "def:characteristic-polynomial"]
noncomputable def charPoly (A : Matrix (Fin n) (Fin n) K) : K[X] :=
  ((X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) - A.map C).det

 
theorem charPoly_eq_charpoly (A : Matrix (Fin n) (Fin n) K) : charPoly A = A.charpoly := by
  rw [charPoly, Matrix.charpoly]
  congr 1
  ext i j
  rw [charmatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Matrix.one_apply_ne h]

 
theorem charPoly_eval (A : Matrix (Fin n) (Fin n) K) (c : K) :
    (charPoly A).eval c = (c • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
  rw [charPoly_eq_charpoly, eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal]

theorem charPoly_monic (A : Matrix (Fin n) (Fin n) K) : (charPoly A).Monic := by
  rw [charPoly_eq_charpoly]
  exact charpoly_monic A

 

@[book "thm:eigenvalue-root"]
theorem isEigenvalue_iff_eval_charPoly (A : Matrix (Fin n) (Fin n) K) (c : K) :
    IsEigenvalue A c ↔ (charPoly A).eval c = 0 := by
  rw [charPoly_eval, ← exists_mulVec_eq_zero_iff]
  simp only [smul_one_sub_mulVec_eq_zero_iff, IsEigenvalue]

 

@[book "def:trace"]
def traceOf (A : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i, A i i

 
theorem traceOf_eq_trace (A : Matrix (Fin n) (Fin n) K) : traceOf A = A.trace :=
  rfl

 

def principalMinorSum (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : K :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
    (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det

 

@[book "prop:eig-charpoly-coefficients"]
theorem charPoly_coefficients (A : Matrix (Fin n) (Fin n) K) :
    charPoly A = ∑ k ∈ range (n + 1), C ((-1) ^ k * principalMinorSum A k) * X ^ (n - k) ∧
      (charPoly A).Monic ∧ (charPoly A).natDegree = n ∧
      (1 ≤ n → (charPoly A).coeff (n - 1) = -A.trace) ∧
      (charPoly A).eval 0 = (-1) ^ n * A.det := by
  have hdeg : (charPoly A).natDegree = n := by
    rw [charPoly_eq_charpoly, charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨?_, charPoly_monic A, hdeg, fun hn => ?_, ?_⟩
  · ext j
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hj : j ≤ n
    · have h := charpoly_coeff_eq_sum_minors A (n - j) (by simp)
      simp only [Fintype.card_fin, Nat.sub_sub_self hj] at h
      rw [charPoly_eq_charpoly, h, Finset.sum_eq_single (n - j)]
      · split_ifs with h' <;> first | omega | rw [principalMinorSum]
      · intro k hk hne
        rw [mem_range] at hk
        split_ifs with h' <;> first | rfl | omega
      · intro hn
        rw [mem_range] at hn
        omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      split_ifs with h' <;> first | rfl | omega
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [charPoly_eq_charpoly, trace_eq_neg_charpoly_coeff, Fintype.card_fin, neg_neg]
  · rw [charPoly_eval, zero_smul, zero_sub, det_neg, Fintype.card_fin]

 

@[book "cor:eig-at-most-n"]
theorem card_eigenvalues_le (A : Matrix (Fin n) (Fin n) K) (s : Finset K)
    (hs : ∀ c ∈ s, IsEigenvalue A c) : s.card ≤ n := by
  classical
  have hsub : s ⊆ (charPoly A).roots.toFinset := by
    intro c hc
    rw [Multiset.mem_toFinset, mem_roots (charPoly_monic A).ne_zero, IsRoot.def,
      ← isEigenvalue_iff_eval_charPoly]
    exact hs c hc
  calc s.card ≤ (charPoly A).roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card (charPoly A).roots := Multiset.toFinset_card_le _
    _ ≤ (charPoly A).natDegree := card_roots' _
    _ = n := (charPoly_coefficients A).2.2.1

 
@[book "prop:eig-triangular"]
theorem isEigenvalue_triangular_iff (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsUpperTriangular ∨ A.IsLowerTriangular) (c : K) :
    IsEigenvalue A c ↔ ∃ i, A i i = c := by
  have hdiag : ∀ i, (c • (1 : Matrix (Fin n) (Fin n) K) - A) i i = c - A i i := by
    intro i
    simp
  have hdet : (c • (1 : Matrix (Fin n) (Fin n) K) - A).det = ∏ i, (c - A i i) := by
    simp_rw [← hdiag]
    rw [smul_one_eq_diagonal]
    rcases hA with hA | hA
    · exact det_of_isUpperTriangular ((blockTriangular_diagonal _).sub hA)
    · exact det_of_isLowerTriangular _ ((blockTriangular_diagonal _).sub hA)
  rw [isEigenvalue_iff_eval_charPoly, charPoly_eval, hdet, prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

 

@[book "prop:similar-charpoly"]
theorem similar_charPoly (A P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P) :
    charPoly (P⁻¹ * A * P) = charPoly A ∧
      (∀ c, IsEigenvalue (P⁻¹ * A * P) c ↔ IsEigenvalue A c) ∧
      (P⁻¹ * A * P).trace = A.trace ∧ (P⁻¹ * A * P).det = A.det := by
  have hc : charPoly (P⁻¹ * A * P) = charPoly A := by
    rw [charPoly_eq_charpoly, charPoly_eq_charpoly]
    have := charpoly_units_conj' hP.unit A
    rwa [hP.unit_spec] at this
  refine ⟨hc, fun c => ?_, (Similar.trace_rank_eq ⟨P, hP, rfl⟩).1, ?_⟩
  · rw [isEigenvalue_iff_eval_charPoly, isEigenvalue_iff_eval_charPoly, hc]
  · have hd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
    have h1 := det_nonsing_inv_mul_det P hd
    rw [det_mul, det_mul]
    linear_combination A.det * h1

 

 

@[book "def:eigenspace"]
def eigenspace (A : Matrix (Fin n) (Fin n) K) (c : K) : Submodule K (Fin n → K) :=
  nullSpace (A - c • (1 : Matrix (Fin n) (Fin n) K))

theorem mem_eigenspace_iff (A : Matrix (Fin n) (Fin n) K) (c : K) (v : Fin n → K) :
    v ∈ eigenspace A c ↔ A *ᵥ v = c • v := by
  rw [eigenspace, mem_nullSpace_iff, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

 
theorem eigenspace_eq (A : Matrix (Fin n) (Fin n) K) (c : K) :
    eigenspace A c = Module.End.eigenspace (toLin' A) c := by
  ext v
  rw [mem_eigenspace_iff, Module.End.mem_eigenspace_iff, toLin'_apply]

theorem isEigenvalue_iff_eigenspace_ne_bot (A : Matrix (Fin n) (Fin n) K) (c : K) :
    IsEigenvalue A c ↔ eigenspace A c ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  simp only [mem_eigenspace_iff, IsEigenvalue]
  exact ⟨fun ⟨v, h0, h⟩ => ⟨v, h, h0⟩, fun ⟨v, h, h0⟩ => ⟨v, h0, h⟩⟩

 

@[book "thm:eigenvectors-independent"]
theorem eigenvectors_independent {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (v : Fin k → Fin n → K) (c : Fin k → K) (hc : Function.Injective c)
    (hv : ∀ i, v i ≠ 0 ∧ A *ᵥ v i = c i • v i) : LinIndep K v := by
  rw [linIndep_iff]
  refine Module.End.eigenvectors_linearIndependent' (toLin' A) c hc v fun i => ?_
  rw [Module.End.hasEigenvector_iff, ← eigenspace_eq, mem_eigenspace_iff]
  exact ⟨(hv i).2, (hv i).1⟩

 
theorem eq_zero_of_sum_mem_eigenspace {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) K)
    (c : ι → K) (hc : Function.Injective c) (w : ι → Fin n → K)
    (hw : ∀ i, w i ∈ eigenspace A (c i)) (hsum : ∑ i, w i = 0) (i : ι) : w i = 0 := by
  classical
  have hind : iSupIndep fun j => eigenspace A (c j) := by
    have h := (Module.End.eigenspaces_iSupIndep (toLin' A)).comp hc
    convert h using 1
    funext j
    exact eigenspace_eq A (c j)
  have hd := (iSupIndep_def.mp hind) i
  have hwi : w i = -∑ j ∈ univ.erase i, w j := by
    rw [eq_neg_iff_add_eq_zero, add_sum_erase _ _ (mem_univ i), hsum]
  refine Submodule.disjoint_def.mp hd (w i) (hw i) ?_
  rw [hwi]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (ne_of_mem_erase hj) (hw j))

 
theorem linearIndependent_sigma_eigenspace {ι : Type*} [Finite ι]
    (A : Matrix (Fin n) (Fin n) K) (c : ι → K) (hc : Function.Injective c) {m : ι → ℕ}
    (b : ∀ i, Basis (Fin (m i)) K (eigenspace A (c i))) :
    LinearIndependent K (fun p : Σ i, Fin (m i) => (b p.1 p.2 : Fin n → K)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  rw [Fintype.sum_sigma] at hg
  have hw := eq_zero_of_sum_mem_eigenspace A c hc (fun i => ∑ j, g ⟨i, j⟩ • (b i j : Fin n → K))
    (fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b i j).2) hg
  obtain ⟨i, j⟩ := p
  have h0 : ∑ j, g ⟨i, j⟩ • b i j = 0 := by
    apply Subtype.ext
    simpa using hw i
  exact Fintype.linearIndependent_iff.mp (b i).linearIndependent (fun j => g ⟨i, j⟩) h0 j

 
theorem sum_finrank_eigenspace_le {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) K)
    (c : ι → K) (hc : Function.Injective c) :
    ∑ i, finrank K (eigenspace A (c i)) ≤ n := by
  have h := (linearIndependent_sigma_eigenspace A c hc
    fun i => Module.finBasis K (eigenspace A (c i))).fintype_card_le_finrank
  simpa [Fintype.card_sigma] using h

 

@[book "prop:eig-union-independent"]
theorem eig_union_independent {k : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : Fin k → K)
    (hc : Function.Injective c) {m : Fin k → ℕ}
    (b : ∀ i, Basis (Fin (m i)) K (eigenspace A (c i))) :
    LinearIndependent K (fun p : Σ i, Fin (m i) => (b p.1 p.2 : Fin n → K)) ∧
      ∑ i, finrank K (eigenspace A (c i)) ≤ n :=
  ⟨linearIndependent_sigma_eigenspace A c hc b, sum_finrank_eigenspace_le A c hc⟩

 

 

@[book "def:diagonalizable"]
def IsDiagonalizable (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P D : Matrix (Fin n) (Fin n) K, IsUnit P ∧ D.IsDiag ∧ A = P * D * P⁻¹

 
theorem eq_mul_mul_inv_iff (A P D : Matrix (Fin n) (Fin n) K) (hP : IsUnit P) :
    A = P * D * P⁻¹ ↔ A * P = P * D := by
  have hd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, nonsing_inv_mul P hd, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, mul_nonsing_inv P hd, Matrix.mul_one]

 
theorem mul_eq_mul_diagonal_iff (A P : Matrix (Fin n) (Fin n) K) (d : Fin n → K) :
    A * P = P * diagonal d ↔ ∀ j, A *ᵥ P.col j = d j • P.col j := by
  constructor
  · intro h j
    funext i
    have := congrFun (congrFun h i) j
    rw [mul_diagonal, Matrix.mul_apply] at this
    change ∑ k, A i k * P k j = d j * P i j
    rw [this, mul_comm]
  · intro h
    ext i j
    have := congrFun (h j) i
    change ∑ k, A i k * P k j = d j * P i j at this
    rw [mul_diagonal, Matrix.mul_apply, this, mul_comm]

 
def ofCols (v : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => v j i

 
theorem isUnit_of_linIndep_cols (P : Matrix (Fin n) (Fin n) K) (h : LinIndep K P.col) :
    IsUnit P := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx, hPx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  rw [← sum_smul_col] at hPx
  exact hx (funext (h x hPx))

 
theorem isBasis_cols_of_isUnit (P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P) :
    IsBasis K P.col :=
  ((n_vectors_basis (dim_fin_fun n) P.col).1
    ((linIndep_iff _).mpr (linearIndependent_cols_of_isUnit hP)))

 
theorem isDiagonalizable_of_isBasis (A : Matrix (Fin n) (Fin n) K) (v : Fin n → Fin n → K)
    (hb : IsBasis K v) (hv : ∀ i, IsEigenvector A (v i)) : IsDiagonalizable A := by
  choose d hd using fun i => (hv i).2
  have hP : IsUnit (ofCols v) := isUnit_of_linIndep_cols _ hb.1
  refine ⟨ofCols v, diagonal d, hP, isDiag_diagonal d, ?_⟩
  rw [eq_mul_mul_inv_iff _ _ _ hP, mul_eq_mul_diagonal_iff]
  exact hd

section Criterion

variable [DecidableEq K]

 
noncomputable def eigenvalues (A : Matrix (Fin n) (Fin n) K) : Finset K :=
  (charPoly A).roots.toFinset

theorem mem_eigenvalues (A : Matrix (Fin n) (Fin n) K) (c : K) :
    c ∈ eigenvalues A ↔ IsEigenvalue A c := by
  rw [eigenvalues, Multiset.mem_toFinset, mem_roots (charPoly_monic A).ne_zero, IsRoot.def,
    isEigenvalue_iff_eval_charPoly]

omit [DecidableEq K] in
 
theorem finrank_eigenspace_eq_zero {A : Matrix (Fin n) (Fin n) K} {c : K}
    (h : ¬IsEigenvalue A c) : finrank K (eigenspace A c) = 0 := by
  rw [isEigenvalue_iff_eigenspace_ne_bot, not_not] at h
  rw [h, finrank_bot]

 
theorem sum_finrank_eigenvalues_le (A : Matrix (Fin n) (Fin n) K) :
    ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) ≤ n := by
  rw [← sum_coe_sort]
  exact sum_finrank_eigenspace_le A (fun c : eigenvalues A => (c : K)) Subtype.val_injective

 

theorem le_sum_finrank_of_isBasis (A : Matrix (Fin n) (Fin n) K) (v : Fin n → Fin n → K)
    (hb : IsBasis K v) (hv : ∀ i, IsEigenvector A (v i)) :
    n ≤ ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) := by
  choose d hd using fun i => (hv i).2
  have hli : LinearIndependent K v := (linIndep_iff v).mp hb.1
  have hmem : ∀ i ∈ (univ : Finset (Fin n)), d i ∈ eigenvalues A := fun i _ =>
    (mem_eigenvalues A (d i)).mpr ⟨v i, (hv i).1, hd i⟩
  have hcard := card_eq_sum_card_fiberwise hmem
  rw [card_univ, Fintype.card_fin] at hcard
  refine hcard.le.trans (sum_le_sum fun c _ => ?_)
  let w : {i // d i = c} → eigenspace A c := fun i =>
    ⟨v i, by have h := hd i; rw [i.2] at h; rwa [mem_eigenspace_iff]⟩
  have hw : LinearIndependent K w := by
    apply LinearIndependent.of_comp (eigenspace A c).subtype
    exact hli.comp _ Subtype.val_injective
  have := hw.fintype_card_le_finrank
  rwa [Fintype.card_subtype] at this

 
theorem exists_isBasis_of_sum_finrank (A : Matrix (Fin n) (Fin n) K)
    (h : ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) = n) :
    ∃ v : Fin n → Fin n → K, IsBasis K v ∧ ∀ i, IsEigenvector A (v i) := by
  let b := fun c : eigenvalues A => Module.finBasis K (eigenspace A (c : K))
  have hli := linearIndependent_sigma_eigenspace A (fun c : eigenvalues A => (c : K))
    Subtype.val_injective b
  have hcard : Fintype.card (Σ c : eigenvalues A, Fin (finrank K (eigenspace A (c : K)))) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [sum_coe_sort (eigenvalues A) fun c => finrank K (eigenspace A c), h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin n → Fin n → K := fun i => (b (e i).1 (e i).2 : Fin n → K)
  have hv : LinIndep K v := (linIndep_iff v).mpr (hli.comp e e.injective)
  refine ⟨v, (n_vectors_basis (dim_fin_fun n) v).1 hv, fun i => ?_⟩
  refine ⟨((linIndep_iff v).mp hv).ne_zero i, (e i).1, ?_⟩
  exact (mem_eigenspace_iff A _ _).mp (b (e i).1 (e i).2).2

 

@[book "thm:diagonalizable-criterion"]
theorem diagonalizable_criterion (A : Matrix (Fin n) (Fin n) K) :
    [IsDiagonalizable A, ∃ v : Fin n → Fin n → K, IsBasis K v ∧ ∀ i, IsEigenvector A (v i),
        ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) = n].TFAE ∧
      ∀ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K), IsBasis K P.col →
        (∀ j, A *ᵥ P.col j = d j • P.col j) → IsUnit P ∧ A = P * diagonal d * P⁻¹ := by
  refine ⟨?_, fun P d hb hd => ?_⟩
  · tfae_have 1 → 2 := by
      rintro ⟨P, D, hP, hD, hA⟩
      rw [← hD.diagonal_diag, eq_mul_mul_inv_iff _ _ _ hP, mul_eq_mul_diagonal_iff] at hA
      have hb := isBasis_cols_of_isUnit P hP
      refine ⟨P.col, hb, fun i => ⟨((linIndep_iff _).mp hb.1).ne_zero i, _, hA i⟩⟩
    tfae_have 2 → 1 := fun ⟨v, hb, hv⟩ => isDiagonalizable_of_isBasis A v hb hv
    tfae_have 2 → 3 := fun ⟨v, hb, hv⟩ =>
      le_antisymm (sum_finrank_eigenvalues_le A) (le_sum_finrank_of_isBasis A v hb hv)
    tfae_have 3 → 2 := exists_isBasis_of_sum_finrank A
    tfae_finish
  · have hP := isUnit_of_linIndep_cols P hb.1
    exact ⟨hP, (eq_mul_mul_inv_iff _ _ _ hP).mpr ((mul_eq_mul_diagonal_iff A P d).mpr hd)⟩

end Criterion

 

@[book "cor:distinct-eigenvalues"]
theorem isDiagonalizable_of_distinct (A : Matrix (Fin n) (Fin n) K) (c : Fin n → K)
    (hc : Function.Injective c) (h : ∀ i, IsEigenvalue A (c i)) : IsDiagonalizable A := by
  choose v hv using h
  have hli := eigenvectors_independent A v c hc hv
  exact isDiagonalizable_of_isBasis A v ((n_vectors_basis (dim_fin_fun n) v).1 hli)
    fun i => ⟨(hv i).1, c i, (hv i).2⟩

 

 

@[book "def:algebraic-multiplicity"]
noncomputable def algMult (A : Matrix (Fin n) (Fin n) K) (c : K) : ℕ :=
  (charPoly A).rootMultiplicity c

 
theorem pow_dvd_charPoly_iff (A : Matrix (Fin n) (Fin n) K) (c : K) (m : ℕ) :
    (X - C c) ^ m ∣ charPoly A ↔ m ≤ algMult A c :=
  (le_rootMultiplicity_iff (charPoly_monic A).ne_zero).symm

 

@[book "def:geometric-multiplicity"]
noncomputable def geomMult (A : Matrix (Fin n) (Fin n) K) (c : K) : ℕ :=
  finrank K (eigenspace A c)

 
theorem geomMult_eq (A : Matrix (Fin n) (Fin n) K) (c : K) :
    geomMult A c = n - (A - c • (1 : Matrix (Fin n) (Fin n) K)).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (A - c • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin
  rw [finrank_fin_fun] at h
  rw [geomMult, eigenspace, nullSpace, Matrix.rank]
  omega

 

@[book "thm:multiplicity-bound"]
theorem multiplicity_bound {A : Matrix (Fin n) (Fin n) K} {c : K} (h : IsEigenvalue A c) :
    1 ≤ geomMult A c ∧ geomMult A c ≤ algMult A c := by
  refine ⟨?_, ?_⟩
  · rw [isEigenvalue_iff_eigenspace_ne_bot] at h
    rw [Nat.one_le_iff_ne_zero, geomMult]
    exact fun h0 => h (Submodule.finrank_eq_zero.mp h0)
  · rw [geomMult, algMult, eigenspace_eq, charPoly_eq_charpoly, ← charpoly_toLin']
    exact LinearMap.finrank_eigenspace_le _ _

 

@[book "cor:eig-diagonalizable-multiplicities"]
theorem isDiagonalizable_iff_multiplicities {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (c : Fin k → K) (hc : Function.Injective c) (m : Fin k → ℕ)
    (hp : charPoly A = ∏ i, (X - C (c i)) ^ m i) :
    IsDiagonalizable A ↔ ∀ i, geomMult A (c i) = m i := by
  classical
  
  have halg : ∀ i, algMult A (c i) = m i := by
    intro i
    have hsplit : charPoly A = (X - C (c i)) ^ m i * ∏ j ∈ univ.erase i, (X - C (c j)) ^ m j := by
      rw [hp, mul_prod_erase univ (fun j => (X - C (c j)) ^ m j) (mem_univ i)]
    have hne : ∀ j ∈ univ.erase i, c i - c j ≠ 0 := fun j hj =>
      sub_ne_zero.mpr fun h => ne_of_mem_erase hj (hc h).symm
    have hroot : ¬IsRoot (∏ j ∈ univ.erase i, (X - C (c j)) ^ m j) (c i) := by
      rw [IsRoot.def, eval_prod, prod_eq_zero_iff]
      rintro ⟨j, hj, h0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at h0
      exact hne j hj (pow_eq_zero_iff'.mp h0).1
    rw [algMult, hsplit, rootMultiplicity_mul, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hroot, add_zero]
    rw [← hsplit]
    exact (charPoly_monic A).ne_zero
  
  have hle : ∀ i, geomMult A (c i) ≤ m i := by
    intro i
    by_cases h : IsEigenvalue A (c i)
    · rw [← halg i]
      exact (multiplicity_bound h).2
    · rw [geomMult, finrank_eigenspace_eq_zero h]
      exact Nat.zero_le _
  
  have hsum : ∑ i, m i = n := by
    have h := (charPoly_coefficients A).2.2.1
    rw [hp, natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (c i)).pow (m i)] at h
    simpa [natDegree_pow, natDegree_X_sub_C] using h
  
  have hsub : eigenvalues A ⊆ univ.image c := by
    intro x hx
    rw [mem_eigenvalues, isEigenvalue_iff_eval_charPoly, hp, eval_prod, prod_eq_zero_iff] at hx
    obtain ⟨i, _, h0⟩ := hx
    rw [eval_pow, eval_sub, eval_X, eval_C] at h0
    exact mem_image.mpr ⟨i, mem_univ i, (sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1).symm⟩
  have hgeom : ∑ x ∈ eigenvalues A, finrank K (eigenspace A x) = ∑ i, geomMult A (c i) := by
    rw [sum_subset hsub fun x _ hx => finrank_eigenspace_eq_zero
      ((mem_eigenvalues A x).not.mp hx), sum_image fun i _ j _ h => hc h]
    rfl
  have hcrit : IsDiagonalizable A ↔ ∑ x ∈ eigenvalues A, finrank K (eigenspace A x) = n :=
    (diagonalizable_criterion A).1.out 1 3
  have key := sum_eq_sum_iff_of_le (s := univ) fun i _ => hle i
  rw [hsum] at key
  rw [hcrit, hgeom]
  exact key.trans ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩

 

 

@[book "thm:trace-det-eigenvalues"]
theorem trace_det_eigenvalues (A : Matrix (Fin n) (Fin n) ℂ) :
    (charPoly A).roots.sum = A.trace ∧ (charPoly A).roots.prod = A.det := by
  rw [charPoly_eq_charpoly]
  exact ⟨(trace_eq_sum_roots_charpoly A).symm, (det_eq_prod_roots_charpoly A).symm⟩

 

@[book "prop:eig-conjugate"]
theorem eig_conjugate (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) (c : ℂ) (hv : v ≠ 0)
    (h : A.map (↑) *ᵥ v = c • v) :
    star v ≠ 0 ∧ A.map (↑) *ᵥ star v = star c • star v := by
  refine ⟨fun h0 => hv (star_eq_zero.mp h0), ?_⟩
  funext i
  have hi := congrArg star (congrFun h i)
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, star_sum,
    star_mul', Pi.star_apply] at hi ⊢
  simpa [Complex.star_def] using hi

 

@[book "prop:eig-real-form"]
theorem eig_real_form (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hb : b ≠ 0) (x y : Fin 2 → ℝ)
    (hv : (fun i => (x i : ℂ) + y i * Complex.I) ≠ 0)
    (h : A.map (↑) *ᵥ (fun i => (x i : ℂ) + y i * Complex.I) =
      ((a : ℂ) - b * Complex.I) • fun i => (x i : ℂ) + y i * Complex.I) :
    IsUnit !![x 0, y 0; x 1, y 1] ∧
      A = !![x 0, y 0; x 1, y 1] * !![a, -b; b, a] * (!![x 0, y 0; x 1, y 1])⁻¹ := by
  
  have hre : ∀ i, A i 0 * x 0 + A i 1 * x 1 = a * x i + b * y i := by
    intro i
    have := congrArg Complex.re (congrFun h i)
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have him : ∀ i, A i 0 * y 0 + A i 1 * y 1 = a * y i - b * x i := by
    intro i
    have := congrArg Complex.im (congrFun h i)
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, y 0; x 1, y 1] with hPdef
  set C : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a] with hCdef
  have hAP : A * P = P * C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, C, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hre 0, hre 1, him 0, him 1]
  have hP : IsUnit P := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨u, hu, hPu⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    have hPCu : P *ᵥ (C *ᵥ u) = 0 := by
      rw [mulVec_mulVec, ← hAP, ← mulVec_mulVec, hPu, mulVec_zero]
    have e1 : x 0 * u 0 + y 0 * u 1 = 0 := by
      have := congrFun hPu 0
      simp [P, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have e2 : x 1 * u 0 + y 1 * u 1 = 0 := by
      have := congrFun hPu 1
      simp [P, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have e3 : x 0 * (a * u 0 - b * u 1) + y 0 * (b * u 0 + a * u 1) = 0 := by
      have := congrFun hPCu 0
      simp [P, C, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have e4 : x 1 * (a * u 0 - b * u 1) + y 1 * (b * u 0 + a * u 1) = 0 := by
      have := congrFun hPCu 1
      simp [P, C, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have hs : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      apply hu
      funext i
      fin_cases i <;> simp [hu0, hu1]
    have f1 : y 0 * u 0 - x 0 * u 1 = 0 := by
      have : b * (y 0 * u 0 - x 0 * u 1) = 0 := by linear_combination e3 - a * e1
      exact (mul_eq_zero.mp this).resolve_left hb
    have f2 : y 1 * u 0 - x 1 * u 1 = 0 := by
      have : b * (y 1 * u 0 - x 1 * u 1) = 0 := by linear_combination e4 - a * e2
      exact (mul_eq_zero.mp this).resolve_left hb
    have gx0 : x 0 = 0 := by
      have : x 0 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 0 * e1 - u 1 * f1
      exact (mul_eq_zero.mp this).resolve_right hs
    have gy0 : y 0 = 0 := by
      have : y 0 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 1 * e1 + u 0 * f1
      exact (mul_eq_zero.mp this).resolve_right hs
    have gx1 : x 1 = 0 := by
      have : x 1 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 0 * e2 - u 1 * f2
      exact (mul_eq_zero.mp this).resolve_right hs
    have gy1 : y 1 = 0 := by
      have : y 1 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 1 * e2 + u 0 * f2
      exact (mul_eq_zero.mp this).resolve_right hs
    apply hv
    funext i
    fin_cases i <;> simp [gx0, gy0, gx1, gy1]
  exact ⟨hP, (eq_mul_mul_inv_iff A P C hP).mpr hAP⟩

 

 

@[book "prop:eig-recurrence"]
theorem eig_recurrence (A : Matrix (Fin n) (Fin n) K) (v : Fin n → Fin n → K) (lam : Fin n → K)
    (hv : ∀ i, A *ᵥ v i = lam i • v i) (c : Fin n → K) (u : ℕ → Fin n → K)
    (hu0 : u 0 = ∑ i, c i • v i) (hu : ∀ k, u (k + 1) = A *ᵥ u k) (k : ℕ) :
    u k = (A ^ k) *ᵥ u 0 ∧ u k = ∑ i, (c i * lam i ^ k) • v i := by
  have h1 : u k = (A ^ k) *ᵥ u 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hu, ih, mulVec_mulVec, ← pow_succ']
  refine ⟨h1, ?_⟩
  rw [h1, hu0, mulVec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, pow_mulVec_of_eigen (hv i), smul_smul]

 

@[book "cor:eig-two-term"]
theorem eig_two_term {p q r₁ r₂ : K} (hr : r₁ ≠ r₂) (h₁ : r₁ ^ 2 - p * r₁ - q = 0)
    (h₂ : r₂ ^ 2 - p * r₂ - q = 0) (a : ℕ → K) (ha : ∀ k, a (k + 2) = p * a (k + 1) + q * a k) :
    ∃! c : K × K, ∀ k, a k = c.1 * r₁ ^ k + c.2 * r₂ ^ k := by
  have hd : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : K, c₁ * (r₁ - r₂) = a 1 - r₂ * a 0 :=
    ⟨_, div_mul_cancel₀ _ hd⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : K, c₂ * (r₁ - r₂) = r₁ * a 0 - a 1 :=
    ⟨_, div_mul_cancel₀ _ hd⟩
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · have key : ∀ k, a k = c₁ * r₁ ^ k + c₂ * r₂ ^ k ∧
        a (k + 1) = c₁ * r₁ ^ (k + 1) + c₂ * r₂ ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · have : (a 0 - (c₁ + c₂)) * (r₁ - r₂) = 0 := by linear_combination -hc₁ - hc₂
          simpa [sub_eq_zero] using (mul_eq_zero.mp this).resolve_right hd
        · have : (a 1 - (c₁ * r₁ + c₂ * r₂)) * (r₁ - r₂) = 0 := by
            linear_combination -r₁ * hc₁ - r₂ * hc₂
          simpa [sub_eq_zero] using (mul_eq_zero.mp this).resolve_right hd
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [ha k]
        linear_combination p * ih.2 + q * ih.1 - c₁ * r₁ ^ k * h₁ - c₂ * r₂ ^ k * h₂
    exact fun k => (key k).1
  · rintro ⟨d₁, d₂⟩ hd'
    have e0 := hd' 0
    have e1 := hd' 1
    simp only [pow_zero, mul_one, pow_one] at e0 e1
    have g₁ : (d₁ - c₁) * (r₁ - r₂) = 0 := by linear_combination -e1 + r₂ * e0 - hc₁
    have g₂ : (d₂ - c₂) * (r₁ - r₂) = 0 := by linear_combination e1 - r₁ * e0 - hc₂
    rw [Prod.mk.injEq, ← sub_eq_zero, ← sub_eq_zero (a := d₂)]
    exact ⟨(mul_eq_zero.mp g₁).resolve_right hd, (mul_eq_zero.mp g₂).resolve_right hd⟩

 

 

@[book "def:eig-rayleigh"]
noncomputable def eigRayleigh (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x)

theorem eigRayleigh_of_eigen {A : Matrix (Fin n) (Fin n) ℝ} {x : Vec n} {c : ℝ} (hx : x ≠ 0)
    (h : A *ᵥ x = c • x) : eigRayleigh A x = c := by
  have h0 : x ⬝ᵥ x ≠ 0 := fun h0 => hx (dotProduct_self_eq_zero.mp h0)
  rw [eigRayleigh, h, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]

theorem eigRayleigh_smul (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) {c : ℝ} (hc : c ≠ 0) :
    eigRayleigh A (c • x) = eigRayleigh A x := by
  simp only [eigRayleigh, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

 
theorem length_sum_le {ι : Type*} (s : Finset ι) (f : ι → Vec n) :
    length (∑ i ∈ s, f i) ≤ ∑ i ∈ s, length (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact ((length_rules (0 : Vec n) 1).2.mpr rfl).le
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (triangle_inequality _ _).trans (by linarith)

 

@[book "prop:power-method"]
theorem power_method (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (v : Fin (n + 2) → Vec (n + 2))
    (μ : Fin (n + 2) → ℝ) (hb : IsBasis ℝ v) (hv : ∀ i, A *ᵥ v i = μ i • v i)
    (h01 : |μ 1| < |μ 0|) (hord : ∀ i j : Fin (n + 2), 1 ≤ i → i ≤ j → |μ j| ≤ |μ i|)
    (c : Fin (n + 2) → ℝ) (hc : c 0 ≠ 0) (x₀ : Vec (n + 2)) (hx : x₀ = ∑ i, c i • v i) :
    (∀ k : ℕ, length ((c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀) - v 0) ≤
        (∑ i ∈ univ.erase 0, |c i / c 0| * length (v i)) * |μ 1 / μ 0| ^ k) ∧
      Tendsto (fun k : ℕ => (c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀)) atTop (𝓝 (v 0)) ∧
      Tendsto (fun k : ℕ => eigRayleigh A (A ^ k *ᵥ x₀)) atTop (𝓝 (μ 0)) := by
  have hμ0 : μ 0 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h01)
  have hs : ∀ k : ℕ, c 0 * μ 0 ^ k ≠ 0 := fun k => mul_ne_zero hc (pow_ne_zero k hμ0)
  have hv0 : v 0 ≠ 0 := ((linIndep_iff v).mp hb.1).ne_zero 0
  
  have herr : ∀ k : ℕ, (c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀) - v 0 =
      ∑ i ∈ univ.erase 0, (c i / c 0 * (μ i / μ 0) ^ k) • v i := by
    intro k
    rw [hx, mulVec_sum, smul_sum, ← add_sum_erase _ _ (mem_univ 0)]
    rw [mulVec_smul, pow_mulVec_of_eigen (hv 0), smul_smul, smul_smul,
      show (c 0 * μ 0 ^ k)⁻¹ * c 0 * μ 0 ^ k = 1 by rw [mul_assoc]; exact inv_mul_cancel₀ (hs k),
      one_smul, add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, pow_mulVec_of_eigen (hv i), smul_smul, smul_smul, div_pow]
    congr 1
    field_simp
  have hbound : ∀ k : ℕ, length ((c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀) - v 0) ≤
      (∑ i ∈ univ.erase 0, |c i / c 0| * length (v i)) * |μ 1 / μ 0| ^ k := by
    intro k
    rw [herr, sum_mul]
    refine (length_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [(length_rules _ _).1, abs_mul, abs_pow]
    have h1i : (1 : Fin (n + 2)) ≤ i := by
      have := ne_of_mem_erase hi
      rw [Fin.le_iff_val_le_val, Fin.val_one]
      rw [Ne, Fin.ext_iff, Fin.val_zero] at this
      omega
    have hle : |μ i / μ 0| ^ k ≤ |μ 1 / μ 0| ^ k := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right (hord 1 i le_rfl h1i) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left hle (abs_nonneg (c i / c 0))
    nlinarith [length_nonneg (v i)]
  
  have hr : |μ 1 / μ 0| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hμ0)]
    exact h01
  have hlim : Tendsto (fun k : ℕ => (c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀)) atTop (𝓝 (v 0)) := by
    have hE : Tendsto (fun k : ℕ => toEuclidean ((c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀))) atTop
        (𝓝 (toEuclidean (v 0))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hr).const_mul
        (∑ i ∈ univ.erase 0, |c i / c 0| * length (v i))
      rw [mul_zero] at h0
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
      rw [← WithLp.toLp_sub, ← length_eq_norm]
      exact hbound k
    exact ((PiLp.continuous_ofLp 2 fun _ : Fin (n + 2) => ℝ).tendsto _).comp hE
  refine ⟨hbound, hlim, ?_⟩
  
  have hcont : ContinuousAt (eigRayleigh A) (v 0) := by
    have hf : Continuous fun x : Vec (n + 2) => x ⬝ᵥ A *ᵥ x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hg : Continuous fun x : Vec (n + 2) => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
    exact hf.continuousAt.div hg.continuousAt fun h0 => hv0 (dotProduct_self_eq_zero.mp h0)
  have := hcont.tendsto.comp hlim
  rw [eigRayleigh_of_eigen hv0 (hv 0)] at this
  refine this.congr fun k => ?_
  exact eigRayleigh_smul A _ (inv_ne_zero (hs k))

end Math3.A1
```
-/

/-!
## A1 Chapter 9: Markov matrices, graphs and differential equations

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch09MarkovGraphsOdes.lean) · 25 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 9 of the volume A1. Square matrices are
`Matrix (Fin n) (Fin n) ℝ`; complex eigenvalues of a real matrix `A` are the eigenvalues of
`A.map (↑)`, its copy over `ℂ`.

* `IsProbVector x` and `IsMarkovMatrix P`: probability vectors and stochastic matrices, the
  latter Mathlib's `Matrix.colStochastic`. A stochastic matrix has the eigenvalue 1 and
  no eigenvalue of size more than 1. A stochastic matrix with positive entries has one steady
  state, and its chain converges to it (Perron). The Google matrix `pageRankMatrix M α`.
* `graphIncidence o` and `graphLaplacian G`: the incidence matrix of an oriented graph and the
  Laplacian `D - A`, which is Mathlib's `SimpleGraph.lapMatrix`. `L = BᵀB`, the quadratic form of
  `L`, and the null space of `L` from the connected components.
* `IsOdeSolution A x` says `x' = A x`. The scalar equation, solutions from eigenvectors, the
  rotation-scaling system, the matrix exponential `matrixExp A`, which is Mathlib's
  `NormedSpace.exp`, and the solution `e^(tA) x₀` of `x' = A x`.
* `IsStableOde A` and `IsStableIter A`: stability of `x' = A x` and of `u (k + 1) = A u k`, read
  off from the eigenvalues, and the trace and determinant test for `2 × 2` systems.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Module
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Math3.A1.Ch03Matrices
import Math3.A1.Ch08Eigenvalues

 

open Matrix Finset Filter Topology

namespace Math3.A1

variable {n : ℕ}

 

 
@[book "def:stochastic-matrix"]
def IsProbVector (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

 

@[book "def:stochastic-matrix"]
def IsMarkovMatrix (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ j, ∑ i, P i j = 1

 
theorem isMarkovMatrix_iff_mem_colStochastic (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMarkovMatrix P ↔ P ∈ colStochastic ℝ (Fin n) :=
  mem_colStochastic_iff_sum.symm

 

@[book "prop:mk-probability"]
theorem markov_probability {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) :
    (∀ x, IsProbVector x → IsProbVector (P *ᵥ x)) ∧
      (∀ Q, IsMarkovMatrix Q → IsMarkovMatrix (P * Q)) ∧ ∀ k : ℕ, IsMarkovMatrix (P ^ k) := by
  rw [isMarkovMatrix_iff_mem_colStochastic] at hP
  refine ⟨fun x hx => ⟨fun i => ?_, ?_⟩, fun Q hQ => ?_, fun k => ?_⟩
  · change 0 ≤ ∑ j, P i j * x j
    exact sum_nonneg fun j _ => mul_nonneg (nonneg_of_mem_colStochastic hP) (hx.1 j)
  · rw [sum_mulVec_of_mem_colStochastic hP, hx.2]
  · rw [isMarkovMatrix_iff_mem_colStochastic] at hQ ⊢
    exact Submonoid.mul_mem _ hP hQ
  · rw [isMarkovMatrix_iff_mem_colStochastic]
    exact Submonoid.pow_mem _ hP k

 

theorem markov_sum_norm_mulVec_le {𝕜 : Type*} [NormedRing 𝕜] (B : Matrix (Fin n) (Fin n) 𝕜)
    {s : ℝ} (hs : ∀ j, ∑ i, ‖B i j‖ ≤ s) (v : Fin n → 𝕜) :
    ∑ i, ‖(B *ᵥ v) i‖ ≤ s * ∑ j, ‖v j‖ :=
  calc ∑ i, ‖(B *ᵥ v) i‖ ≤ ∑ i, ∑ j, ‖B i j‖ * ‖v j‖ := by
        gcongr with i
        change ‖∑ j, B i j * v j‖ ≤ _
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_mul_le _ _)
    _ = ∑ j, (∑ i, ‖B i j‖) * ‖v j‖ := by rw [sum_comm]; simp [sum_mul]
    _ ≤ ∑ j, s * ‖v j‖ := by gcongr with j; exact hs j
    _ = s * ∑ j, ‖v j‖ := by rw [mul_sum]

 
theorem markov_map_ofReal_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    A.map (↑) *ᵥ (fun j => (w j : ℂ)) = fun i => ((A *ᵥ w) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

 
theorem markov_sum_norm_col {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) (j : Fin n) :
    ∑ i, ‖(P.map ((↑) : ℝ → ℂ)) i j‖ = 1 := by
  simp only [map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.1 _ j)]
  exact hP.2 j

 
theorem markov_sum_mulVec {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P)
    (v : Fin n → ℂ) : ∑ i, (P.map ((↑) : ℝ → ℂ) *ᵥ v) i = ∑ i, v i := by
  simp only [mulVec, dotProduct, map_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, ← Complex.ofReal_sum, hP.2 j, Complex.ofReal_one, one_mul]

 

theorem markov_contraction {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) {δ : ℝ}
    (hδ : ∀ i j, δ ≤ P i j) (v : Fin n → ℂ) (hv : ∑ i, v i = 0) :
    ∑ i, ‖(P.map ((↑) : ℝ → ℂ) *ᵥ v) i‖ ≤ (1 - n * δ) * ∑ i, ‖v i‖ := by
  set B : Matrix (Fin n) (Fin n) ℂ := of fun i j => ((P i j - δ : ℝ) : ℂ)
  have hB : P.map ((↑) : ℝ → ℂ) *ᵥ v = B *ᵥ v := by
    funext i
    simp only [mulVec, dotProduct, map_apply, B, of_apply, Complex.ofReal_sub, sub_mul,
      sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero]
  rw [hB]
  refine markov_sum_norm_mulVec_le B (fun j => le_of_eq ?_) v
  simp only [B, of_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hδ _ j)), sum_sub_distrib, hP.2 j, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

 
theorem markov_contraction_real {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) {δ : ℝ}
    (hδ : ∀ i j, δ ≤ P i j) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    ∑ i, |(P *ᵥ v) i| ≤ (1 - n * δ) * ∑ i, |v i| := by
  have h := markov_contraction hP hδ (fun i => (v i : ℂ)) (by exact_mod_cast hv)
  rw [markov_map_ofReal_mulVec] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

 
theorem markov_sum_norm_pos {𝕜 : Type*} [NormedAddCommGroup 𝕜] {v : Fin n → 𝕜} (hv : v ≠ 0) :
    0 < ∑ i, ‖v i‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun j _ => norm_nonneg _) ⟨i, mem_univ _, norm_pos_iff.mpr hi⟩

 

@[book "thm:stochastic-eigenvalue"]
theorem stochastic_eigenvalue [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) :
    IsEigenvalue P 1 ∧ ∀ c : ℂ, IsEigenvalue (P.map (↑)) c → ‖c‖ ≤ 1 := by
  refine ⟨?_, fun c ⟨v, hv, hcv⟩ => ?_⟩
  · have h1 : (1 : Fin n → ℝ) ᵥ* (P - 1) = 0 := by
      rw [vecMul_sub, one_vecMul_of_mem_colStochastic
        ((isMarkovMatrix_iff_mem_colStochastic P).mp hP), vecMul_one, sub_self]
    have hdet : (P - 1).det = 0 :=
      exists_vecMul_eq_zero_iff.mp ⟨1, fun h => one_ne_zero (congrFun h 0), h1⟩
    obtain ⟨v, hv, hPv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hPv
    rw [hPv, one_smul]
  · have h := markov_sum_norm_mulVec_le _ (fun j => (markov_sum_norm_col hP j).le) v
    simp only [hcv, Pi.smul_apply, smul_eq_mul, norm_mul, ← mul_sum] at h
    exact le_of_mul_le_mul_right h (markov_sum_norm_pos hv)

 
@[book "def:steady-state"]
def IsSteadyState (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : Prop :=
  IsProbVector q ∧ P *ᵥ q = q

 

@[book "def:regular-chain"]
def IsRegularChain (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMarkovMatrix P ∧ ∃ m : ℕ, ∀ i j, 0 < (P ^ m) i j

 

theorem algMult_eq_geomMult_of_ker_sq {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (c : K) (h : ∀ y, (A - c • 1) *ᵥ ((A - c • 1) *ᵥ y) = 0 → (A - c • 1) *ᵥ y = 0) :
    algMult A c = geomMult A c := by
  set N := A - c • (1 : Matrix (Fin n) (Fin n) K)
  have hpow : ∀ k y, (N ^ (k + 1)) *ᵥ y = 0 → N *ᵥ y = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      rw [pow_succ, ← mulVec_mulVec] at hy
      exact h y (ih _ hy)
  have key : Module.End.maxGenEigenspace (toLin' A) c = Module.End.eigenspace (toLin' A) c := by
    refine le_antisymm (fun x hx => ?_) Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    have hN : toLin' A - c • 1 = toLin' N := by
      rw [map_sub, map_smul, toLin'_one]
      rfl
    rw [hN, ← toLin'_pow, toLin'_apply] at hk
    rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    have hx0 : N *ᵥ x = 0 := by
      rcases k with _ | k
      · simp only [pow_zero, one_mulVec] at hk
        rw [hk, mulVec_zero]
      · exact hpow k x hk
    simpa [N, sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] using hx0
  rw [algMult, geomMult, eigenspace_eq, ← key, LinearMap.finrank_maxGenEigenspace_eq,
    charPoly_eq_charpoly, charpoly_toLin']

 

@[book "thm:perron-positive"]
theorem perron_positive [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P)
    (hpos : ∀ i j, 0 < P i j) :
    ∃ q, (IsSteadyState P q ∧ (∀ i, 0 < q i) ∧ ∀ q', IsSteadyState P q' → q' = q) ∧
      ((∀ c : ℂ, IsEigenvalue (P.map (↑)) c → c ≠ 1 → ‖c‖ < 1) ∧ algMult P 1 = 1) ∧
      ∀ x, IsProbVector x → Tendsto (fun k : ℕ => (P ^ k) *ᵥ x) atTop (𝓝 q) := by
  
  obtain ⟨⟨i₀, j₀⟩, hmin⟩ := Finite.exists_min (fun p : Fin n × Fin n => P p.1 p.2)
  set δ := P i₀ j₀
  have hδ : ∀ i j, δ ≤ P i j := fun i j => hmin (i, j)
  have hδpos : 0 < δ := hpos i₀ j₀
  set r : ℝ := 1 - n * δ
  have hr0 : 0 ≤ r := by
    have h := sum_le_sum fun i (_ : i ∈ univ) => hδ i j₀
    rw [hP.2 j₀, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [r]
    linarith
  have hr1 : r < 1 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [r]
    nlinarith
  have hcontr := markov_contraction_real hP hδ
  
  have hfix0 : ∀ v : Fin n → ℝ, P *ᵥ v = v → ∑ i, v i = 0 → v = 0 := by
    intro v hPv hv
    by_contra hne
    have h := hcontr v hv
    rw [hPv] at h
    have h1 := markov_sum_norm_pos hne
    simp only [Real.norm_eq_abs] at h1
    have hn : (0 : ℝ) < n * δ :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) hδpos
    nlinarith [mul_pos hn h1]
  have hsum : ∀ v : Fin n → ℝ, ∑ i, (P *ᵥ v) i = ∑ i, v i := fun v =>
    sum_mulVec_of_mem_colStochastic ((isMarkovMatrix_iff_mem_colStochastic P).mp hP)
  
  obtain ⟨v₀, hv₀, hPv₀⟩ := (stochastic_eigenvalue hP).1
  rw [one_smul] at hPv₀
  have hs₀ : ∑ i, v₀ i ≠ 0 := fun h => hv₀ (hfix0 v₀ hPv₀ h)
  set q := (∑ i, v₀ i)⁻¹ • v₀
  have hPq : P *ᵥ q = q := by rw [mulVec_smul, hPv₀]
  have hq1 : ∑ i, q i = 1 := by
    simp only [q, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs₀]
  have hfix : ∀ v, P *ᵥ v = v → v = (∑ i, v i) • q := by
    intro v hv
    have h := hfix0 (v - (∑ i, v i) • q) (by rw [mulVec_sub, mulVec_smul, hv, hPq])
      (by simp [sum_sub_distrib, ← mul_sum, hq1])
    exact sub_eq_zero.mp h
  
  set a : Fin n → ℝ := fun i => |q i|
  have hPa : P *ᵥ a = a := by
    have hle : ∀ i, a i ≤ (P *ᵥ a) i := by
      intro i
      calc a i = |(P *ᵥ q) i| := by rw [hPq]
        _ = |∑ j, P i j * q j| := rfl
        _ ≤ ∑ j, |P i j * q j| := abs_sum_le_sum_abs _ _
        _ = (P *ᵥ a) i := by
          simp only [mulVec, dotProduct, a, abs_mul, abs_of_nonneg (hP.1 i _)]
    have h0 : ∑ i, ((P *ᵥ a) i - a i) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
    rw [sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)] at h0
    exact funext fun i => sub_eq_zero.mp (h0 i (mem_univ i))
  have ha1 : 1 ≤ ∑ i, a i := by
    rw [← hq1]
    exact (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
  have hq0 : ∀ i, 0 ≤ q i := by
    intro i
    have h := congrFun (hfix a hPa) i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have : 0 ≤ a i := abs_nonneg _
    nlinarith
  have hqpos : ∀ i, 0 < q i := by
    intro i
    rw [← hPq]
    calc (0 : ℝ) < δ := hδpos
      _ = ∑ j, δ * q j := by rw [← mul_sum, hq1, mul_one]
      _ ≤ (P *ᵥ q) i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ i j) (hq0 j)
  refine ⟨q, ⟨⟨⟨hq0, hq1⟩, hPq⟩, hqpos, fun q' hq' => ?_⟩, ⟨fun c ⟨v, hv, hcv⟩ hc1 => ?_, ?_⟩,
    fun x hx => ?_⟩
  · rw [hfix q' hq'.2, hq'.1.2, one_smul]
  · 
    have hs : ∑ i, v i = 0 := by
      have h := markov_sum_mulVec hP v
      rw [hcv] at h
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
      have h' : (c - 1) * ∑ i, v i = 0 := by rw [sub_mul, h, one_mul, sub_self]
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc1)
    have h := markov_contraction hP hδ v hs
    simp only [hcv, Pi.smul_apply, smul_eq_mul, norm_mul, ← mul_sum] at h
    exact lt_of_le_of_lt (le_of_mul_le_mul_right h (markov_sum_norm_pos hv)) hr1
  · 
    rw [algMult_eq_geomMult_of_ker_sq]
    · have hE : eigenspace P 1 = Submodule.span ℝ {q} := by
        ext v
        rw [mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
        constructor
        · exact fun h => ⟨_, (hfix v h).symm⟩
        · rintro ⟨b, rfl⟩
          rw [mulVec_smul, hPq]
      have hq : q ≠ 0 := fun h => by simp [h] at hq1
      rw [geomMult, hE, finrank_span_singleton hq]
    · intro y hy
      simp only [one_smul] at hy ⊢
      apply hfix0
      · rw [sub_mulVec, one_mulVec, sub_eq_zero] at hy
        exact hy
      · rw [sub_mulVec, one_mulVec]
        simp [sum_sub_distrib, hsum]
  · 
    set d := x - q
    have hd : ∑ i, d i = 0 := by simp [d, sum_sub_distrib, hx.2, hq1]
    have hPk : ∀ k : ℕ, (P ^ k) *ᵥ q = q := fun k => by
      have := pow_mulVec_of_eigen (c := (1 : ℝ)) (by rw [one_smul]; exact hPq) k
      rwa [one_pow, one_smul] at this
    have hsk : ∀ k : ℕ, ∑ i, ((P ^ k) *ᵥ d) i = 0 := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, hsum, ih]
    have hbound : ∀ k : ℕ, ∑ i, |((P ^ k) *ᵥ d) i| ≤ r ^ k * ∑ i, |d i| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, pow_succ, mul_comm (r ^ k) r, mul_assoc]
        exact (hcontr _ (hsk k)).trans (mul_le_mul_of_nonneg_left ih hr0)
    have hx' : ∀ k : ℕ, (P ^ k) *ᵥ x - q = (P ^ k) *ᵥ d := fun k => by
      simp only [d, mulVec_sub, hPk]
    have hlim : Tendsto (fun k : ℕ => r ^ k * ∑ j, |d j|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (∑ j, |d j|)
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim)
    rw [← Pi.sub_apply, hx' k, Real.norm_eq_abs]
    exact (single_le_sum (fun j _ => abs_nonneg (((P ^ k) *ᵥ d) j)) (mem_univ i)).trans
      (hbound k)

 

 

noncomputable def pageRankMatrix (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • M + ((1 - α) / n) • of fun _ _ => 1

 

@[book "prop:mk-pagerank-rate"]
theorem pagerank_rate {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsMarkovMatrix M) {α : ℝ}
    (hα : 0 ≤ α) {c : ℂ} (hc : IsEigenvalue ((pageRankMatrix M α).map (↑)) c) (hc1 : c ≠ 1) :
    ‖c‖ ≤ α := by
  obtain ⟨v, hv, hcv⟩ := hc
  have hn : (n : ℂ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (Subsingleton.elim v 0) hv
    · exact_mod_cast h.ne'
  set s := ∑ i, v i
  have hG : ∀ i, ((pageRankMatrix M α).map (↑) *ᵥ v) i =
      α * (M.map (↑) *ᵥ v) i + (((1 - α) / n : ℝ) : ℂ) * s := by
    intro i
    have he : ∀ j, pageRankMatrix M α i j = α * M i j + (1 - α) / n := fun j => by
      simp [pageRankMatrix]
    simp only [mulVec, dotProduct, map_apply, he, s, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hsum : ∑ i, ((pageRankMatrix M α).map (↑) *ᵥ v) i = s := by
    simp only [hG, sum_add_distrib, ← mul_sum, markov_sum_mulVec hM, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hs : s = 0 := by
    rw [hcv] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hsum
    have h' : (c - 1) * s = 0 := by rw [sub_mul, hsum, one_mul, sub_self]
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc1)
  have h1 : ∀ i, c * v i = α * (M.map (↑) *ᵥ v) i := fun i => by
    have h := hG i
    rw [hcv, hs, mul_zero, add_zero] at h
    simpa using h
  have h2 := markov_sum_norm_mulVec_le _ (fun j => (markov_sum_norm_col hM j).le) v
  have h3 : ‖c‖ * ∑ i, ‖v i‖ = α * ∑ i, ‖(M.map (↑) *ᵥ v) i‖ := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← norm_mul, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
  have h4 : ‖c‖ * ∑ i, ‖v i‖ ≤ α * ∑ i, ‖v i‖ :=
    calc ‖c‖ * ∑ i, ‖v i‖ = α * ∑ i, ‖(M.map (↑) *ᵥ v) i‖ := h3
      _ ≤ α * (1 * ∑ i, ‖v i‖) := mul_le_mul_of_nonneg_left h2 hα
      _ = α * ∑ i, ‖v i‖ := by rw [one_mul]
  exact le_of_mul_le_mul_right h4 (markov_sum_norm_pos hv)

 

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

 

@[book "def:lap-incidence"]
def graphIncidence {E : Type*} (o : E → V × V) : Matrix E V ℝ :=
  of fun k v => (if v = (o k).2 then 1 else 0) - (if v = (o k).1 then 1 else 0)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

 

@[book "def:graph-laplacian"]
def graphLaplacian : Matrix V V ℝ :=
  diagonal (fun i => (G.degree i : ℝ)) - (adjMat G).map (↑)

 
theorem graphLaplacian_eq : graphLaplacian G = G.lapMatrix ℝ := by
  ext i j
  by_cases h : G.Adj i j <;>
    simp [graphLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, adjMat, h,
      SimpleGraph.adjMatrix_apply]

omit [Fintype V] in
 
theorem graph_incidence_term {a b : V} (hab : a ≠ b) (i j : V) :
    ((if i = b then (1 : ℝ) else 0) - if i = a then 1 else 0) *
        ((if j = b then 1 else 0) - if j = a then 1 else 0) =
      if i = j then (if i ∈ s(a, b) then 1 else 0) else
        (if s(a, b) = s(i, j) then -1 else 0) := by
  by_cases hi : i = a <;> by_cases hj : j = a <;> by_cases hi' : i = b <;>
    by_cases hj' : j = b <;> simp_all <;> grind

 

@[book "prop:lap-incidence"]
theorem lap_incidence (o : G.edgeFinset → V × V) (ho : ∀ e, s((o e).1, (o e).2) = e) :
    graphLaplacian G = (graphIncidence o)ᵀ * graphIncidence o := by
  have hterm : ∀ (e : G.edgeFinset) (i j : V), graphIncidence o e i * graphIncidence o e j =
      if i = j then (if i ∈ (e : Sym2 V) then 1 else 0) else
        (if (e : Sym2 V) = s(i, j) then -1 else 0) := by
    intro e i j
    have hab : (o e).1 ≠ (o e).2 := by
      have h := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e.2)
      rwa [← ho e, Sym2.mk_isDiag_iff] at h
    simp only [graphIncidence, of_apply]
    rw [← ho e]
    exact graph_incidence_term hab i j
  ext i j
  calc graphLaplacian G i j = ∑ e ∈ G.edgeFinset, (if i = j then (if i ∈ e then (1 : ℝ) else 0)
        else (if e = s(i, j) then -1 else 0)) := by
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          rw [sum_boole, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]
          simp [graphLaplacian, adjMat]
        · simp only [hij, ite_false]
          rw [sum_ite_eq']
          by_cases hadj : G.Adj i j <;> simp [graphLaplacian, adjMat, hij, hadj]
    _ = ∑ e : G.edgeFinset, (if i = j then (if i ∈ (e : Sym2 V) then (1 : ℝ) else 0)
        else (if (e : Sym2 V) = s(i, j) then -1 else 0)) := (sum_coe_sort _ _).symm
    _ = ((graphIncidence o)ᵀ * graphIncidence o) i j := by
        rw [Matrix.mul_apply]
        simp only [transpose_apply, hterm]

 
def graphEdgeSq (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => (x i - x j) ^ 2, fun i j => by ring⟩

omit [Fintype V] [DecidableEq V] in
theorem graphEdgeSq_mk (x : V → ℝ) (i j : V) : graphEdgeSq x s(i, j) = (x i - x j) ^ 2 :=
  rfl

 
@[book "prop:laplacian-form"]
theorem laplacian_form (x : V → ℝ) :
    x ⬝ᵥ (graphLaplacian G *ᵥ x) = ∑ e ∈ G.edgeFinset, graphEdgeSq x e := by
  set o : G.edgeFinset → V × V := fun e => Quot.out (e : Sym2 V)
  have ho : ∀ e, s((o e).1, (o e).2) = e := fun e => Quot.out_eq _
  rw [lap_incidence G o ho, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  calc ∑ e, (graphIncidence o *ᵥ x) e * (graphIncidence o *ᵥ x) e
      = ∑ e : G.edgeFinset, graphEdgeSq x (e : Sym2 V) := sum_congr rfl fun e _ => ?_
    _ = ∑ e ∈ G.edgeFinset, graphEdgeSq x e := sum_coe_sort _ _
  have hB : (graphIncidence o *ᵥ x) e = x (o e).2 - x (o e).1 := by
    simp [graphIncidence, mulVec, dotProduct, sub_mul, sum_sub_distrib, ite_mul]
  rw [hB, ← ho e, graphEdgeSq_mk]
  ring

 
def graphComponentIndicator [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) :
    V → ℝ :=
  fun i => if G.connectedComponentMk i = c then 1 else 0

end Graph

 

@[book "thm:laplacian-components"]
theorem laplacian_components (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableEq G.ConnectedComponent] :
    LinearIndependent ℝ (graphComponentIndicator G) ∧
      Submodule.span ℝ (Set.range (graphComponentIndicator G)) = nullSpace (graphLaplacian G) ∧
      Module.finrank ℝ (nullSpace (graphLaplacian G)) = Fintype.card G.ConnectedComponent ∧
      (G.Connected ↔ algMult (graphLaplacian G) 0 = 1) := by
  have hker : nullSpace (graphLaplacian G) = LinearMap.ker (toLin' (G.lapMatrix ℝ)) := by
    rw [nullSpace, graphLaplacian_eq, toLin'_apply']
  have hind : graphComponentIndicator G =
      (LinearMap.ker (toLin' (G.lapMatrix ℝ))).subtype ∘ G.lapMatrix_ker_basis_aux := rfl
  have hli : LinearIndependent ℝ (graphComponentIndicator G) := by
    rw [hind]
    exact G.linearIndependent_lapMatrix_ker_basis_aux.map' _ (Submodule.ker_subtype _)
  have hspan : Submodule.span ℝ (Set.range (graphComponentIndicator G)) =
      nullSpace (graphLaplacian G) := by
    rw [hind, Set.range_comp, ← Submodule.map_span,
      eq_top_iff.mpr G.top_le_span_range_lapMatrix_ker_basis_aux, Submodule.map_subtype_top, hker]
  have hfin : Module.finrank ℝ (nullSpace (graphLaplacian G)) =
      Fintype.card G.ConnectedComponent := by
    rw [hker, G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  refine ⟨hli, hspan, hfin, ?_⟩
  have hsymm : (graphLaplacian G)ᵀ = graphLaplacian G := by
    rw [graphLaplacian_eq]
    exact G.isSymm_lapMatrix ℝ
  have halg : algMult (graphLaplacian G) 0 = Fintype.card G.ConnectedComponent := by
    rw [algMult_eq_geomMult_of_ker_sq, geomMult, eigenspace, zero_smul, sub_zero, hfin]
    intro y hy
    simp only [zero_smul, sub_zero] at hy ⊢
    set L := graphLaplacian G
    have h : (L *ᵥ y) ⬝ᵥ (L *ᵥ y) = 0 :=
      calc (L *ᵥ y) ⬝ᵥ (L *ᵥ y) = (y ᵥ* Lᵀ) ⬝ᵥ (L *ᵥ y) := by rw [vecMul_transpose]
        _ = y ⬝ᵥ (Lᵀ *ᵥ (L *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [hsymm, hy, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h
  rw [halg, ← Nat.card_eq_fintype_card, SimpleGraph.card_connectedComponent_eq_one_iff]

 

 
def IsOdeSolution (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A *ᵥ x t) t

 

theorem ode_unique_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {x y : ℝ → E} (hx : ∀ t, HasDerivAt x (L (x t)) t)
    (hy : ∀ t, HasDerivAt y (L (y t)) t) (h0 : x 0 = y 0) : x = y :=
  ODE_solution_unique_univ (v := fun _ z => L z) (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => L.lipschitzWith.lipschitzOnWith) (fun t => ⟨hx t, Set.mem_univ _⟩)
    (fun t => ⟨hy t, Set.mem_univ _⟩) h0

 
theorem ode_unique {A : Matrix (Fin n) (Fin n) ℝ} {x y : ℝ → Fin n → ℝ}
    (hx : IsOdeSolution A x) (hy : IsOdeSolution A y) (h0 : x 0 = y 0) : x = y :=
  ode_unique_of_clm (LinearMap.toContinuousLinearMap (toLin' A)) (fun t => by simpa using hx t)
    (fun t => by simpa using hy t) h0

 

@[book "prop:dyn-scalar"]
theorem dyn_scalar (a x₀ : ℝ) (x : ℝ → ℝ) :
    ((∀ t, HasDerivAt x (a * x t) t) ∧ x 0 = x₀) ↔ x = fun t => x₀ * Real.exp (a * t) := by
  have hsol : ∀ t, HasDerivAt (fun t => x₀ * Real.exp (a * t))
      (a * (x₀ * Real.exp (a * t))) t := by
    intro t
    have h := (((hasDerivAt_id' t).const_mul a).exp).const_mul x₀
    convert h using 1
    ring
  constructor
  · rintro ⟨hx, h0⟩
    refine ode_unique_of_clm (ContinuousLinearMap.mul ℝ ℝ a) (fun t => ?_) (fun t => ?_) ?_
    · simpa using hx t
    · simpa using hsol t
    · simp [h0]
  · rintro rfl
    exact ⟨hsol, by simp⟩

 
@[book "prop:dyn-eigen-solution"]
theorem dyn_eigen_solution {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} {v : Fin n → ℝ}
    (h : A *ᵥ v = c • v) :
    IsOdeSolution A (fun t => Real.exp (c * t) • v) ∧
      (fun t => Real.exp (c * t) • v) 0 = v := by
  refine ⟨fun t => ?_, by simp⟩
  have h1 := (((hasDerivAt_id' t).const_mul c).exp).smul_const v
  convert h1 using 1
  simp only [mulVec_smul, h, smul_smul, mul_one]

 

@[book "prop:dyn-diagonalizable"]
theorem dyn_diagonalizable {A : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {v : Fin m → Fin n → ℝ}
    {lam : Fin m → ℝ} (hv : ∀ i, A *ᵥ v i = lam i • v i) (c : Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) :
    (IsOdeSolution A x ∧ x 0 = ∑ i, c i • v i) ↔
      x = fun t => ∑ i, (c i * Real.exp (lam i * t)) • v i := by
  have hsol : IsOdeSolution A (fun t => ∑ i, (c i * Real.exp (lam i * t)) • v i) := by
    intro t
    have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
      ((((hasDerivAt_id' t).const_mul (lam i)).exp).const_mul (c i)).smul_const (v i)
    convert h using 1
    simp only [mulVec_sum, mulVec_smul, hv, smul_smul, mul_one]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ring
  constructor
  · rintro ⟨hx, h0⟩
    exact ode_unique hx hsol (by simp [h0])
  · rintro rfl
    exact ⟨hsol, by simp⟩

 

@[book "prop:dyn-rotation"]
theorem dyn_rotation (a b : ℝ) (y₀ : Fin 2 → ℝ) :
    IsOdeSolution !![a, -b; b, a] (fun t => Real.exp (a * t) •
        (!![Real.cos (b * t), -Real.sin (b * t); Real.sin (b * t), Real.cos (b * t)] *ᵥ y₀)) ∧
      (fun t => Real.exp (a * t) •
        (!![Real.cos (b * t), -Real.sin (b * t); Real.sin (b * t), Real.cos (b * t)] *ᵥ y₀))
        0 = y₀ := by
  refine ⟨fun t => ?_, ?_⟩
  · have he := ((hasDerivAt_id' t).const_mul a).exp
    have hc := ((hasDerivAt_id' t).const_mul b).cos
    have hs := ((hasDerivAt_id' t).const_mul b).sin
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := he.mul ((hc.mul_const (y₀ 0)).sub (hs.mul_const (y₀ 1)))
      convert h using 1
      · funext u
        simp [dotProduct, Fin.sum_univ_two]
        ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · have h := he.mul ((hs.mul_const (y₀ 0)).add (hc.mul_const (y₀ 1)))
      convert h using 1
      · funext u
        simp [dotProduct, Fin.sum_univ_two]
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
  · funext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

 

 

@[book "def:matrix-exponential"]
noncomputable def matrixExp (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • A ^ k

 
theorem matrixExp_eq_exp (A : Matrix (Fin n) (Fin n) ℝ) : matrixExp A = NormedSpace.exp A :=
  (congr_fun (NormedSpace.exp_eq_tsum ℝ) A).symm

 

@[book "thm:exp-diagonal"]
theorem exp_diagonal_conj {A P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hP : IsUnit P)
    (hA : A = P * diagonal d * P⁻¹) (t : ℝ) :
    matrixExp (t • A) = P * matrixExp (t • diagonal d) * P⁻¹ ∧
      matrixExp (t • diagonal d) = diagonal fun i => Real.exp (d i * t) := by
  constructor
  · rw [matrixExp_eq_exp, matrixExp_eq_exp, ← Matrix.exp_conj P _ hP, hA, Matrix.mul_smul,
      Matrix.smul_mul]
  · rw [matrixExp_eq_exp, ← diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← congr_fun Real.exp_eq_exp_ℝ, mul_comm]

 

@[book "thm:linear-ode"]
theorem linear_ode (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) :
    (IsOdeSolution A x ∧ x 0 = x₀) ↔ x = fun t => matrixExp (t • A) *ᵥ x₀ := by
  have hsol : IsOdeSolution A (fun t => matrixExp (t • A) *ᵥ x₀) := by
    intro t
    let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.completeSpace ℝ _
    let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun M => M *ᵥ x₀
        map_add' := fun M N => add_mulVec M N x₀
        map_smul' := fun r M => smul_mulVec r M x₀ }
    let L := LinearMap.toContinuousLinearMap f
    have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
    have e1 : (fun u : ℝ => matrixExp (u • A) *ᵥ x₀) =
        L ∘ fun u : ℝ => NormedSpace.exp (u • A) := by
      funext u
      rw [matrixExp_eq_exp]
      rfl
    change HasDerivAt (fun u : ℝ => matrixExp (u • A) *ᵥ x₀) (A *ᵥ (matrixExp (t • A) *ᵥ x₀)) t
    rw [e1, mulVec_mulVec, matrixExp_eq_exp]
    exact h
  constructor
  · rintro ⟨hx, h0⟩
    exact ode_unique hx hsol (by simp [h0, matrixExp_eq_exp])
  · rintro rfl
    exact ⟨hsol, by simp [matrixExp_eq_exp]⟩

 

 
@[book "def:stable"]
def IsStableOde (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, IsOdeSolution A x → Tendsto x atTop (𝓝 0)

 

@[book "def:stable"]
def IsStableIter (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u : ℕ → Fin n → ℝ, (∀ k, u (k + 1) = A *ᵥ u k) → Tendsto u atTop (𝓝 0)

 
theorem ode_mulVec_clm (A : Matrix (Fin n) (Fin n) ℝ) (f : ℂ →L[ℝ] ℝ) (w : Fin n → ℂ)
    (j : Fin n) : (A *ᵥ fun k => f (w k)) j = f ((A.map (↑) *ᵥ w) j) := by
  simp only [mulVec, dotProduct, map_apply, map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]

 
theorem ode_tendsto_of_re_im {α : Type*} {l : Filter α} {z : α → Fin n → ℂ}
    (hr : Tendsto (fun t j => Complex.reCLM (z t j)) l (𝓝 0))
    (hi : Tendsto (fun t j => Complex.imCLM (z t j)) l (𝓝 0)) : Tendsto z l (𝓝 0) := by
  rw [tendsto_pi_nhds] at hr hi ⊢
  intro j
  have h := ((Complex.ofRealCLM.continuous.tendsto _).comp (hr j)).add
    (((Complex.ofRealCLM.continuous.tendsto _).comp (hi j)).mul_const Complex.I)
  simpa [Function.comp_def, Complex.re_add_im] using h

 
theorem ode_not_tendsto_of_le {α : Type*} {l : Filter α} [l.NeBot] {z : α → Fin n → ℂ}
    {j : Fin n} {c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in l, c ≤ ‖z t j‖) :
    ¬ Tendsto z l (𝓝 0) := by
  intro ht
  have h1 : Tendsto (fun t => ‖z t j‖) l (𝓝 0) := by
    simpa [Function.comp_def] using (((continuous_apply j).tendsto _).comp ht).norm
  obtain ⟨t, ht1, ht2⟩ := ((h1.eventually (gt_mem_nhds hc)).and h).exists
  linarith

 
theorem ode_not_stable_of_eigen {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (hAv : A.map (↑) *ᵥ v = μ • v) (hμ : 0 ≤ μ.re) : ¬ IsStableOde A := by
  intro hst
  set z : ℝ → Fin n → ℂ := fun t => Complex.exp (μ * t) • v with hz
  have hder : ∀ (t : ℝ) j, HasDerivAt (fun s => z s j) (Complex.exp (μ * t) * μ * v j) t := by
    intro t j
    have h := (((hasDerivAt_id' t).ofReal_comp).const_mul μ).cexp.mul_const (v j)
    convert h using 1
    simp
  have hAz : ∀ t j, (A.map (↑) *ᵥ z t) j = Complex.exp (μ * t) * μ * v j := by
    intro t j
    simp only [hz, mulVec_smul, hAv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hsol : ∀ f : ℂ →L[ℝ] ℝ, IsOdeSolution A (fun t j => f (z t j)) := by
    intro f t
    rw [hasDerivAt_pi]
    intro j
    have h := f.hasFDerivAt.comp_hasDerivAt t (hder t j)
    change HasDerivAt (fun s => f (z s j)) ((A *ᵥ fun k => f (z t k)) j) t
    rw [ode_mulVec_clm, hAz]
    exact h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine ode_not_tendsto_of_le (j := j) (norm_pos_iff.mpr hj) ?_
    (ode_tendsto_of_re_im (hst _ (hsol Complex.reCLM)) (hst _ (hsol Complex.imCLM)))
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [hz, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp]
  have h1 : 1 ≤ Real.exp (μ * t).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.one_le_exp (mul_nonneg hμ ht)
  exact le_mul_of_one_le_left (norm_nonneg _) h1

 
theorem iter_not_stable_of_eigen {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (hAv : A.map (↑) *ᵥ v = μ • v) (hμ : 1 ≤ ‖μ‖) : ¬ IsStableIter A := by
  intro hst
  set z : ℕ → Fin n → ℂ := fun k => μ ^ k • v with hz
  have hstep : ∀ k, A.map (↑) *ᵥ z k = z (k + 1) := fun k => by
    simp only [hz, mulVec_smul, hAv, smul_smul, pow_succ]
  have hsol : ∀ f : ℂ →L[ℝ] ℝ, ∀ k, (fun k j => f (z k j)) (k + 1) =
      A *ᵥ (fun k j => f (z k j)) k := by
    intro f k
    funext j
    change f (z (k + 1) j) = (A *ᵥ fun i => f (z k i)) j
    rw [ode_mulVec_clm, hstep]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine ode_not_tendsto_of_le (j := j) (norm_pos_iff.mpr hj) (Eventually.of_forall fun k => ?_)
    (ode_tendsto_of_re_im (hst _ (hsol Complex.reCLM)) (hst _ (hsol Complex.imCLM)))
  simp only [hz, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hμ)

 

@[book "prop:stability"]
theorem ode_stability (A : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (hP : IsUnit P) (hA : A.map (↑) = P * diagonal d * P⁻¹) :
    (IsStableOde A ↔ ∀ i, (d i).re < 0) ∧ (IsStableIter A ↔ ∀ i, ‖d i‖ < 1) := by
  set Ac : Matrix (Fin n) (Fin n) ℂ := A.map (↑) with hAc
  have hcol : ∀ i, Ac *ᵥ P.col i = d i • P.col i :=
    (mul_eq_mul_diagonal_iff _ P d).mp ((eq_mul_mul_inv_iff _ P _ hP).mp hA)
  have hv : ∀ i, P.col i ≠ 0 := fun i =>
    (Matrix.linearIndependent_cols_of_isUnit hP).ne_zero i
  have hexp : ∀ w : Fin n → ℂ, ∑ i, (P⁻¹ *ᵥ w) i • P.col i = w := by
    intro w
    rw [sum_smul_col, mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP),
      one_mulVec]
  have hreal : ∀ w : Fin n → ℝ, Ac *ᵥ (fun j => (w j : ℂ)) = fun j => ((A *ᵥ w) j : ℂ) :=
    markov_map_ofReal_mulVec A
  refine ⟨⟨fun hst => ?_, fun hneg => ?_⟩, ⟨fun hst => ?_, fun hlt => ?_⟩⟩
  · intro i
    by_contra h
    exact ode_not_stable_of_eigen (hv i) (hcol i) (not_lt.mp h) hst
  · intro x hx
    set c := P⁻¹ *ᵥ fun j => (x 0 j : ℂ) with hc
    set z : ℝ → Fin n → ℂ := fun t => ∑ i, (Complex.exp (d i * t) * c i) • P.col i with hz
    set xc : ℝ → Fin n → ℂ := fun t j => (x t j : ℂ) with hxc
    let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap ((toLin' Ac).restrictScalars ℝ)
    have hL : ∀ w, L w = Ac *ᵥ w := fun w => rfl
    have hzd : ∀ t, HasDerivAt z (L (z t)) t := by
      intro t
      rw [hL, hz]
      have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
        ((((hasDerivAt_id' t).ofReal_comp).const_mul (d i)).cexp.mul_const (c i)).smul_const
          (P.col i)
      convert h using 1
      simp only [mulVec_sum, mulVec_smul, hcol, smul_smul, Complex.ofReal_one, mul_one]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      ring
    have hxd : ∀ t, HasDerivAt xc (L (xc t)) t := by
      intro t
      rw [hL, hasDerivAt_pi]
      intro j
      have h := (hasDerivAt_pi.mp (hx t) j).ofReal_comp
      have e : (Ac *ᵥ xc t) j = ((A *ᵥ x t) j : ℂ) := congr_fun (hreal (x t)) j
      rw [e]
      exact h
    have heq : xc = z := by
      refine ode_unique_of_clm L hxd hzd ?_
      change xc 0 = ∑ i, (Complex.exp (d i * ((0 : ℝ) : ℂ)) * c i) • P.col i
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      exact (hexp (xc 0)).symm
    have hscal : ∀ i, Tendsto (fun t : ℝ => Complex.exp (d i * t) * c i) atTop (𝓝 0) := by
      intro i
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun t : ℝ => Real.exp ((d i).re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (hneg i))
      simpa [Complex.norm_exp] using h1.mul_const ‖c i‖
    have hz0 : Tendsto z atTop (𝓝 0) := by
      have h := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
        (hscal i).smul_const (P.col i)
      simpa [hz] using h
    have hxc0 : Tendsto xc atTop (𝓝 0) := by
      rw [heq]
      exact hz0
    rw [tendsto_pi_nhds] at hxc0 ⊢
    intro j
    have h := (Complex.continuous_re.tendsto _).comp (hxc0 j)
    simpa [hxc, Function.comp_def] using h
  · intro i
    by_contra h
    exact iter_not_stable_of_eigen (hv i) (hcol i) (not_lt.mp h) hst
  · intro u hu
    set c := P⁻¹ *ᵥ fun j => (u 0 j : ℂ) with hc
    have hform : ∀ k, (fun j => (u k j : ℂ)) = ∑ i, (d i ^ k * c i) • P.col i := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, one_mul]
        exact (hexp _).symm
      | succ k ih =>
        rw [hu k, ← hreal (u k), ih, mulVec_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mulVec_smul, hcol, smul_smul, pow_succ]
        congr 1
        ring
    have hz0 : Tendsto (fun k => ∑ i, (d i ^ k * c i) • P.col i) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt i)).mul_const (c i)).smul_const
          (P.col i)
      simpa using h
    rw [tendsto_pi_nhds] at hz0 ⊢
    intro j
    have h := (Complex.continuous_re.tendsto _).comp (hz0 j)
    simp only [Pi.zero_apply, Complex.zero_re] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, ← hform k, Complex.ofReal_re]

 
theorem ode_isEigenvalue_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    IsEigenvalue (A.map ((↑) : ℝ → ℂ)) μ ↔
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
  have key : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map ((↑) : ℝ → ℂ)).det =
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) := by
    rw [det_fin_two, det_fin_two, trace_fin_two]
    simp
    ring
  rw [isEigenvalue_iff_eval_charPoly, charPoly_eval, key]

 
theorem ode_re_neg_of_root {τ δ : ℝ} {μ : ℂ} (hτ : τ < 0) (hδ : 0 < δ)
    (h : μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ) = 0) : μ.re < 0 := by
  have hre : μ.re ^ 2 - μ.im ^ 2 - τ * μ.re + δ = 0 := by
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, Complex.zero_re] at h'
    linear_combination h'
  have him : μ.im * (2 * μ.re - τ) = 0 := by
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, Complex.zero_im] at h'
    linear_combination h'
  by_contra hc
  push Not at hc
  rcases mul_eq_zero.mp him with h3 | h3
  · rw [h3] at hre
    nlinarith [sq_nonneg μ.re, mul_nonneg hc (neg_nonneg.mpr hτ.le)]
  · linarith

 
@[book "cor:dyn-trace-det"]
theorem dyn_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsStableOde A ↔ A.trace < 0 ∧ 0 < A.det := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A.trace ^ 2 - 4 * A.det := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = if 0 ≤ D then (√D : ℂ) else (√(-D) : ℂ) * Complex.I :=
    ⟨_, rfl⟩
  have hs2 : s ^ 2 = (D : ℂ) := by
    rw [hs]
    split_ifs with h
    · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
    · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast
      ring
  have hDc : (D : ℂ) = (A.trace : ℂ) ^ 2 - 4 * (A.det : ℂ) := by
    rw [hD]
    push_cast
    ring
  have hroot : ∀ μ : ℂ, (μ = ((A.trace : ℂ) + s) / 2 ∨ μ = ((A.trace : ℂ) - s) / 2) →
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
    rintro μ (rfl | rfl)
    · linear_combination (1 / 4 : ℂ) * hs2 + (1 / 4 : ℂ) * hDc
    · linear_combination (1 / 4 : ℂ) * hs2 + (1 / 4 : ℂ) * hDc
  constructor
  · intro hst
    by_contra hc
    have hsre : 0 ≤ D → s.re = √D := fun h => by simp [hs, h]
    have hsre' : D < 0 → s.re = 0 := fun h => by simp [hs, not_le.mpr h]
    have key : 0 ≤ A.trace + s.re := by
      rcases le_or_gt 0 D with hD0 | hD0
      · rw [hsre hD0]
        rcases not_and_or.mp hc with h1 | h1
        · push Not at h1
          linarith [Real.sqrt_nonneg D]
        · push Not at h1
          have h2 : |A.trace| ≤ √D := Real.abs_le_sqrt (by rw [hD]; linarith)
          linarith [neg_abs_le A.trace]
      · rw [hsre' hD0, add_zero]
        rcases not_and_or.mp hc with h1 | h1
        · push Not at h1
          exact h1
        · push Not at h1
          rw [hD] at hD0
          nlinarith [sq_nonneg A.trace]
    have hμre : (((A.trace : ℂ) + s) / 2).re = (A.trace + s.re) / 2 := by simp
    obtain ⟨v, hv, hAv⟩ :=
      (ode_isEigenvalue_two_iff A (((A.trace : ℂ) + s) / 2)).mpr (hroot _ (Or.inl rfl))
    exact ode_not_stable_of_eigen hv hAv (by rw [hμre]; linarith) hst
  · rintro ⟨hτ, hδ⟩
    by_cases hD0 : D = 0
    · intro x hx
      have hD0' : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
        rw [hD, trace_fin_two, det_fin_two] at hD0
        exact hD0
      obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = A.trace / 2 := ⟨_, rfl⟩
      have hm : m < 0 := by rw [hm_def]; linarith
      obtain ⟨N, hN_def⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℝ, N = A - m • 1 := ⟨_, rfl⟩
      have hm2 : m = (A 0 0 + A 1 1) / 2 := by rw [hm_def, trace_fin_two]
      have hN : N = !![A 0 0 - m, A 0 1; A 1 0, A 1 1 - m] := by
        rw [hN_def]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have hN2 : N * N = 0 := by
        rw [hN, mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j
        · change (A 0 0 - m) * (A 0 0 - m) + A 0 1 * A 1 0 = 0
          rw [hm2]
          linear_combination (1 / 4 : ℝ) * hD0'
        · change (A 0 0 - m) * A 0 1 + A 0 1 * (A 1 1 - m) = 0
          rw [hm2]
          ring
        · change A 1 0 * (A 0 0 - m) + (A 1 1 - m) * A 1 0 = 0
          rw [hm2]
          ring
        · change A 1 0 * A 0 1 + (A 1 1 - m) * (A 1 1 - m) = 0
          rw [hm2]
          linear_combination (1 / 4 : ℝ) * hD0'
      have hAw : ∀ w, A *ᵥ w = N *ᵥ w + m • w := fun w => by
        rw [hN_def, sub_mulVec, smul_mulVec, one_mulVec, sub_add_cancel]
      have hNN : N *ᵥ (N *ᵥ x 0) = 0 := by rw [mulVec_mulVec, hN2, zero_mulVec]
      have hy : IsOdeSolution A
          (fun t => Real.exp (m * t) • x 0 + (t * Real.exp (m * t)) • (N *ᵥ x 0)) := by
        intro t
        have he := ((hasDerivAt_id' t).const_mul m).exp
        have h := (he.smul_const (x 0)).add (((hasDerivAt_id' t).mul he).smul_const (N *ᵥ x 0))
        convert h using 1
        change A *ᵥ (Real.exp (m * t) • x 0 + (t * Real.exp (m * t)) • (N *ᵥ x 0)) = _
        rw [hAw, mulVec_add, mulVec_smul, mulVec_smul, hNN]
        module
      have hxy := ode_unique hx hy (by simp)
      rw [hxy]
      have h1 : Tendsto (fun t : ℝ => Real.exp (m * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hm)
      have h2 : Tendsto (fun t : ℝ => t * Real.exp (m * t)) atTop (𝓝 0) := by
        have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop (neg_pos.mpr hm))).const_mul (-m⁻¹)
        rw [mul_zero] at h
        refine h.congr fun t => ?_
        have e : -(-m * t) = m * t := by ring
        simp only [Function.comp_apply, id_eq, pow_one, e]
        calc _ = (m⁻¹ * m) * (t * Real.exp (m * t)) := by ring
          _ = t * Real.exp (m * t) := by rw [inv_mul_cancel₀ hm.ne, one_mul]
      simpa using (h1.smul_const (x 0)).add (h2.smul_const (N *ᵥ x 0))
    · have hs0 : s ≠ 0 := by
        intro h
        apply hD0
        have h' : (D : ℂ) = 0 := by rw [← hs2, h]; ring
        exact_mod_cast h'
      have hne : ((A.trace : ℂ) + s) / 2 ≠ ((A.trace : ℂ) - s) / 2 := by
        intro h
        apply hs0
        linear_combination h
      have hinj : Function.Injective ![((A.trace : ℂ) + s) / 2, ((A.trace : ℂ) - s) / 2] := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hne hij).elim
        · exact (hne hij.symm).elim
        · rfl
      have heig : ∀ i, IsEigenvalue (A.map ((↑) : ℝ → ℂ))
          (![((A.trace : ℂ) + s) / 2, ((A.trace : ℂ) - s) / 2] i) := by
        intro i
        fin_cases i
        · exact (ode_isEigenvalue_two_iff A _).mpr (hroot _ (Or.inl rfl))
        · exact (ode_isEigenvalue_two_iff A _).mpr (hroot _ (Or.inr rfl))
      classical
      obtain ⟨P, D', hP, hdiag, hA⟩ := isDiagonalizable_of_distinct _ _ hinj heig
      rw [← hdiag.diagonal_diag] at hA
      have hcol := (mul_eq_mul_diagonal_iff _ P _).mp ((eq_mul_mul_inv_iff _ P _ hP).mp hA)
      refine ((ode_stability A P _ hP hA).1).mpr fun i => ?_
      have hv : P.col i ≠ 0 := (Matrix.linearIndependent_cols_of_isUnit hP).ne_zero i
      exact ode_re_neg_of_root hτ hδ ((ode_isEigenvalue_two_iff A _).mp ⟨_, hv, hcol i⟩)

end Math3.A1
```
-/

/-!
## A1 Chapter 10: Inner products and orthogonality

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch10Orthogonality.lean) · 34 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 10 of the volume A1.

* `IsInnerProduct ip` lists the rules of an inner product on a real vector space. Mathlib's
  `InnerProductSpace ℝ V` obeys them, and each inner product gives a Mathlib
  `InnerProductSpace.Core`. From then on the module works in a Mathlib inner product space `V`,
  where `⟪u, v⟫_ℝ` is the inner product and `‖v‖` the length.
* `IsOrthogonalSet`, `IsOrthonormalList` and `IsOrthonormalBasis` are the lists of the book. They
  are Mathlib's `Orthonormal` and `OrthonormalBasis`.
* `orthComplement W` is the complement `W^⊥`, the set of Mathlib's `Wᗮ`. On `ℝ^n` with the dot
  product, `dotComplement W` is the complement and `IsDotProjection` the projection; the
  statements about all of `ℝ^n` use `EuclideanSpace ℝ (Fin n)`, which is `ℝ^n` with the dot
  product.
* `IsOrthProjection W b p` says that `p` is the orthogonal projection of `b` on `W`.
  `projMatrix A` is the projection matrix `A (Aᵀ A)⁻¹ Aᵀ`.
* `gsVec`, `gsQ` and `gsR` follow the Gram-Schmidt algorithm of the book: the vectors `v j`,
  the unit vectors `q j` and the numbers `r i j`. They agree with Mathlib's `gramSchmidt` and
  `gramSchmidtNormed`. `qrQ A` and `qrR A` are the factors of the QR factorization that the
  process gives on the columns of `A`.
* `IsOrthogonalMatrix Q` says `Qᵀ Q = I`, which is membership in Mathlib's `orthogonalGroup`.
  `householder v` is the Householder reflection `I - 2 v vᵀ / (vᵀ v)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.A1.Ch05Dimension

 

open Matrix Module
open scoped InnerProductSpace

namespace Math3.A1

 

section Rules

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

 

@[book "def:inner-product"]
def IsInnerProduct (ip : V → V → ℝ) : Prop :=
  (∀ u v, ip u v = ip v u) ∧ (∀ u w v, ip (u + w) v = ip u v + ip w v) ∧
    (∀ (c : ℝ) u v, ip (c • u) v = c * ip u v) ∧ (∀ v, 0 ≤ ip v v) ∧ ∀ v, ip v v = 0 → v = 0

 
@[reducible]
def IsInnerProduct.toCore {ip : V → V → ℝ} (h : IsInnerProduct ip) :
    InnerProductSpace.Core ℝ V where
  inner := ip
  conj_inner_symm u v := by simp [h.1 u v]
  re_inner_nonneg v := h.2.2.2.1 v
  add_left u w v := h.2.1 u w v
  smul_left u v c := by simp [h.2.2.1]
  definite v := h.2.2.2.2 v

end Rules

section Space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

 
theorem isInnerProduct_inner : IsInnerProduct (fun u v : V => ⟪u, v⟫_ℝ) :=
  ⟨fun u v => real_inner_comm v u, fun u w v => inner_add_left u w v,
    fun c u v => real_inner_smul_left u v c, fun _ => real_inner_self_nonneg,
    fun _ h => inner_self_eq_zero.mp h⟩

 
@[book "def:inner-product-space"]
noncomputable def ipLength (v : V) : ℝ :=
  √⟪v, v⟫_ℝ

 
theorem ipLength_eq_norm (v : V) : ipLength v = ‖v‖ :=
  (norm_eq_sqrt_real_inner v).symm

 
@[book "def:inner-product-space"]
noncomputable def ipDist (u v : V) : ℝ :=
  ipLength (u - v)

 
theorem ipDist_eq_dist (u v : V) : ipDist u v = dist u v := by
  rw [ipDist, ipLength_eq_norm, dist_eq_norm]

 
@[book "def:inner-product-space"]
def IsOrth (u v : V) : Prop :=
  ⟪u, v⟫_ℝ = 0

 

@[book "prop:orth-pythagoras"]
theorem orth_pythagoras (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 ∧
      (IsOrth u v → ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  refine ⟨norm_add_sq_real u v, fun h => ?_⟩
  rw [norm_add_sq_real, show ⟪u, v⟫_ℝ = 0 from h]
  ring

 

@[book "thm:orth-cauchy-schwarz"]
theorem orth_cauchy_schwarz (u v : V) :
    |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ ∧
      (|⟪u, v⟫_ℝ| = ‖u‖ * ‖v‖ ↔ (∃ r : ℝ, u = r • v) ∨ ∃ r : ℝ, v = r • u) ∧
      ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  refine ⟨abs_real_inner_le_norm u v, ?_, norm_add_le u v⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact iff_of_true (by simp) (Or.inl ⟨0, by simp⟩)
  rcases eq_or_ne v 0 with rfl | hv
  · exact iff_of_true (by simp) (Or.inr ⟨0, by simp⟩)
  rw [← Real.norm_eq_abs, norm_inner_eq_norm_iff hu hv]
  constructor
  · rintro ⟨r, -, h⟩
    exact Or.inr ⟨r, h⟩
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · have hr : r ≠ 0 := by
        rintro rfl
        simp at hu
      exact ⟨r⁻¹, inv_ne_zero hr, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
    · exact ⟨r, fun h => hv (by simp [h]), rfl⟩

 

 

@[book "def:orthogonal-set"]
def IsOrthogonalSet {k : ℕ} (u : Fin k → V) : Prop :=
  ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0

theorem isOrthogonalSet_iff {k : ℕ} (u : Fin k → V) :
    IsOrthogonalSet u ↔ Pairwise fun i j => ⟪u i, u j⟫_ℝ = 0 :=
  Iff.rfl

 

@[book "def:orthonormal"]
def IsOrthonormalList {k : ℕ} (q : Fin k → V) : Prop :=
  ∀ i j, ⟪q i, q j⟫_ℝ = if i = j then 1 else 0

 
theorem isOrthonormalList_iff {k : ℕ} (q : Fin k → V) : IsOrthonormalList q ↔ Orthonormal ℝ q :=
  orthonormal_iff_ite.symm

 

@[book "def:orthonormal"]
def IsOrthonormalBasis {n : ℕ} (q : Fin n → V) : Prop :=
  IsOrthonormalList q ∧ IsBasis ℝ q

 
theorem IsOrthonormalBasis.exists_orthonormalBasis {n : ℕ} {q : Fin n → V}
    (h : IsOrthonormalBasis q) : ∃ b : OrthonormalBasis (Fin n) ℝ V, ⇑b = q :=
  ⟨OrthonormalBasis.mk ((isOrthonormalList_iff q).mp h.1) h.2.2.ge, OrthonormalBasis.coe_mk _ _⟩

 
theorem isOrthonormalBasis_orthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V) :
    IsOrthonormalBasis ⇑b :=
  ⟨(isOrthonormalList_iff _).mpr b.orthonormal,
    (linIndep_iff _).mpr b.orthonormal.linearIndependent, by simpa using b.toBasis.span_eq⟩

 

@[book "thm:orthogonal-independent"]
theorem orthogonal_independent :
    (∀ {k : ℕ} (u : Fin k → V), IsOrthogonalSet u → (∀ i, u i ≠ 0) → LinIndep ℝ u) ∧
      (∀ {k : ℕ} (q : Fin k → V), IsOrthonormalList q → LinIndep ℝ q) ∧
      ∀ {n : ℕ} (q : Fin n → V), FiniteDimensional ℝ V → dim ℝ V = n → IsOrthonormalList q →
        IsOrthonormalBasis q := by
  have h2 : ∀ {k : ℕ} (q : Fin k → V), IsOrthonormalList q → LinIndep ℝ q := fun q hq =>
    (linIndep_iff q).mpr ((isOrthonormalList_iff q).mp hq).linearIndependent
  refine ⟨fun u hu h0 => (linIndep_iff u).mpr
    (linearIndependent_of_ne_zero_of_inner_eq_zero h0 hu), h2, fun q _ hV hq => ?_⟩
  exact ⟨hq, (n_vectors_basis hV q).1 (h2 q hq)⟩

 

theorem mem_orthogonal_span_range_iff {ι : Type*} (u : ι → V) (v : V) :
    v ∈ (Submodule.span ℝ (Set.range u))ᗮ ↔ ∀ i, ⟪v, u i⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | zero => exact inner_zero_right v
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

 
theorem eq_zero_of_inner_eq_zero {ι : Type*} {u : ι → V}
    (hu : Submodule.span ℝ (Set.range u) = ⊤) {w : V} (h : ∀ i, ⟪w, u i⟫_ℝ = 0) : w = 0 := by
  have hw := (mem_orthogonal_span_range_iff u w).mpr h
  rwa [hu, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw

 

@[book "prop:orth-coordinates"]
theorem orth_coordinates {n : ℕ} :
    (∀ u : Fin n → V, IsOrthogonalSet u → (∀ i, u i ≠ 0) → IsBasis ℝ u →
      ∀ v, v = ∑ i, (⟪v, u i⟫_ℝ / ⟪u i, u i⟫_ℝ) • u i) ∧
      ∀ q : Fin n → V, IsOrthonormalBasis q → ∀ v, v = ∑ i, ⟪v, q i⟫_ℝ • q i := by
  have h1 : ∀ u : Fin n → V, IsOrthogonalSet u → (∀ i, u i ≠ 0) → IsBasis ℝ u →
      ∀ v, v = ∑ i, (⟪v, u i⟫_ℝ / ⟪u i, u i⟫_ℝ) • u i := by
    intro u hu h0 hb v
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_eq_zero hb.2 fun j => ?_
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.mpr (h0 j)), sub_self]
    · intro i _ hij
      rw [real_inner_smul_left, hu i j hij, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨h1, fun q hq v => ?_⟩
  have hqq : ∀ i, ⟪q i, q i⟫_ℝ = 1 := fun i => by rw [hq.1 i i, ite_eq_left rfl]
  have h := h1 q (fun i j hij => by rw [hq.1 i j, ite_eq_right hij])
    (fun i h0 => by simpa [h0] using hqq i) hq.2 v
  simp only [hqq, div_one] at h
  exact h

 

@[book "prop:orth-parseval"]
theorem orth_parseval {n : ℕ} {q : Fin n → V} (hq : IsOrthonormalBasis q) (a b : Fin n → ℝ) :
    ⟪∑ i, a i • q i, ∑ i, b i • q i⟫_ℝ = ∑ i, a i * b i ∧
      ‖∑ i, a i • q i‖ ^ 2 = ∑ i, a i ^ 2 := by
  have key : ∀ b : Fin n → ℝ, ⟪∑ i, a i • q i, ∑ i, b i • q i⟫_ℝ = ∑ i, a i * b i := by
    intro b
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hq.1 i i, ite_eq_left rfl, mul_one]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hq.1 i j, ite_eq_right hji.symm, mul_zero,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine ⟨key b, ?_⟩
  rw [← real_inner_self_eq_norm_sq, key a]
  simp [sq]

 

 

@[book "def:orthogonal-complement"]
def orthComplement (W : Submodule ℝ V) : Set V :=
  {v | ∀ w ∈ W, ⟪v, w⟫_ℝ = 0}

 
theorem orthComplement_eq (W : Submodule ℝ V) : orthComplement W = (Wᗮ : Set V) := by
  ext v
  exact (Submodule.mem_orthogonal' W v).symm

 

@[book "prop:orth-complement-subspace"]
theorem orth_complement_subspace (W : Submodule ℝ V) :
    (IsSubspace ℝ (orthComplement W) ∧ (W : Set V) ∩ orthComplement W = {0}) ∧
      (∀ {k : ℕ} (w : Fin k → V), Submodule.span ℝ (Set.range w) = W →
        ∀ v, v ∈ orthComplement W ↔ ∀ i, ⟪v, w i⟫_ℝ = 0) ∧
      (∀ U : Submodule ℝ V, U ≤ W → orthComplement W ⊆ orthComplement U) ∧
      orthComplement (⊥ : Submodule ℝ V) = Set.univ ∧
      orthComplement (⊤ : Submodule ℝ V) = {0} := by
  refine ⟨⟨⟨Wᗮ, (orthComplement_eq W).symm⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [orthComplement_eq, ← Submodule.coe_inf, W.inf_orthogonal_eq_bot, Submodule.bot_coe]
  · rintro k w rfl v
    rw [orthComplement_eq, SetLike.mem_coe, mem_orthogonal_span_range_iff]
  · intro U hUW
    rw [orthComplement_eq, orthComplement_eq]
    exact fun x hx => Submodule.orthogonal_le hUW hx
  · rw [orthComplement_eq, Submodule.bot_orthogonal_eq_top, Submodule.top_coe]
  · rw [orthComplement_eq, Submodule.top_orthogonal_eq_bot, Submodule.bot_coe]

end Space

section Dot

variable {m n : ℕ}

 

def dotComplement (W : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ w ∈ W, v ⬝ᵥ w = 0}
  add_mem' {u v} hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' c v hv w hw := by rw [smul_dotProduct, hv w hw, smul_zero]

theorem mem_dotComplement_iff (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    v ∈ dotComplement W ↔ ∀ w ∈ W, v ⬝ᵥ w = 0 :=
  Iff.rfl

 
theorem dotComplement_eq (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    v ∈ dotComplement W ↔
      toEuclidean v ∈ (W.comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)ᗮ := by
  rw [mem_dotComplement_iff, Submodule.mem_orthogonal']
  constructor
  · intro h w hw
    rw [show w = toEuclidean w.ofLp from rfl, inner_toEuclidean]
    exact h _ hw
  · intro h w hw
    have := h (toEuclidean w) hw
    rwa [inner_toEuclidean] at this

 

@[book "prop:fundamental-orthogonality"]
theorem fundamental_orthogonality (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace A = dotComplement (columnSpace Aᵀ) ∧
      nullSpace Aᵀ = dotComplement (columnSpace A) := by
  have key : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      nullSpace A = dotComplement (columnSpace Aᵀ) := by
    intro m n A
    ext x
    rw [mem_nullSpace_iff, mem_dotComplement_iff, (mem_columnSpace_iff Aᵀ 0).2]
    constructor
    · rintro h w ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, h, zero_dotProduct]
    · intro h
      have := h (Aᵀ *ᵥ (A *ᵥ x)) ⟨A *ᵥ x, rfl⟩
      rw [dotProduct_mulVec, vecMul_transpose] at this
      exact dotProduct_self_eq_zero.mp this
  exact ⟨key A, by simpa using key Aᵀ⟩

end Dot

 

@[book "thm:complement"]
theorem complement {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsCompl W Wᗮ ∧ dim ℝ W + dim ℝ Wᗮ = n ∧ Wᗮᗮ = W :=
  ⟨W.isCompl_orthogonal, by simp [dim, W.finrank_add_finrank_orthogonal],
    W.orthogonal_orthogonal⟩

 

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

 

@[book "def:orthogonal-projection"]
def IsOrthProjection (W : Submodule ℝ V) (b p : V) : Prop :=
  p ∈ W ∧ b - p ∈ Wᗮ

 
theorem IsOrthProjection.unique {W : Submodule ℝ V} {b p p' : V} (h : IsOrthProjection W b p)
    (h' : IsOrthProjection W b p') : p = p' := by
  have h2 : p - p' ∈ Wᗮ := by simpa using Wᗮ.sub_mem h'.2 h.2
  have : p - p' ∈ W ⊓ Wᗮ := ⟨W.sub_mem h.1 h'.1, h2⟩
  rwa [W.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at this

 
theorem isOrthProjection_iff (W : Submodule ℝ V) [W.HasOrthogonalProjection] (b p : V) :
    IsOrthProjection W b p ↔ p = W.starProjection b := by
  constructor
  · intro h
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h.1
      fun w hw => (Submodule.mem_orthogonal' W _).mp h.2 w hw).symm
  · rintro rfl
    exact ⟨W.starProjection_apply_mem b, Submodule.sub_starProjection_mem_orthogonal b⟩

 

@[book "prop:orth-projection-formula"]
theorem orth_projection_formula {k : ℕ} {W : Submodule ℝ V} {q : Fin k → V}
    (hq : IsOrthonormalList q) (hW : Submodule.span ℝ (Set.range q) = W) (b : V) :
    IsOrthProjection W b (∑ i, ⟪b, q i⟫_ℝ • q i) := by
  subst hW
  refine ⟨Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rw [mem_orthogonal_span_range_iff]
  intro j
  rw [inner_sub_left, sum_inner, Finset.sum_eq_single j, real_inner_smul_left, hq j j,
    ite_eq_left rfl, mul_one, sub_self]
  · intro i _ hij
    rw [real_inner_smul_left, hq i j, ite_eq_right hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

 

@[book "thm:best-approximation"]
theorem best_approximation {W : Submodule ℝ V} {b p : V} (hp : IsOrthProjection W b p) {w : V}
    (hw : w ∈ W) :
    ‖b - w‖ ^ 2 = ‖b - p‖ ^ 2 + ‖p - w‖ ^ 2 ∧ (w ≠ p → ‖b - p‖ < ‖b - w‖) := by
  have h0 : IsOrth (b - p) (p - w) := by
    rw [IsOrth, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (W.sub_mem hp.1 hw) hp.2
  have h1 : ‖b - w‖ ^ 2 = ‖b - p‖ ^ 2 + ‖p - w‖ ^ 2 := by
    rw [← (orth_pythagoras _ _).2 h0, sub_add_sub_cancel]
  refine ⟨h1, fun hwp => ?_⟩
  have hpos : 0 < ‖p - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwp))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [h1]; nlinarith)

end Projection

section MatrixProjection

variable {m n : ℕ}

 

def IsDotProjection (W : Submodule ℝ (Fin m → ℝ)) (b p : Fin m → ℝ) : Prop :=
  p ∈ W ∧ b - p ∈ dotComplement W

 

@[book "prop:orth-gram-invertible"]
theorem orth_gram_invertible (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace (Aᵀ * A) = nullSpace A ∧
      (LinIndep ℝ A.col → IsUnit (Aᵀ * A) ∧
        ∀ b, IsDotProjection (columnSpace A) b (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)))) := by
  have hN : nullSpace (Aᵀ * A) = nullSpace A := by
    ext x
    rw [mem_nullSpace_iff, mem_nullSpace_iff, ← mulVec_mulVec]
    constructor
    · intro h
      have := congrArg (x ⬝ᵥ ·) h
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_zero] at this
      exact dotProduct_self_eq_zero.mp this
    · intro h
      rw [h, mulVec_zero]
  refine ⟨hN, fun hA => ?_⟩
  have hU : IsUnit (Aᵀ * A) := by
    rw [← mulVec_injective_iff_isUnit]
    have h0 : nullSpace (Aᵀ * A) = ⊥ := by rw [hN]; exact (independence_test A).1.mp hA
    rw [nullSpace, LinearMap.ker_eq_bot] at h0
    exact h0
  have hd : IsUnit (Aᵀ * A).det := (isUnit_iff_isUnit_det _).mp hU
  refine ⟨hU, fun b => ⟨(mem_columnSpace_iff A _).1.mpr ⟨_, rfl⟩, ?_⟩⟩
  rw [mem_dotComplement_iff, (mem_columnSpace_iff A 0).2]
  rintro w ⟨z, rfl⟩
  rw [Matrix.mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec,
    mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec, sub_self, zero_dotProduct]

 
noncomputable def projMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

 

@[book "prop:orth-projection-matrix"]
theorem orth_projection_matrix (A : Matrix (Fin m) (Fin n) ℝ) (hA : LinIndep ℝ A.col) :
    projMatrix A * projMatrix A = projMatrix A ∧ (projMatrix A)ᵀ = projMatrix A ∧
      (∀ b, IsDotProjection (dotComplement (columnSpace A)) b ((1 - projMatrix A) *ᵥ b)) ∧
      ∀ b, IsDotProjection (columnSpace A) b (projMatrix A *ᵥ b) ∧
        b = projMatrix A *ᵥ b + (1 - projMatrix A) *ᵥ b := by
  obtain ⟨hU, hproj⟩ := (orth_gram_invertible A).2 hA
  have hd : IsUnit (Aᵀ * A).det := (isUnit_iff_isUnit_det _).mp hU
  have hP : ∀ b, projMatrix A *ᵥ b = A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := fun b => by
    simp only [projMatrix, mulVec_mulVec, Matrix.mul_assoc]
  have hsplit : ∀ b, IsDotProjection (columnSpace A) b (projMatrix A *ᵥ b) := fun b => by
    rw [hP]
    exact hproj b
  refine ⟨?_, ?_, fun b => ⟨?_, ?_⟩, fun b => ⟨hsplit b, ?_⟩⟩
  · simp only [projMatrix]
    rw [show A * (Aᵀ * A)⁻¹ * Aᵀ * (A * (Aᵀ * A)⁻¹ * Aᵀ) =
      A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * (Aᵀ * A)⁻¹ * Aᵀ by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hd, Matrix.mul_one]
  · simp [projMatrix, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  · rw [sub_mulVec, one_mulVec]
    exact (hsplit b).2
  · rw [sub_mulVec, one_mulVec, sub_sub_cancel, mem_dotComplement_iff]
    intro w hw
    rw [dotProduct_comm]
    exact hw _ (hsplit b).1
  · rw [sub_mulVec, one_mulVec, add_sub_cancel]

end MatrixProjection

 

section GramSchmidt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

 

noncomputable def gsVec (a : Fin n → V) (j : Fin n) : V :=
  a j - ∑ i : {i : Fin n // i < j},
    ⟪a j, ‖gsVec a i‖⁻¹ • gsVec a i⟫_ℝ • (‖gsVec a i‖⁻¹ • gsVec a i)
termination_by j.val
decreasing_by exact i.2

 
noncomputable def gsQ (a : Fin n → V) (j : Fin n) : V :=
  ‖gsVec a j‖⁻¹ • gsVec a j

 

noncomputable def gsR (a : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i < j then ⟪a j, gsQ a i⟫_ℝ else if i = j then ‖gsVec a j‖ else 0

theorem gsVec_eq (a : Fin n → V) (j : Fin n) :
    gsVec a j = a j - ∑ i : {i : Fin n // i < j}, ⟪a j, gsQ a i⟫_ℝ • gsQ a i := by
  rw [gsVec]
  rfl

 
theorem gsVec_eq_gramSchmidt (a : Fin n → V) : gsVec a = InnerProductSpace.gramSchmidt ℝ a := by
  funext j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rw [gsVec_eq, InnerProductSpace.gramSchmidt_def ℝ a j,
      Finset.sum_subtype (Finset.Iio j) (p := (· < j)) (F := inferInstance)
        (fun x => Finset.mem_Iio)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.starProjection_singleton, gsQ, ih i i.2, real_inner_smul_right, smul_smul,
      real_inner_comm]
    congr 1
    simp only [RCLike.ofReal_real_eq_id, id]
    field_simp

 
theorem gsQ_eq_gramSchmidtNormed (a : Fin n → V) :
    gsQ a = InnerProductSpace.gramSchmidtNormed ℝ a := by
  funext j
  simp [gsQ, InnerProductSpace.gramSchmidtNormed, gsVec_eq_gramSchmidt]

 

@[book "thm:gram-schmidt"]
theorem gram_schmidt {a : Fin n → V} (ha : LinIndep ℝ a) :
    (∀ j, 0 < gsR a j j) ∧ IsOrthonormalList (gsQ a) ∧
      ∀ j : Fin n, Submodule.span ℝ (gsQ a '' Set.Iic j) = Submodule.span ℝ (a '' Set.Iic j) := by
  have hli := (linIndep_iff a).mp ha
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · simp only [gsR, of_apply, lt_irrefl, ite_false, ite_true, gsVec_eq_gramSchmidt]
    exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hli)
  · rw [isOrthonormalList_iff, gsQ_eq_gramSchmidtNormed]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal hli
  · rw [gsQ_eq_gramSchmidtNormed, InnerProductSpace.span_gramSchmidtNormed,
      InnerProductSpace.span_gramSchmidt_Iic]

 

theorem sum_gsR_smul_gsQ {a : Fin n → V} (ha : LinIndep ℝ a) (j : Fin n) :
    ∑ i, gsR a i j • gsQ a i = a j := by
  have hpos := (gram_schmidt ha).1 j
  have hv : ‖gsVec a j‖ ≠ 0 := by simpa [gsR] using hpos.ne'
  have hterm : ∀ i, gsR a i j • gsQ a i =
      (if i < j then ⟪a j, gsQ a i⟫_ℝ • gsQ a i else 0) +
        (if i = j then ‖gsVec a j‖ • gsQ a j else 0) := by
    intro i
    rcases lt_trichotomy i j with h | rfl | h
    · simp [gsR, h, h.ne]
    · simp [gsR]
    · simp [gsR, h.not_gt, h.ne']
  have hq : ‖gsVec a j‖ • gsQ a j = gsVec a j := by
    rw [gsQ, smul_smul, mul_inv_cancel₀ hv, one_smul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Fintype.sum_ite_eq', hq,
    ← Finset.sum_filter,
    Finset.sum_subtype _ (p := (· < j)) (F := inferInstance) (fun x => by simp), gsVec_eq,
    add_sub_cancel]

end GramSchmidt

 

section Exists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

 

@[book "cor:orth-basis-exists"]
theorem orth_basis_exists [FiniteDimensional ℝ V] :
    (∃ q : Fin (dim ℝ V) → V, IsOrthonormalBasis q) ∧
      ∀ {k : ℕ} (q : Fin k → V), IsOrthonormalList q →
        ∃ hk : k ≤ dim ℝ V, ∃ q' : Fin (dim ℝ V) → V, IsOrthonormalBasis q' ∧
          ∀ i, q' (Fin.castLE hk i) = q i := by
  refine ⟨⟨_, isOrthonormalBasis_orthonormalBasis (stdOrthonormalBasis ℝ V)⟩, fun {k} q hq => ?_⟩
  have hk : k ≤ dim ℝ V := by
    have := ((isOrthonormalList_iff q).mp hq).linearIndependent.fintype_card_le_finrank
    simpa [dim] using this
  let v : Fin (dim ℝ V) → V := fun i => if h : i.val < k then q ⟨i, h⟩ else 0
  have hvq : ∀ a : Fin k, v (Fin.castLE hk a) = q a := fun a => by simp [v]
  have hv : Orthonormal ℝ ((Set.range (Fin.castLE hk)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    simp only [Set.domRestrict_apply, hvq, hq a b]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [ite_eq_right hab,
        ite_eq_right fun h => hab (Fin.castLE_injective hk (congrArg Subtype.val h))]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  exact ⟨hk, ⇑b, isOrthonormalBasis_orthonormalBasis b, fun a => by rw [hb _ ⟨a, rfl⟩, hvq]⟩

 

@[book "cor:orth-complement-any"]
theorem orth_complement_any [FiniteDimensional ℝ V] (W : Submodule ℝ V) :
    (∀ b, ∃ p, IsOrthProjection W b p) ∧ IsCompl W Wᗮ ∧ dim ℝ W + dim ℝ Wᗮ = dim ℝ V ∧
      Wᗮᗮ = W :=
  ⟨fun b => ⟨W.starProjection b, (isOrthProjection_iff W b _).mpr rfl⟩, W.isCompl_orthogonal,
    W.finrank_add_finrank_orthogonal, W.orthogonal_orthogonal⟩

end Exists

 

section QR

variable {m n : ℕ}

 

@[book "def:qr-factorization"]
def IsQR (A Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A = Q * R ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular

 
theorem isOrthonormalList_col_iff (Q : Matrix (Fin m) (Fin n) ℝ) :
    IsOrthonormalList (fun j => toEuclidean (Q.col j)) ↔ Qᵀ * Q = 1 := by
  rw [← Matrix.ext_iff]
  simp [IsOrthonormalList, inner_toEuclidean, Matrix.mul_apply, Matrix.one_apply, dotProduct]

 

theorem eq_diagonal_of_orthogonal_upperTriangular {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : Dᵀ * D = 1) (hU : D.IsUpperTriangular) :
    (∀ i j, i ≠ j → D i j = 0) ∧ ∀ i, D i i = 1 ∨ D i i = -1 := by
  have hinv : D⁻¹ = Dᵀ := inv_eq_left_inv hD
  let := invertibleOfLeftInverse D Dᵀ hD
  have hT : Dᵀ.IsUpperTriangular := by
    rw [← hinv]
    exact blockTriangular_inv_of_blockTriangular hU
  have hoff : ∀ i j, i ≠ j → D i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hT h
    · exact hU h
  refine ⟨hoff, fun i => ?_⟩
  have h1 := congrFun (congrFun hD i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq, transpose_apply] at h1
  · exact mul_self_eq_one_iff.mp h1
  · intro k _ hk
    rw [transpose_apply, hoff k i hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

 
theorem isQR_unique {A Q₁ Q₂ : Matrix (Fin m) (Fin n) ℝ} {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsQR A Q₁ R₁) (h₂ : IsQR A Q₂ R₂) (hp₁ : ∀ i, 0 < R₁ i i) (hp₂ : ∀ i, 0 < R₂ i i) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  obtain ⟨hA₁, hQ₁, hU₁⟩ := h₁
  obtain ⟨hA₂, hQ₂, hU₂⟩ := h₂
  have hdet : IsUnit R₁.det := by
    rw [det_of_isUpperTriangular hU₁]
    exact (Finset.prod_pos fun i _ => hp₁ i).ne'.isUnit
  let := invertibleOfIsUnitDet R₁ hdet
  obtain ⟨D, hD⟩ : ∃ D, D = R₂ * R₁⁻¹ := ⟨_, rfl⟩
  have hDR : D * R₁ = R₂ := by
    rw [hD, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hQD : Q₁ = Q₂ * D := by
    rw [hD, ← Matrix.mul_assoc, ← hA₂, hA₁, Matrix.mul_assoc, mul_nonsing_inv _ hdet,
      Matrix.mul_one]
  have hDU : D.IsUpperTriangular := by
    rw [hD]
    exact hU₂.mul (blockTriangular_inv_of_blockTriangular hU₁)
  have hDD : Dᵀ * D = 1 := by
    have := hQ₁
    rw [hQD, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂ᵀ, hQ₂, Matrix.one_mul]
      at this
    exact this
  obtain ⟨hoff, hdiag⟩ := eq_diagonal_of_orthogonal_upperTriangular hDD hDU
  have hD1 : ∀ i, D i i = 1 := by
    intro i
    have h := congrFun (congrFun hDR i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff i k hk.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    rcases hdiag i with h1 | h1
    · exact h1
    · have h2 := hp₂ i
      rw [← h, h1] at h2
      have h3 := hp₁ i
      linarith
  have hD : D = 1 := by
    ext i j
    by_cases hij : i = j
    · rw [hij, hD1, Matrix.one_apply_eq]
    · rw [hoff i j hij, Matrix.one_apply_ne hij]
  exact ⟨by rw [hQD, hD, Matrix.mul_one], by rw [← hDR, hD, Matrix.one_mul]⟩

 

noncomputable def eucCols (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  toEuclidean (A.col j)

theorem linIndep_eucCols {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinIndep ℝ A.col) :
    LinIndep ℝ (eucCols A) := by
  rw [linIndep_iff] at hA ⊢
  exact hA.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

 

noncomputable def qrQ (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => gsQ (eucCols A) j i

 

noncomputable def qrR (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gsR (eucCols A)

 

@[book "thm:qr"]
theorem qr (A : Matrix (Fin m) (Fin n) ℝ) (hA : LinIndep ℝ A.col) :
    (∃! QR : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQR A QR.1 QR.2 ∧ ∀ i, 0 < QR.2 i i) ∧
      IsQR A (qrQ A) (qrR A) ∧ ∀ i, 0 < qrR A i i := by
  have ha := linIndep_eucCols hA
  have hgs := gram_schmidt ha
  have hex : IsQR A (qrQ A) (qrR A) ∧ ∀ i, 0 < qrR A i i := by
    refine ⟨⟨?_, ?_, fun i j h => ?_⟩, hgs.1⟩
    · ext i j
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x i) (sum_gsR_smul_gsQ ha j)
      simp only [eucCols, toEuclidean, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply, show A i j = A.col j i from rfl, ← h]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · rw [← isOrthonormalList_col_iff]
      exact hgs.2.1
    · have h' : j < i := h
      simp [qrR, gsR, h'.not_gt, h'.ne']
  refine ⟨⟨(qrQ A, qrR A), hex, fun QR hQR => ?_⟩, hex⟩
  obtain ⟨h1, h2⟩ := isQR_unique hQR.1 hex.1 hQR.2 hex.2
  exact Prod.ext h1 h2

end QR

 

section OrthogonalMatrix

variable {n : ℕ}

 
@[book "def:orthogonal-matrix"]
def IsOrthogonalMatrix (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1

 
theorem isOrthogonalMatrix_iff_mem (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsOrthogonalMatrix Q ↔ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).symm

 

@[book "prop:orthogonal-matrix"]
theorem orthogonal_matrix (Q : Matrix (Fin n) (Fin n) ℝ) :
    [Qᵀ * Q = 1, Q * Qᵀ = 1 ∧ IsUnit Q ∧ Q⁻¹ = Qᵀ, ∀ x, length (Q *ᵥ x) = length x,
      ∀ x y, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y].TFAE := by
  tfae_have 1 → 2 := fun h =>
    ⟨mul_eq_one_comm.mp h, (isUnit_iff_isUnit_det Q).mpr (isUnit_det_of_left_inverse h),
      inv_eq_left_inv h⟩
  tfae_have 2 → 1 := fun h => mul_eq_one_comm.mp h.1
  tfae_have 1 → 4 := fun h x y => by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, h, vecMul_one]
  tfae_have 4 → 3 := fun h x => by
    rw [length, length, h]
  tfae_have 3 → 4 := fun h x y => by
    have hsq : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := fun x => by
      rw [← length_sq, ← length_sq, h]
    have := hsq (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsq] at this
    rw [dotProduct_comm (Q *ᵥ y) (Q *ᵥ x), dotProduct_comm y x] at this
    linarith
  tfae_have 4 → 1 := fun h => by
    ext i j
    have h1 := h (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one] at h1
    rw [show (Qᵀ * Q) i j = Q.col i ⬝ᵥ Q.col j from rfl, h1]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij, Ne.symm hij]
  tfae_finish

 

@[book "prop:orth-matrix-group"]
theorem orth_matrix_group {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthogonalMatrix Q)
    (h₁ : IsOrthogonalMatrix Q₁) (h₂ : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix (Q₁ * Q₂) ∧ Q⁻¹ = Qᵀ ∧ IsOrthogonalMatrix Q⁻¹ ∧
      (Q.det = 1 ∨ Q.det = -1) := by
  have hinv : Q⁻¹ = Qᵀ := inv_eq_left_inv hQ
  refine ⟨?_, hinv, ?_, ?_⟩
  · rw [IsOrthogonalMatrix, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, h₁,
      Matrix.one_mul, h₂]
  · rw [IsOrthogonalMatrix, hinv, transpose_transpose]
    exact mul_eq_one_comm.mp hQ
  · apply mul_self_eq_one_iff.mp
    have := congrArg det hQ
    rwa [det_mul, det_transpose, det_one] at this

 
theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination h
  have hz0 : (⟨a, b⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
  exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg hz0, hz, div_one],
    by rw [Complex.sin_arg, hz, div_one]⟩

 

@[book "prop:orth-two-by-two"]
theorem orth_two_by_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsOrthogonalMatrix Q) :
    (∃ θ : ℝ, (Q = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] ∧ Q.det = 1) ∨
      (Q = !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ] ∧ Q.det = -1)) ∧
      (∀ θ φ r : ℝ, !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] *ᵥ
        ![r * Real.cos φ, r * Real.sin φ] = ![r * Real.cos (φ + θ), r * Real.sin (φ + θ)]) ∧
      ∀ θ : ℝ, !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ] *ᵥ
          ![Real.cos (θ / 2), Real.sin (θ / 2)] = ![Real.cos (θ / 2), Real.sin (θ / 2)] ∧
        !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ] *ᵥ
          ![-Real.sin (θ / 2), Real.cos (θ / 2)] = -![-Real.sin (θ / 2), Real.cos (θ / 2)] := by
  refine ⟨?_, fun θ φ r => ?_, fun θ => ?_⟩
  · have e00 : Q 0 0 * Q 0 0 + Q 1 0 * Q 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 0
    have e01 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 1
    have e11 : Q 0 1 * Q 0 1 + Q 1 1 * Q 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 1) 1
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (a := Q 0 0) (b := Q 1 0) (by linear_combination e00)
    have hb : Q 0 1 = -(Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * Q 1 0 := by
      linear_combination (-Q 0 1) * e00 + Q 0 0 * e01
    have hd : Q 1 1 = (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * Q 0 0 := by
      linear_combination (-Q 1 1) * e00 + Q 1 0 * e01
    have hl : (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) = 1 := by
      linear_combination (Q 0 1 ^ 2 + Q 1 1 ^ 2) * e00 + e11 -
        (Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1) * e01
    refine ⟨θ, ?_⟩
    rw [det_fin_two]
    rcases mul_self_eq_one_iff.mp hl with h | h
    · rw [h] at hb hd
      refine Or.inl ⟨?_, h⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hs, hb, hd]
    · rw [h] at hb hd
      refine Or.inr ⟨?_, h⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hs, hb, hd]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_add, Real.sin_add]
      <;> ring
  · have h := Real.sin_sq_add_cos_sq (θ / 2)
    have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr 1
      ring
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    rw [hc, hs]
    constructor
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · linear_combination (2 * Real.cos (θ / 2)) * h
      · ring
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linear_combination (-2 * Real.cos (θ / 2)) * h

end OrthogonalMatrix

 

section Householder

variable {m : ℕ}

 

@[book "def:householder-reflection"]
noncomputable def householder (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

 
theorem householder_mulVec (v x : Fin m → ℝ) :
    householder v *ᵥ x = x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v := by
  rw [householder, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]
  congr 2
  ring

 

@[book "prop:orth-householder"]
theorem orth_householder {v : Fin m → ℝ} (hv : v ≠ 0) :
    (householder v)ᵀ = householder v ∧ (householder v)ᵀ * householder v = 1 ∧
      householder v * householder v = 1 ∧ householder v *ᵥ v = -v ∧
      (∀ w, v ⬝ᵥ w = 0 → householder v *ᵥ w = w) ∧ IsOrthogonalMatrix (householder v) := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
  have hT : (householder v)ᵀ = householder v := by
    simp [householder, transpose_sub, transpose_smul, transpose_vecMulVec]
  have hHH : householder v * householder v = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, one_mulVec]
    set x : Fin m → ℝ := Pi.single i 1
    rw [householder_mulVec, householder_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_sub, ← add_smul]
    have hc : 2 * (v ⬝ᵥ x) / (v ⬝ᵥ v) +
        2 * (v ⬝ᵥ x - 2 * (v ⬝ᵥ x) / (v ⬝ᵥ v) * (v ⬝ᵥ v)) / (v ⬝ᵥ v) = 0 := by
      field_simp
      ring
    rw [hc, zero_smul, sub_zero]
  refine ⟨hT, by rw [hT, hHH], hHH, ?_, fun w hw => ?_, by rw [IsOrthogonalMatrix, hT, hHH]⟩
  · rw [householder_mulVec, mul_div_assoc, div_self hvv, mul_one, two_smul]
    abel
  · rw [householder_mulVec, hw, mul_zero, zero_div, zero_smul, sub_zero]

 

@[book "prop:orth-householder-target"]
theorem orth_householder_target {x y : Fin m → ℝ} (hne : x ≠ y) (h : length x = length y) :
    householder (x - y) *ᵥ x = y := by
  have hxy : x ⬝ᵥ x = y ⬝ᵥ y := by rw [← length_sq, ← length_sq, h]
  have hv : (x - y) ⬝ᵥ (x - y) ≠ 0 := fun h0 =>
    hne (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0))
  have hvx : (x - y) ⬝ᵥ (x - y) = 2 * ((x - y) ⬝ᵥ x) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
    linarith
  rw [householder_mulVec, ← hvx, div_self hv, one_smul, sub_sub_cancel]

end Householder

end Math3.A1
```
-/

/-!
## A1 Chapter 11: Least squares

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch11LeastSquares.lean) · 19 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 11 of the volume A1. A matrix is
`A : Mat m n`, a vector is `Vec n`, and lengths are the `length` of Chapter 1.

* `residual A b x` is `b - A x`, and `IsLeastSquares A b x̂` says that the residual of `x̂` is as
  short as possible. The projection `colProj A b` of `b` on the column space is Mathlib's
  `Submodule.starProjection` in `EuclideanSpace ℝ (Fin m)`.
* The least squares solutions are the solutions of the `normalEquations`, `Aᵀ A x = Aᵀ b`. They
  always exist, they differ by vectors of `N(A)`, and they are unique when the columns of `A` are
  independent. The matrix `Aᵀ A` has the null space and the rank of `A`.
* `det (Aᵀ A)` is the square of the product of the diagonal of `R` in `A = Q R`.
* Fitting: the regression line `IsRegressionLine t y c d` and its formulas with the means, and the
  unique polynomial fit with the matrix `polyMatrix d t`.
* QR: the least squares solution solves `R x̂ = Qᵀ b`.
* Approximation of functions: the sample times `sampleTime N k = 2πk/N`, the sampled cosines and
  sines `cosVec N j` and `sinVec N j`, their orthogonality, the discrete Fourier coefficients
  `fourierA` and `fourierB`, and the best trigonometric polynomial `trigPoly n a b`.
* Conditioning: `stretchMax A` and `stretchMin A` are the largest and least values of
  `‖A x‖ / ‖x‖`, `condNumber A` is their ratio, and it bounds the change of the solution.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Math3.A1.Ch05Dimension
import Math3.A1.Ch06LinearMaps

 

open Matrix Finset Real

namespace Math3.A1

section LeastSquares

variable {m n : ℕ}

 

 
theorem length_le_length_iff (u v : Vec m) : length u ≤ length v ↔ u ⬝ᵥ u ≤ v ⬝ᵥ v :=
  Real.sqrt_le_sqrt_iff (dot_self_nonneg v)

 
theorem length_zero : length (0 : Vec m) = 0 :=
  (length_rules (0 : Vec m) 1).2.mpr rfl

 
theorem length_pos_iff (v : Vec m) : 0 < length v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, (length_rules v 1).2]
  exact and_iff_right (length_nonneg v)

 
theorem dot_mulVec_eq (A : Mat m n) (r : Vec m) (x : Vec n) :
    r ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ r) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

 
theorem dot_sub_mulVec (A : Mat m n) (r : Vec m) (y : Vec n) :
    (r - A *ᵥ y) ⬝ᵥ (r - A *ᵥ y) =
      r ⬝ᵥ r - 2 * (y ⬝ᵥ (Aᵀ *ᵥ r)) + (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
  have h : r ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ r) := by
    rw [dot_mulVec_eq, dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm (A *ᵥ y) r, h]
  ring

 
theorem transpose_mulVec_eq_zero_iff (A : Mat m n) (r : Vec m) :
    Aᵀ *ᵥ r = 0 ↔ ∀ w ∈ columnSpace A, r ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw
    obtain ⟨x, rfl⟩ := ((mem_columnSpace_iff A w).1).mp hw
    rw [dot_mulVec_eq, h, zero_dotProduct]
  · intro h
    have hw : A *ᵥ (Aᵀ *ᵥ r) ∈ columnSpace A := ((mem_columnSpace_iff A _).1).mpr ⟨_, rfl⟩
    have h0 := h _ hw
    rw [dot_mulVec_eq] at h0
    exact dotProduct_self_eq_zero.mp h0

 

 

@[book "def:residual"]
def residual (A : Mat m n) (b : Vec m) (x : Vec n) : Vec m :=
  b - A *ᵥ x

 

@[book "def:least-squares-solution"]
def IsLeastSquares (A : Mat m n) (b : Vec m) (xh : Vec n) : Prop :=
  ∀ x, length (residual A b xh) ≤ length (residual A b x)

 

theorem isLeastSquares_iff_isMinOn (A : Mat m n) (b : Vec m) (xh : Vec n) :
    IsLeastSquares A b xh ↔ IsMinOn (fun x => ‖toEuclidean (b - A *ᵥ x)‖) Set.univ xh := by
  simp only [IsLeastSquares, residual, length_eq_norm, isMinOn_univ_iff]

 
theorem isLeastSquares_iff_transpose_mulVec_residual (A : Mat m n) (b : Vec m) (xh : Vec n) :
    IsLeastSquares A b xh ↔ Aᵀ *ᵥ (b - A *ᵥ xh) = 0 := by
  constructor
  · intro h
    set r := b - A *ᵥ xh with hr
    set g := Aᵀ *ᵥ r with hg
    have key : ∀ s : ℝ, 0 ≤ -2 * s * (g ⬝ᵥ g) + s ^ 2 * ((A *ᵥ g) ⬝ᵥ (A *ᵥ g)) := by
      intro s
      have h1 := (length_le_length_iff _ _).mp (h (xh + s • g))
      have e : residual A b (xh + s • g) = r - A *ᵥ (s • g) := by
        simp only [residual, hr, mulVec_add]
        abel
      rw [e, dot_sub_mulVec] at h1
      simp only [residual, ← hr, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at h1
      nlinarith
    set a := g ⬝ᵥ g with ha
    set c := (A *ᵥ g) ⬝ᵥ (A *ᵥ g) with hc
    have hc0 : 0 ≤ c := dot_self_nonneg _
    have ha0 : 0 ≤ a := dot_self_nonneg _
    set s := a / (c + 1) with hs
    have has : a = s * (c + 1) := by
      rw [hs, div_mul_cancel₀]
      linarith
    have h2 := key s
    rw [has] at h2
    have hs2 : s ^ 2 * (c + 2) ≤ 0 := by nlinarith
    have hs0 : s ^ 2 ≤ 0 := by nlinarith [sq_nonneg s]
    have hs' : s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm hs0 (sq_nonneg s))
    have ha' : a = 0 := by rw [has, hs', zero_mul]
    exact dotProduct_self_eq_zero.mp ha'
  · intro h x
    rw [length_le_length_iff]
    have e : residual A b x = (b - A *ᵥ xh) - A *ᵥ (x - xh) := by
      simp only [residual, mulVec_sub]
      abel
    rw [e, dot_sub_mulVec, h, dotProduct_zero]
    simp only [residual]
    nlinarith [dot_self_nonneg (A *ᵥ (x - xh))]

 
theorem normal_iff_transpose_mulVec_residual (A : Mat m n) (b : Vec m) (x : Vec n) :
    (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ Aᵀ *ᵥ (b - A *ᵥ x) = 0 := by
  rw [mulVec_sub, sub_eq_zero, mulVec_mulVec, eq_comm]

 

 

noncomputable def colSpaceE (A : Mat m n) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (columnSpace A).comap (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap

 

noncomputable def colProj (A : Mat m n) (b : Vec m) : Vec m :=
  ((colSpaceE A).starProjection (toEuclidean b)).ofLp

 
theorem inner_eq_dotProduct (u w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u w = u.ofLp ⬝ᵥ w.ofLp := by
  simpa using inner_toEuclidean u.ofLp w.ofLp

 

theorem eq_colProj_iff (A : Mat m n) (b v : Vec m) :
    v = colProj A b ↔ v ∈ columnSpace A ∧ ∀ w ∈ columnSpace A, (b - v) ⬝ᵥ w = 0 := by
  constructor
  · rintro rfl
    refine ⟨(colSpaceE A).starProjection_apply_mem (toEuclidean b), fun w hw => ?_⟩
    have h := (colSpaceE A).starProjection_inner_eq_zero (toEuclidean b) (toEuclidean w) hw
    rw [inner_eq_dotProduct] at h
    simpa [colProj] using h
  · rintro ⟨hv, ho⟩
    have h : (colSpaceE A).starProjection (toEuclidean b) = toEuclidean v := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w hw => ?_
      rw [inner_eq_dotProduct]
      simpa using ho w.ofLp hw
    simp [colProj, h]

 

@[book "prop:lsq-projection"]
theorem isLeastSquares_iff_eq_colProj (A : Mat m n) (b : Vec m) :
    (∀ xh, IsLeastSquares A b xh ↔ A *ᵥ xh = colProj A b) ∧ (∃ xh, IsLeastSquares A b xh) ∧
      (∀ xh, IsLeastSquares A b xh → residual A b xh = b - colProj A b) ∧
      ∀ w ∈ columnSpace A, Orthogonal (b - colProj A b) w := by
  have hiff : ∀ xh, IsLeastSquares A b xh ↔ A *ᵥ xh = colProj A b := by
    intro xh
    rw [isLeastSquares_iff_transpose_mulVec_residual, transpose_mulVec_eq_zero_iff,
      eq_colProj_iff]
    exact (and_iff_right (((mem_columnSpace_iff A _).1).mpr ⟨xh, rfl⟩)).symm
  have hp := (eq_colProj_iff A b (colProj A b)).mp rfl
  refine ⟨hiff, ?_, fun xh hx => ?_, hp.2⟩
  · obtain ⟨x, hx⟩ := ((mem_columnSpace_iff A _).1).mp hp.1
    exact ⟨x, (hiff x).mpr hx⟩
  · rw [residual, (hiff xh).mp hx]

 

 

@[book "thm:normal-equations"]
theorem isLeastSquares_iff_normal (A : Mat m n) (b : Vec m) (xh : Vec n) :
    IsLeastSquares A b xh ↔ (Aᵀ * A) *ᵥ xh = Aᵀ *ᵥ b := by
  rw [normal_iff_transpose_mulVec_residual, isLeastSquares_iff_transpose_mulVec_residual]

 

@[book "def:normal-equations"]
def normalEquations (A : Mat m n) (b : Vec m) : LinearSystem ℝ n n :=
  (Aᵀ * A, Aᵀ *ᵥ b)

 
theorem normalEquations_isSolution_iff (A : Mat m n) (b : Vec m) (x : Vec n) :
    (normalEquations A b).IsSolution x ↔ (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b :=
  Iff.rfl

 

@[book "thm:ata-invertible"]
theorem transpose_mul_self_spec (A : Mat m n) :
    nullSpace (Aᵀ * A) = nullSpace A ∧ (Aᵀ * A).rank = A.rank ∧
      (IsUnit (Aᵀ * A) ↔ LinIndep ℝ A.col) := by
  have hN : nullSpace (Aᵀ * A) = nullSpace A := by
    ext x
    simp only [mem_nullSpace_iff]
    constructor
    · intro h
      have h2 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
        rw [dot_mulVec_eq, mulVec_mulVec, h, zero_dotProduct]
      exact dotProduct_self_eq_zero.mp h2
    · intro h
      rw [← mulVec_mulVec, h, mulVec_zero]
  refine ⟨hN, Matrix.rank_transpose_mul_self A, ?_⟩
  rw [(independence_test A).1, ← hN, ← (independence_test (Aᵀ * A)).1, linIndep_iff]
  exact (invertible_matrix_tfae (Aᵀ * A)).out 1 3

 

@[book "thm:least-squares-unique"]
theorem leastSquares_solutions (A : Mat m n) (b : Vec m) :
    (∃ x, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) ∧
      (∀ xh, (Aᵀ * A) *ᵥ xh = Aᵀ *ᵥ b →
        ∀ x, IsLeastSquares A b x ↔ ∃ z ∈ nullSpace A, x = xh + z) ∧
      (LinIndep ℝ A.col → ∀ x, IsLeastSquares A b x ↔ x = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) ∧
      (LinIndep ℝ A.col → A *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) = (A * (Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b ∧
        A *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) = colProj A b) := by
  have hproj := isLeastSquares_iff_eq_colProj A b
  have hu : LinIndep ℝ A.col → ∀ x, IsLeastSquares A b x ↔ x = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b := by
    intro hA x
    have hd : IsUnit (Aᵀ * A).det :=
      (isUnit_iff_isUnit_det _).mp (((transpose_mul_self_spec A).2.2).mpr hA)
    rw [isLeastSquares_iff_normal]
    constructor
    · intro h
      rw [← mulVec_mulVec, ← h, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    · rintro rfl
      rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
  refine ⟨?_, fun xh hxh x => ?_, hu, fun hA => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hproj.2.1
    exact ⟨x, (isLeastSquares_iff_normal A b x).mp hx⟩
  · rw [isLeastSquares_iff_normal]
    have e : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ x - xh ∈ nullSpace (Aᵀ * A) := by
      rw [mem_nullSpace_iff, mulVec_sub, hxh, sub_eq_zero]
    rw [e, (transpose_mul_self_spec A).1]
    constructor
    · intro h
      exact ⟨x - xh, h, by abel⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  · rw [mulVec_mulVec, Matrix.mul_assoc]
  · exact (hproj.1 _).mp ((hu hA _).mpr rfl)

 

@[book "prop:lsq-gram-determinant"]
theorem det_transpose_mul_self_spec (A : Mat m n) (hA : LinIndep ℝ A.col) :
    0 < (Aᵀ * A).det ∧
      (∀ (Q : Mat m n) (R : Mat n n), A = Q * R → Qᵀ * Q = 1 → R.IsUpperTriangular →
        (∀ i, 0 < R i i) → √(Aᵀ * A).det = ∏ i, R i i) ∧
      ∀ h : m = n, √(Aᵀ * A).det = |(A.submatrix (Fin.cast h.symm) id).det| := by
  refine ⟨?_, fun Q R hQR hQ hR hpos => ?_, fun h => ?_⟩
  · have hinj : Function.Injective A.mulVec :=
      LinearMap.ker_eq_bot.mp ((independence_test A).1.mp hA)
    have hpd : (Aᵀ * A).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A hinj
    exact hpd.det_pos
  · have hprod : 0 < ∏ i, R i i := Finset.prod_pos fun i _ => hpos i
    have e : (Aᵀ * A).det = (∏ i, R i i) ^ 2 := by
      rw [hQR, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
        det_mul, det_transpose, det_of_isUpperTriangular hR, sq]
    rw [e, Real.sqrt_sq hprod.le]
  · subst h
    change √(Aᵀ * A).det = |A.det|
    rw [det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

 

 
def lineMatrix (t : Vec m) : Mat m 2 :=
  Matrix.of fun i => ![1, t i]

 
noncomputable def mean (v : Vec m) : ℝ :=
  (∑ i, v i) / m

 

@[book "def:regression-line"]
def IsRegressionLine (t y : Vec m) (c d : ℝ) : Prop :=
  (∃ i j, t i ≠ t j) ∧ IsLeastSquares (lineMatrix t) y ![c, d]

 

@[book "prop:regression-line"]
theorem regressionLine_formulas {t y : Vec m} {c d : ℝ} (h : IsRegressionLine t y c d) :
    c + d * mean t = mean y ∧
      d = (∑ i, (t i - mean t) * (y i - mean y)) / ∑ i, (t i - mean t) ^ 2 ∧
      c = mean y - d * mean t ∧ ∑ i, (y i - c - d * t i) = 0 := by
  obtain ⟨⟨i₀, j₀, hij⟩, hls⟩ := h
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := Fin.pos i₀
    positivity
  have hn := (isLeastSquares_iff_transpose_mulVec_residual _ _ _).mp hls
  have hr0 : ∑ i, (y i - c - d * t i) = 0 := by
    have := congrFun hn 0
    simpa [lineMatrix, mulVec, dotProduct, Fin.sum_univ_two, sub_sub] using this
  have hr1 : ∑ i, t i * (y i - c - d * t i) = 0 := by
    have := congrFun hn 1
    simpa [lineMatrix, mulVec, dotProduct, Fin.sum_univ_two, sub_sub, mul_comm] using this
  have hsum : ∑ i, y i - m * c - d * ∑ i, t i = 0 := by
    rw [← hr0, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hmean : c + d * mean t = mean y := by
    unfold mean
    field_simp
    linarith
  have key : ∑ i, (t i - mean t) * (y i - mean y) - d * ∑ i, (t i - mean t) ^ 2 =
      ∑ i, t i * (y i - c - d * t i) - mean t * ∑ i, (y i - c - d * t i) := by
    rw [← hmean]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hr0, hr1, mul_zero, sub_zero] at key
  have hpos : 0 < ∑ i, (t i - mean t) ^ 2 := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    by_cases hi : t i₀ = mean t
    · refine ⟨j₀, Finset.mem_univ _, ?_⟩
      have : t j₀ - mean t ≠ 0 := by
        intro h0
        exact hij (by linarith)
      positivity
    · exact ⟨i₀, Finset.mem_univ _, by have : t i₀ - mean t ≠ 0 := sub_ne_zero.mpr hi; positivity⟩
  refine ⟨hmean, ?_, by linarith, hr0⟩
  rw [eq_div_iff hpos.ne']
  linarith

 
def polyMatrix (d : ℕ) (t : Vec m) : Mat m (d + 1) :=
  Matrix.of fun i j => t i ^ (j : ℕ)

 

@[book "prop:lsq-vandermonde"]
theorem polyFit_unique (d : ℕ) (t y : Vec m)
    (ht : ∃ e : Fin (d + 1) → Fin m, Function.Injective (t ∘ e)) :
    LinIndep ℝ (polyMatrix d t).col ∧ ∃! c : Vec (d + 1), IsLeastSquares (polyMatrix d t) y c := by
  obtain ⟨e, he⟩ := ht
  have hA : LinIndep ℝ (polyMatrix d t).col := by
    refine (independence_test _).1.mpr ((Submodule.eq_bot_iff _).mpr fun c hc => ?_)
    rw [mem_nullSpace_iff] at hc
    have hV : vandermonde (t ∘ e) *ᵥ c = 0 := by
      ext k
      have := congrFun hc (e k)
      simpa [mulVec, dotProduct, polyMatrix, vandermonde] using this
    exact eq_zero_of_mulVec_eq_zero (det_vandermonde_ne_zero_iff.mpr he) hV
  refine ⟨hA, _, ((leastSquares_solutions _ y).2.2.1 hA _).mpr rfl, fun c hc => ?_⟩
  exact ((leastSquares_solutions _ y).2.2.1 hA c).mp hc

 

 

@[book "thm:least-squares-qr"]
theorem isLeastSquares_iff_qr (A Q : Mat m n) (R : Mat n n) (b : Vec m) (hQR : A = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (xh : Vec n) :
    IsLeastSquares A b xh ↔ R *ᵥ xh = Qᵀ *ᵥ b := by
  rw [isLeastSquares_iff_normal, hQR, transpose_mul]
  have e : Rᵀ * Qᵀ * (Q * R) = Rᵀ * R := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr ((isUnit_transpose R).mpr hR)).eq_iff

 

 
theorem exists_length_mulVec_le (B : Mat m n) :
    ∃ C, 0 ≤ C ∧ ∀ x, length (B *ᵥ x) ≤ C * length x := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  let F := LinearMap.toContinuousLinearMap L
  refine ⟨‖F‖, norm_nonneg _, fun x => ?_⟩
  rw [length_eq_norm, length_eq_norm]
  exact F.le_opNorm (toEuclidean x)

 
def stretchSet (A : Mat m n) : Set ℝ :=
  {s | ∃ x : Vec n, x ≠ 0 ∧ s = length (A *ᵥ x) / length x}

 
noncomputable def stretchMax (A : Mat m n) : ℝ :=
  sSup (stretchSet A)

 
noncomputable def stretchMin (A : Mat m n) : ℝ :=
  sInf (stretchSet A)

 
noncomputable def condNumber (A : Mat m n) : ℝ :=
  stretchMax A / stretchMin A

 
theorem length_mulVec_le_stretchMax (A : Mat m n) (x : Vec n) :
    length (A *ᵥ x) ≤ stretchMax A * length x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [length_zero]
  · obtain ⟨C, -, hC⟩ := exists_length_mulVec_le A
    have hxp := (length_pos_iff x).mpr hx
    have hbdd : BddAbove (stretchSet A) := by
      refine ⟨C, ?_⟩
      rintro s ⟨y, hy, rfl⟩
      rw [div_le_iff₀ ((length_pos_iff y).mpr hy)]
      exact hC y
    have h := le_csSup hbdd ⟨x, hx, rfl⟩
    rwa [div_le_iff₀ hxp] at h

 
theorem stretchMin_mul_le_length (A : Mat m n) (x : Vec n) :
    stretchMin A * length x ≤ length (A *ᵥ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [length_zero]
  · have hxp := (length_pos_iff x).mpr hx
    have hbdd : BddBelow (stretchSet A) := by
      refine ⟨0, ?_⟩
      rintro s ⟨y, -, rfl⟩
      exact div_nonneg (length_nonneg _) (length_nonneg _)
    have h := csInf_le hbdd ⟨x, hx, rfl⟩
    rwa [le_div_iff₀ hxp] at h

 
theorem stretchMin_pos (A : Mat m n) (hA : LinIndep ℝ A.col) {x₀ : Vec n} (hx₀ : x₀ ≠ 0) :
    0 < stretchMin A := by
  have hd : IsUnit (Aᵀ * A).det :=
    (isUnit_iff_isUnit_det _).mp (((transpose_mul_self_spec A).2.2).mpr hA)
  have hleft : ∀ x, ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ (A *ᵥ x) = x := by
    intro x
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hd, one_mulVec]
  obtain ⟨C, hC0, hC⟩ := exists_length_mulVec_le ((Aᵀ * A)⁻¹ * Aᵀ)
  have hlow : ∀ x, length x ≤ C * length (A *ᵥ x) := fun x => by
    simpa [hleft] using hC (A *ᵥ x)
  have hCpos : 0 < C := by
    have h1 := hlow x₀
    have h2 := (length_pos_iff x₀).mpr hx₀
    rcases hC0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h1
      linarith
  have hge : 1 / C ≤ stretchMin A := by
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro s ⟨y, hy, rfl⟩
    rw [div_le_div_iff₀ hCpos ((length_pos_iff y).mpr hy), one_mul, mul_comm]
    exact hlow y
  exact lt_of_lt_of_le (by positivity) hge

 

@[book "prop:lsq-sensitivity"]
theorem lsq_sensitivity (A : Mat m n) (hA : LinIndep ℝ A.col) (b δb : Vec m)
    (hp : colProj A b ≠ 0) (xh δx : Vec n) (h₁ : IsLeastSquares A b xh)
    (h₂ : IsLeastSquares A (b + δb) (xh + δx)) :
    length δx / length xh ≤ condNumber A * (length δb / length (colProj A b)) := by
  have hpx : A *ᵥ xh = colProj A b := ((isLeastSquares_iff_eq_colProj A b).1 xh).mp h₁
  have n₁ := (isLeastSquares_iff_normal A b xh).mp h₁
  have n₂ := (isLeastSquares_iff_normal A (b + δb) (xh + δx)).mp h₂
  have hT : Aᵀ *ᵥ (δb - A *ᵥ δx) = 0 := by
    rw [mulVec_add, n₁, mulVec_add] at n₂
    rw [mulVec_sub, mulVec_mulVec, sub_eq_zero]
    exact (add_left_cancel n₂).symm
  have hdb : length (A *ᵥ δx) ≤ length δb := by
    rw [length_le_length_iff]
    have hc : (δb - A *ᵥ δx) ⬝ᵥ (A *ᵥ δx) = 0 := by
      rw [dot_mulVec_eq, hT, zero_dotProduct]
    have e : δb = (δb - A *ᵥ δx) + A *ᵥ δx := by abel
    have h3 : δb ⬝ᵥ δb = (δb - A *ᵥ δx) ⬝ᵥ (δb - A *ᵥ δx) + (A *ᵥ δx) ⬝ᵥ (A *ᵥ δx) := by
      conv_lhs => rw [e]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hc, dotProduct_comm (A *ᵥ δx), hc]
      ring
    rw [h3]
    linarith [dot_self_nonneg (δb - A *ᵥ δx)]
  have hx0 : xh ≠ 0 := by
    rintro rfl
    exact hp (by rw [← hpx, mulVec_zero])
  have hxpos := (length_pos_iff xh).mpr hx0
  have hppos := (length_pos_iff _).mpr hp
  have hmin := stretchMin_pos A hA hx0
  have ha : stretchMin A * length δx ≤ length δb :=
    (stretchMin_mul_le_length A δx).trans hdb
  have hb : length (colProj A b) ≤ stretchMax A * length xh := by
    rw [← hpx]
    exact length_mulVec_le_stretchMax A xh
  rw [div_le_iff₀ hxpos, condNumber]
  calc length δx ≤ length δb / stretchMin A := by
        rw [le_div_iff₀ hmin]
        linarith
    _ ≤ length δb / stretchMin A * (stretchMax A * length xh / length (colProj A b)) := by
        refine le_mul_of_one_le_right (div_nonneg (length_nonneg _) hmin.le) ?_
        rwa [one_le_div hppos]
    _ = stretchMax A / stretchMin A * (length δb / length (colProj A b)) * length xh := by
        ring

end LeastSquares

 

section Fourier

 
noncomputable def sampleTime (N k : ℕ) : ℝ :=
  2 * π * k / N

 
theorem sum_exp_sampleTime {N : ℕ} {q : ℤ} (hq : q ≠ 0) (hqN : |q| < N) :
    ∑ k ∈ range N, Complex.exp ((q * sampleTime N k : ℝ) * Complex.I) = 0 := by
  have hN0 : (N : ℤ) ≠ 0 := by
    have := abs_nonneg q
    omega
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  set z := Complex.exp (q * (2 * π * Complex.I) / N) with hz
  have hk : ∀ k : ℕ, Complex.exp ((q * sampleTime N k : ℝ) * Complex.I) = z ^ k := by
    intro k
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    simp only [sampleTime]
    push_cast
    field_simp
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨j, hj⟩ := h
    rw [div_eq_iff hNc] at hj
    have hc : (q : ℂ) = j * N := by
      apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
      rw [hj]
      ring
    have hqj : q = j * N := by exact_mod_cast hc
    rcases eq_or_ne j 0 with rfl | hj0
    · exact hq (by simpa using hqj)
    · have h1 := Int.one_le_abs hj0
      have h2 : |q| = |j| * N := by rw [hqj, abs_mul, Nat.abs_cast]
      nlinarith
  have hzN : z ^ N = 1 := by
    rw [hz, ← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I q using 2
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hk k, geom_sum_eq hz1, hzN, sub_self, zero_div]

 

theorem sum_cos_sin_sampleTime {N : ℕ} {q : ℤ} (hqN : |q| < N) :
    ∑ k ∈ range N, cos (q * sampleTime N k) = (if q = 0 then (N : ℝ) else 0) ∧
      ∑ k ∈ range N, sin (q * sampleTime N k) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := sum_exp_sampleTime hq hqN
    refine ⟨?_, ?_⟩
    · have := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at this
      simpa [hq] using this
    · have := congrArg Complex.im h
      simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

 

@[book "lem:lsq-sum-zero"]
theorem sum_cos_sin_eq_zero {N m : ℕ} (hm : 0 < m) (hmN : m < N) :
    ∑ k ∈ range N, cos (m * sampleTime N k) = 0 ∧ ∑ k ∈ range N, sin (m * sampleTime N k) = 0 := by
  have h := sum_cos_sin_sampleTime (N := N) (q := m) (by rw [Nat.abs_cast]; exact_mod_cast hmN)
  simpa [hm.ne'] using h

 
noncomputable def cosVec (N j : ℕ) : Vec N :=
  fun k => cos (j * sampleTime N k)

 
noncomputable def sinVec (N j : ℕ) : Vec N :=
  fun k => sin (j * sampleTime N k)

theorem cosVec_dot_cosVec (N j l : ℕ) : cosVec N j ⬝ᵥ cosVec N l =
    (∑ k ∈ range N, cos (((j : ℤ) - l : ℤ) * sampleTime N k) +
      ∑ k ∈ range N, cos (((j : ℤ) + l : ℤ) * sampleTime N k)) / 2 := by
  simp only [dotProduct, cosVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => cos (j * sampleTime N k) * cos (l * sampleTime N k)),
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, add_mul, cos_sub, cos_add]
  ring

theorem sinVec_dot_sinVec (N j l : ℕ) : sinVec N j ⬝ᵥ sinVec N l =
    (∑ k ∈ range N, cos (((j : ℤ) - l : ℤ) * sampleTime N k) -
      ∑ k ∈ range N, cos (((j : ℤ) + l : ℤ) * sampleTime N k)) / 2 := by
  simp only [dotProduct, sinVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => sin (j * sampleTime N k) * sin (l * sampleTime N k)),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, add_mul, cos_sub, cos_add]
  ring

theorem sinVec_dot_cosVec (N j l : ℕ) : sinVec N j ⬝ᵥ cosVec N l =
    (∑ k ∈ range N, sin (((j : ℤ) + l : ℤ) * sampleTime N k) +
      ∑ k ∈ range N, sin (((j : ℤ) - l : ℤ) * sampleTime N k)) / 2 := by
  simp only [dotProduct, sinVec, cosVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => sin (j * sampleTime N k) * cos (l * sampleTime N k)),
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, add_mul, sin_sub, sin_add]
  ring

 

@[book "prop:discrete-fourier"]
theorem discrete_fourier {N j l : ℕ} (hj : 2 * j < N) (hl : 2 * l < N) :
    sinVec N j ⬝ᵥ cosVec N l = 0 ∧
      (j ≠ l → cosVec N j ⬝ᵥ cosVec N l = 0 ∧ sinVec N j ⬝ᵥ sinVec N l = 0) ∧
      cosVec N 0 ⬝ᵥ cosVec N 0 = N ∧
      (1 ≤ j → cosVec N j ⬝ᵥ cosVec N j = N / 2 ∧ sinVec N j ⬝ᵥ sinVec N j = N / 2) := by
  have hsub : |((j : ℤ) - l : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hadd : |((j : ℤ) + l : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hjj : |((j : ℤ) + j : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have h00 : |((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  refine ⟨?_, fun hne => ⟨?_, ?_⟩, ?_, fun h1 => ⟨?_, ?_⟩⟩
  · rw [sinVec_dot_cosVec, (sum_cos_sin_sampleTime hadd).2, (sum_cos_sin_sampleTime hsub).2]
    norm_num
  · rw [cosVec_dot_cosVec, (sum_cos_sin_sampleTime hsub).1, (sum_cos_sin_sampleTime hadd).1,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · rw [sinVec_dot_sinVec, (sum_cos_sin_sampleTime hsub).1, (sum_cos_sin_sampleTime hadd).1,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · rw [cosVec_dot_cosVec, sub_self, (sum_cos_sin_sampleTime h00).1]
    simp
  · rw [cosVec_dot_cosVec, sub_self, (sum_cos_sin_sampleTime hjj).1, ite_eq_right (by omega)]
    simp
  · rw [sinVec_dot_sinVec, sub_self, (sum_cos_sin_sampleTime hjj).1, ite_eq_right (by omega)]
    simp

 

@[book "def:fourier-coefficient"]
noncomputable def fourierA (N : ℕ) (f : Vec N) (j : ℕ) : ℝ :=
  if j = 0 then 1 / N * (f ⬝ᵥ cosVec N 0) else 2 / N * (f ⬝ᵥ cosVec N j)

 
@[book "def:fourier-coefficient"]
noncomputable def fourierB (N : ℕ) (f : Vec N) (j : ℕ) : ℝ :=
  2 / N * (f ⬝ᵥ sinVec N j)

 
noncomputable def samples (N : ℕ) (f : ℝ → ℝ) : Vec N :=
  fun k => f (sampleTime N k)

 

noncomputable def trigPoly (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  a 0 + ∑ j ∈ Icc 1 n, (a j * cos (j * t) + b j * sin (j * t))

 
theorem dot_samples_trigPoly {N : ℕ} (n : ℕ) (a b : ℕ → ℝ) (v : Vec N) :
    v ⬝ᵥ samples N (trigPoly n a b) = a 0 * (v ⬝ᵥ cosVec N 0) +
      ∑ j ∈ Icc 1 n, (a j * (v ⬝ᵥ cosVec N j) + b j * (v ⬝ᵥ sinVec N j)) := by
  have e : samples N (trigPoly n a b) =
      a 0 • cosVec N 0 + ∑ j ∈ Icc 1 n, (a j • cosVec N j + b j • sinVec N j) := by
    ext k
    simp [samples, trigPoly, cosVec, sinVec, Finset.sum_apply]
  rw [e, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

 

@[book "thm:lsq-best-trigonometric"]
theorem best_trigonometric {N n : ℕ} (hnN : 2 * n < N) (f : ℝ → ℝ) :
    (∀ α β : ℕ → ℝ,
      ∑ k : Fin N, (f (sampleTime N k) -
          trigPoly n (fourierA N (samples N f)) (fourierB N (samples N f)) (sampleTime N k)) ^ 2 ≤
        ∑ k : Fin N, (f (sampleTime N k) - trigPoly n α β (sampleTime N k)) ^ 2) ∧
      ∑ k : Fin N, (f (sampleTime N k) -
          trigPoly n (fourierA N (samples N f)) (fourierB N (samples N f)) (sampleTime N k)) ^ 2 =
        samples N f ⬝ᵥ samples N f - N * fourierA N (samples N f) 0 ^ 2 -
          N / 2 * ∑ j ∈ Icc 1 n, (fourierA N (samples N f) j ^ 2 + fourierB N (samples N f) j ^ 2)
      := by
  set fv := samples N f with hfv
  set a := fourierA N fv with ha
  set b := fourierB N fv with hb
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hsq : ∀ α β : ℕ → ℝ, ∑ k : Fin N, (f (sampleTime N k) - trigPoly n α β (sampleTime N k)) ^ 2
      = (fv - samples N (trigPoly n α β)) ⬝ᵥ (fv - samples N (trigPoly n α β)) := by
    intro α β
    simp [dotProduct, hfv, samples, sq]
  have hj : ∀ j ∈ Icc 1 n, 2 * j < N := fun j hj => by
    have := (Finset.mem_Icc.mp hj).2
    omega
  have hj1 : ∀ j ∈ Icc 1 n, j ≠ 0 := fun j hj => by
    have := (Finset.mem_Icc.mp hj).1
    omega
  have h0 : 2 * 0 < N := by omega
  
  have hf0 : fv ⬝ᵥ cosVec N 0 = N * a 0 := by
    rw [ha, fourierA, ite_eq_left rfl]
    field_simp
  have hfc : ∀ j ∈ Icc 1 n, fv ⬝ᵥ cosVec N j = N / 2 * a j := fun j hjm => by
    rw [ha, fourierA, ite_eq_right (hj1 j hjm)]
    field_simp
  have hfs : ∀ j ∈ Icc 1 n, fv ⬝ᵥ sinVec N j = N / 2 * b j := fun j hjm => by
    rw [hb, fourierB]
    field_simp
  set g := samples N (trigPoly n a b) with hg
  set r := fv - g with hr
  
  have hr0 : r ⬝ᵥ cosVec N 0 = 0 := by
    have hg0 : cosVec N 0 ⬝ᵥ g = N * a 0 := by
      rw [hg, dot_samples_trigPoly, (discrete_fourier h0 h0).2.2.1]
      rw [Finset.sum_eq_zero, add_zero, mul_comm]
      intro j hjm
      rw [dotProduct_comm, (discrete_fourier (hj j hjm) h0).2.1 (hj1 j hjm) |>.1,
        dotProduct_comm, (discrete_fourier (hj j hjm) h0).1]
      ring
    rw [hr, sub_dotProduct, hf0, dotProduct_comm, hg0, sub_self]
  have hrc : ∀ l ∈ Icc 1 n, r ⬝ᵥ cosVec N l = 0 := by
    intro l hl
    have hgl : cosVec N l ⬝ᵥ g = N / 2 * a l := by
      rw [hg, dot_samples_trigPoly, (discrete_fourier (hj l hl) h0).2.1 (hj1 l hl) |>.1,
        mul_zero, zero_add, Finset.sum_eq_single l]
      · rw [(discrete_fourier (hj l hl) (hj l hl)).2.2.2 (Finset.mem_Icc.mp hl).1 |>.1,
          dotProduct_comm, (discrete_fourier (hj l hl) (hj l hl)).1]
        ring
      · intro j hjm hjl
        rw [(discrete_fourier (hj l hl) (hj j hjm)).2.1 (Ne.symm hjl) |>.1, dotProduct_comm,
          (discrete_fourier (hj j hjm) (hj l hl)).1]
        ring
      · intro h
        exact absurd hl h
    rw [hr, sub_dotProduct, hfc l hl, dotProduct_comm, hgl, sub_self]
  have hrs : ∀ l ∈ Icc 1 n, r ⬝ᵥ sinVec N l = 0 := by
    intro l hl
    have hgl : sinVec N l ⬝ᵥ g = N / 2 * b l := by
      rw [hg, dot_samples_trigPoly, (discrete_fourier (hj l hl) h0).1, mul_zero, zero_add,
        Finset.sum_eq_single l]
      · rw [(discrete_fourier (hj l hl) (hj l hl)).2.2.2 (Finset.mem_Icc.mp hl).1 |>.2,
          (discrete_fourier (hj l hl) (hj l hl)).1]
        ring
      · intro j hjm hjl
        rw [(discrete_fourier (hj l hl) (hj j hjm)).2.1 (Ne.symm hjl) |>.2,
          (discrete_fourier (hj l hl) (hj j hjm)).1]
        ring
      · intro h
        exact absurd hl h
    rw [hr, sub_dotProduct, hfs l hl, dotProduct_comm, hgl, sub_self]
  have hrp : ∀ α β : ℕ → ℝ, r ⬝ᵥ samples N (trigPoly n α β) = 0 := by
    intro α β
    rw [dot_samples_trigPoly, hr0, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun j hjm => by simp [hrc j hjm, hrs j hjm]
  have hrr : r ⬝ᵥ r = fv ⬝ᵥ fv - fv ⬝ᵥ g := by
    have : r ⬝ᵥ r = r ⬝ᵥ fv - r ⬝ᵥ g := by rw [hr, dotProduct_sub]
    rw [this, hg, hrp, sub_zero, hr, sub_dotProduct, dotProduct_comm g]
  refine ⟨fun α β => ?_, ?_⟩
  · rw [hsq, hsq, ← hg, ← hr]
    set h := samples N (trigPoly n α β)
    have e : fv - h = r + (g - h) := by rw [hr]; abel
    have hc : r ⬝ᵥ (g - h) = 0 := by rw [dotProduct_sub, hg, hrp, hrp, sub_self]
    rw [e, add_dotProduct, dotProduct_add, dotProduct_add, hc, dotProduct_comm (g - h) r, hc]
    nlinarith [dot_self_nonneg (g - h)]
  · have hs : ∑ j ∈ Icc 1 n, (a j * (fv ⬝ᵥ cosVec N j) + b j * (fv ⬝ᵥ sinVec N j)) =
        N / 2 * ∑ j ∈ Icc 1 n, (a j ^ 2 + b j ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hjm => by rw [hfc j hjm, hfs j hjm]; ring
    rw [hsq, ← hg, ← hr, hrr, hg, dot_samples_trigPoly, hf0, hs]
    ring

end Fourier

end Math3.A1
```
-/

/-!
## A1 Chapter 12: Symmetric matrices and the spectral theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch12Symmetric.lean) · 14 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 12 of the volume A1. A real `n × n` matrix
is `A : Matrix (Fin n) (Fin n) ℝ`, and it is symmetric when `A.IsSymm` (`Aᵀ = A`, the notion
`IsSymmetric` of Chapter 3). An orthogonal matrix is a member of Mathlib's
`Matrix.orthogonalGroup`, that is `Qᵀ Q = I`, and the columns of `Q` are `Q.col k`.

* The eigenvalues of a real symmetric matrix are real, with real eigenvectors, and eigenvectors
  for different eigenvalues are orthogonal.
* `IsSpectralDecomp A Q d` says `A = Q Λ Qᵀ` with `Q` orthogonal and `Λ = diagonal d`. A real
  matrix has one exactly when it is symmetric (from `Matrix.IsHermitian.spectral_theorem`), and
  then `A` is the sum of the rank one matrices `d k • q_k q_kᵀ`.
* `quadForm A` is the quadratic form `xᵀ A x`, and in the coordinates `y = Qᵀ x` it is a sum of
  squares `∑ λ_k y_k²`.
* `IsPosDef` and `IsPosSemidef` are positive definite and semidefinite matrices; they agree with
  `Matrix.PosDef` and `Matrix.PosSemidef`. The five tests (energy, eigenvalues, `Rᵀ R`, leading
  minors, pivots) are equivalent. The pivots are those of `elimStep` of Chapter 3, and the step
  from one size to the next is the Schur complement.
* `IsCholesky A L` is a Cholesky factorization `A = L Lᵀ`. It exists exactly for positive
  definite matrices, and it is unique (by the uniqueness of LU of Chapter 3).
* `rayleighQuot A x` is the Rayleigh quotient, which lies between the least and the greatest
  eigenvalue.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Math3.A1.Ch01Vectors
import Math3.A1.Ch03Matrices

 

open Matrix Finset

namespace Math3.A1

variable {n : ℕ}

 

 
theorem isHermitian_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian :=
  (conjTranspose_eq_transpose_of_trivial A).trans hA

 
theorem isSymm_mulVec_dotProduct {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : Vec n) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [mulVec_dotProduct_eq, hA.eq]

 

@[book "thm:symmetric-real-eigenvalues"]
theorem symmetric_real_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      ∃ r : ℝ, z = r ∧ ∃ x : Vec n, x ≠ 0 ∧ A *ᵥ x = r • x) ∧
    (∀ (x y : Vec n) (l μ : ℝ), A *ᵥ x = l • x → A *ᵥ y = μ • y → l ≠ μ → x ⬝ᵥ y = 0) := by
  have hAH := isHermitian_of_isSymm hA
  refine ⟨fun z hz => ?_, fun x y l μ hx hy hne => ?_⟩
  · rw [hAH.charpoly_eq, Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    refine ⟨hAH.eigenvalues i, by simpa using hi, ⇑(hAH.eigenvectorBasis i), fun h0 => ?_,
      hAH.mulVec_eigenvectorBasis i⟩
    have h1 := hAH.eigenvectorBasis.orthonormal.1 i
    have h2 : hAH.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  · have h1 := isSymm_mulVec_dotProduct hA x y
    rw [hx, hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (l - μ) * (x ⬝ᵥ y) = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

 

 

@[book "def:spectral-decomposition"]
def IsSpectralDecomp (A Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ A = Q * diagonal d * Qᵀ

theorem col_dotProduct_col (Q : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    Q.col j ⬝ᵥ Q.col k = (Qᵀ * Q) j k := by
  simp [dotProduct, Matrix.mul_apply]

 

theorem IsSpectralDecomp.eigen {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IsSpectralDecomp A Q d) :
    (∀ k, A *ᵥ Q.col k = d k • Q.col k) ∧
      ∀ j k, Q.col j ⬝ᵥ Q.col k = if j = k then 1 else 0 := by
  obtain ⟨hQ, hA⟩ := h
  have hQ' : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hAQ : A * Q = Q * diagonal d := by
    rw [hA, Matrix.mul_assoc, hQ', Matrix.mul_one]
  refine ⟨fun k => funext fun i => ?_, fun j k => by
    rw [col_dotProduct_col, hQ']; exact Matrix.one_apply⟩
  have := congrFun (congrFun hAQ i) k
  rw [mul_diagonal, Matrix.mul_apply] at this
  simpa [mulVec, dotProduct, mul_comm] using this

 

theorem isSpectralDecomp_of_eigen {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ : ∀ j k, Q.col j ⬝ᵥ Q.col k = if j = k then 1 else 0)
    (hA : ∀ k, A *ᵥ Q.col k = d k • Q.col k) : IsSpectralDecomp A Q d := by
  have hQ' : Qᵀ * Q = 1 := by
    ext j k
    rw [← col_dotProduct_col, hQ]
    exact Matrix.one_apply.symm
  have hQ'' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ'
  have hAQ : A * Q = Q * diagonal d := by
    ext i k
    have := congrFun (hA k) i
    simp only [mulVec, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [this, mul_comm]
  refine ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQ', ?_⟩
  calc A = A * Q * Qᵀ := by rw [Matrix.mul_assoc, hQ'', Matrix.mul_one]
    _ = Q * diagonal d * Qᵀ := by rw [hAQ]

 

@[book "thm:spectral-real"]
theorem spectral_real (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ Q d, IsSpectralDecomp A Q d) ↔ A.IsSymm := by
  constructor
  · rintro ⟨Q, d, -, rfl⟩
    simp [IsSymm, transpose_mul, Matrix.mul_assoc]
  · intro hA
    have hAH := isHermitian_of_isSymm hA
    refine ⟨hAH.eigenvectorUnitary, hAH.eigenvalues, hAH.eigenvectorUnitary.2, ?_⟩
    conv_lhs => rw [hAH.spectral_theorem]
    simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

 

def rankOneProj (q : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec q q

theorem rankOneProj_mulVec (q x : Vec n) : rankOneProj q *ᵥ x = (q ⬝ᵥ x) • q := by
  ext i
  simp [rankOneProj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem rankOneProj_mul (p q : Vec n) :
    rankOneProj p * rankOneProj q = (p ⬝ᵥ q) • vecMulVec p q := by
  ext i j
  simp [rankOneProj, Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm]

 

@[book "prop:spectral-sum"]
theorem spectral_sum {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IsSpectralDecomp A Q d) :
    A = ∑ k, d k • rankOneProj (Q.col k) ∧
      (∀ x, A *ᵥ x = ∑ k, (d k * (Q.col k ⬝ᵥ x)) • Q.col k) ∧
      (∀ k, (rankOneProj (Q.col k)).IsSymm ∧ (rankOneProj (Q.col k)).rank = 1 ∧
        rankOneProj (Q.col k) * rankOneProj (Q.col k) = rankOneProj (Q.col k)) ∧
      (∀ j k, j ≠ k → rankOneProj (Q.col j) * rankOneProj (Q.col k) = 0) ∧
      ∑ k, rankOneProj (Q.col k) = 1 := by
  have horth := h.eigen.2
  have hQ'' : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).mp h.1
  have hsum : A = ∑ k, d k • rankOneProj (Q.col k) := by
    conv_lhs => rw [h.2]
    ext i j
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, rankOneProj, vecMulVec_apply, col_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hsum, fun x => ?_, fun k => ⟨?_, ?_, ?_⟩, fun j k hjk => ?_, ?_⟩
  · rw [hsum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mulVec, rankOneProj_mulVec, smul_smul]
  · ext i j
    simp [rankOneProj, vecMulVec_apply, mul_comm]
  · have hq : Q.col k ⬝ᵥ Q.col k = 1 := by rw [horth, ite_eq_left rfl]
    have hne : Q.col k ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hq; exact zero_ne_one hq
    have hrange : LinearMap.range (rankOneProj (Q.col k)).mulVecLin =
        Submodule.span ℝ {Q.col k} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [mulVecLin_apply, rankOneProj_mulVec]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨Q.col k, by rw [mulVecLin_apply, rankOneProj_mulVec, hq, one_smul]⟩
    rw [Matrix.rank, hrange, finrank_span_singleton hne]
  · rw [rankOneProj_mul, horth, ite_eq_left rfl, one_smul]
    rfl
  · rw [rankOneProj_mul, horth, ite_eq_right hjk, zero_smul]
  · rw [← hQ'']
    ext i j
    simp [rankOneProj, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]

 

 

@[book "def:quadratic-form"]
def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

 
theorem quadForm_eq (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) :
    quadForm A x = x ⬝ᵥ (A *ᵥ x) ∧ quadForm A x = A.toQuadraticForm' x := by
  have h : quadForm A x = x ⬝ᵥ (A *ᵥ x) := by
    simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨h, ?_⟩
  rw [h]
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

 

@[book "cor:principal-axes"]
theorem principal_axes {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IsSpectralDecomp A Q d) (x : Vec n) :
    (∀ k, (Qᵀ *ᵥ x) k = Q.col k ⬝ᵥ x) ∧ quadForm A x = ∑ k, d k * (Qᵀ *ᵥ x) k ^ 2 := by
  refine ⟨fun k => by simp [mulVec, dotProduct], ?_⟩
  rw [(quadForm_eq A x).1, h.2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm,
    mulVec_dotProduct_eq]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

 

 
@[book "def:positive-definite"]
def IsPosDef (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Vec n, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

 
@[book "def:positive-semidefinite"]
def IsPosSemidef (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Vec n, 0 ≤ x ⬝ᵥ (A *ᵥ x)

 
theorem isPosDef_iff (A : Matrix (Fin n) (Fin n) ℝ) : IsPosDef A ↔ A.PosDef := by
  rw [posDef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [IsPosDef, IsSymm]

 
theorem isPosSemidef_iff (A : Matrix (Fin n) (Fin n) ℝ) : IsPosSemidef A ↔ A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [IsPosSemidef, IsSymm]

 
def leadingSub (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

 

def PosPivots : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Prop
  | 0, _ => True
  | n + 1, A => 0 < A 0 0 ∧ PosPivots n (elimStep A)

 
theorem det_eq_mul_det_elimStep {K : Type*} [Field K] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : A 0 0 ≠ 0) : A.det = A 0 0 * (elimStep A).det := by
  let c : Fin (n + 1) → K := Fin.cons 0 fun i => A i.succ 0 / A 0 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => A i j - c i * A 0 j
  have hB0 : ∀ j, B 0 j = A 0 j := fun j => by simp [B, c]
  have hdet : A.det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) fun i j => by
      rw [hB0]; simp [B]
  rw [hdet, det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, B i.succ 0 = 0 := fun i => by
    simp [B, c, div_mul_cancel₀ _ h]
  have hsub : B.submatrix Fin.succ Fin.succ = elimStep A := by
    ext i j
    simp [B, c, elimStep]
  simp [hrest, hB0, hsub]

theorem elimStep_leadingSub (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : ℕ) (hk : k ≤ n) :
    elimStep (leadingSub A (k + 1) (by omega)) = leadingSub (elimStep A) k hk := by
  ext i j
  simp [elimStep, leadingSub]

theorem leadingSub_zero_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : ℕ)
    (hk : k + 1 ≤ n + 1) : leadingSub A (k + 1) hk 0 0 = A 0 0 :=
  rfl

 
theorem posPivots_iff_det : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    PosPivots n A ↔ ∀ k (hk : k ≤ n), 0 < (leadingSub A k hk).det
  | 0, A => by
    refine iff_of_true trivial fun k hk => ?_
    obtain rfl : k = 0 := by omega
    simp
  | n + 1, A => by
    rw [PosPivots, posPivots_iff_det n]
    constructor
    · rintro ⟨h0, h⟩ k hk
      cases k with
      | zero => simp
      | succ k =>
        rw [det_eq_mul_det_elimStep _ (by rw [leadingSub_zero_zero]; exact h0.ne'),
          leadingSub_zero_zero, elimStep_leadingSub _ k (by omega)]
        exact mul_pos h0 (h k _)
    · intro h
      have h0 : 0 < A 0 0 := by
        have := h 1 (by omega)
        rwa [det_unique] at this
      refine ⟨h0, fun k hk => ?_⟩
      have := h (k + 1) (by omega)
      rw [det_eq_mul_det_elimStep _ (by rw [leadingSub_zero_zero]; exact h0.ne'),
        leadingSub_zero_zero, elimStep_leadingSub _ k hk] at this
      exact (mul_pos_iff_of_pos_left h0).mp this

theorem isSymm_elimStep {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) :
    (elimStep A).IsSymm := by
  ext i j
  simp only [transpose_apply, elimStep, of_apply]
  rw [hA.apply i.succ j.succ, hA.apply 0 i.succ, hA.apply 0 j.succ]
  ring

 

theorem energy_eq_schur {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
    (h0 : A 0 0 ≠ 0) (x : Vec (n + 1)) :
    x ⬝ᵥ (A *ᵥ x) = A 0 0 * (x 0 + (∑ j : Fin n, A 0 j.succ * x j.succ) / A 0 0) ^ 2 +
      Fin.tail x ⬝ᵥ (elimStep A *ᵥ Fin.tail x) := by
  have hs : ∀ i : Fin n, A i.succ 0 = A 0 i.succ := fun i => hA.apply 0 i.succ
  have hL : x ⬝ᵥ (A *ᵥ x) = A 0 0 * x 0 ^ 2 + 2 * x 0 * (∑ j : Fin n, A 0 j.succ * x j.succ) +
      ∑ i : Fin n, x i.succ * ∑ j : Fin n, A i.succ j.succ * x j.succ := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, hs, mul_add, Finset.sum_add_distrib]
    have : ∑ i : Fin n, x i.succ * (A 0 i.succ * x 0) =
        x 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  have hR : Fin.tail x ⬝ᵥ (elimStep A *ᵥ Fin.tail x) =
      ∑ i : Fin n, x i.succ * ∑ j : Fin n, A i.succ j.succ * x j.succ -
        (∑ j : Fin n, A 0 j.succ * x j.succ) ^ 2 / A 0 0 := by
    simp only [dotProduct, mulVec, elimStep, of_apply, Fin.tail, hs]
    have : ∀ i : Fin n, ∑ j : Fin n, (A i.succ j.succ - A 0 i.succ / A 0 0 * A 0 j.succ) *
        x j.succ = ∑ j : Fin n, A i.succ j.succ * x j.succ -
          A 0 i.succ / A 0 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [sq, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR]
  field_simp
  ring

 

theorem energy_succ_iff {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) :
    (∀ x : Vec (n + 1), x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) ↔
      0 < A 0 0 ∧ ∀ y : Vec n, y ≠ 0 → 0 < y ⬝ᵥ (elimStep A *ᵥ y) := by
  constructor
  · intro h
    have h0 : 0 < A 0 0 := by
      have := h (Pi.single 0 1) (by simp)
      simpa using this
    refine ⟨h0, fun y hy => ?_⟩
    let x : Vec (n + 1) := Fin.cons (-(∑ j : Fin n, A 0 j.succ * y j) / A 0 0) y
    have hx : x ≠ 0 := fun hx => hy (funext fun j => by
      have := congrFun hx j.succ
      simpa [x] using this)
    have := h x hx
    rw [energy_eq_schur hA h0.ne'] at this
    simpa [x, neg_div] using this
  · rintro ⟨h0, h⟩ x hx
    rw [energy_eq_schur hA h0.ne']
    by_cases hy : Fin.tail x = 0
    · have hx0 : x 0 ≠ 0 := fun h' => hx (by
        rw [← Fin.cons_self_tail x, hy, h']
        ext i
        cases i using Fin.cases <;> simp)
      have hs : ∀ j : Fin n, x j.succ = 0 := fun j => congrFun hy j
      simp only [hs, mul_zero, Finset.sum_const_zero, zero_div, add_zero, hy, mulVec_zero,
        dotProduct_zero]
      positivity
    · have := h _ hy
      positivity

 
theorem energy_iff_posPivots : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ((∀ x : Vec n, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) ↔ PosPivots n A)
  | 0, _, _ => iff_of_true (fun x hx => absurd (Subsingleton.elim x 0) hx) trivial
  | n + 1, A, hA => by
    rw [energy_succ_iff hA, PosPivots, energy_iff_posPivots n _ (isSymm_elimStep hA)]

 

 

@[book "def:cholesky-factorization"]
def IsCholesky (A L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ A = L * Lᵀ

 

noncomputable def cholStep (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L' : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Fin.cons (√(A 0 0)) 0)
    fun i => Fin.cons (A i.succ 0 / √(A 0 0)) (L' i))

theorem isCholesky_step {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
    (h0 : 0 < A 0 0) {L' : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky (elimStep A) L') :
    IsCholesky A (cholStep A L') := by
  obtain ⟨hL, hpos, hS⟩ := h
  have hr : 0 < √(A 0 0) := Real.sqrt_pos.mpr h0
  have hrr : √(A 0 0) * √(A 0 0) = A 0 0 := Real.mul_self_sqrt h0.le
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · change i < j at hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simp [cholStep]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => simpa [cholStep] using hL (Fin.succ_lt_succ_iff.mp hij)
  · induction i using Fin.cases with
    | zero => simpa [cholStep] using hr
    | succ i => simpa [cholStep] using hpos i
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [cholStep, hrr]
      | succ j =>
        simp only [cholStep, of_apply, transpose_apply, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [hA.apply 0 j.succ]
        field_simp
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [cholStep, of_apply, transpose_apply, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        field_simp
      | succ j =>
        have hij := congrFun (congrFun hS i) j
        simp only [elimStep, of_apply, Matrix.mul_apply, transpose_apply] at hij
        simp only [cholStep, of_apply, transpose_apply, Fin.cons_zero, Fin.cons_succ]
        rw [← hij, hA.apply 0 j.succ]
        field_simp
        rw [Real.sq_sqrt h0.le]
        ring

 
theorem exists_isCholesky : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    PosPivots n A → ∃ L, IsCholesky A L
  | 0, A, _, _ => ⟨1, fun i => i.elim0, fun i => i.elim0, by ext i; exact i.elim0⟩
  | n + 1, A, hA, ⟨h0, h⟩ => by
    obtain ⟨L', hL'⟩ := exists_isCholesky n (elimStep A) (isSymm_elimStep hA) h
    exact ⟨_, isCholesky_step hA h0 hL'⟩

theorem IsCholesky.det_pos {A L : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky A L) :
    0 < L.det := by
  rw [det_of_isLowerTriangular L h.1]
  exact Finset.prod_pos fun i _ => h.2.1 i

 
theorem IsCholesky.isPosDef {A L : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky A L) :
    IsPosDef A := by
  have hdet : Lᵀ.det ≠ 0 := by rw [det_transpose]; exact h.det_pos.ne'
  obtain ⟨-, -, hA⟩ := h
  refine ⟨hA ▸ isSymm_mul_transpose_self L, fun x hx => ?_⟩
  have hLx : Lᵀ *ᵥ x ≠ 0 := fun h0 =>
    hx ((mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hdet.isUnit))
      (h0.trans (mulVec_zero _).symm))
  rw [hA, ← mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq]
  exact lt_of_le_of_ne (dot_self_nonneg _) (fun h0 => hLx (dotProduct_self_eq_zero.mp h0.symm))

 

@[book "thm:cholesky"]
theorem cholesky (A : Matrix (Fin n) (Fin n) ℝ) :
    ((∃ L, IsCholesky A L) ↔ IsPosDef A) ∧
      ∀ L₁ L₂, IsCholesky A L₁ → IsCholesky A L₂ → L₁ = L₂ := by
  refine ⟨⟨fun ⟨L, hL⟩ => hL.isPosDef, fun ⟨hA, h⟩ =>
    exists_isCholesky n A hA ((energy_iff_posPivots n A hA).mp h)⟩, fun L₁ L₂ h₁ h₂ => ?_⟩
  
  let M : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun L => Matrix.of fun i j => L i j / L j j
  let U : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun L => Matrix.of fun i j => L i i * L j i
  have hLU : ∀ L, IsCholesky A L → IsLU A (M L) (U L) := by
    rintro L ⟨hL, hpos, hA⟩
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
    · simp [M, hL hij]
    · simp [M, (hpos i).ne']
    · simp [U, hL (show OrderDual.toDual i < OrderDual.toDual j from hij)]
    · rw [hA]
      ext i j
      simp only [Matrix.mul_apply, transpose_apply, M, U, of_apply]
      exact Finset.sum_congr rfl fun k _ => by field_simp [(hpos k).ne']
  have hAu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, h₁.2.2, det_mul, det_transpose]
    exact (mul_pos h₁.det_pos h₁.det_pos).ne'.isUnit
  obtain ⟨hM, hU⟩ := isLU_unique hAu (hLU L₁ h₁) (hLU L₂ h₂)
  have hd : ∀ i, L₁ i i = L₂ i i := fun i => by
    have := congrFun (congrFun hU i) i
    simp only [U, of_apply] at this
    nlinarith [h₁.2.1 i, h₂.2.1 i]
  ext i j
  have := congrFun (congrFun hM i) j
  simp only [M, of_apply, hd j] at this
  rwa [div_left_inj₀ (h₂.2.1 j).ne'] at this

 

 

@[book "thm:positive-definite-tests"]
theorem positive_definite_tests {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    List.TFAE [
      ∀ x : Vec n, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x),
      ∀ (μ : ℝ) (x : Vec n), x ≠ 0 → A *ᵥ x = μ • x → 0 < μ,
      ∃ (m : ℕ) (R : Matrix (Fin m) (Fin n) ℝ), LinearIndependent ℝ R.col ∧ A = Rᵀ * R,
      ∀ k (hk : k ≤ n), 1 ≤ k → 0 < (leadingSub A k hk).det,
      PosPivots n A] := by
  tfae_have 1 → 2 := by
    intro h μ x hx hAx
    have h1 := h x hx
    rw [hAx, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (dot_self_nonneg x) (fun h0 => hx (dotProduct_self_eq_zero.mp h0.symm))
    exact pos_of_mul_pos_left h1 h2.le
  tfae_have 2 → 1 := by
    intro h x hx
    obtain ⟨Q, d, hQd⟩ := (spectral_real A).mpr hA
    have hd : ∀ k, 0 < d k := fun k => by
      have hq : Q.col k ⬝ᵥ Q.col k = 1 := by rw [hQd.eigen.2, ite_eq_left rfl]
      exact h (d k) (Q.col k)
        (fun h0 => by rw [h0, dotProduct_zero] at hq; exact zero_ne_one hq) (hQd.eigen.1 k)
    have hy : Qᵀ *ᵥ x ≠ 0 := fun h0 => hx (by
      rw [← one_mulVec x, ← (mem_orthogonalGroup_iff (Fin n) ℝ).mp hQd.1, ← mulVec_mulVec, h0,
        mulVec_zero])
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
    rw [← (quadForm_eq A x).1, (principal_axes hQd x).2]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (hd k) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hk).symm)⟩
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨L, hL⟩ := exists_isCholesky n A hA ((energy_iff_posPivots n A hA).mp h)
    refine ⟨n, Lᵀ, ?_, by rw [transpose_transpose, hL.2.2]⟩
    rw [← mulVec_injective_iff, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det,
      det_transpose]
    exact hL.det_pos.ne'.isUnit
  tfae_have 3 → 1 := by
    rintro ⟨m, R, hR, rfl⟩ x hx
    have hRx : R *ᵥ x ≠ 0 := fun h0 =>
      hx (mulVec_injective_iff.mpr hR (h0.trans (mulVec_zero _).symm))
    rw [← mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq, transpose_transpose]
    exact lt_of_le_of_ne (dot_self_nonneg _) (fun h0 => hRx (dotProduct_self_eq_zero.mp h0.symm))
  tfae_have 1 ↔ 5 := energy_iff_posPivots n A hA
  tfae_have 4 ↔ 5 := by
    rw [posPivots_iff_det]
    refine ⟨fun h k hk => ?_, fun h k hk _ => h k hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · exact h k hk hk1
  tfae_finish

 

 

@[book "def:rayleigh-quotient"]
noncomputable def rayleighQuot (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x)

 

@[book "thm:rayleigh"]
theorem rayleigh {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {q : Fin (n + 1) → Vec (n + 1)}
    {l : Fin (n + 1) → ℝ} (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (hAq : ∀ k, A *ᵥ q k = l k • q k) (hl : Antitone l) :
    (∀ x : Vec (n + 1), x ≠ 0 →
      l (Fin.last n) ≤ rayleighQuot A x ∧ rayleighQuot A x ≤ l 0) ∧
      rayleighQuot A (q 0) = l 0 ∧ rayleighQuot A (q (Fin.last n)) = l (Fin.last n) := by
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i k => q k i
  have hQc : ∀ k, Q.col k = q k := fun k => rfl
  have hA : IsSpectralDecomp A Q l := isSpectralDecomp_of_eigen (by simpa [hQc] using hq)
    (by simpa [hQc] using hAq)
  have h1 : IsSpectralDecomp 1 Q (fun _ => 1) := isSpectralDecomp_of_eigen
    (by simpa [hQc] using hq) (by simp)
  have hval : ∀ k, rayleighQuot A (q k) = l k := fun k => by
    rw [rayleighQuot, hAq, dotProduct_smul, smul_eq_mul, hq, ite_eq_left rfl, mul_one, div_one]
  refine ⟨fun x hx => ?_, hval 0, hval _⟩
  have hnum := (principal_axes hA x).2
  have hden := (principal_axes h1 x).2
  rw [(quadForm_eq A x).1] at hnum
  rw [(quadForm_eq 1 x).1, one_mulVec] at hden
  simp only [one_mul] at hden
  have hpos : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (dot_self_nonneg x) (fun h0 => hx (dotProduct_self_eq_zero.mp h0.symm))
  rw [rayleighQuot, le_div_iff₀ hpos, div_le_iff₀ hpos, hnum, hden, Finset.mul_sum,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hl (Fin.le_last k)) (sq_nonneg _),
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hl (Fin.zero_le k)) (sq_nonneg _)⟩

end Math3.A1
```
-/

/-!
## A1 Chapter 13: The singular value decomposition

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch13Svd.lean) · 15 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 13 of the volume A1. A real `m × n` matrix
is `A : Mat m n`, and an orthogonal matrix is `IsOrthogonalMatrix Q` (`Qᵀ Q = I`) of Chapter 10.
The book numbers singular values from `1`; here the index starts at `0`, so `σ₁` of the book is
`svdValue A 0`.

* `svdValue A k` is the singular value `√λ_k`, with `λ₀ ≥ λ₁ ≥ ⋯` the eigenvalues of `AᵀA`. It
  agrees with `LinearMap.singularValues` of Mathlib.
* `svdSigma m n s` is the `m × n` matrix `Σ` with `s i` on the diagonal, and `IsSVD A U s V r`
  says `A = U Σ Vᵀ` with `U`, `V` orthogonal and `s₀ ≥ ⋯ ≥ s_{r-1} > 0` the nonzero entries.
  Every matrix has one, with `s = svdValue A` and `r = rank A`, and every SVD has these values.
* `specNorm A` and `frobNorm A` are the spectral and the Frobenius norm. They agree with the
  norms of Mathlib on matrices, and they are `σ₁` and `√(σ₁² + ⋯ + σ_p²)`.
* `svdPinv U s V` is the pseudoinverse `V Σ⁺ Uᵀ`, which gives the shortest least squares
  solution.
* `svdTrunc U s V k` is the truncated sum `A_k`. The Eckart-Young theorem says it is a best
  approximation of rank `k`, and the Weyl inequality for singular values follows.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.EReal.Basic
import Math3.A1.Ch10Orthogonality
import Math3.A1.Ch11LeastSquares
import Math3.A1.Ch12Symmetric

 

open Matrix Finset

namespace Math3.A1

variable {m n : ℕ}

 

 
def svdSigma (m n : ℕ) (s : ℕ → ℝ) : Mat m n :=
  Matrix.of fun i j => if (i : ℕ) = j then s i else 0

theorem svdSigma_apply (s : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    svdSigma m n s i j = if (i : ℕ) = j then s i else 0 := rfl

theorem svdSigma_transpose (s : ℕ → ℝ) : (svdSigma m n s)ᵀ = svdSigma n m s := by
  ext i j
  simp only [transpose_apply, svdSigma_apply]
  by_cases h : (j : ℕ) = i
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem svdSigma_congr {s t : ℕ → ℝ} (h : ∀ i, i < m → i < n → s i = t i) :
    svdSigma m n s = svdSigma m n t := by
  ext i j
  simp only [svdSigma_apply]
  split_ifs with hij
  · exact h i i.2 (by rw [hij]; exact j.2)
  · rfl

theorem svdSigma_sub (s t : ℕ → ℝ) :
    svdSigma m n s - svdSigma m n t = svdSigma m n (fun i => s i - t i) := by
  ext i j
  simp only [Matrix.sub_apply, svdSigma_apply]
  split_ifs <;> simp

theorem svdSigma_one : svdSigma n n (fun _ => 1) = 1 := by
  ext i j
  simp [svdSigma_apply, Matrix.one_apply, Fin.val_inj]

theorem mul_svdSigma_apply {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (s : ℕ → ℝ) (i : Fin p)
    (j : Fin n) :
    (M * svdSigma k n s) i j = if h : (j : ℕ) < k then s j * M i ⟨j, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · rw [svdSigma_apply, ite_eq_left rfl]
      exact mul_comm _ _
    · intro l _ hl
      rw [svdSigma_apply, ite_eq_right, mul_zero]
      intro e
      exact hl (Fin.ext e)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [svdSigma_apply, ite_eq_right, mul_zero]
    intro e
    exact h (by rw [← e]; exact l.2)

theorem svdSigma_mulVec_apply (s : ℕ → ℝ) (y : Vec n) (i : Fin m) :
    (svdSigma m n s *ᵥ y) i = if h : (i : ℕ) < n then s i * y ⟨i, h⟩ else 0 := by
  simp only [mulVec, dotProduct, svdSigma_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · rw [ite_eq_left rfl]
    · intro l _ hl
      rw [ite_eq_right, zero_mul]
      intro e
      exact hl (Fin.ext e.symm)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right, zero_mul]
    intro e
    exact h (by rw [e]; exact l.2)

theorem svdSigma_mul_svdSigma {k : ℕ} (s t : ℕ → ℝ) :
    svdSigma m k s * svdSigma k n t =
      svdSigma m n (fun i => if i < k then s i * t i else 0) := by
  ext i j
  simp only [mul_svdSigma_apply, svdSigma_apply]
  split_ifs <;> simp_all [mul_comm]
  omega

 
theorem svd_sum_fin_ite (F : ℕ → ℝ) :
    ∑ i : Fin m, (if (i : ℕ) < n then F i else 0) = ∑ l ∈ range (min m n), F l := by
  refine (Fin.sum_univ_eq_sum_range (fun l => if l < n then F l else 0) m).trans ?_
  change ∑ l ∈ range m, (if l < n then F l else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [lt_min_iff]

 
theorem svd_sum_range_of_zero {β : Type*} [AddCommMonoid β] (f : ℕ → β) {a b : ℕ}
    (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → f i = 0) :
    ∑ i ∈ range b, f i = ∑ i ∈ range a, f i :=
  (Finset.sum_subset (Finset.range_mono hab) fun i hb ha =>
    h i (by simpa using ha) (by simpa using hb)).symm

theorem length_svdSigma_mulVec_sq (t : ℕ → ℝ) (y : Vec n) :
    length (svdSigma m n t *ᵥ y) ^ 2 =
      ∑ j : Fin n, (if (j : ℕ) < m then t j ^ 2 else 0) * y j ^ 2 := by
  let F : ℕ → ℝ := fun l => if h : l < n then t l ^ 2 * y ⟨l, h⟩ ^ 2 else 0
  have h1 : ∀ i : Fin m, (svdSigma m n t *ᵥ y) i * (svdSigma m n t *ᵥ y) i =
      if (i : ℕ) < n then F i else 0 := by
    intro i
    rw [svdSigma_mulVec_apply]
    by_cases h : (i : ℕ) < n
    · simp only [dite_eq_left h, ite_eq_left h, F]
      ring
    · simp only [dite_eq_right h, ite_eq_right h, mul_zero]
  have h2 : ∀ j : Fin n, (if (j : ℕ) < m then t j ^ 2 else 0) * y j ^ 2 =
      if (j : ℕ) < m then F j else 0 := by
    intro j
    by_cases h : (j : ℕ) < m
    · simp only [ite_eq_left h, F, dite_eq_left j.2, Fin.eta]
    · simp only [ite_eq_right h, zero_mul]
  rw [length_sq, dotProduct_eq_sum, Fintype.sum_congr _ _ h1, Fintype.sum_congr _ _ h2,
    svd_sum_fin_ite F, svd_sum_fin_ite F, min_comm]

theorem length_svdSigma_mulVec_le {t : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i, i < m → i < n → |t i| ≤ c) (y : Vec n) :
    length (svdSigma m n t *ᵥ y) ≤ c * length y := by
  rw [← pow_le_pow_iff_left₀ (length_nonneg _) (mul_nonneg hc (length_nonneg y)) two_ne_zero,
    mul_pow, length_svdSigma_mulVec_sq, length_sq, dotProduct_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · have : t j ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht j h j.2) 2
    nlinarith [mul_self_nonneg (y j)]
  · rw [zero_mul]
    exact mul_nonneg (sq_nonneg c) (mul_self_nonneg _)

theorem le_length_svdSigma_mulVec {k : ℕ} {t : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i, i < k → i < m ∧ c ≤ |t i|) (y : Vec k) :
    c * length y ≤ length (svdSigma m k t *ᵥ y) := by
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hc (length_nonneg y)) (length_nonneg _) two_ne_zero,
    mul_pow, length_svdSigma_mulVec_sq, length_sq, dotProduct_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hjm, hcj⟩ := ht j j.2
  rw [ite_eq_left hjm]
  have : c ^ 2 ≤ t j ^ 2 := by
    rw [← sq_abs (t j)]
    exact pow_le_pow_left₀ hc hcj 2
  nlinarith [mul_self_nonneg (y j)]

theorem svd_length_single (j : Fin n) : length (Pi.single j (1 : ℝ) : Vec n) = 1 := by
  unfold length
  rw [dotProduct_single, Pi.single_eq_same, mul_one, Real.sqrt_one]

theorem length_svdSigma_mulVec_single (t : ℕ → ℝ) (j : Fin n) (hj : (j : ℕ) < m) :
    length (svdSigma m n t *ᵥ (Pi.single j (1 : ℝ) : Vec n)) = |t j| := by
  rw [← pow_left_inj₀ (length_nonneg _) (abs_nonneg _) two_ne_zero, length_svdSigma_mulVec_sq,
    sq_abs, Finset.sum_eq_single j]
  · rw [ite_eq_left hj, Pi.single_eq_same]
    ring
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl]
    ring
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem rank_svdSigma_le {k : ℕ} (t : ℕ → ℝ) (ht : ∀ i, k ≤ i → t i = 0) :
    (svdSigma m n t).rank ≤ k := by
  have h : svdSigma m n t = svdSigma m k (fun _ => 1) * svdSigma k n t := by
    rw [svdSigma_mul_svdSigma]
    congr 1
    funext i
    split_ifs with hi
    · rw [one_mul]
    · exact ht i (not_lt.mp hi)
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

 

theorem svd_length_orth {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    length (Q *ᵥ x) = length x := by
  have h := (orthogonal_matrix Q).out 1 3
  exact h.mp hQ x

theorem svd_orth_mul_transpose {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) : Q * Qᵀ = 1 := by
  have h := (orthogonal_matrix Q).out 1 2
  exact (h.mp hQ).1

theorem svd_orth_transpose {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) :
    IsOrthogonalMatrix Qᵀ := by
  unfold IsOrthogonalMatrix
  rw [transpose_transpose]
  exact svd_orth_mul_transpose hQ

theorem svd_length_col {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (j : Fin n) :
    length (Q.col j) = 1 := by
  have hQ' : Qᵀ * Q = 1 := hQ
  unfold length
  rw [col_dotProduct_col, hQ', one_apply_eq, Real.sqrt_one]

 
theorem svd_orth_of_basis (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    IsOrthogonalMatrix (Matrix.of fun i j => WithLp.ofLp (b j) i) := by
  unfold IsOrthogonalMatrix
  ext j k
  rw [← col_dotProduct_col, Matrix.one_apply]
  have h : (Matrix.of fun i j => WithLp.ofLp (b j) i).col j ⬝ᵥ
      (Matrix.of fun i j => WithLp.ofLp (b j) i).col k = inner ℝ (b j) (b k) := by
    rw [← inner_toEuclidean]
    rfl
  rw [h, orthonormal_iff_ite.mp b.orthonormal j k]

theorem svd_linIndep_col {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (p : Fin n → Prop) :
    LinearIndependent ℝ (fun j : {j // p j} => Q.col j) := by
  have h := (orthogonal_matrix Q).out 1 2
  exact (linearIndependent_col_iff_isUnit.mpr (h.mp hQ).2.1).comp
    Subtype.val Subtype.val_injective

theorem svd_mul_mid {p q k l o : ℕ} {V : Mat k k} (hV : Vᵀ * V = 1)
    (X : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin q) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin l) ℝ) (Y : Matrix (Fin l) (Fin o) ℝ) :
    X * P * Vᵀ * (V * Q * Y) = X * (P * Q) * Y := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V (Q * Y), hV, Matrix.one_mul]

 
def svdCol {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) : Vec p :=
  if h : i < q then M.col ⟨i, h⟩ else 0

theorem svdCol_fin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (j : Fin q) :
    svdCol M j = M.col j := by
  rw [svdCol, dite_eq_left j.2]

 

 
noncomputable abbrev svdCLM (A : Mat m n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (toEuclideanLin.trans LinearMap.toContinuousLinearMap) A

theorem svdCLM_toEuclidean (A : Mat m n) (x : Vec n) :
    svdCLM A (toEuclidean x) = toEuclidean (A *ᵥ x) := rfl

 

@[book "def:spectral-norm"]
noncomputable def specNorm (A : Mat m n) : ℝ :=
  sSup ((fun x => length (A *ᵥ x)) '' {x | length x = 1})

theorem specNorm_eq_norm_svdCLM (A : Mat m n) : specNorm A = ‖svdCLM A‖ := by
  rw [← ContinuousLinearMap.sSup_sphere_eq_norm, specNorm]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toEuclidean x, by rw [← length_eq_norm, hx],
      by rw [svdCLM_toEuclidean, length_eq_norm]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨WithLp.ofLp y, by rw [length_eq_norm]; exact hy, ?_⟩
    rw [length_eq_norm]
    rfl

 
theorem specNorm_eq_norm (A : Mat m n) :
    specNorm A = @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  rw [specNorm_eq_norm_svdCLM, Matrix.l2_opNorm_def]

theorem length_mulVec_le_specNorm (A : Mat m n) (x : Vec n) :
    length (A *ᵥ x) ≤ specNorm A * length x := by
  rw [specNorm_eq_norm_svdCLM, length_eq_norm, length_eq_norm, ← svdCLM_toEuclidean]
  exact (svdCLM A).le_opNorm _

theorem specNorm_nonneg (A : Mat m n) : 0 ≤ specNorm A := by
  rw [specNorm_eq_norm_svdCLM]
  exact norm_nonneg _

theorem specNorm_le_of {A : Mat m n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, length (A *ᵥ x) ≤ c * length x) : specNorm A ≤ c := by
  rw [specNorm_eq_norm_svdCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y => ?_
  have hy := h (WithLp.ofLp y)
  rw [length_eq_norm, length_eq_norm] at hy
  exact hy

theorem specNorm_add_le (A B : Mat m n) : specNorm (A + B) ≤ specNorm A + specNorm B := by
  refine specNorm_le_of (add_nonneg (specNorm_nonneg A) (specNorm_nonneg B)) fun x => ?_
  rw [add_mulVec, add_mul]
  exact (triangle_inequality _ _).trans
    (add_le_add (length_mulVec_le_specNorm A x) (length_mulVec_le_specNorm B x))

theorem specNorm_orth_mul {Q : Mat m m} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    specNorm (Q * A) = specNorm A := by
  apply le_antisymm
  · refine specNorm_le_of (specNorm_nonneg A) fun x => ?_
    rw [← mulVec_mulVec x Q A, svd_length_orth hQ]
    exact length_mulVec_le_specNorm A x
  · refine specNorm_le_of (specNorm_nonneg _) fun x => ?_
    rw [← svd_length_orth hQ (A *ᵥ x), mulVec_mulVec]
    exact length_mulVec_le_specNorm _ x

theorem specNorm_mul_orth {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    specNorm (A * Q) = specNorm A := by
  apply le_antisymm
  · refine specNorm_le_of (specNorm_nonneg A) fun x => ?_
    rw [← mulVec_mulVec x A Q, ← svd_length_orth hQ x]
    exact length_mulVec_le_specNorm A _
  · refine specNorm_le_of (specNorm_nonneg _) fun x => ?_
    have hx : x = Q *ᵥ (Qᵀ *ᵥ x) := by
      rw [mulVec_mulVec, svd_orth_mul_transpose hQ, one_mulVec]
    have h := length_mulVec_le_specNorm (A * Q) (Qᵀ *ᵥ x)
    rw [← mulVec_mulVec (Qᵀ *ᵥ x) A Q, ← hx,
      svd_length_orth (svd_orth_transpose hQ)] at h
    exact h

theorem specNorm_svdSigma_le {t : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i, i < m → i < n → |t i| ≤ c) : specNorm (svdSigma m n t) ≤ c :=
  specNorm_le_of hc (length_svdSigma_mulVec_le hc ht)

theorem abs_le_specNorm_svdSigma (t : ℕ → ℝ) (j : ℕ) (hm : j < m) (hn : j < n) :
    |t j| ≤ specNorm (svdSigma m n t) := by
  have h := length_mulVec_le_specNorm (svdSigma m n t) (Pi.single (⟨j, hn⟩ : Fin n) 1)
  rwa [length_svdSigma_mulVec_single _ _ hm, svd_length_single, mul_one] at h

 

@[book "def:frobenius-norm"]
noncomputable def frobNorm (A : Mat m n) : ℝ :=
  √(∑ i, ∑ j, A i j ^ 2)

theorem svd_trace_transpose_mul_self (A : Mat m n) :
    trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  simp only [sq]

theorem frobNorm_eq_sqrt_trace (A : Mat m n) : frobNorm A = √(trace (Aᵀ * A)) := by
  rw [frobNorm, svd_trace_transpose_mul_self]

 
theorem frobNorm_eq_norm (A : Mat m n) :
    frobNorm A = @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  rw [Matrix.frobenius_norm_def, frobNorm, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

theorem frobNorm_orth_mul {Q : Mat m m} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    frobNorm (Q * A) = frobNorm A := by
  have hQ' : Qᵀ * Q = 1 := hQ
  rw [frobNorm_eq_sqrt_trace, frobNorm_eq_sqrt_trace, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ Q A, hQ', Matrix.one_mul]

theorem frobNorm_mul_orth {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    frobNorm (A * Q) = frobNorm A := by
  have h : (A * Q)ᵀ * (A * Q) = Qᵀ * (Aᵀ * A * Q) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [frobNorm_eq_sqrt_trace, frobNorm_eq_sqrt_trace, h, trace_mul_comm,
    Matrix.mul_assoc, svd_orth_mul_transpose hQ, Matrix.mul_one]

theorem frobNorm_svdSigma (t : ℕ → ℝ) :
    frobNorm (svdSigma m n t) = √(∑ i ∈ range (min m n), t i ^ 2) := by
  have h : ∀ i : Fin m, ∑ j : Fin n, svdSigma m n t i j ^ 2 =
      if (i : ℕ) < n then t i ^ 2 else 0 := by
    intro i
    simp only [svdSigma_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right (fun e => hj (Fin.ext e.symm))]
        ring
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (fun e => h (by rw [e]; exact j.2))]
      ring
  rw [frobNorm, Fintype.sum_congr _ _ h, svd_sum_fin_ite (fun i => t i ^ 2)]

 

theorem svd_gram_eq (A : Mat m n) :
    toEuclideanLin (Aᵀ * A) = LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact toLpLin_mul_same (p := 2) Aᵀ A

theorem svd_isSymmetric_gram (A : Mat m n) : (toEuclideanLin (Aᵀ * A)).IsSymmetric := by
  rw [svd_gram_eq]
  exact (toEuclideanLin A).isSymmetric_adjoint_comp_self

theorem svd_finrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
  finrank_euclideanSpace_fin

 
noncomputable def svdGramEig (A : Mat m n) : Fin n → ℝ :=
  (svd_isSymmetric_gram A).eigenvalues svd_finrank

 

@[book "def:singular-value"]
noncomputable def svdValue (A : Mat m n) (k : ℕ) : ℝ :=
  if h : k < min m n then √(svdGramEig A ⟨k, (lt_min_iff.mp h).2⟩) else 0

theorem svd_eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T S : E →ₗ[ℝ] E} (h : T = S) (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) {k : ℕ} (hk : Module.finrank ℝ E = k) :
    hT.eigenvalues hk = hS.eigenvalues hk := by
  subst h
  rfl

theorem svdGramEig_eq (A : Mat m n) (i : Fin n) :
    svdGramEig A i = (toEuclideanLin A).singularValues i ^ 2 := by
  rw [(toEuclideanLin A).sq_singularValues_fin svd_finrank i]
  unfold svdGramEig
  exact congrFun (svd_eigenvalues_congr (svd_gram_eq A) _ _ svd_finrank) i

theorem svd_rank_eq_finrank_range (A : Mat m n) :
    A.rank = Module.finrank ℝ (LinearMap.range (toEuclideanLin A)) := by
  rw [Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, ← toEuclideanLin_eq_toLin_orthonormal]

 
theorem svdValue_eq_singularValues (A : Mat m n) (k : ℕ) :
    svdValue A k = (toEuclideanLin A).singularValues k := by
  unfold svdValue
  split_ifs with h
  · rw [svdGramEig_eq, Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]
  · symm
    by_cases hn : n ≤ k
    · exact LinearMap.singularValues_of_finrank_le _
        (by rw [finrank_euclideanSpace_fin]; exact hn)
    · have hm : m ≤ k := by
        by_contra hm
        exact h (lt_min (by omega) (by omega))
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      exact (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin]; exact hm)

theorem svdValue_nonneg (A : Mat m n) (k : ℕ) : 0 ≤ svdValue A k := by
  rw [svdValue_eq_singularValues]
  exact LinearMap.singularValues_nonneg _ _

theorem svdValue_antitone (A : Mat m n) : Antitone (svdValue A) := by
  intro a b h
  rw [svdValue_eq_singularValues, svdValue_eq_singularValues]
  exact LinearMap.singularValues_antitone _ h

theorem svdValue_pos_iff (A : Mat m n) (k : ℕ) : 0 < svdValue A k ↔ k < A.rank := by
  rw [svdValue_eq_singularValues, svd_rank_eq_finrank_range]
  exact LinearMap.singularValues_pos_iff_lt_finrank_range _

theorem svdValue_eq_zero_iff (A : Mat m n) (k : ℕ) : svdValue A k = 0 ↔ A.rank ≤ k := by
  rw [svdValue_eq_singularValues, svd_rank_eq_finrank_range]
  exact LinearMap.singularValues_eq_zero_iff_le_finrank_range _

theorem svd_rank_le_min (A : Mat m n) : A.rank ≤ min m n :=
  le_min (rank_le_height A) (rank_le_width A)

 

theorem svd_exists_eigvec (A : Mat m n) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i j,
      (A *ᵥ WithLp.ofLp (b i)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b j)) =
        if i = j then svdValue A i ^ 2 else 0 := by
  refine ⟨(toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvectorBasis
    svd_finrank, fun i j => ?_⟩
  rw [← inner_toEuclidean]
  change inner ℝ (toEuclideanLin A _) (toEuclideanLin A _) = _
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    LinearMap.IsSymmetric.apply_eigenvectorBasis, inner_smul_right,
    orthonormal_iff_ite.mp (OrthonormalBasis.orthonormal _) i j]
  have he : (toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvalues svd_finrank j =
      svdValue A j ^ 2 := by
    rw [svdValue_eq_singularValues]
    exact ((toEuclideanLin A).sq_singularValues_fin svd_finrank j).symm
  split_ifs with h
  · subst h
    rw [mul_one]
    exact he
  · rw [mul_zero]

 

 

@[book "def:singular-vectors"]
def IsSingularPair (A : Mat m n) (σ : ℝ) (v : Vec n) (u : Vec m) : Prop :=
  0 < σ ∧ length v = 1 ∧ length u = 1 ∧ A *ᵥ v = σ • u ∧ Aᵀ *ᵥ u = σ • v

 

@[book "def:svd"]
def IsSVD (A : Mat m n) (U : Mat m m) (s : ℕ → ℝ) (V : Mat n n) (r : ℕ) : Prop :=
  IsOrthogonalMatrix U ∧ IsOrthogonalMatrix V ∧ r ≤ min m n ∧ Antitone s ∧
    (∀ i, i < r → 0 < s i) ∧ (∀ i, r ≤ i → s i = 0) ∧ A = U * svdSigma m n s * Vᵀ

theorem svd_eq_sum (U : Mat m m) (t : ℕ → ℝ) (V : Mat n n) :
    U * svdSigma m n t * Vᵀ = ∑ i ∈ range (min m n), t i • vecMulVec (svdCol U i) (svdCol V i) := by
  ext a c
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ l, F l = t l * svdCol U l a * svdCol V l c :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ j : Fin n, (U * svdSigma m n t) a j * Vᵀ j c =
      if (j : ℕ) < m then F j else 0 := by
    intro j
    rw [mul_svdSigma_apply, transpose_apply]
    by_cases h : (j : ℕ) < m
    · rw [dite_eq_left h, ite_eq_left h, hF]
      simp only [svdCol, dite_eq_left h, dite_eq_left j.2, col_apply, Fin.eta]
    · rw [dite_eq_right h, ite_eq_right h, zero_mul]
  rw [Matrix.mul_apply, Fintype.sum_congr _ _ h1, svd_sum_fin_ite F, min_comm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hF, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_assoc]

section IsSVD

variable {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}

theorem IsSVD.nonneg (h : IsSVD A U s V r) (i : ℕ) : 0 ≤ s i := by
  by_cases hi : i < r
  · exact (h.2.2.2.2.1 i hi).le
  · rw [h.2.2.2.2.2.1 i (not_lt.mp hi)]

 
theorem IsSVD.eq_sum (h : IsSVD A U s V r) :
    A = ∑ i ∈ range r, s i • vecMulVec (svdCol U i) (svdCol V i) := by
  rw [h.2.2.2.2.2.2, svd_eq_sum]
  exact svd_sum_range_of_zero _ h.2.2.1 fun i hi _ => by rw [h.2.2.2.2.2.1 i hi, zero_smul]

theorem IsSVD.mul_right (h : IsSVD A U s V r) : A * V = U * svdSigma m n s := by
  have hV' : Vᵀ * V = 1 := h.2.1
  rw [h.2.2.2.2.2.2, Matrix.mul_assoc, hV', Matrix.mul_one]

theorem IsSVD.transpose (h : IsSVD A U s V r) : IsSVD Aᵀ V s U r := by
  obtain ⟨hU, hV, hr, hs, hpos, hzero, hA⟩ := h
  refine ⟨hV, hU, by rw [min_comm]; exact hr, hs, hpos, hzero, ?_⟩
  rw [hA, transpose_mul, transpose_mul, transpose_transpose, svdSigma_transpose,
    Matrix.mul_assoc]

theorem IsSVD.mulVec_svdCol (h : IsSVD A U s V r) (i : ℕ) :
    A *ᵥ svdCol V i = s i • svdCol U i := by
  by_cases hi : i < n
  · funext a
    have h1 : (A *ᵥ svdCol V i) a = (A * V) a ⟨i, hi⟩ := by
      simp only [svdCol, dite_eq_left hi, mulVec, dotProduct, Matrix.mul_apply, col_apply]
    rw [h1, h.mul_right, mul_svdSigma_apply, Pi.smul_apply, smul_eq_mul, svdCol]
    split_ifs <;> simp
  · have hz : s i = 0 := h.2.2.2.2.2.1 i (h.2.2.1.trans ((min_le_right m n).trans (not_lt.mp hi)))
    rw [hz, zero_smul, svdCol, dite_eq_right hi, mulVec_zero]

theorem IsSVD.singularPair (h : IsSVD A U s V r) {i : ℕ} (hi : i < r) :
    IsSingularPair A (s i) (svdCol V i) (svdCol U i) := by
  have him : i < m := lt_of_lt_of_le hi (h.2.2.1.trans (min_le_left m n))
  have hin : i < n := lt_of_lt_of_le hi (h.2.2.1.trans (min_le_right m n))
  refine ⟨h.2.2.2.2.1 i hi, ?_, ?_, h.mulVec_svdCol i, h.transpose.mulVec_svdCol i⟩
  · rw [svdCol, dite_eq_left hin]
    exact svd_length_col h.2.1 _
  · rw [svdCol, dite_eq_left him]
    exact svd_length_col h.1 _

 

theorem IsSVD.le_specNorm_sub (h : IsSVD A U s V r) {B : Mat m n} {k : ℕ}
    (hB : B.rank ≤ k) : s k ≤ specNorm (A - B) := by
  have hnn := h.nonneg
  obtain ⟨hU, hV, hr, hs, -, hzero, hA⟩ := h
  by_cases hkr : k < r
  swap
  · rw [hzero k (not_lt.mp hkr)]
    exact specNorm_nonneg _
  have hkn : k + 1 ≤ n := lt_of_lt_of_le hkr (hr.trans (min_le_right m n))
  have hkm : k + 1 ≤ m := lt_of_lt_of_le hkr (hr.trans (min_le_left m n))
  have hV' : Vᵀ * V = 1 := hV
  obtain ⟨E, hE⟩ : ∃ E, E = svdSigma n (k + 1) (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨z, hz, hz0⟩ : ∃ z : Vec (k + 1), (B * V * E) *ᵥ z = 0 ∧ z ≠ 0 := by
    have h1 := rank_add_finrank_ker (B * V * E)
    have h2 : (B * V * E).rank ≤ k :=
      ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans hB
    have hne : LinearMap.ker (B * V * E).mulVecLin ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at h1
      omega
    obtain ⟨z, hzk, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨z, by rwa [LinearMap.mem_ker, mulVecLin_apply] at hzk, hz0⟩
  have hlenE : ∀ w : Vec (k + 1), length (E *ᵥ w) = length w := by
    intro w
    rw [hE]
    apply le_antisymm
    · have h1 := length_svdSigma_mulVec_le (m := n) (t := fun _ => 1) zero_le_one
        (fun i _ _ => by simp) w
      rwa [one_mul] at h1
    · have h1 := le_length_svdSigma_mulVec (m := n) (t := fun _ => 1) zero_le_one
        (fun i hi => ⟨by omega, by simp⟩) w
      rwa [one_mul] at h1
  have hAx : (A - B) *ᵥ (V *ᵥ (E *ᵥ z)) = U *ᵥ ((svdSigma m n s * E) *ᵥ z) := by
    have hBx : B *ᵥ (V *ᵥ (E *ᵥ z)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hz
    rw [sub_mulVec, hBx, sub_zero, hA, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (U * svdSigma m n s) Vᵀ V, hV', Matrix.mul_one, Matrix.mul_assoc]
  have hlow : s k * length z ≤ length ((svdSigma m n s * E) *ᵥ z) := by
    rw [hE, svdSigma_mul_svdSigma]
    refine le_length_svdSigma_mulVec (hnn k) (fun i hi => ⟨by omega, ?_⟩) z
    rw [ite_eq_left (by omega : i < n), mul_one, abs_of_nonneg (hnn i)]
    exact hs (by omega : i ≤ k)
  have hzpos : 0 < length z := (length_pos_iff z).mpr hz0
  have hup := length_mulVec_le_specNorm (A - B) (V *ᵥ (E *ᵥ z))
  rw [hAx, svd_length_orth hU, svd_length_orth hV, hlenE] at hup
  exact le_of_mul_le_mul_right (hlow.trans hup) hzpos

end IsSVD

 
theorem svd_exists (A : Mat m n) : ∃ U V, IsSVD A U (svdValue A) V A.rank := by
  obtain ⟨b, hdot⟩ := svd_exists_eigvec A
  have hrm : A.rank ≤ m := rank_le_height A
  have hrn : A.rank ≤ n := rank_le_width A
  obtain ⟨w, hw⟩ : ∃ w : Fin m → EuclideanSpace ℝ (Fin m), ∀ (i : Fin m) (h : (i : ℕ) < n),
      w i = WithLp.toLp 2 ((svdValue A i)⁻¹ • (A *ᵥ WithLp.ofLp (b ⟨i, h⟩))) :=
    ⟨fun i => if h : (i : ℕ) < n then
      WithLp.toLp 2 ((svdValue A i)⁻¹ • (A *ᵥ WithLp.ofLp (b ⟨i, h⟩))) else 0,
      fun i h => dite_eq_left h⟩
  have hon : Orthonormal ℝ ({i : Fin m | (i : ℕ) < A.rank}.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_ofPred_eq] at hi hj
    have hin : (i : ℕ) < n := lt_of_lt_of_le hi hrn
    have hjn : (j : ℕ) < n := lt_of_lt_of_le hj hrn
    change inner ℝ (w i) (w j) = _
    rw [hw i hin, hw j hjn, inner_toEuclidean, smul_dotProduct, dotProduct_smul, hdot]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < svdValue A i := (svdValue_pos_iff A i).mpr hi
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, smul_eq_mul]
      field_simp
    · rw [ite_eq_right (by simpa [Fin.ext_iff] using hij), ite_eq_right (by simpa using hij),
        smul_zero, smul_zero]
  obtain ⟨bU, hbU⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) hon
  obtain ⟨U, hU, hUdef⟩ : ∃ U : Mat m m, IsOrthogonalMatrix U ∧
      ∀ i j, U i j = WithLp.ofLp (bU j) i := ⟨_, svd_orth_of_basis bU, fun _ _ => rfl⟩
  obtain ⟨V, hV, hVdef⟩ : ∃ V : Mat n n, IsOrthogonalMatrix V ∧
      ∀ i j, V i j = WithLp.ofLp (b j) i := ⟨_, svd_orth_of_basis b, fun _ _ => rfl⟩
  have hAV : A * V = U * svdSigma m n (svdValue A) := by
    ext i j
    rw [mul_svdSigma_apply]
    have hcol : (A * V) i j = (A *ᵥ WithLp.ofLp (b j)) i := by
      rw [Matrix.mul_apply]
      simp only [mulVec, dotProduct, hVdef]
    rw [hcol]
    by_cases hjr : (j : ℕ) < A.rank
    · have hjm : (j : ℕ) < m := lt_of_lt_of_le hjr hrm
      have hpos : 0 < svdValue A j := (svdValue_pos_iff A j).mpr hjr
      rw [dite_eq_left hjm, hUdef, hbU ⟨j, hjm⟩ hjr, hw ⟨j, hjm⟩ j.2]
      simp only [Fin.eta, Pi.smul_apply, smul_eq_mul]
      field_simp
    · have hz : svdValue A j = 0 := (svdValue_eq_zero_iff A j).mpr (not_lt.mp hjr)
      have h0 : A *ᵥ WithLp.ofLp (b j) = 0 := by
        apply dotProduct_self_eq_zero.mp
        rw [hdot j j, ite_eq_left rfl, hz]
        ring
      rw [h0, Pi.zero_apply]
      split_ifs <;> simp [hz]
  refine ⟨U, V, hU, hV, svd_rank_le_min A, svdValue_antitone A,
    fun i hi => (svdValue_pos_iff A i).mpr hi,
    fun i hi => (svdValue_eq_zero_iff A i).mpr hi, ?_⟩
  calc A = A * (V * Vᵀ) := by rw [svd_orth_mul_transpose hV, Matrix.mul_one]
    _ = U * svdSigma m n (svdValue A) * Vᵀ := by rw [← Matrix.mul_assoc, hAV]

 

 
noncomputable def svdTrunc (U : Mat m m) (s : ℕ → ℝ) (V : Mat n n) (k : ℕ) : Mat m n :=
  ∑ i ∈ range k, s i • vecMulVec (svdCol U i) (svdCol V i)

section IsSVD

variable {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}

theorem IsSVD.svdTrunc_eq (h : IsSVD A U s V r) (k : ℕ) :
    svdTrunc U s V k = U * svdSigma m n (fun i => if i < k then s i else 0) * Vᵀ := by
  rw [svd_eq_sum, svdTrunc]
  have hc1 : min k (min m n) ≤ k := min_le_left _ _
  have hc2 : min k (min m n) ≤ min m n := min_le_right _ _
  rw [svd_sum_range_of_zero _ hc1, svd_sum_range_of_zero _ hc2]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hi) hc1)]
  · intro i hi _
    rw [ite_eq_right (by omega), zero_smul]
  · intro i hi _
    have hmin : min m n ≤ i := by omega
    rw [h.2.2.2.2.2.1 i (h.2.2.1.trans hmin), zero_smul]

theorem IsSVD.sub_svdTrunc (h : IsSVD A U s V r) (k : ℕ) :
    A - svdTrunc U s V k = U * svdSigma m n (fun i => if i < k then 0 else s i) * Vᵀ := by
  rw [h.svdTrunc_eq k]
  nth_rewrite 1 [h.2.2.2.2.2.2]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, svdSigma_sub]
  congr 3
  funext i
  split_ifs <;> ring

theorem IsSVD.rank_svdTrunc_le (h : IsSVD A U s V r) (k : ℕ) : (svdTrunc U s V k).rank ≤ k := by
  rw [h.svdTrunc_eq]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rank_svdSigma_le _ fun i hi => ite_eq_right (not_lt.mpr hi)))

theorem IsSVD.specNorm_sub_svdTrunc (h : IsSVD A U s V r) (k : ℕ) :
    specNorm (A - svdTrunc U s V k) = s k := by
  apply le_antisymm _ (h.le_specNorm_sub (h.rank_svdTrunc_le k))
  rw [h.sub_svdTrunc k, specNorm_mul_orth (svd_orth_transpose h.2.1), specNorm_orth_mul h.1]
  refine specNorm_svdSigma_le (h.nonneg k) fun i _ _ => ?_
  split_ifs with hik
  · rw [abs_zero]
    exact h.nonneg k
  · rw [abs_of_nonneg (h.nonneg i)]
    exact h.2.2.2.1 (not_lt.mp hik)

 
theorem IsSVD.svdValue_eq (h : IsSVD A U s V r) (k : ℕ) : svdValue A k = s k := by
  obtain ⟨U', V', h'⟩ := svd_exists A
  apply le_antisymm
  · exact (h'.le_specNorm_sub (h.rank_svdTrunc_le k)).trans (h.specNorm_sub_svdTrunc k).le
  · exact (h.le_specNorm_sub (h'.rank_svdTrunc_le k)).trans (h'.specNorm_sub_svdTrunc k).le

 
theorem IsSVD.rank_eq (h : IsSVD A U s V r) : r = A.rank := by
  have hk : ∀ k, k < r ↔ k < A.rank := fun k => by
    rw [← svdValue_pos_iff, h.svdValue_eq]
    exact ⟨h.2.2.2.2.1 k, fun hp => by_contra fun hn => hp.ne' (h.2.2.2.2.2.1 k (not_lt.mp hn))⟩
  exact le_antisymm (not_lt.mp fun hlt => lt_irrefl _ ((hk _).mp hlt))
    (not_lt.mp fun hlt => lt_irrefl _ ((hk _).mpr hlt))

end IsSVD

 

@[book "thm:svd"]
theorem svd (A : Mat m n) :
    (∃ U V, IsSVD A U (svdValue A) V A.rank ∧
      (∀ i, i < A.rank → IsSingularPair A (svdValue A i) (svdCol V i) (svdCol U i)) ∧
      ∀ j : Fin n, A.rank ≤ j → A *ᵥ V.col j = 0) ∧
    ∀ U s V r, IsSVD A U s V r → r = A.rank ∧ ∀ i, s i = svdValue A i := by
  refine ⟨?_, fun U s V r h => ⟨h.rank_eq, fun i => (h.svdValue_eq i).symm⟩⟩
  obtain ⟨U, V, h⟩ := svd_exists A
  refine ⟨U, V, h, fun i hi => h.singularPair hi, fun j hj => ?_⟩
  have := h.mulVec_svdCol j
  rwa [(svdValue_eq_zero_iff A j).mpr hj, zero_smul, svdCol_fin] at this

 

theorem svd_card_lt {r : ℕ} (hr : r ≤ n) : Fintype.card {j : Fin n // (j : ℕ) < r} = r :=
  (Fintype.card_congr ⟨fun j => ⟨j.1, j.2⟩, fun i => ⟨⟨i, lt_of_lt_of_le i.2 hr⟩, i.2⟩,
    fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin r)

theorem svd_card_ge {r : ℕ} (hr : r ≤ n) : Fintype.card {j : Fin n // r ≤ (j : ℕ)} = n - r := by
  have h1 := Fintype.card_subtype_compl (fun j : Fin n => (j : ℕ) < r)
  rw [Fintype.card_fin, svd_card_lt hr] at h1
  rw [← h1]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => not_lt.symm)

theorem svd_leftNullSpace_eq (A : Mat m n) : leftNullSpace A = nullSpace Aᵀ := by
  ext y
  rw [mem_leftNullSpace_iff, mem_nullSpace_iff, mulVec_transpose]

section IsSVD

variable {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}

theorem IsSVD.span_nullSpace (h : IsSVD A U s V r) :
    Submodule.span ℝ (Set.range fun j : {j : Fin n // r ≤ (j : ℕ)} => V.col j) =
      nullSpace A := by
  have hrn : r ≤ n := h.2.2.1.trans (min_le_right m n)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_nullSpace_iff]
    have := h.mulVec_svdCol j
    rwa [h.2.2.2.2.2.1 j j.2, zero_smul, svdCol_fin] at this
  · rw [finrank_span_eq_card (svd_linIndep_col h.2.1 _), svd_card_ge hrn]
    have := rank_add_finrank_ker A
    rw [← h.rank_eq] at this
    change n - r = Module.finrank ℝ (LinearMap.ker A.mulVecLin)
    omega

theorem IsSVD.span_columnSpace (h : IsSVD A U s V r) :
    Submodule.span ℝ (Set.range fun i : {i : Fin m // (i : ℕ) < r} => U.col i) =
      columnSpace A := by
  have hrm : r ≤ m := h.2.2.1.trans (min_le_left m n)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, (mem_columnSpace_iff A _).1]
    refine ⟨(s i.1)⁻¹ • svdCol V i.1, ?_⟩
    rw [mulVec_smul, h.mulVec_svdCol, smul_smul, inv_mul_cancel₀ (h.2.2.2.2.1 _ i.2).ne',
      one_smul, svdCol_fin]
  · rw [finrank_span_eq_card (svd_linIndep_col h.1 _), svd_card_lt hrm, (four_subspaces A).2.1,
      h.rank_eq]

end IsSVD

 

@[book "thm:svd-rank"]
theorem svd_rank {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) :
    r = A.rank ∧
      Submodule.span ℝ (Set.range fun j : {j : Fin n // (j : ℕ) < r} => V.col j) =
        rowSpace A ∧
      Submodule.span ℝ (Set.range fun j : {j : Fin n // r ≤ (j : ℕ)} => V.col j) =
        nullSpace A ∧
      Submodule.span ℝ (Set.range fun i : {i : Fin m // (i : ℕ) < r} => U.col i) =
        columnSpace A ∧
      Submodule.span ℝ (Set.range fun i : {i : Fin m // r ≤ (i : ℕ)} => U.col i) =
        leftNullSpace A := by
  refine ⟨h.rank_eq, ?_, h.span_nullSpace, h.span_columnSpace, ?_⟩
  · rw [rowSpace_eq]
    exact h.transpose.span_columnSpace
  · rw [svd_leftNullSpace_eq]
    exact h.transpose.span_nullSpace

 

@[book "prop:ellipse"]
theorem ellipse {A : Mat n n} (hA : IsUnit A) :
    ∃ U V : Mat n n, IsOrthogonalMatrix U ∧ IsOrthogonalMatrix V ∧
      (∀ i : Fin n, 0 < svdValue A i ∧ A *ᵥ V.col i = svdValue A i • U.col i) ∧
      (fun x => A *ᵥ x) '' {x | length x = 1} =
        {y | ∑ i : Fin n, (U.col i ⬝ᵥ y) ^ 2 / svdValue A i ^ 2 = 1} := by
  obtain ⟨U, V, h⟩ := svd_exists A
  have hrank : A.rank = n := by rw [rank_of_isUnit A hA, Fintype.card_fin]
  have hpos : ∀ i : Fin n, 0 < svdValue A i :=
    fun i => (svdValue_pos_iff A i).mpr (by rw [hrank]; exact i.2)
  have hU' : Uᵀ * U = 1 := h.1
  have hV' : Vᵀ * V = 1 := h.2.1
  have hcoord : ∀ (v : Vec n) (i : Fin n), U.col i ⬝ᵥ (U *ᵥ v) = v i := fun v i => by
    change (Uᵀ *ᵥ (U *ᵥ v)) i = v i
    rw [mulVec_mulVec, hU', one_mulVec]
  have hAx : ∀ x, A *ᵥ x = U *ᵥ (svdSigma n n (svdValue A) *ᵥ (Vᵀ *ᵥ x)) := fun x => by
    conv_lhs => rw [h.2.2.2.2.2.2]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hS : ∀ (w : Vec n) (i : Fin n),
      (svdSigma n n (svdValue A) *ᵥ w) i = svdValue A i * w i := fun w i => by
    simp [svdSigma_mulVec_apply]
  refine ⟨U, V, h.1, h.2.1, fun i => ⟨hpos i, ?_⟩, ?_⟩
  · have := h.mulVec_svdCol i
    rwa [svdCol_fin, svdCol_fin] at this
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hw : length (Vᵀ *ᵥ x) = 1 := by
      rw [svd_length_orth (svd_orth_transpose h.2.1), hx]
    have ht : ∀ i : Fin n, (U.col i ⬝ᵥ (A *ᵥ x)) ^ 2 / svdValue A i ^ 2 =
        (Vᵀ *ᵥ x) i * (Vᵀ *ᵥ x) i := fun i => by
      rw [hAx x, hcoord, hS, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hpos i).ne'), sq]
    rw [Fintype.sum_congr _ _ ht, ← dotProduct_eq_sum, ← length_sq, hw, one_pow]
  · intro hy
    refine ⟨V *ᵥ (fun i => (U.col i ⬝ᵥ y) / svdValue A i), ?_, ?_⟩
    · rw [svd_length_orth h.2.1]
      refine (pow_left_inj₀ (length_nonneg _) zero_le_one two_ne_zero).mp ?_
      rw [length_sq, dotProduct_eq_sum, one_pow, ← hy]
      exact Fintype.sum_congr _ _ fun i => by ring
    · have hSw : svdSigma n n (svdValue A) *ᵥ (fun i => (U.col i ⬝ᵥ y) / svdValue A i) =
          Uᵀ *ᵥ y := by
        funext i
        rw [hS]
        change svdValue A i * ((U.col i ⬝ᵥ y) / svdValue A i) = U.col i ⬝ᵥ y
        rw [mul_div_assoc']
        exact mul_div_cancel_left₀ _ (hpos i).ne'
      rw [hAx, mulVec_mulVec _ Vᵀ V, hV', one_mulVec, hSw, mulVec_mulVec,
        svd_orth_mul_transpose h.1, one_mulVec]

 

 

@[book "thm:norm-sigma"]
theorem norm_sigma (A : Mat m n) :
    specNorm A = svdValue A 0 ∧
      frobNorm A = √(∑ i ∈ range (min m n), svdValue A i ^ 2) ∧
      (∀ Q : Mat m m, IsOrthogonalMatrix Q →
        specNorm (Q * A) = specNorm A ∧ frobNorm (Q * A) = frobNorm A) ∧
      ∀ Q : Mat n n, IsOrthogonalMatrix Q →
        specNorm (A * Q) = specNorm A ∧ frobNorm (A * Q) = frobNorm A := by
  obtain ⟨U, V, h⟩ := svd_exists A
  refine ⟨?_, ?_, fun Q hQ => ⟨specNorm_orth_mul hQ A, frobNorm_orth_mul hQ A⟩,
    fun Q hQ => ⟨specNorm_mul_orth hQ A, frobNorm_mul_orth hQ A⟩⟩
  · have := h.specNorm_sub_svdTrunc 0
    rwa [svdTrunc, Finset.range_zero, Finset.sum_empty, sub_zero] at this
  · calc frobNorm A = frobNorm (U * svdSigma m n (svdValue A) * Vᵀ) :=
          congrArg frobNorm h.2.2.2.2.2.2
      _ = _ := by
        rw [frobNorm_mul_orth (svd_orth_transpose h.2.1), frobNorm_orth_mul h.1,
          frobNorm_svdSigma]

 
theorem IsSVD.inv_eq {A U V : Mat n n} {s : ℕ → ℝ} (h : IsSVD A U s V n) :
    A⁻¹ = V * svdSigma n n (fun i => (s i)⁻¹) * Uᵀ := by
  obtain ⟨hU, hV, -, -, hpos, -, hA⟩ := h
  apply Matrix.inv_eq_right_inv
  have hV' : Vᵀ * V = 1 := hV
  have hS : svdSigma n n s * svdSigma n n (fun i => (s i)⁻¹) = 1 := by
    rw [svdSigma_mul_svdSigma, ← svdSigma_one]
    exact svdSigma_congr fun i hi _ => by rw [ite_eq_left hi, mul_inv_cancel₀ (hpos i hi).ne']
  rw [hA, svd_mul_mid hV', hS, Matrix.mul_one, svd_orth_mul_transpose hU]

theorem specNorm_inv_eq {A : Mat n n} (hA : IsUnit A) :
    specNorm A⁻¹ = (svdValue A (n - 1))⁻¹ := by
  obtain ⟨U, V, h⟩ := svd_exists A
  rw [rank_of_isUnit A hA, Fintype.card_fin] at h
  have hnn := h.nonneg
  rw [h.inv_eq, specNorm_mul_orth (svd_orth_transpose h.1), specNorm_orth_mul h.2.1]
  apply le_antisymm
  · refine specNorm_svdSigma_le (inv_nonneg.mpr (hnn _)) fun i hi _ => ?_
    rw [abs_of_nonneg (inv_nonneg.mpr (hnn i))]
    exact inv_anti₀ (h.2.2.2.2.1 _ (by omega)) (h.2.2.2.1 (by omega : i ≤ n - 1))
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [h.2.2.2.2.2.1 _ (by omega), _root_.inv_zero]
      exact specNorm_nonneg _
    · have := abs_le_specNorm_svdSigma (m := n) (n := n) (fun i => (svdValue A i)⁻¹) (n - 1)
        (by omega) (by omega)
      rwa [abs_of_nonneg (inv_nonneg.mpr (hnn _))] at this

open Classical in
 

@[book "def:condition-number"]
noncomputable def svdCond (A : Mat n n) : EReal :=
  if IsUnit A then ((specNorm A * specNorm A⁻¹ : ℝ) : EReal) else ⊤

theorem svdCond_eq {A : Mat n n} (hA : IsUnit A) :
    svdCond A = ((svdValue A 0 / svdValue A (n - 1) : ℝ) : EReal) := by
  rw [svdCond, ite_eq_left hA, div_eq_mul_inv, (norm_sigma A).1, specNorm_inv_eq hA]

theorem svdCond_of_not_isUnit {A : Mat n n} (hA : ¬ IsUnit A) : svdCond A = ⊤ := by
  rw [svdCond, ite_eq_right hA]

 

 

@[book "def:pseudoinverse"]
noncomputable def svdPinv (U : Mat m m) (s : ℕ → ℝ) (V : Mat n n) : Mat n m :=
  V * svdSigma n m (fun i => (s i)⁻¹) * Uᵀ

theorem svdPinv_eq_sum {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) :
    svdPinv U s V = ∑ i ∈ range r, (s i)⁻¹ • vecMulVec (svdCol V i) (svdCol U i) := by
  rw [svdPinv, svd_eq_sum, min_comm]
  exact svd_sum_range_of_zero _ h.2.2.1 fun i hi _ => by
    rw [h.2.2.2.2.2.1 i hi, _root_.inv_zero, zero_smul]

theorem svd_rowSpace_dot_nullSpace {A : Mat m n} {p z : Vec n} (hp : p ∈ rowSpace A)
    (hz : z ∈ nullSpace A) : p ⬝ᵥ z = 0 := by
  rw [rowSpace_eq, (mem_columnSpace_iff _ _).1] at hp
  obtain ⟨w, rfl⟩ := hp
  rw [← dot_mulVec_eq, (mem_nullSpace_iff A z).mp hz, dotProduct_zero]

 

@[book "thm:pseudoinverse"]
theorem pseudoinverse {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) (b : Vec m) :
    IsLeastSquares A b (svdPinv U s V *ᵥ b) ∧
      (∀ x, IsLeastSquares A b x → length (svdPinv U s V *ᵥ b) ≤ length x ∧
        (length x = length (svdPinv U s V *ᵥ b) → x = svdPinv U s V *ᵥ b)) ∧
      svdPinv U s V *ᵥ b ∈ rowSpace A ∧
      ∀ x, IsLeastSquares A b x → x ∈ rowSpace A → x = svdPinv U s V *ᵥ b := by
  have hAt : Aᵀ = V * svdSigma n m s * Uᵀ := h.transpose.2.2.2.2.2.2
  obtain ⟨hU, hV, -, -, -, -, hA⟩ := h
  have hU' : Uᵀ * U = 1 := hU
  have hV' : Vᵀ * V = 1 := hV
  have h1 : Aᵀ * A * svdPinv U s V = Aᵀ := by
    rw [svdPinv, hAt, hA, svd_mul_mid hU', svd_mul_mid hV', svdSigma_mul_svdSigma,
      svdSigma_mul_svdSigma]
    congr 2
    apply svdSigma_congr
    intro i hi hi'
    rw [ite_eq_left hi, ite_eq_left hi', mul_self_mul_inv]
  have h2 : Aᵀ * (U * svdSigma m m (fun i => (s i ^ 2)⁻¹) * Uᵀ) = svdPinv U s V := by
    rw [hAt, svdPinv, svd_mul_mid hU', svdSigma_mul_svdSigma]
    congr 2
    apply svdSigma_congr
    intro i _ hi'
    rw [ite_eq_left hi']
    rcases eq_or_ne (s i) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  have hnormal : (Aᵀ * A) *ᵥ (svdPinv U s V *ᵥ b) = Aᵀ *ᵥ b := by
    rw [mulVec_mulVec, h1]
  have hrow : svdPinv U s V *ᵥ b ∈ rowSpace A := by
    rw [rowSpace_eq, (mem_columnSpace_iff _ _).1]
    exact ⟨(U * svdSigma m m (fun i => (s i ^ 2)⁻¹) * Uᵀ) *ᵥ b, by rw [mulVec_mulVec, h2]⟩
  have hsplit : ∀ x, IsLeastSquares A b x → ∃ z ∈ nullSpace A, x = svdPinv U s V *ᵥ b + z :=
    fun x hx => ((leastSquares_solutions A b).2.1 _ hnormal x).mp hx
  refine ⟨(isLeastSquares_iff_normal A b _).mpr hnormal, fun x hx => ?_, hrow,
    fun x hx hxr => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsplit x hx
    have hp := pythagoras (svd_rowSpace_dot_nullSpace hrow hz)
    constructor
    · rw [← pow_le_pow_iff_left₀ (length_nonneg _) (length_nonneg _) two_ne_zero, hp]
      nlinarith [sq_nonneg (length z)]
    · intro heq
      rw [heq] at hp
      have hz2 : length z ^ 2 = 0 := by linarith
      rw [(length_rules z 1).2.mp (pow_eq_zero_iff two_ne_zero |>.mp hz2), add_zero]
  · obtain ⟨z, hz, rfl⟩ := hsplit x hx
    have hzr : z ∈ rowSpace A := by
      have := (rowSpace A).sub_mem hxr hrow
      rwa [add_sub_cancel_left] at this
    rw [dotProduct_self_eq_zero.mp (svd_rowSpace_dot_nullSpace hzr hz), add_zero]

 

 

@[book "lem:weyl-singular"]
theorem weyl_singular (X Y : Mat m n) (i j : ℕ) :
    svdValue (X + Y) (i + j) ≤ svdValue X i + svdValue Y j := by
  obtain ⟨U, V, hX⟩ := svd_exists X
  obtain ⟨U', V', hY⟩ := svd_exists Y
  obtain ⟨U'', V'', hXY⟩ := svd_exists (X + Y)
  have hB : (svdTrunc U (svdValue X) V i + svdTrunc U' (svdValue Y) V' j).rank ≤ i + j :=
    (matrix_rank_add_le _ _).trans (add_le_add (hX.rank_svdTrunc_le i) (hY.rank_svdTrunc_le j))
  calc svdValue (X + Y) (i + j)
      ≤ specNorm (X + Y - (svdTrunc U (svdValue X) V i + svdTrunc U' (svdValue Y) V' j)) :=
        hXY.le_specNorm_sub hB
    _ = specNorm ((X - svdTrunc U (svdValue X) V i) + (Y - svdTrunc U' (svdValue Y) V' j)) := by
        congr 1
        abel
    _ ≤ svdValue X i + svdValue Y j := by
        refine (specNorm_add_le _ _).trans ?_
        rw [hX.specNorm_sub_svdTrunc, hY.specNorm_sub_svdTrunc]

 

@[book "thm:eckart-young"]
theorem eckart_young {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) {k : ℕ} (hk : k < r) (B : Mat m n) (hB : B.rank ≤ k) :
    specNorm (A - svdTrunc U s V k) = s k ∧ s k ≤ specNorm (A - B) ∧
      frobNorm (A - svdTrunc U s V k) = √(∑ i ∈ Ico k r, s i ^ 2) ∧
      √(∑ i ∈ Ico k r, s i ^ 2) ≤ frobNorm (A - B) := by
  have hrmin := h.2.2.1
  have hIco : ∑ i ∈ range (min m n), (if i < k then 0 else s i) ^ 2 =
      ∑ i ∈ Ico k r, s i ^ 2 := by
    rw [svd_sum_range_of_zero _ hrmin, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk.le]
    · rw [Finset.sum_eq_zero fun i hi => by
        rw [ite_eq_left (Finset.mem_Ico.mp hi).2]; ring, zero_add]
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)]
    · intro i hi _
      rw [ite_eq_right (by omega), h.2.2.2.2.2.1 i hi]
      ring
  refine ⟨h.specNorm_sub_svdTrunc k, h.le_specNorm_sub hB, ?_, ?_⟩
  · rw [h.sub_svdTrunc, frobNorm_mul_orth (svd_orth_transpose h.2.1), frobNorm_orth_mul h.1,
      frobNorm_svdSigma, hIco]
  · have hweyl : ∀ i, s (i + k) ≤ svdValue (A - B) i := fun i => by
      have hw := weyl_singular (A - B) B i k
      rwa [sub_add_cancel, h.svdValue_eq, (svdValue_eq_zero_iff B k).mpr hB, add_zero] at hw
    rw [(norm_sigma (A - B)).2.1]
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ i ∈ range (r - k), s (k + i) ^ 2
        ≤ ∑ i ∈ range (r - k), svdValue (A - B) i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [add_comm]
          exact pow_le_pow_left₀ (h.nonneg _) (hweyl i) 2
      _ ≤ ∑ i ∈ range (min m n), svdValue (A - B) i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => sq_nonneg _

end Math3.A1
```
-/

/-!
## A1 Chapter 14: Data and principal component analysis

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A1/Ch14DataPca.lean) · 13 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 14 of the volume A1. A data matrix with `N`
samples and `d` features is `X : Mat N d`, and its row `X i : Vec d` is the sample `x_i`.

* `dataMean X` is the mean of the rows, and `dataCentred X` is the centred data `X - 1 mᵀ`. Its
  rows add up to `0`, and it is the product `(I - (1/N) 1 1ᵀ) X` with the centring matrix.
* `sampleCov X` is the sample covariance matrix `X_cᵀ X_c / (N - 1)`. It is positive
  semidefinite, `wᵀ S w` is the variance of the data along `w`, and its trace is the total
  variance.
* `IsPrincipalDirections X w l` says that `w 0, ..., w (d-1)` are orthonormal eigenvectors of `S`
  with the decreasing eigenvalues `l`. They always exist. The variance along a unit vector is
  largest along the principal directions. `pcaScores X w` is the matrix of the scores, and
  `pcaShare` and `pcaShareFirst` are the shares of the total variance.
* The SVD of the centred data gives the principal directions, the variances `σ_k² / (N - 1)` and
  the scores `U Σ`. Chapter 13 is not imported: the SVD is the hypothesis
  `X_c = U * pcaSigma N σ * Wᵀ` with orthogonal `U` and `W`.
* `pcaSpan w k`, the span of the first `k` principal directions, is the subspace of dimension `k`
  nearest to the centred points, with the distance `Metric.infDist` of
  `EuclideanSpace ℝ (Fin d)`. The proof uses the inequality of Ky Fan in place of the theorem of
  Eckart and Young. The best affine subspace with a given direction passes through the mean.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Math3.A1.Ch10Orthogonality
import Math3.A1.Ch11LeastSquares
import Math3.A1.Ch12Symmetric

 

open Matrix Finset
open scoped Pointwise

namespace Math3.A1

section DataPca

variable {N d : ℕ}

 

 
@[book "def:centred-data"]
noncomputable def dataMean (X : Mat N d) : Vec d :=
  fun j => (N : ℝ)⁻¹ * ∑ i, X i j

 
theorem dataMean_apply (X : Mat N d) (j : Fin d) : dataMean X j = mean (X.col j) := by
  rw [dataMean, mean, div_eq_inv_mul]
  rfl

 

@[book "def:centred-data"]
noncomputable def dataCentred (X : Mat N d) : Mat N d :=
  X - vecMulVec 1 (dataMean X)

theorem dataCentred_apply (X : Mat N d) (i : Fin N) (j : Fin d) :
    dataCentred X i j = X i j - dataMean X j := by
  simp [dataCentred]

 
theorem dataCentred_row (X : Mat N d) (i : Fin N) : dataCentred X i = X i - dataMean X := by
  ext j
  simp [dataCentred_apply]

 
theorem sum_dataCentred (X : Mat N d) (j : Fin d) : ∑ i, dataCentred X i j = 0 := by
  simp only [dataCentred_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dataMean]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul, sub_self]

 
theorem sum_sub_dataMean (X : Mat N d) : ∑ i, (X i - dataMean X) = 0 := by
  funext j
  simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, dataCentred_apply] using
    sum_dataCentred X j

 
theorem dataCentred_eq_mul (X : Mat N d) :
    dataCentred X = (1 - (N : ℝ)⁻¹ • vecMulVec (1 : Vec N) (1 : Vec N) : Mat N N) * X := by
  ext i j
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    dataCentred_apply, Matrix.mul_apply, dataMean, smul_eq_mul]
  simp [vecMulVec_apply]

 
theorem dataCentred_dataCentred (X : Mat N d) : dataCentred (dataCentred X) = dataCentred X := by
  have h : dataMean (dataCentred X) = 0 := by
    funext j
    rw [dataMean, sum_dataCentred, mul_zero, Pi.zero_apply]
  rw [dataCentred, h]
  simp

 

 

@[book "def:sample-covariance"]
noncomputable def sampleCov (X : Mat N d) : Mat d d :=
  ((N : ℝ) - 1)⁻¹ • ((dataCentred X)ᵀ * dataCentred X)

 
theorem sampleCov_apply (X : Mat N d) (j k : Fin d) :
    sampleCov X j k =
      (∑ i, (X i j - dataMean X j) * (X i k - dataMean X k)) / ((N : ℝ) - 1) := by
  simp [sampleCov, Matrix.mul_apply, dataCentred_apply, div_eq_inv_mul]

 
theorem dataVar_eq_dot_sampleCov (X : Mat N d) (w : Vec d) :
    (dataCentred X *ᵥ w) ⬝ᵥ (dataCentred X *ᵥ w) / ((N : ℝ) - 1) =
      w ⬝ᵥ (sampleCov X *ᵥ w) := by
  rw [sampleCov, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_mulVec w (dataCentred X)ᵀ, vecMul_transpose, div_eq_inv_mul]

 
theorem sampleCov_isSymm (X : Mat N d) : (sampleCov X).IsSymm :=
  (isSymm_transpose_mul_self _).smul _

 

@[book "thm:covariance-psd"]
theorem covariance_psd (X : Mat N d) (hN : 2 ≤ N) :
    IsPosSemidef (sampleCov X) ∧
      (IsPosDef (sampleCov X) ↔ LinIndep ℝ (dataCentred X).col) ∧
      (LinIndep ℝ (dataCentred X).col → d + 1 ≤ N) := by
  have hN' : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hval : ∀ w, w ⬝ᵥ (sampleCov X *ᵥ w) =
      (dataCentred X *ᵥ w) ⬝ᵥ (dataCentred X *ᵥ w) / ((N : ℝ) - 1) :=
    fun w => (dataVar_eq_dot_sampleCov X w).symm
  refine ⟨⟨sampleCov_isSymm X, fun w => by
    rw [hval]; exact div_nonneg (dot_self_nonneg _) hN'.le⟩, ?_, ?_⟩
  · rw [(independence_test _).1]
    constructor
    · rintro ⟨-, h⟩
      rw [eq_bot_iff]
      intro w hw
      rw [mem_nullSpace_iff] at hw
      rw [Submodule.mem_bot]
      by_contra hw0
      have := h w hw0
      rw [hval, hw, dotProduct_zero, zero_div] at this
      exact lt_irrefl _ this
    · intro h
      refine ⟨sampleCov_isSymm X, fun w hw => ?_⟩
      rw [hval]
      have hXw : dataCentred X *ᵥ w ≠ 0 := fun h0 => hw (by
        have : w ∈ nullSpace (dataCentred X) := (mem_nullSpace_iff _ _).mpr h0
        rw [h] at this
        exact this)
      exact div_pos (lt_of_le_of_ne (dot_self_nonneg _)
        (fun h0 => hXw (dotProduct_self_eq_zero.mp h0.symm))) hN'
  · intro h
    let f : Vec N →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ i, v i
        map_add' := fun u v => Finset.sum_add_distrib
        map_smul' := fun c v => by simp [Finset.mul_sum] }
    have hcol : ∀ j, (dataCentred X).col j ∈ LinearMap.ker f := fun j =>
      sum_dataCentred X j
    have hli : LinearIndependent ℝ
        (fun j => (⟨(dataCentred X).col j, hcol j⟩ : LinearMap.ker f)) :=
      LinearIndependent.of_comp (LinearMap.ker f).subtype ((linIndep_iff _).mp h)
    have h1 := hli.fintype_card_le_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    have h3 : 0 < Module.finrank ℝ (LinearMap.range f) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨1, Pi.single ⟨0, by omega⟩ 1, by simp [f]⟩,
        fun h0 => one_ne_zero (congrArg Subtype.val h0)⟩
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1 h2
    omega

 

 
def pcaMatrix (w : Fin d → Vec d) : Mat d d :=
  Matrix.of fun i k => w k i

theorem pcaMatrix_col (w : Fin d → Vec d) (k : Fin d) : (pcaMatrix w).col k = w k :=
  rfl

theorem pcaMatrix_col_eq (W : Mat d d) : pcaMatrix W.col = W :=
  rfl

 

theorem pca_isSpectralDecomp {A : Mat d d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (hA : ∀ k, A *ᵥ w k = l k • w k) :
    IsSpectralDecomp A (pcaMatrix w) l :=
  isSpectralDecomp_of_eigen hw hA

 
theorem pca_quad_eq {A : Mat d d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (hA : ∀ k, A *ᵥ w k = l k • w k)
    (v : Vec d) : v ⬝ᵥ (A *ᵥ v) = ∑ j, l j * (w j ⬝ᵥ v) ^ 2 := by
  have h := principal_axes (pca_isSpectralDecomp hw hA) v
  rw [← (quadForm_eq A v).1, h.2]
  simp only [h.1, pcaMatrix_col]

 
theorem pca_sum_sq {w : Fin d → Vec d} (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (v : Vec d) : ∑ j, (w j ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := by
  have := pca_quad_eq (A := 1) (l := fun _ => 1) hw (fun k => by simp) v
  simpa using this.symm

 

@[book "thm:pca-variance"]
theorem pca_variance {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hS : ∀ k, sampleCov X *ᵥ w k = l k • w k) (hl : Antitone l) :
    (∀ v : Vec d, (dataCentred X *ᵥ v) ⬝ᵥ (dataCentred X *ᵥ v) / ((N : ℝ) - 1) =
      v ⬝ᵥ (sampleCov X *ᵥ v)) ∧
    ∀ k : Fin d, (∀ v : Vec d, v ⬝ᵥ v = 1 → (∀ j < k, w j ⬝ᵥ v = 0) →
      v ⬝ᵥ (sampleCov X *ᵥ v) ≤ l k) ∧ w k ⬝ᵥ (sampleCov X *ᵥ w k) = l k := by
  refine ⟨dataVar_eq_dot_sampleCov X, fun k => ⟨fun v hv hperp => ?_, ?_⟩⟩
  · calc v ⬝ᵥ (sampleCov X *ᵥ v) = ∑ j, l j * (w j ⬝ᵥ v) ^ 2 := pca_quad_eq hw hS v
      _ ≤ ∑ j, l k * (w j ⬝ᵥ v) ^ 2 := Finset.sum_le_sum fun j _ => by
          rcases lt_or_ge j k with hjk | hjk
          · rw [hperp j hjk]
            simp
          · exact mul_le_mul_of_nonneg_right (hl hjk) (sq_nonneg _)
      _ = l k := by rw [← Finset.mul_sum, pca_sum_sq hw, hv, mul_one]
  · rw [hS, dotProduct_smul, hw, ite_eq_left rfl, smul_eq_mul, mul_one]

 

@[book "def:principal-direction"]
def IsPrincipalDirections (X : Mat N d) (w : Fin d → Vec d) (l : Fin d → ℝ) : Prop :=
  Antitone l ∧ (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
    ∀ k, sampleCov X *ᵥ w k = l k • w k

 

theorem isPrincipalDirections_iff (X : Mat N d) (w : Fin d → Vec d) (l : Fin d → ℝ) :
    IsPrincipalDirections X w l ↔
      Antitone l ∧ IsSpectralDecomp (sampleCov X) (pcaMatrix w) l :=
  ⟨fun h => ⟨h.1, pca_isSpectralDecomp h.2.1 h.2.2⟩,
    fun h => ⟨h.1, h.2.eigen.2, h.2.eigen.1⟩⟩

 
theorem exists_isPrincipalDirections (X : Mat N d) : ∃ w l, IsPrincipalDirections X w l := by
  have hS : (sampleCov X).IsHermitian := isHermitian_of_isSymm (sampleCov_isSymm X)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  refine ⟨fun k => (hT.eigenvectorBasis hn k).ofLp, hT.eigenvalues hn,
    hT.eigenvalues_antitone hn, fun i j => ?_, fun k => ?_⟩
  · rw [← inner_eq_dotProduct]
    exact orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal i j
  · exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn k)

 

@[book "def:principal-score"]
noncomputable def pcaScores (X : Mat N d) (w : Fin d → Vec d) : Mat N d :=
  dataCentred X * pcaMatrix w

 
theorem pcaScores_apply (X : Mat N d) (w : Fin d → Vec d) (i : Fin N) (k : Fin d) :
    pcaScores X w i k = (X i - dataMean X) ⬝ᵥ w k := by
  simp [pcaScores, Matrix.mul_apply, dotProduct, pcaMatrix, dataCentred_apply]

 
theorem pcaScores_col (X : Mat N d) (w : Fin d → Vec d) (k : Fin d) :
    (pcaScores X w).col k = dataCentred X *ᵥ w k := by
  ext i
  simp [pcaScores, Matrix.mul_apply, mulVec, dotProduct, pcaMatrix]

 
theorem pca_trace_eq_sum {A Q : Mat d d} {l : Fin d → ℝ} (h : IsSpectralDecomp A Q l) :
    trace A = ∑ k, l k := by
  obtain ⟨hQ, rfl⟩ := h
  rw [trace_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.one_mul,
    trace_diagonal]

 

theorem pcaScores_cov {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) :
    ((N : ℝ) - 1)⁻¹ • ((pcaScores X w)ᵀ * pcaScores X w) = diagonal l := by
  obtain ⟨hQ, hS⟩ := pca_isSpectralDecomp h.2.1 h.2.2
  have hQ' : (pcaMatrix w)ᵀ * pcaMatrix w = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  calc _ = (pcaMatrix w)ᵀ * sampleCov X * pcaMatrix w := by
        simp only [pcaScores, sampleCov, transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
    _ = diagonal l := by
        rw [hS]
        simp only [Matrix.mul_assoc]
        rw [hQ', Matrix.mul_one, ← Matrix.mul_assoc, hQ', Matrix.one_mul]

 
theorem trace_sampleCov (X : Mat N d) :
    trace (sampleCov X) =
      (∑ i, dataCentred X i ⬝ᵥ dataCentred X i) / ((N : ℝ) - 1) := by
  rw [sampleCov, trace_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct]
  exact Finset.sum_comm

 
theorem trace_sampleCov_eq_sum {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) : trace (sampleCov X) = ∑ k, l k :=
  pca_trace_eq_sum (pca_isSpectralDecomp h.2.1 h.2.2)

 

@[book "def:explained-variance"]
noncomputable def pcaShare (l : Fin d → ℝ) (k : Fin d) : ℝ :=
  l k / ∑ j, l j

 

@[book "def:explained-variance"]
noncomputable def pcaShareFirst (l : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∑ j : Fin d with j.val < k, l j) / ∑ j, l j

 

theorem pcaShareFirst_eq {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) (k : ℕ) :
    pcaShareFirst l k = (∑ j : Fin d with j.val < k, l j) / trace (sampleCov X) := by
  rw [pcaShareFirst, trace_sampleCov_eq_sum h]

 

 
def pcaSigma (N : ℕ) (σ : Fin d → ℝ) : Mat N d :=
  Matrix.of fun i k => if (i : ℕ) = k then σ k else 0

 
theorem pcaSigma_transpose_mul (σ : Fin d → ℝ) (hσ : ∀ k : Fin d, N ≤ (k : ℕ) → σ k = 0) :
    (pcaSigma N σ)ᵀ * pcaSigma N σ = diagonal fun k => σ k ^ 2 := by
  ext j k
  simp only [Matrix.mul_apply, transpose_apply, pcaSigma, of_apply, diagonal_apply]
  rcases lt_or_ge (j : ℕ) N with hj | hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · by_cases hjk : j = k
      · subst hjk
        simp [sq]
      · simp [hjk, Fin.val_ne_of_ne hjk]
    · intro i _ hi
      have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right (by have := i.isLt; omega), zero_mul]]
    split_ifs with hjk
    · simp [hσ j hj]
    · rfl

 

@[book "thm:pca-svd"]
theorem pca_svd {X : Mat N d} (hN : 2 ≤ N) {U : Mat N N} {W : Mat d d} {σ : Fin d → ℝ}
    (hU : U ∈ orthogonalGroup (Fin N) ℝ) (hW : W ∈ orthogonalGroup (Fin d) ℝ)
    (hσ : Antitone σ) (hσ0 : ∀ k, 0 ≤ σ k) (hσN : ∀ k : Fin d, N ≤ (k : ℕ) → σ k = 0)
    (hX : dataCentred X = U * pcaSigma N σ * Wᵀ) :
    IsPrincipalDirections X W.col (fun k => σ k ^ 2 / ((N : ℝ) - 1)) ∧
      (∀ k, (dataCentred X *ᵥ W.col k) ⬝ᵥ (dataCentred X *ᵥ W.col k) / ((N : ℝ) - 1) =
        σ k ^ 2 / ((N : ℝ) - 1)) ∧
      pcaScores X W.col = U * pcaSigma N σ ∧
      ∀ (k : Fin d) (hk : (k : ℕ) < N), (pcaScores X W.col).col k = σ k • U.col ⟨k, hk⟩ := by
  have hU' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  have hW' : Wᵀ * W = 1 := (mem_orthogonalGroup_iff' _ _).mp hW
  have hN' : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hS : IsSpectralDecomp (sampleCov X) W (fun k => σ k ^ 2 / ((N : ℝ) - 1)) := by
    refine ⟨hW, ?_⟩
    have hD : diagonal (fun k => σ k ^ 2 / ((N : ℝ) - 1)) =
        ((N : ℝ) - 1)⁻¹ • ((pcaSigma N σ)ᵀ * pcaSigma N σ) := by
      rw [pcaSigma_transpose_mul σ hσN]
      ext j k
      simp [diagonal_apply, div_eq_inv_mul]
    rw [hD, sampleCov, hX]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU', Matrix.one_mul]
  have hZ : pcaScores X W.col = U * pcaSigma N σ := by
    rw [pcaScores, pcaMatrix_col_eq, hX, Matrix.mul_assoc, hW', Matrix.mul_one]
  have hl : Antitone fun k => σ k ^ 2 / ((N : ℝ) - 1) := fun i j hij =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hσ0 j) (hσ hij) 2) hN'.le
  have heig := hS.eigen
  refine ⟨⟨hl, heig.2, heig.1⟩, fun k => ?_, hZ, fun k hk => ?_⟩
  · rw [dataVar_eq_dot_sampleCov, heig.1, dotProduct_smul, heig.2, ite_eq_left rfl, smul_eq_mul,
      mul_one]
  · rw [hZ]
    ext i
    simp only [col_apply, Matrix.mul_apply, pcaSigma, of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [mul_comm]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (Fin.ext h)), mul_zero]
    · simp

 

 

noncomputable def pcaSpan (w : Fin d → Vec d) (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin d // (i : ℕ) < k} => toEuclidean (w i))

 

theorem pca_infDist_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → Vec d}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hV : Submodule.span ℝ (Set.range fun j => toEuclidean (q j)) = V) (y : Vec d) :
    Metric.infDist (toEuclidean y) V ^ 2 = y ⬝ᵥ y - ∑ j, (q j ⬝ᵥ y) ^ 2 := by
  subst hV
  set K := Submodule.span ℝ (Set.range fun j => toEuclidean (q j))
  set p : EuclideanSpace ℝ (Fin d) := ∑ j, (q j ⬝ᵥ y) • toEuclidean (q j) with hp
  have hpK : p ∈ K :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : toEuclidean y - p ∈ Kᗮ := by
    rw [mem_orthogonal_span_range_iff]
    intro j
    rw [inner_sub_left, hp, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, inner_toEuclidean, inner_toEuclidean, hq, ite_eq_left rfl, mul_one,
        dotProduct_comm, sub_self]
    · intro i _ hij
      rw [real_inner_smul_left, inner_toEuclidean, hq, ite_eq_right hij, mul_zero]
    · simp
  have hproj : K.starProjection (toEuclidean y) = p :=
    ((isOrthProjection_iff K _ _).mp ⟨hpK, horth⟩).symm
  have h0 : inner ℝ p (toEuclidean y - p) = 0 := Submodule.inner_right_of_mem_orthogonal hpK horth
  rw [← K.dist_starProjection_eq_infDist, hproj, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left, h0, sub_zero, inner_sub_right, inner_toEuclidean, hp, inner_sum]
  simp only [real_inner_smul_right, inner_toEuclidean]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_comm y (q j), sq]

 

theorem pca_sum_mul_le {l c : Fin d → ℝ} {k : ℕ} (hk : k ≤ d) (hl : Antitone l)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : ∑ i, c i = k) :
    ∑ i, l i * c i ≤ ∑ i : Fin d with i.val < k, l i := by
  set e : Fin d → ℝ := fun i => if (i : ℕ) < k then 1 else 0 with he_def
  have he : ∑ i, e i = k := by
    simp [e, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hk]
  have hrhs : ∑ i : Fin d with i.val < k, l i = ∑ i, l i * e i := by
    simp [e, Finset.sum_filter, mul_ite]
  rw [hrhs]
  obtain ⟨t, ht⟩ : ∃ t, ∀ i, t * (e i - c i) ≤ l i * (e i - c i) := by
    rcases lt_or_ge k d with hkd | hkd
    · refine ⟨l ⟨k, hkd⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < k
      · simp only [e, ite_eq_left hi]
        exact mul_le_mul_of_nonneg_right (hl (Fin.le_iff_val_le_val.mpr (le_of_lt hi)))
          (by linarith [hc1 i])
      · simp only [e, ite_eq_right hi, zero_sub]
        exact mul_le_mul_of_nonpos_right (hl (Fin.le_iff_val_le_val.mpr (not_lt.mp hi)))
          (by linarith [hc0 i])
    · have hsum : ∑ i, (e i - c i) = 0 := by rw [Finset.sum_sub_distrib, he, hc, sub_self]
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ e i - c i := fun i _ => by
        simp only [e, ite_eq_left (show (i : ℕ) < k by have := i.isLt; omega)]
        linarith [hc1 i]
      refine ⟨0, fun i => ?_⟩
      rw [(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)]
      simp
  have key : ∑ i, t * (e i - c i) ≤ ∑ i, l i * (e i - c i) := Finset.sum_le_sum fun i _ => ht i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, he, hc, sub_self, mul_zero] at key
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  linarith

 

theorem pca_kyFan {A : Mat d d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (hA : ∀ k, A *ᵥ w k = l k • w k)
    (hl : Antitone l) {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → Vec d}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (hk : Fintype.card ι ≤ d) :
    ∑ j, q j ⬝ᵥ (A *ᵥ q j) ≤ ∑ i : Fin d with i.val < Fintype.card ι, l i := by
  have h1 : ∑ j, q j ⬝ᵥ (A *ᵥ q j) = ∑ i, l i * ∑ j, (w i ⬝ᵥ q j) ^ 2 := by
    simp only [pca_quad_eq hw hA, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1]
  refine pca_sum_mul_le hk hl (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (fun i => ?_) ?_
  · have hon : Orthonormal ℝ fun j => toEuclidean (q j) :=
      orthonormal_iff_ite.mpr fun i j => by rw [inner_toEuclidean, hq]
    have := hon.sum_inner_products_le (toEuclidean (w i)) (s := Finset.univ)
    simp only [inner_toEuclidean, Real.norm_eq_abs, sq_abs] at this
    rw [← length_eq_norm, length_sq, hw, ite_eq_left rfl] at this
    simpa [dotProduct_comm] using this
  · rw [Finset.sum_comm]
    simp only [pca_sum_sq hw, hq]
    simp

 

theorem pca_sum_infDist_sq {X : Mat N d} (hN : 2 ≤ N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Vec d} (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hV : Submodule.span ℝ (Set.range fun j => toEuclidean (q j)) = V) :
    ∑ i, Metric.infDist (toEuclidean (dataCentred X i)) V ^ 2 =
      ((N : ℝ) - 1) * (trace (sampleCov X) - ∑ j, q j ⬝ᵥ (sampleCov X *ᵥ q j)) := by
  have hN' : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [pca_infDist_sq hq hV, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (q j ⬝ᵥ dataCentred X i) ^ 2), trace_sampleCov, mul_sub,
    mul_div_cancel₀ _ hN', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dataVar_eq_dot_sampleCov, mul_div_cancel₀ _ hN']
  simp only [dotProduct, mulVec, sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_comm (q j _)]

 

@[book "thm:best-subspace"]
theorem best_subspace {X : Mat N d} (hN : 2 ≤ N) {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) {k : ℕ} (hk : k ≤ d) :
    Module.finrank ℝ (pcaSpan w k) = k ∧
      ∑ i, Metric.infDist (toEuclidean (dataCentred X i)) (pcaSpan w k) ^ 2 =
        ((N : ℝ) - 1) * ∑ j : Fin d with k ≤ j.val, l j ∧
      ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ V = k →
        ((N : ℝ) - 1) * ∑ j : Fin d with k ≤ j.val, l j ≤
          ∑ i, Metric.infDist (toEuclidean (dataCentred X i)) V ^ 2 := by
  have htr := trace_sampleCov_eq_sum h
  obtain ⟨hl, hw, hS⟩ := h
  have hN' : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsplit :
      ∑ j, l j - ∑ j : Fin d with j.val < k, l j = ∑ j : Fin d with k ≤ j.val, l j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => (j : ℕ) < k)]
    simp [not_lt]
  let q : {i : Fin d // (i : ℕ) < k} → Vec d := fun i => w i
  have hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0 := fun i j => by
    simp only [q, hw, Subtype.ext_iff]
  have hcard : Fintype.card {i : Fin d // (i : ℕ) < k} = k := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hk]
  refine ⟨?_, ?_, fun V hV => ?_⟩
  · rw [pcaSpan, finrank_span_eq_card, hcard]
    exact (orthonormal_iff_ite.mpr fun i j => by
      rw [inner_toEuclidean]; exact hq i j).linearIndependent
  · rw [pca_sum_infDist_sq (X := X) hN hq (V := pcaSpan w k) rfl, htr, ← hsplit]
    congr 2
    have : ∀ j, q j ⬝ᵥ (sampleCov X *ᵥ q j) = l j := fun j => by
      change w j ⬝ᵥ (sampleCov X *ᵥ w j) = l j
      rw [hS, dotProduct_smul, hw, ite_eq_left rfl, smul_eq_mul, mul_one]
    simp only [this]
    exact (Finset.sum_subtype _ (fun j => by simp) l).symm
  · let b := stdOrthonormalBasis ℝ V
    let q' : Fin (Module.finrank ℝ V) → Vec d := fun j => ((b j : V) : EuclideanSpace ℝ (Fin d))
    have hq' : ∀ i j, q' i ⬝ᵥ q' j = if i = j then 1 else 0 := fun i j => by
      rw [← inner_eq_dotProduct]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    have hspan : Submodule.span ℝ (Set.range fun j => toEuclidean (q' j)) = V := by
      have : (fun j => toEuclidean (q' j)) = V.subtype ∘ b := rfl
      rw [this, Set.range_comp, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    have hkf := pca_kyFan hw hS hl hq' (by rw [Fintype.card_fin, hV]; exact hk)
    have hfilter : ∑ i : Fin d with i.val < Module.finrank ℝ V, l i =
        ∑ i : Fin d with i.val < k, l i := by
      rw [hV]
    rw [Fintype.card_fin, hfilter] at hkf
    rw [pca_sum_infDist_sq hN hq' hspan, htr, ← hsplit]
    exact mul_le_mul_of_nonneg_left (by linarith) hN'

 

@[book "prop:pca-through-mean"]
theorem pca_through_mean (X : Mat N d) (hN : 0 < N) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    ∑ i, Metric.infDist (toEuclidean (X i)) (toEuclidean (dataMean X) +ᵥ (V : Set _)) ^ 2 ≤
        ∑ i, Metric.infDist (toEuclidean (X i)) (c +ᵥ (V : Set _)) ^ 2 ∧
      (∑ i, Metric.infDist (toEuclidean (X i)) (c +ᵥ (V : Set _)) ^ 2 =
          ∑ i, Metric.infDist (toEuclidean (X i)) (toEuclidean (dataMean X) +ᵥ (V : Set _)) ^ 2 ↔
        toEuclidean (dataMean X) ∈ c +ᵥ (V : Set (EuclideanSpace ℝ (Fin d)))) := by
  set m := toEuclidean (dataMean X)
  let R := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - V.starProjection
  have hR : ∀ z, R z = z - V.starProjection z := fun z => rfl
  have hdist : ∀ a y, Metric.infDist y (a +ᵥ (V : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖R (y - a)‖ := by
    intro a y
    have h := Metric.infDist_image (x := y - a) (t := (V : Set (EuclideanSpace ℝ (Fin d))))
      (isometry_vadd (EuclideanSpace ℝ (Fin d)) a)
    rw [Set.image_vadd, vadd_eq_add, add_sub_cancel] at h
    rw [h, ← V.dist_starProjection_eq_infDist, dist_eq_norm, hR]
  have hsum : ∑ i, (toEuclidean (X i) - m) = 0 := by
    have := congrArg toEuclidean (sum_sub_dataMean X)
    simpa [m, toEuclidean, WithLp.toLp_sum] using this
  have hsumR : ∑ i, R (toEuclidean (X i) - m) = 0 := by
    rw [← map_sum, hsum, map_zero]
  have key : ∑ i, Metric.infDist (toEuclidean (X i)) (c +ᵥ (V : Set _)) ^ 2 =
      ∑ i, Metric.infDist (toEuclidean (X i)) (m +ᵥ (V : Set _)) ^ 2 + N * ‖R (m - c)‖ ^ 2 := by
    simp only [hdist]
    have hsplit : ∀ i, R (toEuclidean (X i) - c) = R (toEuclidean (X i) - m) + R (m - c) :=
      fun i => by rw [← map_add, sub_add_sub_cancel]
    simp only [hsplit, norm_add_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsumR,
      inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine ⟨by rw [key]; exact le_add_of_nonneg_right (by positivity), ?_⟩
  rw [key, add_eq_left, mul_eq_zero, or_iff_right hN', pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    hR, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff, Set.mem_vadd_set]
  constructor
  · intro h
    exact ⟨m - c, h, by simp [vadd_eq_add]⟩
  · rintro ⟨y, hy, hyc⟩
    rw [← hyc, vadd_eq_add, add_sub_cancel_left]
    exact hy

end DataPca

end Math3.A1
```
-/
