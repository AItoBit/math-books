---
title: 'Linear algebra through checked problems'
author: 'AItoBit Mathematics Series'
lang: en-US
---


# Linear algebra through checked problems

A selective English study companion to the subjects of Duc-Tam
Nguyen, Math 3.0, Volume A1, Linear Algebra, version 0.1.93 (2026).
The original and this adaptation are licensed CC BY-NC-SA 4.0.
The exposition and problems here are newly written.

This companion supplements the repository's existing linear algebra
course. It does not yet formalize all the statements and exercises
of the source volume. Each result below is checked in Lean 4.36.0
with the repository's pinned Mathlib.


## 1. Vectors

A vector can be added to another vector or scaled by a scalar.
Coordinates are functions on an index set, so equality is checked
one coordinate at a time. The distributive law explains why a
linear combination can be assembled coordinatewise.


~~~lean
theorem coordinateDistribute {K ι : Type*} [Field K]
    (a : K) (x y : ι → K) (i : ι) :
    (a • (x + y)) i = a * x i + a * y i := by
  change a * (x i + y i) = _
  exact mul_add _ _ _
~~~


Exercise. Two vectors with the same coordinates are equal.
The proof uses function extensionality.


~~~lean
theorem exerciseCoordinates {K ι : Type*} (x y : ι → K)
    (h : ∀ i, x i = y i) : x = y := by
  exact funext h
~~~


## 2. Systems of equations

The solution set of a homogeneous linear system is the kernel
of its linear map. If two vectors solve the same inhomogeneous
system, their difference lies in the kernel. Conversely, adding
a kernel vector to one solution gives another solution.


~~~lean
variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

theorem differenceOfSolutions (A : V →ₗ[K] W) {x y : V}
    (h : A x = A y) : x - y ∈ A.ker := by
  apply LinearMap.mem_ker.mpr
  rw [map_sub, h, sub_self]
~~~


Exercise. Starting from a solution, add a vector in the kernel.


~~~lean
theorem exerciseTranslateSolution (A : V →ₗ[K] W) {x z : V}
    (hz : z ∈ A.ker) : A (x + z) = A x := by
  rw [map_add, LinearMap.mem_ker.mp hz, add_zero]
~~~


## 3. Matrices

Matrix multiplication represents composition of maps on coordinate
vectors. The inner index must agree with the number of coordinates
of the intermediate vector. This is the reason for the usual
rule for the dimensions of a product.


~~~lean
theorem matrixComposition {K m n p : Type*} [Field K]
    [Fintype n] [Fintype p] (A : Matrix m n K)
    (B : Matrix n p K) (x : p → K) :
    A.mulVec (B.mulVec x) = (A * B).mulVec x := by
  exact Matrix.mulVec_mulVec x A B
~~~


Exercise. Matrix application distributes over vector addition.


~~~lean
theorem exerciseMatrixAdd {K m n : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) (x y : n → K) :
    A.mulVec (x + y) = A.mulVec x + A.mulVec y := by
  exact Matrix.mulVec_add A x y
~~~


## 4. Subspaces

A subspace is closed under addition and scalar multiplication.
The span of one vector consists of its scalar multiples. In
particular, a nonzero vector generates a line through the origin.


~~~lean
theorem spanWitness (x y : V) :
    x ∈ K ∙ y ↔ ∃ a : K, a • y = x := by
  exact Submodule.mem_span_singleton
~~~


Exercise. The image of a multiple is a multiple of the image.


~~~lean
theorem exerciseScale (A : V →ₗ[K] W) (a : K) (x : V) :
    A (a • x) = a • A x := by
  exact A.map_smul a x
~~~


## 5. Independence and dimension

An independent family has unique coordinates in its span.
Independence implies that two equal members have equal indices.
The rank-nullity identity measures how much dimension is lost
when a linear map collapses vectors into its kernel.


~~~lean
theorem independentIndices {ι : Type*} {v : ι → V}
    (h : LinearIndependent K v) : Function.Injective v := by
  exact h.injective
~~~


Exercise. Verify rank-nullity in a finite-dimensional domain.


~~~lean
theorem exerciseRankNullity [FiniteDimensional K V] (A : V →ₗ[K] W) :
    Module.finrank K A.range + Module.finrank K A.ker =
      Module.finrank K V := by
  exact A.finrank_range_add_finrank_ker
~~~


## 6. Linear maps

A composition applies its rightmost map first. Its kernel is the
inverse image of the second map's kernel under the first map.
This gives a direct test for whether a vector is killed by the
composite.


~~~lean
theorem compositeKernel (A : V →ₗ[K] W) (B : W →ₗ[K] U) :
    (B.comp A).ker = B.ker.comap A := by
  exact LinearMap.ker_comp A B
~~~


Exercise. Check the composition on an arbitrary vector.


~~~lean
theorem exerciseComposite (A : V →ₗ[K] W) (B : W →ₗ[K] U)
    (x : V) : (B.comp A) x = B (A x) := by
  rfl
~~~


## 7. Determinants

For square matrices over a commutative ring, the determinant
turns matrix multiplication into scalar multiplication. A transpose
preserves the determinant. These identities let us simplify
expressions before computing individual entries.


~~~lean
theorem determinantProduct {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (A * B).det = A.det * B.det := by
  exact Matrix.det_mul A B
~~~


Exercise. Transposing a square matrix preserves its determinant.


~~~lean
theorem exerciseTranspose {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    A.transpose.det = A.det := by
  exact Matrix.det_transpose A
~~~


## 8. Eigenvectors

An eigenvector is scaled by the transformation. The eigenspace
for a scalar includes the zero vector, although an eigenvector
itself must be nonzero. Membership in an eigenspace expresses
the scaling equation directly.


~~~lean
theorem eigenEquation (A : Module.End K V) (a : K) (x : V) :
    x ∈ A.eigenspace a ↔ A x = a • x := by
  exact Module.End.mem_eigenspace_iff
~~~


Exercise. The zero vector belongs to every eigenspace.


~~~lean
theorem exerciseZeroEigen (A : Module.End K V) (a : K) :
    (0 : V) ∈ A.eigenspace a := by
  exact (A.eigenspace a).zero_mem
~~~


## 9. Repeated transformations

A transition rule applied repeatedly is represented by powers of
an endomorphism. If a vector is fixed by one step, induction shows
that it is fixed by every number of steps. For a Markov model this
is the algebra behind a stationary vector. Nonnegativity and the
normalization of probabilities are additional conditions.


~~~lean
theorem fixedPower (A : Module.End K V) (x : V) (h : A x = x)
    (n : ℕ) : (A ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, h, ih]
~~~


Exercise. A fixed nonzero vector has eigenvalue one.


~~~lean
theorem exerciseFixedEigen (A : Module.End K V) (x : V)
    (h : A x = x) : x ∈ A.eigenspace 1 := by
  apply Module.End.mem_eigenspace_iff.mpr
  simpa using h
~~~


## 10. Inner products and orthogonality

An inner product defines orthogonality through a zero scalar.
Projection onto a subspace splits a vector into a component in
the subspace and a residual orthogonal to it. Over finite-dimensional
real spaces every subspace admits this projection.


~~~lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem projectionResidual (S : Submodule ℝ E) (x : E) :
    x - S.starProjection x ∈ Sᗮ := by
  exact S.sub_starProjection_mem_orthogonal x
~~~


Exercise. Projecting a vector already in the subspace fixes it.


~~~lean
theorem exerciseProjectFixed (S : Submodule ℝ E) (x : E) (hx : x ∈ S) :
    S.starProjection x = x := by
  exact S.starProjection_mem_subspace_eq_self ⟨x, hx⟩
~~~


## 11. Least squares

The closest vector in a subspace is its orthogonal projection.
The residual is perpendicular to every candidate direction. This
condition leads to the normal equations for a matrix model. A
projection is unique even when coefficients representing it are
not unique.


~~~lean
theorem leastSquaresOrthogonal (S : Submodule ℝ E) (x y : E)
    (hy : y ∈ S) : inner ℝ (x - S.starProjection x) y = 0 := by
  exact S.starProjection_inner_eq_zero x y hy
~~~


Exercise. Project twice and use that the first result lies
in the subspace.


~~~lean
theorem exerciseProjectionTwice (S : Submodule ℝ E) (x : E) :
    S.starProjection (S.starProjection x) = S.starProjection x := by
  exact S.starProjection_mem_subspace_eq_self
    ⟨S.starProjection x, S.starProjection_apply_mem x⟩
~~~


## 12. Symmetric transformations

A symmetric map has an orthonormal eigenbasis in finite dimensions.
The spectral theorem permits independent scalar calculations along
orthogonal directions. The choice of basis need not be unique
when an eigenvalue is repeated.


~~~lean
noncomputable def spectralBasis {T : E →ₗ[ℝ] E} (h : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) :
    OrthonormalBasis (Fin n) ℝ E := h.eigenvectorBasis hn
~~~


Exercise. State the eigenvector equation for the chosen basis.


~~~lean
theorem exerciseSpectral {T : E →ₗ[ℝ] E} (h : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    T (spectralBasis h hn i) =
      (h.eigenvalues hn i) • (spectralBasis h hn i) := by
  exact h.apply_eigenvectorBasis hn i
~~~


## 13. Singular values

A map between two finite-dimensional inner product spaces has
nonnegative singular values. Arranged in decreasing order, they
record the scale factors of the map along principal directions.
Zeros beyond the rank encode lost directions.


~~~lean
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem singularNonnegative (T : E →ₗ[ℝ] F) (i : ℕ) :
    0 ≤ T.singularValues i := by
  exact T.singularValues_nonneg i
~~~


Exercise. Compare two singular values when their indices are ordered.


~~~lean
theorem exerciseSingularOrder (T : E →ₗ[ℝ] F) {i j : ℕ} (h : i ≤ j) :
    T.singularValues j ≤ T.singularValues i := by
  exact T.singularValues_antitone h
~~~


## 14. Data and principal directions

Principal component analysis uses orthogonal directions to
summarize centered data. Projection removes a residual orthogonal
to the chosen subspace. The formulas below describe the geometric
step of this procedure. Statistical estimation and the selection
of a particular dimension require further assumptions.


~~~lean
theorem reconstruction (S : Submodule ℝ E) (x : E) :
    S.starProjection x + (x - S.starProjection x) = x := by
  abel
~~~


Exercise. The projected vector and its residual are orthogonal.


~~~lean
theorem exercisePcaResidual (S : Submodule ℝ E) (x : E) :
    inner ℝ (x - S.starProjection x) (S.starProjection x) = 0 := by
  exact S.starProjection_inner_eq_zero x _ (S.starProjection_apply_mem x)
~~~


## 15. Worked problems

The equations Ax = b and Ax = c can be compared without choosing
a basis. Subtracting solutions eliminates the right-hand side.
For a map with a trivial kernel, this proves uniqueness of a solution.
The argument also explains why a nontrivial kernel produces families
of solutions whenever one solution exists.


~~~lean
theorem exerciseUniqueSolution (A : V →ₗ[K] W) (h : A.ker = ⊥)
    {x y : V} (he : A x = A y) : x = y := by
  have hz : x - y ∈ (⊥ : Submodule K V) := h ▸ differenceOfSolutions A he
  have : x - y = 0 := (Submodule.mem_bot K).mp hz
  exact sub_eq_zero.mp this
~~~


If two maps agree on a spanning family, they agree on its
linear span. Here we give the single-generator case.


~~~lean
theorem exerciseAgreeOnLine (A B : V →ₗ[K] W) (v : V)
    (h : A v = B v) {x : V} (hx : x ∈ K ∙ v) : A x = B x := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  rw [← ha, map_smul, map_smul, h]
~~~


A nonzero vector fixed by a transformation cannot have a
different eigenvalue. The zero-vector exception matters.


~~~lean
theorem exerciseFixedEigenUnique (A : Module.End K V) {x : V}
    (hx : x ≠ 0) {a : K} (ha : A x = a • x) (h : A x = x) : a = 1 := by
  have he : a • x = (1 : K) • x := by simpa using ha.symm.trans h
  exact (smul_left_injective K hx) he
~~~


For a product of transformations, a kernel vector of the
first map is automatically a kernel vector of the composite.


~~~lean
theorem exerciseKernelComposite (A : V →ₗ[K] W) (B : W →ₗ[K] U)
    {x : V} (hx : x ∈ A.ker) : x ∈ (B.comp A).ker := by
  apply LinearMap.mem_ker.mpr
  change B (A x) = 0
  rw [LinearMap.mem_ker.mp hx, map_zero]
~~~


A determinant of a power is the corresponding power of
the determinant. Induct on the exponent.


~~~lean
theorem exerciseDetPower {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (k : ℕ) :
    (A ^ k).det = A.det ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.det_mul, ih, pow_succ]
~~~


Projection splits the squared length into the squared
lengths of the fitted vector and the residual. This is the
Pythagorean identity behind the least-squares objective.


~~~lean
theorem exercisePythagoras (S : Submodule ℝ E) (x : E) :
    ‖S.starProjection x‖ ^ 2 + ‖x - S.starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h : inner ℝ (S.starProjection x) (x - S.starProjection x) = 0 := by
    rw [real_inner_comm]
    exact S.starProjection_inner_eq_zero x _ (S.starProjection_apply_mem x)
  have he := norm_add_sq_real (S.starProjection x) (x - S.starProjection x)
  rw [h] at he
  have he' : S.starProjection x + (x - S.starProjection x) = x := by abel
  rw [he'] at he
  linarith
~~~


The zero map has zero singular values.


~~~lean
theorem exerciseZeroSingular :
    (0 : E →ₗ[ℝ] F).singularValues = 0 := by
  exact LinearMap.singularValues_zero
~~~


The number of nonzero singular values equals the rank.
The support is the finite set of indices carrying nonzero values.


~~~lean
theorem exerciseSingularRank (T : E →ₗ[ℝ] F) :
    T.singularValues.support.card = Module.finrank ℝ T.range := by
  exact T.card_support_singularValues
~~~

