module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Workshop.LinearMaps

open Matrix Module
open scoped Matrix Kronecker TensorProduct RealInnerProductSpace ComplexOrder

/-!
## How many solutions can five equations have?

A rank tells us how many directions survive a linear map. To use it, distinguish two questions. Does the proposed output occur at all? If it does, how many inputs give that output? The same idea explains when composition reduces rank and how boundaries change a dimension.

For Chapters 13, 17 and 18, use the kernel, image and rank–nullity formula. If the dimension of the domain is n and that of the image is r, choose a basis of the kernel and extend it to a basis of the domain. The added vectors map to a basis of the image, since they span modulo the kernel and no nontrivial combination of them belongs to it. This gives nullity n−r.

The later problems use the quotient dimension formula, the generalized eigenspace decomposition over the complex numbers and singular values. The proof for stable rank begins with a supplied list of singular values.
-/

/-!
### 1. When does a second vector add a direction?

Exercise. Over a field K, determine exactly when the two vectors (1,0) and (a,b) are
independent. Does changing a affect the answer?

Hint. In a relation with coefficients s and t, examine the second coordinate first.

Solution. A relation gives s+ta=0 and tb=0. When b≠0 the second equation forces t=0,
then the first gives s=0. If b=0 the coefficients −a and 1 already give a nontrivial
relation. Thus independence depends only on b.
-/

theorem independentAxisPair {K : Type} [Field K] (a b : K) :
    LinearIndependent K (![(1,0),(a,b)] : Fin 2 → K × K) ↔ b ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h hb
    have e := h ![-a,1] (by
      ext <;> simp [Fin.sum_univ_two, hb]) 1
    exact one_ne_zero e
  · intro hb g hg i
    have h := congrArg Prod.snd hg
    simp [Fin.sum_univ_two] at h
    have hg₁ : g 1 = 0 := h.resolve_right hb
    have h' := congrArg Prod.fst hg
    simp [Fin.sum_univ_two, hg₁] at h'
    fin_cases i
    · exact h'
    · exact hg₁

/-!
### 2. How to describe every solution

Lemma. Let T map a finite-dimensional vector space V over K linearly into W.
Given one solution p of Tx=b, the fiber over b is in bijection with the tuples of d scalars
in K, where d is the dimension of the kernel.

Proof. Given a solution x, subtract p. Linearity gives T(x−p)=b−b=0. Conversely, for a
kernel vector u the sum u+p is a solution. Subtraction and addition of p undo each other.
Choose an ordered basis of the kernel and take coordinates in it. The resulting tuple
determines u uniquely, and any tuple reconstructs such a u. Composing the two bijections
gives the claimed parametrization.

Changing p shifts the origin of these coordinates. For the map (x,y,z) ↦ (x+y,z), the fiber
over (3,2) consists of (3−t,t,2). Choosing (2,1,2) as the starting point gives (2−s,1+s,2)
with s=t−1. Both descriptions list each solution once.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fiberParameters [FiniteDimensional K V] (T : V →ₗ[K] W)
    (b : W) (p : V) (hp : T p = b) :
    Nonempty ({x : V // T x = b} ≃ (Fin (finrank K T.ker) → K)) := by
  let e : {x : V // T x = b} ≃ T.ker :=
    { toFun := fun x => ⟨x.1 - p, by
        rw [LinearMap.mem_ker, map_sub, x.2, hp, sub_self]⟩
      invFun := fun y => ⟨y.1 + p, by
        rw [map_add, LinearMap.mem_ker.mp y.2, hp, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 p)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right y.1 p) }
  exact ⟨e.trans (Module.finBasis K T.ker).equivFun.toEquiv⟩

end

/-!
### 3. Counting solutions over a finite field

Theorem. If the field K has q elements and the domain has finite dimension n, every
attained output of a rank-r linear map has exactly q raised to the power n−r preimages.

Proof. Choose an input p producing the output. By the parametrization in part 2 it suffices to count tuples
of length d. Each coordinate has q independent choices, giving q to the power d tuples.
Rank–nullity gives d=n−r. At d=0 there is one empty tuple, precisely the unique solution.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fiberCount [FiniteDimensional K V] [Finite K] (T : V →ₗ[K] W)
    (b : W) (hb : b ∈ T.range) :
    Nat.card {x : V // T x = b} = Nat.card K ^ (finrank K V - finrank K T.range) := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨e⟩ := fiberParameters T b p hp
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin,
    ← T.finrank_range_add_finrank_ker, Nat.add_sub_cancel_left]

end

/-!
### 4. Five equations over the binary field

Example. Count the solutions of a consistent binary system with five rows, eight
columns and rank four.

Calculation. The kernel has dimension 8−4=4. Each of its four coordinates can be 0 or 1,
giving 2⁴=16 solutions. Their count depends only on the rank and the number of columns.
The five output coordinates permit 32 targets, but the image has just 2⁴=16. The other
sixteen targets have empty fibers.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem binaryTargetCounts (T : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (h : finrank (ZMod 2) T.range = 4) :
    Nat.card T.range = 16 ∧ Nat.card (Fin 5 → ZMod 2) = 32 := by
  rw [Nat.card_congr (Module.finBasis (ZMod 2) T.range).equivFun.toEquiv,
    h, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
  decide

theorem binaryFiberCount (T : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (h : finrank (ZMod 2) T.range = 4) (b : Fin 5 → ZMod 2) (hb : b ∈ T.range) :
    Nat.card {x // T x = b} = 16 := by
  have hc := fiberCount T b hb
  rw [h, Module.finrank_pi, Fintype.card_fin,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hc
  exact hc

end

/-!
### 5. What if the system is inconsistent?

Exercise. Prove that the fiber over b is empty if b lies outside the range, without
assuming finite dimension or a finite field.

Hint. What would one hypothetical solution witness about membership of b in the image?

Solution. If x solved Tx=b, then x itself would witness that b belongs to the range.
This contradicts the hypothesis. There is no starting point p for the parametrization.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem impossibleFiber (T : V →ₗ[K] W) (b : W) (hb : b ∉ T.range) :
    IsEmpty {x : V // T x = b} := by
  exact ⟨fun x => hb ⟨x.1,x.2⟩⟩

end

/-!
### 6. Five real equations in eight unknowns

Exercise. Prove that every consistent real system of
five equations in eight unknowns has infinitely many solutions, even if its rank is unknown.

Hint. Bound the rank by five and vary just one of the resulting free coordinates.

Solution. Rank is at most five, so nullity is at least three. Since the system is consistent,
the parametrization in part 2 applies. For each real t use the tuple whose coordinates are all t. Any one
coordinate recovers t, so different real numbers give different tuples and hence different
solutions. In fact varying the first coordinate alone would suffice.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fiveByEightInfinite (T : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
    (b : Fin 5 → ℝ) (hb : b ∈ T.range) :
    Infinite {x // T x = b} := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨e⟩ := fiberParameters T b p hp
  have hr := T.range.finrank_le
  have hd := T.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hr hd
  have i : Fin (finrank ℝ T.ker) := ⟨0, by omega⟩
  apply Infinite.of_injective (fun t : ℝ => e.symm (fun _ => t))
  exact fun _ _ h => congrFun (e.symm.injective h) i

end

/-!
### 7. The dimension lost in a composition

Lemma. Let B map U into finite-dimensional V and let A map V into W, both linearly
over K. Then rank(AB) + dim(im B ∩ ker A) = rank B.

Proof. Restrict A to the subspace im B. The restriction sends y to Ay and has image
im(AB) because every such input y equals Bx for some x. Its kernel consists of precisely those y in im B with Ay=0.
Forgetting that y was presented as a member of im B identifies this kernel bijectively and
linearly with im B ∩ ker A inside V. Rank–nullity for the restriction now gives the formula.

If B projects onto the second axis and A onto the first one entire direction is lost. If A instead
keeps the second axis, that same B loses no direction. The ranks of the factors alone
cannot distinguish these outcomes.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rankLostInProduct [FiniteDimensional K V] (B : U →ₗ[K] V) (A : V →ₗ[K] W) :
    finrank K (A.comp B).range + finrank K (B.range ⊓ A.ker : Submodule K V) =
      finrank K B.range := by
  let R := A.comp B.range.subtype
  have hr : R.range = (A.comp B).range := by
    simp [R, LinearMap.range_comp]
  have hk := (Submodule.equivSubtypeMap B.range R.ker).finrank_eq
  have e := R.finrank_range_add_finrank_ker
  rw [hr, hk] at e
  rw [show R.ker = A.ker.comap B.range.subtype from LinearMap.ker_comp _ _,
    Submodule.map_comap_subtype] at e
  exact e

end

/-!
### 8. When is rank preserved?

Exercise. With the hypotheses of part 7, characterize rank(AB)=rank B in terms
of the intersection im B ∩ ker A.

Hint. Which subspace in the rank identity must have dimension zero?

Solution. Cancel rank B from the two sides of the identity. Equality of ranks is equivalent
to zero dimension of the intersection, which in finite dimension means the intersection
contains only zero. Thus A need only be injective on the image of B.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rankKeptInProduct [FiniteDimensional K V] (B : U →ₗ[K] V) (A : V →ₗ[K] W) :
    finrank K (A.comp B).range = finrank K B.range ↔ B.range ⊓ A.ker = ⊥ := by
  have h := rankLostInProduct B A
  rw [← Submodule.finrank_eq_zero]
  omega

end

/-!
### 9. Full column rank and left multiplication

Exercise. Let A have n rows and let B have n columns and rank n. Show that
rank(BA)=rank A without constructing a left inverse.

Hint. Use the bound rank B + rank A ≤ n + rank(BA) with the two factors in the order BA. What cancels?

Solution. Sylvester’s bound gives n+rank A ≤ n+rank(BA), hence rank A ≤ rank(BA).
The image of BA is obtained by mapping the image of A under B, giving the reverse inequality. Geometrically, B has zero kernel, so no
nonzero output of A is lost.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rankAfterFullColumn {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (B : Matrix I J K) (A : Matrix J L K)
    (h : B.rank = Fintype.card J) : (B*A).rank = A.rank := by
  have l := Matrix.rank_mul_ge B A
  have u := Matrix.rank_mul_le_right B A
  omega

end

/-!
### 10. From consecutive maps to homology

Theorem. Let f and g be consecutive maps through a finite-dimensional V with gf=0. For
boundaries B=im f inside ker g, homology has dimension dim V−rank f−rank g.

Proof. The quotient dimension formula gives dim H+dim B=dim ker g. Add rank g and use
rank–nullity at V. Writing the formula additively also avoids truncated subtraction.

There is a small distinction between two copies of the boundaries. The subspace im f lives
in V. To take a quotient of ker g, use its inverse image B under the inclusion of ker g
into V. Every element f(u) has g(f(u))=0, so that inclusion maps B bijectively onto im f.
Thus dim B=rank f. The first listing handles a subspace of cycles. The second starts with
the two actual boundary maps and proves the dimension formula for their homology.
-/

theorem homologyDimension {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (g : V →ₗ[K] W)
    (B : Submodule K (LinearMap.ker g)) :
    finrank K ((LinearMap.ker g) ⧸ B) + finrank K B +
      finrank K (LinearMap.range g) = finrank K V := by
  rw [B.finrank_quotient_add_finrank, add_comm, g.finrank_range_add_finrank_ker]

theorem homologyDimensionOfPair {K U V W : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : g.comp f = 0) :
    finrank K (g.ker ⧸ (f.range.comap g.ker.subtype)) +
      finrank K f.range + finrank K g.range = finrank K V := by
  have he := (Submodule.comapSubtypeEquivOfLe
    (LinearMap.range_le_ker_iff.mpr h)).finrank_eq
  rw [← he, Submodule.finrank_quotient_add_finrank, add_comm,
    g.finrank_range_add_finrank_ker]

/-!
### 11. Solving the Sylvester equation

Theorem. Let A act on W and B act on V, both finite-dimensional complex vector spaces.
If A and B have no common eigenvalue, then for every linear map C from V to W there is a
unique linear map X with AX−XB=C.

Proof. The map D sending X to AX−XB is a linear endomorphism of the finite-dimensional
space of maps from V to W. By rank–nullity, injectivity will give surjectivity as well.
Suppose DX=0, so AX=XB. For any scalar a we have (A−aI)X=X(B−aI). Multiplying once more
gives (A−aI)²X=X(B−aI)², and induction gives the same identity for every power.

Take v in a generalized eigenspace of B for a. Some power of B−aI kills v. The preceding
identity shows that the same power of A−aI kills Xv. If the generalized eigenspace of B is
nonzero, then a is an eigenvalue of B. Indeed, apply B−aI to a nonzero vector until the
last nonzero term before it vanishes. By separation a cannot be an eigenvalue of A. Hence
A−aI is injective, as are all its powers, forcing Xv=0.

The generalized eigenspace decomposition in Chapter 30 says that these generalized eigenspaces span V. Consequently X is zero. This
proves injectivity of D and finishes the argument. In particular, repeated eigenvalues and
nontrivial Jordan blocks within either operator cause no difficulty.
-/

theorem sylvesterDisjoint {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : End ℂ W) (B : End ℂ V)
    (sep : ∀ a : ℂ, B.HasEigenvalue a → ¬ A.HasEigenvalue a) (C : V →ₗ[ℂ] W) :
    ∃! X : V →ₗ[ℂ] W, A.comp X - X.comp B = C := by
  let D : End ℂ (V →ₗ[ℂ] W) :=
    { toFun := fun X => A.comp X - X.comp B
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [smul_sub] }
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro X hx
    have hc : A.comp X = X.comp B := sub_eq_zero.mp hx
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← B.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro a
    by_cases h : B.maxGenEigenspace a = ⊥
    · rw [h]; exact bot_le
    have hb : B.HasEigenvalue a :=
      Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one h
    have ha : A.maxGenEigenspace a = ⊥ := by
      by_contra hn
      exact sep a hb (Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one hn)
    intro x hmem
    have hm : X x ∈ A.maxGenEigenspace a :=
      Module.End.mapsTo_genEigenspace_of_comp X hc a ⊤ hmem
    rw [ha, Submodule.mem_bot] at hm
    exact hm
  obtain ⟨X,hx⟩ := LinearMap.injective_iff_surjective.mp inj C
  exact ⟨X,hx,fun _ hy => inj (hy.trans hx.symm)⟩

/-!
### 12. Why a shifted Toeplitz matrix has a simple difference

Theorem. For a nonempty square real Toeplitz matrix T and the down shift S,
the displacement ST−TS has rank at most two.

Proof. First take any square matrix D whose entries vanish outside row r and column c.
Write its columns as combinations of the coordinate vector at r and column c with entry r
replaced by zero. The first coefficient in column j is the entry Dᵣⱼ. The second coefficient
is 1 for j=c and 0 otherwise. This factors D through two coordinates, so its image has dimension at most two.

Number the rows and columns of T from 0 to n. The entry Sᵢⱼ equals 1 when i=j+1 and 0
otherwise. Away from the top row and last column write i=u+1 and j=v. In row i of S the
only surviving index is u. In column j of S the only surviving index is v+1. Thus the
two products contribute Tᵤᵥ and Tᵤ₊₁,ᵥ₊₁, equal by the Toeplitz property. Their difference
vanishes, so the first part applies with r=0 and c=n. For a one-entry matrix the shift is
zero and the same bound holds.
-/

theorem toeplitzBoundaryRank {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℝ) (r c : I)
    (h : ∀ i j, i ≠ r → j ≠ c → D i j = 0) : D.rank ≤ 2 := by
  let U : Matrix I (Fin 2) ℝ := Matrix.of fun i k =>
    if k = 0 then (if i = r then 1 else 0) else (if i = r then 0 else D i c)
  let V : Matrix (Fin 2) I ℝ := Matrix.of fun k j =>
    if k = 0 then D r j else (if j = c then 1 else 0)
  have e : D = U * V := by
    ext i j
    by_cases hi : i = r
    · simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, hi]
    by_cases hj : j = c
    · simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, hi, hj]
    · simp [U, V, Matrix.mul_apply, hi, hj, h i j hi hj]
  rw [e]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

theorem toeplitzDisplacementRank {n : ℕ}
    (T : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (ht : ∀ i j : Fin n, T i.castSucc j.castSucc = T i.succ j.succ) :
    let S : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
      Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0
    (S*T - T*S).rank ≤ 2 := by
  intro S
  apply toeplitzBoundaryRank _ 0 (Fin.last n)
  intro i j hi hj
  let u : Fin n := ⟨i.val-1, by omega⟩
  let v : Fin n := ⟨j.val, by have := Fin.val_last n; omega⟩
  have h₀ : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have h₁ : i = u.succ := by ext; simp [u]; omega
  have h₂ : j = v.castSucc := rfl
  rw [h₁, h₂, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single u.castSucc, Finset.sum_eq_single v.succ]
  · simp [S, ht u v]
  · intro b _ hb
    have hh : b.val ≠ v.val + 1 := fun h => hb (Fin.ext h)
    simp [S, hh]
  · simp
  · intro b _ hb
    have hh : u.val ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [S, hh]
  · simp

/-!
### 13. Stable rank and algebraic rank

Theorem. Let s be a finite list of strictly positive singular values, with repetitions
included, and let sᵢ be a largest entry. The ratio of their sum of squares to sᵢ² lies
between one and the length of the list. For the nonzero singular values of a matrix these
bounds read 1 ≤ stable rank ≤ algebraic rank.

Proof. The sum contains sᵢ² and all other terms are nonnegative, giving the lower bound
after division by sᵢ². For the upper bound replace every squared entry by sᵢ². There are
as many terms as positive singular values, so division leaves exactly the length of the
list. Equal positive singular values attain the upper bound.
-/

theorem stableRankBounds {I : Type} [Fintype I] (s : I → ℝ)
    (i : I) (hp : ∀ j, 0 < s j) (hm : ∀ j, s j ≤ s i) :
    1 ≤ (∑ j, (s j)^2) / (s i)^2 ∧
      (∑ j, (s j)^2) / (s i)^2 ≤ Fintype.card I := by
  have h : 0 < (s i)^2 := sq_pos_of_pos (hp i)
  constructor
  · rw [le_div_iff₀ h, one_mul]
    exact Finset.single_le_sum (f := fun j => (s j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · rw [div_le_iff₀ h]
    calc
      (∑ j, (s j)^2) ≤ ∑ _j : I, (s i)^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hp j).le (hm j) _
      _ = Fintype.card I * (s i)^2 := by simp

/-!
### 14. Three ranks for one diagonal matrix

Example. Count the nonzero singular values for algebraic rank and those strictly above a threshold for numerical rank. Compare the three ranks of diag(1,10⁻⁶) at threshold 10⁻⁴.

Calculation. The two displayed entries are positive and are the singular values. Both
contribute to algebraic rank, which is two. Only the first exceeds the threshold, giving
numerical rank one. The stable rank is (1²+10⁻¹²)/1²=1+10⁻¹². It records how little of
the squared energy occurs in the second direction.
-/

theorem stableRankDiagonal :
    (1^2 + (1/1000000)^2 : ℝ) / 1^2 = 1+1/1000000000000 ∧
      (1/1000000 : ℝ) < 1/10000 ∧ (1/10000 : ℝ) < 1 := by
  norm_num

end Workshop.LinearMaps
end
