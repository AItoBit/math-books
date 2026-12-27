module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section


/-!
# Calculus II

[Open the illustrated book](books/Calculus.pdf#page=1) · [Reading guide](books/Calculus.pdf#page=2) · [Contents](books/Calculus.pdf#page=3) · [Lean notation](books/Calculus.pdf#page=4) · [Proof index](verification/Calculus/)

What makes a point nearest to a line? The squared distance from (4,1) to (t,t) is $`17-10t+2t^2=9/2+2(t-5/2)^2`. The last square gives a lower bound and tells us where equality occurs. In Chapter 1 the same argument will work without coordinates.

Prerequisites. Use algebra, trigonometry and one-variable calculus, including limits, derivatives and definite integrals. A linear map preserves addition and scalar multiplication. A derivative gives such a map as the best first-order approximation near a point.

Reading routes. Chapters 1–5 lead to linear systems in 6–7 and to differentiation and integration in 8–12. For probability, use 13–14 after reviewing finite sums and geometric series. Chapter 15 combines interpolation with quadrature.

Scope. Each of the 194 items pairs an English proof with a Lean theorem. In applications, check whether the theorem starts from a geometric description, a derivative or a parameter integral. Use the scope notes to locate that boundary.
-/

namespace Course.C01

/-!
## 1. Vector spaces and projection

[Illustration and contents · p. 5](books/Calculus.pdf#page=5) · [Practice](MathBooks/CalculusPractice/?chapter=1)

A subspace contains zero and is closed under addition and scalar multiplication. A basis is a spanning family with no nontrivial finite linear relation. With an inner product we can ask a further question. Which vector in a subspace comes closest to a given point?

Reading note. The error $`x-p` is perpendicular to the line. Moving from $`p` to another point on it adds a nonnegative square to the squared distance.
-/

/-!
### 1.01 · A scalar cannot erase a nonzero vector

[Print · p. 6](books/Calculus.pdf#page=6)

Lemma 1.01. In a real vector space $`V`, show that $`ax=0` holds exactly when $`a=0` or $`x=0`.

Proof. Distributivity gives $`0x=(0+0)x=0x+0x`. Cancel one copy to get $`0x=0`. Likewise $`a0=a(0+0)=a0+a0`, so $`a0=0`. Conversely, if $`a\ne0`, multiply the equation by $`a^{-1}`. Associativity of scalar multiplication changes the left side to $`(a^{-1}a)x=x`, and the right side is still zero. This argument requires a reciprocal only in the nonzero case.

Reading note. Read the disjunction in both directions. The implication from left to right is the part that uses invertibility of a nonzero scalar.
-/

theorem scalarZero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ) (x : V) : a • x = 0 ↔ a = 0 ∨ x = 0 :=
  smul_eq_zero

/-!
### 1.02 · Matching two function values

[Print · p. 7](books/Calculus.pdf#page=7)

Exercise 1.02. On a common domain $`D` with distinguished points $`0,1`, do the real functions satisfying $`f(0)=f(1)` form a vector space under pointwise operations?

Hint. The witness is an entire subspace. Its membership rule encodes the equality of the two evaluations.

Solution. Yes. The zero function has equal values at the two points. For two functions satisfying the condition, add the two equalities to see that their sum satisfies it. Multiplying the equality by any real scalar preserves it as well. These checks give a subspace, which inherits the vector space identities from all functions on $`D`.
-/

theorem sameValues (D : Type*) [Zero D] [One D] :
    ∃ S : Submodule ℝ (D → ℝ), ∀ f, f ∈ S ↔ f 0 = f 1 := by
  refine ⟨{ carrier := {f | f 0 = f 1}
            zero_mem' := rfl
            add_mem' := ?_
            smul_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro f g hf hg
    exact congrArg₂ (· + ·) (show f 0 = f 1 from hf)
      (show g 0 = g 1 from hg)
  · intro a f hf
    exact congrArg (a * ·) (show f 0 = f 1 from hf)

/-!
### 1.03 · Odd functions

[Print · p. 8](books/Calculus.pdf#page=8)

Exercise 1.03. Show that the real functions on $`\mathbb R` satisfying $`f(-t)=-f(t)` for all $`t` constitute a real vector space.

Hint. Write the condition as an equality at a free variable $`t`. This lets you use the two hypotheses at the same input.

Solution. The zero function is odd. At the reflected argument the sum takes the value $`-f(t)-g(t)`, exactly the negative of its value at $`t`. Also $`a f(-t)=a(-f(t))=-(af(t))` for every scalar $`a`. Thus the odd functions form a subspace of the full function space.
-/

theorem oddSpace :
    ∃ S : Submodule ℝ (ℝ → ℝ), ∀ f, f ∈ S ↔ ∀ t, f (-t) = -f t := by
  refine ⟨{ carrier := {f | ∀ t, f (-t) = -f t}
            zero_mem' := by simp
            add_mem' := ?_
            smul_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro f g hf hg t
    change f (-t) + g (-t) = -(f t + g t)
    rw [hf t, hg t]
    ring
  · intro a f hf t
    change a * f (-t) = -(a * f t)
    rw [hf t, mul_neg]

/-!
### 1.04 · The line through a vector

[Print · p. 9](books/Calculus.pdf#page=9)

Lemma 1.04. For $`u,v` in a real vector space, $`v` belongs to the span of $`\{u\}` if and only if $`v=au` for some $`a\in\mathbb R`.

Proof. The multiples of $`u` contain zero and $`u` itself. They are closed under addition and scaling since $`au+bu=(a+b)u` and $`c(au)=(ca)u`. Thus the smallest subspace containing $`u` lies in this set. Every subspace containing $`u` must also contain all its multiples, proving the reverse inclusion.

Reading note. The singleton in the span is a set of vectors. The witness on the right is a scalar, even when $`u` itself is a function.
-/

theorem line {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V) :
    v ∈ Submodule.span ℝ ({u} : Set V) ↔ ∃ a : ℝ, a • u = v :=
  Submodule.mem_span_singleton

/-!
### 1.05 · A test for independence using two inputs

[Print · p. 10](books/Calculus.pdf#page=10)

Example 1.05. Show that $`1+t` and $`1-t` are linearly independent as real functions. In other words, if $`a(1+t)+b(1-t)=0` for every real $`t`, then $`a=b=0`.

Solution. Choose evaluation points that make one of the two functions vanish. At $`t=1` the equation becomes $`2a=0`, so $`a=0`. At $`t=-1` it becomes $`2b=0`, so $`b=0`. Since an identity of functions holds at both inputs, these two tests exclude every nontrivial relation.

Reading note. The hypothesis is a universal identity. Instantiating it strategically is cheaper than expanding an arbitrary polynomial.
-/

theorem twoEvaluations (a b : ℝ)
    (h : ∀ t : ℝ, a * (1 + t) + b * (1 - t) = 0) :
    a = 0 ∧ b = 0 := by
  constructor
  · linarith [h 1]
  · linarith [h (-1)]

/-!
### 1.06 · The dimension bound

[Print · p. 11](books/Calculus.pdf#page=11)

Theorem 1.06. If $`V` is a finite-dimensional real vector space and $`(v_i)_{i\in I}` is an independent family indexed by a finite set, then $`|I|\le\dim V`.

Proof. Write the vectors as columns in a basis with $`n=\dim V` coordinates. A row swap exchanges equations. A nonzero rescaling has a reciprocal operation. Adding a multiple of another equation is undone by subtracting it. Thus each operation preserves all solutions. Eliminate below the first nonzero entry of a column, called its pivot, and repeat on the smaller block. There are at most $`n` pivot columns because pivots occupy different rows. If there are more columns, a free variable can be set to one and the pivot variables solved by back substitution, contradicting independence.

Reading note. Separate the number of labels from the dimension of the space. The former counts the proposed vectors before independence has been used.
-/

theorem sizeBound {V I : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype I] (v : I → V)
    (h : LinearIndependent ℝ v) :
    Fintype.card I ≤ Module.finrank ℝ V :=
  h.fintype_card_le_finrank

/-!
### 1.07 · Reconstruction from coordinates

[Print · p. 12](books/Calculus.pdf#page=12)

Theorem 1.07. Let $`b` be a basis of a real vector space with finite index set $`I`. If $`c_i` denotes the $`i`th coordinate of $`x` in $`b`, then $`\sum_{i\in I}c_i b_i=x`.

Proof. Because the basis spans, a coefficient family representing $`x` exists. Two such families would have a difference giving a linear combination equal to zero, so independence makes them identical. The coordinate map returns precisely this unique family. The finite sum reconstructs $`x` even when some coefficients vanish.

Reading note. The coordinate function and the family of basis vectors have different jobs. Each summand applies the former to weight one member of the latter.
-/

theorem reconstruction {V I : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype I] (b : Module.Basis I ℝ V) (x : V) :
    ∑ i, (b.repr x) i • b i = x :=
  b.sum_repr x

/-!
### 1.08 · A union of two planes

[Print · p. 13](books/Calculus.pdf#page=13)

Exercise 1.08. Is the set of real triples satisfying $`x=y` or $`x=z` a subspace of $`\mathbb R^3`?

Hint. A negative existence claim can be proved by assuming the proposed subspace exists and using only one of its closure laws.

Solution. No. The vector $`(1,1,0)` lies in the first plane, and $`(1,0,1)` lies in the second. Their sum is $`(2,1,1)`, whose first coordinate equals neither of the others. A subspace would contain the sum. Even the inclusive interpretation of the disjunction therefore fails the addition test.
-/

theorem twoPlanes :
    ¬ ∃ S : Submodule ℝ (ℝ × ℝ × ℝ),
      ∀ x y z, (x, y, z) ∈ S ↔ x = y ∨ x = z := by
  rintro ⟨S, h⟩
  have a := (h 1 1 0).mpr (Or.inl rfl)
  have b := (h 1 0 1).mpr (Or.inr rfl)
  have bad := (h (1+1) (1+0) (0+1)).mp (S.add_mem a b)
  norm_num at bad

/-!
### 1.09 · Pythagoras in an inner product space

[Print · p. 14](books/Calculus.pdf#page=14)

Theorem 1.09. For vectors $`x,y` in a real inner product space, $`\langle x,y\rangle=0` implies $`\|x+y\|^2=\|x\|^2+\|y\|^2`.

Proof. Expand $`\langle x+y,x+y\rangle` by linearity in both arguments. The two diagonal terms are the squared norms. The two mixed terms are equal by symmetry and both vanish by orthogonality. This calculation uses no finite basis, so the identity applies just as well in spaces of functions.

Reading note. The cross term in the norm expansion is the sole place where orthogonality enters.
-/

theorem pythagoras {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, h, mul_zero, add_zero]

/-!
### 1.10 · Parseval's identity

[Print · p. 15](books/Calculus.pdf#page=15)

Theorem 1.10. For a finite orthonormal basis $`(e_i)` of a real inner product space and any $`x,y`, one has $`\langle x,y\rangle=\sum_i\langle x,e_i\rangle\langle e_i,y\rangle`.

Proof. Write $`y` in the basis. Taking its inner product with $`e_i` kills all terms except the $`i`th, where the factor $`\langle e_i,e_i\rangle` is one. Thus its coefficient is $`\langle e_i,y\rangle`. Substitute these coefficients back into the expansion and take the inner product with $`x` to obtain the sum.

Reading note. Order matters in the two inner products. Compare the positions occupied by the basis vector in the two factors.
-/

theorem parseval {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I] (b : OrthonormalBasis I ℝ E)
    (x y : E) :
    inner ℝ x y = ∑ i, inner ℝ x (b i) * inner ℝ (b i) y :=
  (b.sum_inner_mul_inner x y).symm

/-!
### 1.11 · The parallelogram law

[Print · p. 16](books/Calculus.pdf#page=16)

Exercise 1.11. In a real or complex inner product space, show that $`\|x+y\|^2+\|x-y\|^2=2\|x\|^2+2\|y\|^2` for all $`x,y`.

Hint. The scalar field is a parameter. The resulting equality of squared norms is an equality of real numbers in either case.

Solution. Express each squared norm as a self inner product. Expanding the first gives the two squared norms and two mixed terms. Expanding the second gives the same squared norms with the opposite mixed terms. Adding cancels both mixed terms, even in the complex case where they are conjugates of one another.
-/

theorem parallelogram {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [pow_two, mul_add] using parallelogram_law_with_norm K x y

/-!
### 1.12 · One step of Gram-Schmidt

[Print · p. 17](books/Calculus.pdf#page=17)

Lemma 1.12. Given $`x` and nonzero $`u` in a real inner product space, set $`c=\langle x,u\rangle/\langle u,u\rangle`. Then $`x-cu` is orthogonal to $`u`.

Proof. The denominator is positive because $`u\ne0`. Taking the inner product of $`x-cu` with $`u` gives $`\langle x,u\rangle-c\langle u,u\rangle`. Substituting $`c` cancels the denominator and leaves zero. If $`x` was already a multiple of $`u`, the residual is the zero vector, which one must discard before normalization.

Reading note. The proof of denominator positivity is logically separate from the algebraic cancellation.
-/

theorem residual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x u : E) (hu : u ≠ 0) :
    inner ℝ (x - (inner ℝ x u / inner ℝ u u) • u) u = 0 := by
  have h := (real_inner_self_pos.mpr hu).ne'
  rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ h, sub_self]

/-!
### 1.13 · Best approximation on a line

[Print · p. 18](books/Calculus.pdf#page=18)

Theorem 1.13. Let $`u\ne0` in a real inner product space and put $`c=\langle x,u\rangle/\langle u,u\rangle`. Prove $`\|x-cu\|^2\le\|x-tu\|^2` for every real $`t`.

Proof. Decompose $`x-tu=(x-cu)+(c-t)u`. The previous lemma says the two summands are orthogonal. By Pythagoras, the squared distance to $`tu` exceeds the squared distance to $`cu` by exactly $`\|(c-t)u\|^2`. This extra term is nonnegative, so projecting onto the line minimizes squared error.

Reading note. Follow the two named dependencies. Orthogonality comes from the residual lemma, while Pythagoras converts it into an inequality.
-/

theorem closest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x u : E) (hu : u ≠ 0) (t : ℝ) :
    ‖x - (inner ℝ x u / inner ℝ u u) • u‖ ^ 2 ≤ ‖x - t • u‖ ^ 2 := by
  let c := inner ℝ x u / inner ℝ u u
  have h : inner ℝ (x - c • u) ((c - t) • u) = 0 := by
    rw [real_inner_smul_right, show inner ℝ (x - c • u) u = 0 from
      residual x u hu, mul_zero]
  rw [show x - t • u = x - c • u + (c - t) • u by module,
    pythagoras _ _ h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-!
### 1.14 · The nearest point on the diagonal

[Print · p. 19](books/Calculus.pdf#page=19)

Example 1.14. Find the unique real $`t` minimizing $`(4-t)^2+(1-t)^2`, the squared distance from $`(4,1)` to $`(t,t)`. Determine the minimum too.

Solution. The direction vector $`(1,1)` has squared length $`2`, and its dot product with $`(4,1)` is $`5`. The projection suggests $`t=5/2`. Complete the square to obtain $`9/2+2(t-5/2)^2`. This proves both the lower bound and its attainment exactly at $`5/2`.

Reading note. The equality criterion gives uniqueness. A numerical lower bound by itself would leave that question unanswered.
-/

theorem diagonalFit (t : ℝ) :
    9 / 2 ≤ (4 - t)^2 + (1 - t)^2 ∧
    ((4 - t)^2 + (1 - t)^2 = 9 / 2 ↔ t = 5 / 2) := by
  constructor
  · nlinarith [sq_nonneg (t - 5 / 2)]
  · rw [show (4 - t)^2 + (1 - t)^2 = 9 / 2 + 2 * (t - 5 / 2)^2 by ring]
    simp [sub_eq_zero]

end Course.C01

namespace Course.C02

/-!
## 2. Linear maps and matrices

[Illustration and contents · p. 20](books/Calculus.pdf#page=20) · [Practice](MathBooks/CalculusPractice/?chapter=2)

A linear map preserves addition and scalar multiplication. Its kernel is the set of inputs sent to zero. Its range consists of all outputs it reaches. Count the dimensions of these two spaces to distinguish the directions lost from those retained.

Reading note. For $`T(x,y)=x`, the entire vertical line through $`(a,0)` maps to $`a`. The parallel line at the origin is the kernel.
-/

/-!
### 2.01 · A two-term linear combination

[Print · p. 21](books/Calculus.pdf#page=21)

Lemma 2.01. Let $`T\colon V\to W` be linear over a field $`K`. For $`a,b\in K` and $`x,y\in V`, prove $`T(ax+by)=aT(x)+bT(y)`.

Proof. Apply additivity to the two vectors $`ax` and $`by`. Then apply homogeneity separately to each image. The same two operations extend to a finite sum by induction, so the two-term formula explains how values on a spanning family determine a linear map.

Reading note. Each rewriting step uses one defining property of a linear transformation. Watch how the two scalar factors move through the map.
-/

theorem combination {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) (a b : K) (x y : V) :
    T (a • x + b • y) = a • T x + b • T y := by
  rw [map_add, map_smul, map_smul]

/-!
### 2.02 · Equal images and the kernel

[Print · p. 22](books/Calculus.pdf#page=22)

Theorem 2.02. The kernel of a linear map $`T\colon V\to W` over a field $`K` consists of vectors mapped to zero. Show that $`T(x)=T(y)` exactly when $`x-y\in\ker T`.

Proof. Linearity gives $`T(x-y)=T(x)-T(y)`. The right side vanishes precisely when $`T(x)` and $`T(y)` agree. On the left this is exactly the definition of membership of $`x-y` in the kernel. Thus one may test equality of images by solving a homogeneous equation.

Reading note. Subtract in the domain first. Membership in the kernel then becomes an equation with zero in the codomain.
-/

theorem sameImage {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) (x y : V) :
    T x = T y ↔ x - y ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-!
### 2.03 · Rank and nullity

[Print · p. 23](books/Calculus.pdf#page=23)

Theorem 2.03. For a linear map $`T\colon V\to W` over a field $`K` with $`V` finite dimensional, the range is finite dimensional and $`\dim T(V)+\dim\ker T=\dim V`.

Proof. Start with an empty list and append kernel vectors outside the span until none remain. Each addition keeps independence, since a relation using the last vector would express it in the old span. By 1.06, applied over the given field with the same elimination proof, this process terminates. The list is now a basis of the kernel. Repeat in $`V` to extend it to a basis of the domain. The images of the added vectors span the range since all earlier vectors map to zero. A relation among those images would place the corresponding linear combination of added vectors in the kernel. Uniqueness of coordinates forces all its coefficients to vanish. The added vectors therefore give a basis after mapping, and counting proves the formula.

Reading note. The finite-dimensional assumption belongs to the domain. The conclusion supplies finite dimensionality of the image as well as a dimension formula.
-/

theorem rankNullity {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] (T : V →ₗ[K] W) :
    FiniteDimensional K (LinearMap.range T) ∧
      Module.finrank K (LinearMap.range T) +
      Module.finrank K (LinearMap.ker T) = Module.finrank K V :=
  ⟨inferInstance, T.finrank_range_add_finrank_ker⟩

/-!
### 2.04 · A missing dimension

[Print · p. 24](books/Calculus.pdf#page=24)

Example 2.04. A linear map from a seven-dimensional real space into a real space $`W` has rank four. What is its nullity?

Solution. The rank counts the basis directions that survive after taking the quotient by the kernel. Rank and nullity sum to the dimension of the domain, so $`4+\dim\ker T=7` and the kernel has dimension three. The dimension of the codomain does not enter the subtraction.

Reading note. The arithmetic tactic sees dimensions as natural numbers. The previous theorem is what connects these numbers to the map.
-/

theorem missing {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] W) (hv : Module.finrank ℝ V = 7)
    (ht : Module.finrank ℝ (LinearMap.range T) = 4) :
    Module.finrank ℝ (LinearMap.ker T) = 3 := by
  have h := (rankNullity T).2
  omega

/-!
### 2.05 · Squaring the coordinates

[Print · p. 25](books/Calculus.pdf#page=25)

Exercise 2.05. Can the rule $`(x,y)\mapsto(x^2,y^2)` be a real linear transformation on the plane?

Hint. Two copies of the same input test the scalar factor $`2` through additivity alone.

Solution. No. A linear transformation sends twice any input to twice its image. At $`(1,0)` the prescribed image is $`(1,0)`, so the image of $`(2,0)` would have to be $`(2,0)`. The rule instead gives $`(4,0)`. The formal proof doubles the vector by addition and examines the first component.
-/

theorem squares :
    ¬ ∃ T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), ∀ x y, T (x,y) = (x^2,y^2) := by
  rintro ⟨T, h⟩
  have hh := map_add T (1,0) (1,0)
  rw [show ((1,0) : ℝ × ℝ) + (1,0) = (1+1,0+0) from rfl,
    h, h] at hh
  norm_num at hh

/-!
### 2.06 · A fixed second coordinate

[Print · p. 26](books/Calculus.pdf#page=26)

Exercise 2.06. Is $`(x,y)\mapsto(x,1)` a linear map of the real plane?

Hint. A single coordinate of an equality between ordered pairs is enough to produce the contradiction.

Solution. Every linear map sends the origin to the origin. Indeed $`T(0)=T(0+0)=T(0)+T(0)` and cancellation gives $`T(0)=0`. The proposed rule would instead give $`(0,1)`, a contradiction. This test needs a single input, whereas a direct check of additivity might compare three images.
-/

theorem fixedCoordinate :
    ¬ ∃ T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), ∀ x y, T (x,y) = (x,1) := by
  rintro ⟨T, h⟩
  have hh : T 0 = (0, 1) := h 0 0
  rw [map_zero] at hh
  exact zero_ne_one (congrArg Prod.snd hh : (0 : ℝ) = 1)

/-!
### 2.07 · A left inverse forces injectivity

[Print · p. 27](books/Calculus.pdf#page=27)

Theorem 2.07. For maps $`T\colon V\to W` and $`S\colon W\to V` between sets, assume $`S(Tx)=x` for every $`x`. Show that $`T` is injective.

Proof. Suppose $`T(x)=T(y)`. Applying the function $`S` preserves equality, so $`S(Tx)=S(Ty)`. The left inverse property changes these two expressions to $`x` and $`y`. This proves $`x=y` without any use of vector addition, so the result applies even to nonlinear transformations.

Reading note. Watch the order of composition. The recovery map is applied after the original function.
-/

theorem leftUndo {V W : Type*} (T : V → W) (S : W → V)
    (h : ∀ x, S (T x) = x) : Function.Injective T := by
  intro x y he
  rw [← h x, ← h y, he]

/-!
### 2.08 · Injective endomorphisms are onto

[Print · p. 28](books/Calculus.pdf#page=28)

Theorem 2.08. For a linear map $`T\colon V\to V` of a finite-dimensional vector space over a field, injectivity is equivalent to surjectivity.

Proof. By the equal-image criterion, injectivity means that the kernel is zero. Rank and nullity then show that this happens exactly when the range has dimension $`\dim V`. A proper subspace has smaller dimension because a basis for it can be extended by a vector outside it. Thus the range must equal $`V`, which means surjectivity.

Reading note. The finite-dimensional assumption does real work. The dimension argument needs an injective map whose domain and codomain have the same finite dimension.
-/

theorem injectiveOnto {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : V →ₗ[K] V) :
    Function.Injective T ↔ Function.Surjective T :=
  LinearMap.injective_iff_surjective

/-!
### 2.09 · A coordinate disappears

[Print · p. 29](books/Calculus.pdf#page=29)

Exercise 2.09. Decide whether the real transformation $`(x,y,z)\mapsto(x,y,0)` is one-to-one.

Hint. Injectivity is a statement about pairs of inputs. One collision supplies a complete counterexample.

Solution. Choose two inputs agreeing on the coordinates that survive. For instance $`(0,0,0)` and $`(0,0,1)` differ in their last entries, yet both images are the origin. Injectivity would force these two inputs to agree, contradicting $`0\ne1` in the last coordinate.
-/

theorem forgetLast :
    ¬ Function.Injective (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (0 : ℝ))) := by
  intro h
  have hh := @h (0,0,0) (0,0,1) rfl
  norm_num at hh

/-!
### 2.10 · Undoing cumulative sums

[Print · p. 30](books/Calculus.pdf#page=30)

Exercise 2.10. Determine injectivity, range and inverse for $`T(x,y,z)=(x,x+y,x+y+z)` on $`\mathbb R^3`.

Hint. The equivalence is a description of every fiber. For arbitrary output coordinates, the right side specifies each input uniquely.

Solution. For a target $`(u,v,w)`, the first coordinate fixes $`x=u`. Subtract consecutive equations to recover $`y=v-u` and $`z=w-v`. Substituting these into the three sums gives the target for arbitrary real $`u,v,w`, so every target has exactly one preimage. This proves bijectivity and gives the inverse.
-/

theorem cumulative (x y z u v w : ℝ) :
    (x = u ∧ x + y = v ∧ x + y + z = w) ↔
      (x = u ∧ y = v - u ∧ z = w - v) := by
  constructor <;> rintro ⟨h, k, l⟩ <;> exact ⟨h, by linarith, by linarith⟩

/-!
### 2.11 · Iterating a map given on two vectors

[Print · p. 31](books/Calculus.pdf#page=31)

Exercise 2.11. Let $`T` be a real linear endomorphism with $`T(i)=i+j` and $`T(j)=2i-j`. Compute the images of $`3i-4j` under $`T` and $`T^2`.

Hint. When applying the operator twice, first expand the outer occurrence until its arguments are the two given vectors.

Solution. The first image is $`3(i+j)-4(2i-j)=-5i+7j`. Applying $`T` a second time gives $`-5(i+j)+7(2i-j)=9i-12j`. Both calculations use only the two prescribed values, so they also hold when the vectors lie in a larger real space.
-/

theorem iterate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (i j : V) (hi : T i = i + j)
    (hj : T j = (2 : ℝ) • i - j) :
    let x := (3 : ℝ) • i - (4 : ℝ) • j
    T x = (-5 : ℝ) • i + (7 : ℝ) • j ∧
    T (T x) = (9 : ℝ) • i - (12 : ℝ) • j := by
  dsimp only
  constructor <;> simp only [map_sub, map_add, map_smul, hi, hj] <;> module

/-!
### 2.12 · Multiplication composes actions

[Print · p. 32](books/Calculus.pdf#page=32)

Theorem 2.12. For real matrices $`A` of size $`m\times n` and $`B` of size $`n\times p`, prove $`A(Bx)=(AB)x` for every $`x\in\mathbb R^p`.

Proof. The $`i`th component on the left is $`\sum_j A_{ij}\sum_k B_{jk}x_k`. Distribute and interchange the two finite sums. The coefficient of $`x_k` is now $`\sum_j A_{ij}B_{jk}`, the $`(i,k)` entry of $`AB`. Hence every output coordinate agrees, including when a summation index set is empty.

Reading note. The middle dimension is the index summed out by matrix multiplication. The outer dimensions determine the result's row and column types.
-/

theorem composeMatrix {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin p → ℝ) : A.mulVec (B.mulVec x) = (A * B).mulVec x :=
  Matrix.mulVec_mulVec x A B

/-!
### 2.13 · All solutions from one solution

[Print · p. 33](books/Calculus.pdf#page=33)

Theorem 2.13. Let $`T\colon V\to W` be linear over a field and suppose $`T(p)=b`. Prove $`T(x)=b` if and only if $`x=p+z` for some $`z\in\ker T`.

Proof. Replace $`b` by $`T(p)`. By the equal-image criterion, the equation is equivalent to $`x-p\in\ker T`. Take $`z=x-p` to obtain the desired representation. Conversely, if $`x=p+z` with $`T(z)=0`, then additivity gives $`T(x)=T(p)+0=b`.

Reading note. The existential witness is the displacement from the particular solution. This is a vector in the domain.
-/

theorem allSolutions {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) (p x : V) (b : W) (hp : T p = b) :
    T x = b ↔ ∃ z ∈ LinearMap.ker T, x = p + z := by
  constructor
  · intro h
    exact ⟨x - p, (sameImage T x p).mp (h.trans hp.symm),
      by rw [add_comm, sub_add_cancel]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [map_add, LinearMap.mem_ker.mp hz, add_zero, hp]

/-!
### 2.14 · A system with one free parameter

[Print · p. 34](books/Calculus.pdf#page=34)

Example 2.14. Describe all real solutions of $`x+y+z=4` and $`2x-y+z=1`.

Solution. Subtract the first equation from the second. This gives $`x-2y=-3`, or $`x=2y-3`. Substitute into the first to obtain $`z=7-3y`. Thus $`y` is a free parameter. Inserting both expressions into the original system recovers $`4` and $`1`, so there are no further restrictions.

Reading note. Check the reverse implication as carefully as the forward one. It is the part that permits every real value of the parameter.
-/

theorem freeVariable (x y z : ℝ) :
    (x + y + z = 4 ∧ 2*x - y + z = 1) ↔
    (x = 2*y - 3 ∧ z = 7 - 3*y) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

end Course.C02

namespace Course.C03

/-!
## 3. Determinants and systems

[Illustration and contents · p. 35](books/Calculus.pdf#page=35) · [Practice](MathBooks/CalculusPractice/?chapter=3)

Think of the determinant as the signed volume of the parallelepiped spanned by the rows. It is linear in each row separately, vanishes on repeated rows and equals one on the identity. These rules predict how elementary row operations affect volume.

Reading note. Sliding the upper edge parallel to the base preserves the base and height. In coordinates the shear adds a multiple of one row to another.
-/

/-!
### 3.01 · A repeated row kills the determinant

[Print · p. 36](books/Calculus.pdf#page=36)

Lemma 3.01. Let $`A` be a square matrix over a field. If rows $`i` and $`j` coincide and $`i\ne j`, prove $`\det A=0`.

Proof. Number the rows and columns. In $`\det A=\sum_{\sigma}\operatorname{sgn}(\sigma)\prod_i A_{i,\sigma(i)}`, each permutation chooses one entry in every row and column. Its sign is $`(-1)^m`, where $`m` counts inversions. Pair each permutation with the permutation obtained by exchanging the columns selected for these two rows. The products are equal because the rows agree. The signs are opposite, and no permutation is paired with itself. Each pair sums to zero. This also works in characteristic two, where $`r+r=0` for every $`r`.

Reading note. Pairing terms uses opposite signs. The cancellation works in characteristic two as well, where each element is its own additive inverse.
-/

theorem repeated {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (i j : I) (h : i ≠ j) (e : A i = A j) :
    A.det = 0 :=
  Matrix.det_zero_of_row_eq h e

/-!
### 3.02 · Row replacement

[Print · p. 37](books/Calculus.pdf#page=37)

Theorem 3.02. Let $`A` be square over a field and $`i\ne j`. Replacing row $`i` by $`R_i+cR_j` leaves the determinant unchanged for every scalar $`c`.

Proof. Expand only the modified row using multilinearity. The first term is the original determinant. The second is $`c` times the determinant of a matrix having row $`j` in positions $`i` and $`j`. The repeated-row lemma makes this second term zero. The restriction on the indices is essential here.

Reading note. The row indices must differ. Otherwise the proposed operation scales the very row it is supposed to preserve.
-/

theorem shear {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (i j : I) (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A h c

/-!
### 3.03 · A three-point Vandermonde determinant

[Print · p. 38](books/Calculus.pdf#page=38)

Example 3.03. For real $`a,b,c`, evaluate the determinant whose rows are $`(1,t,t^2)` at $`t=a,b,c` in this order.

Solution. Subtract the first row from the second and third and expand along the first column. The remaining determinant has rows $`(b-a,b^2-a^2)` and $`(c-a,c^2-a^2)`. Extract $`b-a` and $`c-a`, leaving the factor $`(c+a)-(b+a)=c-b`. Factoring involves no division, so coincident points are covered too.

Reading note. The three factors correspond to the three possible pairs of equal nodes. Keep their order fixed to track the sign.
-/

theorem vandermonde (a b c : ℝ) :
    Matrix.det !![1,a,a^2; 1,b,b^2; 1,c,c^2] =
    (b-a)*(c-a)*(c-b) := by
  simp [Matrix.det_fin_three]
  ring

/-!
### 3.04 · The product law

[Print · p. 39](books/Calculus.pdf#page=39)

Theorem 3.04. For square matrices $`A,B` of the same size over a field, $`\det(AB)=\det A\det B`.

Proof. Each row of $`AB` is a linear combination of rows of $`B` with coefficients from one row of $`A`. Expand all rows. Repeated choices of rows from $`B` vanish. The remaining choices are permutations, contributing $`\det B` multiplied by their signs and the corresponding products of entries of $`A`. Summing these signed products gives $`\det A`.

Reading note. The determinant lands in the scalar field even though its arguments are matrices. This distinction matters for products.
-/

theorem productLaw {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A B : Matrix I I K) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-!
### 3.05 · The reciprocal determinant

[Print · p. 40](books/Calculus.pdf#page=40)

Theorem 3.05. If square matrices $`A,B` over a field satisfy $`AB=I`, prove $`\det B=(\det A)^{-1}`.

Proof. Apply the product law to get $`\det A\det B=\det I=1`. In particular $`\det A` cannot be zero. Dividing by it yields the reciprocal formula. The argument needs only the given product in one order, so no separate computation of $`BA` is needed.

Reading note. The assumption on $`AB` supplies the nonzero factor automatically. There is no independent nonsingularity premise.
-/

theorem reciprocal {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A B : Matrix I I K) (h : A * B = 1) : B.det = A.det⁻¹ := by
  have he : A.det * B.det = 1 := by rw [← productLaw, h, Matrix.det_one]
  exact (inv_eq_of_mul_eq_one_right he).symm

/-!
### 3.06 · Upper block triangular matrices

[Print · p. 41](books/Calculus.pdf#page=41)

Lemma 3.06. Over a field, a matrix with block rows $`(A,B)` and $`(0,D)`, where $`A,D` are square, has determinant $`\det A\det D`.

Proof. A nonzero term in the permutation expansion must assign every lower row to a right-hand column. Those rows use up all such columns. Hence the upper rows must use left-hand columns. Permutations within the two blocks can be chosen independently, and their signs multiply because no crossing between blocks occurs. The two sums factor.

Reading note. The rectangular upper-right block is unrestricted. Only the zero block below the diagonal forces the permutation choices.
-/

theorem upperBlock {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I K)
    (B : Matrix I J K) (D : Matrix J J K) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

/-!
### 3.07 · Does the determinant distribute over sums?

[Print · p. 42](books/Calculus.pdf#page=42)

Exercise 3.07. Test the proposed identity $`\det(A+B)=\det A+\det B` for square real matrices.

Hint. The counterexample uses a matrix identity of order two. Its determinant is one, whereas its trace is two.

Solution. Take $`A=B=I_2`. Both determinants are one, so the proposed right side equals two. But the sum is diagonal with entries $`2,2` and has determinant four. The discrepancy comes from scaling two rows at once. Linearity applies to one row while the other rows are held fixed.
-/

theorem notAdditive :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (A+B).det ≠ A.det + B.det := by
  refine ⟨1, 1, ?_⟩
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply]
  norm_num

/-!
### 3.08 · Squaring a sum

[Print · p. 43](books/Calculus.pdf#page=43)

Exercise 3.08. For any square matrices $`A,B` of the same size over a field, decide whether $`\det((A+B)^2)=(\det(A+B))^2`.

Hint. The power is outside a parenthesized matrix sum. Apply the product law before expanding any entries.

Solution. Put $`C=A+B`. The matrix square is $`CC`, so its determinant equals $`(\det C)(\det C)` by the product law. This is precisely the square of the determinant. At no point do we interchange the factors $`A` and $`B`, so the argument requires no commutativity between them.
-/

theorem squareSum {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A B : Matrix I I K) :
    ((A+B)^2).det = ((A+B).det)^2 := by
  rw [pow_two, productLaw, pow_two]

/-!
### 3.09 · A noncommuting pair

[Print · p. 44](books/Calculus.pdf#page=44)

Exercise 3.09. For square real matrices, must $`\det((A+B)^2)` equal $`\det(A^2+2AB+B^2)`?

Hint. Track the two orders of multiplication separately. The off-diagonal matrix units make the products occupy different diagonal entries.

Solution. Let $`A` have its only nonzero entry $`1` in position $`(1,2)` and let $`B` be its transpose. Both squares vanish. The sum interchanges the two coordinates, so its square is the identity with determinant one. But $`AB` has diagonal entries $`1,0` and zero off-diagonal entries. Thus $`2AB` has determinant zero. The missing term $`BA` matters.
-/

theorem wrongExpansion :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ((A+B)^2).det ≠ (A^2 + 2*A*B + B^2).det := by
  refine ⟨!![0,1; 0,0], !![0,0; 1,0], ?_⟩
  rw [squareSum]
  norm_num [pow_two, two_mul, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]

/-!
### 3.10 · Omitting mixed terms

[Print · p. 45](books/Calculus.pdf#page=45)

Exercise 3.10. Can one always replace $`\det((A+B)^2)` by $`\det(A^2+B^2)` for square matrices?

Hint. The previous example isolated order. This example keeps the matrices equal and isolates the effect of deleting both mixed terms.

Solution. Again take $`A=B=I_2` over the reals. The square of the sum is $`4I_2`, with determinant sixteen. The sum of the squares is $`2I_2`, with determinant four. Thus even a commuting pair can fail this identity, because the two mixed products have been lost.
-/

theorem missingTerms :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ((A+B)^2).det ≠ (A^2 + B^2).det := by
  refine ⟨1, 1, ?_⟩
  rw [squareSum]
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply]
  norm_num

/-!
### 3.11 · Three diagonal blocks

[Print · p. 46](books/Calculus.pdf#page=46)

Exercise 3.11. Let $`A,B,C` be square matrices over a common field, possibly of different sizes. Find the determinant of the block diagonal matrix with these three blocks.

Hint. The nested block construction records the order of the three groups of indices, including their possibly different sizes.

Solution. Group the first two diagonal blocks into one matrix $`D`. The upper block triangular formula gives $`\det D=\det A\det B` by setting the off-diagonal block to zero. Apply it again to the blocks $`D,C` and substitute. The resulting product is $`\det A\det B\det C`.
-/

theorem threeBlocks {K I J L : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (A : Matrix I I K) (B : Matrix J J K) (C : Matrix L L K) :
    (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 C).det =
      A.det * B.det * C.det := by
  rw [upperBlock, upperBlock]

/-!
### 3.12 · Transposition preserves the determinant

[Print · p. 47](books/Calculus.pdf#page=47)

Theorem 3.12. For every square matrix $`A` over a field, $`\det A^{\mathsf T}=\det A`.

Proof. In the determinant expansion for the transpose, a permutation $`\sigma` selects the product $`\prod_i A_{\sigma(i),i}`. Relabel with $`j=\sigma(i)` to obtain $`\prod_j A_{j,\sigma^{-1}(j)}`. A permutation and its inverse have equal sign, and inversion permutes the terms bijectively. This recovers the expansion for $`A`.

Reading note. Inverting the permutation interchanges the row and column descriptions of a term while keeping its sign.
-/

theorem transposeLaw {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) : A.transpose.det = A.det :=
  Matrix.det_transpose A

/-!
### 3.13 · The adjugate identity

[Print · p. 48](books/Calculus.pdf#page=48)

Theorem 3.13. For every square matrix $`A` over a field, let $`\operatorname{adj} A` be its transposed cofactor matrix. Show $`A\operatorname{adj} A=(\det A)I`.

Proof. The $`(i,j)` entry is the sum of entries from row $`i` multiplied by corresponding cofactors from row $`j`. For $`i=j` this is expansion along that row. For $`i\ne j` it computes the determinant after replacing row $`j` by row $`i`, since the cofactors omit the replaced row. That determinant vanishes by repetition.

Reading note. The cofactor matrix is transposed in the adjugate. This determines which row is replaced in the off-diagonal argument.
-/

theorem adjugateLaw {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) : A * A.adjugate = A.det • 1 :=
  Matrix.mul_adjugate A

/-!
### 3.14 · The numerator vector

[Print · p. 49](books/Calculus.pdf#page=49)

Lemma 3.14. For a square matrix $`A` over a field and a column $`b`, let $`d_i` be the determinant obtained by replacing column $`i` by $`b`. Prove $`Ad=(\det A)b`.

Proof. Expanding $`d_i` down the replaced column gives the sum of the entries of $`b` weighted by cofactors of column $`i` of $`A`. Those cofactors are row $`i` of the adjugate, so $`d=(\operatorname{adj} A)b`. Multiply by $`A` and use the adjugate identity. No division was needed.

Reading note. This stage of Cramer's rule still makes sense for a singular matrix. The next stage is where division enters.
-/

theorem numerator {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (b : I → K) :
    A.mulVec (fun i => (A.updateCol i b).det) = A.det • b := by
  simpa only [← Matrix.cramer_apply] using Matrix.mulVec_cramer A b

/-!
### 3.15 · Cramer's rule with uniqueness

[Print · p. 50](books/Calculus.pdf#page=50)

Theorem 3.15. Suppose $`\det A\ne0` for a square matrix over a field. For every $`b`, the solutions of $`Ax=b` are exactly the vector $`x=(\det A)^{-1}d` where $`d_i=\det A_i(b)` and $`A_i(b)` replaces column $`i` by $`b`.

Proof. The numerator identity gives $`Ad=(\det A)b`. Divide by the nonzero determinant to obtain a solution. Any difference of solutions belongs to the kernel of $`A`. A nontrivial kernel would give a nontrivial linear relation among its columns, forcing a zero determinant by multilinearity and alternation. Therefore the difference vanishes and the formula gives the unique solution.

Reading note. The proof uses injectivity to compare two candidate vectors after applying $`A`. The nonzero determinant justifies that comparison.
-/

theorem cramerUnique {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (h : A.det ≠ 0) (b x : I → K) :
    A.mulVec x = b ↔
      x = A.det⁻¹ • (fun i => (A.updateCol i b).det) := by
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))
  rw [← inj.eq_iff (a := x), Matrix.mulVec_smul, numerator,
    inv_smul_smul₀ h]

end Course.C03

namespace Course.C04

/-!
## 4. Eigenvectors and similarity

[Illustration and contents · p. 51](books/Calculus.pdf#page=51) · [Practice](MathBooks/CalculusPractice/?chapter=4)

An eigenvector is a nonzero vector that an operator simply scales. A basis of eigenvectors turns the action into independent scalar multiplications. To detect candidate scalars, this chapter uses the monic convention $`p_A(t)=\det(tI-A)`.

Reading note. Swapping two coordinates preserves the diagonal pointwise. On the other diagonal it reverses each vector.
-/

/-!
### 4.01 · A nonzero direction determines its eigenvalue

[Print · p. 52](books/Calculus.pdf#page=52)

Lemma 4.01. An eigenvector of an endomorphism $`T` over a field is a nonzero vector $`v` with $`T(v)=av`. Show that if $`v` is an eigenvector for $`a` and $`b`, then $`a=b`.

Proof. Both scalar multiples are equal to the same image. Subtract them to obtain $`(a-b)v=0`. Since $`v` is nonzero and the scalars form a field, $`a-b=0`. This cancellation also explains the exclusion of zero in the definition, since every scalar satisfies the equation at zero.

Reading note. The nonzero condition is part of the eigenvector predicate, so it need not appear as a separate assumption.
-/

theorem uniqueValue {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (a b : K) (v : V)
    (ha : T.HasEigenvector a v) (hb : T.HasEigenvector b v) : a = b := by
  have h : (a-b) • v = 0 := by
    rw [sub_smul, ← ha.apply_eq_smul, ← hb.apply_eq_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right ha.2)

/-!
### 4.02 · A coordinate swap

[Print · p. 53](books/Calculus.pdf#page=53)

Example 4.02. Classify the real eigenpairs of $`T(x,y)=(y,x)`. Assume $`(x,y)\ne(0,0)` and let $`a` be a candidate eigenvalue.

Solution. The equations are $`y=ax` and $`x=ay`. If $`x=0`, the first forces $`y=0`, which is excluded. Thus $`x=a^2x` gives $`a^2=1`. The two possibilities are $`a=1` with $`y=x` and $`a=-1` with $`y=-x`. Substitution verifies both families.

Reading note. The formal equivalence classifies all solutions, including verification that the two listed families really work.
-/

theorem swap (a x y : ℝ) (hv : (x,y) ≠ (0,0)) :
    (y = a*x ∧ x = a*y) ↔
    (a = 1 ∧ y = x) ∨ (a = -1 ∧ y = -x) := by
  constructor
  · rintro ⟨hy,hx⟩
    have ne : x ≠ 0 := by
      intro h
      exact hv (by simp [hy,h])
    have h : (a-1)*(a+1)*x = 0 := by rw [hy] at hx; linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ne) with h|h
    · left
      exact ⟨by linarith, by rw [hy, show a = 1 by linarith, one_mul]⟩
    · right
      exact ⟨by linarith, by rw [hy, show a = -1 by linarith, neg_one_mul]⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

/-!
### 4.03 · Distinct eigenvalues give independence

[Print · p. 54](books/Calculus.pdf#page=54)

Theorem 4.03. For an endomorphism $`T` over a field $`K`, let $`S` be any set of scalars. Choose an eigenvector $`v_a` for each $`a\in S`. The family $`(v_a)_{a\in S}` is linearly independent.

Proof. Suppose there is a nontrivial finite relation, and choose one with the fewest nonzero coefficients. It has at least two terms because eigenvectors are nonzero. For one index $`b` in it, apply $`T-bI`. The $`b` term disappears, and the other coefficients are multiplied by nonzero scalars $`a-b`. This gives a shorter nontrivial relation, a contradiction.

Reading note. The indexing set may be infinite. Linear independence tests only relations with finite support.
-/

theorem distinctIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (T : Module.End K V)
    (S : Set K) (v : S → V) (h : ∀ a : S, T.HasEigenvector a (v a)) :
    LinearIndependent K v :=
  T.eigenvectors_linearIndependent S v h

/-!
### 4.04 · Rescaling the operator

[Print · p. 55](books/Calculus.pdf#page=55)

Exercise 4.04. If $`a` is an eigenvalue of $`T` over a field and $`c` is any scalar, prove that $`ca` is an eigenvalue of $`cT`.

Hint. Rescaling changes the operator and its eigenvalue but leaves the chosen vector available as a witness.

Solution. Choose a nonzero $`v` satisfying $`Tv=av`. Evaluating the scaled map at $`v` gives $`c(Tv)=c(av)=(ca)v`. The same witness stays nonzero even when $`c=0`, so no exception is needed for the zero operator.
-/

theorem rescale {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (a c : K) (h : T.HasEigenvalue a) :
    (c • T).HasEigenvalue (c*a) := by
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
  rw [LinearMap.smul_apply, hv.apply_eq_smul, smul_smul]

/-!
### 4.05 · A shared eigenvector

[Print · p. 56](books/Calculus.pdf#page=56)

Exercise 4.05. Suppose $`S,T` are endomorphisms over a field and $`v` is an eigenvector of both with respective eigenvalues $`a,b`. What does $`cS+dT` do to $`v`?

Hint. The same vector must satisfy both eigenvector equations. Two unrelated eigenvectors would give no such formula for their sum of images.

Solution. Compute $`(cS+dT)v=c(av)+d(bv)=(ca+db)v` by the definitions of scaling and addition of maps. The vector remains nonzero, making it an eigenvector for $`ca+db`. This uses the shared eigenvector assumption and does not require the operators to commute.
-/

theorem shared {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S T : Module.End K V) (v : V) (a b c d : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (c • S + d • T).HasEigenvector (c*a+d*b) v := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hs.2⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hs.apply_eq_smul,
    ht.apply_eq_smul, smul_smul, add_smul]

/-!
### 4.06 · Powers preserve an eigenvector

[Print · p. 57](books/Calculus.pdf#page=57)

Theorem 4.06. If $`T` is an endomorphism over a field and $`v` is an eigenvector with eigenvalue $`a`, then for each integer $`n\ge0`, $`v` is an eigenvector of $`T^n` with eigenvalue $`a^n`.

Proof. At $`n=0`, the identity operator fixes $`v`, and $`a^0=1`. Assuming $`T^nv=a^nv`, apply $`T` once more. By linearity this gives $`a^nT(v)=a^nav=a^{n+1}v`. The witness is the same nonzero vector at every stage, including when $`a=0`.

Reading note. At exponent zero the operator power is the identity. Excluding that case would needlessly weaken the statement.
-/

theorem powers {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (v : V) (a : K) (h : T.HasEigenvector a v)
    (n : ℕ) : (T^n).HasEigenvector (a^n) v :=
  ⟨Module.End.mem_eigenspace_iff.mpr (h.pow_apply n), h.2⟩

/-!
### 4.07 · Recovering a signed square root

[Print · p. 58](books/Calculus.pdf#page=58)

Exercise 4.07. Let $`T` be a real linear endomorphism. If $`a^2` is an eigenvalue of $`T^2`, prove that $`a` or $`-a` is an eigenvalue of $`T`.

Hint. The case split decides whether the newly constructed vector may serve as an eigenvector. The zero case already supplies the other possibility.

Solution. Choose $`v\ne0` with $`T^2v=a^2v` and form $`w=Tv-av`. If $`w=0`, then $`Tv=av` gives the first alternative. Otherwise $`Tw=a^2v-aTv=-aw`. The nonzero vector $`w` establishes the second alternative. There was no division by $`a`, so the argument includes $`a=0`.
-/

theorem signedRoot {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (a : ℝ) (h : (T^2).HasEigenvalue (a^2)) :
    T.HasEigenvalue a ∨ T.HasEigenvalue (-a) := by
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  by_cases z : T v - a • v = 0
  · left
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp z), hv.2⟩
  · right
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := T v - a • v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, z⟩
    have hh := hv.apply_eq_smul
    rw [pow_two, mul_apply_eq_comp] at hh
    rw [map_sub, map_smul, hh]
    module

/-!
### 4.08 · The eigenvalue test

[Print · p. 59](books/Calculus.pdf#page=59)

Theorem 4.08. For a square matrix $`A` over a field $`K`, define $`p_A(t)=\det(tI-A)`. Then $`p_A(a)=0` exactly when some nonzero column $`v` over $`K` satisfies $`Av=av`.

Proof. The determinant vanishes precisely when the columns of $`aI-A` are linearly dependent. The coefficients in such a relation form a nonzero column $`v` with $`(aI-A)v=0`. Rearranging yields $`Av=av`. In reverse, an eigenvector supplies the nontrivial relation and hence forces the determinant to vanish.

Reading note. Evaluation turns a polynomial into a scalar. The right side turns that scalar equation into a nonzero vector witness.
-/

theorem rootTest {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (a : K) :
    A.charpoly.eval a = 0 ↔ ∃ v ≠ 0, A.mulVec v = a • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, eq_comm (a := a • _)]

/-!
### 4.09 · Degree and leading coefficient

[Print · p. 60](books/Calculus.pdf#page=60)

Theorem 4.09. For a square matrix $`A` of order $`n` over a field, the characteristic polynomial $`p_A(t)=\det(tI-A)` is monic of degree $`n`.

Proof. Each product in the determinant has $`n` factors of degree at most one. A term of degree $`n` requires selecting a copy of $`t` in every row, possible only on the diagonal. The identity permutation has positive sign, so this gives $`t^n` with coefficient one. When $`n=0`, the empty determinant is one.

Reading note. A degree calculation alone does not determine the leading coefficient. The conjunction records both pieces of information.
-/

theorem degreeAndLead {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) :
    A.charpoly.natDegree = Fintype.card I ∧ A.charpoly.Monic :=
  ⟨A.charpoly_natDegree_eq_dim, A.charpoly_monic⟩

/-!
### 4.10 · Trace and determinant in dimension two

[Print · p. 61](books/Calculus.pdf#page=61)

Example 4.10. For a two-by-two matrix $`A` over a field, express $`p_A(t)` in terms of its trace, the sum of its diagonal entries, and its determinant.

Solution. Write the rows as $`(a,b)` and $`(c,d)`. The diagonal entries of $`tI-A` are $`t-a,t-d` while the other entries are $`-b,-c`. The determinant becomes $`(t-a)(t-d)-bc=t^2-(a+d)t+ad-bc`, hence $`p_A(t)=t^2-(\operatorname{tr} A)t+\det A`.

Reading note. The polynomial constructor for constants embeds scalar entries into the same ring as the indeterminate.
-/

theorem twoByTwo {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.charpoly = Polynomial.X^2 - Polynomial.C A.trace * Polynomial.X
      + Polynomial.C A.det :=
  A.charpoly_fin_two

/-!
### 4.11 · The next coefficient

[Print · p. 62](books/Calculus.pdf#page=62)

Theorem 4.11. For a square matrix $`A` of positive order $`n` over a field, the coefficient of $`t^{n-1}` in $`\det(tI-A)` is $`-\operatorname{tr}A`.

Proof. A nonidentity permutation moves at least two indices. Its product therefore lacks at least two possible factors of $`t` and contributes nothing at degree $`n-1`. In the diagonal product choose one entry $`-A_{ii}` and $`n-1` copies of $`t`. Summing over the exceptional index gives the negative trace.

Reading note. The nonempty index type prevents natural-number subtraction from silently replacing a negative exponent by zero.
-/

theorem traceCoefficient {K I : Type*} [Field K] [Fintype I]
    [DecidableEq I] [Nonempty I] (A : Matrix I I K) :
    A.charpoly.coeff (Fintype.card I - 1) = -A.trace := by
  rw [A.trace_eq_neg_charpoly_coeff, neg_neg]

/-!
### 4.12 · Cyclic invariance of trace

[Print · p. 63](books/Calculus.pdf#page=63)

Exercise 4.12. Show that $`\operatorname{tr}(AB)=\operatorname{tr}(BA)` for square matrices of the same size over a field.

Hint. Scalar multiplication commutes inside the double sum. This allows cyclic exchange without assuming that matrices commute.

Solution. Summing the diagonal entries of $`AB` gives $`\sum_i\sum_j A_{ij}B_{ji}`. Interchange the two finite sums and commute the individual scalar factors to obtain $`\sum_j\sum_i B_{ji}A_{ij}`. This is exactly the trace of $`BA`. The argument does not assert that the two matrix products coincide.
-/

theorem cyclicTrace {K I : Type*} [Field K] [Fintype I]
    (A B : Matrix I I K) : (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

/-!
### 4.13 · Similarity preserves the characteristic polynomial

[Print · p. 64](books/Calculus.pdf#page=64)

Theorem 4.13. For square matrices $`A,P,Q` of the same size over a field with $`PQ=I`, show that $`QAP` and $`A` have the same characteristic polynomial.

Proof. Since $`PQ=I`, $`P` is onto. In finite dimension it is injective, so $`P(QP-I)=0` implies $`QP=I`. Regard the matrices as constant matrices over the polynomial ring $`K[t]`. Then $`tI-QAP=Q(tI-A)P`. Multiplicativity of the determinant gives the same polynomial because $`\det Q\det P=1`. The Lean proof uses the equivalent route of cycling the factors $`QA` and $`P` inside the characteristic polynomial.

Reading note. A one-sided inverse suffices here. Cycling the product places $`P` next to $`Q` in the order given by the hypothesis.
-/

theorem similar {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A P Q : Matrix I I K) (h : P * Q = 1) :
    (Q * A * P).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, h, one_mul]

/-!
### 4.14 · The polynomial of a diagonalizable matrix

[Print · p. 65](books/Calculus.pdf#page=65)

Theorem 4.14. Let $`A,P,Q` be square over a field, $`PQ=I` and $`QAP=\operatorname{diag}(d_i)`. Show $`p_A(t)=\prod_i(t-d_i)`.

Proof. Similarity first replaces $`A` by the diagonal matrix without changing its polynomial. Subtracting that matrix from $`tI` leaves a diagonal matrix whose entries are $`t-d_i`. Its determinant is the product of those entries. This factorization also works when the same diagonal entry occurs several times.

Reading note. The product ranges over diagonal positions. Equal entries still contribute separate factors.
-/

theorem diagonalized {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A P Q : Matrix I I K) (d : I → K) (h : P * Q = 1)
    (hd : Q * A * P = Matrix.diagonal d) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
  rw [← similar A P Q h, hd, Matrix.charpoly_diagonal]

end Course.C04

namespace Course.C05

/-!
## 5. Symmetry and quadratic forms

[Illustration and contents · p. 66](books/Calculus.pdf#page=66) · [Practice](MathBooks/CalculusPractice/?chapter=5)

A self-adjoint operator satisfies $`\langle Tx,y\rangle=\langle x,Ty\rangle`. This identity connects an algebraic property of a map to the geometry of its eigenvectors. A quadratic form records the value of $`\langle Tx,x\rangle` along each direction.

Reading note. The principal axes of a positive definite quadratic form are eigenvector directions. In an orthonormal eigenbasis the mixed term disappears.
-/

/-!
### 5.01 · Reading an eigenvalue from one vector

[Print · p. 67](books/Calculus.pdf#page=67)

Lemma 5.01. Let $`T` be linear on a real inner product space, $`x\ne0`, and $`Tx=ax`. Then $`a=\langle Tx,x\rangle/\langle x,x\rangle`.

Proof. Take the inner product of the eigenvector equation with $`x`. Real bilinearity gives $`\langle Tx,x\rangle=a\langle x,x\rangle`. Positive definiteness makes the factor $`\langle x,x\rangle` strictly positive, so dividing recovers $`a`. The formula uses only the chosen eigenvector and works even when $`T` has no eigenbasis.

Reading note. Positive definiteness is used before any cancellation. It converts a condition on the vector into a condition on the denominator.
-/

theorem eigenRatio {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) (x : E) (a : ℝ)
    (hx : x ≠ 0) (he : T x = a • x) :
    a = inner ℝ (T x) x / inner ℝ x x := by
  rw [he, real_inner_smul_left, eq_div_iff (real_inner_self_pos.mpr hx).ne']

/-!
### 5.02 · A scalar multiple of the identity

[Print · p. 68](books/Calculus.pdf#page=68)

Exercise 5.02. Show that $`T(x)=cx` is symmetric for every real $`c` on a real inner product space. Symmetry means $`\langle Tx,y\rangle=\langle x,Ty\rangle` for all $`x,y`.

Hint. Symmetry is a statement about two arbitrary test vectors. Keeping both visible prevents confusing it with a norm identity.

Solution. For any two vectors $`x,y`, take the scalar out of the first slot to obtain $`\langle cx,y\rangle=c\langle x,y\rangle`. Taking it out of the second slot gives exactly the same expression for $`\langle x,cy\rangle`. The real scalar assumption matters because a complex inner product conjugates the scalar in one slot.
-/

theorem scalarSymmetric (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    (c • (LinearMap.id : E →ₗ[ℝ] E)).IsSymmetric := by
  intro x y
  change inner ℝ (c • x) y = inner ℝ x (c • y)
  rw [real_inner_smul_left, real_inner_smul_right]

/-!
### 5.03 · Real combinations of Hermitian maps

[Print · p. 69](books/Calculus.pdf#page=69)

Exercise 5.03. Take the case $`V=E`, so both Hermitian maps $`S,T` act on the whole complex inner product space. For real $`a,b` prove that $`aS+bT` is Hermitian. Here Hermitian means $`\langle Sx,y\rangle=\langle x,Sy\rangle` for every pair.

Hint. The coefficients are real even though the space is complex. The two conjugation checks express this restriction.

Solution. Expand $`\langle(aS+bT)x,y\rangle` by additivity. The coefficients emerge conjugated in Lean's first slot, but conjugation fixes both real coefficients. Move $`S` and $`T` individually across the inner product by the two assumptions. Reassemble the result as $`\langle x,(aS+bT)y\rangle` using linearity in the second slot.

Scope. Complex endomorphisms on the whole space, with real coefficients.
-/

theorem hermitianCombination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S T : E →ₗ[ℂ] E)
    (hs : S.IsSymmetric) (ht : T.IsSymmetric) (a b : ℝ) :
    ((a : ℂ) • S + (b : ℂ) • T).IsSymmetric :=
  (hs.smul (by simp : (starRingEnd ℂ) (a : ℂ) = a)).add
    (ht.smul (by simp : (starRingEnd ℂ) (b : ℂ) = b))

/-!
### 5.04 · Why the order matters

[Print · p. 70](books/Calculus.pdf#page=70)

Exercise 5.04. Take $`V=E` so the Hermitian endomorphisms $`S,T` on a complex inner product space can be composed. If $`ST=TS`, prove that $`ST` is Hermitian.

Hint. Check where the commutation assumption is consumed. It restores the original product order after taking the adjoint.

Solution. Starting from $`\langle S(Tx),y\rangle`, transfer $`S` to the second slot. Transfer $`T` in the same way to get $`\langle x,T(Sy)\rangle`. The order of the factors has reversed. Commutation now identifies this expression with $`\langle x,S(Ty)\rangle`, as required.

Scope. Commuting complex endomorphisms on the whole space.
-/

theorem hermitianProduct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S T : E →ₗ[ℂ] E)
    (hs : S.IsSymmetric) (ht : T.IsSymmetric) (hc : Commute S T) :
    (S * T).IsSymmetric :=
  hs.mul_of_commute ht hc

/-!
### 5.05 · Reality of the quadratic value

[Print · p. 71](books/Calculus.pdf#page=71)

Lemma 5.05. Let $`T` be a Hermitian endomorphism on a complex inner product space. Then $`\langle Tx,x\rangle` has imaginary part zero for every vector $`x`.

Proof. Put $`y=x` in the Hermitian identity. The two sides are $`\langle Tx,x\rangle` and $`\langle x,Tx\rangle`, which are complex conjugates. Consequently the imaginary part equals its own negative. Since twice a real number vanishes only when the number is zero, the value is real.

Reading note. Having zero imaginary part makes a complex scalar real without changing the ambient field.
-/

theorem realQuadratic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E)
    (ht : T.IsSymmetric) (x : E) :
    (inner ℂ (T x) x).im = 0 :=
  ht.im_inner_apply_self x

/-!
### 5.06 · Real eigenvalues of a Hermitian map

[Print · p. 72](books/Calculus.pdf#page=72)

Theorem 5.06. Every eigenvalue $`z` of a Hermitian endomorphism on a complex inner product space satisfies $`\overline z=z`.

Proof. Choose a nonzero eigenvector $`x`. By the Hermitian identity $`\langle zx,x\rangle=\langle x,zx\rangle`. Using the convention that the first slot is conjugate linear, this becomes $`\overline z\langle x,x\rangle=z\langle x,x\rangle`. The common factor is positive, so cancellation proves the result. Lean invokes this argument through Mathlib's spectral theory.

Reading note. Conjugation fixes precisely the real scalars inside the complex numbers. This formulation avoids introducing a separate real-valued eigenvalue.
-/

theorem realSpectrum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (ht : T.IsSymmetric)
    (z : ℂ) (hz : Module.End.HasEigenvalue T z) :
    (starRingEnd ℂ) z = z :=
  ht.conj_eigenvalue_eq_self hz

/-!
### 5.07 · Orthogonality for distinct eigenvalues

[Print · p. 73](books/Calculus.pdf#page=73)

Theorem 5.07. Suppose $`T` is symmetric on a real inner product space, $`Tx=ax`, $`Ty=by` and $`a\ne b`. Then $`\langle x,y\rangle=0`, even if either vector vanishes.

Proof. Insert the two eigenvector equations in the symmetry identity $`\langle Tx,y\rangle=\langle x,Ty\rangle`. Pulling out the real scalars gives $`a\langle x,y\rangle=b\langle x,y\rangle`. Subtract and factor to find $`(a-b)\langle x,y\rangle=0`. Since $`a-b` is nonzero, the second factor vanishes.

Reading note. The only factor that can vanish in the final product is the inner product, since the eigenvalues differ.
-/

theorem distinctOrthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) (ht : T.IsSymmetric)
    (a b : ℝ) (x y : E) (hx : T x = a • x) (hy : T y = b • y)
    (hne : a ≠ b) : inner ℝ x y = 0 := by
  have h := ht x y
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at h
  exact (mul_eq_zero.mp (show (a-b) * inner ℝ x y = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-!
### 5.08 · Diagonalization in an orthonormal basis

[Print · p. 74](books/Calculus.pdf#page=74)

Theorem 5.08. A symmetric endomorphism $`T` of an $`n`-dimensional real inner product space admits an orthonormal basis $`(e_i)` with $`Te_i=d_i e_i` and $`d_i` in decreasing order, allowing ties.

Proof. The zero-dimensional case has the empty basis. Otherwise the unit sphere is closed and bounded in finite dimension, hence compact. The continuous quadratic form attains its maximum there, say at $`u`. For $`v\perp u`, its value on the normalized vector $`u+tv` is $`(\langle Tu,u\rangle+2t\langle Tu,v\rangle+t^2\langle Tv,v\rangle)/(1+t^2\|v\|^2)`. At zero its derivative must vanish. Thus $`Tu` is perpendicular to every such $`v`, so $`Tu` is parallel to $`u`. For $`w\perp u`, $`\langle Tw,u\rangle=\langle w,Tu\rangle=0`. The restriction to this invariant complement is symmetric in dimension $`n-1`. Adjoin $`u` to the basis given by induction. Reorder by eigenvalue. Lean uses Mathlib's ordered spectral basis.

Reading note. The existential output packages a basis with a scalar attached to each index. It does not require distinct eigenvalues.
-/

theorem spectralBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (ht : T.IsSymmetric) (n : ℕ) (hn : Module.finrank ℝ E = n) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (d : Fin n → ℝ),
      Antitone d ∧ ∀ i, T (e i) = d i • e i := by
  refine ⟨ht.eigenvectorBasis hn, ht.eigenvalues hn,
    ht.eigenvalues_antitone hn, fun i => ?_⟩
  simp

/-!
### 5.09 · A rotation specified by two coefficients

[Print · p. 75](books/Calculus.pdf#page=75)

Example 5.09. For real $`c,s` satisfying $`c^2+s^2=1`, the map $`(x,y)\mapsto(cx-sy,sx+cy)` preserves the squared Euclidean norm.

Solution. Expand the two squares of the image coordinates. Their mixed terms $`-2csxy` and $`2scxy` cancel. The coefficient of both $`x^2` and $`y^2` is $`c^2+s^2`. Substituting its value gives the original squared length. No division by $`c` or $`s` occurs, so quarter turns are included.

Reading note. The identity $`c^2+s^2=1` replaces the need to choose an angle. The calculation is algebraic throughout.
-/

theorem planeRotation (c s x y : ℝ) (h : c^2 + s^2 = 1) :
    (c*x-s*y)^2 + (s*x+c*y)^2 = x^2 + y^2 := by
  calc
    _ = (c^2+s^2)*(x^2+y^2) := by ring
    _ = _ := by rw [h, one_mul]

/-!
### 5.10 · Removing a mixed term

[Print · p. 76](books/Calculus.pdf#page=76)

Example 5.10. For $`Q(x,y)=3x^2+4xy+3y^2`, put $`u=(x+y)/\sqrt2` and $`v=(x-y)/\sqrt2`. Then $`Q(x,y)=5u^2+v^2` for all real $`x,y`.

Solution. Both denominators become $`2` upon squaring. Combine the two numerators to obtain $`5(x+y)^2+(x-y)^2=6x^2+8xy+6y^2`. Dividing by two gives $`Q`. The sum and difference directions are perpendicular, and the normalization is what makes the diagonal coefficients equal to the eigenvalues.

Reading note. The denominators come from normalizing the two orthogonal directions. Squaring removes the square roots.
-/

theorem sumDifference (x y : ℝ) :
    3*x^2 + 4*x*y + 3*y^2 =
    5*((x+y)/Real.sqrt 2)^2 + ((x-y)/Real.sqrt 2)^2 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-!
### 5.11 · Sharp bounds on a circle

[Print · p. 77](books/Calculus.pdf#page=77)

Exercise 5.11. On $`x^2+y^2=1` bound $`Q=3x^2+4xy+3y^2` between $`1` and $`5`. Characterize equality at both ends.

Hint. Each extremal value has its own equality condition. Compare those directions with the two coordinates in the preceding diagonalization.

Solution. Subtract the circle equation once from $`Q` to get $`Q-1=2(x+y)^2`. Subtract $`Q` from five times the circle equation to get $`5-Q=2(x-y)^2`. Both differences are nonnegative. They vanish precisely on $`x=-y` and $`x=y` respectively, lines that both meet the unit circle.
-/

theorem circleBounds (x y : ℝ) (h : x^2+y^2 = 1) :
    let q := 3*x^2+4*x*y+3*y^2
    1 ≤ q ∧ q ≤ 5 ∧ (q = 1 ↔ x = -y) ∧ (q = 5 ↔ x = y) := by
  dsimp
  have l : 3*x^2+4*x*y+3*y^2-1 = 2*(x+y)^2 := by linarith
  have u : 5-(3*x^2+4*x*y+3*y^2) = 2*(x-y)^2 := by linarith
  refine ⟨by nlinarith [sq_nonneg (x+y)], by nlinarith [sq_nonneg (x-y)],
    ?_, ?_⟩
  · rw [← sub_eq_zero, l]
    simp [add_eq_zero_iff_eq_neg]
  · rw [eq_comm, ← sub_eq_zero, u]
    simp [sub_eq_zero]

/-!
### 5.12 · Real eigenvalues of an isometry

[Print · p. 78](books/Calculus.pdf#page=78)

Exercise 5.12. A real orthogonal matrix acts as a norm-preserving linear map. Show that any real eigenvalue $`a` of such a map is $`1` or $`-1`.

Hint. Cancel the norm of the eigenvector only after using its nonzero hypothesis. The conclusion concerns real eigenvalues.

Solution. Since $`A^\top A=I`, we have $`\|Ax\|^2=x^\top A^\top Ax=\|x\|^2`. Choose an eigenvector $`x\ne0`. Taking lengths in $`Tx=ax` yields $`\|x\|=|a|\|x\|`, since $`T` preserves lengths. Divide by the nonzero norm to obtain $`|a|=1`. The two possibilities for a real number of absolute value one are $`1` and $`-1`. The argument extends to normed real spaces.

Scope. Norm-preserving action and a real eigenvalue.
-/

theorem isometrySign {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →ₗ[ℝ] E) (ht : ∀ x, ‖T x‖ = ‖x‖)
    (x : E) (hx : x ≠ 0) (a : ℝ) (he : T x = a • x) :
    a = 1 ∨ a = -1 := by
  have h := ht x
  rw [he, norm_smul, Real.norm_eq_abs] at h
  apply (abs_eq zero_le_one).mp
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h.trans (one_mul _).symm)

end Course.C05

namespace Course.C06

/-!
## 6. Linear differential equations

[Illustration and contents · p. 79](books/Calculus.pdf#page=79) · [Practice](MathBooks/CalculusPractice/?chapter=6)

A differential equation constrains a function through its derivatives. For $`y'=ay+g(t)`, the product rule suggests multiplying by $`e^{-at}`. The term containing $`ay` then cancels, leaving a derivative we can integrate. Initial data determine the remaining constant.

Reading note. Solutions of $`y'=y` with different initial heights separate as time increases. Multiplication by $`e^{-t}` restores each initial height.
-/

/-!
### 6.01 · A building block for constant coefficients

[Print · p. 80](books/Calculus.pdf#page=80)

Lemma 6.01. For real $`a` the function $`u(t)=e^{at}` satisfies $`u'(t)=au(t)` everywhere.

Proof. The inner linear map $`t\mapsto at` has derivative $`a`. The outer exponential has derivative equal to its own value. The chain rule gives $`e^{at}a`, which equals $`ae^{at}`. Writing the derivative in this order makes the coefficient of the differential equation visible.

Reading note. The chain rule contributes the constant multiplier $`a`. The formal derivative includes both existence and the proposed value.
-/

theorem expMode (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (a*s)) (a*Real.exp (a*t)) t := by
  exact ((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)

/-!
### 6.02 · The integrating factor identity

[Print · p. 81](books/Calculus.pdf#page=81)

Theorem 6.02. At a real point $`t`, suppose $`y'=ay+b` and $`A'=a`, with all quantities real. Then $`(ye^{-A})'(t)=b e^{-A(t)}`. Here $`a,b` may be the values of variable coefficients at $`t`.

Proof. Differentiate the exponential by the chain rule to get $`-ae^{-A(t)}`. The product rule now gives $`(ay(t)+b)e^{-A(t)}-ay(t)e^{-A(t)}`. Cancellation leaves the forcing term multiplied by the integrating factor. Choosing a negative exponent is what makes the two terms in $`y(t)` cancel.

Reading note. The product rule creates two terms with opposite factors involving $`a`. Their cancellation is the purpose of the integrating factor.
-/

theorem factor (y A : ℝ → ℝ) (t a b : ℝ)
    (hy : HasDerivAt y (a*y t+b) t) (ha : HasDerivAt A a t) :
    HasDerivAt (fun s => y s * Real.exp (-(A s)))
      (b * Real.exp (-(A t))) t :=
  (hy.mul ha.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)

/-!
### 6.03 · An invariant on the whole line

[Print · p. 82](books/Calculus.pdf#page=82)

Lemma 6.03. If a real function $`f` has derivative zero at every real point, then $`f(t)=f(0)` for all $`t`.

Proof. If $`t=0` the two values coincide. Otherwise apply the mean value theorem between $`0` and $`t`, ordering the endpoints first. Differentiability implies continuity at both endpoints. The secant slope is a derivative at some intermediate point, hence zero. Multiplying by the nonzero interval length yields the claim.

Reading note. The derivative assumption holds throughout every segment joining zero to a target point. A statement at one point would be insufficient.
-/

theorem invariant (f : ℝ → ℝ) (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0

/-!
### 6.04 · Classifying proportional growth

[Print · p. 83](books/Calculus.pdf#page=83)

Theorem 6.04. Every real solution of $`y'=ay` on the entire real line, for constant $`a`, satisfies $`y(t)=y(0)e^{at}` at every $`t`.

Proof. Use $`A(t)=at` and $`b=0` in the integrating factor identity. The product $`y(t)e^{-at}` has zero derivative, hence its value is always $`y(0)e^0=y(0)`. Multiply through by $`e^{at}`. The exponentials cancel because $`e^{-at}` is the reciprocal of the positive number $`e^{at}`.

Reading note. The invariant fixes the constant by evaluating at zero, where the exponential factor equals one.
-/

theorem growth (y : ℝ → ℝ) (a : ℝ)
    (h : ∀ t, HasDerivAt y (a*y t) t) (t : ℝ) :
    y t = y 0 * Real.exp (a*t) := by
  have hh (s : ℝ) :
      HasDerivAt (fun r => y r * Real.exp (-(a*r))) 0 s := by
    simpa using factor y (fun r => a*r) s a 0
      (by simpa using h s) (by simpa using (hasDerivAt_id' s).const_mul a)
  have he := invariant _ hh t
  simpa [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_ne_zero _)]
    using he

/-!
### 6.05 · Doubling twice

[Print · p. 84](books/Calculus.pdf#page=84)

Exercise 6.05. Use the model defined for every real time, with initial time zero. A quantity $`y` grows at a constant proportional rate, $`y'=ay`. Its value at time $`1` is twice its initial value. Find its value and net increase at time $`2`.

Hint. Using the model twice at equal time increments avoids solving for the growth constant.

Solution. The growth formula gives $`y(2)=y(0)e^{2a}=y(0)e^ae^a=y(1)e^a`. Substitute the doubling condition to obtain $`2y(0)e^a=2y(1)=4y(0)`. Subtract the initial amount to get $`3y(0)`. This calculation also works for an initial amount of zero because it never divides by $`y(0)`.

Scope. Growth model with real time, initial time zero and unit doubling time.
-/

theorem doubling (y : ℝ → ℝ) (a : ℝ)
    (h : ∀ t, HasDerivAt y (a*y t) t) (hd : y 1 = 2*y 0) :
    y 2 = 4*y 0 ∧ y 2-y 0 = 3*y 0 := by
  have h1 := growth y a h 1
  rw [mul_one, hd] at h1
  have h2 := growth y a h 2
  rw [mul_two, Real.exp_add, ← mul_assoc, ← h1, mul_assoc, ← h1] at h2
  constructor <;> linarith

/-!
### 6.06 · Subtracting two forced solutions

[Print · p. 85](books/Calculus.pdf#page=85)

Theorem 6.06. If real functions $`y,z` solve $`y'=ay+f` and $`z'=az+f` everywhere on $`\mathbb R` for constant $`a`, then $`y(t)-z(t)=(y(0)-z(0))e^{at}`.

Proof. The same input $`f(t)` appears in both equations. Subtract their derivatives and distribute $`a` to get $`(y-z)'=a(y-z)`. Apply the homogeneous growth formula to this difference. Taking equal initial data in the resulting expression proves uniqueness for the forced equation whenever a solution exists.

Reading note. Subtracting the two equations eliminates the common forcing. The order of subtraction also determines the initial difference.
-/

theorem difference (y z f : ℝ → ℝ) (a : ℝ)
    (hy : ∀ t, HasDerivAt y (a*y t+f t) t)
    (hz : ∀ t, HasDerivAt z (a*z t+f t) t) (t : ℝ) :
    y t-z t = (y 0-z 0)*Real.exp (a*t) := by
  apply growth (fun s => y s-z s) a _ t
  intro s
  exact ((hy s).fun_sub (hz s)).congr_deriv (by ring)

/-!
### 6.07 · A forced initial value problem

[Print · p. 86](books/Calculus.pdf#page=86)

Exercise 6.07. Find the unique real solution on $`\mathbb R` of $`y'-3y=e^{2t}` with $`y(0)=0`.

Hint. The last quantified clause compares an arbitrary competitor with the candidate. It is the uniqueness part of the initial value problem.

Solution. Seek a particular solution $`ce^{2t}`. The left side becomes $`-ce^{2t}`, so choose $`c=-1`. Adding $`e^{3t}` leaves the forcing unchanged and sets the initial value to zero. Thus $`y=e^{3t}-e^{2t}`. Direct differentiation verifies the equation. By the difference formula every other solution with this initial value agrees pointwise.
-/

theorem forced :
    let y := fun t : ℝ => Real.exp (3*t) - Real.exp (2*t)
    y 0 = 0 ∧ (∀ t, HasDerivAt y (3*y t + Real.exp (2*t)) t) ∧
    ∀ z : ℝ → ℝ, z 0 = 0 →
      (∀ t, HasDerivAt z (3*z t + Real.exp (2*t)) t) → z = y := by
  intro y
  have h0 : y 0 = 0 := by simp [y]
  have hy (t : ℝ) : HasDerivAt y (3*y t + Real.exp (2*t)) t :=
    ((expMode 3 t).fun_sub (expMode 2 t)).congr_deriv (by unfold y; ring)
  refine ⟨h0, hy, ?_⟩
  intro z hz h
  funext t
  have e := difference z y (fun s => Real.exp (2*s)) 3 h hy t
  rw [hz, h0, sub_self, zero_mul] at e
  exact sub_eq_zero.mp e

/-!
### 6.08 · A resonant forcing term

[Print · p. 87](books/Calculus.pdf#page=87)

Example 6.08. For any real constant $`a`, the function $`y(t)=te^{at}` solves $`y'=ay+e^{at}` on $`\mathbb R` and vanishes at zero.

Solution. A constant multiple of $`e^{at}` would contribute zero to $`y'-ay`. Replace the constant by $`t`. Differentiating the product yields $`e^{at}+tae^{at}`. Its second summand is precisely $`ay(t)`, and the first supplies the desired forcing. The factor $`t` also enforces $`y(0)=0`.

Reading note. The derivative of the factor $`t` supplies the forcing. The derivative of the exponential supplies the homogeneous part.
-/

theorem resonance (a : ℝ) :
    let y := fun t : ℝ => t*Real.exp (a*t)
    y 0 = 0 ∧ ∀ t, HasDerivAt y (a*y t+Real.exp (a*t)) t := by
  intro y
  refine ⟨by simp [y], fun t => ?_⟩
  exact ((hasDerivAt_id' t).mul (expMode a t)).congr_deriv
    (by unfold y; ring)

/-!
### 6.09 · The characteristic equation

[Print · p. 88](books/Calculus.pdf#page=88)

Theorem 6.09. For real $`r,p,q` and $`u(t)=e^{rt}`, the function $`u` solves $`u''+pu'+qu=0` everywhere if and only if $`r^2+pr+q=0`.

Proof. From $`u'=ru` and $`u''=r^2u`, the differential expression equals $`(r^2+pr+q)u(t)`. A zero polynomial value therefore gives a solution. Conversely, if the expression vanishes everywhere, evaluate it at $`0`. Since $`u(0)=1`, the coefficient must vanish. Both differentiations are justified by the exponential derivative formula.

Reading note. The direction from a solution to a polynomial root needs only the differential equation evaluated at zero.
-/

theorem characteristic (r p q : ℝ) :
    let u := fun t : ℝ => Real.exp (r*t)
    (∀ t, deriv (deriv u) t + p*deriv u t + q*u t = 0) ↔
      r^2+p*r+q = 0 := by
  intro u
  have d : deriv u = fun t => r*u t := funext fun t => (expMode r t).deriv
  have e (t : ℝ) : deriv (deriv u) t = r*(r*u t) := by
    rw [d]
    exact ((expMode r t).const_mul r).deriv
  constructor
  · intro h
    have h0 := h 0
    rw [e, d] at h0
    simp [u] at h0
    linarith
  · intro h t
    rw [e, d]
    linear_combination u t * h

/-!
### 6.10 · Independence of two modes

[Print · p. 89](books/Calculus.pdf#page=89)

Exercise 6.10. For distinct real $`r,s`, show that the Wronskian $`uv'-u'v` of $`u(t)=e^{rt}` and $`v(t)=e^{st}` never vanishes.

Hint. The Wronskian is a two-by-two determinant. Its factorization isolates the difference of the exponents.

Solution. Insert the derivatives $`ru` and $`sv` into the determinant. Factor out $`uv` to obtain $`(s-r)e^{rt}e^{st}`. The first factor is nonzero and both exponentials are positive. Thus at every point the two columns of values and first derivatives are independent, which also rules out a nontrivial constant linear relation between the functions.
-/

theorem wronskian (r s t : ℝ) (h : s ≠ r) :
    let u := fun x : ℝ => Real.exp (r*x)
    let v := fun x : ℝ => Real.exp (s*x)
    u t * deriv v t - deriv u t * v t ≠ 0 := by
  dsimp
  rw [(expMode s t).deriv, (expMode r t).deriv]
  rw [show Real.exp (r*t)*(s*Real.exp (s*t)) -
      r*Real.exp (r*t)*Real.exp (s*t) =
      (s-r)*Real.exp (r*t)*Real.exp (s*t) by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h)
    (Real.exp_ne_zero (r*t))) (Real.exp_ne_zero (s*t))

/-!
### 6.11 · A product substitution

[Print · p. 90](books/Calculus.pdf#page=90)

Lemma 6.11. For real data $`u,v,u',v',u'',v'',p,q` at one point with $`u''+pu'+qu=0`, simplify the product-rule expansion $`u''v+2u'v'+uv''+p(u'v+uv')+quv` to $`uv''+(2u'+pu)v'`.

Proof. The product rule gives $`(uv)'=u'v+uv'` and a second application gives $`u''v+2u'v'+uv''`. Collect the terms multiplying $`v` to obtain $`(u''+pu'+qu)v=0`. The two remaining terms involve only $`v'` and its derivative, reducing the order of the unknown. The formal identity uses the expanded product derivatives as scalar expressions.

Reading note. The formal calculation begins with the expanded product rule. The derivative symbols here are scalar values at a single point.

Scope. Only the expanded scalar identity is formalized here.
-/

theorem productReduction (u v du dv ddu ddv p q : ℝ)
    (h : ddu+p*du+q*u = 0) :
    (ddu*v+2*du*dv+u*ddv)+p*(du*v+u*dv)+q*(u*v) =
      u*ddv+(2*du+p*u)*dv := by
  linear_combination v * h

/-!
### 6.12 · A Legendre polynomial of degree two

[Print · p. 91](books/Calculus.pdf#page=91)

Exercise 6.12. Verify that $`P(t)=(3t^2-1)/2` satisfies $`(1-t^2)P''-2tP'+6P=0` on $`\mathbb R` and $`P(1)=1`.

Hint. The equation is kept in polynomial form, so the verification also covers the two points where the leading coefficient vanishes.

Solution. Differentiating yields $`P'=3t` and $`P''=3`. Substitution gives $`3-3t^2-6t^2+9t^2-3=0`. At $`t=1` the original polynomial has value $`(3-1)/2=1`. The calculation does not divide by $`1-t^2`, so both endpoints are covered by the same verification.
-/

theorem legendreTwo :
    let P := fun t : ℝ => (3*t^2-1)/2
    P 1 = 1 ∧ ∀ t, (1-t^2)*deriv (deriv P) t -
      2*t*deriv P t + 6*P t = 0 := by
  intro P
  have d : deriv P = fun t => 3*t := by
    funext t
    have h := ((((hasDerivAt_id' t).fun_pow 2).const_mul 3).sub_const 1).div_const 2
    exact (h.congr_deriv (g' := 3*t) (by norm_num; ring)).deriv
  refine ⟨by norm_num [P], fun t => ?_⟩
  rw [d, ((hasDerivAt_id' t).const_mul 3).deriv]
  unfold P
  ring

end Course.C06

namespace Course.C07

/-!
## 7. Linear systems and fixed points

[Illustration and contents · p. 92](books/Calculus.pdf#page=92) · [Practice](MathBooks/CalculusPractice/?chapter=7)

In the system $`Y'=AY`, a matrix acts on the current state to give its velocity. A different way to study an equation is to seek a fixed point of an operator. If the operator contracts distances uniformly, iteration provides successively better approximations in a complete space.

Reading note. For $`T(x)=1+x/2`, the iterates from zero approach $`2`. Each new gap is half the previous one.
-/

/-!
### 7.01 · Changing a time parameter

[Print · p. 93](books/Calculus.pdf#page=93)

Exercise 7.01. Suppose $`P` takes values in a real normed vector space, for instance a space of real matrices. If $`g'(t)=a` and $`P'(g(t))=B`, prove that $`(P\circ g)'(t)=aB`.

Hint. A scalar derivative multiplies the derivative vector. The order of the two maps is reflected in the point where each derivative is required.

Solution. For a small increment $`h`, the argument of $`P` changes by $`k=ah+o(h)`. Its output changes by $`kB+o(|k|)`. Since $`k=O(|h|)`, the last remainder is $`o(|h|)`, including when $`a=0`. Thus the linear part is $`h(aB)`. Lean applies the vector-valued chain rule.
-/

theorem changeTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ → E) (g : ℝ → ℝ) (t a : ℝ) (B : E)
    (hp : HasDerivAt P B (g t)) (hg : HasDerivAt g a t) :
    HasDerivAt (P ∘ g) (a • B) t :=
  hp.scomp t hg

/-!
### 7.02 · A constant matrix curve

[Print · p. 94](books/Calculus.pdf#page=94)

Exercise 7.02. Suppose $`P` is a curve in a real normed vector space, including a finite matrix space. If $`P'=0` everywhere on $`(a,b)`, prove that $`P(x)=P(y)` for every $`x,y` in this interval.

Hint. The points lie strictly inside the given interval. The argument never calls for a derivative at either excluded endpoint.

Solution. For unequal points order them and use the closed segment joining them. It lies inside the open interval, so $`P` is continuous there and differentiable between the endpoints. The vector mean value inequality bounds $`\|P(y)-P(x)\|` by $`0\cdot|y-x|=0`. A vector of zero norm is zero. Equal points already satisfy the claim.
-/

theorem constantCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : ℝ → E) (a b x y : ℝ)
    (h : ∀ t ∈ Ioo a b, HasDerivAt P 0 t)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : P x = P y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) hx hy

/-!
### 7.03 · The entrywise sum norm

[Print · p. 95](books/Calculus.pdf#page=95)

Exercise 7.03. In this real case of the exercise, for finite real matrices define $`N(A)=\sum_i\sum_j|A_{ij}|`. Prove $`N(A+B)\le N(A)+N(B)` and $`N(cA)=|c|N(A)`.

Hint. The inner sum runs over a row. Pulling a constant out twice accounts for the two nested finite sums.

Solution. Apply the triangle inequality to each entry of the sum. Summing these bounds preserves the inequality and separates into the two required sums. For scaling, use $`|cA_{ij}|=|c||A_{ij}|` and pull the same scalar through both sums. This calculation uses the entrywise norm specified in the problem.

Scope. Entrywise sum of absolute values for finite real matrices.
-/

def entrySum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :=
  ∑ i, ∑ j, |A i j|

theorem entryNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (c : ℝ) :
    entrySum (A+B) ≤ entrySum A + entrySum B ∧
    entrySum (c • A) = |c| * entrySum A := by
  unfold entrySum
  constructor
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_add_le (A i j) (B i j)
  · simp [abs_mul, Finset.mul_sum]

/-!
### 7.04 · Superposition of vector solutions

[Print · p. 96](books/Calculus.pdf#page=96)

Lemma 7.04. Let $`A` be a fixed linear map on a real normed space. If $`u'=Au` and $`v'=Av` at $`t`, then $`w=cu+v` satisfies $`w'=Aw` at $`t` for real $`c`.

Proof. Differentiate the linear combination one term at a time. Its derivative is $`cAu(t)+Av(t)`. Linearity of $`A` combines these terms into $`A(cu(t)+v(t))`, precisely the right side for $`w`. The statement is pointwise and so applies throughout any interval on which the two equations hold.

Reading note. The coefficients are constant in time. A time-dependent multiplier would contribute an extra product-rule term.
-/

theorem superpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (u v : ℝ → E) (c t : ℝ)
    (hu : HasDerivAt u (A (u t)) t) (hv : HasDerivAt v (A (v t)) t) :
    HasDerivAt (fun s => c • u s + v s) (A (c • u t + v t)) t := by
  rw [map_add, map_smul]
  exact (hu.const_smul c).fun_add hv

/-!
### 7.05 · A shear as a solution curve

[Print · p. 97](books/Calculus.pdf#page=97)

Example 7.05. For real $`a,b` verify that $`X(t)=(a+tb,b)` satisfies $`X(0)=(a,b)` and the system $`x'=y`, $`y'=0`.

Solution. The second component is constant, so its derivative vanishes. The first is a line of slope $`b`, equal to the current second component. Combine the two scalar derivative statements to obtain the vector derivative $`(b,0)` and set $`t=0` to check the required initial value.

Reading note. The two component equations are combined into one derivative of an ordered pair.
-/

theorem shear (a b : ℝ) :
    let X := fun t : ℝ => (a+t*b,b)
    X 0 = (a,b) ∧ ∀ t, HasDerivAt X ((X t).2,(0 : ℝ)) t := by
  intro X
  refine ⟨by simp [X], fun t => ?_⟩
  have h := ((hasDerivAt_id' t).mul_const b).const_add a
  simpa [X] using HasDerivAt.prodMk h (hasDerivAt_const t b)

/-!
### 7.06 · The Cayley–Hamilton identity

[Print · p. 98](books/Calculus.pdf#page=98)

Theorem 7.06. For any square real matrix $`A`, substitution of $`A` into $`p(z)=\det(zI-A)` gives the zero matrix.

Proof. For size zero the only matrix is zero. Otherwise write $`\operatorname{adj}(zI-A)=\sum_k z^k B_k`. The adjugate identity gives $`(zI-A)\sum_k z^kB_k=p(z)I`. Apply the linear operation sending $`z^k C` to $`A^k C` on both sides. Each pair $`A^{k+1}B_k-A^kAB_k` cancels, leaving $`p(A)=0`. This left evaluation avoids assuming arbitrary matrix coefficients commute. Lean uses Mathlib's Cayley–Hamilton theorem.

Reading note. Polynomial evaluation here takes values in a matrix algebra. Scalar coefficients act as scalar matrices.
-/

theorem cayleyHamilton {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Polynomial.aeval A A.charpoly = 0 :=
  Matrix.aeval_self_charpoly A

/-!
### 7.07 · A flow generated by a square-zero map

[Print · p. 99](books/Calculus.pdf#page=99)

Example 7.07. Suppose $`A` is a linear endomorphism of a real normed space with $`A(Av)=0` for all $`v`. Then $`X(t)=v+tAv` solves $`X'=AX` with $`X(0)=v`.

Solution. Differentiating a vector line gives the constant vector $`Av`. Applying the operator instead gives $`A(v+tAv)=Av+tA(Av)=Av`. The derivative and the prescribed vector field agree for every real $`t`. At $`t=0` the linear term disappears, giving the initial vector.

Reading note. Only the constant and linear terms survive the square-zero relation. The verification differentiates this short expression directly.
-/

theorem nilFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (h : ∀ v, A (A v) = 0) (v : E) :
    let X := fun t : ℝ => v + t • A v
    X 0 = v ∧ ∀ t, HasDerivAt X (A (X t)) t := by
  intro X
  refine ⟨by simp [X], fun t => ?_⟩
  simpa [X, map_add, h] using
    ((hasDerivAt_id' t).smul_const (A v)).const_add v

/-!
### 7.08 · Composition of square-zero flows

[Print · p. 100](books/Calculus.pdf#page=100)

Exercise 7.08. For a linear endomorphism $`A` of a real vector space with $`A^2=0`, let $`F_t(v)=v+tAv`. Prove $`F_t(F_s(v))=F_{s+t}(v)` for all real $`s,t`.

Hint. The two compositions introduce a mixed term with coefficient $`st`. The square-zero condition removes that term.

Solution. The second step adds $`tA(v+sAv)`. Expand by linearity to get $`tAv+tsA^2v`. The last term vanishes by the square-zero hypothesis. Collecting the remaining multiples of $`Av` gives $`v+(s+t)Av`. Taking $`t=-s` also exhibits the reverse step.
-/

theorem flowComposition {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (h : ∀ v, A (A v) = 0) (v : E) (s t : ℝ) :
    (v + s • A v) + t • A (v + s • A v) = v + (s+t) • A v := by
  rw [map_add, map_smul, h, smul_zero, add_zero, add_smul, add_assoc]

/-!
### 7.09 · An exponential input

[Print · p. 101](books/Calculus.pdf#page=101)

Exercise 7.09. Let $`A` be a linear endomorphism of a real normed space and $`B,C` fixed vectors. Show that $`Z(t)=e^{at}B` solves $`Z'=AZ+e^{at}C` everywhere exactly when $`aB-AB=C`.

Hint. Substituting time zero isolates the required algebraic condition. The other direction uses it at every time.

Solution. The derivative is $`ae^{at}B`. At zero the proposed equation reduces to $`aB=AB+C`, proving necessity. Conversely substitute $`C=aB-AB` into the right side. Linearity gives $`e^{at}AB+e^{at}(aB-AB)=ae^{at}B`, the required derivative. This proof includes the case where $`a` is an eigenvalue.
-/

theorem inputMode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (B C : E) (a : ℝ) :
    (∀ t, HasDerivAt (fun s => Real.exp (a*s) • B)
      (A (Real.exp (a*t) • B) + Real.exp (a*t) • C) t) ↔
      a • B - A B = C := by
  have h (t : ℝ) := ((hasDerivAt_id' t).const_mul a).exp.smul_const B
  constructor
  · intro hs
    have e := (h 0).unique (hs 0)
    rw [sub_eq_iff_eq_add', ← show a • B = A B + C by simpa using e]
  · intro he t
    rw [← he, map_smul, smul_sub, add_comm, sub_add_cancel, ← mul_smul]
    simpa using h t

/-!
### 7.10 · A geometric bound on successive steps

[Print · p. 102](books/Calculus.pdf#page=102)

Lemma 7.10. Suppose $`F` maps a metric space to itself with $`d(Fx,Fy)\le qd(x,y)`, where $`q\ge0`. For $`x_n=F^n(x)` prove $`d(x_n,x_{n+1})\le d(x,Fx)q^n`.

Proof. The initial inequality is equality since $`q^0=1`. At each step the Lipschitz bound multiplies the preceding distance by at most $`q`. Because $`q\ge0`, multiplying the induction hypothesis preserves its direction. Combining the two estimates changes the exponent from $`n` to $`n+1`. The bound guarantees decay only for $`q<1`.

Reading note. This estimate bounds a single step. The proof of convergence still needs a bound on a sum of steps.
-/

theorem stepDecay {X : Type*} [MetricSpace X] (F : X → X)
    (q : ℝ) (hq : 0 ≤ q) (hl : ∀ x y, dist (F x) (F y) ≤ q*dist x y)
    (x : X) (n : ℕ) :
    dist (F^[n] x) (F^[n+1] x) ≤ dist x (F x) * q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hl (F^[n] x) (F^[n+1] x)
    rw [← Function.iterate_succ_apply' F n,
      ← Function.iterate_succ_apply' F (n+1)] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ih hq).trans ?_)
    exact le_of_eq (by ring)

/-!
### 7.11 · A contraction has at most one fixed point

[Print · p. 103](books/Calculus.pdf#page=103)

Lemma 7.11. In a metric space let $`F` satisfy $`d(Fx,Fy)\le qd(x,y)` for $`0\le q<1`. If $`F(u)=u` and $`F(v)=v`, then $`u=v`.

Proof. Apply the inequality to the two fixed points. Substitution gives $`d(u,v)\le qd(u,v)`, so $`(1-q)d(u,v)\le0`. The coefficient is strictly positive and the distance is nonnegative. Thus the distance is zero, forcing $`u=v`. Completeness matters for existence. On $`(0,1)` the contraction $`F(x)=x/2` has no fixed point, since its only candidate is zero. The formal argument needs only $`q<1`.

Reading note. Nonnegativity of the distance and strict contraction force the contradiction. A limit argument is unnecessary.
-/

theorem fixedUnique {X : Type*} [MetricSpace X] (F : X → X)
    (q : ℝ) (hq : q < 1) (hl : ∀ x y, dist (F x) (F y) ≤ q*dist x y)
    (u v : X) (hu : F u = u) (hv : F v = v) : u = v := by
  have e := hl u v
  rw [hu, hv] at e
  by_contra hn
  exact (not_lt_of_ge e) (by nlinarith [dist_pos.mpr hn])

/-!
### 7.12 · Existence by successive approximation

[Print · p. 104](books/Calculus.pdf#page=104)

Theorem 7.12. A self-map $`F` of a nonempty complete metric space satisfying $`d(Fx,Fy)\le qd(x,y)` for $`0\le q<1` has a unique fixed point.

Proof. Choose $`x` and iterate $`F`. For $`m>n`, sum the successive distances from $`n` through $`m-1`. By 7.10 their sum is at most $`d(x,Fx)\sum_{k=n}^{m-1}q^k\le d(x,Fx)q^n/(1-q)`. Given any $`\varepsilon>0`, all sufficiently late pairs therefore lie within $`\varepsilon` of each other. This is the Cauchy criterion. Completeness gives a limit $`u`. The Lipschitz estimate implies continuity. Applying $`F` to the sequence shifts it by one term, so it converges both to $`F(u)` and to $`u`. Uniqueness of limits gives existence. The preceding lemma gives uniqueness.

Reading note. Separate the roles of the assumptions. Nonemptiness supplies a start, completeness supplies a limit, and continuity identifies it.
-/

theorem contraction {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (F : X → X) (q : ℝ) (hq : 0 ≤ q) (hr : q < 1)
    (hl : ∀ x y, dist (F x) (F y) ≤ q*dist x y) :
    ∃! u, F u = u := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hc : CauchySeq (fun n => F^[n] x) :=
    cauchySeq_of_le_geometric q (dist x (F x)) hr (stepDecay F q hq hl x)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  have lip : LipschitzWith ⟨q,hq⟩ F := lipschitzWith_iff_dist_le_mul.mpr hl
  have ht := (lip.continuous.tendsto u).comp hu
  have hs := (Filter.tendsto_add_atTop_iff_nat 1).mpr hu
  have eq : F u = u := by
    apply tendsto_nhds_unique ht
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using hs
  exact ⟨u, eq, fun v hv => fixedUnique F q hr hl v u hv eq⟩

end Course.C07

namespace Course.C08

/-!
## 8. Differentiation in several variables

[Illustration and contents · p. 105](books/Calculus.pdf#page=105) · [Practice](MathBooks/CalculusPractice/?chapter=8)

The total derivative is a continuous linear map $`L` for which $`f(x+h)-f(x)-Lh` is small compared with $`\|h\|` as $`h\to0`. Restricting to a line gives one directional derivative. For a scalar field, the gradient represents $`L` through the inner product.

Reading note. Along a smooth curve of constant field value, the velocity is tangent to the level set. Its inner product with the gradient vanishes.
-/

/-!
### 8.01 · Unions of open sets

[Print · p. 106](books/Calculus.pdf#page=106)

Exercise 8.01. Let $`(U_i)_{i\in I}` be any family of open subsets of a metric space. Prove that their union is open, including when $`I` is empty.

Hint. Membership in a union provides one index. That single witness suffices to find a neighborhood.

Solution. Pick a point $`x` of the union. Some $`U_i` contains it, and that set contains a ball of positive radius about $`x`. This ball also lies in the union, proving openness at $`x`. When the family is empty the union has no points, so the condition holds vacuously.
-/

theorem unionOpen {E I : Type*} [MetricSpace E] (U : I → Set E)
    (h : ∀ i, IsOpen (U i)) : IsOpen (⋃ i, U i) :=
  isOpen_iUnion h

/-!
### 8.02 · Finite intersections

[Print · p. 107](books/Calculus.pdf#page=107)

Exercise 8.02. Let $`I` be finite and $`U_i` open subsets of a metric space for $`i\in I`. Prove that $`\bigcap_{i\in I}U_i` is open.

Hint. A minimum of finitely many positive radii stays positive. The formal theorem asks explicitly for a finite index type.

Solution. If $`I` is empty the intersection is the whole space. Otherwise choose a point in the intersection. Around it, choose for each $`U_i` a contained ball of positive radius. The smallest of these finitely many radii is still positive, so the corresponding ball fits inside every $`U_i`. This is where finiteness enters.
-/

theorem intersectionOpen {E I : Type*} [MetricSpace E] [Finite I]
    (U : I → Set E) (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋂ i, U i) :=
  isOpen_iInter_of_finite h

/-!
### 8.03 · A continuous quartic field

[Print · p. 108](books/Calculus.pdf#page=108)

Exercise 8.03. Determine where $`f(x,y)=x^4+y^4-4x^2y^2` is continuous in the real plane.

Hint. The proof builds a continuous function from coordinate projections and algebraic operations.

Solution. The coordinate projections are continuous at every point. Taking powers preserves continuity, as do sums, products and differences. The displayed expression uses only these operations and a constant. Consequently its domain and its set of continuity points are both the whole plane, including the origin.
-/

theorem quarticContinuous :
    Continuous (fun p : ℝ × ℝ => p.1^4+p.2^4-4*p.1^2*p.2^2) :=
  ((continuous_fst.pow 4).add (continuous_snd.pow 4)).sub
    ((continuous_const.mul (continuous_fst.pow 2)).mul (continuous_snd.pow 2))

/-!
### 8.04 · A derivative along a line

[Print · p. 109](books/Calculus.pdf#page=109)

Example 8.04. For $`f(x,y)=xy` and arbitrary real $`x,y,a,b`, the derivative at $`t=0` of $`f(x+ta,y+tb)` is $`ay+bx`. No normalization of $`(a,b)` is required.

Solution. The two coordinate functions have derivatives $`a` and $`b`. The product rule at zero gives $`a(y+0b)+(x+0a)b=ay+bx`. Equivalently, the expansion contains a constant $`xy`, the linear term $`t(ay+bx)` and a quadratic remainder $`t^2ab` that disappears in the derivative.

Reading note. The direction is allowed to be zero. The parameter derivative is a velocity-dependent rate of change.
-/

theorem productDirection (x y a b : ℝ) :
    HasDerivAt (fun t => (x+t*a)*(y+t*b)) (a*y+b*x) 0 := by
  have h (u v : ℝ) := ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u
  exact ((h x a).fun_mul (h y b)).congr_deriv (by ring)

/-!
### 8.05 · The gradient of a quadratic field

[Print · p. 110](books/Calculus.pdf#page=110)

Exercise 8.05. Find the gradient of $`f(x,y,z)=x^2-y^2+2z^2` at every real point.

Hint. Each derivative is taken along a coordinate line. The unchanged variables appear as constants in that calculation.

Solution. Differentiate in one variable at a time, holding the others fixed. In the first slot only $`x^2` changes, contributing $`2x`. In the second slot the minus sign gives $`-2y`. In the third slot the coefficient doubles the derivative of $`z^2` to $`4z`. Hence the gradient is $`(2x,-2y,4z)` everywhere.

Scope. The code checks three one-variable partial derivatives.
-/

theorem gradientComponents (x y z : ℝ) :
    HasDerivAt (fun t => t^2-y^2+2*z^2) (2*x) x ∧
    HasDerivAt (fun t => x^2-t^2+2*z^2) (-2*y) y ∧
    HasDerivAt (fun t => x^2-y^2+2*t^2) (4*z) z := by
  have sq (u : ℝ) : HasDerivAt (fun t => t^2) (2*u) u :=
    ((hasDerivAt_id' u).fun_pow 2).congr_deriv (by norm_num)
  exact ⟨((sq x).sub_const _).add_const _,
    (((sq y).const_sub _).add_const _).congr_deriv (by ring),
    (((sq z).const_mul 2).const_add _).congr_deriv (by ring)⟩

/-!
### 8.06 · A quadratic remainder

[Print · p. 111](books/Calculus.pdf#page=111)

Lemma 8.06. For any real increments $`h,k` and point $`(x,y)`, prove the bound $`|(x+h)(y+k)-xy-(yh+xk)|\le (h^2+k^2)/2`.

Proof. Expand and cancel the constant and linear terms. Only $`hk` remains. The inequalities $`(h-k)^2\ge0` and $`(h+k)^2\ge0` give the upper and lower bounds on $`2hk`. Taken together they bound $`2|hk|` by $`h^2+k^2`. The error is therefore at most half the squared Euclidean length of the increment.

Reading note. The estimate is quadratic in the size of the increment, exactly the feature needed to make the relative error vanish.
-/

theorem productError (x y h k : ℝ) :
    |(x+h)*(y+k)-x*y-(y*h+x*k)| ≤ (h^2+k^2)/2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (h+k), sq_nonneg (h-k)]

/-!
### 8.07 · The total derivative of multiplication

[Print · p. 112](books/Calculus.pdf#page=112)

Example 8.07. For the field $`f(x,y)=xy`, the total derivative at $`p=(x,y)` is the continuous linear map $`x\pi_2+y\pi_1`, acting on $`(h,k)` as $`xk+yh`. Here $`\pi_i` denotes projection onto coordinate $`i`.

Solution. The two projections are bounded linear maps and equal their own derivatives. Multiply their values using the product rule for total derivatives. The derivative of the second factor is multiplied by $`x` and that of the first by $`y`. The previous error estimate also verifies the approximation directly, since the remainder divided by the increment length tends to zero.

Reading note. The derivative is itself a linear map. The two projections select different coordinates of a single increment.
-/

theorem productTotal (p : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => z.1*z.2)
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  hasFDerivAt_fst.mul hasFDerivAt_snd

/-!
### 8.08 · From a total derivative to all directions

[Print · p. 113](books/Calculus.pdf#page=113)

Theorem 8.08. Let $`E,F` be real normed spaces and $`f:E\to F` have total derivative $`L` at $`x`. For every $`v\in E`, the curve $`t\mapsto f(x+tv)` has derivative $`L(v)` at zero.

Proof. Substitute $`h=tv` into $`f(x+h)=f(x)+Lh+o(\|h\|)`. For fixed nonzero $`v`, the remainder is $`o(|t|)` because $`\|tv\|=|t|\|v\|`. Linearity gives $`L(tv)=tL(v)`. If $`v=0` the curve is constant and $`L(0)=0`. Lean composes $`f` with the affine line.

Reading note. The base point is evaluated at parameter zero. The velocity of the input line supplies the vector passed to the derivative.
-/

set_option maxHeartbeats 800000 in
theorem lineDerivative {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (L : E →L[ℝ] F) (x v : E) (hf : HasFDerivAt f L x) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (L v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have g : HasFDerivAt f L (x+(0 : ℝ) • v) := by simpa using hf
  exact g.comp_hasDerivAt 0 h

/-!
### 8.09 · A curve of constant product

[Print · p. 114](books/Calculus.pdf#page=114)

Exercise 8.09. Let real functions $`x,y` satisfy $`x(s)y(s)=c` for all $`s` and have derivatives $`a,b` respectively at $`t`. Show that their velocity at $`t` obeys $`ay(t)+x(t)b=0`.

Hint. Uniqueness of the derivative compares two descriptions of the same product function.

Solution. There are two ways to compute the same derivative. By the product rule it is $`ay(t)+x(t)b`. Since the product function is constant, its derivative is zero. Uniqueness of the derivative equates the two values. At a point where the gradient is nonzero this puts the velocity on the tangent line.
-/

theorem productTangent (x y : ℝ → ℝ) (t a b c : ℝ)
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (hc : ∀ s, x s*y s = c) : a*y t+x t*b = 0 := by
  have h := hx.fun_mul hy
  rw [show (fun s => x s*y s) = fun _ => c from funext hc] at h
  exact h.unique (hasDerivAt_const t c)

/-!
### 8.10 · The tangent condition on a level set

[Print · p. 115](books/Calculus.pdf#page=115)

Theorem 8.10. Let $`f` be a real scalar field on a real normed space with derivative $`L` at $`\gamma(t)`. If $`\gamma'(t)=v` and $`f(\gamma(s))=c` for every real $`s`, then $`L(v)=0`.

Proof. The derivative along the curve is $`L(v)` by the chain rule. Every point of the curve lies on the same level, so the composition is the constant function $`c` with derivative zero. Comparing the derivatives proves the kernel condition. In Euclidean coordinates this says that the velocity is perpendicular to the gradient.

Reading note. The tangent condition is expressed as membership in the kernel of the derivative. This makes sense without choosing coordinates.
-/

theorem levelTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (L : E →L[ℝ] ℝ) (g : ℝ → E) (v : E) (t c : ℝ)
    (hf : HasFDerivAt f L (g t)) (hg : HasDerivAt g v t)
    (hc : ∀ s, f (g s) = c) : L v = 0 := by
  have h := hf.comp_hasDerivAt t hg
  rw [show f ∘ g = fun _ => c from funext hc] at h
  exact h.unique (hasDerivAt_const t c)

/-!
### 8.11 · Differentiability gives continuity

[Print · p. 116](books/Calculus.pdf#page=116)

Theorem 8.11. If $`f:E\to F` between real normed spaces has total derivative $`L` at $`x`, then $`f` is continuous there.

Proof. Write $`f(x+h)-f(x)=Lh+r(h)`, with $`\|r(h)\|=o(\|h\|)`. The operator bound $`\|Lh\|\le\|L\|\|h\|` makes the first term tend to zero. For small enough increments the remainder is bounded in norm by $`\|h\|`, so it also tends to zero. The triangle inequality completes the argument.

Reading note. Continuity follows at the same point where the linear approximation is known. A neighborhood of differentiability is unnecessary.
-/

theorem derivativeContinuous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (L : E →L[ℝ] F) (x : E) (h : HasFDerivAt f L x) :
    ContinuousAt f x :=
  h.continuousAt

/-!
### 8.12 · The chain rule for vector fields

[Print · p. 117](books/Calculus.pdf#page=117)

Theorem 8.12. For maps $`f:E\to F` and $`g:F\to G` between real normed spaces, suppose $`Df(x)=A` and $`Dg(f(x))=B`. Then $`D(g\circ f)(x)=B\circ A`.

Proof. Put $`k=f(x+h)-f(x)=Ah+o(\|h\|)`. Boundedness of $`A` gives $`\|k\|=O(\|h\|)`. The increment of $`g` is $`Bk+o(\|k\|)`. Replacing $`k` by its expression gives $`B(Ah)+o(\|h\|)`, since $`B` is bounded and the second remainder is also negligible compared with $`\|h\|`. This yields the stated composition in the indicated order.

Reading note. Read the composite from inside out. The codomain of the first derivative must equal the domain of the second.
-/

theorem chain {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : E → F) (g : F → G)
    (A : E →L[ℝ] F) (B : F →L[ℝ] G) (x : E)
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x :=
  hg.comp x hf

end Course.C08

namespace Course.C09

/-!
## 9. Waves, constraints and extrema

[Illustration and contents · p. 118](books/Calculus.pdf#page=118) · [Practice](MathBooks/CalculusPractice/?chapter=9)

A partial derivative varies one coordinate while holding the others fixed. A profile depending on $`x-ct` converts a partial differential equation into ordinary derivatives of one function. In optimization the same idea restricts a field to a curve of feasible points.

Reading note. Two snapshots of $`u(x,t)=g(x-ct)` for $`c>0`. A fixed phase moves to the right by $`c\,\Delta t`.
-/

/-!
### 9.01 · A profile along an affine coordinate

[Print · p. 119](books/Calculus.pdf#page=119)

Lemma 9.01. Let $`a,b,t,d\in\mathbb R`. If a real function $`g` has derivative $`d` at $`at+b`, then $`s\mapsto g(as+b)` has derivative $`ad` at $`t`.

Proof. The inner affine function changes by exactly $`ah` under an increment $`h`, so its derivative is $`a`. The chain rule multiplies the outer derivative $`d` by $`a`. Commuting the two real factors gives the claimed order. This calculation includes the constant case $`a=0`.

Reading note. The derivative of the profile is taken at the shifted point. The slope of the affine input then multiplies that derivative.
-/

theorem affineProfile (g : ℝ → ℝ) (a b t d : ℝ)
    (h : HasDerivAt g d (a*t+b)) :
    HasDerivAt (fun s => g (a*s+b)) (a*d) t := by
  have ha := ((hasDerivAt_id' t).const_mul a).add_const b
  rw [mul_one] at ha
  rw [mul_comm a d]
  exact h.comp t ha

/-!
### 9.02 · Transport by a fixed velocity

[Print · p. 120](books/Calculus.pdf#page=120)

Theorem 9.02. For real $`x,t,c`, put $`u(x,t)=g(x-ct)` with $`g` differentiable at $`x-ct`. Then $`u_t+c\,u_x=0` at $`(x,t)`.

Proof. With time fixed the phase $`x-ct` has slope $`1`. With position fixed the same phase has slope $`-c`. Thus $`u_x=g'(x-ct)` and $`u_t=-c\,g'(x-ct)`. The transport equation follows by cancellation. Geometrically, $`u` stays fixed along each straight line $`x-ct=k`.

Reading note. The partial derivatives are ordinary derivatives of two different one-variable functions through the same point.
-/

theorem transport (g : ℝ → ℝ) (x t c : ℝ)
    (h : DifferentiableAt ℝ g (x-c*t)) :
    deriv (fun s => g (x-c*s)) t +
    c * deriv (fun y => g (y-c*t)) x = 0 := by
  have ht := ((hasDerivAt_id' t).const_mul c).const_sub x
  have hx := (hasDerivAt_id' x).sub_const (c*t)
  rw [show deriv (fun s => g (x-c*s)) t = _ from
        (h.hasDerivAt.comp t ht).deriv,
      show deriv (fun y => g (y-c*t)) x = _ from
        (h.hasDerivAt.comp x hx).deriv]
  ring

/-!
### 9.03 · A product as invariant

[Print · p. 121](books/Calculus.pdf#page=121)

Exercise 9.03. For $`u(x,y)=f(xy)` with $`f` differentiable on $`\mathbb R`, prove $`xu_x-yu_y=0`. Find such a solution with $`u(x,x)=x^4 e^{x^2}`.

Hint. There are two tasks. First verify the differential equation for arbitrary profiles, then supply a profile matching the diagonal data.

Solution. The product rule with one coordinate fixed gives $`u_x=yf'(xy)` and $`u_y=xf'(xy)`. Both weighted terms are $`xyf'(xy)`. On the diagonal the argument is $`s=x^2`, so prescribe $`f(s)=s^2 e^s`. This formula extends differentiably to negative $`s` and hence works everywhere.
-/

theorem productProfile :
    (∀ f : ℝ → ℝ, Differentiable ℝ f → ∀ x y : ℝ,
      x * deriv (fun s => f (s*y)) x -
      y * deriv (fun s => f (x*s)) y = 0) ∧
    (∃ f : ℝ → ℝ, Differentiable ℝ f ∧
      ∀ x : ℝ, f (x*x) = x^4 * Real.exp (x^2)) := by
  constructor
  · intro f h x y
    have d := (h (x*y)).hasDerivAt
    have dx := (hasDerivAt_id' x).mul_const y
    have dy := (hasDerivAt_id' y).const_mul x
    rw [show deriv (fun s => f (s*y)) x = _ from (d.comp x dx).deriv,
        show deriv (fun s => f (x*s)) y = _ from (d.comp y dy).deriv]
    ring
  · refine ⟨fun s => s^2 * Real.exp s, ?_, ?_⟩
    · exact (differentiable_id.pow 2).mul Real.differentiable_exp
    · intro x
      rw [← sq]
      ring

/-!
### 9.04 · A traveling wave

[Print · p. 122](books/Calculus.pdf#page=122)

Theorem 9.04. Suppose $`g` is differentiable on $`\mathbb R` and $`g'` is differentiable there. For constant $`c`, the function $`u(x,t)=g(x-ct)` satisfies $`u_{tt}=c^2u_{xx}` at every real $`(x,t)`.

Proof. Differentiate each slice once. The spatial derivative is $`g'(x-ct)`, and the time derivative is $`g'(x-ct)(-c)`. These formulas hold at every point, so they may themselves be differentiated. Each time differentiation contributes a factor $`-c`. The spatial second derivative is simply $`g''(x-ct)`.

Reading note. A second derivative requires a first derivative formula valid as a function. This explains the intermediate function equalities.
-/

theorem wave (g : ℝ → ℝ) (x t c : ℝ)
    (h : Differentiable ℝ g) (k : Differentiable ℝ (deriv g)) :
    deriv (deriv (fun s => g (x-c*s))) t =
      c^2 * deriv (deriv (fun y => g (y-c*t))) x := by
  have ht (s : ℝ) : HasDerivAt (fun z => x-c*z) (-c) s := by
    simpa using ((hasDerivAt_id' s).const_mul c).const_sub x
  have hx (y : ℝ) := (hasDerivAt_id' y).sub_const (c*t)
  have et : deriv (fun s => g (x-c*s)) =
      fun s => deriv g (x-c*s)*(-c) := by
    funext s
    exact ((h _).hasDerivAt.comp s (ht s)).deriv
  have ex : deriv (fun y => g (y-c*t)) =
      fun y => deriv g (y-c*t)*1 := by
    funext y
    exact ((h _).hasDerivAt.comp y (hx y)).deriv
  erw [et, ex, (((k _).hasDerivAt.comp t (ht t)).mul_const (-c)).deriv,
    (((k _).hasDerivAt.comp x (hx x)).mul_const 1).deriv]
  ring

/-!
### 9.05 · A circle viewed locally as a graph

[Print · p. 123](books/Calculus.pdf#page=123)

Example 9.05. Assume $`s^2+y(s)^2=1` throughout some neighborhood of $`x`. If $`y` has derivative $`m` at $`x` and $`y(x)\ne0`, then $`m=-x/y(x)`.

Solution. The identity is local, which suffices for differentiation at $`x`. The derivative of the left side is $`2x+2y(x)m` by the chain rule. The constant right side has zero derivative. Equating the two gives $`y(x)m=-x`, and the nonzero ordinate permits division.

Reading note. The neighborhood hypothesis allows differentiation of the identity. The nonzero ordinate is needed only to solve for the slope.
-/

theorem circleSlope (y : ℝ → ℝ) (x m : ℝ)
    (h : ∀ᶠ s in nhds x, s^2 + y s^2 = 1)
    (dy : HasDerivAt y m x) (hy : y x ≠ 0) :
    m = -x / y x := by
  have left := ((hasDerivAt_id' x).pow 2).add (dy.pow 2)
  have right : HasDerivAt (fun s => s^2 + y s^2) 0 x :=
    (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq h
  have e := left.unique right
  norm_num at e
  apply (eq_div_iff hy).mpr
  linarith

/-!
### 9.06 · A saddle in every small square

[Print · p. 124](books/Calculus.pdf#page=124)

Example 9.06. For $`f(x,y)=xy`, show that every square $`|x|,|y|<r` with $`r>0` contains points where $`f` has opposite signs.

Solution. Use the diagonals. At $`(s,s)` the value is $`s^2`, whereas at $`(s,-s)` the value is $`-s^2`. Choosing $`s=r/2` puts both points strictly inside the square. Their signs differ for every positive $`r`, which rules out either kind of local extremum at the origin.

Reading note. The radius is arbitrary and positive. The witnesses have to fit strictly inside its square.
-/

theorem saddle (r : ℝ) (h : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ s*s > 0 ∧ s*(-s) < 0 := by
  have hs : 0 < r/2 := by linarith
  refine ⟨r/2, hs, by linarith, mul_pos hs hs, ?_⟩
  exact mul_neg_of_pos_of_neg hs (neg_neg_of_pos hs)

/-!
### 9.07 · The determinant in a quadratic test

[Print · p. 125](books/Calculus.pdf#page=125)

Lemma 9.07. For $`a>0` and $`ac>b^2`, prove $`ax^2+2bxy+cy^2>0` for each nonzero pair $`(x,y)`.

Proof. Multiply the form by $`a`. Completing the square gives $`(ax+by)^2+(ac-b^2)y^2`. For $`y\ne0` the second term is positive and the first is nonnegative. For $`y=0` the original expression reduces to $`ax^2`, which is positive since $`x\ne0`. Division by $`a` preserves the sign.

Reading note. Multiplying by the positive coefficient $`a` lets the proof complete the square without introducing a fraction.
-/

theorem positiveForm (a b c x y : ℝ) (ha : 0 < a) (hd : b^2 < a*c)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < a*x^2 + 2*b*x*y + c*y^2 := by
  by_cases hy : y = 0
  · have hx := hne.resolve_right (not_not.mpr hy)
    simpa [hy] using mul_pos ha (sq_pos_of_ne_zero hx)
  apply (mul_pos_iff_of_pos_left ha).mp
  have e := mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hy)
  nlinarith [sq_nonneg (a*x+b*y)]

/-!
### 9.08 · An unconstrained minimum

[Print · p. 126](books/Calculus.pdf#page=126)

Exercise 9.08. Locate and classify all stationary points of $`f(x,y)=x^2+(y-1)^2`.

Hint. The coordinates of a stationary point come from the two first derivatives. The global bound comes from the original squares.

Solution. The partial derivatives are $`2x` and $`2(y-1)`. Their simultaneous vanishing forces $`(0,1)`, where the value is zero. At any other point at least one of the two squared terms is positive and the other is nonnegative. Thus the sole stationary point is a strict global minimum.
-/

theorem bowl (x y : ℝ) :
    (deriv (fun s => s^2+(y-1)^2) x = 0 ∧
      deriv (fun t => x^2+(t-1)^2) y = 0 ↔ x = 0 ∧ y = 1) ∧
    (0 ≤ x^2+(y-1)^2) ∧ (x^2+(y-1)^2 = 0 ↔ x = 0 ∧ y = 1) := by
  have dx := ((hasDerivAt_id' x).pow 2).add_const ((y-1)^2)
  have dy := (((hasDerivAt_id' y).sub_const 1).pow 2).const_add (x^2)
  erw [dx.deriv, dy.deriv]
  norm_num
  constructor
  · exact fun _ => sub_eq_zero
  refine ⟨by positivity, ?_⟩
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (y-1)]
  · rintro ⟨rfl, rfl⟩
    norm_num

/-!
### 9.09 · A maximum without a lower bound

[Print · p. 127](books/Calculus.pdf#page=127)

Exercise 9.09. Determine the global extrema of $`xy` on the entire real line $`x+y=1`.

Hint. The proof of unboundedness needs a feasible point depending on the proposed lower bound.

Solution. The constraint yields $`4xy=1-(x-y)^2`. Equality in the bound $`xy\le1/4` requires $`x=y`, and the feasible pair $`(1/2,1/2)` realizes it. For any proposed lower bound $`B`, take $`x=-|B|-1` and $`y=1-x`. Their product is smaller than $`-|B|`, hence smaller than $`B`.

Scope. The bound and a maximizing point are certified. Uniqueness is a separate question.
-/

theorem productExtrema :
    (∀ x y : ℝ, x+y = 1 → x*y ≤ 1/4) ∧
    (∃ x y : ℝ, x+y = 1 ∧ x*y = 1/4) ∧
    (∀ B : ℝ, ∃ x y : ℝ, x+y = 1 ∧ x*y < B) := by
  refine ⟨?_, ⟨1/2, 1/2, by norm_num, by norm_num⟩, ?_⟩
  · intro x y h
    nlinarith [sq_nonneg (x-y), congrArg (fun t : ℝ => t^2) h]
  · intro B
    refine ⟨-|B|-1, 2+|B|, by ring, ?_⟩
    nlinarith [neg_abs_le B, abs_nonneg B, sq_nonneg |B|]

/-!
### 9.10 · Distances on a tilted ellipse

[Print · p. 128](books/Calculus.pdf#page=128)

Exercise 9.10. Find the least and greatest distances from the origin to $`5x^2+6xy+5y^2=8`. Certify them using squared distances.

Hint. Use the squared distance to avoid differentiating a square root. Points of equality certify that the bounds are sharp.

Solution. Write $`s=x^2+y^2`. Subtracting the constraint from $`8s` gives $`3(x-y)^2`, while subtracting $`2s` from the constraint gives $`3(x+y)^2`. Hence $`1\le s\le4`. Equal coordinates $`x=y=1/\sqrt2` realize $`s=1`, and $`x=-y=\sqrt2` realizes $`s=4`. The distances are $`1` and $`2`.

Scope. The formal bounds and witnesses use squared distances.
-/

theorem ellipse :
    (∀ x y : ℝ, 5*x^2+6*x*y+5*y^2 = 8 →
      1 ≤ x^2+y^2 ∧ x^2+y^2 ≤ 4) ∧
    (∃ x y : ℝ, 5*x^2+6*x*y+5*y^2 = 8 ∧ x^2+y^2 = 1) ∧
    (∃ x y : ℝ, 5*x^2+6*x*y+5*y^2 = 8 ∧ x^2+y^2 = 4) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨?_, ⟨√2/2, √2/2, ?_, ?_⟩, ⟨√2, -√2, ?_, ?_⟩⟩
  · intro x y he
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (x+y)]
  all_goals nlinarith

/-!
### 9.11 · Attainment on compact sets

[Print · p. 129](books/Calculus.pdf#page=129)

Theorem 9.11. Let $`K` be a nonempty compact subset of a topological space and $`f` a continuous real function on $`K`. Then $`f` attains a minimum and a maximum on $`K`.

Proof. The image $`f(K)` is compact, nonempty and real. It is bounded, so its infimum and supremum exist, and closed, so both belong to it. Choose a preimage of each endpoint. Lean applies the library versions of these two compactness arguments separately.

Reading note. Nonemptiness supplies possible optimizers. Compactness makes the largest and smallest values attainable.
-/

theorem attain {X : Type*} [TopologicalSpace X] (K : Set X)
    (f : X → ℝ) (hk : IsCompact K) (hn : K.Nonempty)
    (hf : ContinuousOn f K) :
    (∃ x ∈ K, IsMinOn f K x) ∧ (∃ y ∈ K, IsMaxOn f K y) :=
  ⟨hk.exists_isMinOn hn hf, hk.exists_isMaxOn hn hf⟩

/-!
### 9.12 · Uniform control from compactness

[Print · p. 130](books/Calculus.pdf#page=130)

Theorem 9.12. A real function continuous on a compact subset $`K` of a metric space is uniformly continuous there.

Proof. Given $`\varepsilon>0`, choose for each point of $`K` a positive radius on which the image stays within $`\varepsilon/2` of the central value. Cover $`K` by balls of half these radii and pass to a finite subcover. For nonempty $`K` take the smallest selected half-radius as $`\delta`. Any two points within $`\delta` then lie in one original ball, so the triangle inequality gives the desired bound. The empty case is vacuous.

Reading note. The same input tolerance must work at all points of the set. This is the change in quantifier order behind uniform continuity.
-/

theorem uniformControl {X : Type*} [MetricSpace X] (K : Set X)
    (f : X → ℝ) (hk : IsCompact K) (hf : ContinuousOn f K) :
    UniformContinuousOn f K :=
  hk.uniformContinuousOn_of_continuous hf

end Course.C09

namespace Course.C10

/-!
## 10. Line integrals and potentials

[Illustration and contents · p. 131](books/Calculus.pdf#page=131) · [Practice](MathBooks/CalculusPractice/?chapter=10)

Along a parametrized curve $`\gamma`, work is the integral of $`F(\gamma(t))\cdot\gamma'(t)`. When $`F` is the gradient of a potential $`\phi`, this integrand is the derivative of $`\phi\circ\gamma`. The fundamental theorem then leaves only the endpoint values.

Reading note. Two different paths from $`A` to $`B` give the same work in a gradient field. Combining one path with the reverse of the other gives zero circulation.
-/

/-!
### 10.01 · Reversing a traversal

[Print · p. 132](books/Calculus.pdf#page=132)

Lemma 10.01. Let $`w(t)` be the real work density along a path from parameter $`a` to $`b`, integrable between those parameters. The reverse parametrization has density $`-w(a+b-t)`. Show that its integral is the negative of the original work.

Proof. The reversed position at $`t` is the original position at $`a+b-t`. Differentiation therefore reverses the velocity. Pull the minus sign outside the integral and substitute $`s=a+b-t`. The reversal of limits compensates for the sign of the substitution, leaving the negative of the forward integral.

Reading note. A reversed parametrization changes the velocity sign. Keep track of which endpoint the reversed parameter visits first.

Scope. The identity uses totalized interval integrals. Existence of the work integral must be checked separately.
-/

theorem reverseWork (w : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, -w (a+b-t)) = -(∫ t in a..b, w t) := by
  rw [intervalIntegral.integral_neg, integral_comp_sub_left, add_sub_cancel_right,
    add_sub_cancel_left]

/-!
### 10.02 · Work on two consecutive arcs

[Print · p. 133](books/Calculus.pdf#page=133)

Theorem 10.02. If the work density $`w` is integrable between $`a,b` and between $`b,c`, then $`\int_a^b w+\int_b^c w=\int_a^c w`. The parameters may occur in any order.

Proof. For $`a\le b\le c`, partition the integration interval at $`b`. The common endpoint contributes no extra mass. For other orders, reversing an interval changes the sign, so every part traversed twice in opposite directions cancels. The oriented interval addition theorem includes all these cases.

Reading note. The common endpoint is counted only as a boundary. The interval identity works even for an oriented traversal.
-/

theorem joinWork (w : ℝ → ℝ) (a b c : ℝ)
    (h : IntervalIntegrable w volume a b)
    (k : IntervalIntegrable w volume b c) :
    (∫ t in a..b, w t) + (∫ t in b..c, w t) = ∫ t in a..c, w t :=
  integral_add_adjacent_intervals h k

/-!
### 10.03 · Three monomials of work

[Print · p. 134](books/Calculus.pdf#page=134)

Lemma 10.03. If the work density on $`[0,1]` is $`At^m+Bt^n+Ct^p` for real coefficients and nonnegative integer exponents, the work is $`A/(m+1)+B/(n+1)+C/(p+1)`.

Proof. Each power is continuous even at $`0`, including the constant power $`t^0`. Split the integral using linearity and pull out each coefficient. The primitive $`t^{k+1}/(k+1)` contributes zero at the lower endpoint and $`1/(k+1)` at the upper one. Add the three contributions.

Reading note. In the formal statement exponents are natural numbers, while the denominators are real numbers.
-/

theorem threePowers (A B C : ℝ) (m n p : ℕ) :
    (∫ t in (0 : ℝ)..1, A*t^m+B*t^n+C*t^p) =
      A/(m+1 : ℝ) + B/(n+1 : ℝ) + C/(p+1 : ℝ) := by
  have h (a : ℝ) (k : ℕ) : Continuous (fun t : ℝ => a*t^k) := by
    fun_prop
  erw [intervalIntegral.integral_add (((h A m).add (h B n)).intervalIntegrable _ _)
        ((h C p).intervalIntegrable _ _),
      intervalIntegral.integral_add ((h A m).intervalIntegrable _ _)
        ((h B n).intervalIntegrable _ _)]
  simp [intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]

/-!
### 10.04 · A segment in a conservative field

[Print · p. 135](books/Calculus.pdf#page=135)

Exercise 10.04. Calculate the work of $`F=(2xy,x^2+z,y)` along the segment from $`(1,0,2)` to $`(3,4,1)`.

Hint. The integrand is already the scalar product of force and velocity. Keep the negative last velocity component when expanding it.

Solution. Set $`r(t)=(1+2t,4t,2-t)` on $`[0,1]`. Its velocity is $`(2,4,-1)`. Dotting this with $`F(r(t))` gives $`12+24t+48t^2`. The three integrals are $`12`, $`12` and $`16`, so the total work is $`40`. One can also check it from the change in $`x^2y+yz`.

Scope. Lean evaluates the parameter integral derived in the solution.
-/

theorem segmentOne :
    (∫ t in (0 : ℝ)..1, 2*(1+2*t)*(4*t)*2 +
      ((1+2*t)^2+(2-t))*4 + (4*t)*(-1)) = 40 := by
  refine (integral_congr ?_).trans ((threePowers 12 24 48 0 1 2).trans ?_)
  · intro t _
    dsimp
    ring
  · norm_num

/-!
### 10.05 · Work along a straight path

[Print · p. 136](books/Calculus.pdf#page=136)

Exercise 10.05. For $`F=(x,y,xz-y)`, calculate the work from $`(0,0,0)` to $`(1,2,4)` along the straight segment.

Hint. Each force component has a separate velocity multiplier. Dropping the third multiplier would change the integral.

Solution. The parametrization $`r(t)=(t,2t,4t)` has constant velocity $`(1,2,4)`. On this path the third component of the force is $`4t^2-2t`. Its contribution must be multiplied by the third velocity component $`4`. Thus the full integrand is $`16t^2-3t`, whose integral is $`16/3-3/2=23/6`.

Scope. Lean evaluates the parameter integral derived in the solution.
-/

theorem segmentTwo :
    (∫ t in (0 : ℝ)..1, t + (2*t)*2 + (t*(4*t)-2*t)*4) = 23/6 := by
  refine (integral_congr ?_).trans ((threePowers 16 (-3) 0 2 1 0).trans ?_)
  · intro t _
    dsimp
    ring
  · norm_num

/-!
### 10.06 · The same endpoints on a curved path

[Print · p. 137](books/Calculus.pdf#page=137)

Exercise 10.06. For $`F=(x,y,xz-y)` calculate the work along $`r(t)=(t^2,2t,4t^3)` for $`0\le t\le1`.

Hint. The endpoints match those of the preceding path. It is the work integrand along the interior that changes.

Solution. Now the velocity is $`(2t,2,12t^2)`. The dot product becomes $`2t^3+4t+(4t^5-2t)12t^2`, which simplifies to $`48t^7-22t^3+4t`. Integrating gives $`6-11/2+2=5/2`. This differs from $`23/6` along the straight segment with precisely the same endpoints.

Scope. Lean evaluates the parameter integral derived in the solution.
-/

theorem curvedPath :
    (∫ t in (0 : ℝ)..1, t^2*(2*t) + (2*t)*2 +
      (t^2*(4*t^3)-2*t)*(12*t^2)) = 5/2 := by
  refine (integral_congr ?_).trans ((threePowers 48 (-22) 4 7 3 1).trans ?_)
  · intro t _
    dsimp
    ring
  · norm_num

/-!
### 10.07 · A constant force along a curve

[Print · p. 138](books/Calculus.pdf#page=138)

Example 10.07. Let $`L` be a continuous real linear functional on a real normed space. Suppose $`r'(t)=v(t)` throughout the closed interval between $`a,b`, and $`L(v(t))` is integrable. Then the work is $`L(r(b)-r(a))`.

Solution. Consider the scalar quantity $`L(r(t))`. Because the derivative of a continuous linear map is the map itself, its derivative along the path is $`L(v(t))`. Apply the fundamental theorem of calculus at the two endpoints. Linearity combines the resulting difference into the value of $`L` on the displacement.

Reading note. Continuity of the functional is the analytic assumption that permits passage to the derivative along a curve.
-/

theorem constantWork {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (r v : ℝ → E) (a b : ℝ)
    (hr : ∀ t ∈ Set.uIcc a b, HasDerivAt r (v t) t)
    (hi : IntervalIntegrable (fun t => L (v t)) volume a b) :
    (∫ t in a..b, L (v t)) = L (r b - r a) := by
  rw [map_sub]
  exact integral_eq_sub_of_hasDerivAt (f := L ∘ r)
    (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hr t ht)) hi

/-!
### 10.08 · The endpoint formula for exact differentials

[Print · p. 139](books/Calculus.pdf#page=139)

Theorem 10.08. In a real normed space let $`r'(t)=v(t)` and let a real potential $`P` have Fréchet derivative $`D(r(t))` along the closed path interval between $`a,b`. If $`w(t)=D(r(t))[v(t)]` is integrable there, then $`\int_a^b w=P(r(b))-P(r(a))`.

Proof. The derivative $`D(r(t))` is a linear functional. Applying it to the velocity gives the derivative of the scalar composition $`P\circ r` by the chain rule. Integrating that derivative now gives exactly the endpoint difference. No inner product is needed to represent this differential.

Reading note. The derivative of the potential acts on the velocity vector. This produces a scalar suitable for ordinary integration.
-/

theorem exactWork {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → ℝ) (D : E → E →L[ℝ] ℝ) (r v : ℝ → E) (a b : ℝ)
    (hr : ∀ t ∈ Set.uIcc a b, HasDerivAt r (v t) t)
    (hp : ∀ t ∈ Set.uIcc a b, HasFDerivAt P (D (r t)) (r t))
    (hi : IntervalIntegrable (fun t => D (r t) (v t)) volume a b) :
    (∫ t in a..b, D (r t) (v t)) = P (r b) - P (r a) :=
  integral_eq_sub_of_hasDerivAt (f := P ∘ r)
    (fun t ht => (hp t ht).comp_hasDerivAt t (hr t ht)) hi

/-!
### 10.09 · Zero circulation of an exact differential

[Print · p. 140](books/Calculus.pdf#page=140)

Theorem 10.09. On a real normed space assume $`r'=v` and $`P` has derivative $`D` along the closed parameter interval between $`a,b`, with $`D(r(t))[v(t)]` integrable. If $`r(b)=r(a)`, the circulation vanishes.

Proof. Apply the endpoint formula to write the circulation as $`P(r(b))-P(r(a))`. The closed path condition makes the arguments identical, so this difference vanishes. The path may retrace itself or cross itself. Only equality of its two endpoints enters this last step.

Reading note. The endpoint formula applies before the two endpoints are identified. The last subtraction uses the closed-path assumption.
-/

theorem closedWork {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → ℝ) (D : E → E →L[ℝ] ℝ) (r v : ℝ → E) (a b : ℝ)
    (hr : ∀ t ∈ Set.uIcc a b, HasDerivAt r (v t) t)
    (hp : ∀ t ∈ Set.uIcc a b, HasFDerivAt P (D (r t)) (r t))
    (hi : IntervalIntegrable (fun t => D (r t) (v t)) volume a b)
    (hc : r b = r a) : (∫ t in a..b, D (r t) (v t)) = 0 := by
  rw [exactWork P D r v a b hr hp hi, hc, sub_self]

/-!
### 10.10 · Circulation around a puncture

[Print · p. 141](books/Calculus.pdf#page=141)

Example 10.10. Pull back $`F(x,y)=(-y,x)/(x^2+y^2)` to the counterclockwise unit circle. Evaluate its work and prove it is positive.

Solution. Set $`r(t)=(\cos t,\sin t)` for $`0\le t\le2\pi`. Its velocity $`(-\sin t,\cos t)` agrees with $`F(r(t))` because the denominator equals $`1`. Their dot product is therefore $`\sin^2t+\cos^2t=1`. Lean evaluates this simplified integral as $`2\pi>0`. By the closed path theorem, a global potential on the punctured plane is impossible.

Reading note. The formal computation starts after simplifying the field on the unit circle. The excluded origin lies inside the circle.

Scope. Uses the work density pulled back to a unit circle.
-/

theorem puncture :
    (∫ t in (0 : ℝ)..2*Real.pi,
      Real.sin t ^ 2 + Real.cos t ^ 2) = 2*Real.pi ∧ 0 < 2*Real.pi := by
  constructor
  · simp [Real.sin_sq_add_cos_sq]
  · exact mul_pos (by norm_num) Real.pi_pos

/-!
### 10.11 · A radial potential

[Print · p. 142](books/Calculus.pdf#page=142)

Exercise 10.11. Decide whether $`F(x,y)=(x,y)` is a gradient on $`\mathbb R^2`. Exhibit a potential if it is.

Hint. A potential is determined only up to an additive constant. The displayed choice is convenient for checking the two derivatives.

Solution. Integrate the first component in $`x`, obtaining $`x^2/2+C(y)`. The second component requires $`C'(y)=y`, so choose $`C(y)=y^2/2`. Differentiating $`P(x,y)=(x^2+y^2)/2` separately in each variable recovers both required components everywhere.

Scope. Two partial derivatives are checked separately.
-/

theorem radialPotential (x y : ℝ) :
    HasDerivAt (fun s => (s^2+y^2)/2) x x ∧
    HasDerivAt (fun t => (x^2+t^2)/2) y y := by
  constructor
  · convert (((hasDerivAt_id' x).fun_pow 2).add_const (y^2)).div_const 2
      using 1
    norm_num
  · convert (((hasDerivAt_id' y).fun_pow 2).const_add (x^2)).div_const 2
      using 1
    norm_num

/-!
### 10.12 · A mixed polynomial potential

[Print · p. 143](books/Calculus.pdf#page=143)

Exercise 10.12. Determine whether the field $`(3x^2y,x^3)` on $`\mathbb R^2` is a gradient. Find a potential when possible.

Hint. After integrating in one coordinate, the constant of integration may still depend on the other coordinate.

Solution. Integrating the second component with respect to $`y` gives $`x^3 y+C(x)`. Its $`x` derivative is $`3x^2y+C'(x)`, so take $`C=0`. The two derivative checks verify that the polynomial $`x^3y` works on the whole plane, including both coordinate axes.

Scope. The code checks the coordinate derivatives of the proposed potential.
-/

theorem mixedPotential (x y : ℝ) :
    HasDerivAt (fun s => s^3*y) (3*x^2*y) x ∧
    HasDerivAt (fun t => x^3*t) (x^3) y := by
  constructor
  · simpa using ((hasDerivAt_id' x).fun_pow 3).mul_const y
  · simpa using (hasDerivAt_id' y).const_mul (x^3)

end Course.C10

namespace Course.C11

/-!
## 11. Multiple integrals and area

[Illustration and contents · p. 144](books/Calculus.pdf#page=144) · [Practice](MathBooks/CalculusPractice/?chapter=11)

In an iterated integral the inner limits describe a slice and the outer limits sweep across the region. Draw the region before reversing the order. Under a coordinate change, the absolute Jacobian determinant measures local area scaling.

Reading note. The triangle $`0\le y\le x\le1` has a vertical slice of length $`x` and a horizontal slice of length $`1-y`. Both sweeps fill the same region.
-/

/-!
### 11.01 · A rectangle with constant density

[Print · p. 145](books/Calculus.pdf#page=145)

Lemma 11.01. For $`a\le b` and $`c\le d`, integrate the constant real density $`k` over $`[a,b]\times[c,d]` by vertical slices.

Proof. Every vertical slice has length $`d-c`, so its integral is $`(d-c)k`. That number is independent of the horizontal coordinate. Integrating once more multiplies it by $`b-a`. The result is the area times the density, also valid for rectangles of zero width or height.

Reading note. The inner integral records the height of a vertical slice. The outer integral accounts for the width.
-/

theorem rectangle (a b c d k : ℝ) :
    (∫ _x in a..b, ∫ _y in c..d, k) = (b-a)*(d-c)*k := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-!
### 11.02 · Separation of variables

[Print · p. 146](books/Calculus.pdf#page=146)

Exercise 11.02. On $`[a,b]\times[c,d]` suppose $`f,g` are continuous real functions of one variable. Factor the repeated integral of $`f(x)g(y)` into two ordinary integrals.

Hint. For each fixed $`x`, the factor $`f(x)` is constant with respect to $`y`. The next step treats the entire inner integral as a scalar.

Solution. Continuity on the closed rectangle ensures integrability. Fubini’s theorem identifies the double integral with the repeated one. Lean verifies the repeated integral identity. First hold $`x` fixed, which makes $`f(x)` constant during integration in $`y`. The result is $`f(x)` times the single number $`\int_c^d g(y)\,dy`. Pull that number out of the remaining integral to obtain the product.

Scope. A totalized iterated integral identity. Integrability and the Fubini step require separate justification.
-/

theorem separate (f g : ℝ → ℝ) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f x * g y) =
      (∫ x in a..b, f x) * (∫ y in c..d, g y) := by
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-!
### 11.03 · All monomial moments on a square

[Print · p. 147](books/Calculus.pdf#page=147)

Theorem 11.03. For nonnegative integers $`m,n`, integrate $`x^m y^n` on the unit square. The result is $`1/((m+1)(n+1))`.

Proof. The rectangle and the density both separate into independent factors. Apply the preceding formula to $`x^m` and $`y^n`. The one-dimensional power rule gives the factors $`1/(m+1)` and $`1/(n+1)`. Both denominators are positive, including when either exponent is zero.

Reading note. The two exponents are independent. Setting one to zero leaves the corresponding one-variable moment.
-/

theorem squareMoment (m n : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x^m * y^n) =
      1 / (((m : ℝ)+1)*(n+1 : ℝ)) := by
  rw [separate (fun x => x^m) (fun y => y^n), integral_pow, integral_pow]
  simp [mul_comm]

/-!
### 11.04 · A symmetric polynomial on the square

[Print · p. 148](books/Calculus.pdf#page=148)

Exercise 11.04. Evaluate the repeated integral of $`xy(x+y)` for $`0\le x,y\le1`.

Hint. Expand the polynomial into two products of powers. Exchanging the coordinates interchanges those products.

Solution. Expand to $`x^2y+xy^2` before integrating. At fixed $`x`, the two terms give $`x^2/2` and $`x/3`. These are continuous functions of $`x`, so linearity applies again. Their integrals over $`[0,1]` both equal $`1/6`, giving a total of $`1/3`.
-/

theorem squarePolynomial :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x*y*(x+y)) = 1/3 := by
  have split (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      (∫ x in (0 : ℝ)..1, f x + g x) =
        (∫ x in (0 : ℝ)..1, f x) + (∫ x in (0 : ℝ)..1, g x) :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  have inner (x : ℝ) :
      (∫ y in (0 : ℝ)..1, x*y*(x+y)) = x^2/2+x/3 := by
    simp_rw [show ∀ y : ℝ, x*y*(x+y) = x^2*y+x*y^2 from fun y => by ring]
    rw [split (fun y => x^2*y) (fun y => x*y^2)
      (by fun_prop) (by fun_prop)]
    rw [intervalIntegral.integral_const_mul (x^2) (fun y => y),
      intervalIntegral.integral_const_mul x (fun y => y^2),
      integral_id, integral_pow]
    norm_num
    ring
  simp_rw [inner]
  rw [split (fun x => x^2/2) (fun x => x/3) (by fun_prop) (by fun_prop)]
  norm_num [intervalIntegral.integral_div, integral_id, integral_pow]

/-!
### 11.05 · A shifted sine

[Print · p. 149](books/Calculus.pdf#page=149)

Exercise 11.05. Over the square $`[0,\pi/2]^2`, calculate the integral of $`\sin(x+y)`.

Hint. The sum inside the sine does not separate as a product. Integrate with one argument fixed.

Solution. At fixed $`x`, substitute $`s=x+y`. The inner integral is $`\cos x-\cos(x+\pi/2)=\cos x+\sin x`. Each term integrates to $`1` over the quarter period. Adding the two terms gives $`2`, and the positive answer agrees with the sign of the original integrand.
-/

theorem shiftedSine :
    (∫ x in (0 : ℝ)..Real.pi/2,
      ∫ y in (0 : ℝ)..Real.pi/2, Real.sin (x+y)) = 2 := by
  simp_rw [integral_comp_add_left Real.sin, integral_sin, add_zero,
    Real.cos_add_pi_div_two, sub_neg_eq_add]
  rw [intervalIntegral.integral_add
    (Real.continuous_cos.intervalIntegrable _ _)
    (Real.continuous_sin.intervalIntegrable _ _), integral_cos, integral_sin]
  norm_num

/-!
### 11.06 · A moving upper boundary

[Print · p. 150](books/Calculus.pdf#page=150)

Example 11.06. For $`h\ge0`, compute the area between $`y=0` and $`y=x` over $`0\le x\le h` by integrating $`1`.

Solution. The upper boundary changes with $`x`. Freeze the outer coordinate and integrate the constant density $`1` from $`0` to $`x`. This gives the vertical length $`x`. The outer integral is then $`h^2/2`, in agreement with the elementary base times height formula for a triangle.

Reading note. The upper limit of the inner integral depends on the outer variable. This is what distinguishes the region from a rectangle.
-/

theorem lowerTriangle (h : ℝ) :
    (∫ x in (0 : ℝ)..h, ∫ _y in (0 : ℝ)..x, (1 : ℝ)) = h^2/2 := by
  simp [intervalIntegral.integral_const, integral_id]

/-!
### 11.07 · A first moment of the triangle

[Print · p. 151](books/Calculus.pdf#page=151)

Exercise 11.07. Compute the first moment about the $`x` axis of the uniform triangle $`0\le y\le x\le1` with unit density.

Hint. For a moment about the horizontal axis, the distance factor is the vertical coordinate.

Solution. Weight each area element by its vertical coordinate $`y`. The inner integral $`\int_0^x y\,dy` gives $`x^2/2`, so the outer integral contributes $`1/6`. Dividing by the triangular area $`1/2` would give vertical centroid coordinate $`1/3`.
-/

theorem firstMoment :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, y) = 1/6 := by
  norm_num [integral_id, intervalIntegral.integral_div, integral_pow]

/-!
### 11.08 · Green's formula in two slicing orders

[Print · p. 152](books/Calculus.pdf#page=152)

Theorem 11.08. On $`[a,b]\times[c,d]` with $`a<b` and $`c<d` let $`P_y=U` and $`Q_x=V` with continuous partials and continuous $`P,Q`. Show that $`\iint V\,dx\,dy-\iint U\,dy\,dx` equals the sum of the right minus left $`Q` integral and the bottom minus top $`P` integral.

Proof. At height $`y`, integrate $`Q_x` from $`a` to $`b` to obtain $`Q(b,y)-Q(a,y)`. At position $`x`, integrate $`P_y` from $`c` to $`d` to obtain $`P(x,d)-P(x,c)`. Subtract the second result from the first after the outer integrations. The induced boundary orientation is counterclockwise. Keeping the two slicing orders avoids any exchange of integrals.

Reading note. The two partial derivatives are integrated in different orders so that each can be evaluated along its own coordinate.

Scope. The formal result retains the two outer integrals of differences and assumes inner integrability.
-/

theorem greenSlices (P Q U V : ℝ → ℝ → ℝ) (a b c d : ℝ)
    (hp : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d,
      HasDerivAt (P x) (U x y) y)
    (hq : ∀ y ∈ Set.uIcc c d, ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun z => Q z y) (V x y) x)
    (hu : ∀ x ∈ Set.uIcc a b, IntervalIntegrable (U x) volume c d)
    (hv : ∀ y ∈ Set.uIcc c d,
      IntervalIntegrable (fun x => V x y) volume a b) :
    (∫ y in c..d, ∫ x in a..b, V x y) -
    (∫ x in a..b, ∫ y in c..d, U x y) =
    (∫ y in c..d, Q b y - Q a y) - (∫ x in a..b, P x d - P x c) := by
  apply congrArg₂ (· - ·)
  · apply integral_congr
    intro y hy
    exact integral_eq_sub_of_hasDerivAt (hq y hy) (hv y hy)
  · apply integral_congr
    intro x hx
    exact integral_eq_sub_of_hasDerivAt (hp x hx) (hu x hx)

/-!
### 11.09 · The polar area factor

[Print · p. 153](books/Calculus.pdf#page=153)

Lemma 11.09. For the polar map $`(r,\theta)\mapsto(r\cos\theta,r\sin\theta)`, evaluate the determinant of its two derivative columns.

Proof. The radial derivative is $`(\cos\theta,\sin\theta)` and the angular derivative is $`(-r\sin\theta,r\cos\theta)`. Taking their determinant leaves $`r(\cos^2\theta+\sin^2\theta)=r`. For $`r\ge0` this is its own absolute value. At $`r=0` the determinant vanishes, explaining the singular coordinate there.

Reading note. The determinant is signed. For nonnegative radius, taking its absolute value leaves the same factor.

Scope. Jacobian determinant from the two given derivative columns.
-/

theorem polarFactor (r t : ℝ) :
    Real.cos t * (r*Real.cos t) - (-r*Real.sin t)*Real.sin t = r := by
  calc
    _ = r*(Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    _ = r := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-!
### 11.10 · Rescaling both coordinates

[Print · p. 154](books/Calculus.pdf#page=154)

Theorem 11.10. For a continuous density $`f` on $`[0,h]\times[0,k]` with $`h,k>0`, show that its repeated integral equals $`hk` times the unit-square integral of $`f(hu,kv)`.

Proof. First rescale the inner integration variable by $`y=kv`. Its differential contributes $`k`, independent of the outer coordinate, so this factor can leave the outer integral. Rescale $`x=hu` to get the second factor $`h`. Multiplying them yields the determinant of the diagonal scaling map.

Reading note. The formal rescaling identity is algebraically more general than the continuous case. Continuity guarantees ordinary finite integrals in the application.
-/

theorem scaleBox (f : ℝ → ℝ → ℝ) (h k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    (∫ x in (0 : ℝ)..h, ∫ y in (0 : ℝ)..k, f x y) =
    h*k*(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (h*u) (k*v)) := by
  simp_rw [integral_comp_mul_left _ hk.ne', smul_eq_mul, mul_zero, mul_one]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_mul_left (fun x => ∫ y in (0 : ℝ)..k, f x y) hh.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  field_simp

/-!
### 11.11 · Disk area in polar coordinates

[Print · p. 155](books/Calculus.pdf#page=155)

Example 11.11. After the polar substitution for a disk of radius $`R\ge0`, evaluate $`\int_0^{2\pi}\int_0^R r\,dr\,d\theta`.

Solution. Use the radial factor from the previous calculation of the determinant. Integrating $`r` from $`0` to $`R` produces $`R^2/2`. This number is independent of angle, so the full angular range contributes the factor $`2\pi`. The area is therefore $`\pi R^2`.

Reading note. The computation begins in polar coordinates. The extra radial factor comes from the preceding determinant calculation.

Scope. The polar integral for a disk after substitution.
-/

theorem polarArea (R : ℝ) :
    (∫ _t in (0 : ℝ)..2*Real.pi, ∫ r in (0 : ℝ)..R, r) = Real.pi*R^2 := by
  rw [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-!
### 11.12 · A nested solid

[Print · p. 156](books/Calculus.pdf#page=156)

Exercise 11.12. Evaluate the volume of $`0\le z\le y\le x\le h` for $`h\ge0`.

Hint. Read the nesting from inside out. The innermost interval has length $`y`, and the next integral has upper limit $`x`.

Solution. Hold $`x` and $`y` fixed. The $`z` interval has length $`y`, so the next integral gives $`x^2/2`. The remaining integral over $`0\le x\le h` is $`h^3/6`. This also agrees with the six possible orderings of three coordinates in a cube.
-/

theorem orderedSolid (h : ℝ) :
    (∫ x in (0 : ℝ)..h, ∫ y in (0 : ℝ)..x,
      ∫ _z in (0 : ℝ)..y, (1 : ℝ)) = h^3/6 := by
  norm_num [intervalIntegral.integral_const, integral_id,
    intervalIntegral.integral_div, integral_pow]
  ring

end Course.C11

namespace Course.C12

/-!
## 12. Surface area, flux and orientation

[Illustration and contents · p. 157](books/Calculus.pdf#page=157) · [Practice](MathBooks/CalculusPractice/?chapter=12)

Two parameter directions give tangent vectors $`r_u,r_v`. Their cross product $`N` encodes both a normal direction and the local area scale. Integrate $`\|N\|` for area and $`F(r)\cdot N` for oriented flux. Reversing the parameters reverses the normal.

Reading note. A small parameter rectangle maps approximately to a parallelogram. The vector area points perpendicular to its two sides.
-/

/-!
### 12.01 · A normal from two tangent vectors

[Print · p. 158](books/Calculus.pdf#page=158)

Lemma 12.01. For $`u,v\in\mathbb R^3`, show that $`u\times v` is perpendicular to both. Use Cartesian coordinates with the ordinary dot product.

Proof. The first component of $`u\times v` is $`u_2v_3-u_3v_2`, with the others obtained by cyclic permutation. In the dot product with $`u`, each term $`u_i u_j v_k` occurs twice with opposite signs. The same cancellation holds against $`v`. At a regular point the cross product is nonzero and determines a normal direction.

Reading note. The triple is represented by nested ordered pairs. The dot and cross products are given explicitly in these coordinates.
-/

abbrev Triple := ℝ × ℝ × ℝ

def ip (u v : Triple) : ℝ :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def cross (u v : Triple) : Triple :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2,
    u.1*v.2.1-u.2.1*v.1)

theorem normal (u v : Triple) :
    ip (cross u v) u = 0 ∧ ip (cross u v) v = 0 := by
  constructor <;> unfold ip cross <;> dsimp <;> ring

/-!
### 12.02 · The Gram determinant for area

[Print · p. 159](books/Calculus.pdf#page=159)

Theorem 12.02. Prove $`\|u\times v\|^2=(u\cdot u)(v\cdot v)-(u\cdot v)^2` in $`\mathbb R^3`, using $`\|w\|^2=w\cdot w`.

Proof. Expand the two products on the right. The diagonal terms $`u_i^2v_i^2` cancel. For each unordered pair of distinct indices $`i,j`, the terms that remain combine to $`(u_i v_j-u_j v_i)^2`. The three squares are precisely the squared components of the cross product.

Reading note. Squaring the area avoids a square root and leaves an identity in six real coordinates.
-/

theorem gramArea (u v : Triple) :
    ip (cross u v) (cross u v) = ip u u * ip v v - (ip u v)^2 := by
  unfold ip cross
  dsimp
  ring

/-!
### 12.03 · A parabolic patch

[Print · p. 160](books/Calculus.pdf#page=160)

Exercise 12.03. For $`r(u,v)=(u+v,u-v,4v^2)` compute $`\|r_u\times r_v\|`.

Hint. The formal calculation begins with the two tangent vectors. Check that the factor $`8v` occurs only in the second one.

Solution. Differentiating on paper gives the tangent columns $`(1,1,0)` and $`(1,-1,8v)`. Lean takes these columns as inputs. Their cross product is $`(8v,-8v,-2)`. The squared length is $`64v^2+64v^2+4`, so the area factor is $`\sqrt{128v^2+4}`. It stays positive even where the height derivative vanishes.

Scope. Cross product and length from tangent vectors.
-/

theorem parabolicPatch (v : ℝ) :
    let n := cross (1,1,0) (1,-1,8*v)
    Real.sqrt (ip n n) = Real.sqrt (128*v^2+4) := by
  dsimp [ip, cross]
  congr 1
  ring

/-!
### 12.04 · A cylinder along the first axis

[Print · p. 161](books/Calculus.pdf#page=161)

Exercise 12.04. For $`r(u,v)=(u,a\sin v,a\cos v)`, find the Cartesian equation and the oriented vector $`r_u\times r_v`.

Hint. The sign of the third component of the second tangent vector controls the orientation of the resulting normal.

Solution. Since $`\sin^2v+\cos^2v=1`, the last two components satisfy $`y^2+z^2=a^2`. The first coordinate is free. The derivatives are $`(1,0,0)` and $`(0,a\cos v,-a\sin v)`. Their product is $`(0,a\sin v,a\cos v)`, pointing away from the axis whenever $`a\ne0`.

Scope. Surface equation and cross product from tangent vectors.
-/

theorem cylinder (a v : ℝ) :
    (a*Real.sin v)^2 + (a*Real.cos v)^2 = a^2 ∧
    cross (1,0,0) (0,a*Real.cos v,-a*Real.sin v) =
      (0,a*Real.sin v,a*Real.cos v) := by
  constructor
  · rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  · simp [cross]

/-!
### 12.05 · Graph area and orientation

[Print · p. 162](books/Calculus.pdf#page=162)

Lemma 12.05. At a point where $`f` is differentiable, consider the graph $`z=f(x,y)`. Let $`p=f_x` and $`q=f_y`. Show the upward area vector is $`(-p,-q,1)` and its squared length is $`1+p^2+q^2`.

Proof. The graph parametrization has tangent vectors $`(1,0,p)` and $`(0,1,q)`. Taking their cross product in this order produces third component $`1`, fixing the upward orientation. Its dot product with itself is $`p^2+q^2+1`. The positive square root is the scalar area factor.

Reading note. The final coordinate of the area vector is positive. This records the chosen orientation without a separate normalization.

Scope. The given tangent vectors determine an area vector. Differentiability justifies those tangent vectors.
-/

theorem graphNormal (p q : ℝ) :
    let n := cross (1,0,p) (0,1,q)
    n = (-p,-q,1) ∧ ip n n = 1+p^2+q^2 := by
  simp [cross, ip]
  ring

/-!
### 12.06 · A sloping roof

[Print · p. 163](books/Calculus.pdf#page=163)

Example 12.06. Evaluate the area integral for the graph $`z=2x+2y` over $`0\le x\le3` and $`0\le y\le2`.

Solution. Both partial derivatives equal $`2`. The upward vector is $`(-2,-2,1)`, with length $`\sqrt{4+4+1}=3`. The area integral multiplies this constant by the base area $`3\cdot2`, giving $`18`. The factor $`3` measures how much the tilted graph stretches its projection.

Reading note. The square root is constant over the entire base. The Lean proof verifies its positive value before integrating.

Scope. Area integral for the indicated graph.
-/

theorem roof :
    (∫ _x in (0 : ℝ)..3, ∫ _y in (0 : ℝ)..2,
      Real.sqrt (1+2^2+2^2)) = 18 := by
  have h : Real.sqrt (1+2^2+2^2) = 3 := by
    rw [show (1+2^2+2^2 : ℝ) = 3^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [h, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-!
### 12.07 · Changing tangent coordinates

[Print · p. 164](books/Calculus.pdf#page=164)

Theorem 12.07. Let $`u,v` be tangent vectors. Replace them by $`au+bv` and $`cu+dv`. Prove that their cross product is $`(ad-bc)(u\times v)`.

Proof. Expand the cross product using bilinearity. The two products of a vector with itself vanish. The two mixed terms are $`ad(u\times v)` and $`bc(v\times u)`. Interchanging the factors changes the sign, leaving the determinant $`ad-bc`. A negative value reverses orientation.

Reading note. A negative determinant reverses orientation. The signed vector identity retains information that an area formula would discard.
-/

theorem changeFrame (u v : Triple) (a b c d : ℝ) :
    cross (a • u + b • v) (c • u + d • v) =
      (a*d-b*c) • cross u v := by
  ext <;> simp [cross] <;> ring

/-!
### 12.08 · Flux through a triangle by projection

[Print · p. 165](books/Calculus.pdf#page=165)

Exercise 12.08. Calculate the upward flux of $`F=(x,y,z)` through the triangle with intercepts $`1` on all three positive coordinate axes, using a graph over the $`xy` plane.

Hint. The upward graph normal already contains the area scaling. Multiplying by its length again would count that factor twice.

Solution. The graph $`z=1-x-y` has upward area vector $`(1,1,1)`. Its dot product with $`(x,y,1-x-y)` equals $`1`. For each $`x` between $`0` and $`1`, the $`y` interval is $`[0,1-x]`. Lean checks the resulting iterated integral. Integrating the resulting width $`1-x` gives flux $`1/2`.

Scope. Lean evaluates the parameter integral derived in the solution.
-/

theorem projectedFlux :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1-x),
      ip (x,y,1-x-y) (1,1,1)) = 1/2 := by
  have e (x y : ℝ) : ip (x,y,1-x-y) (1,1,1) = 1 := by
    unfold ip
    dsimp
    ring
  simp only [e, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one]
  rw [intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _)]
  norm_num [intervalIntegral.integral_const, integral_id]

/-!
### 12.09 · The triangle in oblique parameters

[Print · p. 166](books/Calculus.pdf#page=166)

Exercise 12.09. Recompute the upward flux of $`F=(x,y,z)` through the positive coordinate intercept triangle using $`r=(u+v,u-v,1-2u)`.

Hint. Track the orientation before integrating over the triangular parameter region. Reversing the cross product corrects the sign.

Solution. Nonnegative coordinates require $`0\le u\le1/2` and $`-u\le v\le u`. The vector $`r_u\times r_v=(-2,-2,-2)` points downward. Negate it to get $`(2,2,2)`, whose dot product with $`r` equals $`2`. Thus the inner integral is $`4u`, and integration from $`0` to $`1/2` gives $`1/2`.

Scope. Lean evaluates the parameter integral derived in the solution.
-/

theorem obliqueFlux :
    (∫ u in (0 : ℝ)..(1/2), ∫ v in -u..u,
      ip (u+v,u-v,1-2*u) (2,2,2)) = 1/2 := by
  have e (u v : ℝ) : ip (u+v,u-v,1-2*u) (2,2,2) = 2 := by
    unfold ip
    dsimp
    ring
  simp_rw [e, intervalIntegral.integral_const, smul_eq_mul,
    show ∀ u : ℝ, (u - -u)*2 = 4*u from fun u => by ring]
  rw [intervalIntegral.integral_const_mul 4 (fun u : ℝ => u), integral_id]
  norm_num

/-!
### 12.10 · Stokes on a horizontal disk

[Print · p. 167](books/Calculus.pdf#page=167)

Example 12.10. For $`F=(-y,x,0)` on a horizontal disk of radius $`R>0` centered at the origin, compare the counterclockwise circulation and the upward flux of the curl using their parameter integrals.

Solution. On the circle $`(R\cos t,R\sin t,0)` the field equals the tangent velocity, so the work density is $`R^2`. The curl is $`(0,0,2)`, with upward component $`2`. The polar area factor contributes $`r` on the disk. Lean verifies equality of these reduced integrals, each equal to $`2\pi R^2`.

Reading note. The formal equality compares the two parametrized integrals after the boundary velocity and curl have been evaluated.

Scope. Disk and rotation field with explicit parameter integrals.
-/

theorem diskStokes (R : ℝ) :
    (∫ _t in (0 : ℝ)..2*Real.pi, R^2) =
      ∫ _t in (0 : ℝ)..2*Real.pi, ∫ r in (0 : ℝ)..R, 2*r := by
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul 2 (fun r : ℝ => r), integral_id,
    smul_eq_mul, smul_eq_mul]
  ring

/-!
### 12.11 · Curl of a rigid rotation

[Print · p. 168](books/Calculus.pdf#page=168)

Exercise 12.11. For constant $`A=(a,b,c)` and position $`r=(x,y,z)` prove $`\operatorname{curl}(A\times r)=2A`.

Hint. Each component subtracts two first derivatives. Read the signs in cyclic order.

Solution. The field is $`(bz-cy,cx-az,ay-bx)`. Its first curl component is $

Scope. Curl from the component partial derivatives.
-/

theorem rigidRotation (a b c x y z : ℝ) :
    (deriv (fun t => a*t-b*x) y - deriv (fun t => c*x-a*t) z,
     deriv (fun t => b*t-c*y) z - deriv (fun t => a*y-b*t) x,
     deriv (fun t => c*t-a*z) x - deriv (fun t => b*z-c*t) y) =
      (2*a,2*b,2*c) := by
  have pos (u w s : ℝ) : deriv (fun t => u*t-w) s = u := by
    simp
  have neg (u w s : ℝ) : deriv (fun t => w-u*t) s = -u := by
    simp
  simp only [pos, neg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-!
### 12.12 · Vertical flux in a box

[Print · p. 169](books/Calculus.pdf#page=169)

Theorem 12.12. For a vertical field $`(0,0,F)` in a rectangular box, let $`G=\partial_z F` with continuous $`F,G`. Integrate the divergence $`G` vertically and then over the base. Show the result equals the integral of the top value of $`F` minus its bottom value.

Proof. On a fixed vertical segment, the fundamental theorem of calculus integrates $`G` to the change in $`F`. Integrate this identity over both base coordinates. The top has outward normal $`(0,0,1)` and the bottom has its negative. Every vertical side has horizontal normal and therefore contributes zero.

Reading note. The fundamental theorem is applied on each vertical segment. The two remaining integrals sum the resulting boundary differences.

Scope. The inner integral is evaluated using a derivative on each vertical segment. The outward orientation is explained above.
-/

theorem verticalFlux (F G : ℝ → ℝ → ℝ → ℝ) (a b c d l h : ℝ)
    (he : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d,
      ∀ z ∈ Set.uIcc l h, HasDerivAt (F x y) (G x y z) z)
    (hi : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d,
      IntervalIntegrable (G x y) volume l h) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in l..h, G x y z) =
      ∫ x in a..b, ∫ y in c..d, F x y h - F x y l := by
  apply integral_congr
  intro x hx
  apply integral_congr
  intro y hy
  exact integral_eq_sub_of_hasDerivAt (he x hx y hy) (hi x hx y hy)

end Course.C12

namespace Course.C13

/-!
## 13. Events and probability

[Illustration and contents · p. 170](books/Calculus.pdf#page=170) · [Practice](MathBooks/CalculusPractice/?chapter=13)

An event is a set of outcomes. Start with a law on the full power set and require additivity only for disjoint pairs. This setting includes every finite sample space with point masses. For the last problems we study countable sums directly through convergent series.

Reading note. The overlap contributes to both individual masses. Counting the union once requires subtracting that overlap once.
-/

/-!
### 13.01 · Take the overlap out first

[Print · p. 171](books/Calculus.pdf#page=171)

Exercise 13.01. For events $`A,B\subseteq\Omega`, show that $`A\setminus B` and $`B` partition $`A\cup B` into disjoint pieces, and that $`A\cap B` and $`A\setminus B` do the same for $`A`. Empty pieces are allowed.

Hint. The disjointness and union properties are separate claims. Both are needed to invoke finite additivity.

Solution. An outcome in $`A\setminus B` lies outside $`B`, excluding both $`B` and $`A\cap B`. For the first union, assign every outcome of $`B` to $`B` and the remaining outcomes of $`A` to the difference. For the second, restrict attention to outcomes of $`A` and ask whether each lies in $`B`. The same yes-or-no test proves both identities.
-/

theorem splitEvents {Ω : Type*} (A B : Set Ω) :
    Disjoint (A \ B) B ∧ (A \ B) ∪ B = A ∪ B ∧
    Disjoint (A ∩ B) (A \ B) ∧ (A ∩ B) ∪ (A \ B) = A := by
  refine ⟨disjoint_sdiff_left, Set.sdiff_union_self, ?_, inter_union_sdiff A B⟩
  exact Set.disjoint_left.mpr fun _ h k => k.2 h.2

/-!
### 13.02 · A probability model and its empty event

[Print · p. 172](books/Calculus.pdf#page=172)

Lemma 13.02. Take all subsets of $`\Omega` as events. Let $`P` have nonnegative real values, total mass one, and additivity on disjoint pairs. Prove that $`P(\varnothing)=0`.

Proof. The empty set is disjoint from itself. The union of two copies remains empty, so finite additivity gives $`P(\varnothing)=2P(\varnothing)`. Subtract one copy. Only additivity is needed here. We keep the other two assumptions in the definition because they will control inequalities and complements.

Reading note. The structure groups the three assumptions on a law. The empty-event theorem uses only its disjoint-addition field.
-/

structure Law (Ω : Type*) where
  p : Set Ω → ℝ
  pos : ∀ A, 0 ≤ p A
  total : p Set.univ = 1
  add : ∀ A B, Disjoint A B → p (A ∪ B) = p A + p B

theorem emptyMass {Ω : Type*} (P : Law Ω) : P.p ∅ = 0 := by
  have h := P.add ∅ ∅ (by simp)
  simp only [Set.empty_union] at h
  linarith

/-!
### 13.03 · The mass of a difference

[Print · p. 173](books/Calculus.pdf#page=173)

Lemma 13.03. For a law $`P` as above and arbitrary events $`A,B`, prove $`P(A\setminus B)=P(A)-P(A\cap B)`.

Proof. Use the second disjoint decomposition from the first exercise. Additivity gives $`P(A)=P(A\cap B)+P(A\setminus B)`. Move the intersection term to the other side. Removing $`B` only costs the mass that $`B` shares with $`A`.

Reading note. The removed mass is an intersection. Replacing it by the whole mass of $`B` would require an inclusion hypothesis.
-/

theorem difference {Ω : Type*} (P : Law Ω) (A B : Set Ω) :
    P.p (A \ B) = P.p A - P.p (A ∩ B) := by
  obtain ⟨_, _, hd, hu⟩ := splitEvents A B
  have h := P.add _ _ hd
  rw [hu] at h
  linarith

/-!
### 13.04 · Inclusion and exclusion

[Print · p. 174](books/Calculus.pdf#page=174)

Theorem 13.04. Show that $`P(A\cup B)=P(A)+P(B)-P(A\cap B)`.

Proof. Decompose the union into $`A\setminus B` and $`B`. These two sets are disjoint, so their masses add. Substitute the difference formula. The overlap term appears with a minus sign because adding the two original probabilities counts each outcome in the overlap twice.

Reading note. Two earlier results appear here, a disjoint decomposition and the formula for a difference.
-/

theorem unionMass {Ω : Type*} (P : Law Ω) (A B : Set Ω) :
    P.p (A ∪ B) = P.p A + P.p B - P.p (A ∩ B) := by
  obtain ⟨hd, hu, _⟩ := splitEvents A B
  rw [← hu, P.add _ _ hd, difference]
  ring

/-!
### 13.05 · Order of events and order of probabilities

[Print · p. 175](books/Calculus.pdf#page=175)

Theorem 13.05. Suppose $`A\subseteq B`. Prove $`P(A)\le P(B)`.

Proof. Split $`B` into $`B\setminus A` and $`A`. The inclusion ensures that the union is precisely $`B`. Additivity gives $`P(B)=P(B\setminus A)+P(A)`, and the extra term is nonnegative. Strict containment alone would allow equality if the extra outcomes have zero mass.

Reading note. Check which event is contained in the other before choosing the order of subtraction.
-/

theorem monotoneMass {Ω : Type*} (P : Law Ω) {A B : Set Ω}
    (h : A ⊆ B) : P.p A ≤ P.p B := by
  have e := P.add (B \ A) A disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset h] at e
  linarith [P.pos (B \ A)]

/-!
### 13.06 · Bracket a union

[Print · p. 176](books/Calculus.pdf#page=176)

Exercise 13.06. Establish the entire chain $`P(A\cap B)\le P(A)\le P(A\cup B)\le P(A)+P(B)`.

Hint. The last inequality is the only one that uses inclusion and exclusion. The other two follow from set containment.

Solution. The intersection lies in $`A` and $`A` lies in the union, proving the first two comparisons by monotonicity. For the last, replace the union by its inclusion-exclusion expression. Dropping the nonnegative overlap from the subtracted part can only increase the result.
-/

theorem brackets {Ω : Type*} (P : Law Ω) (A B : Set Ω) :
    P.p (A ∩ B) ≤ P.p A ∧ P.p A ≤ P.p (A ∪ B) ∧
    P.p (A ∪ B) ≤ P.p A + P.p B := by
  refine ⟨monotoneMass P inter_subset_left,
    monotoneMass P subset_union_left, ?_⟩
  rw [unionMass]
  exact sub_le_self _ (P.pos _)

/-!
### 13.07 · Six probabilities from three

[Print · p. 177](books/Calculus.pdf#page=177)

Exercise 13.07. Write $`a=P(A)`, $`b=P(B)` and $`c=P(A\cap B)`. Determine the masses of $`A^c,B^c,A\cup B,A^c\cup B^c,A^c\cup B,A\cap B^c` in this order.

Hint. The local complement equation is proved once for an arbitrary event and reused for several different sets.

Solution. The sets $`E` and $`E^c` partition the whole space, giving $`P(E^c)=1-P(E)`. The first three answers are $`1-a,1-b,a+b-c`. De Morgan's law turns the fourth event into $`(A\cap B)^c`, of mass $`1-c`. The last event is $`A\setminus B`, of mass $`a-c`, and the fifth is its complement, of mass $`1-a+c`.
-/

theorem sixMasses {Ω : Type*} (P : Law Ω) (A B : Set Ω) :
    let a := P.p A
    let b := P.p B
    let c := P.p (A ∩ B)
    P.p Aᶜ = 1-a ∧ P.p Bᶜ = 1-b ∧ P.p (A ∪ B) = a+b-c ∧
    P.p (Aᶜ ∪ Bᶜ) = 1-c ∧ P.p (Aᶜ ∪ B) = 1-a+c ∧
    P.p (A ∩ Bᶜ) = a-c := by
  have hc (E : Set Ω) : P.p Eᶜ = 1 - P.p E := by
    have e := P.add E Eᶜ disjoint_compl_right
    rw [Set.union_compl_self, P.total] at e
    linarith
  refine ⟨hc A, hc B, unionMass P A B, ?_, ?_, difference P A B⟩
  · rw [← Set.compl_inter, hc]
  · rw [← compl_compl B, ← Set.compl_inter, hc, compl_compl]
    change 1 - P.p (A \ B) = _
    rw [difference]
    ring

/-!
### 13.08 · A survey with a large overlap

[Print · p. 178](books/Calculus.pdf#page=178)

Example 13.08. A survey has $`1000` respondents, of whom $`400` meet criterion $`A` and $`300` meet criterion $`B`. Exactly $`200` meet both. Under uniform sampling, compute the probabilities of neither, only $`A`, and at least one.

Solution. Under uniform sampling the probability of an event is its count divided by $`1000`. The three given proportions are $`2/5,3/10,1/5`. The union has mass $`2/5+3/10-1/5=1/2`. Its complement also has mass $`1/2`. To find the mass of $`A` alone, subtract the shared $`1/5` from $`2/5` to obtain $`1/5`.

Reading note. The formal hypotheses start after the survey counts have been divided by the population size.

Scope. The calculation starts from the three probabilities, after dividing the survey counts by the total.
-/

theorem survey {Ω : Type*} (P : Law Ω) (A B : Set Ω)
    (ha : P.p A = 2/5) (hb : P.p B = 3/10) (hc : P.p (A ∩ B) = 1/5) :
    P.p (A ∪ B)ᶜ = 1/2 ∧ P.p (A \ B) = 1/5 ∧ P.p (A ∪ B) = 1/2 := by
  rw [(sixMasses P (A ∪ B) B).1, difference, unionMass, ha, hb, hc]
  norm_num

/-!
### 13.09 · The two orders of conditioning

[Print · p. 179](books/Calculus.pdf#page=179)

Exercise 13.09. For events with positive probabilities define $`P(A\mid B)=P(A\cap B)/P(B)`. Recover the joint probability from either conditional probability and its conditioning mass.

Hint. Each direction cancels a different denominator. This accounts for the two nonzero assumptions.

Solution. Multiply the defining quotient by its denominator to recover $`P(A\cap B)`. The same cancellation with $`A` and $`B` interchanged recovers $`P(B\cap A)`, which is the same number. Both cancellations require a nonzero conditioning probability, even in a formal system where division is a total operation.
-/

def condMass {Ω : Type*} (P : Law Ω) (A B : Set Ω) :=
  P.p (A ∩ B) / P.p B

theorem twoOrders {Ω : Type*} (P : Law Ω) (A B : Set Ω)
    (ha : P.p A ≠ 0) (hb : P.p B ≠ 0) :
    P.p (A ∩ B) = P.p B * condMass P A B ∧
    P.p (A ∩ B) = P.p A * condMass P B A := by
  unfold condMass
  rw [Set.inter_comm B A]
  constructor <;> field_simp

/-!
### 13.10 · Updating a prior

[Print · p. 180](books/Calculus.pdf#page=180)

Theorem 13.10. Assume $`P(A),P(B)>0`. Show that $`P(A\mid B)=P(A)P(B\mid A)/P(B)`.

Proof. The numerator on the right is the probability of being in both events, using the product rule with $`A` as the conditioning event. Dividing by $`P(B)` rescales the mass on the part of the sample space where $`B` is known to have occurred. This gives the conditional probability on the left.

Reading note. The numerator is a joint mass expressed in the opposite order. The denominator still refers to the observed event.
-/

theorem bayes {Ω : Type*} (P : Law Ω) (A B : Set Ω)
    (ha : 0 < P.p A) (hb : 0 < P.p B) :
    condMass P A B = P.p A * condMass P B A / P.p B := by
  rw [← (twoOrders P A B ha.ne' hb.ne').2]
  rfl

/-!
### 13.11 · Independence survives complementation

[Print · p. 181](books/Calculus.pdf#page=181)

Theorem 13.11. If $`P(A\cap B)=P(A)P(B)`, show that $`A` and $`B^c` are independent.

Proof. Write the new intersection as $`A\setminus B`. Its mass is $`P(A)-P(A\cap B)`, which factors as $`P(A)(1-P(B))` under the hypothesis. Replace the second factor by $`P(B^c)`. The proof uses no division, so the endpoint probabilities zero and one are included.

Reading note. Independence is expressed by a product of probabilities. This avoids conditioning on a possibly null event.
-/

theorem independentComplement {Ω : Type*} (P : Law Ω) (A B : Set Ω)
    (h : P.p (A ∩ B) = P.p A * P.p B) :
    P.p (A ∩ Bᶜ) = P.p A * P.p Bᶜ := by
  change P.p (A \ B) = _
  rw [difference, h, (sixMasses P B A).1]
  ring

/-!
### 13.12 · A first success at a finite time

[Print · p. 182](books/Calculus.pdf#page=182)

Exercise 13.12. Let $`0<p\le1`. In independent trials with success probability $`p`, show that the masses $`p(1-p)^n`, indexed by the number $`n\ge0` of preceding failures, sum to one.

Hint. The formal conclusion states convergence to one. The index zero corresponds to success on the first attempt.

Solution. Independence gives the product of $`n` failure probabilities followed by one success probability. The resulting ratio $`r=1-p` belongs to $`[0,1)`, so the geometric series converges to $`1/(1-r)`. Multiplication by $`p` gives $`p/(1-r)=1`. This proves convergence along with the value. At $`p=0` the proposed masses all vanish, which explains the strict lower bound.

Scope. The theorem proves convergence of the specified masses. The trial model explains why they have this form.
-/

theorem firstSuccess (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) :
    HasSum (fun n : ℕ => p * (1-p)^n) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hu)
    (sub_lt_self (1 : ℝ) hp)).mul_left p
  simpa [hp.ne'] using h

/-!
### 13.13 · A countable experiment with two endings

[Print · p. 183](books/Calculus.pdf#page=183)

Example 13.13. Let $`p+q=1` with $`p,q>0`. At stage $`n\ge0` assign the two terminal outcomes masses $`q^2p^n` and $`p^2q^n`. Show that their combined masses form a series of sum one.

Solution. In the first family, sum the geometric factor $`qp^n` and keep the remaining factor $`q` outside. This gives total mass $`q`. The second family similarly contributes $`p`. Adding the two convergent series term by term gives $`q+p=1`. Positivity of both parameters ensures that neither geometric ratio reaches one.

Reading note. Each family of terms is a scaled instance of the preceding geometric law. The two normalizing factors add to one.
-/

theorem endings (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (e : p+q = 1) :
    HasSum (fun n : ℕ => q^2*p^n + p^2*q^n) 1 := by
  have a := (firstSuccess q hq (by linarith)).mul_left q
  have b := (firstSuccess p hp (by linarith)).mul_left p
  rw [show 1-q = p by linarith] at a
  rw [show 1-p = q by linarith] at b
  convert a.add b using 1
  · funext n
    ring
  · linarith

/-!
### 13.14 · Stopping on the third toss

[Print · p. 184](books/Calculus.pdf#page=184)

Exercise 13.14. For $`0\le p\le1`, find the minimum and maximum of $`(1-p)^2p+p^2(1-p)` and give points of attainment.

Hint. The lower bound uses the product form. The upper bound and equality at the midpoint use the completed square.

Solution. To interpret the title, toss a coin independently with heads probability $`p` and stop at the first consecutive equal pair. Stopping on toss three means HTT or THH. The two disjoint strings give the two terms by independence. Factor the expression as $`p(1-p)`, a product of nonnegative factors. Its minimum is zero, attained at both endpoints. Completing the square gives $`1/4-(p-1/2)^2`. Thus the maximum is $`1/4`, attained at $`p=1/2`. Only $`p=1/2` makes the square vanish, so the maximizer is unique.

Scope. Bounds and attaining values for the polynomial. The experiment and uniqueness argument are given in words.
-/

theorem sharpStopping (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    let f := fun t : ℝ => (1-t)^2*t + t^2*(1-t)
    0 ≤ f p ∧ f p ≤ 1/4 ∧ f 0 = 0 ∧ f 1 = 0 ∧ f (1/2) = 1/4 := by
  dsimp
  rw [show (1-p)^2*p + p^2*(1-p) = p*(1-p) by ring]
  refine ⟨mul_nonneg hp (sub_nonneg.mpr hu), ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (p-1/2)]
  all_goals norm_num

end Course.C13

namespace Course.C14

/-!
## 14. Distributions and variability

[Illustration and contents · p. 185](books/Calculus.pdf#page=185) · [Practice](MathBooks/CalculusPractice/?chapter=14)

A real random variable assigns a number to each outcome. Its distribution function $`F(t)=P(X\le t)` accumulates mass up to and including $`t`. Expectations summarize location, while variance measures the mean squared distance from the mean.

Reading note. For the density $`2t` on $`[0,1]`, the shaded mass up to $`x` is $`x^2`. The full triangle has area one.
-/

/-!
### 14.01 · Which endpoint belongs to the interval?

[Print · p. 186](books/Calculus.pdf#page=186)

Exercise 14.01. Let $`X:\Omega\to\mathbb R` and let $`P` be a law from Chapter 13. For $`a<b` prove that $`a<X\le b` and $`X\le a` are disjoint, find their union, and compute the mass of the first event.

Hint. The event at the lower endpoint belongs to the lower piece. That convention determines the subtracted probability.

Solution. An outcome cannot satisfy both $`a<X` and $`X\le a`. Each outcome with $`X\le b` belongs to exactly one piece by comparison with $`a`. Conversely each piece lies in $`X\le b` since $`a<b`. Add their masses and subtract $`P(X\le a)`. Replacing the strict lower endpoint by a closed one could count an atom twice.
-/

theorem cut {Ω : Type*} (P : C13.Law Ω) (X : Ω → ℝ)
    (a b : ℝ) (hab : a < b) :
    let A := {i | a < X i ∧ X i ≤ b}
    let B := {i | X i ≤ a}
    Disjoint A B ∧ A ∪ B = {i | X i ≤ b} ∧
    P.p A = P.p {i | X i ≤ b} - P.p B := by
  intro A B
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge k) h.1
  have hu : A ∪ B = {i | X i ≤ b} := by
    ext i
    exact ⟨fun h => h.elim And.right (fun k => le_trans k hab.le),
      fun h => (lt_or_ge a (X i)).elim (fun k => .inl ⟨k,h⟩) Or.inr⟩
  refine ⟨hd, hu, ?_⟩
  rw [← hu, P.add A B hd, add_sub_cancel_right]

/-!
### 14.02 · Shape of a distribution function

[Print · p. 187](books/Calculus.pdf#page=187)

Theorem 14.02. In the same model put $`F(t)=P(X\le t)`. Prove $`0\le F(t)\le1` for every real $`t` and show that $`F` is nondecreasing.

Proof. Nonnegativity is part of the law. Each sublevel event lies in $`\Omega`, so its probability is bounded by the total mass one. If $`s\le t`, transitivity gives $`X\le s\Rightarrow X\le t`. Apply monotonicity of the law to these nested events. No continuity of $`X` is needed.

Reading note. The proof uses only order and the law of Chapter 13. It establishes bounds and monotonicity.
-/

def cdf {Ω : Type*} (P : C13.Law Ω) (X : Ω → ℝ) (t : ℝ) :=
  P.p {i | X i ≤ t}

theorem shape {Ω : Type*} (P : C13.Law Ω) (X : Ω → ℝ) :
    (∀ t, cdf P X t ∈ Icc (0 : ℝ) 1) ∧ Monotone (cdf P X) := by
  constructor
  · intro t
    exact ⟨P.pos _, (C13.monotoneMass P (subset_univ _)).trans_eq P.total⟩
  · intro s t h
    exact C13.monotoneMass P fun _ k => le_trans k h

/-!
### 14.03 · An increasing change of scale

[Print · p. 188](books/Calculus.pdf#page=188)

Theorem 14.03. Let $`Y=uX+v` with $`u>0` and $`v\in\mathbb R`. Prove $`F_Y(t)=F_X((t-v)/u)` for every real $`t`.

Proof. The condition $`uX+v\le t` is equivalent to $`uX\le t-v`. Division by $`u` preserves the inequality since $`u` is positive. We have identified the very same set of outcomes in two ways. Applying $`P` proves the formula even at a jump of the distribution.

Reading note. The inverse threshold is valid because the scale factor is strictly positive.
-/

theorem affineCDF {Ω : Type*} (P : C13.Law Ω) (X : Ω → ℝ)
    (u v t : ℝ) (hu : 0 < u) :
    cdf P (fun i => u * X i + v) t = cdf P X ((t-v)/u) := by
  unfold cdf
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, le_div_iff₀ hu]
  rw [mul_comm u, le_sub_iff_add_le]

/-!
### 14.04 · A uniform waiting time

[Print · p. 189](books/Calculus.pdf#page=189)

Example 14.04. For a uniform wait in $`[0,30]` minutes, compute the probability of waiting at least $`k` minutes for every $`0\le k\le30`. Express it as the integral of the density.

Solution. The density is the constant $`1/30` on this interval. Integrating over the remaining segment gives $`(30-k)/30=1-k/30`. This includes both extremes. At zero the whole interval remains, whereas at thirty only a single point remains, with integral zero.

Reading note. The integral is oriented. The range assumption on $`k` ensures the answer lies in the probability interval.

Scope. The result is an interval integral identity for the chosen density.
-/

theorem waitTail (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 30) :
    (∫ _t : ℝ in k..30, (1:ℝ)/30) = 1-k/30 ∧
    1-k/30 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · exact ⟨by linarith [hk.2], by linarith [hk.1]⟩

/-!
### 14.05 · A density that rises linearly

[Print · p. 190](books/Calculus.pdf#page=190)

Example 14.05. Consider the density $`2t` on $`[0,1]` and zero elsewhere. For $`0\le x\le1` integrate from zero to $`x` and show the result lies between zero and one.

Solution. Outside the support the distribution function equals zero for $`x<0` and one for $`x>1`. The integrand is nonnegative on the support. Its antiderivative $`t^2` gives $`F(x)=x^2`. The value at one is one, so the proposed density has the right total mass. On this interval $`x^2\le x\le1`, and every real square is nonnegative.

Reading note. The formula describes the middle branch of the distribution on its support. The integral at the right endpoint checks normalization.

Scope. The calculation concerns the interval from zero to one.
-/

theorem rising (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0:ℝ)..x, 2*t) = x^2 ∧ x^2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · exact ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩

/-!
### 14.06 · A fair die

[Print · p. 191](books/Calculus.pdf#page=191)

Exercise 14.06. Find the expectation and variance of the score on one fair six-sided die. Use the definition of variance as a mean squared deviation.

Hint. The formal mean is a finite sum over six indices. Index zero labels the face with value one.

Solution. The six scores add to $`21`, giving mean $`21/6=7/2`. Relative to that center the deviations occur in opposite pairs of magnitudes $`1/2,3/2,5/2`. Their mean square is $`2(1+9+25)/24=35/12`. The formal sum uses indices from zero through five, so each index is increased by one.
-/

theorem die :
    let X := fun i : Fin 6 => (i.val:ℝ) + 1
    let m := (∑ i, X i) / 6
    m = 7/2 ∧ (∑ i, (X i - m)^2) / 6 = 35/12 := by
  norm_num [Fin.sum_univ_succ]

/-!
### 14.07 · Linearity of a finite weighted sum

[Print · p. 192](books/Calculus.pdf#page=192)

Lemma 14.07. For a finite set of indices $`I` define $`E_p(X)=\sum_{i\in I}p_i X_i`. Show $`E_p(aX+bY)=aE_p(X)+bE_p(Y)` for real weights, real data and real constants $`a,b`.

Proof. Expand each summand $`p_i(aX_i+bY_i)` and rearrange it as $`a(p_i X_i)+b(p_i Y_i)`. A sum of two terms splits into two finite sums. The factors $`a` and $`b` are constant across all indices and can be brought outside. Here the weights need neither normalization nor a sign condition.

Reading note. No interchange of infinite sums is involved. Both linearity steps are finite distributive laws.
-/

def avg {ι : Type*} [Fintype ι] (p X : ι → ℝ) := ∑ i, p i * X i

theorem linearAvg {ι : Type*} [Fintype ι] (p X Y : ι → ℝ) (a b : ℝ) :
    avg p (fun i => a*X i + b*Y i) = a*avg p X + b*avg p Y := by
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-!
### 14.08 · A second formula for variance

[Print · p. 193](books/Calculus.pdf#page=193)

Exercise 14.08. Assume finite weights sum to one. Write $`m=E_p(X)` and $`V_p(X)=E_p((X-m)^2)`. Prove $`V_p(X)=E_p(X^2)-m^2`.

Hint. Total mass one is needed when averaging a constant. This is the normalization step in the expansion.

Solution. Expand the square and sum the three contributions. The middle term is $`-2mE_p(X)=-2m^2`. The constant term contributes $`m^2\sum_i p_i=m^2`. Combining them gives the result. The algebra is valid even for signed weights of total one, though nonnegativity is part of the probability interpretation.

Scope. Finite weighted data with total weight one.
-/

def variance {ι : Type*} [Fintype ι] (p X : ι → ℝ) :=
  avg p (fun i => (X i - avg p X)^2)

theorem secondMoment {ι : Type*} [Fintype ι] (p X : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    variance p X = avg p (fun i => X i ^ 2) - (avg p X)^2 := by
  let m := avg p X
  calc
    _ = avg p (fun i => X i ^ 2) - 2*m*avg p X + m^2*(∑ i, p i) := by
      unfold variance avg
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp [m, avg]; ring
    _ = _ := by rw [hp]; unfold m; ring

/-!
### 14.09 · Rescale the observations

[Print · p. 194](books/Calculus.pdf#page=194)

Exercise 14.09. Show $`E_p(cX)=cE_p(X)` and $`V_p(cX)=c^2 V_p(X)` for finite real data and any real $`c`, using the definitions of weighted mean and variance.

Hint. The first identity rescales the center. Only then can the common factor be pulled out of the squared deviations.

Solution. Linearity gives the first identity. In the expression for variance, the new deviation is $`cX_i-cE_p(X)=c(X_i-E_p(X))`. Its square contributes the same factor $`c^2` to every summand, so that factor comes outside the sum. The argument includes $`c=0`.

Scope. Finite weighted data.
-/

theorem scaled {ι : Type*} [Fintype ι] (p X : ι → ℝ) (c : ℝ) :
    avg p (fun i => c*X i) = c*avg p X ∧
    variance p (fun i => c*X i) = c^2*variance p X := by
  have h : avg p (fun i => c*X i) = c*avg p X := by
    simpa using linearAvg p X X c 0
  refine ⟨h, ?_⟩
  unfold variance
  rw [h]
  unfold avg
  rw [Finset.mul_sum _ _ (c^2)]
  exact Finset.sum_congr rfl fun i _ => by ring

/-!
### 14.10 · The best constant predictor

[Print · p. 195](books/Calculus.pdf#page=195)

Theorem 14.10. For finite weights of total one and every $`a\in\mathbb R`, prove $`E_p((X-a)^2)=V_p(X)+(a-E_p(X))^2`. Deduce that the mean uniquely minimizes this error.

Proof. Write $`X_i-a=(X_i-m)+(m-a)` and square. The cross term sums to zero because $`\sum_i p_i(X_i-m)=m-m=0`. The constant term sums to $`(a-m)^2`. Hence the error exceeds the value at the mean by a square, which is zero exactly when $`a=m`.

Reading note. Equality of the two errors is an if-and-only-if statement. This expresses uniqueness of the minimizing constant.
-/

theorem predictor {ι : Type*} [Fintype ι] (p X : ι → ℝ)
    (hp : ∑ i, p i = 1) (a : ℝ) :
    let err := avg p (fun i => (X i - a)^2)
    err = variance p X + (a - avg p X)^2 ∧ variance p X ≤ err ∧
    (err = variance p X ↔ a = avg p X) := by
  intro err
  have h : err = variance p X + (a - avg p X)^2 := by
    rw [secondMoment p X hp]
    calc
      _ = avg p (fun i => X i ^ 2) - 2*a*avg p X + a^2*(∑ i, p i) := by
        unfold err avg
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hp]; ring
  refine ⟨h, by linarith [sq_nonneg (a - avg p X)], ?_⟩
  rw [h, add_eq_left, sq_eq_zero_iff, sub_eq_zero]

/-!
### 14.11 · Pay for a large deviation

[Print · p. 196](books/Calculus.pdf#page=196)

Lemma 14.11. Let $`w\ge0`, $`c>0` and $`d\in\mathbb R`. Show $`c^2 w\,\mathbf{1}_{\{|d|>c\}}\le w d^2`, where the indicator is one when the condition holds and zero otherwise.

Proof. On the tail we have $`0<c<|d|`, so squaring gives $`c^2\le |d|^2=d^2`. Multiply by $`w`. Outside the tail, the left side vanishes and the right side is nonnegative. This pointwise estimate is the only inequality needed before summation.

Reading note. The indicator is encoded by a conditional expression. Its two branches correspond exactly to the two inequalities in the argument.
-/

theorem payTail (w d c : ℝ) (hw : 0 ≤ w) (hc : 0 < c) :
    c^2 * (if c < |d| then w else 0) ≤ w*d^2 := by
  split
  next h =>
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hw
    nlinarith [sq_abs d]
  next => rw [mul_zero]; exact mul_nonneg hw (sq_nonneg _)

/-!
### 14.12 · Chebyshev for a countable law

[Print · p. 197](books/Calculus.pdf#page=197)

Exercise 14.12. Let nonnegative masses $`p_i` indexed by $`\mathbb N` sum to one. Suppose $`\sum_i p_i X_i=m` and $`\sum_i p_i(X_i-m)^2=v` converge. Prove $`\sum_{|X_i-m|>c}p_i\le v/c^2` for every $`c>0`.

Hint. The mean assumption identifies the variance interpretation. The pointwise estimate also works around an arbitrary center.

Solution. Bound each selected mass by $`p_i` to get a convergent tail sum. Apply the previous lemma termwise, then sum the inequality using convergence of the second central moment. Pull the positive constant $`c^2` outside the sum and divide. The argument actually bounds the tail around any center with a finite second moment. Choosing the mean identifies the right side with variance divided by $`c^2`.
-/

theorem chebyshev (p X : ℕ → ℝ) (m v c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (_hm : HasSum (fun i => p i * X i) m)
    (hv : HasSum (fun i => p i * (X i - m)^2) v) (hc : 0 < c) :
    (∑' i, if c < |X i - m| then p i else 0) ≤ v / c^2 := by
  let q := fun i => if c < |X i - m| then p i else 0
  have hq : Summable q := by
    apply Summable.of_nonneg_of_le _ _ hs.summable
    · intro i; unfold q; split <;> simp [hp]
    · intro i; unfold q; split <;> simp [hp]
  have h := (hq.mul_left (c^2)).tsum_le_tsum
    (fun i => payTail _ _ _ (hp i) hc) hv.summable
  rw [tsum_mul_left, hv.tsum_eq, mul_comm] at h
  exact (le_div_iff₀ (by positivity : 0 < c^2)).mpr h

end Course.C14

namespace Course.C15

/-!
## 15. Interpolation and quadrature

[Illustration and contents · p. 198](books/Calculus.pdf#page=198) · [Practice](MathBooks/CalculusPractice/?chapter=15)

Interpolation matches values at selected nodes. Quadrature combines values at nodes to estimate an integral. The degree of exactness of a rule is the largest degree through which it integrates every polynomial correctly. Testing powers isolates what each weight must do.

Reading note. The secant to $`t^2` at $`-1` and $`1` lies above the curve. The greatest gap occurs at the midpoint.
-/

/-!
### 15.01 · A line through two data points

[Print · p. 199](books/Calculus.pdf#page=199)

Lemma 15.01. Given distinct real nodes $`u,v` and values $`r,s`, put $`L(x)=r+(s-r)(x-u)/(v-u)`. Verify that $`L(u)=r` and $`L(v)=s`.

Proof. At the first node, the factor $`x-u` vanishes. At the second, the same factor equals $`v-u`, a nonzero number. After cancellation the correction becomes exactly $`s-r`. Thus this formula gives a line matching arbitrary data, even when the nodes are written in descending order.

Reading note. The nonzero difference of the nodes permits cancellation at the second endpoint. The first endpoint needs no cancellation.
-/

def line (u v r s x : ℝ) := r + (s-r)*(x-u)/(v-u)

theorem endpoints (u v r s : ℝ) (h : u ≠ v) :
    line u v r s u = r ∧ line u v r s v = s := by
  have hn := sub_ne_zero.mpr h.symm
  unfold line
  constructor
  · simp
  · field_simp
    ring

/-!
### 15.02 · Why the interpolating line is unique

[Print · p. 200](books/Calculus.pdf#page=200)

Theorem 15.02. If $`ax+b` and $`cx+d` agree at two real nodes $`u\ne v`, then $`a=c` and $`b=d`.

Proof. Subtract the two equalities to cancel the constant terms. Collecting like terms leaves $`(a-c)(u-v)=0`. Since the nodes are distinct, only the first factor can vanish. Substitute the equal slopes into the equality at $`u` to identify the intercepts.

Reading note. The argument proves uniqueness of both coefficients. This gives equality of the lines at every input.
-/

theorem uniqueLine (a b c d u v : ℝ) (h : u ≠ v)
    (hu : a*u+b = c*u+d) (hv : a*v+b = c*v+d) :
    a = c ∧ b = d := by
  have e : (a-c)*(u-v) = 0 := by linarith
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (sub_ne_zero.mpr h))
  subst c
  exact ⟨rfl, by linarith⟩

/-!
### 15.03 · Three samples force a quadratic

[Print · p. 201](books/Calculus.pdf#page=201)

Exercise 15.03. Find a polynomial of least degree with values $`0,2,7` at $`-1,0,2` respectively.

Hint. The existence calculation tests the candidate at all three nodes. Minimality is a separate contradiction for an arbitrary affine function.

Solution. Start from the line $`2+2x` fitting the first two points. Adding $`kx(x+1)` preserves both samples. At $`2` the required correction is $`1`, so $`6k=1`. The result is $`(x^2+13x+12)/6`. A line through the first two points must take the value $`6` at $`2`. This also rules out a constant.
-/

theorem threeSamples :
    let f := fun x : ℝ => (x^2+13*x+12)/6
    f (-1) = 0 ∧ f 0 = 2 ∧ f 2 = 7 ∧
    ¬ ∃ a b : ℝ, a*(-1)+b = 0 ∧ a*0+b = 2 ∧ a*2+b = 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨a,b,h,k,l⟩
  linarith

/-!
### 15.04 · A quadratic hidden in four samples

[Print · p. 202](books/Calculus.pdf#page=202)

Exercise 15.04. Interpolate $`(1,1),(2,0),(3,0),(4,1)` at the lowest possible degree.

Hint. Three of the data already exclude every affine fit. All four must still be checked for the quadratic candidate.

Solution. The two zero values suggest the factor $`(x-2)(x-3)`. It equals $`2` at both remaining nodes, so take half of it. Any affine function vanishing at $`2` and $`3` has both coefficients zero and cannot take value $`1` at $`1`. Thus degree two is necessary and sufficient.
-/

theorem fourSamples :
    let f := fun x : ℝ => (x-2)*(x-3)/2
    f 1 = 1 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 1 ∧
    ¬ ∃ a b : ℝ, a*1+b = 1 ∧ a*2+b = 0 ∧ a*3+b = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨a,b,h,k,l⟩
  linarith

/-!
### 15.05 · Invisible changes at all nodes

[Print · p. 203](books/Calculus.pdf#page=203)

Exercise 15.05. Given real nodes $`x_0,\ldots,x_n`, show that $`P(t)+B(t)\prod_{i=0}^n(t-x_i)` agrees with $`P` at every node. Here $`P` and $`B` may even be arbitrary real functions.

Hint. The finite product contains a zero factor at the sampled index. No bounds on the degrees are needed for that step.

Solution. Fix the index $`j` of a sampled point. Evaluating the product at $`x_j` produces a factor $`x_j-x_j=0`. Consequently the entire correction is zero. This argument works with repeated nodes as well. A degree restriction matters for uniqueness of an interpolant, but is unnecessary for this agreement.
-/

theorem invisible {n : ℕ} (x : Fin (n+1) → ℝ)
    (P B : ℝ → ℝ) (j : Fin (n+1)) :
    P (x j) + B (x j) * (∏ i, (x j - x i)) = P (x j) := by
  have hz : (∏ i, (x j - x i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [hz, mul_zero, add_zero]

/-!
### 15.06 · Exact interpolation error for a square

[Print · p. 204](books/Calculus.pdf#page=204)

Example 15.06. Interpolate $`x^2` at distinct nodes $`u,v`. Show that the error $`x^2-L(x)` equals $`(x-u)(x-v)` for every real $`x`.

Solution. In the slope, factor $`v^2-u^2=(v-u)(v+u)` and cancel $`v-u`. The interpolant becomes $`u^2+(u+v)(x-u)`. Subtracting from $`x^2` and factoring gives the claim. Between the nodes the factors have opposite signs, so the secant lies above the parabola.

Reading note. The exact signed error distinguishes the curve minus its secant from the secant minus the curve.
-/

theorem secantError (u v x : ℝ) (h : u ≠ v) :
    x^2 - line u v (u^2) (v^2) x = (x-u)*(x-v) := by
  have hn := sub_ne_zero.mpr h.symm
  unfold line
  field_simp
  ring

/-!
### 15.07 · A sharp bound between the nodes

[Print · p. 205](books/Calculus.pdf#page=205)

Theorem 15.07. For $`u<v` and $`u\le x\le v`, show that the secant interpolating $`t^2` overestimates $`x^2` by at most $`(v-u)^2/4`, with equality at the midpoint.

Proof. Reverse the preceding error to obtain $`(x-u)(v-x)`, nonnegative on the interval. Complete the square to get $`(v-u)^2/4-(x-(u+v)/2)^2`. Dropping the square gives an upper bound and setting $`x=(u+v)/2` shows why no smaller uniform constant is possible.

Reading note. A bound over an entire interval and an explicit attaining point together establish sharpness.
-/

theorem sharpSecant (u v x : ℝ) (h : u < v) (hx : x ∈ Icc u v) :
    let E := fun t => line u v (u^2) (v^2) t - t^2
    0 ≤ E x ∧ E x ≤ (v-u)^2/4 ∧ E ((u+v)/2) = (v-u)^2/4 := by
  intro E
  have e (t : ℝ) : E t = (t-u)*(v-t) := by
    unfold E
    linarith [secantError u v t h.ne]
  rw [e, e]
  refine ⟨mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
    ?_, by ring⟩
  nlinarith [sq_nonneg (x-(u+v)/2)]

/-!
### 15.08 · Second differences detect curvature

[Print · p. 206](books/Calculus.pdf#page=206)

Lemma 15.08. For $`f(x)=ax^2+bx+c` and any real step $`h`, compute $`f(x+2h)-2f(x+h)+f(x)`.

Proof. The constant contribution is $`c-2c+c=0`. The linear contribution is also zero since the two increments cancel. In the quadratic terms the coefficients of $`x^2` and $`xh` vanish. The remaining term is $`a(4h^2-2h^2)=2ah^2`, independent of the starting point.

Reading note. The second difference removes the affine part of the polynomial. Only the leading coefficient and step survive.
-/

theorem curvature (a b c x h : ℝ) :
    let f := fun t => a*t^2+b*t+c
    f (x+2*h)-2*f (x+h)+f x = 2*a*h^2 := by
  dsimp
  ring

/-!
### 15.09 · All differences of an exponential

[Print · p. 207](books/Calculus.pdf#page=207)

Exercise 15.09. Define $`\Delta_h f(x)=f(x+h)-f(x)`. For $`a>0`, show that the $`n`th iterate applied to $`f(x)=a^x` gives $`(a^h-1)^n a^x` for every nonnegative integer $`n`.

Hint. The induction must allow the input to change. Otherwise the induction hypothesis cannot be used at the shifted point.

Solution. Iteration zero leaves the function unchanged. Suppose the formula holds at every argument for $`n`. Subtract its value at $`x` from its value at $`x+h`. The identity $`a^{x+h}=a^xa^h` introduces exactly one additional factor $`a^h-1`. The step requires the induction hypothesis at both arguments.
-/

def delta (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+h)-f x

theorem expDifferences (a h : ℝ) (ha : 0 < a) (n : ℕ) (x : ℝ) :
    (delta h)^[n] (fun t => a^t) x = (a^h-1)^n * a^x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold delta at *
    rw [ih, ih, Real.rpow_add ha, pow_succ]
    ring

/-!
### 15.10 · The best monic quadratic on a symmetric interval

[Print · p. 208](books/Calculus.pdf#page=208)

Theorem 15.10. Prove $`|x^2-1/2|\le1/2` on $`[-1,1]`. Show that no monic quadratic $`x^2+ax+b` can have a smaller uniform bound there.

Proof. Since $`0\le x^2\le1`, the centered square satisfies the proposed bound. If a candidate has a uniform bound $`M`, its value at zero gives $`b\ge-M`. Averaging its values at $`-1` and $`1` gives $`1+b\le M`. Combining the inequalities yields $`2M\ge1`. Three evaluations suffice for the lower bound.

Reading note. The lower bound uses only three evaluations of an arbitrary candidate. The upper bound must hold at every point of the interval.
-/

theorem minimax :
    (∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → |x^2-1/2| ≤ 1/2) ∧
    (∀ a b M : ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, |x^2+a*x+b| ≤ M) →
      1/2 ≤ M) := by
  constructor
  · intro x hx
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
  · intro a b M h
    have e := (abs_le.mp (h 0 (by constructor <;> norm_num))).1
    have l := (abs_le.mp (h (-1) (by constructor <;> norm_num))).2
    have r := (abs_le.mp (h 1 (by constructor <;> norm_num))).2
    linarith

/-!
### 15.11 · Integrating a general cubic

[Print · p. 209](books/Calculus.pdf#page=209)

Lemma 15.11. For real $`A,B,C,D` and endpoints $`u,v`, evaluate the oriented integral of $`f(t)=At^3+Bt^2+Ct+D` from $`u` to $`v`.

Proof. Each summand is continuous on the closed interval, so we may integrate term by term. A primitive is $`At^4/4+Bt^3/3+Ct^2/2+Dt`. Subtract its value at $`u` from its value at $`v`. Keeping the endpoints symbolic lets us compare several numerical rules on the same polynomial.

Reading note. The continuity certificates justify splitting the integral. The algebraic normalization comes after each power is integrated.
-/

def cubic (A B C D t : ℝ) := A*t^3+B*t^2+C*t+D

theorem integrateCubic (A B C D u v : ℝ) :
    (∫ t in u..v, cubic A B C D t) =
    A*(v^4-u^4)/4+B*(v^3-u^3)/3+C*(v^2-u^2)/2+D*(v-u) := by
  have ha : Continuous (fun t : ℝ => A*t^3) := by fun_prop
  have hb : Continuous (fun t : ℝ => B*t^2) := by fun_prop
  have hc : Continuous (fun t : ℝ => C*t) := by fun_prop
  have hd : Continuous (fun _ : ℝ => D) := continuous_const
  unfold cubic
  erw [intervalIntegral.integral_add (((ha.add hb).add hc).intervalIntegrable _ _)
      (hd.intervalIntegrable _ _),
    intervalIntegral.integral_add ((ha.add hb).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add (ha.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul A (fun x : ℝ => x^3),
    intervalIntegral.integral_const_mul B (fun x : ℝ => x^2),
    intervalIntegral.integral_const_mul C (fun x : ℝ => x),
    integral_pow, integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

/-!
### 15.12 · Trapezoid error for a parabola

[Print · p. 210](books/Calculus.pdf#page=210)

Example 15.12. For $`f(t)=t^2`, compute the one-panel trapezoid estimate minus the oriented integral on $`[u,v]`.

Solution. The trapezoid has signed width $`v-u` and average height $`(u^2+v^2)/2`. The integral is $`(v^3-u^3)/3`. Factoring the difference gives $`(v-u)^3/6`. In particular, halving the panel width divides this local error by eight.

Reading note. Check the sign convention before comparing errors. Here the exact integral is subtracted from the estimate.
-/

theorem trapezoidSquare (u v : ℝ) :
    (v-u)*(u^2+v^2)/2 - (∫ t in u..v, t^2) = (v-u)^3/6 := by
  rw [integral_pow]
  norm_num
  ring

/-!
### 15.13 · Simpson integrates every cubic exactly

[Print · p. 211](books/Calculus.pdf#page=211)

Theorem 15.13. For every cubic $`f(t)=At^3+Bt^2+Ct+D` and all $`u,v`, prove that the integral is $`(v-u)\{f(u)+4f((u+v)/2)+f(v)\}/6`.

Proof. Insert the midpoint and the two endpoints into the weighted sum. The constant term gives $`D(v-u)` and the linear term gives $`C(v^2-u^2)/2`. Expanding the quadratic and cubic terms gives $`B(v^3-u^3)/3` and $`A(v^4-u^4)/4`. These are precisely the four terms in the integral formula.

Reading note. All four coefficients and both endpoints are arbitrary. A single symbolic calculation covers the whole family of cubics.
-/

theorem simpson (A B C D u v : ℝ) :
    let f := cubic A B C D
    (∫ t in u..v, f t) = (v-u)*(f u+4*f ((u+v)/2)+f v)/6 := by
  dsimp only
  rw [integrateCubic]
  unfold cubic
  ring

/-!
### 15.14 · One degree beyond exactness

[Print · p. 212](books/Calculus.pdf#page=212)

Exercise 15.14. Apply Simpson's three-node formula to $`x^4` on $`[-1,1]`. Compute its signed error as estimate minus integral.

Hint. One failed polynomial suffices to rule out exactness through degree four. It does not contradict the preceding cubic result.

Solution. The midpoint value vanishes, and both endpoint values are one. Thus the rule gives $`2/3`. The integral is $`2/5`, so the signed error equals $`4/15`. This single polynomial shows that the universal exactness statement cannot be extended from degree three to degree four.
-/

theorem quarticError :
    let f := fun t : ℝ => t^4
    (2:ℝ)*(f (-1)+4*f 0+f 1)/6 - (∫ t in (-1:ℝ)..1, f t) =
    4/15 := by
  dsimp only
  rw [integral_pow]
  norm_num

/-!
### 15.15 · A two-node rule with cubic exactness

[Print · p. 213](books/Calculus.pdf#page=213)

Exercise 15.15. Find $`0<r\le1` so that $`\int_{-1}^1 f(t)\,dt=f(-r)+f(r)` for every polynomial of degree at most three.

Hint. The node is chosen before the polynomial coefficients. This quantifier order is what makes the formula a quadrature rule.

Solution. Odd powers integrate to zero by symmetry and cancel in the sampled sum. The constant term already agrees. For $`t^2` we need $`2r^2=2/3`, giving $`r=\sqrt{1/3}`. Its square belongs to $`(0,1)`, so the positive root lies inside the interval. The same choice works for every linear combination of these powers.
-/

theorem twoNodes :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ A B C D : ℝ,
      (∫ t in (-1:ℝ)..1, cubic A B C D t) =
        cubic A B C D (-r) + cubic A B C D r := by
  let r := Real.sqrt (1/3)
  have e : r^2 = 1/3 := Real.sq_sqrt (by norm_num)
  refine ⟨r, by unfold r; positivity, by nlinarith, ?_⟩
  intro A B C D
  rw [integrateCubic]
  unfold cubic
  linarith [congrArg (fun z : ℝ => 2*B*z) e]

end Course.C15

/-!
[Exercises 1–8](books/Calculus.pdf#page=214) · [Exercises 9–15](books/Calculus.pdf#page=215) · [Verification](books/Calculus.pdf#page=216)
-/

end
