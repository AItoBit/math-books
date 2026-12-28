module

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
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace MathBooks.Operators

open Matrix Module
open scoped Matrix Kronecker TensorProduct RealInnerProductSpace ComplexOrder

/-!
# Linear Algebra — From Vector Spaces to Tensors

[Open the illustrated book](books/Operators.pdf#page=1) · [Contents](books/Operators.pdf#page=2) · [Study routes](books/Operators.pdf#page=3) · [Subject index](books/Operators.pdf#page=243) · [Workshops](books/Operators.pdf#page=246)

Two sensors return the sum and the difference of the same two readings. Can we recover both inputs?
The answer depends on the scalars. Start with Chapter 1 and try the first workshop. Later we
will recast that question in the language of kernels and rank.

Read the statement, cover the proof and name the hypothesis that would let you start.
Examples have calculations. Each exercise has a hint, a written solution and an executable proof.
In the reader, open each separately. Each workshop closes a chapter with a new problem.

Notation. Scalars belong to a field K. Vector spaces V, W and U share that field. In the geometry
chapters H denotes a real inner product space. A complex pairing is linear in its second slot.
Use the algebraic dual map f∨ for pullback and the adjoint A∗ for an inner product.

[Symbols](books/Operators.pdf#page=4) · [Proof methods](books/Operators.pdf#page=5) · [Coordinate calculation](books/Operators.pdf#page=6) · [Reading Lean](books/Operators.pdf#page=7) · [Shared hypotheses](books/Operators.pdf#page=8)

[Proof index](verification/Operators/) · [Reproduce the checks](books/Operators.pdf#page=247)
-/

variable {K V W U : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
## 1. Vector spaces

[Chapter 1 in print](books/Operators.pdf#page=9)

How can two readings describe a single vector? Begin with arithmetic in a field. Then move to
component equations, subspaces and the question of when a decomposition is unique.

Prerequisites. Real arithmetic, ordered pairs and solving two simultaneous equations.
-/

/-!
### 01 · Scalars and complex arithmetic

[Theory](books/Operators.pdf#page=10) · [Practice](books/Operators.pdf#page=11) · [Lean proofs](books/Operators.pdf#page=12)

A real square cannot be negative. What changes if we introduce one number whose square is −1 and
keep the usual distributive law?

Definition. A field K has commutative and associative addition and multiplication. Addition has
inverses and identity 0. Nonzero scalars have multiplicative inverses and identity 1 ≠ 0.
Multiplication distributes over addition. In the complex field every z has a unique expression
a+bi with real a,b and i² = −1. Its conjugate is a−bi.

Reading note. Conjugation reverses the sign of the imaginary part. Negation reverses both parts.
Try both operations on a number with nonzero real and imaginary parts.

Lemma 01.1. Show that the multiplicative inverse of i in the complex field is −i.

Proof. The product i(−i) equals −i², hence 1. Commutativity gives the same product in the other
order. This exhibits −i as the inverse.
-/

theorem imaginaryInverse : Complex.I⁻¹ = -Complex.I := by
  exact Complex.inv_I

/-!
Theorem 01.2. For real a,b, multiplying a+bi by a−bi gives the real number a²+b².

$`(a+bi)(a-bi)=a^2+b^2\qquad (a,b\in\mathbb R)`

Proof. Use the difference of two squares to rewrite the product as a²−b²i². Insert i² = −1. This
turns the subtraction into addition and leaves no imaginary term.

For a nonzero complex number at least one of a and b is nonzero. Its square is positive and the
other square is nonnegative. Divide the conjugate by a²+b² to obtain the inverse, since
multiplying by the original number now gives one.
-/

theorem conjugateScalarProduct (a b : ℝ) :
    (a+b*Complex.I)*(a-b*Complex.I) = (a:ℂ)^2+(b:ℂ)^2 := by
  rw [← sq_sub_sq, mul_pow, Complex.I_sq]
  ring

/-!
Example 01.3. Multiply 2+3i by 4−i, expressing the answer in real and imaginary parts.

Calculation. Expanding yields 8−2i+12i−3i². Replace the last term by 3. Combining the remaining
contributions gives 11 for the real part and 10 for the imaginary part.
-/

theorem complexPairCalculation :
    (2+3*Complex.I)*(4-Complex.I) = 11+10*Complex.I := by
  linear_combination -3 * Complex.I_sq

/-!
Exercise 01.4. Prove that four successive multiplications by i return every complex number z to
its starting value.

Hint. First compute i² and square again.

Solution. Each pair of multiplications contributes i² = −1. Combining two such pairs gives
(−1)(−1) = 1. Multiplication by this scalar fixes every z, including zero.
-/

theorem fourTurns (z : ℂ) : Complex.I^4 * z = z := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Complex.I_sq]
  ring

/-!
Exercise 01.5. Solve iz = w for z over the complex numbers and verify the equivalence in both
directions.

Hint. For the equation in z, multiply both sides by the inverse of i.

Solution. Multiplying by −i undoes multiplication by i. Thus any solution equals −iw. Conversely
i(−iw) = (−i²)w = w, so this value always works.
-/

theorem recoverFromImaginary (z w : ℂ) :
    Complex.I*z = w ↔ z = -Complex.I*w := by
  rw [← Complex.inv_I]
  constructor
  · rintro rfl
    exact (inv_mul_cancel_left₀ Complex.I_ne_zero z).symm
  · rintro rfl
    exact mul_inv_cancel_left₀ Complex.I_ne_zero w

/-!
Scope. The real coefficients matter. Taking a = 1 and b = i would make a + bi vanish although
both coefficients were nonzero. For real a and b, the sum of their squares vanishes only at the
origin.

Reading note. Lean writes Complex.I for i and coerces a real coefficient into ℂ when needed. The
tactic ring treats i as a symbol until we use its defining square.
-/

/-!
### 02 · Coordinates as functions

[Theory](books/Operators.pdf#page=13) · [Practice](books/Operators.pdf#page=14) · [Lean proofs](books/Operators.pdf#page=15)

A column vector can be long, yet verifying an identity between two columns requires only one
calculation with an arbitrary coordinate.

Definition. For a finite index set I, write Kᴵ for the functions from I to K. Equality means
agreement at every index. Addition and scalar multiplication are performed separately at each
coordinate.

Reading note. Do not confuse the scalar a with the constant tuple whose entries equal a. The
index set determines how many entries the latter has.

Lemma 02.1. For tuples x,y indexed by I with entries of any common type, equality holds exactly
when x(j) = y(j) at every j.

Proof. Equal functions have the same value at any chosen input. Conversely, if all values match,
their assignments agree everywhere on the shared index set. Function extensionality then gives
equality.
-/

theorem tupleIdentity {I A : Type} (x y : I → A) : x = y ↔ ∀ j, x j = y j := by
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-!
Theorem 02.2. For scalars a,b and tuples x,y, the jth entry of ax + by is ax(j) + by(j).

$`(ax+by)(j)=a\,x(j)+b\,y(j)`

Proof. By pointwise addition the required entry is the sum of the jth entries of ax and by.
Pointwise scaling gives a times x(j) and b times y(j) respectively.

First form the two scaled tuples. At coordinate j the results are a times the old jth entry and
b times its counterpart. Adding now accesses only those two entries. There is no interaction
between different indices.
-/

theorem combinationEntry {I : Type} (a b : K) (x y : I → K) (j : I) :
    (a • x + b • y) j = a*x j + b*y j := by
  rfl

/-!
Example 02.3. Compute 3(2,−1) − 2(1,4) in the real coordinate plane.

Calculation. The scaled pairs are (6,−3) and (2,8). Subtracting component by component gives 6−2
= 4 and −3−8 = −11, so the resulting pair is (4,−11).
-/

theorem scaledCoordinatePair :
    (3:ℝ) • ((2,-1) : ℝ × ℝ) - (2:ℝ) • ((1,4) : ℝ × ℝ) =
    (4,-11) := by
  ext <;> norm_num

/-!
Exercise 02.4. Can a real scalar times (1,0) equal (5,1)? Prove your answer.

Hint. Compare the second entries.

Solution. All multiples of the proposed vector have second coordinate zero. The requested target
has second coordinate one. Equality would therefore force the contradiction 0 = 1.
-/

theorem impossibleScale : ¬∃ t : ℝ, t • ((1,0) : ℝ × ℝ) = (5,1) := by
  rintro ⟨t,h⟩
  have e := congrArg Prod.snd h
  norm_num at e

/-!
Exercise 02.5. Determine all real a,b satisfying (a+b,a−b) = (9,3).

Hint. Add the two coordinate equations before subtracting them.

Solution. Adding the coordinate equations gives 2a = 12. Thus a = 6 and substitution gives b = 3. Conversely, (6+3,6−3)=(9,3), so this pair works.
-/

theorem coordinateReconstruction (a b : ℝ) :
    (a+b,a-b) = (9,3) ↔ a = 6 ∧ b = 3 := by
  rw [Prod.mk.injEq]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Scope. The index set may be empty. Then two tuples agree at every index because there is no
index at which they can differ. The unique empty tuple also serves as the zero vector.

Reading note. A tuple in Kᴵ has Lean type I → K. The proof funext turns equality of such
functions into a pointwise obligation at each index.
-/

/-!
### 03 · The additive structure of a vector space

[Theory](books/Operators.pdf#page=16) · [Practice](books/Operators.pdf#page=17) · [Lean proofs](books/Operators.pdf#page=18)

Coordinates make cancellation look automatic. Which rules justify subtracting a vector on both
sides when the vectors are polynomials or functions?

Definition. A vector space V over K has an abelian group of vectors under addition, so addition
is associative and commutative, has a zero and admits inverses. Scalar multiplication satisfies
1v = v, (ab)v = a(bv), (a+b)v = av+bv and a(u+v) = au+av. The additive identity is 0, the
inverse of v is −v and subtraction means addition of an inverse.

Reading note. The inverse −v here belongs to the additive group. General vectors need no
multiplicative inverse, so dividing by v is usually meaningless.

Lemma 03.1. For vectors u,x,y, prove that u+x = u+y forces x = y.

Proof. Add −u on the left of both sides. Associativity groups each inverse with u. The two
copies of −u+u become zero, which disappears under addition.
-/

theorem vectorCancelLeft (u x y : V) (h : u+x = u+y) : x = y := by
  exact add_left_cancel h

/-!
Theorem 03.2. For vectors u,v,x, the equation u+x = v holds exactly when x = v−u.

$`u+x=v\quad\Longleftrightarrow\quad x=v-u`

Proof. Subtract u from both sides of u+x = v. Commutativity and associativity cancel the added
vector on the left, leaving x = v−u. Adding u back recovers the original equality.

An equation with one unknown translate is reversible. Adding −u to both sides recovers x.
Starting instead from the proposed answer and adding u gives v. Substitution establishes
existence. The first calculation establishes uniqueness because every solution must equal v−u.
-/

theorem translationEquation (u v x : V) : u+x = v ↔ x = v-u := by
  rw [add_comm u x, eq_sub_iff_add_eq]

/-!
Example 03.3. Solve (2,−3) + x = (7,1) in the real coordinate plane.

Calculation. Subtract (2,−3) from (7,1). The first coordinate becomes 7−2 = 5 and the second
becomes 1−(−3) = 4. Thus x = (5,4) is the unique solution.
-/

theorem pairTranslation (x : ℝ × ℝ) : (2,-3)+x = (7,1) ↔ x = (5,4) := by
  rw [translationEquation]
  norm_num

/-!
Exercise 03.4. Which vectors x satisfy x+x = x? Show that the answer is precisely the zero
vector.

Hint. Subtract x.

Solution. Write the right side as x+0. Cancelling x proves that any solution equals zero. The
converse follows by adding the zero vector to itself.
-/

theorem additiveIdempotent (x : V) : x+x = x ↔ x = 0 := by
  constructor
  · intro h
    exact vectorCancelLeft x x 0 (h.trans (add_zero x).symm)
  · rintro rfl
    exact add_zero _

/-!
Exercise 03.5. Verify that the displacements v−u and w−v add to w−u for any three vectors.

Hint. Replace each difference by a sum and its inverse.

Solution. Expand the differences as v+(−u) and w+(−v). Reorder terms to place v next to −v.
Those terms cancel, leaving w+(−u).
-/

theorem chainDifferences (u v w : V) : (v-u)+(w-v) = w-u := by
  abel

/-!
Scope. Cancelling x from x + x = x works even over a field in which 1 + 1 = 0. Write the right
side as x + 0 and remove the common summand. This avoids any division by 2.

Reading note. These calculations use only the additive group structure. Mathlib can therefore
omit the scalar field entirely from the types of the five declarations.
-/

/-!
### 04 · Scalar multiplication and cancellation

[Theory](books/Operators.pdf#page=19) · [Practice](books/Operators.pdf#page=20) · [Lean proofs](books/Operators.pdf#page=21)

How can we tell whether a zero product was caused by the coefficient or by the vector? The field
axiom about inverses answers this question.

Definition. Scalar multiplication satisfies 1v = v, (ab)v = a(bv), (a+b)v = av+bv and a(u+v) =
au+av. Together with the additive laws these are the vector space axioms.

Reading note. Keep track of the two zero symbols. In a = 0 the zero belongs to K, while in v = 0
the zero belongs to V.

Lemma 04.1. Multiplying any vector by the scalar zero gives the zero vector.

Proof. Let w = 0v. Distributing (0+0)v shows w = w+w. The additive cancellation result for an
idempotent vector gives w = 0.
-/

theorem zeroScalarActs (v : V) : (0:K) • v = 0 := by
  exact zero_smul K v

/-!
Theorem 04.2. For a scalar a in K and v in V, av = 0 iff a = 0 or v = 0.

$`a v=0\quad\Longleftrightarrow\quad a=0\ \text{or}\ v=0`

Proof. Since a0=a(0+0)=a0+a0, cancellation gives a0=0. Assume av=0. If a is nonzero, act by its
inverse. The left side becomes 1v = v, and the right side remains zero by distributivity.
Conversely either zero factor gives zero.

There are two cases before any division. If a vanishes, there is nothing to recover. Otherwise
its field inverse acts on both sides of the equation. This separates scalar arithmetic from the
structure of the underlying vectors.
-/

theorem zeroScalarCriterion (a : K) (v : V) : a • v = 0 ↔ a = 0 ∨ v = 0 := by
  exact smul_eq_zero

/-!
Example 04.3. Simplify (a+b)v − av for arbitrary scalars a,b and a vector v.

Calculation. The axiom for scalar addition expands the first term as av+bv. Subtracting av
cancels its contribution, leaving bv regardless of the dimension of V.
-/

theorem collectRepeatedVector (a b : K) (v : V) :
    (a+b) • v - a • v = b • v := by
  rw [add_smul, add_sub_cancel_left]

/-!
Exercise 04.4. Suppose v is nonzero and av = bv. Prove a = b.

Hint. Put the two coefficients on one side.

Solution. Move all terms to one side and factor out v to obtain (a−b)v = 0. Since the vector is
nonzero, the scalar factor must vanish. Therefore a = b.
-/

theorem coefficientCancel (a b : K) (v : V) (hv : v ≠ 0) (h : a • v = b • v) :
    a = b := by
  exact smul_left_injective K hv h

/-!
Exercise 04.5. Suppose a is a nonzero scalar and au = av. Prove u = v.

Hint. Factor a out of the vector difference.

Solution. Subtracting the scaled vectors yields a(u−v) = 0. The coefficient is nonzero, so the
difference vector vanishes. Hence the original two vectors agree.
-/

theorem cancelDilation (a : K) (u v : V) (ha : a ≠ 0) (h : a • u = a • v) :
    u = v := by
  exact smul_right_injective V ha h

/-!
Scope. The two cancellation rules need different hypotheses. With v = 0, the scalars 0 and 1 act
alike on v. With a = 0, multiplication by a sends every pair of vectors to the same output.

Reading note. Lean writes a • v for scalar multiplication. The notation distinguishes this
operation from field multiplication a∗b even when V happens to be the field itself.
-/

/-!
### 05 · Recognizing subspaces

[Theory](books/Operators.pdf#page=22) · [Practice](books/Operators.pdf#page=23) · [Lean proofs](books/Operators.pdf#page=24)

The equations x+2y = 0 and x+2y = 1 define parallel lines. Why does only one inherit the vector
space operations of the plane?

Definition. A subspace is a subset containing zero and closed under addition and multiplication
by all scalars. The inherited operations automatically obey the ambient algebraic identities.

Reading note. A nonempty set may contain zero and still fail closure. Try adding a point on one
coordinate axis to a point on the other.

Lemma 05.1. A subspace S containing x and y contains every combination ax+by with a,b in K.

Proof. Scalar closure puts ax and by in S separately. Additive closure then puts their sum in S.
Neither coefficient is required to be nonzero.
-/

theorem twoTermClosure (S : Submodule K V) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (a b : K) : a • x + b • y ∈ S := by
  exact S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)

/-!
Theorem 05.2. Every nonempty subset of V closed under all two-term linear combinations is the
underlying set of a subspace.

$`S\ne\varnothing,\quad x,y\in S\Rightarrow ax+by\in S\ (\forall a,b)\quad\Longrightarrow\quad S\le V`

Proof. Take any z in the set. The combination 0z+0z yields zero. For x,y in the set, 1x+1y gives
x+y. For any scalar a the expression ax+0z gives ax. These are precisely the closure conditions.

The single test covers all three requirements. Use both coefficients zero to obtain the origin,
both one to get addition and the second zero to get a scalar multiple. Nonemptiness supplies the
initial vectors needed by the first specialization.
-/

theorem buildSubspace (s : Set V) (hne : s.Nonempty)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : K, a • x + b • y ∈ s) :
    ∃ S : Submodule K V, (S : Set V) = s := by
  obtain ⟨z,hz⟩ := hne
  refine ⟨{ carrier := s, zero_mem' := ?_, add_mem' := ?_,
            smul_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    simpa using h x hx y hy 1 1
  · simpa using h z hz z hz 0 0
  · intro a x hx
    simpa using h x hx z hz a 0

/-!
Example 05.3. Prove that the real pairs satisfying x+2y = 0 constitute a subspace.

Calculation. The zero pair satisfies the equation. Evaluating the left side at a combination of
two pairs gives the same combination of their left sides, which is zero. Apply the two-term
test.
-/

theorem homogeneousPlaneLine : ∃ S : Submodule ℝ (ℝ × ℝ),
    (S : Set (ℝ × ℝ)) = {p | p.1 + 2*p.2 = 0} := by
  apply buildSubspace _ ⟨(0,0), by norm_num⟩
  intro x hx y hy a b
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  linear_combination a * hx + b * hy

/-!
Exercise 05.4. Can the real pairs satisfying x+2y = 1 be the underlying set of a subspace?

Hint. First test the translated line at zero.

Solution. Every subspace contains the origin. At the origin, x+2y is zero, which differs from
one. The proposed line therefore fails the very first subspace condition.
-/

theorem translatedPlaneLine : ¬∃ S : Submodule ℝ (ℝ × ℝ),
    (S : Set (ℝ × ℝ)) = {p | p.1 + 2*p.2 = 1} := by
  rintro ⟨S,h⟩
  have e : (0 : ℝ × ℝ) ∈ (S : Set (ℝ × ℝ)) := S.zero_mem
  rw [h] at e
  norm_num at e

/-!
Exercise 05.5. Prove that a vector belongs to the intersection subspace of a family precisely
when it belongs to every member.

Hint. Turn membership in every subspace into one universal statement about the index.

Solution. The common members contain zero. Addition and scaling preserve membership in each
subspace, hence in all of them. This common set therefore realizes the intersection subspace,
giving both implications of the membership rule.
-/

theorem intersectionEntries {I : Type} (S : I → Submodule K V) (v : V) :
    v ∈ ⨅ i, S i ↔ ∀ i, v ∈ S i := by
  exact Submodule.mem_iInf S

/-!
Scope. The empty set passes the test for closure under pairs because there is no pair to check.
A single witness x in the set lets us form 0x + 0x and recover the missing zero vector.

Reading note. Submodule K V packages the underlying set and its closure proofs. The structure
fields zero\_mem', add\_mem' and smul\_mem' record exactly those three obligations.
-/

/-!
### 06 · Sums and uniqueness of components

[Theory](books/Operators.pdf#page=25) · [Practice](books/Operators.pdf#page=26) · [Lean proofs](books/Operators.pdf#page=27)

If a vector is assembled from two allowed directions, can a different choice of parts give the
same total? The overlap controls the answer.

Definition. The sum S+T consists of vectors s+t with s in S and t in T. It is direct, written S
⊕ T, when each such decomposition is unique. The sum need not equal V.

Reading note. Subspaces always share the zero vector. Trivial intersection means that this is
their only shared vector, even though neither subspace needs to be zero.

Lemma 06.1. For subspaces S,T, a vector z lies in their sum exactly when z = s+t for suitable s
in S and t in T.

Proof. Sums of this form contain zero and are closed under addition and scaling by regrouping
components. They contain both subspaces and lie in every subspace containing both. Thus they
form the smallest common containing subspace.
-/

theorem membershipInSum (S T : Submodule K V) (z : V) :
    z ∈ S ⊔ T ↔ ∃ s ∈ S, ∃ t ∈ T, s+t = z := by
  exact Submodule.mem_sup

/-!
Theorem 06.2. If S and T intersect trivially, equal sums s+t = u+v with s,u in S and t,v in T
have identical components.

$`S\cap T=\{0\},\quad s_1+t_1=s_2+t_2\ \Longrightarrow\ s_1=s_2,\ t_1=t_2`

Proof. Rearrange to get s−u = v−t. The left side lies in S, the right side in T. Their common
value must be zero. Thus s = u, and cancellation gives t = v.

Transfer all S terms to one side and all T terms to the other. The difference s₁−s₂ belongs to S
by subtraction and to T by equality with t₂−t₁. Uniqueness reduces to analyzing just this one
vector.
-/

theorem directComponents {S T : Submodule K V} (d : Disjoint S T) {s t u v : V}
    (hs : s ∈ S) (ht : t ∈ T) (hu : u ∈ S) (hv : v ∈ T)
    (e : s+t = u+v) : s = u ∧ t = v := by
  have h : s-u = v-t := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm v u, e]
  have k : s-u ∈ T := h.symm ▸ T.sub_mem hv ht
  have q := sub_eq_zero.mp (Submodule.disjoint_def.mp d _
    (S.sub_mem hs hu) k)
  exact ⟨q, add_left_cancel (q ▸ e : u+t = u+v)⟩

/-!
Example 06.3. Verify that a real pair (x,y) has exactly the axis components (x,0) and (0,y).

Calculation. Writing a proposed decomposition as (a,0)+(0,b) gives (a,b). Equality with (x,y)
forces a = x and b = y. Conversely those two choices give the required pair.
-/

theorem coordinateAxisSplit (a b x y : ℝ) :
    (a,0) + (0,b) = (x,y) ↔ a = x ∧ b = y := by
  simp [Prod.ext_iff]

/-!
Exercise 06.4. If any two equal S+T decompositions have equal first components, prove that S and
T intersect trivially.

Hint. First compare two decompositions of a common vector.

Solution. Take z in both subspaces. The two decompositions z+0 and 0+z have the same total.
Equality of their first components forces z = 0, as required.
-/

theorem directConverse (S T : Submodule K V)
    (h : ∀ s ∈ S, ∀ t ∈ T, ∀ u ∈ S, ∀ v ∈ T, s+t = u+v → s = u) :
    Disjoint S T := by
  apply Submodule.disjoint_def.mpr
  intro z hs ht
  exact h z hs 0 T.zero_mem 0 S.zero_mem z ht (by simp)

/-!
Exercise 06.5. Express any real pair (x,y) as (a,a)+(b,−b) and establish uniqueness of the two
coefficients.

Hint. Split the pair along the two diagonals.

Solution. We require a+b = x and a−b = y. Adding these equations gives 2a = x+y, and subtracting
gives 2b = x−y. Hence a=(x+y)/2 and b=(x−y)/2. Substitution verifies both equations.
-/

theorem diagonalPairSplit (a b x y : ℝ) : (a,a) + (b,-b) = (x,y) ↔
    a = (x+y)/2 ∧ b = (x-y)/2 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Scope. Uniqueness concerns vectors already in the sum. The two coordinate axes in the xy-plane
have trivial intersection in three dimensions, yet neither axis can supply a nonzero third
coordinate.

Reading note. The lattice operation S ⊔ T is subspace sum. Disjoint S T means their intersection
is the zero subspace. Merely knowing that the subspaces are distinct does not ensure
disjointness.
-/

/-!
### Workshop 1 · What does a pair of sensors recover?

[Workshop in print](books/Operators.pdf#page=248) · [Revision paper](books/Operators.pdf#page=28)

Prerequisites. Lessons 02, 04 and 06.

Exercise 1.6. Two sensors report the sum s and the difference d of real inputs x and y. A
calibration engineer wants to understand how reversing the difference changes the
reconstruction. Establish the exact equivalence between the readings and the reconstructed pair.

Hint. Write the sum of the two sensor equations before subtracting them. Then read your argument
backwards.

Solution. Add x+y=s and x−y=d. The terms in y cancel and 2x=s+d. Subtraction gives 2y=s−d. Since
2 is invertible in the reals, every input must have the displayed form. Conversely, adding the
recovered coordinates gives (2s)/2=s and subtracting them gives (2d)/2=d. Thus every pair of
readings occurs exactly once.

Scope. Changing d to its negative interchanges the recovered coordinates. In characteristic two,
sum and difference coincide. For example, both (1,0) and (0,1) then give (1,1).
-/

theorem recoverReadings (x y s d : ℝ) :
    x + y = s ∧ x - y = d ↔
      x = (s + d) / 2 ∧ y = (s - d) / 2 := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
## 2. Bases and dimension

[Chapter 2 in print](books/Operators.pdf#page=29)

To build a coordinate system, first ask which directions are dispensable. Exchange lets us
remove redundancy without losing the vectors we need to reach.

Prerequisites. Subspaces, linear combinations and uniqueness of decompositions from 05–06.
-/

/-!
### 07 · Span and redundant generators

[Theory](books/Operators.pdf#page=30) · [Practice](books/Operators.pdf#page=31) · [Lean proofs](books/Operators.pdf#page=32)

You have a set of allowed vectors and may add and scale them repeatedly. Which vectors are
reachable, and when can one generator be discarded?

Definition. A linear combination is a finite sum of scalar multiples. The span of S contains all
such sums of members of S, including the empty sum zero. It is the smallest subspace containing
S.

Reading note. The generating set itself need not contain zero. Its span always does. Distinguish
belonging to S from being expressible using members of S.

Lemma 07.1. For vectors u,v, membership of v in the span of u is equivalent to v = au for some
scalar a.

Proof. A finite sum of multiples of u combines into one multiple whose coefficient is the sum of
the coefficients. Conversely a single multiple is already an allowed combination.
-/

theorem oneGenerator (u v : V) :
    v ∈ Submodule.span K {u} ↔ ∃ a : K, a • u = v := by
  exact Submodule.mem_span_singleton

/-!
Theorem 07.2. The span of a set S is contained in a subspace U if and only if every generator in
S belongs to U.

$`\operatorname{span}(S)\subseteq U\quad\Longleftrightarrow\quad S\subseteq U\qquad (U\le V)`

Proof. Each generator is a member of its span, proving one implication. Conversely, scalar
multiplication in U handles each term in a finite combination. Repeated addition keeps the sum
in U, including zero for an empty sum.

To bound a span from above, test only its generators. Closure of the target subspace takes care
of every finite combination at once. In the reverse direction, one coefficient equal to one
shows that the generator itself is already a combination.
-/

theorem spanBoundByGenerators (S : Set V) (P : Submodule K V) :
    Submodule.span K S ≤ P ↔ S ⊆ (P : Set V) := by
  exact Submodule.span_le

/-!
Example 07.3. Show that (4,7) belongs to the real span of (1,1) and (0,1).

Calculation. The first coordinate forces coefficient 4 on the first generator. To reach 7 in the
second coordinate, add 3 copies of the other generator. Thus 4(1,1)+3(0,1) = (4,7).
-/

theorem twoGeneratorWitness :
    ((4,7) : ℝ × ℝ) ∈ Submodule.span ℝ {(1,1),(0,1)} := by
  apply Submodule.mem_span_pair.mpr
  exact ⟨4,3,by ext <;> norm_num⟩

/-!
Exercise 07.4. Decide whether the real pair (2,5) belongs to the span of (1,2).

Hint. First decide what the two coordinates of any multiple must satisfy.

Solution. Every multiple has the form (a,2a). Its first coordinate would force a = 2 and hence
its second would have to be 4. This contradicts the required second coordinate 5.
-/

theorem offGeneratorLine : ((2,5) : ℝ × ℝ) ∉ Submodule.span ℝ {(1,2)} := by
  intro h
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  norm_num at p q
  linarith

/-!
Exercise 07.5. Suppose v already belongs to the span of S. Prove adjoining v to S leaves the
span unchanged.

Hint. Test whether the extra generator enlarges the smallest containing subspace.

Solution. The original span contains every original generator and v. By minimality it contains
the enlarged span. Conversely the enlarged span contains S and hence all of its original span,
giving equality.
-/

theorem redundantGenerator (S : Set V) (v : V) (h : v ∈ Submodule.span K S) :
    Submodule.span K (insert v S) = Submodule.span K S := by
  exact Submodule.span_insert_eq_span h

/-!
Scope. The span of the empty set is the zero subspace. Its only linear combination is the empty
sum, which has value zero. Adjoining zero to that set therefore leaves the span unchanged.

Reading note. The order symbol ≤ compares subspaces by inclusion. In S ⊆ U Lean converts the
subspace U to its underlying set, so the two sides of the comparison have matching types.
-/

/-!
### 08 · Independent families and zero relations

[Theory](books/Operators.pdf#page=33) · [Practice](books/Operators.pdf#page=34) · [Lean proofs](books/Operators.pdf#page=35)

If two different coefficient lists produce the same vector, subtracting them gives a nontrivial
expression for zero. How can we detect this in a pair?

Definition. A family is linearly independent over K when every finite linear combination equal
to zero has all coefficients zero. A relation with even one nonzero coefficient proves
dependence.

Reading note. For a pair, checking that the vectors differ is insufficient. Over ℝ, even
distinct vectors 2v and 3v obey the nontrivial relation 3(2v)−2(3v) = 0.

Lemma 08.1. Every vector in a linearly independent family is nonzero.

Proof. If one vector vanished, giving it coefficient one and every other vector coefficient zero
would produce a zero combination with a nonzero coefficient. That contradicts independence.
-/

theorem independentNonzero {I : Type}
    (v : I → V) (h : LinearIndependent K v) (i : I) :
    v i ≠ 0 := by
  exact h.ne_zero i

/-!
Theorem 08.2. An ordered pair (u,v) is independent iff v is nonzero and no multiple of v equals
u.

$`(u,v)\text{ independent}\quad\Longleftrightarrow\quad v\ne 0\ \text{and}\ u\notin Kv`

Proof. An independent pair cannot contain zero or satisfy u−cv = 0. Conversely, in au+bv = 0 a
nonzero a would imply u = (−b/a)v. Thus a = 0, and v ≠ 0 forces b = 0.

To solve au+bv = 0 for u, division by a requires a ≠ 0. If a vanishes instead, the remaining
equation bv = 0 forces b = 0 using the separate hypothesis v ≠ 0. Both conditions in the
criterion matter.
-/

theorem pairCriterion (w : Fin 2 → V) : LinearIndependent K w ↔
    w 1 ≠ 0 ∧ ∀ a : K, a • w 1 ≠ w 0 := by
  exact linearIndependent_fin2

/-!
Example 08.3. Show that the real vectors (1,3) and (0,2) are independent.

Calculation. The second vector is nonzero because its second entry is 2. Every multiple of it
has first coordinate zero, whereas (1,3) has first coordinate one. The pair criterion applies.
-/

theorem slantedIndependentPair :
    LinearIndependent ℝ (![(1,3),(0,2)] : Fin 2 → ℝ × ℝ) := by
  apply linearIndependent_fin2.mpr
  constructor
  · norm_num [Prod.ext_iff]
  · intro a h
    have e := congrArg Prod.fst h
    norm_num at e

/-!
Exercise 08.4. If the first member of a pair equals c times the second, prove that the pair is
dependent.

Hint. For a proportional pair use the multiplier itself as a witness.

Solution. The hypothesized scalar c witnesses a forbidden equality in the pair criterion.
Explicitly, taking coefficients 1 and −c gives zero with a nonzero first coefficient.
-/

theorem multiplePairDependent (w : Fin 2 → V) (c : K) (h : w 0 = c • w 1) :
    ¬LinearIndependent K w := by
  intro k
  exact (linearIndependent_fin2.mp k).2 c h.symm

/-!
Exercise 08.5. Show that an independent indexed family assigns distinct vectors to distinct
indices.

Hint. For distinct indices with equal values, subtract one copy from the other.

Solution. If two distinct indices gave the same vector, assign coefficients 1 and −1 at those
indices and zero elsewhere. The resulting zero relation would have a nonzero coefficient,
contradicting independence.
-/

theorem independentNoRepetitions {I : Type}
    (v : I → V) (h : LinearIndependent K v) :
    Function.Injective v := by
  exact h.injective

/-!
Scope. Why test that the second vector is nonzero separately? Take a pair (u,0) with u nonzero.
No multiple of the second vector gives u, yet the coefficients 0 and 1 already give a zero
relation.

Reading note. The notation Fin 2 → V describes an ordered pair indexed by 0 and 1. Mathlib’s
linearIndependent\_fin2 uses the second vector as the reference direction.
-/

/-!
### 09 · Bases and the uniqueness of coordinates

[Theory](books/Operators.pdf#page=36) · [Practice](books/Operators.pdf#page=37) · [Lean proofs](books/Operators.pdf#page=38)

Why can two numbers describe a point of the plane even when the chosen axes are oblique? The
reconstruction must exist and must be unique.

Definition. A basis is a linearly independent spanning family. With a finite basis b, the
coordinates of v are the scalars cᵢ such that v equals the sum of cᵢbᵢ. The chosen order
matters.

Reading note. A vector stays fixed when its basis is reordered, but its coordinate list is
permuted. Always specify which basis vector receives the first coefficient.

Lemma 09.1. For a finite basis b and a vector v, combining the basis vectors with their
coordinates in v recovers v.

Proof. The coordinates of v encode a finite expansion of v. Extending its coefficient list by
zero at unused indices has no effect, so summing over every basis index still gives v.
-/

theorem basisReconstruction {I : Type} [Fintype I] (b : Basis I K V) (v : V) :
    ∑ i, b.repr v i • b i = v := by
  exact b.sum_repr v

/-!
Theorem 09.2. For every finite basis b of V and every v, there is exactly one coefficient tuple
c whose expansion equals v.

$`\forall v\in V\quad \exists!\,(c_i)_{i\in I}\in K^I,\qquad v=\sum_{i\in I}c_i b_i`

Proof. Existence follows from reconstruction. Given another expression, subtract the two sums
term by term. Independence forces every coefficient difference to vanish, hence the two tuples
agree at every index.

Spanning answers the existence question. Independence answers uniqueness after subtracting two
expressions. Keeping the two steps separate also diagnoses failure. A vector outside the span
has no coordinates, while a nonzero relation produces two expansions of zero.
-/

theorem uniqueCoordinateTuple {I : Type}
    [Fintype I] (b : Basis I K V) (v : V) :
    ∃! c : I → K, ∑ i, c i • b i = v := by
  refine ⟨b.equivFun v, b.sum_equivFun v, ?_⟩
  intro c h
  apply b.equivFun.symm.injective
  rw [b.equivFun_symm_apply, h, b.equivFun.symm_apply_apply]

/-!
Example 09.3. Determine all real a,b for which a(1,2)+b(1,−1) equals (4,5).

Calculation. The coordinate equations are a+b = 4 and 2a−b = 5. Adding gives 3a = 9, so a = 3
and b = 1. Substitution verifies both coordinates.
-/

theorem obliqueCoordinates (a b : ℝ) :
    a • ((1,2) : ℝ × ℝ) + b • ((1,-1) : ℝ × ℝ) = (4,5) ↔
    a = 3 ∧ b = 1 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 09.4. Find the jth coordinate of basis vector bᵢ in its own basis.

Hint. Write the coordinates of a single generator.

Solution. The coefficient list having one at i and zero elsewhere reconstructs bᵢ. Since every
basis expansion is unique, its jth entry must be one for j = i and zero otherwise.
-/

theorem coordinatesOfBasisMember {I : Type}
    [DecidableEq I] (b : Basis I K V) (i j : I) :
    b.repr (b i) j = if i = j then 1 else 0 := by
  exact b.repr_self_apply i j

/-!
Exercise 09.5. If two vectors have identical coordinates in a fixed basis, prove they are equal.

Hint. Reconstruct the vectors from their matching lists.

Solution. Expand both vectors using the shared coordinate list. Only finitely many entries are
nonzero even for an infinite basis. The sums have the same terms with the same coefficients, so
their values coincide.
-/

theorem sameCoordinates {I : Type} (b : Basis I K V) (v w : V)
    (h : ∀ i, b.repr v i = b.repr w i) : v = w := by
  apply b.repr.injective
  exact Finsupp.ext h

/-!
Scope. The finite basis allows a sum over every index. For an infinite basis, each vector still
has only finitely many nonzero coordinates. Equality of coordinates therefore still determines
the vector.

Reading note. A finite basis b gives the coordinate isomorphism b.equivFun. The inverse sends a
tuple c to its expansion. Injectivity of this inverse proves uniqueness of c.
-/

/-!
### Background · Independence and maximal families

[Read the argument in print](books/Operators.pdf#page=257)

Which sets enter the argument?. Fix an independent set S in V. Order all independent sets
containing S by inclusion. This collection is nonempty because S belongs to it. A chain is a
subcollection in which any two sets are comparable. The union of a nonempty chain contains S.
For an empty chain use S itself as an upper bound.

Why does the union stay independent?. A linear relation tests only finitely many vectors. Each
belongs to some set in the chain. Compare those finitely many sets two at a time, keeping the
larger after each comparison. One member contains every vector of the relation. Independence
there forces every coefficient to vanish. This is precisely where finite support matters.

The foundational assumption. We use the axiom of choice in its equivalent maximality form,
Zorn’s lemma. A nonempty partially ordered set in which every chain has an upper bound has a
maximal element. Apply this to obtain a maximal independent extension B of S. Maximal means that
no larger independent set contains B. It does not mean that B contains all independent sets.

Why maximality supplies spanning. If x lies outside the span of B, a relation involving x and
finitely many members of B has zero coefficient at x. Otherwise division by that coefficient
would express x in the span. All remaining coefficients vanish by independence. Adjoining x
would give a larger independent set, a contradiction. Thus B spans V.

With a finite generating list. Here we can avoid the maximality principle. Scan the generators
in order, adjoining each one that lies outside the current span. The preceding argument
preserves independence. Every skipped generator was already in the span, so the final family
spans the full list. This gives the basis extension needed for rank–nullity.
-/

/-!
### 10 · Exchange and basis extension

[Theory](books/Operators.pdf#page=39) · [Practice](books/Operators.pdf#page=40) · [Lean proofs](books/Operators.pdf#page=41)

You want to include a new direction in an existing spanning family. Which old vector can be
removed while keeping all previously available directions?

Definition. An exchange replaces a generator with a vector that genuinely needs that generator.
Repeated exchange compares an independent family with a spanning family. An independent set can
also be enlarged to a basis.

Reading note. In an expression x = ay + z, recovering y requires a ≠ 0. Check that x lies
outside the span of the remaining generators before attempting division.

Lemma 10.1. If x belongs to the span after adjoining y to S, write x = ay+z with z in the old
span.

Proof. Choose a finite combination representing x. Group the terms involving y and let their
combined coefficient be a. The other terms use members of S only, so their sum z lies in its
span.
-/

theorem separateNewGenerator {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S)) :
    ∃ a : K, ∃ z ∈ Submodule.span K S, x = a • y + z := by
  exact Submodule.mem_span_insert.mp h

/-!
Theorem 10.2. If x belongs to the span of S with y adjoined but lies outside the span of S, then
y belongs to the span of S with x adjoined.

$`x\in\operatorname{span}(S\cup\{y\}),\ x\notin\operatorname{span}S\ \Rightarrow\ y\in\operatorname{span}(S\cup\{x\})`

Proof. Write x = ay+z with z in the old span. The coefficient a is nonzero, since otherwise x =
z. Solving gives y = a⁻¹(x−z), a combination of x and elements of S.

Collect every occurrence of y under one coefficient. If this coefficient vanished, the remaining
expression would place x in the old span. This contradiction licenses division and identifies a
vector whose replacement preserves the span.
-/

theorem exchangeGenerator {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S))
    (k : x ∉ Submodule.span K S) :
    y ∈ Submodule.span K (insert x S) := by
  exact mem_span_insert_exchange h k

/-!
Example 10.3. Recover (0,1) from the real generators (1,0) and (3,2).

Calculation. Half of the second vector has vertical coordinate 1 and horizontal coordinate 3/2.
Subtracting 3/2 copies of the first gives (0,1), exhibiting the old vertical vector after
replacement.
-/

theorem replaceVerticalVector :
    ((0,1) : ℝ × ℝ) ∈ Submodule.span ℝ {(1,0),(3,2)} := by
  apply Submodule.mem_span_pair.mpr
  exact ⟨-3/2,1/2,by ext <;> norm_num⟩

/-!
Exercise 10.4. Under the exchange hypotheses, prove that adjoining x or adjoining y to S
produces the same span.

Hint. Check both directions of inclusion.

Solution. The span with y contains S and x by assumption. The span with x contains S and y by
exchange. Each therefore contains the span generated by the other family, giving equality.
-/

theorem exchangeSameSpan {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S))
    (k : x ∉ Submodule.span K S) :
    Submodule.span K (insert x S) = Submodule.span K (insert y S) := by
  have e := exchangeGenerator h k
  rw [← Submodule.span_insert_eq_span e, Set.insert_comm,
    Submodule.span_insert_eq_span h]

/-!
Exercise 10.5. Show that any independent subset S of a vector space is contained in the range of
some basis.

Hint. Ask why a maximal independent family must span.

Solution. Enlarge S to a maximal independent set. In finite dimension, add available spanning
vectors whenever they preserve independence. In general use Zorn’s lemma, since any finite
relation in a chain union already occurs in one member. Maximality forces spanning, as any
vector outside the span could be added.
-/

theorem extendIndependentSet (S : Set V) (h : LinearIndepOn K id S) :
    ∃ (I : Type) (b : Basis I K V), S ⊆ Set.range b := by
  refine ⟨_,Basis.extend h,?_⟩
  rw [Basis.range_extend]
  exact Basis.subset_extend h

/-!
Scope. Extending a set and exchanging a vector answer different questions. Exchange preserves an
existing span. Extension may enlarge it until no direction outside the span remains.

Reading note. The expression insert y S adjoins a generator to a set. LinearIndepOn K id S tests
independence of the vectors of S indexed by themselves.
-/

/-!
### 11 · Dimension and the exchange bound

[Theory](books/Operators.pdf#page=42) · [Practice](books/Operators.pdf#page=43) · [Lean proofs](books/Operators.pdf#page=44)

Could a clever choice of vectors shrink a basis from five entries to four? Exchange gives a
counting argument that works without determinants.

Definition. A space is finite-dimensional if a finite family spans it. Its dimension is the size
of any basis. A spanning family can contain unnecessary vectors, and an independent one may
still require further directions.

Reading note. Count the indices of a family when it is given as a list. Duplicate entries count
toward its length even though they never add new directions.

Lemma 11.1. In a finite-dimensional space, every basis indexed by a finite set I has size dim V.

Proof. Compare two finite bases by exchanging the vectors of the first into the second.
Independent vectors consume separate positions. Reversing the comparison forces equal sizes.
Thus counting the indices of any basis yields the dimension.
-/

theorem basisSizeInvariant {I : Type} [Fintype I] (b : Basis I K V) :
    finrank K V = Fintype.card I := by
  exact finrank_eq_card_basis b

/-!
Theorem 11.2. For a finite-dimensional space, every independent list of length r has length at
most that of any spanning list of length s.

$`u_1,\ldots,u_r\ \text{independent},\quad v_1,\ldots,v_s\ \text{span }V\quad\Longrightarrow\quad r\le s`

Proof. Insert the independent vectors in order. At each step the next vector lies outside the
span of those inserted. Choose a minimal subset of the remaining old vectors that, with the
inserted ones, spans this next vector. That subset is nonempty. Remove one of its members. By
minimality and exchange, the new vector can replace it without changing the full span. Each
insertion consumes one of s slots, so r ≤ s.

Once the first k independent vectors have been inserted, the next one cannot lie in their span.
Its expression must therefore involve an old generator. Replacing one such generator costs
exactly one position, and there are only s positions available.
-/

theorem exchangeLengthBound [FiniteDimensional K V] {r s : ℕ}
    (u : Fin r → V) (v : Fin s → V) (hu : LinearIndependent K u)
    (hv : Submodule.span K (Set.range v) = ⊤) : r ≤ s := by
  simpa using hu.fintype_card_le_finrank.trans
    (finrank_le_of_span_eq_top hv)

/-!
Example 11.3. Compute the dimension of the real coordinate plane over the real field.

Calculation. The vectors (1,0) and (0,1) span by the coordinate decomposition. A zero
combination forces both coefficients to vanish, so they are independent. This basis has two
members.
-/

theorem dimensionOfPair : finrank ℝ (ℝ × ℝ) = 2 := by
  simp [finrank_prod, finrank_self]

/-!
Exercise 11.4. Prove that the space of K-valued tuples indexed by Fin d has dimension d,
including d = 0.

Hint. Count coordinate vectors.

Solution. Use the d coordinate vectors. Every tuple is the sum of these vectors weighted by its
entries. A zero combination has each coordinate zero, proving independence. For d = 0 the empty
family spans the zero space.
-/

theorem coordinateDimension (d : ℕ) : finrank K (Fin d → K) = d := by
  simp

/-!
Exercise 11.5. Can four vectors in the three-dimensional real coordinate space be independent?

Hint. Suppose all four are independent and compare their number with the dimension.

Solution. If independent, their number would be at most the dimension, as seen by comparison
with the three coordinate vectors. This would give 4 ≤ 3, an impossibility.
-/

theorem fourInThree (v : Fin 4 → Fin 3 → ℝ) : ¬ LinearIndependent ℝ v := by
  intro h
  have k := h.fintype_card_le_finrank
  simp at k

/-!
Scope. The inequality compares list lengths, including zero. The empty list spans the zero
space, so the bound forces every independent list there to be empty as well.

Reading note. Mathlib uses finrank K V for finite dimension over K. The type Fin n carries n
indices, so simp can evaluate the cardinality of an explicitly sized family.
-/

/-!
### 12 · Counting dimensions in a sum

[Theory](books/Operators.pdf#page=45) · [Practice](books/Operators.pdf#page=46) · [Lean proofs](books/Operators.pdf#page=47)

Two three-dimensional subspaces can span fewer than six dimensions. How much does their
intersection reduce the number of independent directions available?

Definition. For subspaces S,T the intersection S ∩ T collects common directions. The sum S+T is
generated by both together. The dimension formula compensates for counting common directions
twice.

Reading note. The union of two bases can be dependent even when there are no repeated vectors.
Start by choosing the same basis on the intersection before extending.

Lemma 12.1. Every subspace S of a finite-dimensional V has dimension at most dim V.

Proof. A basis of S remains linearly independent when its vectors are viewed in V. Comparing
this independent family with a basis of V gives the bound.
-/

theorem subspaceDimensionBound [FiniteDimensional K V] (S : Submodule K V) :
    finrank K S ≤ finrank K V := by
  exact S.finrank_le

/-!
Theorem 12.2. For finite-dimensional subspaces S,T, the dimensions of their sum and intersection
add up to dim S + dim T.

$`\dim(S+T)+\dim(S\cap T)=\dim S+\dim T`

Proof. Extend a basis of the intersection separately inside S and T. Combine the two extensions,
listing the common basis once. The result spans the sum. In any relation the extra S terms lie
in the intersection, so their coefficients vanish. Independence in T handles the remaining
terms. Counting gives the formula.

Let r count the common basis vectors, and let a and b count the extra vectors for S and T. To
test a relation in the enlarged list, isolate the extra S vectors. Their combination lies in T
because every remaining term does. It is also in S, so its unique expansion in the chosen S
basis uses only intersection vectors.
-/

theorem dimensionOfSubspaceSum (S T : Submodule K V)
    [FiniteDimensional K S] [FiniteDimensional K T] :
    finrank K ↥(S ⊔ T) + finrank K ↥(S ⊓ T) =
      finrank K S + finrank K T := by
  exact S.finrank_sup_add_finrank_inf_eq T

/-!
Example 12.3. Subspaces of dimensions 4 and 5 in a finite-dimensional space have a sum of
dimension 7. Find the dimension of their intersection.

Calculation. Insert the three known dimensions into the sum formula. The unknown d satisfies 7+d
= 4+5 = 9. Thus exactly two dimensions are shared.
-/

theorem intersectionFromDimensions [FiniteDimensional K V]
    (S T : Submodule K V)
    (h : finrank K S = 4) (k : finrank K T = 5)
    (s : finrank K ↥(S ⊔ T) = 7) : finrank K ↥(S ⊓ T) = 2 := by
  have e := dimensionOfSubspaceSum S T
  omega

/-!
Exercise 12.4. If two subspaces of finite-dimensional V are complementary, show their dimensions
add up to dim V.

Hint. Set the intersection dimension to zero.

Solution. Complementarity gives S+T = V and S ∩ T = \{0\}. The latter has dimension zero.
Substituting these identities into the dimension formula leaves only the dimension of V on the
left.
-/

theorem complementaryDimensions [FiniteDimensional K V]
    (S T : Submodule K V) (h : IsCompl S T) :
    finrank K S + finrank K T = finrank K V := by
  exact Submodule.finrank_add_eq_of_isCompl h

/-!
Exercise 12.5. If S lies in finite-dimensional T and the two subspaces have equal dimension,
prove S = T.

Hint. Extend the smaller basis inside the larger subspace.

Solution. A basis of S is independent in T. If T contained a vector outside S, adjoining that
vector would create an independent list longer than dim T. Therefore T has no such vector.
-/

theorem sameDimensionInclusion (S T : Submodule K V) [FiniteDimensional K T]
    (h : S ≤ T) (d : finrank K S = finrank K T) : S = T := by
  exact Submodule.eq_of_le_of_finrank_eq h d

/-!
Scope. The dimension formula only needs S and T to be finite dimensional. Even in the space of
all polynomials, the spans of 1, x and of x, x² have a three-dimensional sum and share one
direction.

Reading note. The notation ↥S treats a subspace as a type of vectors with membership proofs.
This permits finrank K S and finrank K V in one dimension calculation.
-/

/-!
### Workshop 2 · Can two large subspaces avoid each other?

[Workshop in print](books/Operators.pdf#page=249) · [Revision paper](books/Operators.pdf#page=48)

Prerequisites. Lessons 07, 10 and 12.

Exercise 2.6. In a finite-dimensional space V take subspaces S and T. Suppose their dimensions
add to more than the dimension of V. Prove that their intersection has positive dimension. The
subspaces need not span V together.

Hint. Use the dimension formula on the actual sum, then bound that sum by the ambient dimension.

Solution. Write s, t and d for the dimensions of S, T and V. If r is the dimension of the sum
and k that of the intersection, then r+k=s+t by 12.2. Since the sum is a subspace, r≤d. Thus
r+k>d≥r, forcing k>0. Replacing r by d at the outset would assume a spanning property that was
never given.

Scope. The strict inequality matters. The horizontal and vertical axes in the plane each have
dimension one and meet only at zero. Their dimensions add to exactly two.
-/

theorem forcedOverlap [FiniteDimensional K V] (S T : Submodule K V)
    (h : finrank K V < finrank K S + finrank K T) :
    0 < finrank K ↥(S ⊓ T) := by
  have eqn := dimensionOfSubspaceSum S T
  have bound := subspaceDimensionBound (S ⊔ T)
  omega

/-!
## 3. Linear transformations

[Chapter 3 in print](books/Operators.pdf#page=49)

Think of a map as a measuring device. Its kernel describes what it cannot see. Its range
describes what it can report. A change of basis changes the numbers on the display.

Prerequisites. The basis and dimension results of 09–12.
-/

/-!
### 13 · Linear maps from prescribed values

[Theory](books/Operators.pdf#page=50) · [Practice](books/Operators.pdf#page=51) · [Lean proofs](books/Operators.pdf#page=52)

How many values must we specify to define a linear map on the whole space? A basis lets us
assign outputs freely and recover every remaining value.

Definition. A map T from V to W over the same field K is linear if T(u+v) = T(u)+T(v) and T(av)
= aT(v). It consequently preserves every finite linear combination.

Reading note. Arbitrary assignments to dependent generators may be inconsistent. Whenever the
inputs satisfy a linear relation, their proposed images must satisfy the same relation.

Lemma 13.1. For a linear map T, scalars a,b and vectors u,v, prove T(au+bv) = aT(u)+bT(v).

Proof. First apply additivity to separate the two terms. Each image of a scaled vector then
becomes its scalar times the corresponding image by homogeneity.
-/

theorem imageOfCombination (T : V →ₗ[K] W) (a b : K) (u v : V) :
    T (a • u+b • v) = a • T u+b • T v := by
  rw [map_add, map_smul, map_smul]

/-!
Theorem 13.2. Given a basis b of V and arbitrary target values wᵢ in W, there is exactly one
linear map T with T(bᵢ) = wᵢ for all i.

$`\text{Given a basis }(b_i)\text{ and }(w_i)\subseteq W,\quad \exists!\,T:V\to W\ \text{linear},\ T(b_i)=w_i`

Proof. Expand each input in b and replace each bᵢ by wᵢ with the same coefficient. Unique
coordinates make this unambiguous. Adding or scaling inputs adds or scales coefficients, so the
resulting map is linear. Any linear map with those prescribed images must give the same
expansion.

A vector can have several expressions in a spanning family. A basis removes that ambiguity. Use
its unique coefficients for the proposed images too. Additivity and scalar compatibility then
follow from the corresponding rules for combining coefficient lists.
-/

theorem extendFromBasis {I : Type} (b : Basis I K V) (w : I → W) :
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i := by
  refine ⟨b.constr K w, b.constr_basis K w, ?_⟩
  intro T h
  apply b.ext
  intro i
  rw [h, b.constr_basis]

/-!
Example 13.3. A real linear functional T satisfies T(1,0) = 4 and T(0,1) = −1. Compute T(2,−3).

Calculation. The input is twice the first coordinate vector minus three times the second.
Linearity gives 2·4−3·(−1) = 8+3 = 11. No other function values are needed.
-/

theorem valueAtPlanePoint (T : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : T (1,0) = 4) (k : T (0,1) = -1) :
    T (2,-3) = 11 := by
  have e : ((2,-3) : ℝ × ℝ) =
      (2:ℝ) • (1,0) + (-3:ℝ) • (0,1) := by ext <;> norm_num
  rw [e, imageOfCombination, h, k]
  norm_num

/-!
Exercise 13.4. Can any real linear map from ℝ to ℝ satisfy T(x) = x+2 for every x?

Hint. Compare T(0+0) with T(0)+T(0), then test the proposed formula at zero.

Solution. Every linear map takes zero to zero, since applying additivity to 0+0 gives T(0) =
T(0)+T(0). The proposed rule takes zero to 2, making it impossible.
-/

theorem translationNotLinear : ¬∃ T : ℝ →ₗ[ℝ] ℝ, ∀ x, T x = x+2 := by
  rintro ⟨T,h⟩
  have e := h 0
  norm_num at e

/-!
Exercise 13.5. If w = 3u−v in a real vector space, prove T(w) = 3T(u)−T(v) for every real linear
functional T.

Hint. Apply linearity to the relation linking the third input to the first two.

Solution. Replace w by its given combination. Linearity preserves subtraction because it
preserves addition and multiplication by −1. Pull the scalar 3 outside to obtain the required
expression.
-/

theorem constrainedThirdImage {E : Type}
    [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] ℝ)
    (u v w : E) (h : w = (3:ℝ) • u - v) : T w = 3*T u - T v := by
  rw [h, map_sub, map_smul, smul_eq_mul]

/-!
Scope. The prescribed values may repeat or all be zero. Uniqueness concerns the map extending
the assignment. It says nothing about whether that map sends distinct inputs to distinct
outputs.

Reading note. An element of V →ₗ\[K\] W packages a function and its linearity proofs.
Basis.constr turns a family of target values into such a map.
-/

/-!
### 14 · Algebra of linear maps

[Theory](books/Operators.pdf#page=53) · [Practice](books/Operators.pdf#page=54) · [Lean proofs](books/Operators.pdf#page=55)

Adding two maps and composing them are different operations. When are these operations defined,
and how does distribution connect them?

Definition. Linear maps V → W form a vector space under pointwise operations. Composition ST
means first T then S, requiring the codomain of T to match the domain of S. An endomorphism has
the same domain and codomain.

Reading note. To compare ST and TS first check that both make sense. Even endomorphisms of a
common space can produce different answers in the two orders.

Lemma 14.1. Given maps T,R from V to W and scalars a,b, compute the value of aT+bR at v.

Proof. Scaling a map scales each output, and adding maps adds their outputs at the same input.
Evaluation therefore gives aT(v)+bR(v) by the pointwise definitions.
-/

theorem mapCombinationValue (T R : V →ₗ[K] W) (a b : K) (v : V) :
    (a • T+b • R) v = a • T v+b • R v := by
  rfl

/-!
Theorem 14.2. Composing a linear combination of T and R with a linear map S on the left gives
the same linear combination of the composites.

$`S\circ(aT+bR)=a(S\circ T)+b(S\circ R)`

Proof. At v the left side equals S(aT(v)+bR(v)). Linearity of S turns this into
aS(T(v))+bS(R(v)). This is the right side evaluated at the same arbitrary v, proving equality.

The outside map receives a linear combination of output vectors. Its own linearity moves each
scalar through the map. This explains why one cannot assume arbitrary nonlinear postcomposition
has the same distribution property.
-/

theorem compositionDistributes (S : W →ₗ[K] U) (T R : V →ₗ[K] W) (a b : K) :
    S.comp (a • T+b • R) = a • S.comp T+b • S.comp R := by
  apply LinearMap.ext
  intro v
  simp [map_add, map_smul]

/-!
Example 14.3. Combine the first and second coordinate maps on the real plane with weights 2 and
−3. Evaluate the result at (4,1).

Calculation. The first map returns 4 and the second returns 1. Weighting their values gives
2·4−3·1 = 5, which equals evaluating the combined linear map.
-/

theorem weightedCoordinates : ((2:ℝ) • LinearMap.fst ℝ ℝ ℝ +
    (-3:ℝ) • LinearMap.snd ℝ ℝ ℝ) (4,1) = 5 := by
  norm_num

/-!
Exercise 14.4. For real plane maps D(x,y) = (2x,y) and P(x,y) = (y,x), prove DP and PD differ at
(1,0).

Hint. Compare the two orders at (1,0).

Solution. Applying P first gives (0,1), which D fixes. Applying D first gives (2,0), which P
sends to (0,2). The second coordinates differ, so these two values are distinct.
-/

theorem swapScaleOrder : let D := fun p : ℝ × ℝ => (2*p.1,p.2)
    let P := fun p : ℝ × ℝ => (p.2,p.1)
    D (P (1,0)) ≠ P (D (1,0)) := by
  norm_num

/-!
Exercise 14.5. Prove that composing three linear endomorphisms in a fixed order is independent
of the grouping.

Hint. Expand the composite at an arbitrary input.

Solution. For each v, either grouping first produces C(v), then B(C(v)), then A(B(C(v))). The
two grouped maps agree on every input, so they are equal.
-/

theorem compositionAssociative (A B C : V →ₗ[K] V) :
    (A.comp B).comp C = A.comp (B.comp C) := by
  rfl

/-!
Scope. Composition on the left preserves addition because the outer map is linear. Translating
real outputs by 1 would fail this test already at zero, where adding the two translated values
gives 2.

Reading note. Use LinearMap.ext to turn equality of linear maps into equality at an arbitrary
vector. The simplifier then unfolds how composition and pointwise operations act.
-/

/-!
### 15 · Kernels, ranges and solution sets

[Theory](books/Operators.pdf#page=56) · [Practice](books/Operators.pdf#page=57) · [Lean proofs](books/Operators.pdf#page=58)

A system may have many solutions, yet the difference of any two solves a single homogeneous
system. How much does that homogeneous system explain?

Definition. The kernel of a linear map T is the subspace of inputs sent to zero. Its range is
the subspace of actual outputs. Injectivity means equal outputs imply equal inputs. Surjectivity
means every target is attained.

Reading note. A trivial kernel guarantees at most one solution for each target. Existence for
every target requires a separate range argument.

Lemma 15.1. For a linear map T and vectors x,y, show T(x) = T(y) iff x−y belongs to ker T.

Proof. The difference x−y belongs to the kernel precisely when T(x−y) vanishes. By linearity
this value is T(x)−T(y). A difference is zero exactly when its two terms agree.
-/

theorem sameImageDifference (T : V →ₗ[K] W) (x y : V) :
    T x = T y ↔ x-y ∈ T.ker := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-!
Theorem 15.2. A linear map T is injective exactly when its kernel contains only the zero vector.

$`T\text{ is injective}\quad\Longleftrightarrow\quad\ker T=\{0\}`

Proof. If T is injective and T(x) = 0 = T(0), then x = 0. Conversely, if only zero lies in the
kernel, equal images imply x−y lies in the kernel. Thus x−y = 0 and x = y.

Begin with two solutions of T(x) = y. Their difference lies in the kernel. Conversely, adding
any kernel vector to one solution preserves its image. This gives a complete description of each
nonempty solution set as a translated kernel.
-/

theorem injectiveKernelCriterion (T : V →ₗ[K] W) :
    Function.Injective T ↔ T.ker = ⊥ := by
  exact LinearMap.ker_eq_bot.symm

/-!
Example 15.3. Which points (x,y) lie in the kernel of the first-coordinate projection on the
real plane?

Calculation. The projection returns x, so its value is zero precisely when x = 0. The value of y
is unrestricted. The kernel is therefore the entire second coordinate axis.
-/

theorem projectionKernel (x y : ℝ) :
    (x,y) ∈ (LinearMap.fst ℝ ℝ ℝ).ker ↔ x = 0 := by
  rw [LinearMap.mem_ker, LinearMap.fst_apply]

/-!
Exercise 15.4. Show that a linear map T is surjective iff its range is the whole target.

Hint. First prove the range statement by choosing a preimage.

Solution. By definition a target vector belongs to the range precisely when some input maps to
it. Requiring that for every target is equivalent to saying the range has all possible members.
-/

theorem surjectiveRangeCriterion (T : V →ₗ[K] W) :
    Function.Surjective T ↔ T.range = ⊤ := by
  exact LinearMap.range_eq_top.symm

/-!
Exercise 15.5. For composable linear maps T and S, prove that the range of T lies in the kernel
of S iff ST is the zero map.

Hint. Translate membership of an intermediate output in a kernel into a composition equation.

Solution. If the inclusion holds, S(T(x)) = 0 for every x. Conversely, take any vector in the
range and write it as T(x). The vanishing composite says precisely that S kills this vector.
-/

theorem vanishingComposite (T : V →ₗ[K] W) (S : W →ₗ[K] U) :
    T.range ≤ S.ker ↔ S.comp T = 0 := by
  exact LinearMap.range_le_ker_iff

/-!
Scope. One solution x to T(x) = b gives every other solution by adding a vector in the kernel.
For the first projection and b = 3 this is the entire vertical line through (3,0).

Reading note. In the lattice of subspaces ⊥ denotes the zero subspace and ⊤ the whole space. The
statement T.ker = ⊥ captures triviality without explicitly quantifying over vectors.
-/

/-!
### 16 · Rank and nullity

[Theory](books/Operators.pdf#page=59) · [Practice](books/Operators.pdf#page=60) · [Lean proofs](books/Operators.pdf#page=61)

An instrument accepts eight input coordinates but its readings use only five independent
directions. How many independent changes of input could be invisible?

Definition. The rank of T is the dimension of its range. Nullity is the dimension of its kernel.
When V is finite-dimensional, these two dimensions partition the size of any basis of the
domain.

Reading note. Rank plus nullity counts independent input directions. The target dimension bounds
the rank, but a larger output format alone cannot increase the dimension of the range.

Lemma 16.1. For a linear map with finite-dimensional domain, the rank is at most the dimension
of that domain.

Proof. Map a basis of V into the target. Its images span the range since every input is a
combination of the basis vectors. An independent basis of the range can be no longer than this
spanning family.
-/

theorem rankBoundInput [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K T.range ≤ finrank K V := by
  exact T.finrank_range_le

/-!
Theorem 16.2. For every linear map T from finite-dimensional V to W, rank plus nullity equals
dim V.

$`\dim\operatorname{im} T+\dim\ker T=\dim V`

Proof. Extend a kernel basis u₁,…,uₖ by vectors v₁,…,vᵣ to a basis of V. Applying T to any
expansion kills the u terms, so the images of the v vectors span the range. If a combination of
those images vanishes, the same combination of v vectors equals a combination of u vectors.
Subtract and use independence to get zero coefficients. The range thus has dimension r and V has
dimension k+r.

Call the kernel basis u₁,…,uₖ and the added vectors v₁,…,vᵣ. Every input splits into a sum from
the two lists. T kills the first sum and carries the second to a combination of the T(vⱼ). If
that combination is zero, the corresponding input can also be expressed using only the uᵢ.
Uniqueness of coordinates now forces each coefficient of the added vectors to vanish.
-/

theorem rankAndNullity [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K T.range + finrank K T.ker = finrank K V := by
  exact T.finrank_range_add_finrank_ker

/-!
Example 16.3. A linear map from eight real input coordinates to six real output coordinates has
rank 5. Find its nullity.

Calculation. The coordinate domain has dimension 8. Rank–nullity therefore gives 5 plus the
kernel dimension equal to 8. Exactly three independent directions of input variation are lost.
-/

theorem fiveFromEight (T : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (h : finrank ℝ T.range = 5) : finrank ℝ T.ker = 3 := by
  have e := rankAndNullity T
  rw [h, coordinateDimension] at e
  omega

/-!
Exercise 16.4. Prove that no linear map from real three-space to the real coordinate plane can
be injective.

Hint. Compare domain and range dimensions.

Solution. An injection would carry the three coordinate vectors to an independent family. The
plane has dimension two, so no independent family of three vectors fits there. Thus injectivity
is impossible.
-/

theorem noPlaneInjection (T : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    ¬Function.Injective T := by
  intro h
  have e := LinearMap.finrank_le_finrank_of_injective h
  rw [coordinateDimension, dimensionOfPair] at e
  omega

/-!
Exercise 16.5. For a linear endomorphism of a finite-dimensional space, prove injectivity is
equivalent to surjectivity.

Hint. Consider what happens when the rank equals the ambient dimension.

Solution. By rank–nullity, having kernel dimension zero is equivalent to rank equaling dim V. A
zero-dimensional kernel is trivial, and a subspace with full dimension equals V. Apply the
kernel and range criteria to conclude.
-/

theorem finiteEndomorphismCriterion [FiniteDimensional K V] (T : V →ₗ[K] V) :
    Function.Injective T ↔ Function.Surjective T := by
  exact LinearMap.injective_iff_surjective

/-!
Scope. On the space of all polynomials, multiplication by x is injective but misses the constant 1. This is where the finite dimension in the last exercise makes a difference.

Reading note. The expressions finrank K T.range and finrank K T.ker count the output and
invisible directions. Mathlib requires finite dimension of the domain for this identity.
-/

/-!
### 17 · Matrix entries and composition

[Theory](books/Operators.pdf#page=62) · [Practice](books/Operators.pdf#page=63) · [Lean proofs](books/Operators.pdf#page=64)

A linear map is determined by the images of its basis vectors. What operation on their
coordinate tables models applying two maps in succession?

Definition. Given input basis b and output basis c, column j of the matrix of T lists the
coordinates of T(bⱼ) in c. The product entry (i,j) sums row i of the left matrix times column j
of the right matrix.

Reading note. To multiply matrices representing successive maps, use the same basis for the
intermediate space. Matching array sizes alone does not ensure that the intermediate coordinates
agree.

Lemma 17.1. The (i,j) entry of the matrix of linear T relative to finite bases b,c is the ith
coordinate of T(bⱼ) in c.

Proof. The jth input basis vector has one at position j and zero elsewhere in its own
coordinates. Its image therefore selects column j of the representing matrix. Reading entry i
gives the stated coordinate.
-/

theorem coordinateTableEntry {I J : Type}
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I K V) (c : Basis J K W) (T : V →ₗ[K] W)
    (i : J) (j : I) :
    LinearMap.toMatrix b c T i j = c.repr (T (b j)) i := by
  exact LinearMap.toMatrix_apply b c T i j

/-!
Theorem 17.2. For linear maps T from V to W and S from W to U with finite bases b,c,d, the
matrix of ST is the product of their matrices in that order.

$`[S\circ T]_{d\leftarrow b}=[S]_{d\leftarrow c}[T]_{c\leftarrow b}`

Proof. Expand T(bⱼ) in basis c. Applying S gives a combination of the vectors S(cₖ) with exactly
those coefficients. Its ith coordinate in d is the sum over k of the (i,k) entry for S times the
(k,j) entry for T. This holds for every i,j.

Column j of the product is the result of applying the second matrix action to the coordinates of
the first image. Each intermediate coordinate weights a column of the left factor. Summing these
contributions explains the row-by-column rule.
-/

theorem coordinateTableComposition {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Finite L]
    (b : Basis I K V) (c : Basis J K W) (d : Basis L K U)
    (S : W →ₗ[K] U) (T : V →ₗ[K] W) :
    LinearMap.toMatrix b d (S.comp T) =
      LinearMap.toMatrix c d S * LinearMap.toMatrix b c T := by
  exact LinearMap.toMatrix_comp b c d S T

/-!
Example 17.3. Multiply the real matrix with rows (2,1),(−1,3) by the matrix with rows
(0,4),(1,−2).

Calculation. The first output row is (2·0+1·1, 2·4+1·(−2)) = (1,6). The second row is
((−1)·0+3·1, (−1)·4+3·(−2)) = (3,−10).
-/

theorem twoByTwoProduct : (!![2,1; -1,3] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![0,4; 1,-2] = !![1,6; 3,-10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Exercise 17.4. For compatible matrices A and B over K with A having finitely many columns, prove
that transposing their product gives BᵀAᵀ.

Hint. Expand a single transposed entry.

Solution. Entry (i,j) of the transpose is the sum of AⱼₖBₖᵢ over k. Commuting the scalar factors
gives the sum of BₖᵢAⱼₖ, which is entry (i,j) of BᵀAᵀ.
-/

theorem transposeReversesOrder {I J L : Type}
    [Fintype J] (A : Matrix I J K) (B : Matrix J L K) :
    (A*B)ᵀ = Bᵀ*Aᵀ := by
  exact Matrix.transpose_mul A B

/-!
Exercise 17.5. For compatible matrices A,B over K with finite column sets and a compatible
column x, prove A(Bx) = (AB)x.

Hint. Interchange two finite sums without changing their indexing sets.

Solution. Expand component i as the sum of AᵢⱼBⱼₖxₖ over j and k. Interchange the finite sums
and take xₖ outside the sum over j. The inner sum is (AB)ᵢₖ, giving the desired component.
-/

theorem successiveColumnAction {I J L : Type} [Fintype J] [Fintype L]
    (A : Matrix I J K) (B : Matrix J L K) (x : L → K) :
    A *ᵥ (B *ᵥ x) = (A*B) *ᵥ x := by
  exact Matrix.mulVec_mulVec x A B

/-!
Scope. The transpose identity sums over the shared index only. The outer row and column sets can
even be infinite because computing one product entry never requires summing over them.

Reading note. LinearMap.toMatrix receives the domain basis first and the codomain basis second.
Lean writes matrix multiplication as ∗ and matrix action on a column as ∗ᵥ.
-/

/-!
### 18 · Column spaces, row spaces and rank

[Theory](books/Operators.pdf#page=65) · [Practice](books/Operators.pdf#page=66) · [Lean proofs](books/Operators.pdf#page=67)

Suppose a large table is generated by multiplying two much narrower tables. What can we infer
about its independent rows and columns without computing the product?

Definition. The column rank of a finite matrix is the dimension of the span of its columns. Row
rank uses its rows instead. A factorization A = CR through r intermediate coordinates expresses
each column of A using the r columns of C.

Reading note. The number of intermediate coordinates gives an upper bound. Repeated or dependent
columns in a proposed factorization can make the actual rank strictly smaller.

Lemma 18.1. For compatible matrices A,B over K, each with finitely many columns, prove rank(AB)
≤ min(rank A, rank B).

Proof. Each output of AB is an output of A. Also, the image of AB is obtained by applying A to
the image of B. Applying A to a spanning family preserves spanning of that image and cannot
increase its size. Combine the two bounds.
-/

theorem productRankCeiling {I J L : Type} [Fintype J] [Fintype L]
    (A : Matrix I J K) (B : Matrix J L K) :
    (A*B).rank ≤ min A.rank B.rank := by
  exact Matrix.rank_mul_le A B

/-!
Theorem 18.2. The row and column ranks of any finite matrix over K are equal.

$`\dim\operatorname{span}\{\text{rows of }A\}=\dim\operatorname{span}\{\text{columns of }A\}`

Proof. Take a basis of r columns from the matrix and write A = CR using their coordinate
coefficients. Each row of A then lies in the span of the r rows of R, so row rank is at most
column rank. Applying the same argument to the transpose reverses the inequality.

For an m by n matrix choose r independent columns spanning the column space. The resulting C is
m by r. Column j of R consists of the r coefficients needed to rebuild column j of A. Fix row i
in the product. The coefficients in that row of C are now the weights of a combination of rows
of R.
-/

theorem rowColumnRankEquality {I J : Type}
    [Fintype I] [Fintype J] (A : Matrix I J K) :
    finrank K (Submodule.span K (Set.range A.row)) =
      finrank K (Submodule.span K (Set.range A.col)) := by
  rw [← Matrix.rank_eq_finrank_span_row,
      ← Matrix.rank_eq_finrank_span_cols]

/-!
Example 18.3. A 5×8 matrix factors as a 5×2 matrix C times a 2×8 matrix R. Prove its rank is at
most two.

Calculation. Every column of CR combines the two columns of C. Their span has dimension at most
two. Thus the product rank is at most two even though its shape alone allows five.
-/

theorem narrowProductRank (C : Matrix (Fin 5) (Fin 2) K)
    (R : Matrix (Fin 2) (Fin 8) K) :
    (C*R).rank ≤ 2 := by
  exact (Matrix.rank_mul_le_left C R).trans C.rank_le_width

/-!
Exercise 18.4. For vectors u,v over K with v finitely indexed, show that the matrix with entries
uᵢvⱼ has rank at most one.

Hint. Inspect the form of every column.

Solution. Column j is vⱼ times u, so every column belongs to the span of one vector. That space
is a line if u is nonzero and the zero space otherwise. Both dimensions are at most one.
-/

theorem outerProductRankBound {I J : Type}
    [Fintype J] (u : I → K) (v : J → K) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

/-!
Exercise 18.5. For compatible finite matrices over K with DB = I, prove that left multiplication
by B preserves the rank of A.

Hint. Apply the product inequality once before and once after recovery.

Solution. The product bound gives rank(BA) ≤ rank A. On the other hand, D(BA) = (DB)A = A.
Applying the same bound to D(BA) gives rank A ≤ rank(BA). Antisymmetry yields equality.
-/

theorem rankAfterEmbedding {I J L : Type}
    [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    (B : Matrix I J K) (D : Matrix J I K) (A : Matrix J L K)
    (h : D*B = 1) : (B*A).rank = A.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right B A)
  simpa [← Matrix.mul_assoc, h] using Matrix.rank_mul_le_right D (B*A)

/-!
Scope. From DB = I we obtain A = D(BA). Applying the product bound to this second factorization
shows why B cannot lower the rank here. B may have more rows than columns.

Reading note. Matrix.rank counts dimensions over the scalar field. A.row and A.col are indexed
families, and Set.range turns each family into the set whose span is measured.
-/

/-!
### 19 · When a linear map can be reversed

[Theory](books/Operators.pdf#page=68) · [Practice](books/Operators.pdf#page=69) · [Lean proofs](books/Operators.pdf#page=70)

A linear measurement loses information when two inputs produce the same reading. If the input
and output dimensions match, can preserving distinct inputs also guarantee every output is
attainable?

Definition. An isomorphism is a linear bijection. Its inverse is linear because applying the
original map to a proposed linear combination recovers the desired combination of outputs.
Isomorphic spaces admit such a map between them.

Reading note. Equal finite dimensions guarantee the existence of an isomorphism. The zero map on
a nonzero space shows that an arbitrary map between those spaces might fail.

Lemma 19.1. If an isomorphism e from V to W exists and V,W are finite-dimensional, their
dimensions agree.

Proof. An isomorphism sends an independent list to an independent list by injectivity.
Surjectivity makes the image of a spanning list span. Thus a basis is transported to a basis of
the same size.
-/

theorem isoCarryDimension [FiniteDimensional K V] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : finrank K V = finrank K W := by
  exact e.finrank_eq

/-!
Theorem 19.2. Two finite-dimensional vector spaces over the same field are isomorphic exactly
when their dimensions agree.

$`V\cong W\quad\Longleftrightarrow\quad\dim_K V=\dim_K W\qquad(\dim V,\dim W<\infty)`

Proof. The lemma proves necessity. Conversely take bases with matching index sets and send each
vector of the first basis to the corresponding vector of the second. Extending linearly gives a
map with inverse defined by the reverse matching.

To see why matching bases works, take the coordinate column of a vector in the first basis and
reconstruct using the second. Reversing those two operations returns the original vector because
its basis expansion is unique.
-/

theorem isoDimensionTest [FiniteDimensional K V] [FiniteDimensional K W] :
    Nonempty (V ≃ₗ[K] W) ↔ finrank K V = finrank K W := by
  exact ⟨fun ⟨e⟩ => isoCarryDimension e,
    fun h => ⟨LinearEquiv.ofFinrankEq V W h⟩⟩

/-!
Example 19.3. Recover both coordinates from the shear (x,y) ↦ (x+ty,y) for an arbitrary scalar
t.

Calculation. The second output is unchanged. Subtract t times that output from the first to
recover x. Indeed (x+ty)−ty = x, over every field and for every t.
-/

theorem isoShearUndo (x y t : K) : (x+t*y-t*y,y) = (x,y) := by
  rw [add_sub_cancel_right]

/-!
Exercise 19.4. Revisit 16.5. Prove the equivalence of injectivity and surjectivity for a
finite-dimensional endomorphism using the image of a basis.

Hint. Compare the number of images with the dimension of the space.

Solution. Choose a basis of n vectors. An injective map sends it to an independent family of n
vectors, hence a basis. A surjective map sends it to a spanning family of n vectors, also a
basis. The first implication gives surjectivity. In the reverse direction, independence of the
images forces every kernel coefficient to vanish.
-/

theorem isoEndCriteria [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f := by
  exact LinearMap.injective_iff_surjective

/-!
Exercise 19.5. Suppose L is a left inverse of f and R is a right inverse. Show that L and R
coincide.

Hint. Apply both proposed inverses to a common input.

Solution. For any y, replace y by f(Ry) inside Ly. The left inverse property then turns L(f(Ry))
into Ry. Agreement at every input gives equality of the two linear maps.
-/

theorem isoLeftRightAgree (f : V →ₗ[K] W) (L R : W →ₗ[K] V)
    (hl : ∀ x, L (f x) = x) (hr : ∀ y, f (R y) = y) : L = R := by
  apply LinearMap.ext
  intro y
  exact (congrArg L (hr y)).symm.trans (hl (R y))

/-!
Scope. A left inverse and a right inverse must agree whenever both exist, even in infinite
dimension. In L(f(R(y))), simplifying the inner pair gives L(y), while simplifying the outer
pair gives R(y).

Reading note. The type V ≃ₗ\[K\] W contains an isomorphism together with its inverse. Nonempty
turns the existence of such data into a proposition. The notation finrank records finite
dimension.
-/

/-!
### 20 · Coordinates and conjugation

[Theory](books/Operators.pdf#page=71) · [Practice](books/Operators.pdf#page=72) · [Lean proofs](books/Operators.pdf#page=73)

Changing basis changes the numerical description of an operator. Which transition matrix belongs
on each side, and how can we check the order without memorizing a formula?

Definition. Write P(C←B) for the matrix whose jth column consists of the coordinates of bⱼ in
basis C. It translates a B-coordinate column to a C-coordinate column. All bases here are
finite.

Reading note. The rightmost matrix acts first. A formula intended to act on C-coordinates must
first convert those coordinates into whatever form the next matrix expects.

Lemma 20.1. For bases B,C of V, multiplying the B-coordinate column of x by P(C←B) gives its
C-coordinate column.

Proof. Expand x in B and take C-coordinates of each term. Linearity gives a sum of the columns
of P(C←B), weighted by the B-coordinates of x. This is matrix multiplication.
-/

theorem basisConversion {I : Type} [Fintype I] (B C : Basis I K V) (x : V) :
    C.toMatrix B *ᵥ (B.repr x) = C.repr x := by
  exact B.toMatrix_mulVec_repr C x

/-!
Theorem 20.2. For two bases B,C with a common finite index set, the C-matrix of T equals P(C←B)
times its B-matrix times P(B←C).

$`[T]_C=P_{C\leftarrow B}\,[T]_B\,P_{B\leftarrow C}`

Proof. Apply the product to an arbitrary C-coordinate vector. The right factor converts it to B,
the middle factor computes the image in B, and the left factor returns the image in C. Equality
on all coordinate vectors proves equality of matrices.

Start with the jth coordinate column in basis C. Converting to B, applying the B-matrix and
returning to C gives the coordinates of T(cⱼ). These are precisely column j of the desired
matrix.
-/

theorem basisConjugation (B C : Basis n K V) (T : V →ₗ[K] V) :
    LinearMap.toMatrix C C T = C.toMatrix B *
      LinearMap.toMatrix B B T * B.toMatrix C := by
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    C B C B T).symm

/-!
Example 20.3. Find real coefficients a,b representing (7,1) as a(1,1)+b(2,−1).

Calculation. The coordinates require a+2b = 7 and a−b = 1. Subtracting gives 3b = 6, so b = 2
and a = 3. Substitution verifies both equations.
-/

theorem basisTiltedPlane
    (a b : ℝ) : (a+2*b = 7 ∧ a-b = 1) ↔ a = 3 ∧ b = 2 := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

/-!
Exercise 20.4. Show that changing from D to B and then to C agrees with changing directly from D
to C.

Hint. Trace the intermediate coordinate system in the first exercise.

Solution. The jth column of the first transition is the B-coordinate column of dⱼ. The next
transition rewrites that same vector in C. The resulting column agrees with the direct
transition for every j.
-/

theorem basisTransitionsCompose {I : Type} [Fintype I] (B C D : Basis I K V) :
    C.toMatrix B * B.toMatrix D = C.toMatrix D := by
  exact C.toMatrix_mul_toMatrix B D

/-!
Exercise 20.5. Prove that changing from C to B and back to C gives the identity matrix.

Hint. For the inverse identity, start and finish in the same basis.

Solution. The preceding composition rule reduces the product to P(C←C). Each cⱼ has its jth
coordinate equal to one and all other coordinates zero, giving the identity matrix.
-/

theorem basisTransitionsUndo
    (B C : Basis n K V) : C.toMatrix B * B.toMatrix C = 1 := by
  rw [basisTransitionsCompose, C.toMatrix_self]

/-!
Scope. Take T to be the identity. Its matrix in either basis is the identity, so the two change
matrices in the conjugation formula must cancel. This tests the directions of the two
conversions.

Reading note. The expression C.toMatrix B contains the columns of B expressed in C. By contrast
LinearMap.toMatrix B C T lists the images under T with source basis B and target basis C.
-/

/-!
### 21 · Products and paired measurements

[Theory](books/Operators.pdf#page=74) · [Practice](books/Operators.pdf#page=75) · [Lean proofs](books/Operators.pdf#page=76)

Two sensors report different linear measurements of the same signal. Which inputs remain
invisible once we observe both readings together?

Definition. The product W × U has coordinatewise vector operations. Linear maps f and g from V
define a paired map x ↦ (f(x),g(x)). Its two outputs can be recovered by coordinate projections.

Reading note. Both readings come from the same input. Even if each sensor is individually
surjective, the pair can be constrained to a proper subspace of the output product.

Lemma 21.1. The first and second projections of the paired map x ↦ (f(x),g(x)) recover f and g,
respectively.

Proof. Evaluate the paired map at x. Applying the first projection gives f(x), while applying
the second gives g(x). These pointwise identities hold for every x and therefore identify the
composites.
-/

theorem pairRecovery (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    (LinearMap.fst K W U).comp (f.prod g) = f ∧
    (LinearMap.snd K W U).comp (f.prod g) = g := by
  exact ⟨f.fst_prod g, f.snd_prod g⟩

/-!
Theorem 21.2. The kernel of the paired map (f,g) is the intersection of the individual kernels.

$`\ker(x\mapsto(f(x),g(x)))=\ker f\cap\ker g`

Proof. For any x, the pair (f(x),g(x)) vanishes exactly when f(x) and g(x) both vanish. This is
precisely membership of x in both kernels. Thus the two subspaces have identical members.

The zero vector in W × U is (0,0). Requiring both entries to vanish restricts the allowed inputs
to a common part of two kernels. An input seen by even one sensor cannot belong to this
intersection.
-/

theorem pairKernel (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g := by
  exact LinearMap.ker_prod f g

/-!
Example 21.3. Determine the real inputs (x,y) invisible to both measurements x+2y and 3x−y.

Calculation. The second equation forces y = 3x. Substituting into the first gives 7x = 0, so x
and y vanish. The zero input indeed produces two zero outputs.
-/

theorem pairSensorPlane
    (x y : ℝ) : (x+2*y = 0 ∧ 3*x-y = 0) ↔ x = 0 ∧ y = 0 := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

/-!
Exercise 21.4. For finite-dimensional V,W, prove dim(V × W) = dim V + dim W.

Hint. Use basis vectors placed separately in each factor.

Solution. Choose a basis in each factor. Embed the first as vectors (v,0) and the second as
(0,w). Together they span by adding the two components. Projecting any relation onto each factor
proves independence.
-/

theorem pairDimension [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V × W) = finrank K V + finrank K W := by
  exact Module.finrank_prod

/-!
Exercise 21.5. Suppose f is injective. Prove that the paired map (f,g) is injective for every
linear map g with the same domain.

Hint. Look at the first component alone.

Solution. Equality of the output pairs implies equality of their first components. These are
f(x) and f(y), so injectivity of f already forces x = y, regardless of g.
-/

theorem pairInjective
    (f : V →ₗ[K] W) (g : V →ₗ[K] U) (h : Function.Injective f) :
    Function.Injective (f.prod g) := by
  intro x y e
  exact h (congrArg Prod.fst e)

/-!
Scope. Neither component needs to be injective for the pair to be injective. The two coordinate
projections on the plane each lose one direction, but their kernels meet only at zero.

Reading note. The operation f.prod g pairs maps with the same domain. The lattice symbol ⊓ on
submodules denotes their intersection, whereas × builds pairs of elements.
-/

/-!
### 22 · Quotients and induced maps

[Theory](books/Operators.pdf#page=77) · [Practice](books/Operators.pdf#page=78) · [Lean proofs](books/Operators.pdf#page=79)

A device gives identical readings whenever two inputs differ by an invisible signal. How can we
describe its inputs using only information that affects the output?

Definition. The quotient V/S consists of cosets x+S. Write \[x\] for the class of x. Two classes
agree exactly when x−y belongs to S. The projection π sends x to \[x\].

Reading note. A formula on classes must give identical outputs for every representative of the
same class. Test the formula first on representatives of the zero class.

Lemma 22.1. For a subspace S of V, equality of the classes of x,y is equivalent to x−y belonging
to S.

Proof. Membership of x in y+S is equivalent to x−y lying in S. Whenever it holds, translating S
by x−y leaves S unchanged, so the two cosets coincide. Equal cosets give the membership
immediately.
-/

theorem quotientClassTest (S : Submodule K V) (x y : V) :
    S.mkQ x = S.mkQ y ↔ x-y ∈ S := by
  exact Submodule.Quotient.eq S

/-!
Theorem 22.2. For any linear map f, there exists an isomorphism V/ker f → im f taking each class
\[x\] to f(x).

$`V/\ker f\ \cong\ \operatorname{im} f,\qquad [x]\longmapsto f(x)`

Proof. A difference in the kernel leaves f unchanged, so the rule is well defined. It is linear
on representatives. Equality of images implies the difference lies in the kernel, proving
injectivity on classes. Every element of the range has a representative, proving surjectivity.

Injectivity becomes easier after dividing out the kernel. If two classes have the same image,
their representatives differ by a kernel vector. The equality that used to signal lost
information now says the classes already coincide.
-/

theorem quotientRangeModel (f : V →ₗ[K] W) :
    ∃ e : (V ⧸ LinearMap.ker f) ≃ₗ[K] LinearMap.range f,
      ∀ x, (e ((LinearMap.ker f).mkQ x) : W) = f x := by
  exact ⟨f.quotKerEquivRange, fun x => f.quotKerEquivRange_apply_mk x⟩

/-!
Example 22.3. Show that x and x+s give the same input class whenever s belongs to S.

Calculation. Subtract x from x+s. The difference is precisely s, hence lies in S. The class test
gives equality even if the two representatives are far apart.
-/

theorem quotientShift (S : Submodule K V) (x s : V) (h : s ∈ S) :
    S.mkQ (x+s) = S.mkQ x := by
  rw [quotientClassTest, add_sub_cancel_left]
  exact h

/-!
Exercise 22.4. Prove that dim(V/S) + dim S = dim V when V is finite-dimensional.

Hint. Extend a basis of S.

Solution. Extend a basis of S to one of V. Classes of the added vectors span the quotient. A
relation between these classes would put a combination of added vectors inside S, forcing its
coefficients to vanish by basis independence.
-/

theorem quotientDimension [FiniteDimensional K V] (S : Submodule K V) :
    finrank K (V ⧸ S) + finrank K S = finrank K V := by
  exact S.finrank_quotient_add_finrank

/-!
Exercise 22.5. If f vanishes on S, prove that exactly one linear map F from V/S satisfies F ∘ π
= f.

Hint. Evaluate at an arbitrary class after choosing a representative.

Solution. Define F(\[x\]) = f(x). If two representatives differ by s in S, their images differ
by f(s) = 0. Linearity follows on representatives. Every class is represented by some x, so the
equation fixes F everywhere.
-/

theorem quotientFactorUnique
    (S : Submodule K V) (f : V →ₗ[K] W) (h : S ≤ LinearMap.ker f) :
    ∃! F : (V ⧸ S) →ₗ[K] W, F.comp S.mkQ = f := by
  refine ⟨S.liftQ f h, S.liftQ_mkQ f h, ?_⟩
  intro G e
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := S.mkQ_surjective y
  exact LinearMap.congr_fun (e.trans (S.liftQ_mkQ f h).symm) x

/-!
Scope. Passing to the quotient by the kernel makes the induced map injective. Restricting its
target to the range makes it surjective. These are separate steps in constructing the
isomorphism.

Reading note. The symbol ⧸ denotes a quotient type. The map S.mkQ is its projection. The
expression LinearMap.range f can also serve as the subtype of outputs equipped with evidence of
membership.
-/

/-!
### 23 · Functionals and dual coordinates

[Theory](books/Operators.pdf#page=80) · [Practice](books/Operators.pdf#page=81) · [Lean proofs](books/Operators.pdf#page=82)

A vector can be examined by many linear measurements. How can a small list of such measurements
reconstruct every coordinate, and how do the measurements themselves form a space?

Definition. The algebraic dual V∗ consists of all linear maps V → K. For a finite basis B, its
dual basis consists of coordinate functionals bᵢ∗ satisfying bᵢ∗(bⱼ) = 1 when i = j and zero
otherwise.

Reading note. A chosen basis identifies vectors with coordinate lists. The dual basis depends on
that choice. Without additional structure there is no preferred identification of a vector with
a functional.

Lemma 23.1. For a finite basis B, the ith dual functional applied to bⱼ equals one if j = i and
zero otherwise.

Proof. The coordinate expansion of bⱼ has a single nonzero coefficient at j, equal to one. The
ith coordinate functional reads this coefficient when the indices agree and zero when they
differ.
-/

theorem dualKronecker (B : Basis n K V) (i j : n) :
    B.dualBasis i (B j) = if j = i then 1 else 0 := by
  exact B.dualBasis_apply_self i j

/-!
Theorem 23.2. The dual of a finite-dimensional vector space has the same dimension as the
original space.

$`\dim_K V^*=\dim_K V\qquad(\dim_K V<\infty)`

Proof. Evaluate a relation among the coordinate functionals on each basis vector. The lemma
isolates each coefficient, proving independence. For a functional ℓ, the combination with
coefficients ℓ(bᵢ) agrees with ℓ on each basis vector, proving spanning.

A functional is determined by its values on basis vectors because it acts linearly on their
expansions. Conversely an arbitrary list of scalar values prescribes exactly one functional.
This gives as many independent choices as there are basis vectors.
-/

theorem dualDimensionFinite [FiniteDimensional K V] :
    finrank K (Module.Dual K V) = finrank K V := by
  exact Subspace.dual_finrank_eq

/-!
Example 23.3. In the real basis (1,1),(2,−1), verify the coordinate formulas (x+2y)/3 and
(x−y)/3 on any combination with coefficients a,b.

Calculation. The combination is (a+2b,a−b). Insert these coordinates into the first formula to
obtain 3a/3 and into the second to obtain 3b/3. Thus both functionals recover the original
coefficients.
-/

theorem dualTiltedCoordinates (a b : ℝ) :
    (a+2*b+2*(a-b))/3 = a ∧ (a+2*b-(a-b))/3 = b := by
  constructor <;> ring

/-!
Exercise 23.4. Show that the ith coefficient of ℓ in the dual basis is ℓ(bᵢ).

Hint. Evaluate the first identity on each basis vector.

Solution. Expand ℓ as a combination of dual basis elements. Evaluate at bᵢ. All terms vanish
except the ith one, whose basis functional takes value one there. This leaves precisely the
desired coefficient.
-/

theorem dualExpansionCoefficient
    (B : Basis n K V) (l : Module.Dual K V) (i : n) :
    B.dualBasis.repr l i = l (B i) := by
  exact B.dualBasis_repr l i

/-!
Exercise 23.5. Given a linear map f from V to W and a functional ℓ on W, show that the
pulled-back functional takes x to ℓ(f(x)).

Hint. First evaluate the proposed pullback at a general input.

Solution. Pulling back a measurement means first transforming its input by f, then applying ℓ.
This composite is linear because both factors preserve sums and scalar multiples. Evaluating it
at x gives the formula.
-/

theorem dualPullEvaluation (f : V →ₗ[K] W) (l : Module.Dual K W) (x : V) :
    f.dualMap l x = l (f x) := by
  exact LinearMap.dualMap_apply f l x

/-!
Scope. The coordinate formulas divide by 3. Over a field of characteristic three the proposed
second basis vector (2,−1) equals twice (1,1), and the coefficients cease to be unique.

Reading note. The notation Module.Dual K V expands to a space of linear maps. The vector
B.dualBasis i is itself a function. Applying it to x extracts the ith coefficient in B.repr x.
-/

/-!
### 24 · Dual maps and annihilators

[Theory](books/Operators.pdf#page=83) · [Practice](books/Operators.pdf#page=84) · [Lean proofs](books/Operators.pdf#page=85)

Which measurements become identically zero after a linear transformation? In finite dimensions
these lost measurements explain why the dual map preserves rank while reversing the direction of
the original map.

Definition. For S inside W, the annihilator S⁰ is the collection of functionals on W vanishing
on S. The dual map f∨ sends ℓ to ℓ ∘ f. A functional in its kernel vanishes on the whole image
of f.

Reading note. Duality reverses the order of composition. For complex spaces the algebraic dual
uses ordinary transposition in dual bases. Conjugate transposition belongs to inner product
adjoints.

Lemma 24.1. The kernel of the dual map f∨ is the annihilator of the range of f.

Proof. A functional ℓ belongs to ker f∨ exactly when ℓ(f(x)) = 0 for every x. Since the values
f(x) are precisely the range elements, this condition means ℓ belongs to the annihilator of that
range.
-/

theorem dualKernelAnnihilator (f : V →ₗ[K] W) :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator := by
  exact f.ker_dualMap_eq_dualAnnihilator_range

/-!
Theorem 24.2. For a linear map between finite-dimensional spaces, the ranks of f and f∨ are
equal.

$`\ker f^{\vee}=(\operatorname{im} f)^0,\qquad \operatorname{rank} f^{\vee}=\operatorname{rank} f\quad(\dim V,\dim W<\infty)`

Proof. Extend a basis of im f to a basis of W. A functional annihilating the image has zero
coefficients on the original list and arbitrary coefficients on the extra list. The lemma and
rank–nullity for f∨ now give the result.

For finite-dimensional V and W let r be the rank of f and m the dimension of W. Vanishing on a
basis of its image imposes r independent coordinate conditions. The kernel of f∨ thus has
dimension m−r, leaving rank r.
-/

theorem dualRankFinite [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) :
    finrank K (LinearMap.range f.dualMap) =
      finrank K (LinearMap.range f) := by
  exact f.finrank_range_dualMap_eq_finrank_range

/-!
Example 24.3. Which real coefficients a,b make the functional ax+by vanish on every vector of
the form (2t,−3t)?

Calculation. Evaluating at t = 1 gives the necessary equation 2a−3b = 0. Conversely the value at
any t factors as (2a−3b)t, so that single equation suffices.
-/

theorem dualLineTest (a b : ℝ) :
    (∀ t : ℝ, a*(2*t)+b*(-3*t) = 0) ↔ 2*a = 3*b := by
  constructor
  · intro h
    linarith [h 1]
  · intro h t
    linear_combination t*h

/-!
Exercise 24.4. Prove that im f∨ equals the annihilator of ker f.

Hint. Use that arbitrary functionals on a subspace extend to the ambient space.

Solution. Every pullback vanishes on ker f. Conversely let ℓ vanish there. The rule f(x) ↦ ℓ(x)
is well defined because equal images differ in their inputs by a kernel vector. Extend this
functional from im f to W using a basis extension. Its pullback is ℓ.
-/

theorem dualImageAnnihilator (f : V →ₗ[K] W) :
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator := by
  exact f.range_dualMap_eq_dualAnnihilator_ker

/-!
Exercise 24.5. In finite bases B,C show that the matrix of f∨ in the corresponding dual bases is
the transpose of the matrix of f.

Hint. Compare transposed entries.

Solution. Entry (i,j) in the dual matrix is the ith dual coefficient of f∨(cⱼ∗), hence its value
on bᵢ. This is cⱼ∗(f(bᵢ)), exactly entry (j,i) in the original matrix.
-/

theorem dualMatrixTranspose
    (B : Basis n K V) (C : Basis m K W) (f : V →ₗ[K] W) :
    LinearMap.toMatrix C.dualBasis B.dualBasis f.dualMap =
      (LinearMap.toMatrix B C f)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr,
    LinearMap.dualMap_apply, Basis.dualBasis_apply,
    Matrix.transpose_apply, LinearMap.toMatrix_apply]

/-!
Scope. A functional vanishing on the kernel defines a functional on the image by sending f(x) to
its value at x. Extending it to all of W may require choices outside that image.

Reading note. The object dualAnnihilator is a submodule of the dual space. Using finrank on the
range spells out rank and keeps the source and target of each map visible.
-/

/-!
### Workshop 3 · What can equal ranks tell us?

[Workshop in print](books/Operators.pdf#page=250) · [Revision paper](books/Operators.pdf#page=86)

Prerequisites. Lessons 15, 16 and 19.

Exercise 3.6. Consider two linear measurements A and B on the same finite-dimensional input
space, with possibly different output spaces. Prove that their ranks agree exactly when their
nullities agree.

Hint. Write rank–nullity twice. Label the common quantity before cancelling.

Solution. Both sums, rank A plus nullity A and rank B plus nullity B, equal the dimension of the
input. If the ranks agree, cancel them in this equality to obtain equality of nullities. In the
other direction cancel the common nullity. The comparison never uses the dimension of either
output space.

Scope. Equal nullities need not identify the invisible vectors. The two coordinate projections
on the real plane have distinct kernels, the vertical and horizontal axes, both of dimension
one.
-/

theorem compareSensors [FiniteDimensional K V]
    (A : V →ₗ[K] W) (B : V →ₗ[K] U) :
    finrank K A.range = finrank K B.range ↔
      finrank K A.ker = finrank K B.ker := by
  have ha := rankAndNullity A
  have hb := rankAndNullity B
  omega

/-!
## 4. Polynomials

[Chapter 4 in print](books/Operators.pdf#page=87)

Powers of a map can satisfy a polynomial relation. Before substituting a map for a number, learn
how division isolates roots and how degree controls their number.

Prerequisites. Field arithmetic and finite sums.
-/

/-!
### 25 · Degree and evaluation

[Theory](books/Operators.pdf#page=88) · [Practice](books/Operators.pdf#page=89) · [Lean proofs](books/Operators.pdf#page=90)

Why does multiplying two polynomials add their degrees, while the degree of a sum can drop
sharply? The answer lies in the highest surviving coefficient.

Definition. A polynomial is a finite sequence of coefficients, extended by zeros. Write \[Xᵏ\]p
for the coefficient of Xᵏ. Its degree is the largest index with nonzero coefficient, with degree
−∞ for zero. The natural degree sets this exceptional value to 0. Evaluation substitutes a
scalar for the indeterminate X.

Reading note. The polynomial X^p−X over the field with p elements vanishes at every element.
Over finite fields, function values alone need not identify the coefficients.

Lemma 25.1. At each scalar a, evaluation carries a product of polynomials to the product of
their evaluations.

Proof. Expand p(a)q(a) as a double sum. Group terms with equal total exponent. The coefficient
of each power of a is the convolution defining the corresponding coefficient of pq.
-/

theorem polyEvaluateProduct (p q : Polynomial K) (a : K) :
    (p*q).eval a = p.eval a * q.eval a := by
  exact Polynomial.eval_mul

/-!
Theorem 25.2. The natural degree of the product of two nonzero polynomials over a field equals
the sum of their degrees.

$`\deg(pq)=\deg p+\deg q\qquad (p,q\ne 0)`

Proof. Above the sum of the degrees every convolution term has a zero factor. At the sum itself
only the product of the leading coefficients survives. This product is nonzero because the
coefficients belong to a field.

Write m and n for the two degrees. For a product term to reach exponent m+n, its exponents i and
j must satisfy i ≤ m, j ≤ n and i+j = m+n. Only i = m and j = n work.
-/

theorem polyHighestTerm (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).natDegree = p.natDegree + q.natDegree := by
  exact Polynomial.natDegree_mul hp hq

/-!
Example 25.3. Evaluate (X²+X)−X² at an arbitrary scalar a. What remains of the quadratic terms?

Calculation. Substitution gives a²+a−a². The two copies of a² cancel, leaving a. Even sums of
high-degree polynomials can represent a simple function.
-/

theorem polyCancelTop (a : K) :
    ((Polynomial.X^2 + Polynomial.X - Polynomial.X^2) :
      Polynomial K).eval a = a := by
  simp

/-!
Exercise 25.4. Bound the natural degree of p+q by the larger of the two natural degrees.

Hint. For the sum inspect high coefficients.

Solution. Beyond the larger degree both coefficient lists are zero. Adding their entries at
those indices therefore gives zero as well. If the entire sum cancels its natural degree is
zero.
-/

theorem polyAdditionBound (p q : Polynomial K) :
    (p+q).natDegree ≤ max p.natDegree q.natDegree := by
  exact Polynomial.natDegree_add_le p q

/-!
Exercise 25.5. For every polynomial p and natural number k, compute the natural degree of p^k.

Hint. For the power start from the constant polynomial 1 and multiply repeatedly.

Solution. The answer is k times the natural degree of p. For nonzero p apply the product rule k
times starting from 1. For zero p the zeroth power is 1 and every positive power is zero. Both
cases give natural degree zero as required.
-/

theorem polyPowerDegree (p : Polynomial K) (k : ℕ) :
    (p^k).natDegree = k * p.natDegree := by
  exact Polynomial.natDegree_pow p k

/-!
Scope. For a product, the leading coefficient is a product of two nonzero scalars. In a sum,
leading terms of equal degree can cancel completely. Taking q = −p shows why the sum gives only
an upper bound.

Reading note. The natural number natDegree takes value zero on the zero polynomial. The extended
value degree distinguishes zero from nonzero constants. The product theorem uses explicit
nonvanishing assumptions.
-/

/-!
### 26 · Division with remainder

[Theory](books/Operators.pdf#page=91) · [Practice](books/Operators.pdf#page=92) · [Lean proofs](books/Operators.pdf#page=93)

An arbitrary polynomial can have thousands of coefficients. Dividing by a low-degree polynomial
gives a short remainder that still retains useful information about evaluations at roots.

Definition. Given polynomials p and q with q nonzero, a quotient s and remainder r satisfy p =
qs+r and deg r < deg q. A monic divisor has leading coefficient 1.

Reading note. For a constant nonzero divisor the remainder must be zero. The convention deg 0 =
−∞ makes the required strict inequality valid even then.

Lemma 26.1. Dividing a polynomial p by a nonzero polynomial q gives a remainder of degree
strictly below that of q.

Proof. Cancel successive leading terms whenever the current degree is at least the degree of q.
Each cancellation strictly lowers the degree, so the procedure terminates at zero or at a
polynomial of smaller degree than q.
-/

theorem polyDivisionMeasure (p q : Polynomial K) (h : q ≠ 0) :
    (p % q).degree < q.degree := by
  exact Polynomial.degree_mod_lt p h

/-!
Theorem 26.2. For p and nonzero q over a field, there exist s and r with p = qs+r and deg r <
deg q.

$`p=q s+r,\qquad \deg r<\deg q\qquad(q\ne0)`

Proof. Start with s = 0 and r = p. Each time a multiple tq is removed from r, add t to s. The
sum qs+r is unchanged, and the lemma supplies the final degree bound.

Suppose the current dividend has leading term aX^m and the divisor begins with bX^n, where m ≥
n. Subtract (a/b)X^(m−n) times the divisor. Record the multiplier in the quotient and return to
the smaller dividend.
-/

theorem polyDivisionPair (p q : Polynomial K) (h : q ≠ 0) :
    ∃ s r : Polynomial K, p = q*s+r ∧ r.degree < q.degree := by
  exact ⟨p/q, p%q, (EuclideanDomain.div_add_mod p q).symm,
    polyDivisionMeasure p q h⟩

/-!
Example 26.3. Verify the division identity X³+1 = (X−1)(X²+X+1)+2 over any field.

Calculation. The leading cancellation leaves X²+1. Subtract X(X−1) to obtain X+1, then subtract
X−1 to leave 2. In characteristic two this last constant vanishes.
-/

theorem polyDivideCubic : (Polynomial.X : Polynomial K)^3+1 =
    (Polynomial.X-1)*(Polynomial.X^2+Polynomial.X+1)+2 := by
  ring

/-!
Exercise 26.4. If q is monic and p = r+qs with deg r < deg q, prove the computed monic quotient
and remainder equal s and r.

Hint. For uniqueness compare the difference of the remainders with a multiple of q.

Solution. Subtract the proposed decomposition from the computed one. A nonzero quotient
difference would make its product with q have degree at least deg q. The remainder difference
has smaller degree. Thus both differences vanish.
-/

theorem polyUniqueMonic (p q s r : Polynomial K) (hm : q.Monic)
    (h : r+q*s = p) (hr : r.degree < q.degree) :
    p.divByMonic q = s ∧ p.modByMonic q = r := by
  exact Polynomial.div_modByMonic_unique s r hm ⟨h, hr⟩

/-!
Exercise 26.5. Find the remainder on dividing p by the monic polynomial X−a.

Hint. For the linear divisor substitute a.

Solution. The remainder has degree below one, so it is constant, possibly zero. Substitution of
a kills the divisor and shows that this constant must be p(a).
-/

theorem polyRemainderAtPoint (p : Polynomial K) (a : K) :
    p.modByMonic (Polynomial.X - Polynomial.C a) =
      Polynomial.C (p.eval a) := by
  exact Polynomial.modByMonic_X_sub_C_eq_C_eval p a

/-!
Scope. The remainder for X³ + 1 divided by X − 1 is the constant 2. In characteristic two that
constant is zero, so the very same identity gives an exact factorization.

Reading note. The operations / and % use field division on polynomials. The related functions
divByMonic and modByMonic also work when coefficients form a ring and the divisor is monic.
-/

/-!
### 27 · Roots and multiplicities

[Theory](books/Operators.pdf#page=94) · [Practice](books/Operators.pdf#page=95) · [Lean proofs](books/Operators.pdf#page=96)

When do sample values determine an entire polynomial? A bound on the number of roots explains
why sufficiently many exact measurements certify a polynomial identity.

Definition. A root a satisfies p(a) = 0. For nonzero p its multiplicity is the largest exponent
k for which (X−a)^k divides p. Counting with multiplicity repeats a root k times.

Reading note. The zero polynomial vanishes everywhere. Exclude it from any argument that turns a
degree bound into a bound on the number of solutions.

Lemma 27.1. For a scalar a, the factor X−a divides p exactly when a is a root of p.

Proof. Division by X−a gives constant remainder p(a). A zero remainder gives divisibility
directly. Conversely if p is a multiple of X−a, substitution of a gives zero.
-/

theorem polyLinearFactor (p : Polynomial K) (a : K) :
    Polynomial.X - Polynomial.C a ∣ p ↔ p.IsRoot a := by
  exact Polynomial.dvd_iff_isRoot

/-!
Theorem 27.2. A nonzero polynomial over a field has at most its degree many roots counted with
multiplicity.

$`\sum_{p(a)=0}\operatorname{mult}_a(p)\le\deg p\qquad (p\ne0)`

Proof. Extract one linear factor per root occurrence. Factors belonging to different roots are
coprime, so the full product divides p. This product has degree equal to the number extracted,
and a divisor of a nonzero polynomial cannot have larger degree.

Removing one factor X−a lowers the degree by one. It leaves all factors X−b for b different from
a untouched because these linear factors are relatively prime. Thus the available degree pays
for every occurrence of every root.
-/

theorem polyRootBudget (p : Polynomial K) (hp : p ≠ 0) :
    (p.roots.card : WithBot ℕ) ≤ p.degree := by
  exact Polynomial.card_roots hp

/-!
Example 27.3. Over any field, determine all roots of (X−a)(X−b), allowing a = b.

Calculation. Evaluating at x gives (x−a)(x−b). A field has no zero divisors, so at least one
difference must vanish. Conversely either equality makes the product zero.
-/

theorem polyRootTwoFactors (x a b : K) :
    ((Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C b)).IsRoot x
      ↔ x = a ∨ x = b := by
  simp [Polynomial.IsRoot.def, sub_eq_zero]

/-!
Exercise 27.4. If pq is nonzero, show that the multiplicity at a in pq is the sum of the
multiplicities in p and q.

Hint. Count removable linear factors in both terms.

Solution. Remove all powers of X−a from each polynomial. The remaining factors take nonzero
values at a, so their product does too. Therefore precisely the sum of the removed exponents can
be extracted from pq.
-/

theorem polyOccurrenceSum (p q : Polynomial K) (a : K) (h : p*q ≠ 0) :
    (p*q).rootMultiplicity a =
      p.rootMultiplicity a + q.rootMultiplicity a := by
  exact Polynomial.rootMultiplicity_mul h

/-!
Exercise 27.5. Prove that two polynomials agreeing at infinitely many scalars are identical.

Hint. Study the roots of the difference.

Solution. Their difference has every point of agreement as a root. If nonzero it would have only
finitely many roots by the degree bound. Hence the difference vanishes as a polynomial.
-/

theorem polyInfiniteAgreement
    (p q : Polynomial K) (h : {x | p.eval x = q.eval x}.Infinite) :
    p = q := by
  exact Polynomial.eq_of_infinite_eval_eq p q h

/-!
Scope. When a = b, the condition x = a or x = b picks out just one value. The product still
contains two copies of X − a. Counting distinct solutions and counting root factors give
different totals.

Reading note. The type Multiset stores repetitions. The multiset p.roots contains a copy for
each occurrence of each root of nonzero p, and its card counts all copies.
-/

/-!
### Background · Why an extremum is attained

[Read the argument in print](books/Operators.pdf#page=258)

Starting point. We use completeness of the real numbers. Every increasing sequence bounded above
converges to its supremum. Indeed any smaller number fails to be an upper bound, so some term
and all later terms lie above it. A decreasing bounded sequence follows by changing signs.

Pass to a convergent subsequence. Enclose a bounded sequence of real coordinate tuples in a
closed box. Bisect each side and keep a subbox containing infinitely many terms. Repeat, each
time choosing a term with later index in the new box. In each coordinate the lower endpoints
increase and the upper endpoints decrease to the same value because their difference halves each
time. The chosen subsequence converges coordinate by coordinate to that tuple.

Closed sets and continuity. A set is closed if limits of its converging sequences stay in the
set. A continuous function preserves limits of convergent sequences. Sums, products and absolute
values have this property by the limit laws. Thus a closed disk in the plane and a unit sphere
in finitely many orthonormal coordinates contain all such limits.

The extremum argument. On a nonempty closed bounded set a continuous real function is bounded.
Otherwise we could choose points with absolute values of the function tending to infinity. A
converging subsequence of points would give converging values, a contradiction. Now choose
values within 1/n of the supremum for positive integers n. A converging subsequence gives a
point attaining it. Apply the same proof to the negative function for a minimum.

Where the book uses this. For a nonconstant complex polynomial choose a disk so large that
outside it the modulus exceeds the value at zero. Minimize on the disk. In the spectral theorem
identify a nonzero finite-dimensional real inner product space with real coordinates in an
orthonormal basis. The quadratic expression on the unit sphere is continuous because it is a
finite sum of products.
-/

/-!
### 28 · Factorization over the complex numbers

[Theory](books/Operators.pdf#page=97) · [Practice](books/Operators.pdf#page=98) · [Lean proofs](books/Operators.pdf#page=99)

What changes when the coefficient field grows from the reals to the complex numbers? A quadratic
with no real roots can split into linear factors.

Definition. A polynomial splits over a field if it is zero or is a constant times a product of
linear factors in that field. The fundamental theorem of algebra supplies a complex root for
every nonconstant complex polynomial.

Reading note. A factorization formula needs the leading coefficient unless the polynomial is
monic. A nonzero constant has an empty list of roots and an empty product of value one.

Lemma 28.1. Every complex polynomial of positive degree has at least one complex root.

Proof. The leading term dominates at infinity, so |p| attains a minimum on a sufficiently large
closed disk, hence globally. If p(z) there were nonzero, expand p(z+w)/p(z) as 1+cwᵏ plus higher
powers, with c nonzero. Choose a unit u with cuᵏ=−|c| by dividing the required angle by k. For
w=tu and small t>0, the tail has modulus at most Ctᵏ⁺¹. Thus the modulus is at most
1−|c|tᵏ+Ctᵏ⁺¹<1, a contradiction.
-/

theorem polyComplexRoot (p : Polynomial ℂ) (h : 0 < p.degree) :
    ∃ z, p.IsRoot z := by
  exact Complex.exists_root h

/-!
Theorem 28.2. Every complex polynomial equals its leading coefficient times the product of its
monic linear root factors, with repetitions.

$`p(X)=\operatorname{lc}(p)\prod_{a\in\operatorname{roots}(p)}(X-a),\qquad p\in\mathbb C[X]`

Proof. For positive degree find one root, divide out its monic linear factor and apply induction
to the quotient. The leading coefficient stays fixed. A constant is its own leading coefficient
and the empty product is one, also covering zero by convention.

For |z| large, divide p(z) by its leading term. All remaining ratios tend to zero. A continuous
function on a closed bounded disk attains its minimum. In the local expansion take C to be the
sum of absolute values of the higher coefficients and t at most one.
-/

theorem polyComplexSplitting (p : Polynomial ℂ) :
    p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  exact (IsAlgClosed.splits p).eq_prod_roots

/-!
Example 28.3. Multiply the complex conjugate root factors X−(u+iv) and X−(u−iv) at an arbitrary
complex input z, with u,v real.

Calculation. Regroup the two factors as (z−u)−iv and (z−u)+iv. The difference of squares gives
(z−u)²−i²v², which equals (z−u)²+v² and has real coefficients.
-/

theorem polyPairConjugates (z : ℂ) (u v : ℝ) :
    (z-(u+Complex.I*v))*(z-(u-Complex.I*v)) = (z-u)^2+v^2 := by
  linear_combination -(v:ℂ)^2 * Complex.I_sq

/-!
Exercise 28.4. Show that the size of the complex root multiset, taken empty for zero, equals the
natural degree.

Hint. Count the degrees of the extracted factors in the first problem.

Solution. For nonzero p take degrees in the factorization. The leading constant contributes zero
and each linear factor contributes one. The zero polynomial has natural degree zero and an empty
root multiset by convention.
-/

theorem polyComplexCount (p : Polynomial ℂ) : p.roots.card = p.natDegree := by
  exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

/-!
Exercise 28.5. Show that the polynomial X²+1 has no real root.

Hint. Use the nonnegativity of real squares.

Solution. At any real input x its square is nonnegative. Adding one makes the value at least
one, which excludes zero. The preceding example with u = 0 and v = 1 gives its complex
factorization.
-/

theorem polyRealObstruction
    (x : ℝ) : ¬ ((Polynomial.X^2+1 : Polynomial ℝ).IsRoot x) := by
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  exact ne_of_gt (by positivity)

/-!
Scope. The root list for the zero polynomial is empty by convention. Its leading coefficient is
zero, so multiplying by the empty product still recovers zero even though every complex number
is a root.

Reading note. The library result Complex.exists\_root handles the analytic existence step.
IsAlgClosed.splits packages the repeated algebraic extraction of factors over an algebraically
closed field.
-/

/-!
### Workshop 4 · Does a product create a new root?

[Workshop in print](books/Operators.pdf#page=251) · [Revision paper](books/Operators.pdf#page=100)

Prerequisites. Lessons 01, 25 and 27.

Exercise 4.6. An evaluation at a point a gives zero for the product of two polynomials p and q
over a field. Show that this test detects precisely the union of their root sets, including the
case of a zero polynomial.

Hint. Evaluate the product first. Only the resulting scalar equation needs cancellation.

Solution. By 25.1 the evaluation equals p(a)q(a). If p(a)=0 the desired alternative holds.
Otherwise multiplication by its inverse forces q(a)=0. Conversely either vanishing factor makes
the product zero. Nothing here requires a degree bound or a choice of a first root.

Scope. The test forgets multiplicities. At zero, X and its square both vanish, even though
division by X can be repeated twice only for the square.
-/

theorem productRootTest (p q : Polynomial K) (a : K) :
    (p*q).eval a = 0 ↔ p.eval a = 0 ∨ q.eval a = 0 := by
  rw [polyEvaluateProduct, mul_eq_zero]

/-!
## 5. Eigenvalues and invariant subspaces

[Chapter 5 in print](books/Operators.pdf#page=101)

A shear and a stretch can both preserve a line. Follow the action on that line, then ask what
the map does on the quotient by it. This leads to triangular matrices.

Prerequisites. Linear maps and quotients from 13–22, then the division and factorization results
of 25–28.
-/

/-!
### 29 · Invariant directions and eigenvectors

[Theory](books/Operators.pdf#page=102) · [Practice](books/Operators.pdf#page=103) · [Lean proofs](books/Operators.pdf#page=104)

An operator may mix most directions while acting by pure scaling on a few special lines. Can
several such directions hide a linear dependence?

Definition. A subspace U is invariant under T if T sends U into U. A nonzero v satisfying Tv =
λv is an eigenvector with eigenvalue λ. The entire solution space of this equation is the
eigenspace E(λ,T).

Reading note. Zero belongs to every eigenspace. The eigenvector definition excludes it, since
otherwise every scalar would qualify as an eigenvalue of every operator.

Lemma 29.1. The vectors of the eigenspace for λ are exactly the solutions of Tv = λv.

Proof. The eigenspace is defined by the kernel of T−λI. Expanding (T−λI)v gives Tv−λv, and this
difference is zero precisely when the two vectors agree.
-/

theorem eigMembership (T : End K V) (a : K) (v : V) :
    v ∈ T.eigenspace a ↔ T v = a • v := by
  exact Module.End.mem_eigenspace_iff

/-!
Theorem 29.2. Any family of eigenvectors of T indexed by pairwise distinct eigenvalues is
linearly independent.

$`Tv_i=\lambda_i v_i,\quad v_i\ne0,\quad\lambda_i\text{ distinct}\quad\Longrightarrow\quad (v_i)_i\text{ independent}`

Proof. If a finite nontrivial relation exists, choose one with the fewest nonzero coefficients.
It has at least two terms because eigenvectors are nonzero. Apply T−λI for one participating
eigenvalue. This produces a shorter nontrivial relation, a contradiction.

Applying T−λⱼI to a relation removes its jth term. Every surviving coefficient is multiplied by
λᵢ−λⱼ. Distinctness ensures these multipliers are nonzero, so this operation shortens a
nontrivial relation involving at least two vectors.
-/

theorem eigIndependent {ι : Type} (T : End K V) (a : ι → K)
    (ha : Function.Injective a) (v : ι → V)
    (hv : ∀ i, T.HasEigenvector (a i) (v i)) :
    LinearIndependent K v := by
  exact T.eigenvectors_linearIndependent' a ha v hv

/-!
Example 29.3. For the real shear (x,y) ↦ (x+3y,y), determine the entire eigenspace for
eigenvalue 1.

Calculation. The equation in the second coordinate holds automatically. In the first coordinate
subtract x from both sides to obtain 3y = 0. Thus the solution is exactly the horizontal axis,
including its zero vector.
-/

theorem eigShearDirection (x y : ℝ) : (x+3*y,y) = (x,y) ↔ y = 0 := by
  simp only [Prod.mk.injEq, and_true]
  constructor <;> intro h <;> linarith

/-!
Exercise 29.4. Show that the zero eigenspace of T equals its kernel, even when zero is not an
eigenvalue.

Hint. Rewrite the equation for membership in a kernel.

Solution. The equation for membership becomes Tv = 0v = 0, precisely the kernel condition. If T
is injective both subspaces consist solely of zero.
-/

theorem eigZeroKernel (T : End K V) : T.eigenspace 0 = LinearMap.ker T := by
  exact T.eigenspace_zero

/-!
Exercise 29.5. Given an eigenvector v for a, prove T^k v = a^k v for all natural numbers k.

Hint. Track scalar factors through iteration.

Solution. The zeroth power acts as the identity. If the formula holds at k, applying T gives
T(a^k v) = a^k Tv = a^k av, the formula at k+1.
-/

theorem eigPowerAction (T : End K V) (a : K) (v : V)
    (hv : T.HasEigenvector a v) (k : ℕ) :
    (T^k) v = a^k • v := by
  exact hv.pow_apply k

/-!
Scope. Independence of the family makes sense with infinitely many indices. Every proposed
relation involves only finitely many vectors, so it suffices to rule out a relation on each
finite subfamily.

Reading note. The predicate HasEigenvector combines membership in an eigenspace with
nonvanishing. The primed version of eigenvectors\_linearIndependent accepts any indexing type
and an injective list of eigenvalues.
-/

/-!
### 30 · Polynomials evaluated at operators

[Theory](books/Operators.pdf#page=105) · [Practice](books/Operators.pdf#page=106) · [Lean proofs](books/Operators.pdf#page=107)

A recurrence can involve several powers of the same operator. How much work does it take to
understand their sum on an eigenvector?

Definition. For p(X) = ∑ cⱼX^j define p(T) = ∑ cⱼT^j, with T⁰ the identity. Scalars act as
multiples of the identity. Multiplication in the endomorphism algebra means composition.

Reading note. The constant polynomial 1 produces the identity operator. Replacing that term by T
changes each value p(a) by a−1 and gives the wrong answer whenever a differs from 1.

Lemma 30.1. For any two scalar polynomials p and q, evaluating pq at T gives p(T)q(T).

Proof. Expand the product of the two operator sums. Scalar factors commute with T, and T^i T^j
equals T^(i+j). Grouping equal powers therefore produces the coefficient convolution for pq.
-/

theorem opEvalProduct (T : End K V) (p q : Polynomial K) :
    Polynomial.aeval T (p*q) =
      Polynomial.aeval T p * Polynomial.aeval T q := by
  exact map_mul _ p q

/-!
Theorem 30.2. If v is an eigenvector of T with eigenvalue a, then p(T)v = p(a)v for every scalar
polynomial p.

$`Tv=av,\quad v\ne0\quad\Longrightarrow\quad p(T)v=p(a)v`

Proof. For each j, applying T^j to v multiplies it by a^j. Multiply this equation by the
coefficient cⱼ and sum. Factoring out the common vector leaves exactly ∑ cⱼa^j as the scalar.

Imagine evaluating the expression on a single eigenline. Every occurrence of T on that line
becomes ordinary multiplication by a. Sums and compositions of such actions remain scalar
operations on the same line.
-/

theorem opEvalEigenline (T : End K V) (p : Polynomial K)
    (a : K) (v : V) (hv : T.HasEigenvector a v) :
    (Polynomial.aeval T p) v = p.eval a • v := by
  exact Module.End.aeval_apply_of_hasEigenvector hv

/-!
Example 30.3. Compute the action of the polynomial X²−1 evaluated at T on an arbitrary vector v.

Calculation. The square term means applying T twice and the constant term gives the identity.
Subtracting these two actions on v therefore gives T(Tv)−v.
-/

theorem opEvalShift (T : End K V) (v : V) :
    (Polynomial.aeval T (Polynomial.X^2-1 : Polynomial K)) v =
      T (T v) - v := by
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sq]
  rfl

/-!
Exercise 30.4. Show that p(T) and q(T) commute for arbitrary scalar polynomials p and q.

Hint. Use commutativity before evaluation.

Solution. Replace p(T)q(T) by (pq)(T). Ordinary polynomial multiplication commutes, so the
latter is (qp)(T). Evaluating the product again gives q(T)p(T).
-/

theorem opEvalCommute (T : End K V) (p q : Polynomial K) :
    Commute (Polynomial.aeval T p) (Polynomial.aeval T q) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, mul_comm p q]

/-!
Exercise 30.5. If p(T) = 0 and a is an eigenvalue of T, prove p(a) = 0.

Hint. Apply the zero operator to a nonzero eigenvector.

Solution. Choose a nonzero eigenvector v. Then 0 = p(T)v = p(a)v. A nonzero scalar could be
canceled, forcing v to be zero. Thus the scalar p(a) must vanish.
-/

theorem opEvalAnnihilatorRoot (T : End K V) (p : Polynomial K)
    (hp : Polynomial.aeval T p = 0) (a : K) (ha : T.HasEigenvalue a) :
    p.eval a = 0 := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have e := opEvalEigenline T p a v hv
  rw [hp, LinearMap.zero_apply] at e
  exact (smul_eq_zero.mp e.symm).resolve_right hv.2

/-!
Scope. An annihilating polynomial may have extra roots. For the identity on the real line, X(X − 1) vanishes at the operator, yet 0 is a root of this polynomial and is absent from the spectrum.

Reading note. Polynomial.aeval T is an algebra homomorphism accepting polynomials. Its target
may be noncommutative. The theorem map\_mul works because the input polynomials are evaluated at
the same operator.
-/

/-!
### 31 · Why complex eigenvalues exist

[Theory](books/Operators.pdf#page=108) · [Practice](books/Operators.pdf#page=109) · [Lean proofs](books/Operators.pdf#page=110)

A real rotation through a quarter turn has no real eigenline. What feature of the complex field
guarantees that a nonzero finite-dimensional complex space always has one for every operator?

Definition. An annihilating polynomial p for T satisfies p(T) = 0. Powers of a
finite-dimensional operator lie in a finite-dimensional space of operators, so a nontrivial
linear relation among them provides a nonzero annihilating polynomial.

Reading note. A nonzero space is essential. On the zero space every vector is zero, so a
purported eigenvector cannot satisfy the defining nonvanishing condition.

Lemma 31.1. Every operator on a finite-dimensional vector space over a field admits a monic
annihilating polynomial.

Proof. The powers I,T,T²,… belong to a finite-dimensional endomorphism space. A finite linear
dependence gives a nonzero polynomial evaluating to zero. Divide all coefficients by its nonzero
leading coefficient to make it monic.
-/

theorem opAnnihilatorExists [FiniteDimensional K V] (T : End K V) :
    IsIntegral K T := by
  exact LinearMap.isIntegral T

/-!
Theorem 31.2. Every operator on a nonzero finite-dimensional complex vector space has a complex
eigenvalue.

$`0<\dim_{\mathbb C} V<\infty\quad\Longrightarrow\quad\exists\lambda\in\mathbb C,\ E(\lambda,T)\ne\{0\}`

Proof. Choose a monic annihilator. Its degree is positive because the identity is nonzero.
Factor it over the complex numbers. The product of the resulting operators T−λI is zero, so one
factor has a nonzero kernel. A nonzero kernel vector is an eigenvector.

Over the complex numbers a nonzero annihilator factors into linear factors and a scalar. If T−λI
were injective for every root, their composition would also be injective. The zero operator
cannot be injective on a nonzero space.
-/

theorem opEigenvalueExists {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : End ℂ E) :
    ∃ a : ℂ, T.HasEigenvalue a := by
  exact T.exists_eigenvalue

/-!
Example 31.3. For any real a, show that the equation (−y,x) = a(x,y) forces x = y = 0.

Calculation. The second equation gives x = ay. Substitution in the first gives (1+a²)y = 0.
Since the scalar is positive, y = 0 and then x = 0.
-/

theorem opRealQuarterTurn (a x y : ℝ) (h : (-y,x) = (a*x,a*y)) :
    x = 0 ∧ y = 0 := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have e : (1+a^2)*y = 0 := by linear_combination -h₁ - a*h₂
  have hy := (mul_eq_zero.mp e).resolve_left (by positivity)
  exact ⟨by rw [h₂, hy, mul_zero], hy⟩

/-!
Exercise 31.4. Prove that a finite-dimensional operator has only finitely many eigenvalues over
its field.

Hint. For finiteness bound the roots of one annihilator.

Solution. Take a monic annihilator over that field. Every eigenvalue is a root, while the
polynomial is nonzero and has only finitely many roots. No splitting assumption is needed.
-/

theorem opSpectrumFinite [FiniteDimensional K V] (T : End K V) :
    Set.Finite {μ | T.HasEigenvalue μ} := by
  exact T.finite_hasEigenvalue

/-!
Exercise 31.5. Prove that if a is an eigenvalue of T then a^k is an eigenvalue of T^k for every
natural k.

Hint. For the last problem look at what iteration does to an eigenvector.

Solution. Choose a nonzero eigenvector for a. The power equation from Lesson 29 shows that the
same vector satisfies the eigenvector equation for T^k with scalar a^k, including k = 0.
-/

theorem opPowerEigenvalue
    (T : End K V) (a : K) (ha : T.HasEigenvalue a) (k : ℕ) :
    (T^k).HasEigenvalue (a^k) := by
  exact ha.pow k

/-!
Scope. A product of injective maps is injective. On a nonzero space the zero map fails this
test, so factoring a monic annihilator into linear terms forces at least one factor to have a
nontrivial kernel.

Reading note. Nontrivial V expresses that V contains distinct elements, equivalent here to a
nonzero vector. IsIntegral K T asserts existence of a monic polynomial over K annihilating T.
-/

/-!
### 32 · The minimal polynomial

[Theory](books/Operators.pdf#page=111) · [Practice](books/Operators.pdf#page=112) · [Lean proofs](books/Operators.pdf#page=113)

Many polynomials can annihilate the same operator. Can a single polynomial describe all
annihilators and identify every eigenvalue at once?

Definition. For finite-dimensional V the minimal polynomial m of T is the monic annihilator of
least degree. If two monic candidates have that degree, their difference has smaller degree and
annihilates T, forcing the difference to vanish.

Reading note. The minimal polynomial can have repeated roots. Their exponents encode information
beyond the list of eigenvalues, so deleting repetitions may destroy the annihilator property.

Lemma 32.1. The minimal polynomial of a finite-dimensional operator vanishes when evaluated at
that operator.

Proof. Existence of a monic annihilator follows from finite dimensionality. Choose one
minimizing the natural number degree. Membership in this collection gives the annihilation
identity for the chosen minimal polynomial.
-/

theorem opMinimalVanishes [FiniteDimensional K V] (T : End K V) :
    Polynomial.aeval T (minpoly K T) = 0 := by
  exact minpoly.aeval K T

/-!
Theorem 32.2. For a finite-dimensional operator T, a scalar a is an eigenvalue exactly when it
is a root of the minimal polynomial.

$`T\text{ has eigenvalue }a\quad\Longleftrightarrow\quad m_T(a)=0`

Proof. Every eigenvalue is a root by applying m(T) to an eigenvector. Conversely factor m =
(X−a)q. Minimality gives q(T) ≠ 0, so its image contains a nonzero vector. The equation
(T−aI)q(T) = 0 makes this vector an eigenvector.

Suppose m = (X−a)q. If q(T) vanished then normalizing q would produce a monic annihilator of
smaller degree. Pick w with q(T)w nonzero. This vector lies in the kernel of T−aI since m(T)w is
zero.
-/

theorem opMinimalRoots [FiniteDimensional K V] (T : End K V) (a : K) :
    T.HasEigenvalue a ↔ (minpoly K T).IsRoot a := by
  exact Module.End.hasEigenvalue_iff_isRoot

/-!
Example 32.3. Compute the minimal polynomial of the identity on a nonzero vector space over K.

Calculation. The polynomial X−1 annihilates the identity. A monic polynomial of smaller degree
would be the constant 1, whose evaluation is the nonzero identity. Thus X−1 is minimal.
-/

theorem opMinimalIdentity [Nontrivial V] :
    minpoly K (1 : End K V) = Polynomial.X - 1 := by
  exact minpoly.one K (End K V)

/-!
Exercise 32.4. For finite-dimensional V prove that m divides p exactly when p(T) = 0, where m is
the minimal polynomial of T.

Hint. Divide by the least-degree monic annihilator.

Solution. Every multiple of m evaluates to zero. Conversely divide p by m. The remainder also
annihilates T, and any nonzero remainder could be normalized to contradict minimality. Thus
division is exact.
-/

theorem opMinimalDivides
    [FiniteDimensional K V] (T : End K V) (p : Polynomial K) :
    minpoly K T ∣ p ↔ Polynomial.aeval T p = 0 := by
  exact minpoly.dvd_iff

/-!
Exercise 32.5. Given a nonzero polynomial p annihilating a finite-dimensional operator T,
compare the degrees of m and p.

Hint. Compare the degrees of a divisor and a multiple.

Solution. By the preceding exercise p = mq for a polynomial q. Both factors are nonzero because
p is nonzero. Adding degrees yields deg p = deg m + deg q ≥ deg m.
-/

theorem opMinimalDegreeBound [FiniteDimensional K V] (T : End K V)
    (p : Polynomial K) (hn : p ≠ 0) (hz : Polynomial.aeval T p = 0) :
    (minpoly K T).degree ≤ p.degree := by
  exact minpoly.degree_le_of_ne_zero K T hn hz

/-!
Scope. On the zero space even the constant polynomial 1 annihilates the identity, since every
vector is zero. This explains the nonzero space assumption when computing the minimal polynomial
X − 1.

Reading note. The expression minpoly K T depends on the scalar field. The library provides its
annihilation identity directly, while the minimal-degree argument uses finite dimensionality to
ensure a monic annihilator exists.
-/

/-!
### Background · Determinants before diagonalization

[Read the argument in print](books/Operators.pdf#page=259)

One column in each row. A permutation of the columns chooses one distinct column in each row.
Multiply the chosen entries and attach a plus sign for an even number of inversions and a minus
sign for an odd number. An inversion is an earlier row choosing a later column than a subsequent
row. The determinant is the sum of these signed products. In size two this gives ad−bc for rows
(a,b) and (c,d).

What makes the sum alternating?. Each product uses any fixed row once, so the rule is linear in
that row. An adjacent swap reverses the relative order of just the swapped entries. An arbitrary
swap is an odd sequence of adjacent swaps. When two rows coincide, pair each choice with the one
swapping their columns. The products agree and the signs cancel, even in characteristic two.
Only the identity contributes at the identity matrix.

Triangular matrices. If every chosen column is at least its row index, equality of the sums of
column and row indices forces equality everywhere. All other permutations select a position
below the diagonal and give zero for an upper triangular matrix. Hence its determinant is the
product along the diagonal. Applying this argument to XI−A gives the characteristic polynomial
in triangular coordinates.

Cofactors and the adjugate. Group the signed products by the chosen column j of row i. Removing
that row and column leaves a smaller determinant with sign (−1) raised to i+j. This signed minor
is the cofactor. Put the cofactors in transposed order to obtain the adjugate. A diagonal entry
of A times its adjugate is precisely the row expansion. An off-diagonal entry expands a
determinant with a repeated row and is zero.

Why the characteristic polynomial kills A. Write the adjugate of XI−A as a sum of terms XᵏBₖ. In
the identity (XI−A)adj(XI−A)=χ(X)I, replace each XʲC by AʲC and add. The terms from Bₖ become
Aᵏ⁺¹Bₖ and −AᵏABₖ, which cancel. The right side becomes χ(A), hence zero. This argument places
powers on the left throughout.
-/

/-!
### 33 · Upper triangular matrices and flags

[Theory](books/Operators.pdf#page=114) · [Practice](books/Operators.pdf#page=115) · [Lean proofs](books/Operators.pdf#page=116)

An eigenbasis may be unavailable. A basis whose first j vectors span an invariant subspace for
each j still organizes an operator into a useful triangular shape.

Definition. An upper triangular matrix has entries Aᵢⱼ = 0 for i > j. Equivalently, column j
uses only the first j coordinate directions. A nested chain of subspaces is called a flag.

Reading note. Read each column as an image. If the vector with index j can introduce components
with larger indices, the displayed order fails the upper triangular test.

Lemma 33.1. The sum of two upper triangular matrices of the same size is upper triangular.

Proof. At any position strictly below the diagonal both entries vanish. Since matrix addition is
entrywise, the sum also vanishes there. No condition is imposed on the diagonal entries.
-/

theorem triSumStable {I : Type} [LinearOrder I] (A B : Matrix I I K)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) :
    (A+B).BlockTriangular id := by
  exact hA.add hB

/-!
Theorem 33.2. The product of two upper triangular matrices on the same finite ordered index set
is upper triangular.

$`A,B\text{ upper triangular}\quad\Longrightarrow\quad AB\text{ upper triangular}`

Proof. For i > j consider a summand AᵢₖBₖⱼ. Either k < i so the first factor vanishes, or k ≥ i > j so the second vanishes. Every term in the entry sum is therefore zero.

Each of the first j basis vectors is sent by B into the span of those vectors. Applying A
preserves that same span. In the last two exercises we construct one larger invariant span
directly, without first choosing coordinates.
-/

theorem triProductStable {I : Type} [Fintype I] [LinearOrder I]
    (A B : Matrix I I K)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) :
    (A*B).BlockTriangular id := by
  exact hA.mul hB

/-!
Example 33.3. Compose the upper triangular shears (x,y) ↦ (x+by,y) and then (x,y) ↦ (x+ay,y).
Identify the resulting parameter.

Calculation. The intermediate second coordinate is still y, so the two horizontal increments are
by and ay. Adding them gives (a+b)y. The second coordinate remains unchanged throughout.
-/

theorem triShearsAdd (a b x y : K) :
    (x+b*y+a*y,y) = (x+(a+b)*y,y) := by
  congr 1
  ring

/-!
Exercise 33.4. If x lies outside S, prove that adjoining its line produces a strictly larger
subspace.

Hint. For strict growth locate x in the larger span.

Solution. The sum S + span\{x\} contains S. It also contains x since the second summand does.
Equality with S would therefore contradict the choice of x.
-/

theorem triSpanGrowth (S : Submodule K V) (x : V) (hx : x ∉ S) :
    S < S ⊔ Submodule.span K {x} := by
  refine lt_of_le_not_ge le_sup_left (fun h => hx ?_)
  exact (sup_le_iff.mp h).2 (Submodule.subset_span (Set.mem_singleton x))

/-!
Exercise 33.5. Suppose S is T-invariant and Tx−ax belongs to S. Show that S + span\{x\} is
invariant.

Hint. For invariance show where T sends each of the two generating subspaces.

Solution. Every element of the enlarged subspace is s+cx. Applying T gives Ts+c(Tx−ax)+cax. The
first two terms lie in S and the last lies in the added line.
-/

theorem triSpanInvariant (T : End K V) (S : Submodule K V)
    (h : S ≤ S.comap T) (x : V) (a : K) (hx : T x - a • x ∈ S) :
    S ⊔ Submodule.span K {x} ≤ (S ⊔ Submodule.span K {x}).comap T := by
  refine sup_le ?_ ?_
  · intro y hy
    exact Submodule.mem_sup_left (h hy)
  rw [Submodule.span_singleton_le_iff_mem]
  change T x ∈ S ⊔ Submodule.span K {x}
  exact Submodule.mem_sup.mpr ⟨_, hx, a • x,
    Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, sub_add_cancel _ _⟩

/-!
Scope. The flag can grow even when a new vector fails to be an eigenvector. The relation Tx − ax
in S gives Tx in the enlarged span, and invariance of S handles the other generators.

Reading note. BlockTriangular permits ordered groups of indices. Using id gives each index its
own label. The condition S ≤ S.comap T means that T maps S into itself.
-/

/-!
### 34 · Constructing a triangular basis

[Theory](books/Operators.pdf#page=117) · [Practice](books/Operators.pdf#page=118) · [Lean proofs](books/Operators.pdf#page=119)

Over an algebraically closed field, how can we continue when the known eigenvectors span only a
proper subspace? For finite-dimensional V, an eigenvector in a quotient supplies the next
direction.

Definition. A complete invariant flag starts at zero and grows to V by adjoining one vector x at
a time. At each step Tx equals a multiple of x plus a vector from the preceding span. Those
successive choices form a triangular basis.

Reading note. For Exercises 34.4–5 use the signed permutation sum for a determinant. Each
product picks one entry per row and per column. See Lesson 69 for the full rule.

Lemma 34.1. For T on a finite-dimensional space over an algebraically closed field and proper
invariant S, some x outside S satisfies Tx−ax ∈ S for some a.

Proof. The induced map on the nonzero quotient V/S has an eigenvector by the argument of Lesson
31, valid over any algebraically closed field. Choose x representing its nonzero class. The
quotient eigenvector equation means exactly that Tx−ax lies in S.
-/

theorem triNextVector [IsAlgClosed K] [FiniteDimensional K V]
    (T : End K V) (S : Submodule K V) (h : S ≤ S.comap T) (hs : S ≠ ⊤) :
    ∃ (x : V) (a : K), x ∉ S ∧ T x - a • x ∈ S := by
  let : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hs
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (S.mapQ S T h)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  obtain ⟨x,rfl⟩ := S.mkQ_surjective v
  refine ⟨x,a,?_,?_⟩
  · exact fun hx => hv.2 ((Submodule.Quotient.mk_eq_zero S).mpr hx)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (T x - a • x) = 0
  rw [map_sub, map_smul, sub_eq_zero]
  exact hv.apply_eq_smul

/-!
Theorem 34.2. Every operator in finite dimension over an algebraically closed field admits a
complete invariant flag, equivalently a triangular basis.

$`\{0\}=S_0\subsetneq S_1\subsetneq\cdots\subsetneq S_n=V,\quad TS_j\subseteq S_j,\quad \dim S_j=j`

Proof. Start with the zero span. The lemma gives a vector outside each proper invariant span.
Exercises 33.4–5 show that adjoining it preserves invariance and gives strict growth. The list
stays independent, so dimension forces termination at V. For each new vector its image is a
scalar multiple of itself plus earlier terms. This is precisely an upper triangular matrix in
the chosen order.

Let xⱼ be the jth vector chosen. Column j uses only the first j directions, because its
remainder belongs to the previous span. The entries below row j are exactly the missing
coordinates.
-/

theorem triFullFlag [IsAlgClosed K] [FiniteDimensional K V] (T : End K V) :
    Relation.ReflTransGen (fun S U : Submodule K V =>
      ∃ (x : V) (a : K), x ∉ S ∧ T x - a • x ∈ S ∧
        U = S ⊔ Submodule.span K {x}) ⊥ ⊤ := by
  let R (S U : Submodule K V) := ∃ (x : V) (a : K),
    x ∉ S ∧ T x - a • x ∈ S ∧ U = S ⊔ Submodule.span K {x}
  suffices ∀ S : Submodule K V, S ≤ S.comap T →
      Relation.ReflTransGen R S ⊤ from this ⊥ bot_le
  intro S
  refine wellFounded_gt.induction (C := fun U : Submodule K V =>
    U ≤ U.comap T → Relation.ReflTransGen R U ⊤) S ?_
  intro U ih hu
  by_cases e : U = ⊤
  · subst U
    exact .refl
  obtain ⟨x,a,hx,he⟩ := triNextVector T U hu e
  have hs := triSpanInvariant T U hu x a he
  have htail := ih _ (triSpanGrowth U x hx) hs
  exact Relation.ReflTransGen.head (r := R) ⟨x,a,hx,he,rfl⟩ htail

/-!
Example 34.3. For the real shear T(x,y) = (x+3y,y), compute T(0,1)−(0,1) in the standard basis.

Calculation. The second basis vector goes to (3,1). Subtracting the vector itself gives (3,0), a
multiple of the first basis vector. This is precisely the error permitted in the second step of
the flag.
-/

theorem triSecondColumn : ((0+3*(1:ℝ), (1:ℝ)) - (0,1)) = (3,0) := by
  ext <;> norm_num

/-!
Exercise 34.4. Prove that the determinant of an upper triangular matrix is the product of its
diagonal entries.

Hint. For the determinant inspect the permissible permutations.

Solution. In the permutation expansion, a nonzero term must choose in each row i a column at
least i. A permutation with this property fixes the largest index and then each remaining index
in descending order. Only the identity term can contribute.
-/

theorem triDiagonalProduct [LinearOrder n] (A : Matrix n n K)
    (h : A.BlockTriangular id) : A.det = ∏ i, A i i := by
  exact Matrix.det_of_isUpperTriangular h

/-!
Exercise 34.5. For upper triangular A, factor the characteristic polynomial det(XI−A) using its
diagonal entries.

Hint. For the polynomial apply the same triangular calculation to the matrix XI−A.

Solution. The matrix XI−A remains upper triangular over the polynomial ring. Multiplying its
diagonal entries gives the factors X−Aᵢᵢ, including repetitions, by the same permutation
argument as above.
-/

theorem triPolynomialProduct [LinearOrder n] (A : Matrix n n K)
    (h : A.BlockTriangular id) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (A i i)) := by
  exact Matrix.charpoly_of_isUpperTriangular A h

/-!
Scope. Each link adds one vector outside the current span. Reading these vectors in order gives
an independent list whose final span is the whole space. The triangular basis is recovered from
this chain.

Reading note. Relation.ReflTransGen records a finite chain, allowing zero steps for a
zero-dimensional space. Each link stores a new vector and a scalar, so the chain encodes a
triangular basis.
-/

/-!
### 35 · Diagonalization and eigenbases

[Theory](books/Operators.pdf#page=120) · [Practice](books/Operators.pdf#page=121) · [Lean proofs](books/Operators.pdf#page=122)

A triangular matrix still mixes some coordinates. When does a basis make an operator act on each
coordinate independently, and why is this useful for computing high powers?

Definition. A diagonal matrix D has entries dᵢ on its diagonal and zero elsewhere. An operator
is diagonalizable if it has such a matrix in some basis. That basis must consist of
eigenvectors.

Reading note. An eigenvalue may appear more than once in a diagonal matrix. What matters for
diagonalization is that eigenvectors together form a basis, with no requirement that the listed
eigenvalues be distinct.

Lemma 35.1. Applying a diagonal matrix with diagonal d to a column x gives ith entry dᵢxᵢ.

Proof. The ith row contributes a sum of products with coordinates of x. All terms except
possibly the ith vanish, so the sum reduces to multiplication by dᵢ.
-/

theorem diagCoordinateAction (d x : n → K) (i : n) :
    (Matrix.diagonal d *ᵥ x) i = d i * x i := by
  exact Matrix.mulVec_diagonal d x i

/-!
Theorem 35.2. For a finite basis B, the matrix of T is diagonal with entries dⱼ exactly when
T(bⱼ) = dⱼbⱼ for each j.

$`[T]_B=\operatorname{diag}(d_i)\quad\Longleftrightarrow\quad T b_i=d_i b_i\quad\text{for all }i`

Proof. Column j of the matrix is the coordinate list of T(bⱼ). In the proposed diagonal matrix
that list has dⱼ in position j and zero elsewhere. Uniqueness of coordinates proves both
directions, including a zero column.

If dⱼ is zero then column j is zero and bⱼ is a nonzero kernel vector. No special treatment is
required for this eigenvalue. The column still records T(bⱼ) exactly as the basis expansion
prescribes.
-/

theorem diagBasisCriterion (T : End K V) (B : Basis n K V) (d : n → K) :
    LinearMap.toMatrix B B T = diagonal d ↔ ∀ j, T (B j) = d j • B j := by
  constructor
  · intro h j
    apply B.repr.injective
    ext i
    rw [← LinearMap.toMatrix_apply B B T i j, h, diagonal_apply]
    by_cases e : i = j
    · simp [e]
    · simp [e]
  · intro h
    ext i j
    rw [LinearMap.toMatrix_apply, h j, diagonal_apply]
    by_cases e : i = j
    · simp [e]
    · simp [e]

/-!
Example 35.3. Show that the real map T(x,y) = (2x+y,x+2y) scales equal coordinates by 3 and
opposite coordinates by 1.

Calculation. Insert (t,t) to get (3t,3t), then insert (t,−t) to get (t,−t). Thus the sum and
difference directions evolve without mixing, despite the cross terms in the original
coordinates.
-/

theorem diagSumDifference (t : ℝ) : (2*t+t,t+2*t) = (3*t,3*t) ∧
    (2*t+(-t),t+2*(-t)) = (t,-t) := by
  simp only [Prod.mk.injEq]
  constructor <;> constructor <;> ring

/-!
Exercise 35.4. Compute the kth power of a diagonal matrix for every natural k.

Hint. For powers multiply diagonals repeatedly.

Solution. The answer is diagonal with entries dᵢ^k. For k = 0 the identity has all diagonal
entries equal to one. Multiplying by the original matrix once more multiplies each diagonal
entry by dᵢ and leaves all off-diagonal entries zero.
-/

theorem diagPowerRule (d : n → K) (k : ℕ) :
    (diagonal d)^k = diagonal (fun i => (d i)^k) := by
  exact Matrix.diagonal_pow d k

/-!
Exercise 35.5. If A commutes with diagonal D, show Aᵢⱼ = 0 whenever the ith and jth diagonal
values differ.

Hint. For the commutation test compare one entry of AD with the same entry of DA.

Solution. The ij entries of AD and DA are respectively Aᵢⱼdⱼ and dᵢAᵢⱼ. Their equality gives
(dᵢ−dⱼ)Aᵢⱼ = 0. The first factor is nonzero, forcing the second to vanish.
-/

theorem diagCommuteEntry (A : Matrix n n K) (d : n → K)
    (h : Commute A (diagonal d)) (i j : n) (hne : d i ≠ d j) :
    A i j = 0 := by
  have e := congrArg (fun M : Matrix n n K => M i j) h.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have z : (d i - d j) * A i j = 0 := by linear_combination -e
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne)

/-!
Scope. The commutation condition forces an entry to vanish only across distinct diagonal values.
If D is the identity, every matrix commutes with D, even a matrix with all entries equal to one.

Reading note. The representation B.repr is an injective map to finitely supported coordinates.
Applying its injectivity turns an equality of vectors into equalities of scalar coordinates.
-/

/-!
### 36 · Locating eigenvalues by row sums

[Theory](books/Operators.pdf#page=123) · [Practice](books/Operators.pdf#page=124) · [Lean proofs](books/Operators.pdf#page=125)

Computing an exact eigenvalue can be difficult. Can we enclose every eigenvalue in regions found
by scanning the entries, even if the matrix fails to diagonalize?

Definition. The ith Gershgorin disk of a complex matrix has center Aᵢᵢ and radius rᵢ equal to
the sum of absolute values of its off-diagonal row entries. Strict row diagonal dominance means
rᵢ < |Aᵢᵢ| for all i.

Reading note. An eigenvalue lies in at least one disk. An individual disk may contain no
eigenvalues, so overlapping disks do not automatically assign one eigenvalue per row.

Lemma 36.1. If a complex coordinate u is nonzero and |(z−c)u| ≤ r|u|, then |z−c| ≤ r.

Proof. Multiplicativity of the absolute value rewrites the left side as |z−c||u|. The common
positive factor |u| can be divided out without reversing the inequality.
-/

theorem gershCancel (z c u : ℂ) (r : ℝ) (hu : u ≠ 0)
    (h : ‖(z-c)*u‖ ≤ r*‖u‖) : ‖z-c‖ ≤ r := by
  rw [norm_mul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)

/-!
Theorem 36.2. Every eigenvalue of a finite square complex matrix belongs to one of its closed
Gershgorin disks.

$`A v=\lambda v,\quad v\ne0\quad\Longrightarrow\quad\exists i,\quad |\lambda-A_{ii}|\le\sum_{j\ne i}|A_{ij}|`

Proof. Take a nonzero eigenvector and choose a largest coordinate in absolute value. In that row
move the diagonal term across the equation. The triangle inequality bounds |(λ−Aᵢᵢ)vᵢ| by
rᵢ|vᵢ|. Apply the lemma to obtain the desired disk.

Select i so |vᵢ| is maximal. This number is positive since v is nonzero. After moving the
diagonal term to the left in row i, each term on the right is bounded by |Aᵢⱼ| times the same
number |vᵢ|.
-/

theorem gershDisks (A : Matrix n n ℂ) (z : ℂ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) z) :
    ∃ i, z ∈ Metric.closedBall (A i i)
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  exact eigenvalue_mem_ball h

/-!
Example 36.3. For a real candidate x satisfying |x−2| ≤ 1 or |x−8| ≤ 2, compute the two possible
closed intervals.

Calculation. The first inequality is equivalent to −1 ≤ x−2 ≤ 1. Adding 2 gives the interval
\[1,3\]. Adding 8 to the bounds in the second inequality gives \[6,10\].
-/

theorem gershRealIntervals (x : ℝ) : (|x-2| ≤ 1 ∨ |x-8| ≤ 2) ↔
    (1 ≤ x ∧ x ≤ 3) ∨ (6 ≤ x ∧ x ≤ 10) := by
  rw [abs_le, abs_le]
  apply or_congr <;> constructor <;> rintro ⟨h,k⟩ <;>
    constructor <;> linarith

/-!
Exercise 36.4. Prove that a strictly row diagonally dominant complex matrix has nonzero
determinant.

Hint. For strict row dominance rule out zero from every disk.

Solution. Strict dominance places zero outside every disk. Hence zero cannot be an eigenvalue. A
singular square matrix would have a nonzero kernel vector and therefore eigenvalue zero. The
determinant criterion for singularity now gives the claim.
-/

theorem gershRowInvertible (A : Matrix n n ℂ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) :
    A.det ≠ 0 := by
  exact det_ne_zero_of_sum_row_lt_diag h

/-!
Exercise 36.5. Prove that strict column diagonal dominance also forces the determinant of a
complex matrix to be nonzero.

Hint. For column dominance apply the row criterion to the transpose.

Solution. Each column of A becomes a row of its transpose, with the same diagonal entry. Apply
the row result to the transpose and use invariance of the determinant under transposition.
-/

theorem gershColumnInvertible (A : Matrix n n ℂ)
    (h : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ < ‖A j j‖) :
    A.det ≠ 0 := by
  exact det_ne_zero_of_sum_col_lt_diag h

/-!
Scope. Strict dominance excludes zero from every closed disk. Equality would let zero lie on the
boundary. The two-by-two matrix whose entries are all 1 has equal row bounds and determinant
zero.

Reading note. The type Metric.closedBall includes boundary points. The expression
Finset.univ.erase k removes precisely the diagonal index from the finite sum of absolute values
in row k.
-/

/-!
### 37 · Commutation and invariant subspaces

[Theory](books/Operators.pdf#page=126) · [Practice](books/Operators.pdf#page=127) · [Lean proofs](books/Operators.pdf#page=128)

Suppose S and T have the same effect in either order. If T has a useful eigenspace, can S send a
vector of that space somewhere else?

Definition. Operators S and T commute when ST = TS. This equality lets one pass S through an
equation involving T. The kernel, image and eigenspaces of T are natural places to test this
idea.

Reading note. S can send a nonzero eigenvector of T to zero. The preserved object is the whole
eigenspace, which includes zero, even when individual eigenvectors disappear.

Lemma 37.1. If S and T commute, then T(Sx) = S(Tx) for every vector x.

Proof. Apply the operator equality ST = TS to x. By the definition of operator multiplication
this gives S(Tx) = T(Sx). Read the equality in the reverse direction.
-/

theorem commuteAtVector (S T : End K V) (h : Commute S T) (x : V) :
    T (S x) = S (T x) := by
  exact congrArg (fun F : End K V => F x) h.eq.symm

/-!
Theorem 37.2. If S and T commute then S preserves each eigenspace of T.

$`ST=TS\quad\Longrightarrow\quad S(E(a,T))\subseteq E(a,T)`

Proof. Take x with Tx = ax. The lemma gives T(Sx) = S(Tx) = S(ax) = aSx. Thus Sx lies in the
same eigenspace, even if Sx is zero.

Commutation changes the order in which the operators act. On an eigenvector this brings T next
to the vector, where it can be replaced by scalar multiplication. Linearity then allows that
scalar to pass through S.
-/

theorem commutePreservesEigen (S T : End K V) (h : Commute S T) (a : K)
    (x : V) (hx : x ∈ T.eigenspace a) :
    S x ∈ T.eigenspace a := by
  rw [eigMembership] at hx ⊢
  rw [commuteAtVector S T h, hx, map_smul]

/-!
Example 37.3. Show that any two finite diagonal matrices over K of the same size commute.

Calculation. Their product is diagonal with ith entry aᵢbᵢ. In the reverse order each entry
becomes bᵢaᵢ. These are equal by commutativity of field multiplication, and both off-diagonal
parts vanish.
-/

theorem commuteTwoScalings
    (a b : n → K) : Commute (diagonal a) (diagonal b) := by
  unfold Commute SemiconjBy
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

/-!
Exercise 37.4. Prove that S preserves the image of T whenever S and T commute.

Hint. For the image start with an explicit preimage.

Solution. Write an image vector as y = Tx. Then Sy = S(Tx) = T(Sx). The last expression provides
Sx as a preimage, proving that Sy belongs to the image.
-/

theorem commutePreservesRange (S T : End K V) (h : Commute S T)
    (y : V) (hy : y ∈ LinearMap.range T) :
    S y ∈ LinearMap.range T := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨S x, commuteAtVector S T h x⟩

/-!
Exercise 37.5. Show that (ST)^k equals S^k T^k whenever S and T commute.

Hint. For powers move the factors past one another before collecting them.

Solution. The zeroth powers are identity operators. At the induction step the product S^k T^k ST
allows the new S to pass all k copies of T. Combining the adjacent powers gives the formula at
k+1.
-/

theorem commutePowerProduct (S T : End K V) (h : Commute S T) (k : ℕ) :
    (S*T)^k = S^k * T^k := by
  exact h.mul_pow k

/-!
Scope. Preserving each eigenspace can still allow motion inside it. If T is the identity, every
S commutes with T and all of V is a single eigenspace. S may exchange two basis vectors there.

Reading note. The expression Commute S T packages the equality S∗T = T∗S. The projection h.eq
exposes the equality, and mul\_apply\_eq\_comp interprets a product as successive application.
-/

/-!
### 38 · Finding a common eigenvector

[Theory](books/Operators.pdf#page=129) · [Practice](books/Operators.pdf#page=130) · [Lean proofs](books/Operators.pdf#page=131)

Two operators can each have eigenvectors without sharing any. Under what conditions does one
operator preserve enough of the other’s structure to guarantee a common direction?

Definition. A common eigenvector is a nonzero v satisfying Sv = av and Tv = bv. The scalars may
be different. A common eigenbasis makes both operators diagonal in the same coordinates.

Reading note. Commuting complex operators in positive finite dimension have a common
eigenvector. A common eigenbasis is a stronger demand, which already requires that each
individual operator be diagonalizable.

Lemma 38.1. Every nonzero invariant subspace of a finite-dimensional complex operator S contains
an eigenvector of S.

Proof. Restrict S to the invariant subspace. This restriction acts on a nonzero
finite-dimensional complex space, so it admits an eigenvector. Its value in the original space
is nonzero and satisfies the same equation.
-/

theorem commonInvariantVector {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (S : End ℂ E) (U : Submodule ℂ E)
    (hne : U ≠ ⊥) (hu : ∀ x ∈ U, S x ∈ U) :
    ∃ (x : E) (a : ℂ), x ∈ U ∧ S.HasEigenvector a x := by
  let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨a,ha⟩ := opEigenvalueExists (S.restrict hu)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  refine ⟨v,a,v.2, (eigMembership S a v).mpr ?_, ?_⟩
  · exact congrArg (fun x : U => (x : E)) hv.apply_eq_smul
  · exact fun hz => hv.2 (Subtype.ext hz)

/-!
Theorem 38.2. Two commuting operators on a nonzero finite-dimensional complex vector space have
a common eigenvector.

$`ST=TS\quad\Longrightarrow\quad \exists v\ne0,\ \exists a,b,\quad Sv=av,\ Tv=bv\qquad (0<\dim_{\mathbb C} V<\infty)`

Proof. Choose an eigenvalue b of T. Its eigenspace is nonzero, and commutation makes it
invariant under S. Apply the lemma there. The resulting eigenvector of S also satisfies Tv = bv
and is nonzero.

The restriction of S to an eigenspace of T is an operator from that eigenspace to itself. This
is the precise point where commutation enters. Once an eigenvector of the restriction is found,
the other eigenvector equation holds by membership.
-/

theorem commonEigenvector {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (S T : End ℂ E)
    (h : Commute S T) : ∃ (x : E) (a b : ℂ),
      S.HasEigenvector a x ∧ T.HasEigenvector b x := by
  obtain ⟨b,hb⟩ := opEigenvalueExists T
  obtain ⟨x,a,hx,hs⟩ := commonInvariantVector S (T.eigenspace b) hb
    (commutePreservesEigen S T h b)
  exact ⟨x,a,b,hs,hx,hs.2⟩

/-!
Example 38.3. If a nonzero v is a common eigenvector for S and T with scalars a and b, find its
eigenvalue for ST.

Calculation. Start with T because it acts first. Then S(Tv) = S(bv) = bSv = bav. Commutativity
of scalars gives ab as the eigenvalue, without requiring the operators themselves to commute.
-/

theorem commonProductValue (S T : End K V) (v : V) (a b : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S*T).HasEigenvector (a*b) v := by
  refine ⟨(eigMembership _ _ _).mpr ?_, hs.2⟩
  rw [mul_apply_eq_comp, ht.apply_eq_smul, map_smul,
    hs.apply_eq_smul, smul_smul, mul_comm b a]

/-!
Exercise 38.4. With the same common eigenvector hypotheses, show that S+T has eigenvalue a+b on
v.

Hint. For the sum use linearity of scalar multiplication.

Solution. Evaluate the sum on v to obtain Sv+Tv = av+bv. Distributivity combines the two scalar
multiples into (a+b)v. The same vector remains nonzero by assumption.
-/

theorem commonSumValue (S T : End K V) (v : V) (a b : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S+T).HasEigenvector (a+b) v := by
  refine ⟨(eigMembership _ _ _).mpr ?_, hs.2⟩
  rw [LinearMap.add_apply, hs.apply_eq_smul, ht.apply_eq_smul, add_smul]

/-!
Exercise 38.5. If S and T act by scalars on every member of the same basis, show that S and T
commute.

Hint. For a common eigenbasis compare both composites on the basis vectors.

Solution. On basis vector bᵢ the two composites act by the products aᵢcᵢ and cᵢaᵢ. The products
agree. Two linear maps agreeing on a basis agree on every linear combination, proving
commutation.
-/

theorem commonBasisCommutes {I : Type} (S T : End K V)
    (B : Basis I K V) (a c : I → K)
    (hs : ∀ i, S (B i) = a i • B i)
    (ht : ∀ i, T (B i) = c i • B i) : Commute S T := by
  unfold Commute SemiconjBy
  apply B.ext
  intro i
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hs, ht, map_smul,
    map_smul, hs, ht, smul_comm]

/-!
Scope. The existence proof uses complex scalars to find an eigenvector twice. Once a common
vector v is given, the product calculation works over any field by applying S to Tv = bv.

Reading note. A subspace in Lean can itself serve as a vector type. The coercion from a subtype
back into V converts the eigenvector equation of a restriction into an equation in the ambient
space.
-/

/-!
### Workshop 5 · Can one direction have two eigenvalues?

[Workshop in print](books/Operators.pdf#page=252) · [Revision paper](books/Operators.pdf#page=132)

Prerequisites. Lessons 04, 29 and 37.

Exercise 5.6. Let v belong to the eigenspaces of an endomorphism T for distinct scalars a and b.
Determine v. Pay attention to the difference between an eigenvector and a member of an
eigenspace.

Hint. Write T(v) twice. Subtract the scalar multiples before you try to cancel.

Solution. By membership, T(v)=av and T(v)=bv. Hence (a−b)v=av−bv=0. Distinctness gives a−b≠0, so
scalar cancellation yields v=0. The zero vector does belong to both eigenspaces because T is
linear. Calling it an eigenvector would violate the nonzero condition.

Scope. If a=b the two equations coincide and cancellation fails. For the identity operator and
a=b=1, every vector satisfies both.
-/

theorem distinctDirections (T : End K V) (a b : K) (v : V)
    (hne : a ≠ b) (ha : v ∈ T.eigenspace a)
    (hb : v ∈ T.eigenspace b) : v = 0 := by
  have e : (a - b) • v = 0 := by
    rw [sub_smul, ← (eigMembership T a v).mp ha,
      ← (eigMembership T b v).mp hb, sub_self]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)

/-!
## 6. Inner products and approximation

[Chapter 6 in print](books/Operators.pdf#page=133)

An inner product turns a question about approximation into an equation. If the error is
perpendicular to every available correction, the squared distance can only increase.

Prerequisites. Real vector spaces, bases, kernels and images from Chapters 1–3.
-/

/-!
### 39 · Inner products and perpendicular vectors

[Theory](books/Operators.pdf#page=134) · [Practice](books/Operators.pdf#page=135) · [Lean proofs](books/Operators.pdf#page=136)

Knowing the lengths of two vectors does not determine the length of their sum. What extra
measurement tells us whether they reinforce or cancel each other?

Definition. On a real space, an inner product is a symmetric bilinear pairing with ⟨x,x⟩
positive for x ≠ 0. Put ‖x‖ = √⟨x,x⟩. Vectors are orthogonal when their inner product vanishes.

Reading note. The zero vector is orthogonal to every vector, including itself. Do not divide by
its length when trying to form a unit vector.

Lemma 39.1. In a real inner product space, ⟨x,x⟩ vanishes exactly when x is zero.

Proof. Positive definiteness makes the self-pairing strictly positive for every nonzero vector.
Conversely bilinearity gives ⟨0,0⟩ = 0, proving that zero is the sole exception.
-/

theorem innerDefinite (x : H) : ⟪x, x⟫ = 0 ↔ x = 0 := by
  exact inner_self_eq_zero

/-!
Theorem 39.2. The squared length of x+y is ‖x‖²+2⟨x,y⟩+‖y‖² for real inner product spaces.

$`\|x+y\|^2=\|x\|^2+2\langle x,y\rangle+\|y\|^2`

Proof. Pair x+y with itself and distribute in both arguments. The two diagonal terms give the
squared lengths. Symmetry identifies the two remaining terms, producing twice the inner product.

Two cross terms appear when the inner product expands. Their equality uses real symmetry. In a
complex space they are conjugates, and their sum becomes twice the real part of one term.
-/

theorem expandNormSum (x y : H) :
    ‖x+y‖^2 = ‖x‖^2 + 2*⟪x, y⟫ + ‖y‖^2 := by
  exact norm_add_sq_real x y

/-!
Example 39.3. Orthogonal vectors of lengths three and four have a sum of length five.

Calculation. Their mixed term vanishes. The squared length of the sum is therefore 3²+4² = 25. A
norm is nonnegative, so only the positive square root is possible.
-/

theorem orthogonalFive (x y : H) (h : ⟪x, y⟫ = 0)
    (hx : ‖x‖ = 3) (hy : ‖y‖ = 4) : ‖x+y‖ = 5 := by
  have e := expandNormSum x y
  rw [h, hx, hy] at e
  nlinarith [norm_nonneg (x+y)]

/-!
Exercise 39.4. Show that the squared diagonal lengths of a parallelogram sum to twice the sum of
the squares of two adjacent side lengths.

Hint. Expand both squared norms.

Solution. Represent the diagonals by x+y and x−y. Their expanded squares contain opposite mixed
terms, which cancel. The two copies of each squared side length remain.
-/

theorem parallelogramIdentity (x y : H) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Exercise 39.5. Recover the real inner product from the difference between the squared lengths of
x+y and x−y.

Hint. Subtract those same expansions instead of adding them.

Solution. Subtract the expansion for x−y from that for x+y. Both diagonal terms cancel, leaving
four times the pairing. Division by four recovers ⟨x,y⟩.
-/

theorem recoverRealPairing (x y : H) :
    ⟪x, y⟫ = (‖x+y‖^2 - ‖x-y‖^2)/4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Scope. Over the complex numbers the two cross terms are conjugates. Their sum is twice the real
part of the pairing. Subtracting the squared lengths of the two diagonals therefore recovers
only that real part.

Reading note. The variable H carries a real inner product. The notation ⟪x, y⟫ selects that
pairing. The norm in the same expression comes from its compatible normed group structure.
-/

/-!
### 40 · Cauchy–Schwarz and the triangle inequality

[Theory](books/Operators.pdf#page=137) · [Practice](books/Operators.pdf#page=138) · [Lean proofs](books/Operators.pdf#page=139)

A direction measurement should never exceed the total length of a vector. How can we justify
that intuition using only the axioms of an inner product?

Definition. The Cauchy–Schwarz inequality bounds the absolute pairing by the product of the
lengths. For nonzero real vectors, dividing by that product gives a number in \[−1,1\], the
cosine of their angle.

Reading note. If a norm in the denominator is zero, the corresponding vector vanishes. Treat
this case before dividing by the squared length.

Lemma 40.1. For real t, the square of ‖x−ty‖ is ‖x‖²−2t⟨x,y⟩+t²‖y‖².

Proof. Use the squared difference identity with ty as the second vector. Bilinearity gives the
factor t in the pairing, and squaring the norm of ty removes the sign of t.
-/

theorem distanceQuadratic (x y : H) (t : ℝ) :
    ‖x-t • y‖^2 = ‖x‖^2-2*t*⟪x, y⟫+t^2*‖y‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-!
Theorem 40.2. For any two vectors in a real inner product space, |⟨x,y⟩| ≤ ‖x‖ ‖y‖.

$`|\langle x,y\rangle|\leq\|x\|\,\|y\|`

Proof. If y = 0 both sides vanish. Otherwise put t = ⟨x,y⟩/‖y‖² in the distance quadratic.
Nonnegativity gives ⟨x,y⟩² ≤ ‖x‖²‖y‖² after multiplication by ‖y‖². Take nonnegative roots.

The vector x−ty measures what remains after subtracting a multiple of y. Choosing t to make that
remainder perpendicular to y removes the cross term. A nonnegative squared remainder becomes the
desired inequality after clearing the denominator.
-/

theorem cauchyReal (x y : H) : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := by
  exact abs_real_inner_le_norm x y

/-!
Example 40.3. Measuring x against a unit vector e yields |⟨e,x⟩| ≤ ‖x‖.

Calculation. Cauchy–Schwarz supplies the bound ‖e‖ ‖x‖. The norm of a unit vector is exactly
one, so multiplication leaves the length of x unchanged.
-/

theorem unitMeasurement (e x : H) (he : ‖e‖ = 1) :
    |⟪e, x⟫| ≤ ‖x‖ := by
  simpa [he] using cauchyReal e x

/-!
Exercise 40.4. Derive ‖x+y‖ ≤ ‖x‖+‖y‖ for real inner product spaces.

Hint. Compare squared lengths of sums.

Solution. Expand the left square and bound ⟨x,y⟩ above by ‖x‖ ‖y‖ using Cauchy–Schwarz. This
gives the square of the proposed right side. Both sides are nonnegative, so taking roots
preserves order.
-/

theorem triangleFromPairing (x y : H) : ‖x+y‖ ≤ ‖x‖+‖y‖ := by
  have h := (le_abs_self _).trans (cauchyReal x y)
  nlinarith [expandNormSum x y, norm_nonneg x, norm_nonneg y,
    norm_nonneg (x+y)]

/-!
Exercise 40.5. Show that the absolute difference of two lengths cannot exceed the length of the
difference.

Hint. Write x as the sum of y and a displacement.

Solution. Write x = (x−y)+y and apply the triangle inequality. This bounds ‖x‖−‖y‖. Swap x and y
to get the opposite bound, using symmetry of distance.
-/

theorem reverseLength (x y : H) : |‖x‖ - ‖y‖| ≤ ‖x-y‖ := by
  rw [abs_le]
  have h := triangleFromPairing (x-y) y
  have k := triangleFromPairing (y-x) x
  rw [sub_add_cancel] at h
  rw [sub_add_cancel, norm_sub_rev] at k
  constructor <;> linarith

/-!
Scope. Take x = −y with y nonzero. The absolute inner product reaches the Cauchy–Schwarz bound,
yet the sum has length zero. Equality in the triangle inequality needs the correct sign as well.

Reading note. In Lean the bars around a real pairing denote absolute value. The double bars
around a vector denote its norm. Both sides of the comparison have type ℝ.
-/

/-!
### 41 · Orthonormal lists and Gram–Schmidt

[Theory](books/Operators.pdf#page=140) · [Practice](books/Operators.pdf#page=141) · [Lean proofs](books/Operators.pdf#page=142)

How can a skew coordinate system be straightened while keeping each successive span unchanged?
The key is to remove components in directions already chosen.

Definition. An orthonormal list consists of unit vectors perpendicular in pairs. Gram–Schmidt
subtracts the components along earlier unit vectors and divides the resulting residual by its
length.

Reading note. A zero residual means the input lies in the span already constructed. Independent
inputs exclude this possibility, so normalization is legitimate at every step.

Lemma 41.1. If ‖e‖ = 1, the vector x−⟨e,x⟩e is perpendicular to e.

Proof. Pair the residual with e and distribute across the subtraction. Bilinearity gives
⟨e,x⟩−⟨e,x⟩⟨e,e⟩. The final self-pairing equals ‖e‖² = 1, so the two terms cancel exactly.
-/

theorem unitResidual (e x : H) (h : ‖e‖ = 1) :
    ⟪e, x-⟪e, x⟫ • e⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [h]

/-!
Theorem 41.2. For an independent finite list of real vectors, normalized Gram–Schmidt yields an
orthonormal list with the same span.

$`\operatorname{span}(q_1,\dots,q_n)=\operatorname{span}(v_1,\dots,v_n),\quad Q^*Q=I`

Proof. Proceed by induction. Subtracting the earlier projections makes the new residual
perpendicular to the earlier unit vectors. Dependence would follow if it vanished. Normalize it.
The triangular subtraction and nonzero rescaling preserve each successive span, including the
final one.

At stage j the new residual differs from vⱼ by a combination of older directions. Subtracting
these terms preserves the span in both directions. The residual is perpendicular to every old
direction because each corresponding coefficient was chosen to cancel its pairing.
-/

theorem gramOrthonormalSpan {r : ℕ} (v : Fin r → H)
    (h : LinearIndependent ℝ v) :
    Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ v) ∧
    Submodule.span ℝ (Set.range (InnerProductSpace.gramSchmidtNormed ℝ v)) =
      Submodule.span ℝ (Set.range v) := by
  refine ⟨InnerProductSpace.gramSchmidtNormed_orthonormal h, ?_⟩
  rw [InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt]

/-!
Example 41.3. For a unit vector e perpendicular to z, removing the e component from 3e+z leaves
exactly z.

Calculation. The pairing of e with 3e+z is three times its squared norm plus zero, hence three.
Subtracting 3e from the original sum leaves z.
-/

theorem removeThreeCopies (e z : H) (h : ‖e‖ = 1) (k : ⟪e, z⟫ = 0) :
    (3:ℝ) • e+z-⟪e, (3:ℝ) • e+z⟫ • e = z := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [h, k]

/-!
Exercise 41.4. Prove that an orthonormal family in a real inner product space is linearly
independent.

Hint. Test a relation against each list member.

Solution. Take a finite linear relation and pair its sum with any indexed vector in the
relation. Every other coefficient disappears by orthogonality. Unit length forces the selected
coefficient to vanish.
-/

theorem orthonormalIndependent {ι : Type} (u : ι → H) (h : Orthonormal ℝ u) :
    LinearIndependent ℝ u := by
  exact h.linearIndependent

/-!
Exercise 41.5. Prove that the unnormalized Gram–Schmidt residuals through index j span exactly
the original prefix, even for dependent input.

Hint. Compare the original and residual vectors before normalization.

Solution. Each residual is an original vector minus a combination of previous residuals.
Induction puts each residual inside the original prefix span. Solving this identity for the
original vector proves the reverse inclusion, even when some residuals vanish.
-/

theorem gramPrefix {r : ℕ} (v : Fin r → H) (j : Fin r) :
    Submodule.span ℝ (InnerProductSpace.gramSchmidt ℝ v '' Set.Iic j) =
      Submodule.span ℝ (v '' Set.Iic j) := by
  exact InnerProductSpace.span_gramSchmidt_Iic ℝ v j

/-!
Scope. For the input list (e,e) with e of length one, the second residual vanishes. The first
residual still spans both inputs, explaining why the prefix result survives even when
normalization fails.

Reading note. The finite list has type Fin r → H. Mathlib distinguishes the unnormalized
gramSchmidt residual from gramSchmidtNormed, which rescales each nonzero residual to length one.
-/

/-!
### 42 · Coordinates and linear functionals

[Theory](books/Operators.pdf#page=143) · [Practice](books/Operators.pdf#page=144) · [Lean proofs](books/Operators.pdf#page=145)

A linear functional assigns one number to a vector. Can all of its values be recovered by
measuring against a single fixed vector?

Definition. In a finite-dimensional real inner product space every linear functional is
continuous. Its representing vector y satisfies F(x) = ⟨y,x⟩ for every x. This is the
finite-dimensional Riesz representation theorem.

Reading note. For complex scalars these lessons use Mathlib’s convention that the second
argument is linear. Switching conventions changes where conjugation enters the coordinate
formula.

Lemma 42.1. For a finite orthonormal basis b of a real inner product space, x equals the sum of
⟨bᵢ,x⟩bᵢ.

Proof. Expand x in b and pair with bᵢ. Orthogonality eliminates all terms except the ith, and
the self-pairing equals one. This identifies every coefficient in the expansion.
-/

theorem orthogonalCoordinates {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (x : H) :
    ∑ i, ⟪b i, x⟫ • b i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

/-!
Theorem 42.2. On a finite-dimensional real inner product space, every linear functional F has a
unique vector y representing it by F(x) = ⟨y,x⟩.

$`\forall F\in H^*\quad\exists!\,y\in H\quad\forall x,\quad F(x)=\langle y,x\rangle`

Proof. Choose an orthonormal basis and sum F(bᵢ)bᵢ over it. Pairing this sum with x gives F
applied to the coordinate expansion of x. For uniqueness, the difference between two
representatives is orthogonal to itself and hence zero.

If e₁ through eₙ is an orthonormal basis, the values F(eᵢ) are the coordinates of the desired
vector. Inserting that vector into the inner product reconstructs F on each basis vector and
therefore on all finite linear combinations.
-/

theorem rieszFiniteReal [FiniteDimensional ℝ H] (F : H →ₗ[ℝ] ℝ) :
    ∃! y : H, ∀ x : H, F x = ⟪y, x⟫ := by
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F.toContinuousLinearMap,
    fun x => by rw [InnerProductSpace.toDual_symm_apply]; rfl, ?_⟩
  intro z hz
  apply ext_inner_right ℝ
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hz x).symm

/-!
Example 42.3. The real functional on pairs given by 2x−3y is the dot product with (2,−3).

Calculation. The standard coordinate directions have functional values 2 and −3. Their weighted
sum is (2,−3). The dot product with (x,y) is 2x+(−3)y, exactly the proposed functional.
-/

theorem planarFunctional (x y : ℝ) : 2*x-3*y =
    ⟪(WithLp.toLp 2 ![(2:ℝ), -3] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![x, y]⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

/-!
Exercise 42.4. Show that if ⟨u,x⟩ = ⟨v,x⟩ for every x in a real inner product space, then u = v.

Hint. Test the difference of the representing vectors.

Solution. Subtract the two pairings and insert x = u−v. The resulting self-pairing of u−v
vanishes. Positive definiteness makes the difference zero, so the two vectors agree.
-/

theorem equalMeasurements (u v : H) (h : ∀ x : H, ⟪u, x⟫ = ⟪v, x⟫) :
    u = v := by
  exact ext_inner_right ℝ h

/-!
Exercise 42.5. Show that the sum of squared real coordinates in a finite orthonormal basis
equals the squared norm.

Hint. Expand x in orthonormal coordinates and pair with x.

Solution. Pair the expansion of x with x. Distribute across its finite sum, moving each real
coefficient outside. Each coefficient meets an identical inner product, producing its square.
-/

theorem finiteParseval {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (x : H) :
    ∑ i, ⟪b i, x⟫^2 = ‖x‖^2 := by
  have h := congrArg (fun z : H => ⟪z, x⟫) (orthogonalCoordinates b x)
  simpa only [sum_inner, real_inner_smul_left, pow_two,
    real_inner_self_eq_norm_sq] using h

/-!
Scope. Testing two candidate representatives on their difference proves uniqueness in any
dimension. The construction of a representative for an arbitrary linear functional uses a finite
orthonormal basis.

Reading note. A linear functional is written H →ₗ\[ℝ\] ℝ. The conversion toContinuousLinearMap
is available here because the domain is finite dimensional. The inverse of toDual supplies a
representative.
-/

/-!
### 43 · Orthogonal complements and projections

[Theory](books/Operators.pdf#page=146) · [Practice](books/Operators.pdf#page=147) · [Lean proofs](books/Operators.pdf#page=148)

To split a vector into a component along a subspace and a perpendicular remainder, which
conditions determine the two components uniquely?

Definition. For a real subspace S, the orthogonal complement Sᗮ consists of all vectors
perpendicular to every member of S. In finite dimensions the orthogonal projection P sends x to
its unique component in S along Sᗮ.

Reading note. The ambient space need not have finite dimension here. We assume that the subspace
being projected onto has finite dimension, so an orthonormal basis of it exists.

Lemma 43.1. The orthogonal projection of x onto a finite-dimensional real subspace S belongs to
S.

Proof. Choose an orthonormal basis of S. The projection is the sum of the corresponding
coordinate components of x. Each summand lies in S, so their sum does too.
-/

theorem projectionRange (S : Submodule ℝ H) [FiniteDimensional ℝ S] (x : H) :
    S.starProjection x ∈ S := by
  exact S.starProjection_apply_mem x

/-!
Theorem 43.2. For finite-dimensional S and every real vector x, exactly one p in S satisfies x−p
∈ Sᗮ.

$`x=P_Sx+(x-P_Sx),\qquad P_Sx\in S,\quad x-P_Sx\in S^\perp`

Proof. Project onto an orthonormal basis of S to obtain p. Its residual pairs to zero with every
basis vector and hence with S. For two candidates p,q, their difference lies in both S and Sᗮ.
Its squared length vanishes, proving uniqueness.

Subtract the projection components along an orthonormal basis of S. What remains is
perpendicular to every basis vector and thus to their whole span. The proposed splitting is
unique because S and its orthogonal complement intersect only at zero.
-/

theorem orthogonalSplitting (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x : H) : ∃! p, p ∈ S ∧ x-p ∈ Sᗮ := by
  refine ⟨S.starProjection x, ⟨projectionRange S x,
    Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
  rintro p ⟨hp, h⟩
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    (fun z hz =>
      (real_inner_comm _ _).trans ((S.mem_orthogonal _).mp h z hz))).symm

/-!
Example 43.3. A three-dimensional subspace S of a five-dimensional real inner product space has
orthogonal complement of dimension two.

Calculation. An orthonormal basis of S followed by one of Sᗮ gives a basis of the whole space by
orthogonal splitting. Thus their dimensions add to five. Subtracting three gives two.
-/

theorem perpendicularDimension [FiniteDimensional ℝ H] (S : Submodule ℝ H)
    (h : finrank ℝ H = 5) (k : finrank ℝ S = 3) :
    finrank ℝ Sᗮ = 2 := by
  have e := S.finrank_add_finrank_orthogonal
  omega

/-!
Exercise 43.4. Prove that projecting twice onto the same finite-dimensional subspace has the
same effect as projecting once.

Hint. Project a vector already in S.

Solution. The first projection belongs to S. It already decomposes as itself plus the zero
vector in Sᗮ. By uniqueness the second projection must leave it unchanged.
-/

theorem projectTwice (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x : H) : S.starProjection (S.starProjection x) = S.starProjection x := by
  exact Submodule.starProjection_eq_self_iff.mpr (projectionRange S x)

/-!
Exercise 43.5. For a real unit vector e, express the orthogonal projection of x onto its span.

Hint. Compute the component along a unit vector.

Solution. The candidate ⟨e,x⟩e is a multiple of e. The residual is perpendicular to e by the
unit residual identity and therefore perpendicular to the entire line. Uniqueness proves the
formula.
-/

theorem projectUnitLine (e x : H) (h : ‖e‖ = 1) :
    (Submodule.span ℝ {e}).starProjection x = ⟪e, x⟫ • e := by
  exact Submodule.starProjection_unit_singleton ℝ h x

/-!
Scope. If p and q both satisfy the projection conditions, their difference lies in S.
Subtracting the two residuals puts that same difference in the orthogonal complement. Its
squared length is therefore zero.

Reading note. The map S.starProjection returns a vector of the ambient space, so it can be
subtracted from x directly. The notation Sᗮ names the orthogonal complement in Lean.
-/

/-!
### 44 · Nearest points and least squares

[Theory](books/Operators.pdf#page=149) · [Practice](books/Operators.pdf#page=150) · [Lean proofs](books/Operators.pdf#page=151)

Many inconsistent systems ask for the closest attainable output. Why can walking within the
output space never improve on the perpendicular projection?

Definition. For a linear map A, least squares minimizes ‖b−Ax‖. The pseudoinverse picks the
minimum-norm input among such minimizers. In finite dimensions the closest output is the
projection onto the range.

Reading note. A unique closest output can have many preimages. They differ by kernel vectors.
The minimum-norm choice is the one perpendicular to the kernel.

Lemma 44.1. For finite-dimensional real S, the projection residual x−Px is perpendicular to any
y in S.

Proof. The residual lies in Sᗮ. Its pairing with every member of S therefore vanishes by the
definition of the orthogonal complement and symmetry of the real inner product.
-/

theorem projectionResidualPair (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ⟪x-S.starProjection x, y⟫ = 0 := by
  exact Submodule.starProjection_inner_eq_zero x y hy

/-!
Theorem 44.2. For y in a finite-dimensional real subspace S, ‖x−y‖² equals ‖x−Px‖² plus ‖Px−y‖².

$`\|x-y\|^2=\|x-P_Sx\|^2+\|P_Sx-y\|^2\qquad (y\in S)`

Proof. Write x−y as (x−Px)+(Px−y). The second vector lies in S by closure under subtraction. The
first is perpendicular to S, so the cross term in the norm expansion vanishes.

Split x−y at the projected point. The first piece leaves the subspace perpendicularly and the
second stays inside. Their squared lengths add. This also shows that equality of the two fitting
errors forces y to be the projection.
-/

theorem projectionErrorSplit (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ‖x-y‖^2 =
    ‖x-S.starProjection x‖^2 + ‖S.starProjection x-y‖^2 := by
  have h := projectionResidualPair S x _ (S.sub_mem (projectionRange S x) hy)
  simpa only [sub_add_sub_cancel, h, mul_zero, add_zero] using
    expandNormSum (x-S.starProjection x) (S.starProjection x-y)

/-!
Example 44.3. Fitting a single real number t to the observations 2 and 6 gives squared loss
8+2(t−4)².

Calculation. The residuals are 2−t and 6−t. Their squares sum to 2t²−16t+40. Completing the
square gives 8+2(t−4)², exposing a minimum at the sample mean four.
-/

theorem fitConstantPair (t : ℝ) : (2-t)^2 + (6-t)^2 = 8+2*(t-4)^2 := by
  ring

/-!
Exercise 44.4. For any y in finite-dimensional S, show ‖x−Px‖ ≤ ‖x−y‖.

Hint. Discard one squared norm.

Solution. The squared distance to y equals the squared projection error plus the nonnegative
term ‖Px−y‖². The inequality for the distances follows by nonnegativity of norms.
-/

theorem projectionNearest (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ‖x-S.starProjection x‖ ≤ ‖x-y‖ := by
  nlinarith [projectionErrorSplit S x y hy, sq_nonneg ‖S.starProjection x-y‖,
    norm_nonneg (x-y)]

/-!
Exercise 44.5. Among preimages (b,t) of b under the first-coordinate map, show squared length is
minimal exactly when t = 0.

Hint. Separate the coordinates into a visible coordinate and a free one.

Solution. The reference preimage (b,0) has squared length b². Any other preimage adds t², a
nonnegative amount. Its squared length is no greater than b² exactly when that extra square
vanishes.
-/

theorem freeCoordinate (b t : ℝ) : b^2 + t^2 ≤ b^2 ↔ t = 0 := by
  constructor
  · intro h
    nlinarith [sq_nonneg t]
  · rintro rfl
    simp

/-!
Scope. The distance identity also settles equality. A competitor ties the projection only when
the extra square vanishes, forcing the competitor to equal the projected point.

Reading note. The explicit hypothesis hy puts the competitor inside S. In the proof S.sub\_mem
uses closure under subtraction to put the projected point minus the competitor there as well.
-/

/-!
### Workshop 6 · Read a right angle from two lengths

[Workshop in print](books/Operators.pdf#page=253) · [Revision paper](books/Operators.pdf#page=152)

Prerequisites. Lessons 39 and 40.

Exercise 6.6. The diagonals of the parallelogram on x and y have lengths equal to the norms of
x+y and x−y. In a real inner product space, show that equal diagonal lengths force the sides to
be perpendicular.

Hint. Recover the pairing from the difference of the two squared lengths.

Solution. Expand the squared length of x+y. The cross term is twice the pairing of x and y. In
the corresponding expansion for x−y it has the opposite sign. Subtracting cancels both
individual squares and leaves four times the pairing. Equal diagonal lengths make the difference
zero. Dividing by four gives perpendicularity.

Scope. The argument uses a real pairing. In the complex line take x=1 and y=i. Both diagonals
have length √2 but the Hermitian pairing of the sides is i.
-/

theorem equalDiagonals (x y : H) (h : ‖x+y‖ = ‖x-y‖) :
    ⟪x, y⟫ = 0 := by
  rw [recoverRealPairing, h, sub_self, zero_div]

/-!
## 7. Operators and orthogonality

[Chapter 7 in print](books/Operators.pdf#page=153)

Transport a measurement across a linear map using its adjoint. The resulting Gram operator
explains which inputs are stretched, which disappear and how to approximate the map.

Prerequisites. Orthonormal bases, projections and eigenvectors. Review 31 and 39–44.
-/

/-!
### 45 · Adjoints as transported measurements

[Theory](books/Operators.pdf#page=154) · [Practice](books/Operators.pdf#page=155) · [Lean proofs](books/Operators.pdf#page=156)

A linear transformation acts on vectors, and a measuring device pairs its outputs with a test
vector. Can that measurement be performed before the transformation instead?

Definition. The adjoint A∗ of a map A between finite-dimensional inner product spaces satisfies
⟨A∗y,x⟩ = ⟨y,Ax⟩. The examples below use real operators on one space, where a matrix in an
orthonormal basis turns the adjoint into a transpose.

Reading note. For complex spaces replace transpose by conjugate transpose. In an arbitrary basis
the inner product also contributes a Gram matrix, so a plain transpose can fail.

Lemma 45.1. For a real operator A in finite dimensions, ⟨A∗y,x⟩ equals ⟨y,Ax⟩.

Proof. Fix y and consider the functional sending x to ⟨y,Ax⟩. Its unique representing vector is
A∗y by construction. Pairing that vector with x gives the equality.
-/

theorem adjointPair [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H)
    (x y : H) : ⟪LinearMap.adjoint A y, x⟫ = ⟪y, A x⟫ := by
  exact LinearMap.adjoint_inner_left A x y

/-!
Theorem 45.2. For real finite-dimensional operators A,B, the adjoint of AB is B∗A∗.

$`(AB)^*=B^*A^*`

Proof. For arbitrary y,x, pair y with A(Bx). Moving A across gives ⟨A∗y,Bx⟩. Moving B across
gives ⟨B∗A∗y,x⟩. This identifies the adjoint of AB by uniqueness of the representing vector.

A measurement on the output of AB is first moved through A, then through B. That order is forced
by the evaluation rule for composition. Testing against every x identifies the resulting vector
uniquely by nondegeneracy.
-/

theorem adjointReverses [FiniteDimensional ℝ H] (A B : H →ₗ[ℝ] H) :
    LinearMap.adjoint (A.comp B) =
      (LinearMap.adjoint B).comp (LinearMap.adjoint A) := by
  exact LinearMap.adjoint_comp A B

/-!
Example 45.3. For the shear (x,y) ↦ (x+2y,y), moving the test pair (u,v) to the input gives
(u,2u+v).

Calculation. The measured output is u(x+2y)+vy. Collect the coefficients of x and y separately.
They are u and 2u+v, yielding the claimed input pairing for all four coordinates.
-/

theorem shearMeasurement (x y u v : ℝ) :
    u*(x+2*y)+v*y = u*x+(2*u+v)*y := by
  ring

/-!
Exercise 45.4. Prove that taking the adjoint twice returns the original real finite-dimensional
operator.

Hint. Move both stars across a pairing.

Solution. The pairing of A∗∗x with y is the pairing of x with A∗y. By the defining identity this
equals the pairing of Ax with y. Every test vector gives agreement.
-/

theorem adjointTwice [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    LinearMap.adjoint (LinearMap.adjoint A) = A := by
  exact LinearMap.adjoint_adjoint A

/-!
Exercise 45.5. Determine the adjoint of the identity on a finite-dimensional real inner product
space.

Hint. Take the measurement of an unchanged input.

Solution. The identity leaves each vector unchanged. Both sides of the adjoint relation
therefore reduce to the same original pairing. Uniqueness gives the identity as its own adjoint.
-/

theorem identityAdjoint [FiniteDimensional ℝ H] :
    LinearMap.adjoint (LinearMap.id : H →ₗ[ℝ] H) = LinearMap.id := by
  exact LinearMap.adjoint_id

/-!
Scope. In the shear calculation, x and y vary freely. Collecting their coefficients identifies
both coordinates of the adjoint acting on (u,v). A test at just one fixed input would leave a
coordinate undetermined.

Reading note. The expression A.comp B applies B first. The notation LinearMap.adjoint A uses
finite-dimensionality to turn each output functional into a vector of the input space.
-/

/-!
### Background · Where the Hilbert space enters

[Read the argument in print](books/Operators.pdf#page=260)

Completeness and boundedness. A real Hilbert space is a real inner product space in which each
Cauchy sequence converges. Cauchy means that all terms sufficiently far along the sequence are
as close to one another as desired. A linear map A is bounded when some C satisfies ‖Ax‖ ≤ C‖x‖
for all x. Applying this to a difference proves continuity. The kernel of a continuous map is
closed.

Project onto a closed subspace. Let d be the infimum of distances from x to a closed subspace S.
Take points u and v from a sequence in S whose distances approach d. The parallelogram identity
gives ‖u−v‖² = 2‖x−u‖² + 2‖x−v‖² − 4‖x−(u+v)/2‖². The midpoint belongs to S, so its distance is
at least d. The upper bound tends to zero as both indices increase.

Why the limit works. Completeness gives a limit p, and closedness places p in S. Continuity of
the norm gives ‖x−p‖=d. For y in S the squared distance to p+ty is minimal at t=0. Expansion
gives the linear term −2t⟨x−p,y⟩, which must vanish by testing both signs of small t. The
residual is perpendicular to S, and the distance identity gives uniqueness.

Represent a bounded functional. The zero functional is represented by zero. Otherwise choose z
with F(z)=1 by rescaling an input. Subtract the projection of z onto the kernel to obtain u.
Then F(u)=1 and u is perpendicular to the kernel. Since x−F(x)u lies in the kernel, pairing with
u gives F(x)=⟨u,x⟩/‖u‖². Two representatives agree by testing their difference against itself.

Construct an adjoint. For fixed y the functional x ↦ ⟨y,Ax⟩ is bounded by C‖y‖‖x‖. Its
representing vector defines A∗y. Uniqueness gives linearity in y. Testing at the representing
vector and dividing by its length when nonzero gives ‖A∗y‖ ≤ C‖y‖. This explains the
completeness assumption in the infinite-dimensional statements.
-/

/-!
### 46 · Self-adjoint and normal operators

[Theory](books/Operators.pdf#page=157) · [Practice](books/Operators.pdf#page=158) · [Lean proofs](books/Operators.pdf#page=159)

A rotation is rarely its own transpose. Yet applying a rotation and then its transpose works in
either order. Which larger class of operators shares this behavior?

Definition. A real or complex operator T is self-adjoint when T∗ = T, and normal when T∗T = TT∗.
The norm characterization below works for bounded operators on a real Hilbert space, including
every finite-dimensional real case.

Reading note. Pointwise equality ‖Tx‖ = ‖T∗x‖ is stronger than equality of the operator norms.
The latter holds for every bounded operator on a Hilbert space.

Lemma 46.1. Every self-adjoint bounded operator on a real Hilbert space is normal.

Proof. Replace T∗ by T in the products T∗T and TT∗. Both products now equal T², so they commute
exactly as the normality condition requires.
-/

theorem selfAdjointNormal [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsSelfAdjoint T) : IsStarNormal T := by
  exact h.isStarNormal

/-!
Theorem 46.2. A bounded operator on a real Hilbert space is normal exactly when T and T∗ give
equal lengths on every vector.

$`T^*T=TT^*\quad\Longleftrightarrow\quad\forall x,\ \|Tx\|=\|T^*x\|`

Proof. Moving an adjoint across the pairing identifies the squared lengths with ⟨x,T∗Tx⟩ and
⟨x,TT∗x⟩. Equality follows from normality. Conversely their difference gives a self-adjoint
operator with zero quadratic form. Polarization forces that operator to vanish.

For this real Hilbert space argument the difference D = T∗T−TT∗ is self-adjoint. If ⟨x,Dx⟩
vanishes for every x, expand the same expression at x+y and subtract the two diagonal
expressions. The remaining pairing 2⟨x,Dy⟩ vanishes, forcing D = 0.
-/

theorem normalNormTest [CompleteSpace H] (T : H →L[ℝ] H) :
    IsStarNormal T ↔ ∀ x, ‖T x‖ = ‖ContinuousLinearMap.adjoint T x‖ := by
  exact ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint

/-!
Example 46.3. For the shear (x,y) ↦ (x+2y,y), the squared lengths of the image and transpose
image of (1,0) differ.

Calculation. The shear fixes (1,0), giving squared length one. Its transpose sends (1,0) to
(1,2), giving five. This single input violates the norm condition for normality.
-/

theorem shearNormMismatch : (1+2*0 : ℝ)^2 + 0^2 ≠ 1^2 + (2*1+0)^2 := by
  norm_num

/-!
Exercise 46.4. If T is a normal bounded operator on a real Hilbert space, show T∗x = 0 iff Tx =
0.

Hint. Compare the two image lengths with zero.

Solution. The two vectors have equal norms by the normality test. One is zero precisely when its
norm vanishes. The same condition therefore holds for the other.
-/

theorem normalKernels [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsStarNormal T) (x : H) :
    ContinuousLinearMap.adjoint T x = 0 ↔ T x = 0 := by
  exact ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff h x

/-!
Exercise 46.5. Prove that the orthogonal complement of the range of a bounded normal real
Hilbert space operator T equals its kernel.

Hint. Move T across the perpendicularity condition.

Solution. A vector y is perpendicular to every Tx precisely when T∗y pairs to zero with every x.
Thus the complement is the kernel of T∗. Normality identifies this with the kernel of T.
-/

theorem normalRangePerp [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsStarNormal T) :
    (LinearMap.range T.toLinearMap)ᗮ = LinearMap.ker T.toLinearMap := by
  exact ContinuousLinearMap.IsStarNormal.orthogonal_range h

/-!
Scope. Write D = T∗T − TT∗. If its quadratic form q vanishes, expand q(x+y) − q(x−y). Symmetry
gives four times the pairing of Dx with y. Choosing y = Dx then forces Dx = 0.

Reading note. H →L\[ℝ\] H denotes a continuous linear operator. CompleteSpace H ensures that
each bounded operator has an adjoint, even when no finite dimension is assumed.
-/

/-!
### 47 · The real spectral theorem

[Theory](books/Operators.pdf#page=160) · [Practice](books/Operators.pdf#page=161) · [Lean proofs](books/Operators.pdf#page=162)

A symmetric matrix can mix coordinates in the standard basis. Can we rotate the coordinate axes
so that it merely scales each one?

Definition. A real operator T is symmetric when ⟨Tx,y⟩ = ⟨x,Ty⟩ for all x,y. In finite
dimensions the real spectral theorem provides an orthonormal basis of eigenvectors.

Reading note. Symmetry is crucial. A quarter turn in the real plane preserves every length, yet
has no real eigenvector because it sends every nonzero vector to a perpendicular direction.

Lemma 47.1. If a real symmetric operator sends x to ax and y to by with a ≠ b, then x and y are
orthogonal.

Proof. Move the operator across the inner product. The resulting equality is a⟨x,y⟩ = b⟨x,y⟩.
Subtract and use a−b ≠ 0 to conclude that the inner product vanishes.
-/

theorem distinctSymmetricModes (T : H →ₗ[ℝ] H) (h : T.IsSymmetric)
    (x y : H) (a b : ℝ) (ha : T x = a • x)
    (hb : T y = b • y) (k : a ≠ b) : ⟪x, y⟫ = 0 := by
  have e := h x y
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right] at e
  exact (mul_eq_zero.mp (show (a-b)*⟪x, y⟫ = 0 by
    rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr k)

/-!
Theorem 47.2. Every symmetric operator on a finite-dimensional real inner product space has an
orthonormal eigenbasis with real eigenvalues.

$`T=T^*\ \Longrightarrow\ \exists\,(e_i)\text{ orthonormal basis},\quad Te_i=\lambda_i e_i`

Proof. For a nonzero space maximize ⟨Tu,u⟩ at a unit vector u by compactness. Write λ for this
maximum. For y perpendicular to u, test u+ty as below. The result gives ⟨Tu,y⟩=0. Taking y=Tu−λu
yields ‖y‖²=0, so Tu=λu. Symmetry makes the perpendicular complement invariant. Induct there and
restore u. In dimension zero take the empty basis.

Maximality gives ⟨T(u+ty),u+ty⟩ ≤ λ‖u+ty‖². Expand and cancel λ. This leaves 2t⟨Tu,y⟩ +
t²(⟨Ty,y⟩−λ‖y‖²) ≤ 0. If the linear coefficient were nonzero, a small t of the same sign would
make the left side positive.
-/

theorem realSpectralBasis [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ H)) ℝ H,
      ∃ d : Fin (finrank ℝ H) → ℝ, ∀ i, T (b i) = d i • b i := by
  refine ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, fun i => ?_⟩
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    h.apply_eigenvectorBasis rfl i

/-!
Example 47.3. For the real matrix with rows (3,1) and (1,3), the vector (1,−1) is an eigenvector
of eigenvalue two.

Calculation. Multiplication gives coordinates 3−1 = 2 and 1−3 = −2. The result is twice the
original vector. Its first coordinate is one, so the vector is nonzero.
-/

theorem symmetricPlaneMode : ((3*1+1*(-1), 1*1+3*(-1)) : ℝ × ℝ) =
    (2*1, 2*(-1)) ∧ ((1,-1) : ℝ × ℝ) ≠ 0 := by
  norm_num [Prod.ext_iff]

/-!
Exercise 47.4. Show that the perpendicular complement of any eigenspace of a symmetric real
operator is invariant.

Hint. Move T through a pairing.

Solution. Take x perpendicular to the eigenspace and y inside it. Then ⟨y,Tx⟩ = ⟨Ty,x⟩ = λ⟨y,x⟩
= 0. Thus Tx is perpendicular to every vector in the eigenspace.
-/

theorem symmetricComplement (T : H →ₗ[ℝ] H) (h : T.IsSymmetric)
    (a : ℝ) (x : H) (hx : x ∈ (Module.End.eigenspace T a)ᗮ) :
    T x ∈ (Module.End.eigenspace T a)ᗮ := by
  exact h.invariant_orthogonalComplement_eigenspace a x hx

/-!
Exercise 47.5. In the finite-dimensional real symmetric case, prove that the orthogonal
complement of the sum of all eigenspaces is zero.

Hint. Apply the spectral conclusion to the span of all eigenspaces.

Solution. Each member of the orthonormal eigenbasis lies in one of the eigenspaces. Their sum
therefore contains a basis and is the whole space. A vector perpendicular to everything is
perpendicular to itself and vanishes.
-/

theorem noMissingModes [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] H)
    (h : T.IsSymmetric) : (⨆ a, Module.End.eigenspace T a)ᗮ = ⊥ := by
  exact h.orthogonalComplement_iSup_eigenspaces_eq_bot

/-!
Scope. The orthogonality argument needs only symmetry and distinct eigenvalues. Inside a
repeated eigenspace one must choose perpendicular vectors, for example by applying Gram–Schmidt
there.

Reading note. The natural number finrank ℝ H gives the size of the finite index type. The proof
uses the basis and the eigenvalue function attached to the same symmetry witness.
-/

/-!
### 48 · Complex spectral decompositions

[Theory](books/Operators.pdf#page=163) · [Practice](books/Operators.pdf#page=164) · [Lean proofs](books/Operators.pdf#page=165)

Complex eigenvalues can occur even for rotations. Which additional property forces the
eigenvalues back onto the real axis while preserving orthogonal diagonalization?

Definition. For a complex inner product, this text pairs vectors conjugate-linearly in the first
slot and linearly in the second. A complex operator is Hermitian when ⟨Tx,y⟩ = ⟨x,Ty⟩ for all
x,y. We prove its spectral theorem and then study commuting Hermitian pairs.

Reading note. A normal operator may have nonreal eigenvalues. The real-eigenvalue conclusion in
this lesson uses the stronger self-adjoint hypothesis. Multiplication by i illustrates the
distinction.

Lemma 48.1. Every eigenvalue of a complex Hermitian operator has imaginary part zero.

Proof. Choose a nonzero eigenvector x. Moving T from one argument to the other gives
conjugate(λ)‖x‖² = λ‖x‖². The squared length is positive, so λ equals its conjugate and has zero
imaginary part.
-/

theorem hermitianEigenvalueReal {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (h : T.IsSymmetric)
    (z : ℂ) (hz : Module.End.HasEigenvalue T z) : z.im = 0 := by
  exact Complex.conj_eq_iff_im.mp (h.conj_eigenvalue_eq_self hz)

/-!
Theorem 48.2. A Hermitian operator on a finite-dimensional complex inner product space has an
orthonormal eigenbasis with real eigenvalues.

$`T=T^*\ \Longrightarrow\ Te_j=\lambda_j e_j,\qquad \lambda_j\in\mathbb R`

Proof. In positive dimension apply 31.2 to obtain an eigenvector. Normalize it by its nonzero
length. Its eigenvalue is real by the lemma. The perpendicular complement is invariant by
self-adjointness, so induction gives the remaining orthonormal eigenvectors, ending with the
empty basis.

A normal matrix can be studied through the commuting Hermitian parts A = (T+T∗)/2 and B =
(T−T∗)/(2i). The joint eigenspaces in the second exercise explain why simultaneous
diagonalization is useful. On each, A+iB acts by a single complex scalar.
-/

theorem complexHermitianBasis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      ∃ d : Fin (finrank ℂ E) → ℝ, ∀ i, T (b i) = (d i : ℂ) • b i := by
  exact ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl,
    h.apply_eigenvectorBasis rfl⟩

/-!
Example 48.3. The scalar i commutes with its conjugate, although that conjugate differs from i.

Calculation. Conjugation sends i to −i. Multiplication in ℂ is commutative, so both products
agree. Their factors are different because their imaginary parts are respectively 1 and −1.
-/

theorem imaginaryScalarCommutes :
    Complex.I * star Complex.I = star Complex.I * Complex.I ∧
    star Complex.I ≠ Complex.I := by
  refine ⟨mul_comm _ _, ?_⟩
  intro h
  have k := congrArg Complex.im h
  norm_num at k

/-!
Exercise 48.4. Show that a real scalar multiplying a complex vector in the first slot can move
outside the pairing unchanged.

Hint. Conjugate a real scalar.

Solution. Conjugate linearity ordinarily conjugates the first scalar. A real number embedded
into ℂ has zero imaginary part, so conjugation fixes it. This leaves precisely the original
scalar outside.
-/

theorem realScalarPairing {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) (a : ℝ) :
    inner ℂ ((a : ℂ) • u) v = (a : ℂ)*inner ℂ u v := by
  rw [inner_smul_left, Complex.conj_ofReal]

/-!
Exercise 48.5. For two commuting Hermitian operators on a finite-dimensional complex space,
prove that their joint eigenspaces span the space.

Hint. Restrict one operator to each eigenspace of the other.

Solution. Decompose into eigenspaces of A. Commutation sends each such space into itself under
B. The restriction of B remains Hermitian and therefore has an orthonormal eigenbasis there. The
combined lists span the whole space by joint eigenvectors.
-/

theorem jointHermitianSpan {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A B : E →ₗ[ℂ] E) (a : A.IsSymmetric) (b : B.IsSymmetric)
    (h : Commute A B) :
    (⨆ r, ⨆ s, Module.End.eigenspace A r ⊓ Module.End.eigenspace B s) = ⊤ := by
  exact a.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute b h

/-!
Scope. The joint eigenspace result concerns a sum over all pairs of eigenvalues. Many individual
intersections can be zero. Commutation lets us diagonalize the second operator inside each
eigenspace of the first.

Reading note. A complex space E needs its own scalar structure. The expression (d i : ℂ) embeds
a real eigenvalue into the scalar field of the eigenvector before multiplication.
-/

/-!
### 49 · Positive operators and squared lengths

[Theory](books/Operators.pdf#page=166) · [Practice](books/Operators.pdf#page=167) · [Lean proofs](books/Operators.pdf#page=168)

A matrix assembled from squared errors should never produce a negative quadratic value. Which
operator construction guarantees this before any entries are computed?

Definition. A real operator P is positive (positive semidefinite) if it is symmetric and ⟨x,Px⟩
≥ 0 for every x. Positive definite means the inequality is strict for every nonzero x.

Reading note. Positivity permits a kernel. The zero operator is positive. Replacing a weak
inequality by a strict one would exclude many Gram operators used in least squares.

Lemma 49.1. For every real operator A in finite dimensions and vector x, ⟨x,A∗Ax⟩ equals ‖Ax‖².

Proof. Apply the adjoint relation with the output test vector Ax. Moving A∗ to the other side
leaves ⟨Ax,Ax⟩, which is the squared norm by definition.
-/

theorem gramEnergy [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) :
    ⟪x, LinearMap.adjoint A (A x)⟫ = ‖A x‖^2 := by
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-!
Theorem 49.2. For every linear operator A on a finite-dimensional real inner product space, the
Gram operator A∗A is positive.

$`\langle x,A^*Ax\rangle=\|Ax\|^2\geq0,\qquad A^*A\geq0`

Proof. The adjoint of A∗A is A∗A by reversal and involution, proving symmetry. Its quadratic
form equals ‖Ax‖² by the previous identity. This is nonnegative for every input, as required.

Symmetry alone does not determine the sign of a quadratic form. The key step is moving exactly
one copy of A through the pairing. The resulting two arguments are identical, so their inner
product cannot be negative.
-/

theorem gramPositive [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    ((LinearMap.adjoint A).comp A).IsPositive := by
  exact LinearMap.isPositive_adjoint_comp_self A

/-!
Example 49.3. For real coordinates x,y the quadratic form 2x²−2xy+y² is nonnegative.

Calculation. Write the form as x²+(x−y)² by completing the square. It is the energy of the
output (x,x−y), so both summands are nonnegative.
-/

theorem positiveEnergyPlane (x y : ℝ) :
    0 ≤ 2*x^2-2*x*y+y^2 := by
  nlinarith [sq_nonneg x, sq_nonneg (x-y)]

/-!
Exercise 49.4. Show that the sum of two positive real operators remains positive.

Hint. Add the quadratic forms.

Solution. Symmetry is preserved by addition because the inner product distributes over sums. The
quadratic form of the sum is the sum of two nonnegative real numbers at each vector.
-/

theorem positiveSum (A B : H →ₗ[ℝ] H)
    (a : A.IsPositive) (b : B.IsPositive) : (A+B).IsPositive := by
  exact a.add b

/-!
Exercise 49.5. For a finite-dimensional real operator A, prove A∗Ax = 0 iff Ax = 0.

Hint. Apply the energy identity at a vector in the Gram kernel.

Solution. If A∗Ax vanishes, the Gram energy identity gives ‖Ax‖² = 0. A zero norm implies Ax = 0. Conversely applying A∗ to zero gives zero by linearity.
-/

theorem gramZeroTest [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) :
    LinearMap.adjoint A (A x) = 0 ↔ A x = 0 := by
  constructor
  · intro h
    have e := gramEnergy A x
    simpa [h] using e.symm
  · intro h
    rw [h, map_zero]

/-!
Scope. In the real plane a quarter turn has zero pairing with its input for every vector. It
fails the symmetry test, so checking the sign of the quadratic form alone would give a
misleading answer.

Reading note. The predicate LinearMap.IsPositive combines symmetry with a nonnegative quadratic
form. In the formal term the composition (LinearMap.adjoint A).comp A applies A first.
-/

/-!
### 50 · Square roots of positive operators

[Theory](books/Operators.pdf#page=169) · [Practice](books/Operators.pdf#page=170) · [Lean proofs](books/Operators.pdf#page=171)

For the scalar 9 we can choose a nonnegative square root. Does scaling each eigendirection
separately produce a square root of an operator?

Definition. A square root of P is an operator R with R² = P. For a finite-dimensional positive
real operator, use its orthonormal eigenbasis and take the nonnegative square root of each
eigenvalue.

Reading note. Operator squaring means composition. Squaring each matrix entry separately has no
reason to agree with the matrix product unless the matrix has special structure.

Lemma 50.1. Every entry of the spectral list of a positive finite-dimensional real operator P is
nonnegative.

Proof. Pair Peᵢ with the corresponding unit eigenvector eᵢ. The result is its eigenvalue times
‖eᵢ‖², hence exactly the eigenvalue. Positivity says that this number cannot be negative.
-/

theorem positiveSpectrum [FiniteDimensional ℝ H]
    (P : H →ₗ[ℝ] H) (h : P.IsPositive) (i : Fin (finrank ℝ H)) :
    0 ≤ h.isSymmetric.eigenvalues rfl i := by
  exact h.nonneg_eigenvalues rfl i

/-!
Theorem 50.2. Every positive operator on a finite-dimensional real inner product space admits a
linear square root.

$`P\geq0\quad\Longrightarrow\quad\exists R,\quad R^2=P`

Proof. Let eᵢ be an orthonormal eigenbasis for P with eigenvalues dᵢ ≥ 0. Define R on this basis
by Reᵢ = √dᵢ eᵢ and extend linearly. Then R²eᵢ = dᵢeᵢ = Peᵢ. Equality on the basis proves R² =
P.

A basis lets us prescribe the images of its members independently. Squaring the constructed map
multiplies each chosen factor by itself. Agreement with P on the basis then suffices for
agreement on every vector by linearity.
-/

theorem positiveHasRoot [FiniteDimensional ℝ H]
    (P : H →ₗ[ℝ] H) (h : P.IsPositive) :
    ∃ R : H →ₗ[ℝ] H, R.comp R = P := by
  let b := h.isSymmetric.eigenvectorBasis rfl
  let d := h.isSymmetric.eigenvalues rfl
  let R := b.toBasis.constr ℝ (fun i => Real.sqrt (d i) • b i)
  have e (i) : R (b i) = Real.sqrt (d i) • b i :=
    b.toBasis.constr_basis ℝ _ i
  refine ⟨R, b.toBasis.ext fun i => ?_⟩
  change R (R (b i)) = P (b i)
  rw [e, map_smul R, e, smul_smul, Real.mul_self_sqrt (positiveSpectrum P h i)]
  exact (h.isSymmetric.apply_eigenvectorBasis rfl i).symm

/-!
Example 50.3. For the real map scaling coordinates by 9 and 4, verify that scaling by 3 and 2
gives a square root.

Calculation. Apply the candidate scaling twice. The first coordinate acquires the factor 3·3 = 9
and the second acquires the factor 2·2 = 4. Thus the original scaling is recovered.
-/

theorem diagonalRootExample (x y : ℝ) :
    (3*(3*x), 2*(2*y)) = (9*x, 4*y) := by
  ext <;> ring

/-!
Exercise 50.4. If a,b ≥ 0 give equal squared scales, prove a = b.

Hint. Use that both candidate scalars are nonnegative.

Solution. The equality implies (a−b)(a+b) = 0. If the first factor vanishes the result follows.
If the second vanishes, both nonnegative numbers must be zero, again giving equality.
-/

theorem nonnegativeScaleUnique (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 = b^2) : a = b := by
  exact (sq_eq_sq₀ ha hb).mp h

/-!
Exercise 50.5. Show that any linear square root R of a real operator P commutes with P.

Hint. Rewrite the composite using associativity.

Solution. Replace P by R composed with itself. In both orders, each input has R applied three
times. Associativity of composition proves the claimed equality independently of positivity.
-/

theorem rootCommutes (R P : H →ₗ[ℝ] H) (h : R.comp R = P) :
    R.comp P = P.comp R := by
  rw [← h]
  rfl

/-!
Scope. The existence statement asks for a linear square root. On a nonzero real space both the
identity and its negative square to the identity. Uniqueness would need a further restriction on
the root.

Reading note. The command Basis.constr extends chosen values on a basis to a linear map.
Basis.ext proves equality of two linear maps by testing only those basis vectors.
-/

/-!
### 51 · Isometries and unitary maps

[Theory](books/Operators.pdf#page=172) · [Practice](books/Operators.pdf#page=173) · [Lean proofs](books/Operators.pdf#page=174)

An isometry leaves every vector length unchanged. Can it alter the angle between two nonzero
vectors, or conceal a nontrivial kernel?

Definition. A linear isometry preserves every norm. A surjective linear isometry is orthogonal
over the reals and unitary over the complex numbers. Its inverse reverses the transformation
while also preserving lengths.

Reading note. An isometric embedding can miss points of the target. For instance, including a
line as the first axis in a plane preserves distances but is not onto.

Lemma 51.1. A real linear isometry of a space into itself preserves all inner products.

Proof. Recover ⟨Ux,Uy⟩ by subtracting squared lengths of Ux+Uy and Ux−Uy, then dividing by four.
Linearity and norm preservation turn these into the corresponding quantities for x and y.
-/

theorem isometryPair (U : H →ₗᵢ[ℝ] H) (x y : H) :
    ⟪U x, U y⟫ = ⟪x, y⟫ := by
  exact U.inner_map_map x y

/-!
Theorem 51.2. A bounded linear map U on a real Hilbert space preserves every length iff U∗U = I.

$`\forall x,\ \|Ux\|=\|x\|\quad\Longleftrightarrow\quad U^*U=I`

Proof. Preserved lengths give preserved pairings by polarization. Moving the first operator
through the pairing gives ⟨x,U∗Uy⟩ = ⟨x,y⟩ for all x,y, forcing U∗U = I. Conversely this
identity gives equal squared lengths by taking y = x.

Preserving all lengths preserves the lengths of sums and differences. The real polarization
identity therefore recovers every pairing. Transport one copy of U through the pairing and test
against arbitrary vectors to recover the identity operator.
-/

theorem isometryAdjointTest [CompleteSpace H] (U : H →L[ℝ] H) :
    (∀ x, ‖U x‖ = ‖x‖) ↔ (ContinuousLinearMap.adjoint U).comp U = 1 := by
  exact ContinuousLinearMap.norm_map_iff_adjoint_comp_self U

/-!
Example 51.3. Verify norm preservation for the plane rotation (x,y) ↦ ((3x−4y)/5,(4x+3y)/5) by
comparing squared norms.

Calculation. Expand the squared coordinates. The mixed terms cancel, leaving (9+16)x²/25 plus
(16+9)y²/25. This gives the original squared norm x²+y² for every pair.
-/

theorem planeRotationEnergy (x y : ℝ) :
    ((3*x-4*y)/5)^2 + ((4*x+3*y)/5)^2 = x^2+y^2 := by
  ring

/-!
Exercise 51.4. Prove that a real linear isometry preserves the distance between any two inputs.

Hint. Apply the isometry to a difference.

Solution. The image difference Ux−Uy is U(x−y) by linearity. The norm of this vector equals
‖x−y‖ by the defining property of the isometry.
-/

theorem isometryDistance (U : H →ₗᵢ[ℝ] H) (x y : H) :
    ‖U x-U y‖ = ‖x-y‖ := by
  rw [← map_sub, U.norm_map]

/-!
Exercise 51.5. Prove that the adjoint of a surjective linear isometry U of a real Hilbert space
is its inverse.

Hint. Compare the defining adjoint equation with the inverse relation.

Solution. Every y can be written Uv with v = U⁻¹y. Then ⟨Ux,y⟩ = ⟨Ux,Uv⟩ = ⟨x,v⟩. The defining
property uniquely identifies U⁻¹ as the adjoint.
-/

theorem unitaryInverseAdjoint [CompleteSpace H] (U : H ≃ₗᵢ[ℝ] H) :
    ContinuousLinearMap.adjoint (U.toContinuousLinearEquiv : H →L[ℝ] H) =
      (U.symm.toContinuousLinearEquiv : H →L[ℝ] H) := by
  exact U.adjoint_eq_symm

/-!
Scope. On square-summable real sequences, putting a zero in front preserves length. Its adjoint
drops the first entry. Applying these maps in reverse order loses that entry, so the two
products differ.

Reading note. LinearIsometry encodes length preservation, while LinearIsometryEquiv also
includes an inverse. The main criterion starts from a continuous linear map and recognizes when
it preserves lengths.
-/

/-!
### 52 · QR and Cholesky factorizations

[Theory](books/Operators.pdf#page=175) · [Practice](books/Operators.pdf#page=176) · [Lean proofs](books/Operators.pdf#page=177)

An orthonormal basis adapted to a list of columns can simplify the entire matrix. Why do the
coefficients below the diagonal disappear?

Definition. For square real data, QR represents each column in an orthonormal basis Q with upper
triangular coefficient matrix R. Cholesky seeks a triangular factor R with A = RᵀR for a
positive definite A.

Reading note. A dependent input column produces a zero Gram–Schmidt residual. A completed
orthonormal basis still yields a triangular coefficient matrix, although R may then be singular.

Lemma 52.1. For real columns v and an orthonormal basis b with the same finite indexing, the
coefficients ⟨bᵢ,vⱼ⟩ reconstruct column j.

Proof. Apply the orthonormal coordinate expansion separately to vⱼ. Pairing with each basis
vector reads off that coordinate, and weighting the basis vectors by those numbers reconstructs
the column.
-/

theorem qrExpansion {r : ℕ} (b : OrthonormalBasis (Fin r) ℝ H)
    (v : Fin r → H) (j : Fin r) :
    ∑ i, ⟪b i, v j⟫ • b i = v j := by
  exact orthogonalCoordinates b (v j)

/-!
Theorem 52.2. For r real vectors in dimension r, an orthonormal basis exists in which column i
has zero coefficients at all later indices j > i.

$`v_j=\sum_i R_{ij}q_i,\qquad i>j\ \Longrightarrow\ R_{ij}=0`

Proof. Run Gram–Schmidt in column order. Keep the nonzero normalized residuals at their original
indices. Fill discarded positions by completing these vectors to an orthonormal basis. Each
original column belongs to the span of retained residuals through its own index, hence has no
later component.

A zero residual means the column already lies in the preceding span. When completing the
orthogonal family, add missing directions perpendicular to all nonzero residuals. Every column
remains a combination of directions with indices no larger than its own.
-/

theorem qrTriangularBasis [FiniteDimensional ℝ H] {r : ℕ}
    (h : finrank ℝ H = r) (v : Fin r → H) :
    ∃ b : OrthonormalBasis (Fin r) ℝ H,
      ∀ i j : Fin r, i < j → ⟪b j, v i⟫ = 0 := by
  have k : finrank ℝ H = Fintype.card (Fin r) := by simpa using h
  exact ⟨InnerProductSpace.gramSchmidtOrthonormalBasis k v,
    fun _ _ hij =>
      InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular k v hij⟩

/-!
Example 52.3. With orthonormal directions e,f, find the coefficients of the second column 2e+5f
along these directions.

Calculation. Pairing with e gives 2⟨e,e⟩+5⟨e,f⟩ = 2. Pairing with f kills the first term
instead, leaving 5. Thus the second column of R is (2,5).
-/

theorem qrColumnExample (e f : H) (u : ‖e‖ = 1) (v : ‖f‖ = 1)
    (h : ⟪e, f⟫ = 0) :
    ⟪e, (2:ℝ) • e+(5:ℝ) • f⟫ = 2 ∧ ⟪f, (2:ℝ) • e+(5:ℝ) • f⟫ = 5 := by
  have k : ⟪f, e⟫ = 0 := (real_inner_comm _ _).trans h
  simp [inner_add_right, real_inner_smul_right, u, v, h, k]

/-!
Exercise 52.4. For real square matrices Q,R satisfying QᵀQ = I, prove (QR)ᵀ(QR) = RᵀR.

Hint. Substitute QR into the Gram product.

Solution. Transpose the product and reassociate the four factors so that Qᵀ and Q are adjacent.
Substitute the identity and simplify. No invertibility of R is needed.
-/

theorem qrGram {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (h : Qᵀ*Q = 1) : (Q*R)ᵀ*(Q*R) = Rᵀ*R := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
    h, Matrix.one_mul]

/-!
Exercise 52.5. Verify that the upper triangular matrix R with rows (2,1) and (0,3) satisfies RᵀR
= \[\[4,2\],\[2,10\]\].

Hint. Multiply the proposed triangular factor by its transpose in the specified order.

Solution. The diagonal entries of the Gram matrix are the squared column lengths, 4 and 1+9 = 10. The two off-diagonal entries are the column dot product 2.
-/

theorem choleskyPlane :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;0,3]
    Rᵀ * R = !![4,2;2,10] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Scope. The basis theorem treats as many input columns as ambient dimensions. The last exercise
checks one Cholesky factor by multiplication. It does not construct such a factor for an
arbitrary positive matrix.

Reading note. The equality h matches the ambient dimension to the number of columns. A
coordinate of v i along the later basis vector b j vanishes when i < j.
-/

/-!
### 53 · Singular directions and their lengths

[Theory](books/Operators.pdf#page=178) · [Practice](books/Operators.pdf#page=179) · [Lean proofs](books/Operators.pdf#page=180)

A rectangular map cannot generally be diagonalized as an endomorphism. Is there still a choice
of perpendicular input directions whose images remain perpendicular?

Definition. For a real linear map A between finite-dimensional inner product spaces, choose an
orthonormal eigenbasis b of A∗A. The singular values are the nonnegative square roots of its
eigenvalues, equivalently the lengths ‖Abᵢ‖.

Reading note. An image of length zero has no direction to normalize. Keep that input in the
right basis, but omit its zero contribution when listing left singular vectors.

Lemma 53.1. For a finite-dimensional real map A, if A∗Ay = dy, then ⟨Ax,Ay⟩ = d⟨x,y⟩ for every
x.

Proof. Move the first occurrence of A through the pairing. The resulting second argument A∗Ay
equals dy. Linearity in that argument brings d outside, leaving the original input pairing.
-/

theorem gramImagePair {D : Type} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ H] [FiniteDimensional ℝ D]
    (A : H →ₗ[ℝ] D) (x y : H) (d : ℝ)
    (h : LinearMap.adjoint A (A y) = d • y) : ⟪A x, A y⟫ = d*⟪x, y⟫ := by
  rw [← LinearMap.adjoint_inner_right, h, real_inner_smul_right]

/-!
Theorem 53.2. For any linear map between finite-dimensional real inner product spaces, some
orthonormal input basis has pairwise perpendicular images.

$`A^*A b_j=\lambda_j b_j\quad\Longrightarrow\quad\langle Ab_i,Ab_j\rangle=\lambda_j\delta_{ij}`

Proof. Even for different source and target spaces, ⟨A∗Ax,y⟩=⟨Ax,Ay⟩=⟨x,A∗Ay⟩. Thus A∗A is
symmetric. Apply the real spectral theorem to choose an orthonormal eigenbasis b. For distinct
indices the preceding lemma gives ⟨Abᵢ,Abⱼ⟩ = dⱼ⟨bᵢ,bⱼ⟩ = 0, even when an image vanishes.

The adjoint converts a comparison of two output vectors into an input pairing. Since the second
input is a Gram eigenvector, only a scalar remains. Off-diagonal pairings vanish, and diagonal
pairings reveal the squared output lengths.
-/

theorem singularInputBasis {D : Type} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ H] [FiniteDimensional ℝ D]
    (A : H →ₗ[ℝ] D) : ∃ b : OrthonormalBasis (Fin (finrank ℝ H)) ℝ H,
      ∀ i j, i ≠ j → ⟪A (b i), A (b j)⟫ = 0 := by
  have p := LinearMap.isPositive_adjoint_comp_self A
  obtain ⟨b,d,h⟩ := realSpectralBasis _ p.isSymmetric
  refine ⟨b, fun i j hij => ?_⟩
  rw [gramImagePair A (b i) (b j) (d j) (h j),
    b.orthonormal.inner_eq_zero hij, mul_zero]

/-!
Example 53.3. Verify the two scalar equalities √((−5)²) = 5 and √(2²) = 2 over the reals.

Calculation. Squaring gives 25 and 4. The square root selects the nonnegative numbers 5 and 2.
For the real diagonal map with entries −5 and 2, these are the lengths of its perpendicular
coordinate images and hence its singular values.
-/

theorem signedDiagonalLengths :
    Real.sqrt ((-5 : ℝ)^2) = 5 ∧ Real.sqrt (2^2) = 2 := by
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  norm_num

/-!
Exercise 53.4. For a finite-dimensional real operator A and unit input x with A∗Ax = dx, prove
‖Ax‖² = d.

Hint. Pair with the input eigenvector.

Solution. Set both arguments of the image pairing formula equal to x. The output self-pairing is
its squared length, while the input self-pairing is one. Thus only d remains.
-/

theorem singularLengthFormula [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) (d : ℝ) (u : ‖x‖ = 1)
    (h : LinearMap.adjoint A (A x) = d • x) : ‖A x‖^2 = d := by
  simpa only [real_inner_self_eq_norm_sq, u, one_pow, mul_one] using
    gramImagePair A x x d h

/-!
Exercise 53.5. Show that the singular scale of a unit Gram eigenvector is zero iff its
eigenvalue is zero.

Hint. Test the squared length of its image against zero.

Solution. The preceding result identifies the eigenvalue with the square of the image length. A
real square is zero exactly when its base is zero, proving both implications.
-/

theorem vanishingSingularScale [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) (d : ℝ) (u : ‖x‖ = 1)
    (h : LinearMap.adjoint A (A x) = d • x) : ‖A x‖ = 0 ↔ d = 0 := by
  rw [← singularLengthFormula A x d u h]
  simp

/-!
Scope. An orthonormal basis of the domain can be longer than a basis of the target. Each nonzero
image in this construction is perpendicular to the others, so their number cannot exceed the
target dimension.

Reading note. The symbol D names an independent output space. The expression (LinearMap.adjoint
A).comp A acts on H, so the real spectral theorem needs no assumption that H and D have equal
dimensions.
-/

/-!
### 54 · Singular value decomposition

[Theory](books/Operators.pdf#page=181) · [Practice](books/Operators.pdf#page=182) · [Lean proofs](books/Operators.pdf#page=183)

Once perpendicular input directions have perpendicular images, the map splits into independent
stretches. How can we reconstruct every output while avoiding division by zero?

Definition. Use a right orthonormal basis b with perpendicular images. Put σᵢ = ‖Abᵢ‖ and uᵢ =
Abᵢ/σᵢ for σᵢ positive. In the compact SVD omit zero terms, or represent their directions by
zero for summation.

Reading note. Only the left vectors with positive singular values belong to the orthonormal
family. The formal sum uses the zero vector in every inactive slot.

Lemma 54.1. Every real vector y equals its length times its normalized direction, using
direction zero at the zero vector.

Proof. If y vanishes, both sides vanish. Otherwise its norm is nonzero, so multiplying by the
norm cancels its reciprocal and leaves the original vector unchanged.
-/

theorem restoreDirection (y : H) : ‖y‖ • (‖y‖⁻¹ • y) = y := by
  by_cases h : y = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-!
Theorem 54.2. Every linear map A between finite-dimensional real inner product spaces admits an
orthonormal basis b of the domain with perpendicular images and the displayed SVD expansion,
using zero inactive directions.

$`Ax=\sum_i \sigma_i\langle b_i,x\rangle u_i,\qquad \sigma_i=\|Ab_i\|`

Proof. Choose b by the singular input basis theorem. Apply A to the coordinate expansion of x,
using linearity across the finite sum. For each image use the preceding restoration identity,
then collect the scalar coefficient and length. Orthogonality follows from the basis choice.

Expand x in the right basis and apply A term by term. Nonzero images contribute their length
times a unit vector. Zero images contribute nothing. Scaling preserves orthogonality between
distinct images, so the active left vectors are orthonormal.
-/

theorem compactSingularExpansion {D : Type} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ H] [FiniteDimensional ℝ D]
    (A : H →ₗ[ℝ] D) : ∃ b : OrthonormalBasis (Fin (finrank ℝ H)) ℝ H,
      (∀ i j, i ≠ j → ⟪A (b i), A (b j)⟫ = 0) ∧
      ∀ x, A x = ∑ i, (‖A (b i)‖ * ⟪b i, x⟫) •
        (‖A (b i)‖⁻¹ • A (b i)) := by
  obtain ⟨b,h⟩ := singularInputBasis A
  refine ⟨b,h,fun x => ?_⟩
  have e := congrArg A (orthogonalCoordinates b x)
  rw [map_sum] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, mul_comm, SemigroupAction.mul_smul, restoreDirection]

/-!
Example 54.3. Write the planar output (4x,0) as a single singular contribution using the first
coordinate direction.

Calculation. The two input directions have images (4,0) and (0,0). Only the first survives. Its
scale is four, its input coefficient x, and its unit output direction (1,0).
-/

theorem rankOneOutput (x : ℝ) : (4*x, (0:ℝ)) = (4*x) • ((1:ℝ), (0:ℝ)) := by
  simp

/-!
Exercise 54.4. For a nonzero real vector y, prove that its normalized direction has length one.

Hint. Take the norm after rescaling.

Solution. The norm of a scalar multiple is the absolute scalar times the norm. Since ‖y‖ is
positive, its reciprocal is positive as well, and the product equals one.
-/

theorem activeDirectionUnit (y : H) (h : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-!
Exercise 54.5. Prove that normalizing two perpendicular nonzero real vectors preserves
perpendicularity. The zero convention also works if a vector vanishes.

Hint. Pull each scalar outside the pairing and use perpendicularity.

Solution. By bilinearity the new pairing is the original one multiplied by two reciprocal
lengths. Its value is zero because the original pairing is zero, without needing cancellation.
-/

theorem normalizedPerpendicular (u v : H) (h : ⟪u, v⟫ = 0) :
    ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫ = 0 := by
  rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

/-!
Scope. The expansion uses one term per input basis vector. Its coefficients need no particular
order. If the range is a proper subspace of the target, completing the output directions to a
basis takes an extra step.

Reading note. Lean defines the reciprocal of zero as zero. The normalization identity handles
the zero case separately and uses scalar cancellation only when the norm is nonzero.
-/

/-!
### 55 · Operator norm and truncation

[Theory](books/Operators.pdf#page=184) · [Practice](books/Operators.pdf#page=185) · [Lean proofs](books/Operators.pdf#page=186)

Suppose a plane map stretches two perpendicular directions by different amounts. If one
direction must be discarded, how much worst-case error is unavoidable?

Definition. For a bounded linear map A, the operator norm is the smallest nonnegative C such
that ‖Ax‖ ≤ C‖x‖ for every x. In the plane model A = diag(a,b), assume a ≥ b ≥ 0. A competing
plane map of rank at most one has a nonzero kernel.

Reading note. The lower bound uses a unit vector killed by the competitor, which need not be a
coordinate vector. The proof below treats the two-dimensional diagonal model.

Lemma 55.1. A bounded linear operator A on a real inner product space satisfies ‖Ax‖ ≤ ‖A‖ ‖x‖
for each vector x.

Proof. If x vanishes, both sides vanish. Otherwise normalize x to length one. Its image has norm
at most the supremum over the unit ball. Rescaling gives the inequality.
-/

theorem operatorNormEnvelope (A : H →L[ℝ] H) (x : H) :
    ‖A x‖ ≤ ‖A‖ * ‖x‖ := by
  exact A.le_opNorm x

/-!
Theorem 55.2. If a ≥ b ≥ 0 and a planar matrix B kills a unit vector (x,y), its squared error
against diag(a,b) there is at least b².

$`\|Ax-Bx\|^2=a^2x_1^2+b^2x_2^2\geq b^2,\qquad Bx=0,\quad\|x\|=1`

Proof. The competitor contributes zero at this vector. Subtract b²(x²+y²) from the squared
output length. The remaining quantity is (a²−b²)x², nonnegative because a ≥ b ≥ 0. Use x²+y² = 1
to conclude.

For rank at most one, rank–nullity supplies a nonzero null vector. Normalize it and evaluate the
error there. The second exercise proves the matching upper bound by retaining the first
coordinate direction. Together these identify the optimal error b.
-/

theorem planarTruncationLower (a b p q r s x y : ℝ)
    (h : b ≤ a) (k : 0 ≤ b) (u : x^2+y^2 = 1)
    (h₁ : p*x+q*y = 0) (h₂ : r*x+s*y = 0) :
    b^2 ≤ (a*x-(p*x+q*y))^2 + (b*y-(r*x+s*y))^2 := by
  rw [h₁, h₂, sub_zero, sub_zero]
  have e : 0 ≤ a^2-b^2 := by nlinarith
  nlinarith [mul_nonneg e (sq_nonneg x), congrArg (b^2 * ·) u]

/-!
Example 55.3. For diag(7,2), keeping only the first stretch gives squared error four on the
second unit vector.

Calculation. The full map sends (0,1) to (0,2). The retained first stretch sends it to (0,0).
Squaring the difference coordinates and adding gives four, so the error length is two.
-/

theorem discardedAxisExample : (7*0-7*0 : ℝ)^2 + (2*1-0)^2 = 4 := by
  norm_num

/-!
Exercise 55.4. Show that on the unit circle the squared output of diag(a,b) is at most a² when a
≥ b ≥ 0.

Hint. Compare each squared stretch with a².

Solution. Replace b²y² by its upper bound a²y². Adding the first coordinate square gives
a²(x²+y²) = a². Equality occurs on the first coordinate axis.
-/

theorem planarStretchUpper (a b x y : ℝ) (h : b ≤ a) (k : 0 ≤ b)
    (u : x^2+y^2 = 1) : (a*x)^2 + (b*y)^2 ≤ a^2 := by
  have e : 0 ≤ a^2-b^2 := by nlinarith
  nlinarith [mul_nonneg e (sq_nonneg y), congrArg (a^2 * ·) u]

/-!
Exercise 55.5. For any real a,b, show that discarding the second output of diag(a,b) costs at
most b² in squared error on unit inputs.

Hint. Observe that the discarded coordinate has magnitude at most one.

Solution. The first coordinate error is zero. The remaining square is b²y², at most b² because
the unit condition gives y² = 1−x² ≤ 1 and b² is nonnegative.
-/

theorem planarTruncationUpper (a b x y : ℝ) (u : x^2+y^2 = 1) :
    (a*x-a*x)^2 + (b*y-0)^2 ≤ b^2 := by
  have e : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg b)]

/-!
Scope. If a = b, the lower bound is attained at every unit vector killed by the competitor. If a > b, equality at such a vector requires x = 0 because the excess is (a² − b²)x².

Reading note. The coefficients p,q,r,s describe the two rows of B. The hypotheses u, h₁ and h₂
encode a unit kernel witness directly, so the calculation can be checked using real arithmetic.
-/

/-!
### 56 · Polar factors and volume change

[Theory](books/Operators.pdf#page=187) · [Practice](books/Operators.pdf#page=188) · [Lean proofs](books/Operators.pdf#page=189)

A planar map can stretch, rotate and reverse orientation. Which features affect the size of the
image of a unit square, and which only change its position or orientation?

Definition. A polar factorization has the form A = UP with P positive and U orthogonal in the
real square case. For a square SVD the volume factor is the absolute determinant, equal to the
product of nonnegative singular scales.

Reading note. A zero scale collapses the image into lower dimension. The volume formula still
holds. In the polar model the isometric action on a collapsed direction need not be unique.

Lemma 56.1. For any square real matrix Q with QᵀQ = I, its determinant has absolute value one.

Proof. Apply the determinant to the matrix equality. Transposition leaves it unchanged and
multiplication multiplies determinants. Thus det(Q)² = 1. Both real roots have absolute value
one.
-/

theorem orthogonalVolume {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ)
    (h : Qᵀ*Q = 1) : |Q.det| = 1 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
  nlinarith [sq_abs Q.det, abs_nonneg Q.det]

/-!
Theorem 56.2. If A = Q diag(s) R with square real orthogonal Q,R and nonnegative scales, then
|det A| equals their product.

$`|\det(Q\,\operatorname{diag}(s)\,R)|=\prod_i s_i,\qquad Q^TQ=R^TR=I,\quad s_i\geq0`

Proof. Multiply the three determinants. Each orthogonal determinant has absolute value one by
the lemma. The middle determinant is the product of the diagonal entries. It is nonnegative, so
taking the absolute value leaves that product unchanged.

For a square orthogonal matrix Q, taking determinants in QᵀQ = I gives det(Q)² = 1. Its
determinant can change a sign but contributes unit magnitude. After removing both orthogonal
factors, only the diagonal scales remain.
-/

theorem singularVolumeProduct {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (s : Fin r → ℝ) (h : Qᵀ*Q = 1) (k : Rᵀ*R = 1)
    (p : ∀ i, 0 ≤ s i) : |(Q * Matrix.diagonal s * R).det| = ∏ i, s i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
    abs_mul, orthogonalVolume Q h, orthogonalVolume R k, one_mul, mul_one]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => p i)

/-!
Example 56.3. For a planar diagonal map with signed scales −3 and 5, find the absolute
determinant.

Calculation. The determinant of a diagonal matrix is the product of its diagonal entries. The
result is −15. The negative sign records orientation reversal, while the area factor is 15.
-/

theorem planeAreaFactor :
    |(!![-3,0;0,5] : Matrix (Fin 2) (Fin 2) ℝ).det| = 15 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 56.4. Factor the map (x,y) ↦ (−3x,5y) as nonnegative coordinate scaling followed by
reflection of the first coordinate.

Hint. Separate the reflection from the stretch.

Solution. First stretch by three and five to get (3x,5y). Reflection sends (u,v) to (−u,v),
producing (−3x,5y). The scaling has positive diagonal entries and the reflection preserves
squared lengths.
-/

theorem planePolarFactors (x y : ℝ) :
    (fun p : ℝ × ℝ => (-p.1, p.2)) (3*x,5*y) = (-3*x,5*y) := by
  simp

/-!
Exercise 56.5. Under the square orthogonal factor hypotheses, prove that a zero diagonal scale
forces the determinant to vanish.

Hint. Use the nonnegative product and a zero factor.

Solution. The determinant magnitude equals the product of the nonnegative singular scales. A
zero factor makes this product zero. A real number with zero absolute value is zero.
-/

theorem collapsedVolume {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (s : Fin r → ℝ) (h : Qᵀ*Q = 1) (k : Rᵀ*R = 1)
    (p : ∀ i, 0 ≤ s i) (j : Fin r) (z : s j = 0) :
    (Q * Matrix.diagonal s * R).det = 0 := by
  apply abs_eq_zero.mp
  rw [singularVolumeProduct Q R s h k p]
  exact Finset.prod_eq_zero (Finset.mem_univ j) z

/-!
Scope. The orthogonal factors are inputs to the determinant formula. For signed diagonal entries
the absolute determinant is the product of their absolute values. Nonnegativity lets us drop
those absolute values.

Reading note. Matrix.diagonal s builds the diagonal matrix of a finite family. The proof
combines multiplicativity of det, the scalar absolute product rule, and the formula for a
diagonal determinant.
-/

/-!
### Workshop 7 · Can the Gram operator lose information?

[Workshop in print](books/Operators.pdf#page=254) · [Revision paper](books/Operators.pdf#page=190)

Prerequisites. Lessons 15, 45 and 49.

Exercise 7.6. For a linear operator A on a finite-dimensional real inner product space, show
that applying the adjoint to the output of A preserves the kernel. Establish equality of the two
subspaces.

Hint. Choose one arbitrary input. Translate each membership test into a zero equation.

Solution. Let x be in the kernel of the composite. Pair the equation A∗(Ax)=0 with x. The
adjoint identity makes the left pairing equal to the squared norm of Ax. Its vanishing forces
Ax=0. Conversely, if Ax=0 then applying the linear map A∗ gives zero. Membership therefore
agrees for every x.

Scope. Equality of kernels concerns exact loss of information. The maps can still have different
scales. For A twice the identity the composite multiplies each vector by four.
-/

theorem gramKernel [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    LinearMap.ker ((LinearMap.adjoint A).comp A) = LinearMap.ker A := by
  ext x
  exact gramZeroTest A x

/-!
## 8. Generalized eigenvectors and trace

[Chapter 8 in print](books/Operators.pdf#page=191)

A shear can lack a basis of eigenvectors. Allow several applications of the shifted operator
before testing for zero. The resulting layers record how far a direction is from an eigenspace.

Prerequisites. Powers of operators, polynomial division and invariant subspaces.
-/

/-!
### 57 · Kernels that stop growing

[Theory](books/Operators.pdf#page=192) · [Practice](books/Operators.pdf#page=193) · [Lean proofs](books/Operators.pdf#page=194)

Iterating a map can kill more vectors at each step. How many times can the kernel grow before
every vector that will ever vanish has already vanished?

Definition. Put D = T−λI and Gₖ = ker Dᵏ, starting at k = 0. The generalized eigenspace G is the
union of the Gₖ. A generalized eigenvector must be nonzero.

Reading note. The order k and the scalar λ play separate roles. At order zero the power is the
identity even when λ is zero.

Lemma 57.1. Every vector in the kernel of Dᵏ is in the kernel of D to the next power.

Proof. Write the next power as D times Dᵏ. Its value at the given vector is D applied to zero. A
linear map sends zero to zero, proving the inclusion.
-/

theorem shiftedKernelStep (D : End K V) (k : ℕ) :
    LinearMap.ker (D^k) ≤ LinearMap.ker (D^(k+1)) := by
  intro v hv
  rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp,
    LinearMap.mem_ker.mp hv, map_zero]

/-!
Theorem 57.2. Let V have dimension d. For any λ and every integer k ≥ d, the order-k generalized
eigenspace equals the order-d one.

$`G_k=\ker (T-\lambda I)^k=G_d\quad(k\ge d,\ d=\dim V)`

Proof. The increasing chain starts at dimension zero. A strict step increases dimension by at
least one, so either equality occurs earlier and persists or the chain has reached all of V at
step d. In both cases subsequent steps change nothing.

If two consecutive kernels agree, apply D to a vector in the next kernel. Its image belongs to
the common kernel, so the vector itself belongs to the preceding kernel. Repeating this argument
prevents a later restart.
-/

theorem shiftedStability [FiniteDimensional K V] (T : End K V) (a : K)
    (k : ℕ) (h : finrank K V ≤ k) :
    T.genEigenspace a k = T.genEigenspace a (finrank K V) := by
  exact T.genEigenspace_eq_genEigenspace_finrank_of_le a h

/-!
Example 57.3. Describe the vectors of G₁ using only T and λ.

Calculation. Subtracting λv from Tv gives zero exactly when Tv = λv. This is the ordinary
eigenspace test and includes the zero vector, whether or not λ is an eigenvalue.
-/

theorem firstLayer (T : End K V) (a : K) (v : V) :
    v ∈ T.genEigenspace a 1 ↔ T v = a • v := by
  exact Module.End.mem_genEigenspace_one

/-!
Exercise 57.4. Identify G₀ for every operator and scalar.

Hint. Use the zeroth power first.

Solution. A vector belongs to this layer when its image under the identity vanishes. The only
possible vector is zero, so this layer is the zero subspace.
-/

theorem zeroLayer (T : End K V) (a : K) : T.genEigenspace a 0 = ⊥ := by
  exact Module.End.genEigenspace_zero

/-!
Exercise 57.5. If T and S commute, prove that S sends each finite layer of T into itself.

Hint. For the last question, commute the second map past each factor of the power.

Solution. S commutes with T−λI by distributivity, hence with its kth power by induction.
Applying that power to Sv gives S applied to zero for every v in the layer.
-/

theorem commutingLayer (T S : End K V) (h : Commute T S) (a : K) (k : ℕ) :
    Set.MapsTo S (T.genEigenspace a k) (T.genEigenspace a k) := by
  exact Module.End.mapsTo_genEigenspace_of_comm h a k

/-!
Scope. Why does equality of two consecutive kernels persist? If the next power also kills x,
then Dx lies in the larger of the two equal kernels. It therefore lies in the smaller one,
moving x back one layer.

Reading note. In genEigenspace the order belongs to the extended naturals. A finite index is
coerced automatically. maxGenEigenspace denotes the union over finite orders.
-/

/-!
### 58 · Nilpotence and finite inverses

[Theory](books/Operators.pdf#page=195) · [Practice](books/Operators.pdf#page=196) · [Lean proofs](books/Operators.pdf#page=197)

A nilpotent operator can be large on a chosen input even though enough iterations eventually
annihilate every vector. The finite geometric identity detects the effect of this termination.

Definition. N is nilpotent if Nᵏ = 0 for some natural k. The smallest positive such k is the
nilpotency index on a nonzero space. The same power must work for all inputs.

Reading note. The zero operator on a nonzero space has zero as an eigenvalue. The
zero-dimensional space has no eigenvectors at all.

Lemma 58.1. A nilpotent operator over a field has no eigenvalue other than zero.

Proof. An eigenvector v for a scalar a satisfies Nᵏv = aᵏv. Choose a power killing N. Since v is
nonzero, aᵏ = 0. A field has no nonzero nilpotent scalars, hence a = 0.
-/

theorem nilEigenZero (N : End K V) (a : K) (h : IsNilpotent N)
    (e : N.HasEigenvalue a) : a = 0 := by
  exact (e.isNilpotent_of_isNilpotent h).eq_zero

/-!
Theorem 58.2. If N is nilpotent, then I−N is invertible.

$`N^k=0,\quad k\ge1\quad\Longrightarrow\quad I-N\ \text{is invertible}`

Proof. Choose a positive k with Nᵏ = 0. Multiply the sum of the powers from zero through k−1 by
I−N. Adjacent terms cancel, leaving I−Nᵏ = I. Multiplication in the opposite order gives the
same identity.

The cancellation happens in the algebra of operators. Although arbitrary operators may fail to
commute, powers of one operator always commute. The same geometric sum therefore supplies both a
left and a right inverse.
-/

theorem nilFiniteInverse (N : End K V) (h : IsNilpotent N) : IsUnit (1-N) := by
  exact h.isUnit_one_sub

/-!
Example 58.3. For N² = 0 compute (I−N)(I+N).

Calculation. Distribute both factors. The linear terms cancel, leaving I−N². Substitution of the
given square yields the identity, so the geometric sum stops after just two terms.
-/

theorem nilSquareInverse (N : End K V) (h : N^2 = 0) : (1-N)*(1+N) = 1 := by
  calc
    _ = 1-N^2 := by noncomm_ring
    _ = 1 := by rw [h, sub_zero]

/-!
Exercise 58.4. Prove that I+N is invertible whenever N is nilpotent.

Hint. For the positive sign, replace N by −N.

Solution. If Nᵏ = 0 then (−N)ᵏ = (−1)ᵏNᵏ = 0. Apply the previous argument to −N and simplify the
subtraction of a negative operator.
-/

theorem nilPlusUnit (N : End K V) (h : IsNilpotent N) : IsUnit (1+N) := by
  exact h.isUnit_one_add

/-!
Exercise 58.5. For a d-dimensional space, prove N is nilpotent exactly when its characteristic
polynomial is Xᵈ.

Hint. For the polynomial test, use the characteristic polynomial as an annihilating polynomial.

Solution. For nilpotent N, adapt a basis to the increasing kernels. N carries each layer into
the previous one, so its matrix is strictly upper triangular and its characteristic polynomial
is Xᵈ. Conversely, in positive dimension expand (XI−N)adj(XI−N)=XᵈI. The leading adjugate
coefficient is I, each lower one is N times the preceding one, and the constant equation gives
Nᵈ=0. In dimension zero N=0.
-/

theorem nilCharTest [FiniteDimensional K V] (N : End K V) :
    IsNilpotent N ↔ N.charpoly = Polynomial.X ^ finrank K V := by
  exact LinearMap.isNilpotent_iff_charpoly N

/-!
Scope. The inverse of I − N uses a finite sum. If N³ = 0, multiplying I + N + N² on either side
by I − N leaves I − N³ = I. No convergence argument or dimension bound enters this calculation.

Reading note. IsUnit (1−N) packages a two-sided inverse in the endomorphism ring. A witness for
IsNilpotent is a natural exponent together with an equality of operators.
-/

/-!
### 59 · Generalized eigenspace decomposition

[Theory](books/Operators.pdf#page=198) · [Practice](books/Operators.pdf#page=199) · [Lean proofs](books/Operators.pdf#page=200)

An operator with too few eigenvectors may still split the whole space into invariant pieces. In
finite dimension, subtracting the eigenvalue on each piece leaves a nilpotent operator.

Definition. Write G(a) for the union of the kernels of (T−aI)ᵏ. A direct sum means every vector
is a finite sum of vectors from these spaces, uniquely determined component by component.

Reading note. The spanning conclusion needs a splitting hypothesis. A real quarter-turn has no
real eigenvalue on the plane. Algebraic closure guarantees splitting for every operator.

Lemma 59.1. The generalized eigenspaces of any operator over a field form an independent family.

Proof. In a finite relation pick powers killing the individual components. To isolate the
a-component, apply the product of all the other powers. It kills the remaining components. The
product is coprime to the a-power, so the Bézout identity forces the a-component to vanish too.
-/

theorem primaryPiecesIndependent (T : End K V) : iSupIndep T.maxGenEigenspace := by
  exact T.independent_maxGenEigenspace

/-!
Theorem 59.2. Over an algebraically closed field, a finite-dimensional V is the direct sum of
all the generalized eigenspaces of T.

$`V=\bigoplus_{\lambda\in K}G(\lambda)\quad(K\ \text{algebraically closed},\ \dim V<\infty)`

Proof. Factor the minimal polynomial into powers of distinct linear factors. For each power omit
it from the product. These complementary products share no root, so repeated division gives a
Bézout combination equal to one. Evaluate at T and apply to a vector. Each resulting term is
killed by the omitted power since the full product annihilates T. The lemma gives uniqueness.
The zero space is immediate.

For each distinct root a take qₐ to be the product of all other primary factors. No root is
common to all these products. Back-substitution in the Euclidean algorithm gives a combination
of the qₐ equal to one. Multiplying the a-term by its omitted factor restores the full
annihilator, so that component lies in G(a).
-/

theorem primarySplitting [IsAlgClosed K] [FiniteDimensional K V] (T : End K V) :
    iSupIndep T.maxGenEigenspace ∧ (⨆ a, T.maxGenEigenspace a) = ⊤ := by
  exact ⟨primaryPiecesIndependent T, T.iSup_maxGenEigenspace_eq_top⟩

/-!
Example 59.3. Show that the ordinary eigenspace for a is contained in G(a).

Calculation. Every ordinary eigenvector is killed by one application of T−aI. The same is true
of zero. Since order one is among the finite orders, this proves containment.
-/

theorem ordinaryInside (T : End K V) (a : K) :
    T.eigenspace a ≤ T.maxGenEigenspace a := by
  exact Module.End.eigenspace_le_maxGenEigenspace

/-!
Exercise 59.4. Express G(a) as just one layer, assuming dim V = d is finite.

Hint. Use order one for ordinary eigenvectors.

Solution. Every finite layer with index at most d lies inside the dth by monotonicity. Later
ones equal that layer by stabilization. The union therefore equals the dth layer itself.
-/

theorem primaryAtDimension [FiniteDimensional K V] (T : End K V) (a : K) :
    T.maxGenEigenspace a = T.genEigenspace a (finrank K V) := by
  exact T.maxGenEigenspace_eq_genEigenspace_finrank a

/-!
Exercise 59.5. For D = T−aI on a d-dimensional space, show that the range and the kernel of Dᵈ
meet only in zero.

Hint. For the final two questions use stabilization and then intersect a shifted image with a
kernel.

Solution. If v = Dᵈw and Dᵈv = 0, then D raised to 2d kills w. Stabilization shows that Dᵈ
already kills w. Hence v = 0, and zero belongs to both spaces.
-/

theorem primaryImageDisjoint [FiniteDimensional K V] (T : End K V) (a : K) :
    Disjoint (T.genEigenrange a (finrank K V))
      (T.genEigenspace a (finrank K V)) := by
  exact T.generalized_eigenvec_disjoint_range_ker a

/-!
Scope. Independence of the generalized eigenspaces is meaningful even when they fail to span.
For a diagonal operator each layer of positive order agrees with its ordinary eigenspace because
powers preserve the zero diagonal positions.

Reading note. The symbol ⨆ is the supremum of subspaces, equivalently their linear span. The
companion iSupIndep assertion makes the sum direct. Both assertions occur in the main theorem.
-/

/-!
### 60 · Counting eigenvalue multiplicities

[Theory](books/Operators.pdf#page=201) · [Practice](books/Operators.pdf#page=202) · [Lean proofs](books/Operators.pdf#page=203)

An eigenvalue may appear more often in a polynomial than the dimension of its ordinary
eigenspace suggests. Which space accounts for the missing dimensions?

Definition. For finite-dimensional V the characteristic polynomial is χ(X) = det(XI−T). The
algebraic multiplicity of a is the exponent of X−a in χ. The geometric multiplicity is the
dimension of its ordinary eigenspace.

Reading note. A scalar outside the spectrum has multiplicity zero. A repeated root by itself
does not decide whether T is diagonalizable.

Lemma 60.1. For a finite-dimensional operator T, a scalar a is an eigenvalue exactly when χ(a) =
0.

Proof. Evaluation gives det(aI−T). This vanishes exactly when the square map aI−T has a nonzero
kernel, which is precisely the existence of a nonzero vector v satisfying Tv = av.
-/

theorem rootSpectrumTest [FiniteDimensional K V] (T : End K V) (a : K) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a := by
  exact T.hasEigenvalue_iff_isRoot_charpoly a

/-!
Theorem 60.2. In finite dimension the algebraic multiplicity of a equals the dimension of G(a).

$`\dim G(a)=\operatorname{mult}_{a}(\chi_T)`

Proof. At d = dim V, the kernel and image of Dᵈ are disjoint by Lesson 59 and their dimensions
add to d. They are D-invariant. In a basis respecting this splitting the shifted polynomial is a
product. The kernel block contributes X to the power dim G(a), and the image block has nonzero
constant coefficient.

Use D = T−aI. On ker Dᵈ the restriction of D is nilpotent. On its complementary image it is
injective, hence invertible there. Only the first block contributes a zero root to the shifted
polynomial.
-/

theorem primaryMultiplicity [FiniteDimensional K V] (T : End K V) (a : K) :
    finrank K (T.maxGenEigenspace a) = T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_maxGenEigenspace_eq T a

/-!
Example 60.3. What is the characteristic polynomial of the identity on a d-dimensional space?

Calculation. In every basis XI−I is diagonal with each diagonal entry X−1. Multiplying its d
diagonal entries gives (X−1)ᵈ, including the empty product one when d = 0.
-/

theorem identityCharExample [FiniteDimensional K V] :
    (1 : End K V).charpoly = (Polynomial.X-1)^finrank K V := by
  exact LinearMap.charpoly_one

/-!
Exercise 60.4. Bound the dimension of any finite layer Gₖ by the algebraic multiplicity of its
scalar.

Hint. Use the inclusion of kernels of powers for the first bound.

Solution. Every vector in the layer lies in G(a) by definition. Subspace inclusion bounds its
dimension by dim G(a). The multiplicity formula identifies this last number.
-/

theorem layerMultiplicityBound [FiniteDimensional K V] (T : End K V) (a : K) (k : ℕ) :
    finrank K (T.genEigenspace a k) ≤ T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_genEigenspace_le T a k

/-!
Exercise 60.5. Prove that geometric multiplicity is at most algebraic multiplicity.

Hint. Remember which layer represents the ordinary eigenspace.

Solution. The ordinary eigenspace is the layer of order one. Apply the preceding dimension bound
at that order. A nontrivial generalized chain can make the inclusion strict.
-/

theorem geometricBelowAlgebraic [FiniteDimensional K V] (T : End K V) (a : K) :
    finrank K (T.eigenspace a) ≤ T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_eigenspace_le T a

/-!
Scope. For the real shear (x,y) mapped to (x+y,y), the eigenspace at 1 is a line. Applying T − I
twice kills the plane. The second layer thus accounts for both copies of the root 1.

Reading note. The term T.charpoly.rootMultiplicity a counts factors even when a is not a root.
The root condition in the lemma is therefore logically separate from the dimension formula.
-/

/-!
### 61 · Square roots of triangular blocks

[Theory](books/Operators.pdf#page=204) · [Practice](books/Operators.pdf#page=205) · [Lean proofs](books/Operators.pdf#page=206)

A diagonal square root determines the two diagonal entries of a triangular candidate. What must
its remaining entry be, and when can those two root choices obstruct the construction?

Definition. A square root of A is a matrix B with B² = A. Here the block is two by two. Its
diagonal entries are u² and w², supplied with the chosen scalar roots u and w.

Reading note. A bad choice of roots can create a zero denominator. This disproves that choice of
triangular root, without ruling out other square roots of the matrix.

Lemma 61.1. Square the upper triangular matrix whose rows are (u,t) and (0,w).

Proof. The diagonal entries square because the lower left entry is zero. The upper right entry
is ut+tw, obtained by pairing the first row with the second column. Factor out t to obtain
(u+w)t.
-/

theorem twoBlockSquare (u w t : K) :
    (!![u, t; 0, w] : Matrix (Fin 2) (Fin 2) K)^2 =
    !![u^2, (u+w)*t; 0, w^2] := by
  rw [sq, Matrix.mul_fin_two]
  simp [sq]
  ring

/-!
Theorem 61.2. If u+w ≠ 0, the block with diagonal u²,w² and upper right entry b has a triangular
square root with upper right entry b/(u+w).

$`\begin{pmatrix}u&b/(u+w)\\0&w\end{pmatrix}^{\!2}=\begin{pmatrix}u^2&b\\0&w^2\end{pmatrix}\quad(u+w\ne0)`

Proof. Use the lemma with t = b/(u+w). Nonvanishing of u+w makes the product (u+w)t equal to b.
The diagonal terms are already correct and the lower left entry remains zero.

For a size-two Jordan block with nonzero complex diagonal λ, choose a scalar square root u of λ
twice. The sum 2u is then nonzero. The off-diagonal entry is forced by a linear equation even
though the original problem is quadratic.
-/

theorem triangularRoot (u w b : K) (h : u+w ≠ 0) :
    (!![u, b/(u+w); 0,w] : Matrix (Fin 2) (Fin 2) K)^2 =
    !![u^2, b; 0,w^2] := by
  rw [twoBlockSquare, mul_div_cancel₀ _ h]

/-!
Example 61.3. Find a real square root of the matrix with rows (4,9) and (0,1).

Calculation. Take u = 2 and w = 1. The sum is 3, so divide 9 by 3. The matrix with rows (2,3)
and (0,1) squares to the required matrix.
-/

theorem blockRootExample : (!![(2:ℝ),3;0,1])^2 = !![4,9;0,1] := by
  rw [twoBlockSquare]
  norm_num

/-!
Exercise 61.4. Show that every triangular candidate with diagonal u,−u has a diagonal square,
regardless of its upper right entry t.

Hint. Use opposite diagonal roots in the first question.

Solution. The coefficient of t is u−u = 0. Both diagonal squares equal u². Thus the square is
diagonal with equal diagonal entries for every t.
-/

theorem oppositeRootsCancel (u t : K) : (!![u,t;0,-u])^2 = !![u^2,0;0,u^2] := by
  rw [twoBlockSquare]
  simp

/-!
Exercise 61.5. For u+w ≠ 0, prove that triangular matrices with these fixed diagonal entries and
equal squares have equal upper right entries.

Hint. Compare the off-diagonal entries before using cancellation.

Solution. Take entry (0,1) in the equality of squares. It yields (u+w)s = (u+w)t. Cancel the
nonzero factor. Fixing both diagonal choices is essential to this uniqueness statement.
-/

theorem rootEntryUnique (u w s t : K) (h : u+w ≠ 0)
    (e : (!![u,s;0,w])^2 = (!![u,t;0,w])^2) : s = t := by
  rw [twoBlockSquare, twoBlockSquare] at e
  exact mul_left_cancel₀ h (congrArg (fun A => A 0 1) e)

/-!
Scope. The sum of the chosen diagonal roots determines the off-diagonal equation. If that sum is
zero, every t works for b = 0 and no t works for nonzero b. Uniqueness concerns fixed diagonal
roots.

Reading note. The two-row matrix notation constructs a matrix indexed by Fin 2 in each
direction. The lemma isolates the only entry for which square root choices interact.
-/

/-!
### 62 · Jordan chains and repeated shears

[Theory](books/Operators.pdf#page=207) · [Practice](books/Operators.pdf#page=208) · [Lean proofs](books/Operators.pdf#page=209)

The identity and a nontrivial shear have the same eigenvalues. The shear drifts farther on every
iteration over the reals. Which part of its matrix records the drift?

Definition. A length-two Jordan chain for λ consists of v,w with v ≠ 0, (T−λI)v = 0 and (T−λI)w
= v. In this ordered pair the associated block has a one just above the diagonal.

Reading note. The calculation concerns a single two-dimensional block. Constructing a Jordan
basis for an arbitrary operator is a further existence problem. In positive characteristic the
shear can be periodic.

Lemma 62.1. Multiplying two unit upper triangular two-by-two shears with parameters s,t adds
their parameters.

Proof. In the upper right entry, the first row against the second column gives t+s. The two
diagonal entries remain one, the lower left remains zero, and commutativity of addition gives
the stated order.
-/

theorem shearProduct (s t : K) : !![1,s;0,1] * !![1,t;0,1] = !![1,s+t;0,1] := by
  rw [Matrix.mul_fin_two]
  simp [add_comm]

/-!
Theorem 62.2. The kth power of a shear with parameter t is a shear with parameter kt for all
natural k.

$`\begin{pmatrix}1&t\\0&1\end{pmatrix}^{\!k}=\begin{pmatrix}1&kt\\0&1\end{pmatrix}`

Proof. The identity has parameter zero, proving the initial case. At the next step multiply the
kth power by the original shear. The lemma gives kt+t, equal to (k+1)t. Induction completes the
proof.

The chain vectors are independent. If av+bw = 0, applying T−λI gives bv = 0. Since v is nonzero
this forces b = 0, then a = 0. The ordered pair is therefore a basis of its span.
-/

theorem jordanShearPower (t : K) (k : ℕ) :
    (!![1,t;0,1])^k = !![1,(k:K)*t;0,1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, shearProduct, Nat.cast_succ, add_mul, one_mul]

/-!
Example 62.3. Compute the thirtieth power of the real shear with parameter −2.

Calculation. The diagonal remains fixed. Each step adds −2 in the upper right position, so
thirty steps give −60. No intermediate matrix powers need to be written down.
-/

theorem shearIteration : (!![1,(-2:ℝ);0,1])^30 = !![1,-60;0,1] := by
  rw [jordanShearPower]
  norm_num

/-!
Exercise 62.4. Show that following a shear of parameter −t by one of parameter t gives the
identity.

Hint. Use parameter −t for the inverse.

Solution. The two shear parameters sum to zero. A unit upper triangular matrix with upper right
entry zero is exactly the identity.
-/

theorem reverseShear (t : K) : !![1,t;0,1] * !![1,-t;0,1] = 1 := by
  rw [shearProduct, add_neg_cancel, Matrix.one_fin_two]

/-!
Exercise 62.5. Assume Dv = 0, Dw = v and v ≠ 0, where D is the shifted operator. Prove D²w = 0
but Dw ≠ 0.

Hint. For a presumed eigenvector, compare the nonzero image under T−λI with the required zero.

Solution. Substitution gives D²w = Dv = 0. In contrast Dw equals the nonzero vector v. Thus w
belongs to the second kernel layer and lies outside the first.
-/

theorem chainSecondVector (D : End K V) (w v : V) (hu : D v = 0)
    (hw : D w = v) (hv : v ≠ 0) : (D^2) w = 0 ∧ D w ≠ 0 := by
  rw [sq, mul_apply_eq_comp, hw, hu]
  exact ⟨rfl, hv⟩

/-!
Scope. The chain equations imply more than D²w = 0. If aw + bv = 0, applying D leaves av = 0.
Since v is nonzero, a vanishes and then b vanishes. This explains the two independent directions
in a block.

Reading note. The exponent k is natural, but the upper right entry is a scalar in K. The
explicit cast records how repeated addition is represented in that field.
-/

/-!
### 63 · Trace and cyclic products

[Theory](books/Operators.pdf#page=210) · [Practice](books/Operators.pdf#page=211) · [Lean proofs](books/Operators.pdf#page=212)

For rectangular A and B the products AB and BA can even have different sizes. Nevertheless a
particular scalar can be calculated from either one. What is being counted twice?

Definition. The trace of a square matrix is the sum of its diagonal entries. It is linear in the
matrix. A cyclic permutation of factors moves the last factor to the front without reversing the
order of the others.

Reading note. Cyclic invariance does not license an arbitrary permutation. Swapping two adjacent
factors inside a product of three can change the trace.

Lemma 63.1. Find the trace of the diagonal matrix associated to a family d.

Proof. At each index i the diagonal entry is d(i) by construction. The trace is the sum over
exactly those positions, giving the sum of the family.
-/

theorem traceDiagonalData (d : n → K) : (diagonal d).trace = ∑ i, d i := by
  exact Matrix.trace_diagonal d

/-!
Theorem 63.2. For rectangular matrices A and B of mutually reversed sizes, the traces of AB and
BA are equal.

$`\operatorname{tr}(AB)=\sum_{i,j}A_{ij}B_{ji}=\operatorname{tr}(BA)`

Proof. Expand the ith diagonal entry of AB as the sum over j of AᵢⱼBⱼᵢ. Interchange the two
finite summations and reverse each scalar product. Now the inner sum is the jth diagonal entry
of BA.

The terms correspond to an outward step from one index set to the other and a return step.
Changing where the round trip starts just exchanges the two indices. Both index sets must be
finite for the elementary argument here.
-/

theorem traceRectangularPair {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) :
    (A*B).trace = (B*A).trace := by
  exact Matrix.trace_mul_comm A B

/-!
Example 63.3. Compute the trace of the real matrix with rows (−3,17) and (5,8).

Calculation. Only −3 and 8 lie on the main diagonal. Adding them gives 5. The other entries do
not affect this computation.
-/

theorem traceTwoExample : (!![(-3:ℝ),17;5,8]).trace = 5 := by
  rw [Matrix.trace_fin_two]
  norm_num

/-!
Exercise 63.4. For A of size m by n, B of size n by p and C of size p by m, show tr(ABC) =
tr(CAB).

Hint. Group the first two factors in a triple.

Solution. View AB as one matrix and C as the other. The rectangular identity gives tr((AB)C) =
tr(C(AB)). Associativity rewrites the right product as (CA)B.
-/

theorem traceThreeFactors {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K)
    (C : Matrix p m K) : (A*B*C).trace = (C*A*B).trace := by
  exact Matrix.trace_mul_cycle A B C

/-!
Exercise 63.5. Prove that the trace of the column a times the row b is their coordinate dot
product, without conjugation.

Hint. For the outer product write out its diagonal before summing.

Solution. The entry in row i and column j is a(i)b(j). Restricting to the diagonal gives the sum
of a(i)b(i), which is the bilinear coordinate product over the field.
-/

theorem traceOuterPair {n : Type} [Fintype n]
    (a b : n → K) :
    (replicateCol Unit a * replicateRow Unit b).trace = a ⬝ᵥ b := by
  exact Matrix.trace_replicateCol_mul_replicateRow a b

/-!
Scope. For a column with entries 2 and 3 and a row with entries 4 and 5, one product is a matrix
with diagonal 8 and 15. The other has a single entry 23. Their traces agree despite the
different shapes.

Reading note. The types Matrix m n K and Matrix n m K describe possibly different finite index
sets. Trace needs a square matrix, but no equality of those two sets is required.
-/

/-!
### 64 · Trace as an operator invariant

[Theory](books/Operators.pdf#page=213) · [Practice](books/Operators.pdf#page=214) · [Lean proofs](books/Operators.pdf#page=215)

If the diagonal changes when the basis changes, why can its sum describe an operator
intrinsically? An invariant also supplies a fast obstruction to an operator equation.

Definition. The trace of an endomorphism in finite dimension is the trace of any representing
matrix with the same basis on input and output. A commutator is the difference ST−TS.

Reading note. The dimension in the formula tr I = dim V is interpreted in the scalar field. A
positive dimension can become zero in positive characteristic.

Lemma 64.1. For a finite basis b, tr T equals the trace of the matrix of T in b.

Proof. Take any basis used to define trace. The matrix in b is conjugate to the original matrix
by a change-of-coordinates matrix. Cyclically move one change-of-coordinates factor next to its
inverse and cancel the two.
-/

theorem operatorMatrixTrace (b : Basis n K V) (T : End K V) :
    LinearMap.trace K V T = (LinearMap.toMatrix b b T).trace := by
  exact LinearMap.trace_eq_matrix_trace K b T

/-!
Theorem 64.2. On a finite-dimensional space, conjugating T by an invertible endomorphism S
leaves its trace unchanged.

$`\operatorname{tr}(STS^{-1})=\operatorname{tr}(T)`

Proof. Write all maps in one basis. Cyclic invariance sends tr(STS⁻¹) to tr(S⁻¹ST). The first
two factors cancel, giving tr T. The change-of-basis formula converts both matrix traces back to
operator traces.

For a complex matrix one can instead compute trace from its eigenvalues with algebraic
multiplicity. Triangularization makes this transparent. All diagonal entries of the triangular
model are roots and the product formula for its characteristic polynomial counts them correctly.
-/

theorem operatorTraceConjugation [FiniteDimensional K V] (T : End K V) (S : (End K V)ˣ) :
    LinearMap.trace K V (↑S * T * ↑S⁻¹) = LinearMap.trace K V T := by
  exact LinearMap.trace_conj K T S

/-!
Example 64.3. Compute the trace of the identity on a finite-dimensional vector space.

Calculation. In a basis there is a one in every diagonal position and no other nonzero entry.
Adding one as many times as there are basis vectors gives the dimension viewed in K.
-/

theorem identityTraceValue [FiniteDimensional K V] :
    LinearMap.trace K V 1 = (finrank K V : K) := by
  exact LinearMap.trace_one K V

/-!
Exercise 64.4. For endomorphisms S,T on a finite-dimensional space, prove tr(ST−TS) = 0.

Hint. Use linearity and cyclic invariance for the commutator.

Solution. Linearity makes this trace the difference of the traces of the two products. Cyclic
invariance says those two numbers coincide, so their difference vanishes.
-/

theorem commutatorTraceZero [FiniteDimensional K V] (S T : End K V) :
    LinearMap.trace K V (S*T-T*S) = 0 := by
  rw [map_sub, LinearMap.trace_mul_comm K S T, sub_self]

/-!
Exercise 64.5. Over an algebraically closed field, show that the trace of a square matrix equals
the sum of its characteristic roots with multiplicity.

Hint. For the spectral expression, count repeated diagonal roots separately.

Solution. Choose an upper triangular representative over the field. Its diagonal entries sum to
the original trace by conjugation invariance. The characteristic polynomial factors into the
linear terms determined by those entries, which therefore comprise exactly the required
multiset.
-/

theorem traceRootList [IsAlgClosed K] (A : Matrix n n K) :
    A.trace = A.charpoly.roots.sum := by
  exact Matrix.trace_eq_sum_roots_charpoly A

/-!
Scope. Trace zero does not force the commutator to vanish. For example, take a projection onto
the first axis and the map exchanging the axes. Their products differ on the first basis vector
but both have zero diagonal.

Reading note. The superscript ˣ denotes a unit of the operator algebra. Lean packages the
operator, its inverse and both inverse equations, so the proof needs no separate invertibility
assumption.
-/

/-!
### Workshop 8 · A trace test for two orders of multiplication

[Workshop in print](books/Operators.pdf#page=255) · [Revision paper](books/Operators.pdf#page=216)

Prerequisites. Lessons 17 and 63.

Exercise 8.6. The commutator of square matrices A and B is AB−BA. Show that it always has trace
zero, even when AB and BA differ.

Hint. Use linearity of the trace before you compare the two products.

Solution. The trace is a sum of diagonal entries. Entrywise subtraction and distributivity of a
finite sum give tr(AB−BA)=tr(AB)−tr(BA). In the second term reverse the two summation indices
and commute the scalar factors, as in 63.2. The two traces are equal, and their difference is
zero.

Scope. Take A with a single one in position (1,2) and B with a single one in position (2,1).
Their products project onto different axes. The commutator has diagonal (1,−1).
-/

theorem traceCommutator {n : Type} [Fintype n]
    (A B : Matrix n n K) :
    (A*B - B*A).trace = 0 := by
  rw [Matrix.trace_sub, traceRectangularPair A B, sub_self]

/-!
## 9. Multilinear algebra and determinants

[Chapter 9 in print](books/Operators.pdf#page=217)

Area changes sign when two edges swap places. Length squared behaves differently. Separate the
rules for alternating and symmetric forms, then use tensors to represent bilinear measurements.

Prerequisites. Finite bases, composition, matrix entries and permutation of finite lists.
-/

/-!
### 65 · Bilinear forms and symmetry

[Theory](books/Operators.pdf#page=218) · [Practice](books/Operators.pdf#page=219) · [Lean proofs](books/Operators.pdf#page=220)

A bilinear form accepts two vectors and returns a scalar. Its diagonal values can lose
information. What part of the original form is still visible when both inputs are the same?

Definition. A bilinear form B on V is linear in each input with the other fixed. It is symmetric
if B(x,y) = B(y,x) and alternating if B(x,x) = 0 for every x. Write q(x) = B(x,x).

Reading note. Over ℂ a bilinear form is linear in both arguments. A complex inner product
instead conjugates one argument.

Lemma 65.1. For every bilinear form B, show that B(ax,by) = ab B(x,y).

Proof. Holding the second input fixed, pull out a by linearity in the first input. Now hold the
first vector fixed and pull out b. Associativity combines the scalar factors.
-/

theorem bilinearScale (B : V →ₗ[K] V →ₗ[K] K) (x y : V) (a b : K) :
    B (a • x) (b • y) = a*b*B x y := by
  simp [map_smul, mul_assoc, mul_left_comm]

/-!
Theorem 65.2. For q(x) = B(x,x), the difference q(x+y)−q(x)−q(y) equals B(x,y)+B(y,x).

$`q(x+y)-q(x)-q(y)=B(x,y)+B(y,x)`

Proof. Expand B(x+y,x+y) in the first variable. Expand each resulting functional in the second
variable. Of the four terms, subtracting the two pure diagonal evaluations leaves exactly the
two mixed evaluations.

The right side only records the symmetric sum of the two cross terms. When B is symmetric and
two is invertible, divide the sum by two to recover B(x,y). An alternating form contributes
nothing at all to the diagonal.
-/

theorem bilinearCrossTerms (B : V →ₗ[K] V →ₗ[K] K) (x y : V) :
    B (x+y) (x+y) - B x x - B y y = B x y + B y x := by
  simp only [map_add, LinearMap.add_apply]
  ring

/-!
Example 65.3. On K², show that the expression x₁y₂−x₂y₁ vanishes when y = x.

Calculation. Substitute the two coordinates of x in both positions. The products are x₁x₂ and
x₂x₁. Commutativity of field multiplication makes them equal, so subtraction gives zero.
-/

theorem planeAlternates (x : Fin 2 → K) : x 0*x 1-x 1*x 0 = 0 := by
  ring

/-!
Exercise 65.4. Prove that every alternating bilinear form satisfies B(x,y) = −B(y,x).

Hint. Translate a vanishing cross-term sum into a negative.

Solution. Apply the cross-term identity. All three diagonal terms vanish by the alternating
hypothesis, so the two mixed terms add to zero. Moving one term to the other side gives the
result.
-/

theorem alternatingSkew (B : V →ₗ[K] V →ₗ[K] K) (h : ∀ z, B z z = 0)
    (x y : V) : B x y = -B y x := by
  have e := bilinearCrossTerms B x y
  rw [h, h, h, sub_zero, sub_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

/-!
Exercise 65.5. If q comes from B, prove that q(ax) = a²q(x).

Hint. For the other exercise, use linearity once in each variable.

Solution. The same factor a occurs in both inputs. Use bilinear scaling with the two scalar
arguments equal and the two vector arguments equal. Their product is a squared.
-/

theorem bilinearDiagonalScale (B : V →ₗ[K] V →ₗ[K] K) (x : V) (a : K) :
    B (a • x) (a • x) = a^2*B x x := by
  rw [bilinearScale, sq]

/-!
Scope. The diagonal function q cannot distinguish forms that differ by an alternating form.
Adding the signed area of a pair changes its value on the two coordinate vectors but contributes
zero on every repeated input.

Reading note. The curried type V →ₗ\[K\] V →ₗ\[K\] K returns a functional after the first input.
The first map\_add produces a sum of functionals. Evaluation distributes over that sum.
-/

/-!
### 66 · Quadratic forms and polarization

[Theory](books/Operators.pdf#page=221) · [Practice](books/Operators.pdf#page=222) · [Lean proofs](books/Operators.pdf#page=223)

A measurement of the form Q(x) can conceal interactions between coordinates. Taking three
measurements makes the mixed term observable without examining a matrix.

Definition. A quadratic form Q scales by the square of a scalar, and its polar form P(x,y) =
Q(x+y)−Q(x)−Q(y) is bilinear. For real or complex inputs, half of P is the symmetric form
associated to Q.

Reading note. In characteristic two the equation P(x,x) = 2Q(x) cannot be inverted by division.
The polarization identity with a denominator two requires an explicit hypothesis.

Lemma 66.1. For a quadratic form Q, its polar form is additive in its first input.

Proof. By definition a quadratic form has a bilinear polar form. Fix the second input z. The
resulting functional is linear, so its value on x+y is the sum of its values at x and at y.
-/

theorem polarAddition (Q : QuadraticForm K V) (x y z : V) :
    QuadraticMap.polar Q (x+y) z =
    QuadraticMap.polar Q x z + QuadraticMap.polar Q y z := by
  exact Q.polar_add_left x y z

/-!
Theorem 66.2. Let B be symmetric and Q(x) = B(x,x). Then 2B(x,y) equals the polar form of Q at
x,y.

$`2B(x,y)=Q(x+y)-Q(x)-Q(y)\quad\text{for symmetric }B,\quad Q(x)=B(x,x)`

Proof. The cross-term identity gives the two mixed values. Symmetry identifies B(y,x) with
B(x,y), and their sum becomes twice B(x,y). This argument does not divide by two.

The cross term of x²+4xy+3y² has coefficient four, whereas its symmetric matrix has off-diagonal
entries two. Multiplying the row, matrix and column counts both off-diagonal positions. This
explains the factor two in polarization.
-/

theorem symmetricPolarization (B : V →ₗ[K] V →ₗ[K] K)
    (h : ∀ u v, B u v = B v u) (x y : V) :
    2*B x y = B (x+y) (x+y)-B x x-B y y := by
  rw [bilinearCrossTerms, h y x, two_mul]

/-!
Example 66.3. Rewrite the real quadratic x²+4xy+3y² as a difference of two squares.

Calculation. Complete the square using the first two terms. The square of x+2y supplies 4y², one
y² more than needed. Subtract that surplus to obtain (x+2y)²−y².
-/

theorem squareCompletion (x y : ℝ) : x^2+4*x*y+3*y^2 = (x+2*y)^2-y^2 := by
  ring

/-!
Exercise 66.4. Prove Q(−x) = Q(x) for every quadratic form.

Hint. For the sign change use degree-two homogeneity.

Solution. View −x as the scalar multiple (−1)x. Homogeneity supplies a factor (−1)(−1), which is
one. The value is therefore unchanged.
-/

theorem quadraticSign (Q : QuadraticForm K V) (x : V) : Q (-x) = Q x := by
  simp

/-!
Exercise 66.5. Show that reversing the order of the inputs of the polar form has no effect.

Hint. For the final equality expand the two polar evaluations and compare the argument order.

Solution. The sum x+y agrees with y+x. The two diagonal quantities subtracted from Q(x+y) also
have the same sum in either order. The whole difference therefore agrees after the exchange.
-/

theorem polarSymmetric (Q : QuadraticForm K V) (x y : V) :
    QuadraticMap.polar Q x y = QuadraticMap.polar Q y x := by
  exact QuadraticMap.polar_comm Q x y

/-!
Scope. In characteristic two the function Q(x) = x² has zero polar form because the cross term
cancels, yet Q(1) = 1. Thus the polar form alone can lose information about a quadratic form.

Reading note. QuadraticMap.polar is defined for functions by subtraction. A QuadraticForm
carries the extra laws. Keeping those levels separate explains why symmetry of the polar
expression needs so little.
-/

/-!
### 67 · Alternating forms detect dependence

[Theory](books/Operators.pdf#page=224) · [Practice](books/Operators.pdf#page=225) · [Lean proofs](books/Operators.pdf#page=226)

A repeated vector makes an alternating expression vanish. Multilinearity then turns this obvious
obstruction into a test that applies to any linearly dependent input list.

Definition. An alternating form F on a finite family of slots is linear in each slot separately
and is zero whenever two different slots contain equal vectors. The notation v\[i ← x\] replaces
slot i by x.

Reading note. For one fixed form, a zero output alone need not imply dependence. The zero form
vanishes even on a basis.

Lemma 67.1. If vᵢ = vⱼ for i ≠ j, every alternating form evaluates to zero on v.

Proof. The distinct indices specify two different arguments of the form. Their values coincide,
so the defining vanishing condition for an alternating map applies directly.
-/

theorem repeatedSlotZero {ι : Type} (F : AlternatingMap K V K ι) (v : ι → V)
    (i j : ι) (h : v i = v j) (e : i ≠ j) : F v = 0 := by
  exact F.map_eq_zero_of_eq v h e

/-!
Theorem 67.2. An alternating scalar form on finitely many slots vanishes on a linearly dependent
family.

$`(v_i)_{i\in I}\ \text{dependent}\quad\Longrightarrow\quad F(v)=0`

Proof. Express one vector as a linear combination of the others using a nonzero coefficient in a
relation. Linearity expands the form into a sum of evaluations with repeated vectors. All
summands vanish by the lemma. An empty combination also contributes zero.

In a dependence choose one coefficient different from zero. Divide by it to solve for that
vector. After expanding, the other slots have not changed. Hence each surviving expression has a
vector appearing twice, which is exactly the defining obstruction.
-/

theorem dependentSlots {ι : Type} [Fintype ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (h : ¬ LinearIndependent K v) : F v = 0 := by
  exact F.map_linearDependent v h

/-!
Example 67.3. Replace the ith vector by the jth, with i ≠ j. Find the new value of F.

Calculation. The update puts vⱼ into the ith slot while leaving slot j untouched. Two distinct
slots are now equal. The evaluation is therefore zero independently of the original value.
-/

theorem copiedSlot {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (h : i ≠ j) :
    F (Function.update v i (v j)) = 0 := by
  exact F.map_update_self v h

/-!
Exercise 67.4. Prove that replacing one slot by zero makes the whole form zero.

Hint. Set just one input to zero.

Solution. Hold all other inputs fixed. In the remaining variable the form is a linear
functional. Its value at the zero vector is zero by additivity and cancellation.
-/

theorem vanishingSlot {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i : ι) : F (Function.update v i 0) = 0 := by
  exact F.map_update_zero v i

/-!
Exercise 67.5. If a finite input list gives a nonzero alternating evaluation, prove that the
vectors are independent.

Hint. To show independence, argue by contradiction using the main theorem.

Solution. A dependence would imply zero evaluation by the theorem. That contradicts the supplied
nonzero value, so the family is linearly independent.
-/

theorem nonzeroDetects {ι : Type} [Fintype ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (h : F v ≠ 0) : LinearIndependent K v := by
  by_contra e
  exact h (dependentSlots F v e)

/-!
Scope. If a dependence uses only one nonzero coefficient, that slot must contain zero. Otherwise
solve for one vector in terms of the others. Expansion then creates a repeated slot in every
term.

Reading note. AlternatingMap K V K ι designates scalar output and an index type ι. Using
Function.update alters one coordinate while keeping all other coordinates fixed.
-/

/-!
### 68 · Permutation signs and orientation

[Theory](books/Operators.pdf#page=227) · [Practice](books/Operators.pdf#page=228) · [Lean proofs](books/Operators.pdf#page=229)

Keeping the same vectors while changing their order may change an oriented volume. A
transposition explains the effect of every possible reordering.

Definition. A transposition exchanges two distinct slots. The sign of a finite permutation is +1
for an even number of transpositions and −1 for an odd number. The list v ∘ σ has entry v at
index σ(i) in its ith slot.

Reading note. A repeated index in a swap gives the identity permutation. The sign reversal
requires distinct indices. In characteristic two the two signs act identically.

Lemma 68.1. Interchanging two distinct slots of an alternating form negates its value.

Proof. Replace both slots by the sum of their original entries. The evaluation is zero by
repetition. Expand by linearity in each of the two slots. Remove the two repeated terms. The
other two terms are negatives of each other.
-/

theorem alternatingSwap {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (h : i ≠ j) :
    F (v ∘ Equiv.swap i j) = -F v := by
  exact F.map_swap v h

/-!
Theorem 68.2. For a permutation σ of finitely many slots, evaluation on v ∘ σ equals the sign of
σ acting on F(v).

$`F(v\circ\sigma)=\operatorname{sgn}(\sigma)F(v)`

Proof. Decompose σ into transpositions by placing one entry at a time in its required position.
Each swap contributes one minus sign by the lemma. The product of these signs is the permutation
sign, giving the result for every ordering.

Hold every slot but two fixed and put the same sum of vectors into those two slots. The expanded
evaluation has four terms. The two repeated-vector terms vanish, leaving the sum of the original
and the swapped expression equal to zero.
-/

theorem alternatingPermutation {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : AlternatingMap K V K ι) (v : ι → V) (σ : Equiv.Perm ι) :
    F (v ∘ σ) = Equiv.Perm.sign σ • F v := by
  exact F.map_perm v σ

/-!
Example 68.3. For vectors (a,b) and (c,d), compare the signed area after reversing their order
with the original area ad−bc.

Calculation. The new signed area is cb−da. Reorder the scalar products and factor out a minus
sign. The result is exactly −(ad−bc).
-/

theorem orientedPlaneReverse (a b c d : K) : c*b-d*a = -(a*d-b*c) := by
  ring

/-!
Exercise 68.4. What happens after two swaps of distinct slots, even if the two pairs overlap?

Hint. Track the reversal twice.

Solution. Apply the swap formula to the already permuted list. The second negation cancels the
first. The list may have changed, but the form has its original value.
-/

theorem twoSlotSwaps {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j r s : ι) (h : i ≠ j) (k : r ≠ s) :
    F ((v ∘ Equiv.swap i j) ∘ Equiv.swap r s) = F v := by
  rw [F.map_swap _ k, F.map_swap _ h, neg_neg]

/-!
Exercise 68.5. Show that adding c times the jth input to the ith, with i ≠ j, leaves the
alternating evaluation unchanged.

Hint. For the shear of one slot, distribute the sum and discard the repeated-vector
contribution.

Solution. Expand in the changed slot. The first contribution is the original evaluation. In the
second contribution take out c, leaving equal inputs in positions i and j. This contribution is
zero.
-/

theorem slotShear {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (c : K) (h : i ≠ j) :
    F (Function.update v i (v i + c • v j)) = F v := by
  rw [F.map_update_add, F.map_update_smul, F.map_update_self v h,
    smul_zero, add_zero, Function.update_eq_self]

/-!
Scope. Two overlapping swaps can produce a three-cycle. The original ordering may change even
though the value returns to its starting point, because the two minus signs cancel.

Reading note. The permutation sign is a unit of the integers. Lean writes its action on the
output using the scalar action symbol. This represents either the original value or its
negative.
-/

/-!
### 69 · Determinants and row operations

[Theory](books/Operators.pdf#page=230) · [Practice](books/Operators.pdf#page=231) · [Lean proofs](books/Operators.pdf#page=232)

A signed volume vanishes on dependent rows and equals one on the standard basis. If a matrix
changes every input to such a volume, what common scale factor appears?

Definition. The determinant of a square matrix is the alternating multilinear function of its
rows normalized to take value one at the identity. The empty determinant is one.

Reading note. Multiplying an entire matrix by c multiplies every row by c. For d rows the
resulting factor is cᵈ, whereas scaling only one row contributes just c.

Lemma 69.1. If two distinct rows of a square matrix are equal, its determinant vanishes.

Proof. The rows are the inputs to the alternating determinant form. The two rows provide equal
inputs in distinct slots, so the defining zero property applies.
-/

theorem duplicateRows (A : Matrix n n K) (i j : n) (h : i ≠ j)
    (e : A i = A j) : A.det = 0 := by
  exact Matrix.det_zero_of_row_eq h e

/-!
Theorem 69.2. For square matrices A and B on the same finite index set, the determinant of AB is
the product of their determinants.

$`\det(AB)=\det(A)\det(B)`

Proof. Fix B. Sending the rows of A to the determinant of AB defines another alternating
multilinear form, since each row is transformed by the same linear map. At the identity its
value is det B. Uniqueness up to that scalar gives the product formula.

An alternating form on d inputs in dimension d is determined by its value on the ordered basis.
Expand all inputs in the basis. Repetitions vanish, and each remaining ordering contributes its
sign times that one value.
-/

theorem detMultiplicative (A B : Matrix n n K) : (A*B).det = A.det*B.det := by
  exact Matrix.det_mul A B

/-!
Example 69.3. Compute the determinant of the real matrix with rows (2,5) and (3,4).

Calculation. In two dimensions the two permutations give the diagonal product and the negative
crossed product. Thus 2·4−5·3 = 8−15 = −7. The sign records reversal of orientation.
-/

theorem orientedAreaNumber : (!![(2:ℝ),5;3,4]).det = -7 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 69.4. Add c times row j to a different row i. Show that the determinant is unchanged.

Hint. For a row operation, expand the changed row.

Solution. Use linearity in row i. One term is the original determinant. The second is c times a
determinant with rows i and j equal, hence vanishes by the lemma.
-/

theorem rowAdditionDet (A : Matrix n n K) (i j : n) (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det := by
  exact Matrix.det_updateRow_add_smul_self A h c

/-!
Exercise 69.5. Find det(cA) for a square matrix of size d.

Hint. For global scaling, count how many slots contribute a scalar.

Solution. Pull c from each row by multilinearity. The d independent scalar factors multiply to
cᵈ. When d is zero, no factor is removed and the empty product is one.
-/

theorem scaleEveryRow (A : Matrix n n K) (c : K) :
    (c • A).det = c ^ Fintype.card n * A.det := by
  exact Matrix.det_smul A c

/-!
Scope. To see why one value determines a top-degree alternating form, expand each input in the
standard basis. Repeated indices vanish. The remaining terms are permutations, whose signs
determine every value from the first.

Reading note. A matrix in Lean is indexed by types. In det\_smul the exponent is Fintype.card n,
the number of row indices. It is not the index type n itself.
-/

/-!
### 70 · Invertibility and spectral products

[Theory](books/Operators.pdf#page=233) · [Practice](books/Operators.pdf#page=234) · [Lean proofs](books/Operators.pdf#page=235)

An invertible transformation sends a basis to another basis. Determinants quantify this through
nonvanishing, while a spectral factorization computes the same number from scalar data.

Definition. A square matrix over a field is invertible when it admits a two-sided inverse. The
determinant of an endomorphism is the determinant of its matrix in any one basis used on both
sides.

Reading note. A trivial kernel is an invertibility test here because the matrix is square and
finite. For a tall rectangular matrix a trivial kernel can coexist with a proper range.

Lemma 70.1. Show that a square matrix and its transpose have the same determinant.

Proof. In the permutation expansion of the transpose, exchange the row and column labels in each
product. This replaces each permutation by its inverse. The sign of a permutation equals the
sign of its inverse, and inversion is a bijection. Thus the total sum is unchanged.
-/

theorem transposeDeterminant (A : Matrix n n K) : Aᵀ.det = A.det := by
  exact Matrix.det_transpose A

/-!
Theorem 70.2. A square matrix over a field is invertible if and only if its determinant is
nonzero.

$`A\ \text{invertible}\quad\Longleftrightarrow\quad\det A\ne0`

Proof. For an inverse B, multiplicativity gives det A times det B equal to one. Conversely, if
the columns were dependent, the rows of the transpose would be dependent, forcing a zero
determinant by the lemma and alternation. The independent columns form a basis, giving
invertibility.

If the field is algebraically closed, a zero determinant means at least one characteristic root
is zero. Over a smaller field the polynomial might not split. The determinant still detects
singularity because the scalar zero belongs to every field.
-/

theorem detUnitTest (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-!
Example 70.3. Evaluate det(SAS⁻¹) for invertible S.

Calculation. Multiplicativity produces the three scalar determinants. Move the first and last
next to one another. Their product is det I = 1, leaving det A.
-/

theorem conjugateDet (S A : Matrix n n K) (h : IsUnit S) :
    (S*A*S⁻¹).det = A.det := by
  exact Matrix.det_conj h A

/-!
Exercise 70.4. Given a finite basis b, show that the determinant of the representing matrix of T
is the determinant of T.

Hint. Use the same basis on both sides for an operator.

Solution. Changing from b to any basis used to define the operator determinant conjugates the
representing matrix. The preceding calculation shows its determinant cannot change, which proves
the asserted equality.
-/

theorem basisIndependentDet (b : Basis n K V) (T : End K V) :
    (LinearMap.toMatrix b b T).det = LinearMap.det T := by
  exact LinearMap.det_toMatrix b T

/-!
Exercise 70.5. Over an algebraically closed field, identify the determinant of A with the
product of all characteristic roots, counted with multiplicity.

Hint. For the spectral product, triangularize and keep every repeated root.

Solution. Use an upper triangular representative. Its diagonal product gives its determinant by
Lesson 34. Its characteristic polynomial is the product of X minus the diagonal entries, so the
diagonal list is precisely the root multiset. Conjugation preserves both data.
-/

theorem detProductRoots [IsAlgClosed K] (A : Matrix n n K) :
    A.det = A.charpoly.roots.prod := by
  exact Matrix.det_eq_prod_roots_charpoly A

/-!
Scope. The product over roots must account for the entire characteristic polynomial. Over the
reals the matrix for a quarter turn scaled by 2 has determinant 4, while its list of real roots
is empty.

Reading note. IsUnit A asserts existence of an actual inverse in the matrix ring. Over a field
the equivalent condition IsUnit A.det becomes the familiar nonzero test.
-/

/-!
### 71 · The universal property of tensors

[Theory](books/Operators.pdf#page=236) · [Practice](books/Operators.pdf#page=237) · [Lean proofs](books/Operators.pdf#page=238)

A bilinear operation in two variables becomes linear after changing its domain. The tensor
product is designed to make this conversion unambiguous for every target space.

Definition. The tensor product V ⊗ W is generated by pure tensors x ⊗ y, subject to linearity in
each input and the identification (ax) ⊗ y = x ⊗ (ay). Equal tensors can have different sum
representations.

Reading note. A general tensor is a finite sum of pure tensors. Treating every tensor as a
single pure tensor would lose essential information.

Lemma 71.1. For vectors x,y and scalar a, show that a can be moved from the first input of a
pure tensor to the second.

Proof. Linearity in the first variable makes (ax) ⊗ y equal to a times x ⊗ y. Linearity in the
second gives x ⊗ (ay) equal to that same scalar multiple.
-/

theorem tensorBalance (x : V) (y : W) (a : K) :
    (a • x) ⊗ₜ[K] y = x ⊗ₜ[K] (a • y) := by
  exact TensorProduct.smul_tmul a x y

/-!
Theorem 71.2. Every bilinear map B from V and W to U factors uniquely as a linear map on V ⊗ W
taking x ⊗ y to B(x,y).

$`\exists!\,L\colon V\otimes_K W\longrightarrow U\ \text{linear},\qquad L(x\otimes y)=B(x,y)`

Proof. Assign the proposed values on generators and extend linearly to formal sums. Bilinearity
respects each defining relation, so the assignment descends to the tensor product. Any two
linear maps agreeing on all generators agree on every sum, giving uniqueness.

One construction starts with a free vector space on formal pairs. Impose the bilinear rules by
quotienting by the span of their differences. A bilinear map vanishes on those differences after
linear extension, so its value is well defined on each quotient class.
-/

theorem bilinearLiftUnique (B : V →ₗ[K] W →ₗ[K] U) :
    ∃! L : V ⊗[K] W →ₗ[K] U, ∀ x y, L (x ⊗ₜ[K] y) = B x y := by
  refine ⟨TensorProduct.lift B, fun x y => ?_, fun L h => ?_⟩
  · exact TensorProduct.lift.tmul x y
  · exact TensorProduct.ext' fun x y => (h x y).trans
      (TensorProduct.lift.tmul x y).symm

/-!
Example 71.3. Expand (u+v) ⊗ (x+y) into four pure tensors.

Calculation. Separate the first sum to get u ⊗ (x+y) plus v ⊗ (x+y). In each of these two terms
split the second sum. This yields exactly the four pairings.
-/

theorem tensorExpansion (u v : V) (x y : W) :
    (u+v) ⊗ₜ[K] (x+y) = (u ⊗ₜ[K] x + u ⊗ₜ[K] y) +
      (v ⊗ₜ[K] x + v ⊗ₜ[K] y) := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]

/-!
Exercise 71.4. Show that the canonical exchange of factors sends x ⊗ y to y ⊗ x.

Hint. Follow each pure tensor through the defining rule for a map.

Solution. The reversed pairing is bilinear, so it induces a linear map in the required
direction. Swapping again gives the identity on the generators. Hence this is precisely the
canonical equivalence of the two tensor products.
-/

theorem tensorSwap (x : V) (y : W) :
    TensorProduct.comm K V W (x ⊗ₜ[K] y) = y ⊗ₜ[K] x := by
  exact TensorProduct.comm_tmul K V W x y

/-!
Exercise 71.5. For endomorphisms S and T on the two factors, evaluate the induced map S ⊗ T at x
⊗ y.

Hint. To prove equality, check the maps on a generating set.

Solution. The assignment (x,y) ↦ Sx ⊗ Ty is bilinear because S and T are linear. Its unique
linear extension is the induced map on the tensor product, so the value must be Sx ⊗ Ty.
-/

theorem tensorMapPair (S : End K V) (T : End K W) (x : V) (y : W) :
    TensorProduct.map S T (x ⊗ₜ[K] y) = S x ⊗ₜ[K] T y := by
  exact TensorProduct.map_tmul S T x y

/-!
Scope. A proposed rule on pure tensors must give the same answer for all representations. The
rule B(x,y) = x + y on real numbers fails already at (1,0), since 1 ⊗ 0 is zero but the proposed
output is 1.

Reading note. The command refine first proposes TensorProduct.lift B as a witness.
TensorProduct.ext' closes uniqueness from agreement on every pure tensor, without specifying
coordinates for the surrounding spaces.
-/

/-!
### 72 · Tensor bases and geometry

[Theory](books/Operators.pdf#page=239) · [Practice](books/Operators.pdf#page=240) · [Lean proofs](books/Operators.pdf#page=241)

Why does a product of vector spaces add dimensions while a tensor product multiplies them? A
coordinate in the tensor product records a pair of basis labels.

Definition. Given bases b and c, the tensor basis is indexed by pairs (i,j) with vector bᵢ ⊗ cⱼ.
For real inner product spaces the canonical pairing of pure tensors multiplies the pairings in
the two factors.

Reading note. The product rule for norms below concerns a pure tensor. For sums, one must
include cross terms when expanding the squared norm.

Lemma 72.1. Evaluate the tensor basis associated with b and c at the pair (i,j).

Proof. Its construction pairs the two labeled basis vectors by the tensor map. The lifted
products of coordinate functionals read one at the chosen pair and zero on every other pair,
identifying this vector as bᵢ ⊗ cⱼ.
-/

theorem pairedBasisElement {ι κ : Type} (b : Basis ι K V) (c : Basis κ K W)
    (i : ι) (j : κ) : b.tensorProduct c (i,j) = b i ⊗ₜ[K] c j := by
  exact Basis.tensorProduct_apply b c i j

/-!
Theorem 72.2. For finite-dimensional spaces over the same field, the dimension of their tensor
product is the product of their dimensions.

$`\dim_K(V\otimes_K W)=(\dim_K V)(\dim_K W)`

Proof. Choose a basis of each space. Bilinearity expands every pure tensor in the paired family.
This suffices for spanning, and the lifted coordinate products establish independence. The size
of the Cartesian product of the two finite index sets is the product of their sizes.

Let b∗ᵢ and c∗ⱼ denote coordinate functionals. The product b∗ᵢ(x)c∗ⱼ(y) is bilinear. Its lift
reads one chosen coefficient of a tensor expansion. Applying it to a vanishing sum forces that
coefficient to vanish, one pair at a time.
-/

theorem pairedDimension [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V ⊗[K] W) = finrank K V * finrank K W := by
  exact Module.finrank_tensorProduct

/-!
Example 72.3. If V has dimension two and W has dimension three, find the dimension of V ⊗ W.

Calculation. A two-element basis paired with a three-element basis gives two rows of three
labels each. By the dimension formula these six labels account for the entire tensor product.
-/

theorem tensorTwoByThree [FiniteDimensional K V] [FiniteDimensional K W]
    (hv : finrank K V = 2) (hw : finrank K W = 3) :
    finrank K (V ⊗[K] W) = 6 := by
  rw [pairedDimension, hv, hw]

/-!
Exercise 72.4. For four vectors of the same real inner product space, evaluate the inner product
of x ⊗ y and u ⊗ v.

Hint. Expand the inner product of two pure tensors using the two factor pairings.

Solution. First pair x with u and y with v. Multiplying the two numbers gives a pairing bilinear
in each tensor’s two generating inputs. It extends in each argument by the universal property.
This is the defining product inner product.
-/

theorem tensorRealPairing (x y u v : H) :
    ⟪x ⊗ₜ[ℝ] y, u ⊗ₜ[ℝ] v⟫ = ⟪x,u⟫ * ⟪y,v⟫ := by
  exact TensorProduct.inner_tmul ℝ x u y v

/-!
Exercise 72.5. Find the norm of x ⊗ y in the tensor square of a real inner product space.

Hint. Put the same pure tensor in both slots and use the squared norm identity.

Solution. The squared norm is the self-pairing. By the preceding result this equals ‖x‖²‖y‖².
Both lengths are nonnegative, so taking the nonnegative square root gives ‖x‖‖y‖.
-/

theorem tensorRealLength (x y : H) : ‖x ⊗ₜ[ℝ] y‖ = ‖x‖ * ‖y‖ := by
  exact TensorProduct.norm_tmul x y

/-!
Scope. With two basis vectors in V and three in W, the six basis tensors are indexed by pairs.
If either space is zero, there are no pairs, giving the empty basis of the zero tensor product.

Reading note. The space H in the last two declarations has a real inner product. The tensor
product uses the same base field in both factors. In contrast, the dimension theorem uses
arbitrary fields and ordinary vector spaces.
-/

/-!
### Workshop 9 · When a composite loses volume

[Workshop in print](books/Operators.pdf#page=256) · [Revision paper](books/Operators.pdf#page=242)

Prerequisites. Lessons 25, 69 and 70.

Exercise 9.6. Two square matrices over a field act in succession. Prove that their product has
determinant zero exactly when at least one of the individual determinants vanishes.

Hint. Compare the product test from Workshop 4. Which two scalars now play the role of the
evaluations?

Solution. Multiplicativity in 69.2 gives det(AB)=det(A)det(B). A zero factor makes the product
zero. Conversely, if the product is zero and det(A) is nonzero, multiply by its inverse to
obtain det(B)=0. This exhausts the possibilities. The field property is used after taking
determinants.

Scope. This calculation does not choose which factor fails. For example, if both matrices are
zero in positive dimension, both determinants vanish. The mathematical or is inclusive.
-/

theorem volumeLoss (A B : Matrix n n K) :
    (A*B).det = 0 ↔ A.det = 0 ∨ B.det = 0 := by
  rw [detMultiplicative, mul_eq_zero]

end MathBooks.Operators
end
