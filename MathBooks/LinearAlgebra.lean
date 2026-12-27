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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace MathBooks.LinearAlgebra

open Matrix Module
open scoped Matrix Kronecker TensorProduct RealInnerProductSpace ComplexOrder

/-!
# Linear Algebra

[Open the book](books/LinearAlgebra.pdf#page=1)

How many solutions can a system of five equations in eight unknowns have? The count of
equations alone cannot settle consistency. Keep this question until Chapter 17, where rank
and the dimension of a kernel turn it into a calculation.

Read the first four parts in order for a first course. Each chapter includes a proof and
four problems. Workshops develop a related topic through a lemma, a theorem, a calculation
and two further exercises. Attempt each problem before consulting the hints. The printed
solutions are collected at the back.

The later parts study particular results in algebra, analysis and computation. Read the
scope notes when moving from a finite model to a general claim. A real polynomial used to
explore an integer or probability model is defined for all real t. Interpret a value in the
original model only when it satisfies that model’s restrictions.

## Chapter 0 · Logic, sets and notation

A proposition has a truth value. To prove P implies Q, assume P and derive Q. Its converse
asks for the reverse implication. An equivalence requires both. To prove a statement about
every element of a set, choose an arbitrary member. To disprove it, give one member that
fails the test. For an existence claim exhibit a witness and check its required properties.

A set is determined by its members. Write x ∈ S for membership and S ⊆ T if every member of
S belongs to T. Intersection requires both membership tests, union at least one. Equality
follows from the two inclusions. The Cartesian product consists of ordered pairs, equal
exactly when both coordinates agree.

A function f from X to Y assigns one output to each input. Its image consists of all outputs
attained. It is injective when equal outputs force equal inputs, and surjective when the
image is all of Y. A bijection has both properties, so choosing the unique preimage defines
an inverse. The composite g ∘ f acts by g(f(x)).

We write ℕ for natural numbers starting at zero, ℤ for integers, ℚ for rational numbers and
ℝ for real numbers. A complex number a+bi has real coordinates a,b, with i²=−1. Conjugation
replaces b by −b. Numerical examples use real scalars unless specified otherwise.

Notation. K is a field and V, W are vector spaces. A column in Kⁿ is an ordered list of n
scalars. An m by n matrix has m rows and n columns. Ax consists of the row sums of products
with x. The transpose Aᵀ exchanges indices, Aᴴ also conjugates. For a linear map T, ker T
denotes inputs sent to zero and im T denotes its image. Rank is the dimension of this image.

Notation. The span of S contains all finite linear combinations from S. Dimension counts
basis vectors in finite dimension. The trace tr A sums diagonal entries. The characteristic
polynomial is χ\_A(t)=det(tI−A). The adjugate adj A is the transpose of the cofactor matrix.
The relation A ⪯ B means that B−A is positive semidefinite.

## Reading a Lean proof

The project uses Lean 4.36.0, Mathlib and Verso v4.36.0. In a scratch file, import Mathlib
supplies the full library. The book imports the individual modules it uses. A variable in
braces is inferred from context. Square brackets request a structure such as a field. In a
proof, rw substitutes equals, exact supplies a term of the goal type and ring checks
polynomial identities.

For example, the first theorem quantifies over a field K. Its input ha rules out zero, so
multiplication by the inverse of a is legitimate. In each section the Lean signature records
the domain and the precise claim. The scope notes distinguish computations in coordinates
from conclusions about whole spaces.
-/

/-!
## 1. Scalars and proof

[Read chapter 1](books/LinearAlgebra.pdf#page=13)

Part 1 · Equations and matrices. What stays true when we rewrite a system? A linear equation
fixes a weighted sum of the unknowns. Stack the coefficient rows into a matrix A and the
target values into a column b. The augmented array places b beside A. A reversible change of
rows preserves every solution because its inverse recovers the original equations.

Prerequisites. Arithmetic and the conventions of Chapter 0.

A field K has associative, commutative addition and multiplication, distinct identities 0
and 1, additive inverses, and a multiplicative inverse a⁻¹ for every a ≠ 0. Multiplication
distributes over addition. In ℝ one can compare signs. In ℂ, i² = −1 precludes a compatible
order because every square in an ordered field is nonnegative. Read ∀ as ‘for every’ and ∃
as ‘there exists’. An implication P ⇒ Q rules out P true with Q false. Its contrapositive,
¬Q ⇒ ¬P, rules out precisely the same case.

Example. Over the reals, 3x = 3y forces equality. At a = 0 every pair satisfies the
equation. Divide by the nonzero scalar 3. Multiplication by zero would send both sides to
zero whatever x and y were.
-/

theorem f01Real (x y : ℝ) (h : 3*x = 3*y) : x = y := by
  linarith

/-!
Theorem. In a field, ax = ay and a ≠ 0 imply x = y.

Proof. Cancellation and uniqueness. Suppose a ≠ 0 and ax = ay. Multiplying both sides by a⁻¹
gives a⁻¹(ax) = a⁻¹(ay). Associativity allows us to group the first two factors. Now a⁻¹a =
1, so 1x = 1y and x = y. In particular any two candidates b,c with ab = 1 = ac coincide.
Thus the inverse guaranteed by the field laws is unique. In the field of residues modulo 5,
multiplying 0,1,2,3,4 by 3 gives 0,3,1,4,2 respectively. The value 1 appears just once.
-/

section
variable {K : Type} [Field K]

theorem scalarCancel {a x y : K} (ha : a ≠ 0) (h : a*x = a*y) : x = y := by
  exact mul_left_cancel₀ ha h

end

/-!
Scope. Cancellation needs a nonzero multiplier. In a field that condition supplies a
multiplicative inverse. Before dividing, state why the proposed divisor has an inverse in
the field you are using.

### Problems
-/

/-!
Exercise. Solve 3x = 1 in the field of five elements.

Hint. Before dividing, state why the proposed divisor has an inverse in the field you are
using.

Solution. Since 3·2 = 6 ≡ 1 modulo 5, multiply by 2 to get x = 2. Cancellation gives
uniqueness.
-/

theorem f01Residue (x : Fin 5) : 3 * x = 1 ↔ x = 2 := by
  revert x
  decide

/-!
Exercise. Can zero distinguish 1 from 0 by multiplication in a field?

Hint. Evaluate both products.

Solution. Both products are zero by distributivity, although 1 ≠ 0. Dropping the nonzero
hypothesis makes cancellation false.
-/

theorem f01Failure {F : Type} [Field F] :
    (0 : F) * 1 = 0 * 0 ∧ (1 : F) ≠ 0 := by
  simp

/-!
Exercise. Prove that a scalar cannot have two distinct multiplicative inverses.

Hint. Compare the two products with 1.

Solution. If ab = 1 = ac, then a cannot vanish, since otherwise 0 = 1. Cancel a from ab = ac
to get b = c.
-/

theorem f01Unique {F : Type} [Field F] (a b c : F)
    (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  have ha : a ≠ 0 := by
    intro h
    simp [h] at hb
  exact mul_left_cancel₀ ha (hb.trans hc.symm)

/-!
Exercise. Show that distinct inputs remain distinct under multiplication by a nonzero
scalar.

Hint. Use the contrapositive of cancellation.

Solution. If ax = ay held, cancellation would imply x = y, contrary to the hypothesis. Thus
ax ≠ ay.
-/

theorem f01Distinct {F : Type} [Field F] (a x y : F)
    (ha : a ≠ 0) (h : x ≠ y) : a * x ≠ a * y := by
  intro e
  exact h (mul_left_cancel₀ ha e)

/-!
### Workshop 1 · Scalars and complex arithmetic

A real square cannot be negative. What changes if we introduce one number whose square is −1
and keep the usual distributive law?

Definition. A field K has commutative and associative addition and multiplication. Addition
has inverses and identity 0. Nonzero scalars have multiplicative inverses and identity 1 ≠
0. Multiplication distributes over addition. In the complex field every z has a unique
expression a+bi with real a,b and i² = −1. Its conjugate is a−bi.

The two mixed terms cancel because complex multiplication commutes. The remaining term −b²i²
contributes positively. Consequently the product is real, making the conjugate a useful
factor when the original denominator is complex.

Reading note. Conjugation reverses the sign of the imaginary part. Negation reverses both
parts. Try both operations on a number with nonzero real and imaginary parts.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Show that the multiplicative inverse of i in the complex field is −i.

Proof. The product i(−i) equals −i², hence 1. Commutativity gives the same product in the
other order. This exhibits −i as the inverse.
-/

theorem imaginaryInverse : Complex.I⁻¹ = -Complex.I := by
  exact Complex.inv_I

/-!
Theorem. For real a,b, multiplying a+bi by a−bi gives the real number a²+b².

Proof. Use the difference of two squares to rewrite the product as a²−b²i². Insert i² = −1.
This turns the subtraction into addition and leaves no imaginary term.
-/

theorem conjugateScalarProduct (a b : ℝ) :
    (a+b*Complex.I)*(a-b*Complex.I) = (a:ℂ)^2+(b:ℂ)^2 := by
  rw [← sq_sub_sq, mul_pow, Complex.I_sq]
  ring

/-!
Example. Multiply 2+3i by 4−i, expressing the answer in real and imaginary parts.

Proof. Expanding yields 8−2i+12i−3i². Replace the last term by 3. Combining the remaining
contributions gives 11 for the real part and 10 for the imaginary part.
-/

theorem complexPairCalculation :
    (2+3*Complex.I)*(4-Complex.I) = 11+10*Complex.I := by
  linear_combination -3 * Complex.I_sq

/-!
Exercise. Prove that four successive multiplications by i return every complex number z to
its starting value.

Hint. First compute i² and square again. For the equation in z, multiply both sides by the
inverse of i.

Solution. Each pair of multiplications contributes i² = −1. Combining two such pairs gives
(−1)(−1) = 1. Multiplication by this scalar fixes every z, including zero.
-/

theorem fourTurns (z : ℂ) : Complex.I^4 * z = z := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Complex.I_sq]
  ring

/-!
Exercise. Solve iz = w for z over the complex numbers and verify the equivalence in both
directions.

Hint. First compute i² and square again. For the equation in z, multiply both sides by the
inverse of i.

Solution. Multiplying by −i undoes multiplication by i. Thus any solution equals −iw.
Conversely i(−iw) = (−i²)w = w, so this value always works.
-/

theorem recoverFromImaginary (z w : ℂ) :
    Complex.I*z = w ↔ z = -Complex.I*w := by
  rw [← Complex.inv_I]
  constructor
  · rintro rfl
    exact (inv_mul_cancel_left₀ Complex.I_ne_zero z).symm
  · rintro rfl
    exact mul_inv_cancel_left₀ Complex.I_ne_zero w

end

/-!
Reading note. Lean writes Complex.I for i and coerces a real coefficient into ℂ when needed.
The tactic ring treats i as a symbol until we use its defining square.
-/

/-!
## 2. Vectors and combinations

[Read chapter 2](books/LinearAlgebra.pdf#page=16)

Prerequisites. 1 · Scalars and proof.

Start with a field K. An ordered n-tuple assigns one scalar to each of n positions. Add
tuples and scale them entry by entry. More generally, a vector space is an abelian group
under addition with scalar action satisfying 1v = v, (ab)v = a(bv), a(u+v) = au+av and
(a+b)v = av+bv. These rules hold pointwise for functions from any set to K, including
tuples. A linear combination is a finite sum of scalar multiples. In ℝ² the opposite corner
of the parallelogram on u,v is u+v because the paths u then v and v then u agree.

Example. For v = (1,−2), adding 3v and −v gives (2,−4) = 2v. In the first coordinate add 3
and −1. In the second add −6 and 2. The two sums are exactly twice the entries of v.
-/

theorem f02Twice (v : ℝ × ℝ) : (3 : ℝ) • v + -v = (2 : ℝ) • v := by
  module

theorem f02Point : (2 : ℝ) • ((1, -2) : ℝ × ℝ) = (2, -4) := by
  ext <;> norm_num

/-!
Theorem. For any vector v over K, av + bv = (a + b)v.

Proof. To combine two weights, fix a coordinate j. The jth entry of av+bv is avⱼ+bvⱼ.
Distributivity in K makes this (a+b)vⱼ, exactly the jth entry of (a+b)v. Equality at each
coordinate proves tuple equality. In an abstract vector space this identity is one of the
scalar laws. It still works in the binary field, where v+v = (1+1)v = 0. In ℝ³, by contrast,
(1,0,1)+(1,0,1) = (2,0,2).
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem combineWeights (a b : K) (v : V) : a • v + b • v = (a+b) • v := by
  exact (add_smul a b v).symm

end

/-!
Scope. The scalars share a single vector. No independence hypothesis enters this
distributive law. Coordinates belong to a chosen basis. The vector itself can have many
coordinate descriptions.

### Problems
-/

/-!
Exercise. Express (7,1) using u = (1,1) and v = (1,−1).

Hint. Coordinates belong to a chosen basis. The vector itself can have many coordinate
descriptions.

Solution. The two coordinates require a + b = 7 and a − b = 1. Adding gives a = 4, then b =
3.
-/

theorem f02Weights (a b : ℝ) :
    (a + b = 7 ∧ a - b = 1) ↔ (a = 4 ∧ b = 3) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise. In the binary plane, add (1,1) and (1,0).

Hint. Reduce each sum modulo 2.

Solution. First coordinates sum to 0 and second coordinates to 1. The result is (0,1).
-/

theorem f02Binary :
    ((1, 1) : Fin 2 × Fin 2) + (1, 0) = (0, 1) := by
  decide

/-!
Exercise. Find the value of af + bg at a point t for real-valued functions.

Hint. Apply the pointwise definitions in order.

Solution. First scale the value f(t) by a and the value g(t) by b. Adding the resulting
numbers gives af(t)+bg(t).
-/

theorem f02Value {X : Type} (f g : X → ℝ) (a b : ℝ) (t : X) :
    (a • f + b • g) t = a * f t + b * g t := by
  rfl

/-!
Exercise. Show that the displacement from u−v to u+v is independent of u.

Hint. Subtract the starting position.

Solution. The difference (u+v)−(u−v) equals u+v−u+v. Commuting terms and cancelling u gives
v+v.
-/

theorem f02Displacement {E : Type} [AddCommGroup E] (u v : E) :
    (u + v) - (u - v) = v + v := by
  abel

/-!
### Workshop 2 · Coordinates as functions

A column vector can be long, yet verifying an identity between two columns requires only one
calculation with an arbitrary coordinate.

Definition. For a finite index set I, write Kᴵ for the functions from I to K. Equality means
agreement at every index. Addition and scalar multiplication are performed separately at
each coordinate.

First form the two scaled tuples. At coordinate j the results are a times the old jth entry
and b times its counterpart. Adding now accesses only those two entries. There is no
interaction between different indices.

Reading note. Do not confuse the scalar a with the constant tuple whose entries equal a. The
index set determines how many entries the latter has.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For tuples x,y indexed by I with entries of any common type, equality holds exactly
when x(j) = y(j) at every j.

Proof. Equal functions have the same value at any chosen input. Conversely, if all values
match, their assignments agree everywhere on the shared index set. Function extensionality
then gives equality.
-/

theorem tupleIdentity {I A : Type} (x y : I → A) : x = y ↔ ∀ j, x j = y j := by
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-!
Theorem. For scalars a,b and tuples x,y, the jth entry of ax + by is ax(j) + by(j).

Proof. By pointwise addition the required entry is the sum of the jth entries of ax and by.
Pointwise scaling gives a times x(j) and b times y(j) respectively.
-/

theorem combinationEntry {I : Type} (a b : K) (x y : I → K) (j : I) :
    (a • x + b • y) j = a*x j + b*y j := by
  rfl

/-!
Example. Compute 3(2,−1) − 2(1,4) in the real coordinate plane.

Proof. The scaled pairs are (6,−3) and (2,8). Subtracting component by component gives 6−2 =
4 and −3−8 = −11, so the resulting pair is (4,−11).
-/

theorem scaledCoordinatePair :
    (3:ℝ) • ((2,-1) : ℝ × ℝ) - (2:ℝ) • ((1,4) : ℝ × ℝ) =
    (4,-11) := by
  ext <;> norm_num

/-!
Exercise. Can a real scalar times (1,0) equal (5,1)? Prove your answer.

Hint. For the first exercise compare the second entries. For the second, add the two
coordinate equations before subtracting them.

Solution. All multiples of the proposed vector have second coordinate zero. The requested
target has second coordinate one. Equality would therefore force the contradiction 0 = 1.
-/

theorem impossibleScale : ¬∃ t : ℝ, t • ((1,0) : ℝ × ℝ) = (5,1) := by
  rintro ⟨t,h⟩
  have e := congrArg Prod.snd h
  norm_num at e

/-!
Exercise. Determine all real a,b satisfying (a+b,a−b) = (9,3).

Hint. For the first exercise compare the second entries. For the second, add the two
coordinate equations before subtracting them.

Solution. Adding the coordinate equations gives 2a = 12. Thus a = 6 and substitution gives b
= 3. The pair (6,3) also satisfies both original equations, proving equivalence.
-/

theorem coordinateReconstruction (a b : ℝ) :
    (a+b,a-b) = (9,3) ↔ a = 6 ∧ b = 3 := by
  rw [Prod.mk.injEq]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end

/-!
Reading note. A tuple in Kᴵ has Lean type I → K. The proof funext turns equality of such
functions into a pointwise obligation at each index.
-/

/-!
### Workshop 3 · The additive structure of a vector space

Coordinates make cancellation look automatic. Which rules justify subtracting a vector on
both sides when the vectors are polynomials or functions?

Definition. A vector space V over K has an abelian group of vectors under addition, so
addition is associative and commutative, has a zero and admits inverses. Scalar
multiplication satisfies 1v = v, (ab)v = a(bv), (a+b)v = av+bv and a(u+v) = au+av. The
additive identity is 0, the inverse of v is −v and subtraction means addition of an inverse.

An equation with one unknown translate is reversible. Adding −u to both sides recovers x.
Starting instead from the proposed answer and adding u gives v. This second check
establishes existence as well as ruling out alternative values.

Reading note. The inverse −v here belongs to the additive group. General vectors need no
multiplicative inverse, so dividing by v is usually meaningless.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For vectors u,x,y, prove that u+x = u+y forces x = y.

Proof. Add −u on the left of both sides. Associativity groups each inverse with u. The two
copies of −u+u become zero, which disappears under addition.
-/

theorem vectorCancelLeft (u x y : V) (h : u+x = u+y) : x = y := by
  exact add_left_cancel h

/-!
Theorem. For vectors u,v,x, the equation u+x = v holds exactly when x = v−u.

Proof. Subtract u from both sides of u+x = v. Commutativity and associativity cancel the
added vector on the left, leaving x = v−u. Adding u back recovers the original equality.
-/

theorem translationEquation (u v x : V) : u+x = v ↔ x = v-u := by
  rw [add_comm u x, eq_sub_iff_add_eq]

/-!
Example. Solve (2,−3) + x = (7,1) in the real coordinate plane.

Proof. Subtract (2,−3) from (7,1). The first coordinate becomes 7−2 = 5 and the second
becomes 1−(−3) = 4. Thus x = (5,4) is the unique solution.
-/

theorem pairTranslation (x : ℝ × ℝ) : (2,-3)+x = (7,1) ↔ x = (5,4) := by
  rw [translationEquation]
  norm_num

/-!
Exercise. Which vectors x satisfy x+x = x? Show that the answer is precisely the zero
vector.

Hint. For the first exercise subtract x. For the second, replace each difference by a sum
and its inverse.

Solution. Write the right side as x+0. Cancelling x proves that any solution equals zero.
The converse follows by adding the zero vector to itself.
-/

theorem additiveIdempotent (x : V) : x+x = x ↔ x = 0 := by
  constructor
  · intro h
    exact vectorCancelLeft x x 0 (h.trans (add_zero x).symm)
  · rintro rfl
    exact add_zero _

/-!
Exercise. Verify that the displacements v−u and w−v add to w−u for any three vectors.

Hint. For the first exercise subtract x. For the second, replace each difference by a sum
and its inverse.

Solution. Expand the differences as v+(−u) and w+(−v). Reorder terms to place v next to −v.
Those terms cancel, leaving w+(−u).
-/

theorem chainDifferences (u v w : V) : (v-u)+(w-v) = w-u := by
  abel

end

/-!
Reading note. These calculations use only the additive group structure. Mathlib can
therefore omit the scalar field entirely from the types of the five declarations.
-/

/-!
### Workshop 4 · Scalar multiplication and cancellation

How can we tell whether a zero product was caused by the coefficient or by the vector? The
field axiom about inverses answers this question.

Definition. Scalar multiplication satisfies 1v = v, (ab)v = a(bv), (a+b)v = av+bv and a(u+v)
= au+av. Together with the additive laws these are the vector space axioms.

There are two cases before any division. If a vanishes, there is nothing to recover.
Otherwise its field inverse acts on both sides of the equation. This separates scalar
arithmetic from the structure of the underlying vectors.

Reading note. Keep track of the two zero symbols. In a = 0 the zero belongs to K, while in v
= 0 the zero belongs to V.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Multiplying any vector by the scalar zero gives the zero vector.

Proof. Let w = 0v. Distributing (0+0)v shows w = w+w. The additive cancellation result for
an idempotent vector gives w = 0.
-/

theorem zeroScalarActs (v : V) : (0:K) • v = 0 := by
  exact zero_smul K v

/-!
Theorem. For a scalar a in K and v in V, av = 0 iff a = 0 or v = 0.

Proof. Assume av = 0. If a is nonzero, act by its inverse. The left side becomes 1v = v, and
the right side remains zero by distributivity. Conversely either zero factor gives zero.
-/

theorem zeroScalarCriterion (a : K) (v : V) : a • v = 0 ↔ a = 0 ∨ v = 0 := by
  exact smul_eq_zero

/-!
Example. Simplify (a+b)v − av for arbitrary scalars a,b and a vector v.

Proof. The axiom for scalar addition expands the first term as av+bv. Subtracting av cancels
its contribution, leaving bv regardless of the dimension of V.
-/

theorem collectRepeatedVector (a b : K) (v : V) :
    (a+b) • v - a • v = b • v := by
  rw [add_smul, add_sub_cancel_left]

/-!
Exercise. Suppose v is nonzero and av = bv. Prove a = b.

Hint. For the first exercise put the two coefficients on one side. For the second, factor a
out of the vector difference.

Solution. Move all terms to one side and factor out v to obtain (a−b)v = 0. Since the vector
is nonzero, the scalar factor must vanish. Therefore a = b.
-/

theorem coefficientCancel (a b : K) (v : V) (hv : v ≠ 0) (h : a • v = b • v) :
    a = b := by
  exact smul_left_injective K hv h

/-!
Exercise. Suppose a is a nonzero scalar and au = av. Prove u = v.

Hint. For the first exercise put the two coefficients on one side. For the second, factor a
out of the vector difference.

Solution. Subtracting the scaled vectors yields a(u−v) = 0. The coefficient is nonzero, so
the difference vector vanishes. Hence the original two vectors agree.
-/

theorem cancelDilation (a : K) (u v : V) (ha : a ≠ 0) (h : a • u = a • v) :
    u = v := by
  exact smul_right_injective V ha h

end

/-!
Reading note. Lean writes a • v for scalar multiplication. The notation distinguishes this
operation from field multiplication a∗b even when V happens to be the field itself.
-/

/-!
## 3. Lines, planes and affine coordinates

[Read chapter 3](books/LinearAlgebra.pdf#page=22)

Prerequisites. 2 · Vectors and combinations.

With tuple arithmetic available, distinguish positions from displacements. The difference of
two points is a vector, and adding a vector to a point moves it. The line through distinct
points x,y consists of x+t(y−x) for scalar t. Its barycentric weights 1−t and t interpolate
between the endpoints for real 0 ≤ t ≤ 1 and extrapolate outside that interval. More
generally, weights summing to 1 define an affine combination of points. An implicit plane in
three-space is ax+by+cz=d with at least one coefficient nonzero. Substituting a line into
this equation gives a single scalar equation.

Example. The midpoint of (0,2) and (4,0) is (2,1). Shifting both by (1,1) moves it to (3,2).
Average the two x coordinates and the two y coordinates separately. A common shift is added
twice in the numerator and divided by two.
-/

theorem f03Shift :
    (((0+4)/2, (2+0)/2) : ℝ × ℝ) = (2,1) ∧
    (((0+1+(4+1))/2, (2+1+(0+1))/2) : ℝ × ℝ) = (3,2) := by
  norm_num

/-!
Theorem. Translating both endpoints by z translates (1−t)x + ty by z.

Proof. Let the weights be a,b with a+b=1, and let z be a displacement. Expanding
a(x+z)+b(y+z) gives ax+az+by+bz. Regrouping gives ax+by+(a+b)z = ax+by+z. Thus a change of
origin changes the combination exactly as it changes a point. Weights summing to zero
instead make the translation disappear, as for the vector y−x. The line formula is the case
a=1−t, b=t.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem affineShift (t : K) (x y z : V) :
    (1-t) • (x+z) + t • (y+z) = (1-t) • x + t • y + z := by
  module

end

/-!
Scope. The weights sum to one even when the parameter lies outside the real unit interval.
For a combination of points, check whether the weights add to one. That is what preserves
translations.

### Problems
-/

/-!
Exercise. Where does (1,2,0) + t(2,−1,3) meet x + y + z = 7?

Hint. For a combination of points, check whether the weights add to one. That is what
preserves translations.

Solution. The coordinate sum is 3 + 4t, so t = 1. Substitution gives (3,1,3).
-/

theorem f03Meet (t : ℝ) :
    (1 + 2*t) + (2 - t) + 3*t = 7 ↔ t = 1 := by
  constructor <;> intro h <;> linarith

theorem f03Point :
    ((1 + 2*1, 2 - 1, 3*1) : ℝ × ℝ × ℝ) = (3, 1, 3) := by
  norm_num

/-!
Exercise. Find the midpoint of (0,2) and (4,0).

Hint. Use equal weights with total 1.

Solution. Both weights equal 1/2. Averaging the first coordinates gives 2 and averaging the
second gives 1.
-/

theorem f03Midpoint :
    (((0 + 4) / 2, (2 + 0) / 2) : ℝ × ℝ) = (2, 1) := by
  norm_num

/-!
Exercise. Which point of (1+t,2−t,t) lies in the plane x+y=4?

Hint. Add the first two coordinates.

Solution. Their sum is always 3, so there is no intersection.
-/

theorem f03Parallel (t : ℝ) : (1 + t) + (2 - t) ≠ 4 := by
  linarith

/-!
Exercise. If a weighted sum of two real points respects every translation, what must a+b be?

Hint. Translate two origins by one unit.

Solution. Use x=y=0 and z=1. The left side becomes a+b and the right side is 1. This proves
necessity even if negative weights are allowed.
-/

theorem f03Necessary (a b : ℝ)
    (h : ∀ x y z : ℝ, a*(x+z)+b*(y+z) = a*x+b*y+z) :
    a + b = 1 := by
  simpa using h 0 0 1

/-!
## 4. Elimination as an equivalence

[Read chapter 4](books/LinearAlgebra.pdf#page=24)

Prerequisites. 1 · Scalars and proof • 3 · Lines, planes and affine coordinates.

A matrix is a rectangular array of scalars. Each row of an augmented matrix \[A | b\] lists
the coefficients of one linear equation followed by its right side. For a proposed input,
subtract the right side from the left to form a residual. A solution makes all residuals
vanish. Swapping equations merely reorders the tests. Scaling an entire equation by a
nonzero scalar is reversed by scaling by its inverse. Adding c times one row to another is
reversed by adding −c times the unchanged row. Forward elimination clears entries below
successive leading coefficients, leaving equations to solve from the bottom upward.

Example. In x + y = 3 and 2x + 3y = 7, subtract twice the first row. Then y = 1 and x = 2.
The new second equation has coefficients 2−2=0 and 3−2=1. Its right side is 7−6=1.
Substitution back into the original two equations checks the pair.
-/

theorem f04Intersection (x y : ℝ) :
    (x+y = 3 ∧ 2*x+3*y = 7) ↔ (x = 2 ∧ y = 1) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Theorem. For residuals r and s in K, r = s = 0 iff r = 0 and s + cr = 0.

Proof. Row equivalence preserves the entire solution set. For fixed input, let r,s in K be
the residuals of the two rows. If r=s=0, then r=0 and s+cr=0. Conversely these last
equations give s=(s+cr)−cr=0. Other residuals are untouched. Swaps and nonzero scalings
preserve vanishing by reordering and cancellation. Applying these equivalences one after
another proves the assertion for any finite sequence of elementary operations. Replacing
just the coefficients without replacing b would fail to produce the residual s+cr.
-/

section
variable {K : Type} [Field K]

theorem rowReplace (r s c : K) : (r = 0 ∧ s = 0) ↔ (r = 0 ∧ s+c*r = 0) := by
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by simpa [h] using k⟩

end

/-!
Scope. Both directions concern the vanishing of two residuals, including the right-hand
sides. Always perform a row operation on the right-hand side too. Write the inverse
operation to test equivalence.

### Problems
-/

/-!
Exercise. Solve 2x − y = 4 and 6x + y = 12 by one row replacement.

Hint. Always perform a row operation on the right-hand side too. Write the inverse operation
to test equivalence.

Solution. Subtract three times row one from row two to get 4y = 0. Thus y = 0 and x = 2.
-/

theorem f04Solve (x y : ℝ) :
    (2*x-y = 4 ∧ 6*x+y = 12) ↔ (x = 2 ∧ y = 0) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise. Reverse a row replacement s ↦ s+cr while retaining r.

Hint. Apply the negative multiplier.

Solution. Adding (−c)r gives s+cr−cr=s.
-/

theorem f04Reverse {F : Type} [Field F] (s c r : F) :
    (s + c*r) + (-c)*r = s := by
  ring

/-!
Exercise. Show that multiplying a residual by a nonzero scalar preserves its zero set.

Hint. Use the zero-product property.

Solution. A field product vanishes only when one factor does. Since the multiplier cannot
vanish, the residual must. The converse follows by multiplication by zero.
-/

theorem f04Scale {F : Type} [Field F] (c r : F) (hc : c ≠ 0) :
    c * r = 0 ↔ r = 0 := by
  simp [mul_eq_zero, hc]

/-!
Exercise. Replace the second equation of x+y=3, 2x+3y=7 to isolate y. Prove equivalence.

Hint. Subtract twice the entire first equation.

Solution. The new right side is 7−2·3=1. Subtraction gives y=1. Conversely adding twice
x+y=3 to y=1 restores 2x+3y=7.
-/

theorem f04Replace (x y : ℝ) :
    (x + y = 3 ∧ 2*x + 3*y = 7) ↔ (x + y = 3 ∧ y = 1) := by
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

/-!
## 5. Pivots and free parameters

[Read chapter 5](books/LinearAlgebra.pdf#page=26)

Prerequisites. 4 · Elimination as an equivalence.

Row operations put a matrix in echelon form when zero rows are last and the first nonzero
entry, or pivot, of each successive nonzero row lies farther right. Reduced echelon form
(RREF) requires each pivot to be 1 and alone in its column. Scan left to right, swapping a
nonzero candidate into place, scaling it to 1 and clearing its column above and below.
Earlier pivot columns remain fixed because the new row vanishes there. Each step uses a new
column, so the procedure terminates. Nonpivot coefficient columns correspond to free
variables.

Example. For x + 2y = 5, put y = t. The solutions are (5−2t,t), a whole line over the reals.
Subtract twice the second coordinate to determine x. Conversely, adding 2t to 5−2t always
recovers 5.
-/

theorem f05Line (x y : ℝ) : x + 2*y = 5 ↔ x = 5 - 2*y := by
  rw [eq_sub_iff_add_eq]

/-!
Theorem. Over K, x + ay = b iff x = b − ay.

Proof. Subtract ay from both sides to obtain x=b−ay. Adding ay back recovers the original
equation. These operations are inverses in the additive group of K.
-/

section
variable {K : Type} [Field K]

theorem freeVariable (x a y b : K) : x + a*y = b ↔ x = b - a*y := by
  exact eq_sub_iff_add_eq.symm

end

/-!
Theorem. Reduced echelon matrices with the same row space have the same nonzero rows. With
the rows in increasing pivot order the lists agree.
-/

/-!
Proof. RREF is unique. Reversible operations preserve the set of all linear combinations of
rows. In reduced form, the first nonzero entry of any nonzero combination occurs at the
earliest pivot whose row has nonzero weight. Thus the possible leading positions determine
the pivots. Two reduced forms must have matching pivot columns. Corresponding rows agree
there, so their difference is a row combination vanishing in every pivot column and must be
zero. In an augmented matrix a row 0=c is contradictory exactly when c ≠ 0. Otherwise every
choice of free entries determines exactly one value for each pivot variable by subtraction.
For example x+y+z=1 has the plane (1−s−t,s,t) of solutions. The formal argument omits zero
rows and names the pivot column of row i by p(i). It reconstructs any row combination x with
weights x at those pivots. It then identifies its first nonzero position and matches each
reduced row to a row of any other reduced form with the same span. Applying this in both
directions gives identical nonzero rows, whose order is fixed by their pivots.
-/

theorem f05Rebuild {F : Type} [Field F] {m n : ℕ}
    (A : Fin m → Fin n → F) (p : Fin m → Fin n)
    (red : ∀ i j, A i (p j) = if i = j then 1 else 0)
    (x : Fin n → F) (hx : x ∈ Submodule.span F (Set.range A)) (k : Fin n) :
    x k = ∑ i, x (p i) * A i k := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simp [red, ite_mul]
  | zero => simp
  | add y z _ _ h g =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h, g]
  | smul a y _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h]

theorem f05Pivot {F : Type} [Field F] {m n : ℕ}
    (A : Fin m → Fin n → F) (p : Fin m → Fin n)
    (red : ∀ i j, A i (p j) = if i = j then 1 else 0)
    (lead : ∀ i j, j < p i → A i j = 0)
    (x : Fin n → F) (hx : x ∈ Submodule.span F (Set.range A))
    (k : Fin n) (nz : x k ≠ 0) (z : ∀ j, j < k → x j = 0) :
    k ∈ Set.range p := by
  by_contra h
  apply nz
  rw [f05Rebuild A p red x hx k]
  apply Finset.sum_eq_zero
  intro i _
  rcases lt_trichotomy (p i) k with l | e | g
  · rw [z _ l, zero_mul]
  · exact (h ⟨i, e⟩).elim
  · rw [lead i k g, mul_zero]

theorem f05ReducedRows {F : Type} [Field F] {m n r : ℕ}
    (A : Fin m → Fin n → F) (B : Fin r → Fin n → F)
    (p : Fin m → Fin n) (q : Fin r → Fin n)
    (ha : ∀ i j, A i (p j) = if i = j then 1 else 0)
    (hb : ∀ i j, B i (q j) = if i = j then 1 else 0)
    (la : ∀ i j, j < p i → A i j = 0)
    (lb : ∀ i j, j < q i → B i j = 0)
    (hs : Submodule.span F (Set.range A) = Submodule.span F (Set.range B))
    (i : Fin m) : A i ∈ Set.range B := by
  have bi (j : Fin r) : B j ∈ Submodule.span F (Set.range A) := by
    rw [hs]
    exact Submodule.subset_span ⟨j, rfl⟩
  have ai : A i ∈ Submodule.span F (Set.range B) := by
    rw [← hs]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨j, e⟩ := f05Pivot B q hb lb (A i) ai (p i) (by simp [ha]) (la i)
  have w (l : Fin r) : A i (q l) = if j = l then 1 else 0 := by
    obtain ⟨k, d⟩ := f05Pivot A p ha la (B l) (bi l) (q l)
      (by simp [hb]) (lb l)
    rw [← d, ha]
    by_cases h : j = l
    · have a : p k = p i := d.trans (h ▸ e)
      have t := ha i k
      rw [a, ha i i] at t
      simp [h, ← t]
    · have t : i ≠ k := by
        intro f
        have a : q j = q l := e.trans (f ▸ d)
        have t := hb j j
        rw [a, hb j l] at t
        simp [h] at t
      simp [h, t]
  refine ⟨j, ?_⟩
  funext k
  rw [f05Rebuild B q hb (A i) ai k]
  simp [w, ite_mul]

/-!
Scope. The free coordinate can take every field value. The row comparison ignores zero rows. A
zero row of coefficients causes a contradiction only if its augmented entry is nonzero.

### Problems
-/

/-!
Exercise. Solve x + 2z = 3 and y − z = 4, then add a row 0 = 1.

Hint. A zero row of coefficients causes a contradiction only if its augmented entry is
nonzero.

Solution. With z = t, the solutions are (3−2t,4+t,t). The added row fails for every t,
leaving the empty set.
-/

theorem f05Family (x y z : ℝ) :
    (x + 2*z = 3 ∧ y - z = 4) ↔ (x = 3 - 2*z ∧ y = 4 + z) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem f05Impossible (x y z : ℝ) :
    ¬ (x + 2*z = 3 ∧ y - z = 4 ∧ (0 : ℝ) = 1) := by
  simp

/-!
Exercise. When does the zero row 0x+0y=c hold?

Hint. Evaluate its left side.

Solution. It holds exactly when c=0. In that case it holds for every x and y.
-/

theorem f05Zero {F : Type} [Field F] (x y c : F) :
    0*x + 0*y = c ↔ c = 0 := by
  simp [eq_comm]

/-!
Exercise. Parameterize x+y+z=1 with two free coordinates and prove that every solution
occurs.

Hint. Choose y and z themselves as parameters.

Solution. Every solution satisfies x=1−y−z. Conversely any such x gives x+y+z=1 by
cancellation. The last two coordinates recover the parameters.
-/

theorem f05Plane {F : Type} [Field F] (x y z : F) :
    x + y + z = 1 ↔ x = 1 - y - z := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm x z y]

/-!
Exercise. Rows (1,0,a),(0,1,b) and (1,0,c),(0,1,d) generate the same combinations. Why must
a=c and b=d?

Hint. Compare the first two coordinates in each expansion.

Solution. Writing the first row in the second pair forces weights (1,0), hence a=c. The next
row forces (0,1), hence b=d. One inclusion of row spaces suffices here.
-/

theorem f05Reduced {F : Type} [Field F] (a b c d : F)
    (h : ∀ x y : F, ∃ u v : F, x = u ∧ y = v ∧ x*a+y*b = u*c+v*d) :
    a = c ∧ b = d := by
  obtain ⟨u, v, hu, hv, e⟩ := h 1 0
  obtain ⟨w, z, hw, hz, f⟩ := h 0 1
  rw [← hu, ← hv] at e
  rw [← hw, ← hz] at f
  exact ⟨by simpa using e, by simpa using f⟩

/-!
## 6. Matrices as actions

[Read chapter 6](books/LinearAlgebra.pdf#page=31)

Prerequisites. 2 · Vectors and combinations • 5 · Pivots and free parameters.

Write Aᵢⱼ for the entry in row i and column j of an m by n matrix. It takes an n-component
column x to an m-component column Ax. Row i is the linear functional x ↦ Σⱼ Aᵢⱼ xⱼ, a
scalar-valued rule respecting sums and scalar multiples by distributivity. Inserting the
column eⱼ with a single 1 at j selects column j of A. The identity matrix I has columns eⱼ
and fixes every input. Composition reads from right to left. The swap has rows (0,1),(1,0)
and doubling the first coordinate uses rows (2,0),(0,1).

Example. If B swaps coordinates and A doubles the first, AB sends (3,5) to (10,3). BA sends
it to (5,6). In the first order the swap puts 5 in the first position before doubling. In
the other order it moves the doubled 3 into the second position.
-/

theorem f06Order :
    let A := fun x : ℝ × ℝ => (2*x.1, x.2)
    let B := fun x : ℝ × ℝ => (x.2, x.1)
    A (B (3, 5)) = (10, 3) ∧ B (A (3, 5)) = (5, 6) := by
  norm_num

/-!
Theorem. For compatible matrices A, B and vector x over K, A(Bx) = (AB)x.

Proof. For A of size m by n and B of size n by p, define (AB)ᵢₖ = Σⱼ Aᵢⱼ Bⱼₖ. This is
possible because each row of A and column of B has length n. For a p-component column x,
entry i of A(Bx) is Σⱼ Aᵢⱼ(Σₖ Bⱼₖ xₖ). Distributivity and associativity expand this to Σⱼ Σₖ
(Aᵢⱼ Bⱼₖ)xₖ. Each sum is finite. Grouping terms by k and summing over j first gives Σₖ (Σⱼ
Aᵢⱼ Bⱼₖ)xₖ, which equals entry i of (AB)x. The argument works for every i.
-/

section
variable {K : Type} [Field K]
variable {m n p : Type} [Fintype n] [Fintype p]

theorem actionOrder (A : Matrix m n K) (B : Matrix n p K) (x : p → K) :
    A *ᵥ (B *ᵥ x) = (A * B) *ᵥ x := by
  exact Matrix.mulVec_mulVec x A B

end

/-!
Scope. The middle and input indices are finite because they index sums. The output rows can
be arbitrary. Apply the rightmost factor first. Writing the sizes above a product often
reveals an incorrect order immediately.

### Problems
-/

/-!
Exercise. Which product is defined for A of size 2×3 and B of size 3×4?

Hint. Apply the rightmost factor first. Writing the sizes above a product often reveals an
incorrect order immediately.

Solution. The inner dimensions in AB match, so AB is 2×4. In BA the inner dimensions are 4
and 2, which disagree.
-/

theorem f06Sizes (A : Matrix (Fin 2) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 4) ℝ) :
    (∃ C : Matrix (Fin 2) (Fin 4) ℝ, A * B = C) ∧
      Fintype.card (Fin 4) ≠ Fintype.card (Fin 2) := by
  exact ⟨⟨A * B, rfl⟩, by simp⟩

/-!
Exercise. What does the identity matrix do to an arbitrary column?

Hint. Look at a single row.

Solution. Only the diagonal term survives in row i and its coefficient is 1. Thus the ith
output is xᵢ for every i.
-/

theorem f06Identity {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) :
    (1 : Matrix I I ℝ).mulVec x = x := by
  exact Matrix.one_mulVec x

/-!
Exercise. Recover column j of A from a single input.

Hint. Use the jth coordinate column.

Solution. Choose the input equal to 1 at j and 0 elsewhere. The row sum then keeps only the
coefficient Aᵢⱼ, yielding column j.
-/

theorem f06Column {I J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (j : J) :
    A.mulVec (Pi.single j 1) = A.col j := by
  exact Matrix.mulVec_single_one A j

/-!
Exercise. Show that a matrix sends ax+y to a(Ax)+Ay.

Hint. First separate the sum, then take the scalar out of the finite sum.

Solution. Each row gives Σⱼ Aᵢⱼ(axⱼ+yⱼ) = a Σⱼ Aᵢⱼxⱼ + Σⱼ Aᵢⱼyⱼ. Equality of all entries
gives the result.
-/

theorem f06Linear {I J : Type} [Fintype J]
    (A : Matrix I J ℝ) (x y : J → ℝ) (a : ℝ) :
    A.mulVec (a • x + y) = a • A.mulVec x + A.mulVec y := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]

/-!
## 7. Products and transposes

[Read chapter 7](books/LinearAlgebra.pdf#page=33)

Prerequisites. 6 · Matrices as actions.

Matrix multiplication pairs rows with columns. A column u times a row vᵀ gives the outer
product with entries uᵢvⱼ. Taking u=eᵢ and v=eⱼ produces the matrix unit Eᵢⱼ with just one
nonzero entry. In size two, E₁₂E₂₁=E₁₁ whereas E₂₁E₁₂=E₂₂. This disproves commutativity.
Partitioning the shared index into groups lets us multiply matrices in blocks, because the
sum over that index splits into sums over the groups. The transpose exchanges rows with
columns, so (Aᵀ)ᵢⱼ=Aⱼᵢ.

Example. For A = \[1 2\] and B = \[3 4\]ᵀ the scalar AB is 11, as is BᵀAᵀ. Multiply
corresponding entries and add. Reversing the scalar factors preserves the two products.
-/

theorem f07Scalar : (1 : ℝ)*3 + 2*4 = 11 ∧ 3*1 + (4 : ℝ)*2 = 11 := by
  norm_num

/-!
Theorem. Over a field, the transpose of AB is BᵀAᵀ.

Proof. Suppose A is m by n and B is n by p. Both (AB)ᵀ and BᵀAᵀ are p by m. For 1 ≤ i ≤ p
and 1 ≤ j ≤ m, entry (i,j) of (AB)ᵀ is Σₖ Aⱼₖ Bₖᵢ. Because the entries belong to a
commutative field, each summand equals Bₖᵢ Aⱼₖ. The sum is now Σₖ (Bᵀ)ᵢₖ(Aᵀ)ₖⱼ, exactly
entry (i,j) of BᵀAᵀ. This change uses commutativity for scalar entries only.
-/

section
variable {K : Type} [Field K]
variable {m n p : Type} [Fintype n]

theorem transposeOrder (A : Matrix m n K) (B : Matrix n p K) :
    (A * B)ᵀ = Bᵀ * Aᵀ := by
  exact Matrix.transpose_mul A B

end

/-!
Scope. The inner index is finite. Commutativity of scalars allows the order reversal under
transpose. The transpose reverses factor order. For rectangular matrices, writing the wrong
order may even change the output size.

### Problems
-/

/-!
Exercise. For column vectors u = (1,2) and v = (3,−1), compute uvᵀ and its transpose.

Hint. The transpose reverses factor order. For rectangular matrices, writing the wrong order
may even change the output size.

Solution. The rows of uvᵀ are (3,−1) and (6,−2). Its transpose has rows (3,6) and (−1,−2),
as does vuᵀ.
-/

theorem f07Outer :
    Matrix.vecMulVec ![(1 : ℝ), 2] ![3, -1] = !![3, -1; 6, -2] ∧
    Matrix.vecMulVec ![(3 : ℝ), -1] ![1, 2] = !![3, 6; -1, -2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.vecMulVec_apply]

/-!
Exercise. Show that transposing twice recovers a matrix.

Hint. Track the index pair.

Solution. The pair (i,j) becomes (j,i) and then (i,j). All entries return to their original
locations.
-/

theorem f07Twice {I J : Type} (A : Matrix I J ℝ) :
    A.transpose.transpose = A := by
  rfl

/-!
Exercise. Transpose the outer product uvᵀ for arbitrary real columns.

Hint. Compute just one entry.

Solution. Entry (i,j) of the transpose is uⱼvᵢ=vᵢuⱼ. Hence (uvᵀ)ᵀ=vuᵀ.
-/

theorem f07Flip {I J : Type} (u : I → ℝ) (v : J → ℝ) :
    (Matrix.vecMulVec u v).transpose = Matrix.vecMulVec v u := by
  ext i j
  exact mul_comm (u j) (v i)

/-!
Exercise. Verify directly that E₁₂ and E₂₁ do not commute in size two.

Hint. Compare entry (1,1) of their products.

Solution. Row one of E₁₂ paired with column one of E₂₁ gives 1. In reverse order row one is
zero. Different entries force different matrices.
-/

theorem f07Order :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    A * B ≠ B * A := by
  intro A B h
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [A, B, Matrix.mul_fin_two] at e

/-!
### Workshop 17 · Matrix entries and composition

A linear map is determined by the images of its basis vectors. What operation on their
coordinate tables models applying two maps in succession?

Definition. Given input basis b and output basis c, column j of the matrix of T lists the
coordinates of T(bⱼ) in c. The product entry (i,j) sums row i of the left matrix times
column j of the right matrix.

Column j of the product is the result of applying the second matrix action to the
coordinates of the first image. Each intermediate coordinate weights a column of the left
factor. Summing these contributions explains the row-by-column rule.

Reading note. To multiply matrices representing successive maps, use the same basis for the
intermediate space. Matching array sizes alone does not ensure that the intermediate
coordinates agree.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The (i,j) entry of the matrix of linear T relative to finite bases b,c is the ith
coordinate of T(bⱼ) in c.

Proof. The jth input basis vector has one at position j and zero elsewhere in its own
coordinates. Its image therefore selects column j of the representing matrix. Reading entry
i gives the stated coordinate.
-/

theorem coordinateTableEntry {I J : Type}
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I K V) (c : Basis J K W) (T : V →ₗ[K] W)
    (i : J) (j : I) :
    LinearMap.toMatrix b c T i j = c.repr (T (b j)) i := by
  exact LinearMap.toMatrix_apply b c T i j

/-!
Theorem. For linear maps T from V to W and S from W to U with finite bases b,c,d, the matrix
of ST is the product of their matrices in that order.

Proof. Expand T(bⱼ) in basis c. Applying S gives a combination of the vectors S(cₖ) with
exactly those coefficients. Its ith coordinate in d is the sum over k of the (i,k) entry for
S times the (k,j) entry for T. This holds for every i,j.
-/

theorem coordinateTableComposition {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Finite L]
    (b : Basis I K V) (c : Basis J K W) (d : Basis L K U)
    (S : W →ₗ[K] U) (T : V →ₗ[K] W) :
    LinearMap.toMatrix b d (S.comp T) =
      LinearMap.toMatrix c d S * LinearMap.toMatrix b c T := by
  exact LinearMap.toMatrix_comp b c d S T

/-!
Example. Multiply the real matrix with rows (2,1),(−1,3) by the matrix with rows
(0,4),(1,−2).

Proof. The first output row is (2·0+1·1, 2·4+1·(−2)) = (1,6). The second row is ((−1)·0+3·1,
(−1)·4+3·(−2)) = (3,−10).
-/

theorem twoByTwoProduct : (!![2,1; -1,3] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![0,4; 1,-2] = !![1,6; 3,-10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Exercise. For compatible matrices A and B over K with A having finitely many columns, prove
that transposing their product gives BᵀAᵀ.

Hint. For the first exercise expand a single transposed entry. For the second, interchange
two finite sums without changing their indexing sets.

Solution. Entry (i,j) of the transpose is the sum of AⱼₖBₖᵢ over k. Commuting the scalar
factors gives the sum of BₖᵢAⱼₖ, which is entry (i,j) of BᵀAᵀ.
-/

theorem transposeReversesOrder {I J L : Type}
    [Fintype J] (A : Matrix I J K) (B : Matrix J L K) :
    (A*B)ᵀ = Bᵀ*Aᵀ := by
  exact Matrix.transpose_mul A B

/-!
Exercise. For compatible matrices A,B over K with finite column sets and a compatible column
x, prove A(Bx) = (AB)x.

Hint. For the first exercise expand a single transposed entry. For the second, interchange
two finite sums without changing their indexing sets.

Solution. Expand component i as the sum of AᵢⱼBⱼₖxₖ over j and k. Interchange the finite
sums and take xₖ outside the sum over j. The inner sum is (AB)ᵢₖ, giving the desired
component.
-/

theorem successiveColumnAction {I J L : Type} [Fintype J] [Fintype L]
    (A : Matrix I J K) (B : Matrix J L K) (x : L → K) :
    A *ᵥ (B *ᵥ x) = (A*B) *ᵥ x := by
  exact Matrix.mulVec_mulVec x A B

end

/-!
Reading note. LinearMap.toMatrix receives the domain basis first and the codomain basis
second. Lean writes matrix multiplication as ∗ and matrix action on a column as ∗ᵥ.
-/

/-!
## 8. One-sided inverses

[Read chapter 8](books/LinearAlgebra.pdf#page=36)

Prerequisites. 6 · Matrices as actions.

Given an m by n matrix A, a left inverse L satisfies LA=I of size n. A right inverse R
satisfies AR=I of size m. Both L and R have size n by m. A map is injective when equal
outputs force equal inputs. It is surjective when every target has a preimage. A left
inverse recovers every input and thus implies injectivity. A right inverse supplies a
preimage Ry for every y and thus implies surjectivity. In reduced form injectivity requires
n pivot columns, forcing n ≤ m. Surjectivity requires m pivots, forcing m ≤ n.

Example. Embedding x as (x,0) has the first-coordinate projection as a left inverse. This
explains why the embedding can be cancelled. Projecting (x,0) recovers x. Equal embedded
pairs therefore give equal original inputs on taking the first coordinate.
-/

theorem f08Embedding :
    let J := fun x : ℝ => (x, (0 : ℝ))
    Function.LeftInverse Prod.fst J ∧ Function.Injective J := by
  exact ⟨fun _ => rfl, fun _ _ h => congrArg Prod.fst h⟩

/-!
Theorem. If LA = I and AB = AC over K, then B = C, even for rectangular A.

Proof. Take B,C of size n by p. From AB=AC, multiplying by L gives L(AB)=L(AC), hence
(LA)B=(LA)C. Using LA=I gives B=C without assuming m=n. For square A, injectivity and
surjectivity both mean all rows and columns pivot. Indeed a free variable gives a nonzero
solution of Ax=0, while a zero row after reduction excludes right sides with a nonzero entry
there. Every transformed right side is attainable as data because row operations are
reversible. Full pivoting reduces A to I by an invertible product E of row operations. Then
EA=I implies A=E⁻¹, so AE=I too. Thus either property gives a two-sided inverse.
-/

section
variable {K : Type} [Field K]
variable {m n p : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem leftCancel (L : Matrix n m K) (A : Matrix m n K)
    (B C : Matrix n p K) (h : L*A = 1) (e : A*B = A*C) :
    B = C := by
  simpa [← Matrix.mul_assoc, h] using congrArg (L * ·) e

end

/-!
Scope. A left inverse suffices for cancellation. Rectangular factors need no two-sided
inverse. Match the side of the inverse to the side from which you want to cancel.

### Problems
-/

/-!
Exercise. Does a right inverse suffice to cancel A on the left?

Hint. Match the side of the inverse to the side from which you want to cancel.

Solution. No. Take A = \[1 0\] with right inverse (1,0)ᵀ. The columns (0,0)ᵀ and (0,1)ᵀ have
equal images but differ.
-/

theorem f08Projection :
    let P := fun x : ℝ × ℝ => x.1
    let J := fun x : ℝ => (x, (0 : ℝ))
    Function.RightInverse J P ∧ ¬ Function.Injective P := by
  refine ⟨fun _ => rfl, ?_⟩
  intro h
  have e : ((0, 0) : ℝ × ℝ) = (0, 1) := h rfl
  norm_num at e

/-!
Exercise. Show that any function with a left inverse is injective.

Hint. Apply the left inverse to an equality of outputs.

Solution. If f(x)=f(y), then g(f(x))=g(f(y)). The two sides reduce to x and y.
-/

theorem f08Injective {X Y : Type} (f : X → Y) (g : Y → X)
    (h : Function.LeftInverse g f) : Function.Injective f := by
  exact h.injective

/-!
Exercise. Show that a right inverse implies surjectivity.

Hint. Start with any target y.

Solution. By definition f(g(y))=y. The element g(y) is the required preimage.
-/

theorem f08Surjective {X Y : Type} (f : X → Y) (g : Y → X)
    (h : Function.RightInverse g f) : Function.Surjective f := by
  exact fun y => ⟨g y, h y⟩

/-!
Exercise. If both a left and a right inverse exist, prove they agree.

Hint. Regroup LAR.

Solution. Use AR=I to write L=L(AR). Associativity gives (LA)R and LA=I reduces this to R.
-/

theorem f08Agree {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℝ)
    (L R : Matrix J I ℝ) (l : L * A = 1) (r : A * R = 1) :
    L = R := by
  calc
    L = L * (A * R) := by rw [r, Matrix.mul_one]
    _ = R := by rw [← Matrix.mul_assoc, l, Matrix.one_mul]

/-!
### Workshop 19 · When a linear map can be reversed

A linear measurement loses information when two inputs produce the same reading. If the
input and output dimensions match, can preserving distinct inputs also guarantee every
output is attainable?

Definition. An isomorphism is a linear bijection. Its inverse is linear because applying the
original map to a proposed linear combination recovers the desired combination of outputs.
Isomorphic spaces admit such a map between them.

To see why matching bases works, take the coordinate column of a vector in the first basis
and reconstruct using the second. Reversing those two operations returns the original vector
because its basis expansion is unique.

Reading note. Equal finite dimensions guarantee the existence of an isomorphism. The zero
map on a nonzero space shows that an arbitrary map between those spaces might fail.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If an isomorphism e from V to W exists and V,W are finite-dimensional, their
dimensions agree.

Proof. An isomorphism sends an independent list to an independent list by injectivity.
Surjectivity makes the image of a spanning list span. Thus a basis is transported to a basis
of the same size.
-/

theorem isoCarryDimension [FiniteDimensional K V] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : finrank K V = finrank K W := by
  exact e.finrank_eq

/-!
Theorem. Two finite-dimensional vector spaces over the same field are isomorphic exactly
when their dimensions agree.

Proof. The lemma proves necessity. Conversely take bases with matching index sets and send
each vector of the first basis to the corresponding vector of the second. Extending linearly
gives a map with inverse defined by the reverse matching.
-/

theorem isoDimensionTest [FiniteDimensional K V] [FiniteDimensional K W] :
    Nonempty (V ≃ₗ[K] W) ↔ finrank K V = finrank K W := by
  exact ⟨fun ⟨e⟩ => isoCarryDimension e,
    fun h => ⟨LinearEquiv.ofFinrankEq V W h⟩⟩

/-!
Example. Recover both coordinates from the shear (x,y) ↦ (x+ty,y) for an arbitrary scalar t.

Proof. The second output is unchanged. Subtract t times that output from the first to
recover x. Indeed (x+ty)−ty = x, over every field and for every t.
-/

theorem isoShearUndo (x y t : K) : (x+t*y-t*y,y) = (x,y) := by
  rw [add_sub_cancel_right]

/-!
Exercise. Prove that a linear operator on a finite-dimensional space is injective exactly
when it is surjective.

Hint. For the first exercise calculate the missing kernel dimension. For the second, apply
both proposed inverses to a common input.

Solution. By rank–nullity the kernel has dimension zero precisely when the image has full
dimension. These two conditions respectively express injectivity and surjectivity because
the source and target are the same finite-dimensional space.
-/

theorem isoEndCriteria [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f := by
  exact LinearMap.injective_iff_surjective

/-!
Exercise. Suppose L is a left inverse of f and R is a right inverse. Show that L and R
coincide.

Hint. For the first exercise calculate the missing kernel dimension. For the second, apply
both proposed inverses to a common input.

Solution. For any y, replace y by f(Ry) inside Ly. The left inverse property then turns
L(f(Ry)) into Ry. Agreement at every input gives equality of the two linear maps.
-/

theorem isoLeftRightAgree (f : V →ₗ[K] W) (L R : W →ₗ[K] V)
    (hl : ∀ x, L (f x) = x) (hr : ∀ y, f (R y) = y) : L = R := by
  apply LinearMap.ext
  intro y
  exact (congrArg L (hr y)).symm.trans (hl (R y))

end

/-!
Reading note. The type V ≃ₗ\[K\] W contains an isomorphism together with its inverse.
Nonempty turns the existence of such data into a proposition. The notation finrank records
finite dimension.
-/

/-!
## 9. Triangular systems and LU

[Read chapter 9](books/LinearAlgebra.pdf#page=39)

Prerequisites. 4 · Elimination as an equivalence • 7 · Products and transposes.

An upper triangular matrix vanishes below the diagonal. Back substitution solves it from the
last row upward when all diagonal entries are nonzero. A lower triangular matrix reverses
this order. A unit lower matrix has diagonal entries 1. Left multiplication by an
elimination matrix adds a multiple of one row to another. Its inverse restores that row. A
permutation matrix reorders rows. Real partial pivoting selects the remaining entry of
largest absolute value in the current column. A zero maximum means there is no pivot there.
The record PA=LU lets us solve Ly=Pb and then Ux=y for many right sides b.

Example. For rows (2,1) and (6,5), the multiplier is 3 and the second pivot is 2. Their
pivot product is 4. The ratio of first entries is 6/2. Subtracting three copies of the first
row leaves (0,5−3) in the second row.
-/

theorem f09Pivot :
    (6 : ℝ)/2 = 3 ∧ (5 : ℝ) - 3*1 = 2 ∧ (2 : ℝ)*2 = 4 := by
  norm_num

/-!
Theorem. For a ≠ 0 in K, the second pivot d − (c/a)b satisfies a(d − (c/a)b) = ad − bc.

Proof. For rows (a,b),(c,d) with a ≠ 0, subtract c/a times row one from row two. The upper
factor U has rows (a,b),(0,d−cb/a). Undoing elimination gives L with rows (1,0),(c/a,1). Row
one of LU is (a,b), row two is ((c/a)a,(c/a)b+d−cb/a)=(c,d). Multiplying the pivots gives
ad−bc. For a three-row example start with (0,1,1),(2,2,0),(1,2,3). Swap rows one and two.
Subtract half the new first row from the third, then subtract row two. This yields U with
rows (2,2,0),(0,1,1),(0,0,2). L has rows (1,0,0),(0,1,0),(1/2,1,1). Its third row
reconstructs (1,2,3).
-/

section
variable {K : Type} [Field K]

theorem luPivot (a b c d : K) (h : a ≠ 0) : a*(d-c/a*b) = a*d-b*c := by
  field_simp

end

/-!
Scope. Nonzero first pivot permits division. The resulting second pivot may still vanish. A
zero first pivot may be repaired by a row exchange. For instance, the coordinate swap is
invertible.

### Problems
-/

/-!
Exercise. Factor the matrix with rows (4,2) and (2,5) as LU.

Hint. A zero first pivot may be repaired by a row exchange. For instance, the coordinate
swap is invertible.

Solution. The multiplier is 1/2. Use L with rows (1,0),(1/2,1) and U with rows (4,2),(0,4).
The second row of LU is (2,5).
-/

theorem f09Numeric :
    !![(1 : ℝ), 0; 1/2, 1] * !![4, 2; 0, 4] = !![4, 2; 2, 5] := by
  rw [Matrix.mul_fin_two]
  norm_num

/-!
Exercise. Solve 2x+y=7, 3y=9.

Hint. Work upward from row two.

Solution. The last row fixes y=3. Then 2x=4 gives x=2. Substitution recovers 7 and 9.
-/

theorem f09Back (x y : ℝ) :
    (2*x+y = 7 ∧ 3*y = 9) ↔ (x = 2 ∧ y = 3) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise. Check the two-by-two LU factorization with arbitrary nonzero first pivot.

Hint. Only the bottom row changes.

Solution. The new bottom left entry is (c/a)a=c and the bottom right is (c/a)b+(d−(c/a)b)=d.
The top row is unchanged.
-/

theorem f09General {F : Type} [Field F] (a b c d : F) (ha : a ≠ 0) :
    !![1, 0; c/a, 1] * !![a, b; 0, d-c/a*b] = !![a, b; c, d] := by
  rw [Matrix.mul_fin_two]
  simp [div_mul_cancel₀ _ ha]

/-!
Exercise. Verify the three-row factorization PA=LU above by direct multiplication.

Hint. Write P by swapping the first two rows of the identity.

Solution. PA has rows (2,2,0),(0,1,1),(1,2,3). The first two rows of LU are those of U. The
last row is half of its first plus the second and third, giving (1,2,3).
-/

theorem f09Permuted :
    !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, 1] *
        !![0, 1, 1; 2, 2, 0; 1, 2, 3] =
      !![1, 0, 0; 0, 1, 0; 1/2, 1, 1] *
        !![2, 2, 0; 0, 1, 1; 0, 0, 2] := by
  norm_num [Matrix.mul_fin_three]

/-!
## 10. Block systems and complements

[Read chapter 10](books/LinearAlgebra.pdf#page=41)

Prerequisites. 8 · One-sided inverses • 9 · Triangular systems and LU.

Split a system into Ax+By=r and Cx+Dy=s with A,D square and B,C of compatible sizes. Assume
A has inverse E. Then x=E(r−By), so the second equation becomes Sy=s−CEr with Schur
complement S=D−CEB. Every solution of this reduced system gives a unique x by the displayed
formula. A saddle system has blocks A,B,Bᵀ,0 and arises when the second equation imposes a
constraint. Its reduced block is −BᵀEB. No assumption on D alone ensures S is invertible.

Example. For rows (2,1) and (3,4) with right side (5,10), elimination gives 5y = 5, so y = 1
and x = 2. Double the second equation and subtract three copies of the first. The x terms
cancel, leaving (8−3)y=20−15. Substitution checks both equations.
-/

theorem f10Solve (x y : ℝ) :
    (2*x+y = 5 ∧ 3*x+4*y = 10) ↔ (x = 2 ∧ y = 1) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Theorem. If ax + by = r and cx + dy = s over K, then (ad−cb)y = as−cr.

Proof. The block matrix factors into a lower matrix with block rows (I,0),(CE,I) and an
upper matrix with rows (A,B),(0,S). Multiplication gives lower blocks CEA=C and CEB+S=D. If
F=S⁻¹ exists, then y=Fs−FCEr and x=(E+EBFCE)r−EBFs, displaying all four blocks of the
inverse. If S vanishes, consistency requires and suffices that s−CEr vanish. In the scalar
case multiplying equation two by a and subtracting c times equation one gives
(ad−cb)y=as−cr. This last implication uses no division, so it remains valid at a=0, where it
may lose information.
-/

section
variable {K : Type} [Field K]

theorem reducedSystem (a b c d x y r s : K) (h : a*x+b*y = r) (k : c*x+d*y = s) :
    (a*d-c*b)*y = a*s-c*r := by
  rw [← h, ← k]
  ring

end

/-!
Scope. Every solution satisfies this reduced equation. Recovering a solution may require an
additional pivot. If the coefficient on y vanishes, inspect the reduced right-hand side
before concluding anything about consistency.

### Problems
-/

/-!
Exercise. Why can a zero reduced coefficient fail to imply inconsistency?

Hint. If the coefficient on y vanishes, inspect the reduced right-hand side before
concluding anything about consistency.

Solution. Take x + y = 2 and 2x + 2y = 4. Reduction gives 0 = 0, and every (2−t,t) is a
solution.
-/

theorem f10Many (t : ℝ) :
    (2-t) + t = 2 ∧ 2*(2-t) + 2*t = 4 := by
  constructor <;> ring

/-!
Exercise. Test consistency of x+y=2, 2x+2y=5.

Hint. Compare twice row one to row two.

Solution. Doubling row one forces 2x+2y=4. This contradicts 5, so the system is
inconsistent.
-/

theorem f10Conflict (x y : ℝ) : ¬ (x+y = 2 ∧ 2*x+2*y = 5) := by
  rintro ⟨h, k⟩
  linarith

/-!
Exercise. Reduce x+by=r, cx+dy=s to an equivalent triangular pair over a field.

Hint. Subtract c times the first equation from the second.

Solution. The first equation is unchanged. Subtraction gives (d−cb)y=s−cr. Adding c times
the first equation back recovers the original second equation.
-/

theorem f10Triangular {F : Type} [Field F] (b c d x y r s : F) :
    (x+b*y = r ∧ c*x+d*y = s) ↔ (x+b*y = r ∧ (d-c*b)*y = s-c*r) := by
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h, by rw [← h, ← k]; ring⟩
  · rintro ⟨h, k⟩
    exact ⟨h, by linear_combination k + c*h⟩

/-!
Exercise. Prove the two-by-two block factorization using just EA=I.

Hint. Keep factor order fixed in the lower blocks.

Solution. The upper row becomes (A,B). The lower left is (CE)A=C(EA)=C and the lower right
is (CE)B+D−(CE)B=D. Hence the product equals the original matrix.
-/

theorem f10Blocks {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A E : Matrix I I ℝ)
    (B : Matrix I J ℝ) (C : Matrix J I ℝ) (D : Matrix J J ℝ)
    (h : E * A = 1) :
    Matrix.fromBlocks 1 (0 : Matrix I J ℝ) (C*E) (1 : Matrix J J ℝ) *
      Matrix.fromBlocks A B 0 (D-C*E*B) = Matrix.fromBlocks A B C D := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc, h]

/-!
## 11. Spaces and subspaces

[Read chapter 11](books/LinearAlgebra.pdf#page=43)

Part 2 · Vector spaces and linear maps. The differences of solutions to Ax=b solve Ax=0.
That observation separates the shape of the solution set from its location. We now study
collections closed under linear combinations and the maps that preserve those combinations.
How many independent parameters does a measurement leave undetermined?

Prerequisites. 2 · Vectors and combinations.

A vector space V over K obeys four additive laws (associativity, commutativity, a zero
vector, and additive inverses) and four scalar laws (identity, compatibility with
multiplication, and distribution over vector and scalar addition). Polynomials form such a
space by adding coefficients of equal powers, with only finitely many nonzero coefficients.
Sequences use the same operations with no finiteness restriction. In the plane the line y=x
passes through zero and is closed under sums and scaling. Its translate y=x+1 excludes zero,
even though its direction is unchanged.

Example. Real triples with x + y + z = 0 form a plane containing (1,−1,0) and (0,1,−1).
Every combination with coefficients a,b is (a,−a+b,−b), whose sum is zero. Conversely, take
a=x and b=−z. The middle entry then equals y by the given equation. The first and last
entries determine a,b uniquely.
-/

theorem f11Plane (x y z : ℝ) :
    x + y + z = 0 ↔ ∃ a b : ℝ, x = a ∧ y = -a+b ∧ z = -b := by
  constructor
  · intro h
    exact ⟨x, -z, rfl, by linarith, by ring⟩
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    ring

/-!
Theorem. A subspace containing x and y contains ax + by for every a,b in K.

Proof. Subspace criterion. A subset S of V is a subspace exactly when it is nonempty and
closed under addition and multiplication by any scalar. Necessity follows from the inherited
operations and the presence of zero. Conversely pick v in S. Then 0v=0 belongs to S, since
0v=(0+0)v=0v+0v permits additive cancellation. For x in S, the vector (−1)x is its inverse
because x+(−1)x=0x=0. All other laws hold by restriction from V. Thus S is a vector space.
Applying scalar closure to x and y separately, then adding, proves ax+by lies in S. An
intersection of subspaces contains zero and inherits both closure properties from each
member.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem subspaceClosed (S : Submodule K V) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (a b : K) : a • x + b • y ∈ S := by
  exact S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)

end

/-!
Scope. Closure follows from subspace membership for both inputs, with arbitrary scalar
coefficients. To refute a subspace claim, try zero first. For a set containing zero, test a
sum or a scalar multiple.

### Problems
-/

/-!
Exercise. Is the set of polynomials with p(1) = 1 a subspace?

Hint. To refute a subspace claim, try zero first. For a set containing zero, test a sum or a
scalar multiple.

Solution. The zero polynomial evaluates to 0 at 1. Its absence already violates the subspace
test.
-/

theorem f11Polynomial :
    ¬ ∃ S : Submodule ℝ (Polynomial ℝ),
      ∀ p : Polynomial ℝ, p ∈ S ↔ p.eval 1 = 1 := by
  rintro ⟨S, h⟩
  have e := (h 0).mp S.zero_mem
  simp at e

/-!
Exercise. Why is the translated line y=x+1 excluded from the subspaces of the real plane?

Hint. Test the origin.

Solution. Substitution gives 0=1, which is false. Every subspace contains zero.
-/

theorem f11Translate :
    ¬ ∃ S : Submodule ℝ (ℝ × ℝ), ∀ p : ℝ × ℝ, p ∈ S ↔ p.2 = p.1 + 1 := by
  rintro ⟨S, h⟩
  have e := (h 0).mp S.zero_mem
  norm_num at e

/-!
Exercise. Prove that x−y stays in S∩T whenever both vectors belong to S∩T.

Hint. Use subtraction in each subspace.

Solution. Each of S and T contains x and y, hence also −y and x+(−y). The difference
therefore belongs to their intersection.
-/

theorem f11Both {E : Type} [AddCommGroup E] [Module ℝ E]
    (S T : Submodule ℝ E) (x y : E) (hx : x ∈ S ⊓ T) (hy : y ∈ S ⊓ T) :
    x - y ∈ S ⊓ T := by
  exact (S ⊓ T).sub_mem hx hy

/-!
Exercise. Construct a subspace whose underlying set is a given nonempty set closed under
addition and scaling.

Hint. The only missing witness is zero.

Solution. Choose v in the set and scale by 0 to obtain zero. The two given closure
properties now supply the remaining data of a subspace.
-/

theorem f11Construct {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    (s : Set E) (hs : s.Nonempty)
    (ha : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s)
    (hm : ∀ a : F, ∀ x ∈ s, a • x ∈ s) :
    ∃ S : Submodule F E, (S : Set E) = s := by
  obtain ⟨v, hv⟩ := hs
  have hz : (0 : E) ∈ s := by simpa using hm 0 v hv
  exact ⟨{ carrier := s, zero_mem' := hz,
           add_mem' := fun hx hy => ha _ hx _ hy,
           smul_mem' := fun a _ hx => hm a _ hx }, rfl⟩

/-!
### Workshop 5 · Recognizing subspaces

The equations x+2y = 0 and x+2y = 1 define parallel lines. Why does only one inherit the
vector space operations of the plane?

Definition. A subspace is a subset containing zero and closed under addition and
multiplication by all scalars. The inherited operations automatically obey the ambient
algebraic identities.

The single test covers all three requirements. Use both coefficients zero to obtain the
origin, both one to get addition and the second zero to get a scalar multiple. Nonemptiness
supplies the initial vectors needed by the first specialization.

Reading note. A nonempty set may contain zero and still fail closure. Try adding a point on
one coordinate axis to a point on the other.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. A subspace S containing x and y contains every combination ax+by with a,b in K.

Proof. Scalar closure puts ax and by in S separately. Additive closure then puts their sum
in S. Neither coefficient is required to be nonzero.
-/

theorem twoTermClosure (S : Submodule K V) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (a b : K) : a • x + b • y ∈ S := by
  exact S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)

/-!
Theorem. Every nonempty subset of V closed under all two-term linear combinations is the
underlying set of a subspace.

Proof. Take any z in the set. The combination 0z+0z yields zero. For x,y in the set, 1x+1y
gives x+y. For any scalar a the expression ax+0z gives ax. These are precisely the closure
conditions.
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
Example. Prove that the real pairs satisfying x+2y = 0 constitute a subspace.

Proof. The zero pair satisfies the equation. Evaluating the left side at a combination of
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
Exercise. Can the real pairs satisfying x+2y = 1 be the underlying set of a subspace?

Hint. First test the translated line at zero. Then turn membership in every subspace into
one universal statement about the index.

Solution. Every subspace contains the origin. At the origin, x+2y is zero, which differs
from one. The proposed line therefore fails the very first subspace condition.
-/

theorem translatedPlaneLine : ¬∃ S : Submodule ℝ (ℝ × ℝ),
    (S : Set (ℝ × ℝ)) = {p | p.1 + 2*p.2 = 1} := by
  rintro ⟨S,h⟩
  have e : (0 : ℝ × ℝ) ∈ (S : Set (ℝ × ℝ)) := S.zero_mem
  rw [h] at e
  norm_num at e

/-!
Exercise. Prove that a vector belongs to the intersection subspace of a family precisely
when it belongs to every member.

Hint. First test the translated line at zero. Then turn membership in every subspace into
one universal statement about the index.

Solution. The common members contain zero. Addition and scaling preserve membership in each
subspace, hence in all of them. This common set therefore realizes the intersection
subspace, giving both implications of the membership rule.
-/

theorem intersectionEntries {I : Type} (S : I → Submodule K V) (v : V) :
    v ∈ ⨅ i, S i ↔ ∀ i, v ∈ S i := by
  exact Submodule.mem_iInf S

end

/-!
Reading note. Submodule K V packages the underlying set and its closure proofs. The
structure fields zero\_mem', add\_mem' and smul\_mem' record exactly those three
obligations.
-/

/-!
## 12. Generating sets and span

[Read chapter 12](books/LinearAlgebra.pdf#page=47)

Prerequisites. 11 · Spaces and subspaces.

The span of a subset s of V consists of finite linear combinations of its members. The empty
combination gives zero, so even the empty set spans the zero space. Concatenating two
combinations adds them, and multiplying all coefficients scales one. Thus span(s) is a
subspace. The column space of a matrix consists of its outputs, since Ax combines the
columns with weights xⱼ. For a linear rule T, the cyclic span of v uses v,Tv,T²v,… as
generators, each combination finite. Reapplying T shifts the list by one place and stays
inside the span.

Example. The span of (1,1) and (2,2) is the line of equal coordinates. The second generator
adds no direction. Any combination is (a+2b,a+2b). For the converse use the first generator
with coefficient x and the second with coefficient zero.
-/

theorem f12Line (x y : ℝ) :
    (x, y) ∈ Submodule.span ℝ ({(1, 1), (2, 2)} : Set (ℝ × ℝ)) ↔ x = y := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    simp [Prod.ext_iff] at h
    exact h.1.symm.trans h.2
  · rintro rfl
    exact ⟨x, 0, by simp⟩

/-!
Theorem. The span of a set s lies in a subspace U iff every member of s lies in U.

Proof. Minimality. A subspace S contains span(s) exactly when it contains s. Each generator
occurs with coefficient 1, proving the forward implication. Conversely S contains the empty
sum, and adjoining one term av to a combination in S stays in S by scaling and addition.
Induction on the number of terms proves the inclusion. A vector already in span(s) can
therefore be inserted without changing it. For interpolation at 0 and 1, the polynomials 1−t
and t take value pairs (1,0) and (0,1). Their combination a(1−t)+bt realizes any prescribed
pair (a,b).
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem spanBound (s : Set V) (S : Submodule K V) :
    Submodule.span K s ≤ S ↔ s ⊆ S := by
  exact Submodule.span_le

end

/-!
Scope. Both implications hold for an arbitrary generating set, including the empty set. One
vector outside the proposed subspace disproves containment. Membership requires actual
coefficients or another valid argument.

### Problems
-/

/-!
Exercise. Is (1,2,4) in the span of (1,0,1) and (0,1,1)?

Hint. One vector outside the proposed subspace disproves containment. Membership requires
actual coefficients or another valid argument.

Solution. The first coordinates force coefficients 1 and 2. They predict last coordinate 3,
so membership fails.
-/

theorem f12Outside :
    ((1, 2, 4) : ℝ × ℝ × ℝ) ∉
      Submodule.span ℝ ({(1, 0, 1), (0, 1, 1)} : Set (ℝ × ℝ × ℝ)) := by
  rw [Submodule.mem_span_pair]
  rintro ⟨a, b, h⟩
  simp [Prod.ext_iff] at h
  linarith [h.1, h.2.1, h.2.2]

/-!
Exercise. What is the span of the empty subset of V?

Hint. Count the terms available.

Solution. Only the sum with zero terms is possible. Its value is zero, so the span equals
the zero subspace.
-/

theorem f12Empty {E : Type} [AddCommGroup E] [Module ℝ E] :
    Submodule.span ℝ (∅ : Set E) = ⊥ := by
  exact Submodule.span_empty

/-!
Exercise. Prove that adjoining a redundant generator v leaves the span unchanged.

Hint. Prove both inclusions by minimality.

Solution. The old generators and v all lie in the old span, so the new span lies inside it.
The original set is contained in the enlarged one, yielding the reverse inclusion.
-/

theorem f12Insert {E : Type} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (v : E) (h : v ∈ Submodule.span ℝ s) :
    Submodule.span ℝ (insert v s) = Submodule.span ℝ s := by
  exact Submodule.span_insert_eq_span h

/-!
Exercise. Does a polynomial of degree at most one with prescribed values a,b at 0 and 1 have
unique coefficients?

Hint. Write it as c+dt.

Solution. The value at 0 forces c=a. Evaluation at 1 gives c+d=b and hence d=b−a. Conversely
these coefficients give both values, proving existence as well.
-/

theorem f12Interpolate {F : Type} [Field F] (a b c d : F) :
    (c+d*0 = a ∧ c+d*1 = b) ↔ (c = a ∧ d = b-a) := by
  simp only [mul_zero, add_zero, mul_one]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, by ring⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, by ring⟩

/-!
### Workshop 7 · Span and redundant generators

You have a set of allowed vectors and may add and scale them repeatedly. Which vectors are
reachable, and when can one generator be discarded?

Definition. A linear combination is a finite sum of scalar multiples. The span of S contains
all such sums of members of S, including the empty sum zero. It is the smallest subspace
containing S.

To bound a span from above, test only its generators. Closure of the target subspace takes
care of every finite combination at once. In the reverse direction, one coefficient equal to
one shows that the generator itself is already a combination.

Reading note. The generating set itself need not contain zero. Its span always does.
Distinguish belonging to S from being expressible using members of S.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For vectors u,v, membership of v in the span of u is equivalent to v = au for some
scalar a.

Proof. A finite sum of multiples of u combines into one multiple whose coefficient is the
sum of the coefficients. Conversely a single multiple is already an allowed combination.
-/

theorem oneGenerator (u v : V) :
    v ∈ Submodule.span K {u} ↔ ∃ a : K, a • u = v := by
  exact Submodule.mem_span_singleton

/-!
Theorem. The span of a set S is contained in a subspace U if and only if every generator in
S belongs to U.

Proof. Each generator is a member of its span, proving one implication. Conversely, scalar
multiplication in U handles each term in a finite combination. Repeated addition keeps the
sum in U, including zero for an empty sum.
-/

theorem spanBoundByGenerators (S : Set V) (P : Submodule K V) :
    Submodule.span K S ≤ P ↔ S ⊆ (P : Set V) := by
  exact Submodule.span_le

/-!
Example. Show that (4,7) belongs to the real span of (1,1) and (0,1).

Proof. The first coordinate forces coefficient 4 on the first generator. To reach 7 in the
second coordinate, add 3 copies of the other generator. Thus 4(1,1)+3(0,1) = (4,7).
-/

theorem twoGeneratorWitness :
    ((4,7) : ℝ × ℝ) ∈ Submodule.span ℝ {(1,1),(0,1)} := by
  apply Submodule.mem_span_pair.mpr
  exact ⟨4,3,by ext <;> norm_num⟩

/-!
Exercise. Decide whether the real pair (2,5) belongs to the span of (1,2).

Hint. First decide what the two coordinates of any multiple must satisfy. Then test whether
the extra generator enlarges the smallest containing subspace.

Solution. Every multiple has the form (a,2a). Its first coordinate would force a = 2 and
hence its second would have to be 4. This contradicts the required second coordinate 5.
-/

theorem offGeneratorLine : ((2,5) : ℝ × ℝ) ∉ Submodule.span ℝ {(1,2)} := by
  intro h
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  norm_num at p q
  linarith

/-!
Exercise. Suppose v already belongs to the span of S. Prove adjoining v to S leaves the span
unchanged.

Hint. First decide what the two coordinates of any multiple must satisfy. Then test whether
the extra generator enlarges the smallest containing subspace.

Solution. The original span contains every original generator and v. By minimality it
contains the enlarged span. Conversely the enlarged span contains S and hence all of its
original span, giving equality.
-/

theorem redundantGenerator (S : Set V) (v : V) (h : v ∈ Submodule.span K S) :
    Submodule.span K (insert v S) = Submodule.span K S := by
  exact Submodule.span_insert_eq_span h

end

/-!
Reading note. The order symbol ≤ compares subspaces by inclusion. In S ⊆ U Lean converts the
subspace U to its underlying set, so the two sides of the comparison have matching types.
-/

/-!
## 13. Independence and exchange

[Read chapter 13](books/LinearAlgebra.pdf#page=51)

Prerequisites. 12 · Generating sets and span.

A linear relation on a finite indexed family is a list of coefficients whose weighted sum is
zero. Independence means every relation has only zero coefficients. A basis is an
independent spanning family. If a relation has a nonzero coefficient, solve for that vector
by division. Deleting it leaves the span unchanged. Starting with any finite generating list
and deleting until no such relation exists gives a basis, including the empty basis of the
zero space. A space admitting a finite generating list is finite-dimensional.

Example. Three vectors in a plane are dependent even if no two are parallel. Take e₁, e₂ and
e₁ + e₂. The coefficients 1, 1 and −1 give a zero combination. Neither coordinate axis
contains the vector (1,1).
-/

theorem f13Three (x y : ℝ × ℝ) :
    x + y + (-1 : ℝ) • (x+y) = 0 := by
  rw [neg_one_smul, add_neg_cancel]

/-!
Theorem. In finite-dimensional V over K, an independent family indexed by a finite type n
has at most dim V members.

Proof. Exchange argument. Given an independent list u₁,…,uᵣ and a spanning list of length n,
insert the u vectors in order. At stage k write uₖ using the earlier inserted vectors and
remaining old ones. An old vector must have a nonzero coefficient, since otherwise uₖ would
depend on its predecessors. Solve for that old vector and replace it by uₖ. This retains
spanning and consumes one old position, proving r ≤ n. Using each of two bases as the
spanning list in turn proves equal size, called dim V. Taking a basis for the initial
spanning list gives the bound for any finite index set. To extend an independent list to a
basis, scan a generating list and append only vectors outside the current span. Each
insertion preserves independence and the final list spans.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {n : Type} [Fintype n]

theorem independentBound [FiniteDimensional K V] (v : n → V)
    (h : LinearIndependent K v) :
    Fintype.card n ≤ finrank K V := by
  exact h.fintype_card_le_finrank

end

/-!
Scope. The finite independent family has cardinality bounded by dimension. Equality is a
separate basis criterion. Pairwise nonparallel vectors can form a dependent triple.
Independence concerns every finite relation at once.

### Problems
-/

/-!
Exercise. Can four real polynomials of degree at most two be independent?

Hint. Pairwise nonparallel vectors can form a dependent triple. Independence concerns every
finite relation at once.

Solution. The basis 1, t, t² gives dimension three. The bound rules out four independent
members.
-/

theorem f13Polynomials (v : Fin 4 → Polynomial.degreeLT ℝ 3) :
    ¬ LinearIndependent ℝ v := by
  intro h
  have e := h.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ 3)] at e
  simp at e

/-!
Exercise. Can a family containing zero be independent?

Hint. Use coefficient 1 on that vector.

Solution. Putting coefficient 1 on the zero vector and 0 elsewhere gives a nontrivial zero
relation. Hence the family is dependent.
-/

theorem f13Nonzero {I E : Type} [AddCommGroup E] [Module ℝ E]
    (v : I → E) (h : LinearIndependent ℝ v) (i : I) : v i ≠ 0 := by
  exact h.ne_zero i

/-!
Exercise. Prove the deletion step for a relation ax+y=0 with a ≠ 0. Express x in terms of y.

Hint. First isolate ax.

Solution. The equation gives ax=−y. Applying a⁻¹ to both sides leaves x=a⁻¹(−y). Here y may
stand for the sum of all the other terms.
-/

theorem f13Delete {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    (x y : E) (a : F) (ha : a ≠ 0) (h : a • x + y = 0) :
    x = a⁻¹ • (-y) := by
  rw [← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ ha]

/-!
Exercise. Prove that any two finite bases have the same number of vectors.

Hint. Bound each independent list by the size of the other spanning list.

Solution. Exchange into the second basis bounds the first size by the second. Reversing the
roles bounds the second by the first. The sizes are equal.
-/

theorem f13Card {I J E : Type} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis I ℝ E) (d : Module.Basis J ℝ E) :
    Fintype.card I = Fintype.card J := by
  rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis d]

/-!
### Workshop 8 · Independent families and zero relations

If two different coefficient lists produce the same vector, subtracting them gives a
nontrivial expression for zero. How can we detect this in a pair?

Definition. A family is linearly independent over K when every finite linear combination
equal to zero has all coefficients zero. A relation with even one nonzero coefficient proves
dependence.

To solve au+bv = 0 for u, division by a requires a ≠ 0. If a vanishes instead, the remaining
equation bv = 0 forces b = 0 using the separate hypothesis v ≠ 0. Both conditions in the
criterion matter.

Reading note. For a pair, checking that the vectors differ is insufficient. Over ℝ, even
distinct vectors 2v and 3v obey the nontrivial relation 3(2v)−2(3v) = 0.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every vector in a linearly independent family is nonzero.

Proof. If one vector vanished, giving it coefficient one and every other vector coefficient
zero would produce a zero combination with a nonzero coefficient. That contradicts
independence.
-/

theorem independentNonzero {I : Type}
    (v : I → V) (h : LinearIndependent K v) (i : I) :
    v i ≠ 0 := by
  exact h.ne_zero i

/-!
Theorem. An ordered pair (u,v) is independent iff v is nonzero and no multiple of v equals
u.

Proof. An independent pair cannot contain zero or satisfy u−cv = 0. Conversely, in au+bv = 0
a nonzero a would imply u = (−b/a)v. Thus a = 0, and v ≠ 0 forces b = 0.
-/

theorem pairCriterion (w : Fin 2 → V) : LinearIndependent K w ↔
    w 1 ≠ 0 ∧ ∀ a : K, a • w 1 ≠ w 0 := by
  exact linearIndependent_fin2

/-!
Example. Show that the real vectors (1,3) and (0,2) are independent.

Proof. The second vector is nonzero because its second entry is 2. Every multiple of it has
first coordinate zero, whereas (1,3) has first coordinate one. The pair criterion applies.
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
Exercise. If the first member of a pair equals c times the second, prove that the pair is
dependent.

Hint. For a proportional pair use the multiplier itself as a witness. For repeated indices
subtract one copy from the other.

Solution. The hypothesized scalar c witnesses a forbidden equality in the pair criterion.
Explicitly, taking coefficients 1 and −c gives zero with a nonzero first coefficient.
-/

theorem multiplePairDependent (w : Fin 2 → V) (c : K) (h : w 0 = c • w 1) :
    ¬LinearIndependent K w := by
  intro k
  exact (linearIndependent_fin2.mp k).2 c h.symm

/-!
Exercise. Show that an independent indexed family assigns distinct vectors to distinct
indices.

Hint. For a proportional pair use the multiplier itself as a witness. For repeated indices
subtract one copy from the other.

Solution. If two distinct indices gave the same vector, assign coefficients 1 and −1 at
those indices and zero elsewhere. The resulting zero relation would have a nonzero
coefficient, contradicting independence.
-/

theorem independentNoRepetitions {I : Type}
    (v : I → V) (h : LinearIndependent K v) :
    Function.Injective v := by
  exact h.injective

end

/-!
Reading note. The notation Fin 2 → V describes an ordered pair indexed by 0 and 1. Mathlib’s
linearIndependent\_fin2 uses the second vector as the reference direction.
-/

/-!
### Workshop 10 · Exchange and basis extension

You want to include a new direction in an existing spanning family. Which old vector can be
removed while keeping all previously available directions?

Definition. An exchange replaces a generator with a vector that genuinely needs that
generator. Repeated exchange compares an independent family with a spanning family. An
independent set can also be enlarged to a basis.

Collect every occurrence of y under one coefficient. If this coefficient vanished, the
remaining expression would place x in the old span. This contradiction licenses division and
identifies a vector whose replacement preserves the span.

Reading note. In an expression x = ay + z, recovering y requires a ≠ 0. Check that x lies
outside the span of the remaining generators before attempting division.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If x belongs to the span after adjoining y to S, write x = ay+z with z in the old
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
Theorem. If x belongs to the span of S with y adjoined but lies outside the span of S, then
y belongs to the span of S with x adjoined.

Proof. Write x = ay+z with z in the old span. The coefficient a is nonzero, since otherwise
x = z. Solving gives y = a⁻¹(x−z), a combination of x and elements of S.
-/

theorem exchangeGenerator {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S))
    (k : x ∉ Submodule.span K S) :
    y ∈ Submodule.span K (insert x S) := by
  exact mem_span_insert_exchange h k

/-!
Example. Recover (0,1) from the real generators (1,0) and (3,2).

Proof. Half of the second vector has vertical coordinate 1 and horizontal coordinate 3/2.
Subtracting 3/2 copies of the first gives (0,1), exhibiting the old vertical vector after
replacement.
-/

theorem replaceVerticalVector :
    ((0,1) : ℝ × ℝ) ∈ Submodule.span ℝ {(1,0),(3,2)} := by
  apply Submodule.mem_span_pair.mpr
  exact ⟨-3/2,1/2,by ext <;> norm_num⟩

/-!
Exercise. Under the exchange hypotheses, prove that adjoining x or adjoining y to S produces
the same span.

Hint. For the first exercise check both directions of inclusion. For the second, ask why a
maximal independent family must span.

Solution. The span with y contains S and x by assumption. The span with x contains S and y
by exchange. Each therefore contains the span generated by the other family, giving
equality.
-/

theorem exchangeSameSpan {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S))
    (k : x ∉ Submodule.span K S) :
    Submodule.span K (insert x S) = Submodule.span K (insert y S) := by
  have e := exchangeGenerator h k
  rw [← Submodule.span_insert_eq_span e, Set.insert_comm,
    Submodule.span_insert_eq_span h]

/-!
Exercise. Show that any independent subset S of a vector space is contained in the range of
some basis.

Hint. For the first exercise check both directions of inclusion. For the second, ask why a
maximal independent family must span.

Solution. Enlarge S to a maximal independent set. In finite dimension, add available
spanning vectors whenever they preserve independence. In general use Zorn’s lemma, since any
finite relation in a chain union already occurs in one member. Maximality forces spanning,
as any vector outside the span could be added.
-/

theorem extendIndependentSet (S : Set V) (h : LinearIndepOn K id S) :
    ∃ (I : Type) (b : Basis I K V), S ⊆ Set.range b := by
  refine ⟨_,Basis.extend h,?_⟩
  rw [Basis.range_extend]
  exact Basis.subset_extend h

end

/-!
Reading note. The expression insert y S adjoins a generator to a set. LinearIndepOn K id S
tests independence of the vectors of S indexed by themselves.
-/

/-!
## 14. Bases and coordinate maps

[Read chapter 14](books/LinearAlgebra.pdf#page=56)

Prerequisites. 13 · Independence and exchange.

Fix a finite ordered basis B=(b₁,…,bₙ). For x=Σᵢ cᵢbᵢ, its coordinate column \[x\] in B
records the coefficients in that order. Existence follows from spanning. Subtracting two
expansions yields a zero relation, so independence gives uniqueness. Coordinates preserve
addition and scaling by combining expansions termwise. Reconstruction is their inverse,
making the coordinate map a linear isomorphism, meaning a reversible linear map. To pass
from B to another basis D, use the columns \[bᵢ\] in D. Multiplication then reconstructs
\[x\] in D with the same weights. This passive change alters the description while fixing x.

Example. In the ordered basis (1,1),(1,−1), the vector (1,1) has coordinates (1,0). The
equations are a+b=1 and a−b=1. Their sum gives a=1, and then b=0.
-/

theorem f14First (a b : ℝ) :
    (a+b = 1 ∧ a-b = 1) ↔ (a = 1 ∧ b = 0) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Theorem. The coordinates of basis vector bᵢ in its own basis are 1 at i and 0 elsewhere.

Proof. The standard column eᵢ has entry δᵢⱼ in position j, where the Kronecker delta equals
1 for i=j and 0 otherwise. Its expansion in B is precisely bᵢ. Uniqueness forces \[bᵢ\] in B
to equal eᵢ. In the real plane let u=(1,1), v=(1,−1). To express (x,y) solve a+b=x, a−b=y.
Addition and subtraction give a=(x+y)/2 and b=(x−y)/2. Substitution checks both equations,
so every vector has exactly one such pair. The two columns therefore form a basis. In
characteristic two they would be identical.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {n : Type}

theorem basisCoordinate (b : Basis n K V) (i : n) :
    b.repr (b i) = Finsupp.single i 1 := by
  exact b.repr_self i

end

/-!
Scope. These are the coordinates in the same basis. The index set can be infinite. Keep the
order of the basis visible when writing a coordinate column. Permuting the basis permutes
the entries.

### Problems
-/

/-!
Exercise. Find the coordinates of (3,1) in that basis. What happens when its order is
reversed?

Hint. Keep the order of the basis visible when writing a coordinate column. Permuting the
basis permutes the entries.

Solution. Solve a + b = 3 and a − b = 1 to get (2,1). Reversing the basis swaps the
coordinates to (1,2).
-/

theorem f14Order (a b : ℝ) :
    ((a+b = 3 ∧ a-b = 1) ↔ (a = 2 ∧ b = 1)) ∧
    ((a+b = 3 ∧ -a+b = 1) ↔ (a = 1 ∧ b = 2)) := by
  constructor <;> constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise. What standard coordinates correspond to weights 3 and −2 on u and v?

Hint. Sum first components and subtract the weights for the second.

Solution. The resulting coordinates are 3+(−2)=1 and 3−(−2)=5.
-/

theorem f14Rebuild : ((3 + -2, 3 - -2) : ℝ × ℝ) = (1, 5) := by
  norm_num

/-!
Exercise. Recover both oblique weights for every real pair (x,y), proving the converse too.

Hint. Add the coordinate equations, then subtract them.

Solution. Adding gives 2a=x+y and subtracting gives 2b=x−y. Conversely the sum of the two
proposed halves is x and their difference is y.
-/

theorem f14Recover (a b x y : ℝ) :
    (a+b = x ∧ a-b = y) ↔ (a = (x+y)/2 ∧ b = (x-y)/2) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise. Show that agreeing in every coordinate of one basis forces equality of vectors.

Hint. Reconstruct each vector.

Solution. Equality of all entries gives identical coordinate columns. Applying the inverse
coordinate map to them recovers the original vectors, which are therefore equal.
-/

theorem f14Agree {I E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis I ℝ E) (x y : E)
    (h : ∀ i, b.repr x i = b.repr y i) : x = y := by
  exact b.repr.injective (Finsupp.ext h)

/-!
### Workshop 9 · Bases and the uniqueness of coordinates

Why can two numbers describe a point of the plane even when the chosen axes are oblique? The
reconstruction must exist and must be unique.

Definition. A basis is a linearly independent spanning family. With a finite basis b, the
coordinates of v are the scalars cᵢ such that v equals the sum of cᵢbᵢ. The chosen order
matters.

Spanning answers the existence question. Independence answers uniqueness after subtracting
two expressions. Keeping the two steps separate also diagnoses failure. A vector outside the
span has no coordinates, while a nonzero relation produces two expansions of zero.

Reading note. A vector stays fixed when its basis is reordered, but its coordinate list is
permuted. Always specify which basis vector receives the first coefficient.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a finite basis b and a vector v, combining the basis vectors with their
coordinates in v recovers v.

Proof. The coordinates of v encode a finite expansion of v. Extending its coefficient list
by zero at unused indices has no effect, so summing over every basis index still gives v.
-/

theorem basisReconstruction {I : Type} [Fintype I] (b : Basis I K V) (v : V) :
    ∑ i, b.repr v i • b i = v := by
  exact b.sum_repr v

/-!
Theorem. For every finite basis b of V and every v, there is exactly one coefficient tuple c
whose expansion equals v.

Proof. Existence follows from reconstruction. Given another expression, subtract the two
sums term by term. Independence forces every coefficient difference to vanish, hence the two
tuples agree at every index.
-/

theorem uniqueCoordinateTuple {I : Type}
    [Fintype I] (b : Basis I K V) (v : V) :
    ∃! c : I → K, ∑ i, c i • b i = v := by
  refine ⟨b.equivFun v, b.sum_equivFun v, ?_⟩
  intro c h
  apply b.equivFun.symm.injective
  rw [b.equivFun_symm_apply, h, b.equivFun.symm_apply_apply]

/-!
Example. Determine all real a,b for which a(1,2)+b(1,−1) equals (4,5).

Proof. The coordinate equations are a+b = 4 and 2a−b = 5. Adding gives 3a = 9, so a = 3 and
b = 1. Substitution verifies both coordinates.
-/

theorem obliqueCoordinates (a b : ℝ) :
    a • ((1,2) : ℝ × ℝ) + b • ((1,-1) : ℝ × ℝ) = (4,5) ↔
    a = 3 ∧ b = 1 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise. Find the jth coordinate of basis vector bᵢ in its own basis.

Hint. For the first exercise write the coordinates of a single generator. For the second,
reconstruct the vectors from their matching lists.

Solution. The coefficient list having one at i and zero elsewhere reconstructs bᵢ. Since
every basis expansion is unique, its jth entry must be one for j = i and zero otherwise.
-/

theorem coordinatesOfBasisMember {I : Type}
    [DecidableEq I] (b : Basis I K V) (i j : I) :
    b.repr (b i) j = if i = j then 1 else 0 := by
  exact b.repr_self_apply i j

/-!
Exercise. If two vectors have identical coordinates in a fixed basis, prove they are equal.

Hint. For the first exercise write the coordinates of a single generator. For the second,
reconstruct the vectors from their matching lists.

Solution. Expand both vectors using the shared coordinate list. Only finitely many entries
are nonzero even for an infinite basis. The sums have the same terms with the same
coefficients, so their values coincide.
-/

theorem sameCoordinates {I : Type} (b : Basis I K V) (v w : V)
    (h : ∀ i, b.repr v i = b.repr w i) : v = w := by
  apply b.repr.injective
  exact Finsupp.ext h

end

/-!
Reading note. A finite basis b gives the coordinate isomorphism b.equivFun. The inverse
sends a tuple c to its expansion. Injectivity of this inverse proves uniqueness of c.
-/

/-!
### Workshop 11 · Dimension and the exchange bound

Could a clever choice of vectors shrink a basis from five entries to four? Exchange gives a
counting argument that works without determinants.

Definition. A space is finite-dimensional if a finite family spans it. Its dimension is the
size of any basis. A spanning family can contain unnecessary vectors, and an independent one
may still require further directions.

Once the first k independent vectors have been inserted, the next one cannot lie in their
span. Its expression must therefore involve an old generator. Replacing one such generator
costs exactly one position, and there are only s positions available.

Reading note. Count the indices of a family when it is given as a list. Duplicate entries
count toward its length even though they never add new directions.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. In a finite-dimensional space, every basis indexed by a finite set I has size dim V.

Proof. Compare two finite bases by exchanging the vectors of the first into the second.
Independent vectors consume separate positions. Reversing the comparison forces equal sizes.
Thus counting the indices of any basis yields the dimension.
-/

theorem basisSizeInvariant {I : Type} [Fintype I] (b : Basis I K V) :
    finrank K V = Fintype.card I := by
  exact finrank_eq_card_basis b

/-!
Theorem. For a finite-dimensional space, every independent list of length r has length at
most that of any spanning list of length s.

Proof. Insert the independent vectors successively into the spanning list. The next vector
is outside the span of those already inserted. By exchange one remaining original vector can
be replaced while keeping the list spanning. After s steps no original position remains, so
r ≤ s.
-/

theorem exchangeLengthBound [FiniteDimensional K V] {r s : ℕ}
    (u : Fin r → V) (v : Fin s → V) (hu : LinearIndependent K u)
    (hv : Submodule.span K (Set.range v) = ⊤) : r ≤ s := by
  simpa using hu.fintype_card_le_finrank.trans
    (finrank_le_of_span_eq_top hv)

/-!
Example. Compute the dimension of the real coordinate plane over the real field.

Proof. The vectors (1,0) and (0,1) span by the coordinate decomposition. A zero combination
forces both coefficients to vanish, so they are independent. This basis has two members.
-/

theorem dimensionOfPair : finrank ℝ (ℝ × ℝ) = 2 := by
  simp [finrank_prod, finrank_self]

/-!
Exercise. Prove that the space of K-valued tuples indexed by Fin d has dimension d,
including d = 0.

Hint. For the first exercise count coordinate vectors. For the second, suppose all four are
independent and compare their number with the dimension.

Solution. Use the d coordinate vectors. Every tuple is the sum of these vectors weighted by
its entries. A zero combination has each coordinate zero, proving independence. For d = 0
the empty family spans the zero space.
-/

theorem coordinateDimension (d : ℕ) : finrank K (Fin d → K) = d := by
  simp

/-!
Exercise. Can four vectors in the three-dimensional real coordinate space be independent?

Hint. For the first exercise count coordinate vectors. For the second, suppose all four are
independent and compare their number with the dimension.

Solution. If independent, their number would be at most the dimension, as seen by comparison
with the three coordinate vectors. This would give 4 ≤ 3, an impossibility.
-/

theorem fourInThree (v : Fin 4 → Fin 3 → ℝ) : ¬ LinearIndependent ℝ v := by
  intro h
  have k := h.fintype_card_le_finrank
  simp at k

end

/-!
Reading note. Mathlib uses finrank K V for finite dimension over K. The type Fin n carries n
indices, so simp can evaluate the cardinality of an explicitly sized family.
-/

/-!
## 15. Sums and direct decompositions

[Read chapter 15](books/LinearAlgebra.pdf#page=61)

Prerequisites. 11 · Spaces and subspaces • 14 · Bases and coordinate maps.

Subspaces S,T of V have sum S+T=\{s+t | s in S, t in T\}. Their intersection contains
exactly the vectors common to both. The external direct sum consists of ordered pairs (s,t)
with componentwise operations. Adding the components maps it onto S+T. This is one-to-one
precisely when S∩T=\{0\}, in which case the sum inside V is called direct. Indeed s+t=s′+t′
gives s−s′=t′−t in the intersection. Conversely a nonzero common vector w gives w+0=0+w with
different components. In a direct sum the two component projections are linear by
uniqueness, add to the identity and kill one another’s images.

Example. Two distinct planes through 0 in three-space meet in a line, giving 3 + 1 = 2 + 2.
Their sum has dimension at least three since one plane contains a direction outside the
other. It fills the ambient space. The dimension formula below then leaves one dimension in
common.
-/

theorem f15Planes {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S T : Submodule ℝ E)
    (he : Module.finrank ℝ E = 3) (hs : Module.finrank ℝ S = 2)
    (ht : Module.finrank ℝ T = 2) (h : S ≠ T) :
    Module.finrank ℝ ↥(S ⊓ T) = 1 := by
  have g := S.finrank_sup_add_finrank_inf_eq T
  have u := (S ⊔ T).finrank_le
  have l : Module.finrank ℝ ↥(S ⊓ T) < 2 := by
    by_contra! e
    have s : S ⊓ T = S :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (hs.le.trans e)
    have t : S ⊓ T = T :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (ht.le.trans e)
    exact h (s.symm.trans t)
  omega

/-!
Theorem. For finite-dimensional subspaces S,T, dim(S+T) + dim(S∩T) = dim S + dim T.

Proof. Grassmann’s formula. Assume S and T finite-dimensional. Choose a basis B of their
intersection and extend it separately by lists A for S and C for T. The combined list A,B,C
spans S+T by adding the two expansions. In a zero relation write a+b+c=0 for the three
partial sums. Then a+b=−c belongs to both S and T. Write this vector using B alone.
Uniqueness in the basis A,B of S forces every coefficient of A to vanish. Now b+c=0, so
independence of B,C in T kills all remaining coefficients. Thus the combined list is a
basis. Its size plus the size of B counts precisely the two original bases, proving
dim(S+T)+dim(S∩T)=dim S+dim T.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem dimensionSum (S T : Submodule K V)
    [FiniteDimensional K S] [FiniteDimensional K T] :
    finrank K ↥(S ⊔ T) + finrank K ↥(S ⊓ T) =
      finrank K S + finrank K T := by
  exact S.finrank_sup_add_finrank_inf_eq T

end

/-!
Scope. Only the summands need finite dimension. The ambient vector space may be
infinite-dimensional. Use the dimension of the intersection to quantify the failure of
uniqueness in a sum.

### Problems
-/

/-!
Exercise. Two subspaces of dimensions 4 and 5 span a 7-dimensional space. Is their sum
direct?

Hint. Use the dimension of the intersection to quantify the failure of uniqueness in a sum.

Solution. The intersection has dimension 4 + 5 − 7 = 2. It contains nonzero vectors, so
decomposition is not unique.
-/

theorem f15Overlap {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S T : Submodule ℝ E)
    (hs : Module.finrank ℝ S = 4) (ht : Module.finrank ℝ T = 5)
    (hu : Module.finrank ℝ ↥(S ⊔ T) = 7) :
    Module.finrank ℝ ↥(S ⊓ T) = 2 ∧ S ⊓ T ≠ ⊥ := by
  have e := S.finrank_sup_add_finrank_inf_eq T
  have k : Module.finrank ℝ ↥(S ⊓ T) = 2 := by omega
  refine ⟨k, ?_⟩
  intro h
  have z : Module.finrank ℝ ↥(S ⊓ T) = 0 := Submodule.finrank_eq_zero.mpr h
  omega

/-!
Exercise. In ℝ³, intersect the coordinate planes x=0 and z=0. Give a parameterization.

Hint. Both equations must hold at once.

Solution. Only the second coordinate is free. The intersection is the line of all (0,t,0).
-/

theorem f15Axis (x y z : ℝ) :
    (x = 0 ∧ z = 0) ↔ ∃ t : ℝ, (x, y, z) = (0, t, 0) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨t, h⟩
    simp [Prod.ext_iff] at h
    exact ⟨h.1, h.2.2⟩

/-!
Exercise. When S∩T=\{0\}, prove equality of both components from equality of two
decompositions.

Hint. Move the S terms to one side.

Solution. The difference s−u equals v−t and lies in S and T. It vanishes, giving s=u.
Cancelling this term in the original equality gives t=v.
-/

theorem f15Unique {E : Type} [AddCommGroup E] [Module ℝ E]
    (S T : Submodule ℝ E) (h : S ⊓ T = ⊥) (s t u v : E)
    (hs : s ∈ S) (ht : t ∈ T) (hu : u ∈ S) (hv : v ∈ T)
    (e : s+t = u+v) : s = u ∧ t = v := by
  have d : s - u = v - t := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using e
  have m : s - u ∈ S ⊓ T := ⟨S.sub_mem hs hu, d.symm ▸ T.sub_mem hv ht⟩
  rw [h, Submodule.mem_bot, sub_eq_zero] at m
  exact ⟨m, add_left_cancel (m ▸ e : u+t = u+v)⟩

/-!
Exercise. Let P be a linear projection, so P(Px)=Px. Show that x−Px is killed by P.

Hint. Apply P to the difference.

Solution. Linearity gives P(x−Px)=Px−P(Px). Idempotence reduces this to Px−Px=0.
-/

theorem f15Projection {E : Type} [AddCommGroup E] [Module ℝ E]
    (P : E →ₗ[ℝ] E) (h : ∀ x, P (P x) = P x) (x : E) :
    P (x - P x) = 0 := by
  rw [map_sub, h, sub_self]

/-!
### Workshop 6 · Sums and uniqueness of components

If a vector is assembled from two allowed directions, can a different choice of parts give
the same total? The overlap controls the answer.

Definition. The sum S+T consists of vectors s+t with s in S and t in T. It is direct,
written S ⊕ T, when each such decomposition is unique. The sum need not equal V.

Transfer all S terms to one side and all T terms to the other. The difference s₁−s₂ belongs
to S by subtraction and to T by equality with t₂−t₁. Uniqueness reduces to analyzing just
this one vector.

Reading note. Subspaces always share the zero vector. Trivial intersection means that this
is their only shared vector, even though neither subspace needs to be zero.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For subspaces S,T, a vector z lies in their sum exactly when z = s+t for suitable s
in S and t in T.

Proof. Sums of this form contain zero and are closed under addition and scaling by
regrouping components. They contain both subspaces and lie in every subspace containing
both. Thus they form the smallest common containing subspace.
-/

theorem membershipInSum (S T : Submodule K V) (z : V) :
    z ∈ S ⊔ T ↔ ∃ s ∈ S, ∃ t ∈ T, s+t = z := by
  exact Submodule.mem_sup

/-!
Theorem. If S and T intersect trivially, equal sums s+t = u+v with s,u in S and t,v in T
have identical components.

Proof. Rearrange to get s−u = v−t. The left side lies in S, the right side in T. Their
common value must be zero. Thus s = u, and cancellation gives t = v.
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
Example. Verify that a real pair (x,y) has exactly the axis components (x,0) and (0,y).

Proof. Writing a proposed decomposition as (a,0)+(0,b) gives (a,b). Equality with (x,y)
forces a = x and b = y. Conversely those two choices give the required pair.
-/

theorem coordinateAxisSplit (a b x y : ℝ) :
    (a,0) + (0,b) = (x,y) ↔ a = x ∧ b = y := by
  simp [Prod.ext_iff]

/-!
Exercise. If any two equal S+T decompositions have equal first components, prove that S and
T intersect trivially.

Hint. First compare two decompositions of a common vector. For the other exercise split the
pair along the two diagonals.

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
Exercise. Express any real pair (x,y) as (a,a)+(b,−b) and establish uniqueness of the two
coefficients.

Hint. First compare two decompositions of a common vector. For the other exercise split the
pair along the two diagonals.

Solution. We require a+b = x and a−b = y. Adding these equations gives 2a = x+y, and
subtracting gives 2b = x−y. Substituting these coefficients satisfies both equations.
-/

theorem diagonalPairSplit (a b x y : ℝ) : (a,a) + (b,-b) = (x,y) ↔
    a = (x+y)/2 ∧ b = (x-y)/2 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end

/-!
Reading note. The lattice operation S ⊔ T is subspace sum. Disjoint S T means their
intersection is the zero subspace. Merely knowing that the subspaces are distinct does not
ensure disjointness.
-/

/-!
### Workshop 12 · Counting dimensions in a sum

Two three-dimensional subspaces can span fewer than six dimensions. How much does their
intersection reduce the number of independent directions available?

Definition. For subspaces S,T the intersection S ∩ T collects common directions. The sum S+T
is generated by both together. The dimension formula compensates for counting common
directions twice.

Let r count the common basis vectors, and let a and b count the extra vectors for S and T.
To test a relation in the enlarged list, isolate the extra S vectors. Their combination lies
in T because every remaining term does. It is also in S, so its unique expansion in the
chosen S basis uses only intersection vectors.

Reading note. The union of two bases can be dependent even when there are no repeated
vectors. Start by choosing the same basis on the intersection before extending.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every subspace S of a finite-dimensional V has dimension at most dim V.

Proof. A basis of S remains linearly independent when its vectors are viewed in V. Comparing
this independent family with a basis of V gives the bound.
-/

theorem subspaceDimensionBound [FiniteDimensional K V] (S : Submodule K V) :
    finrank K S ≤ finrank K V := by
  exact S.finrank_le

/-!
Theorem. For finite-dimensional subspaces S,T, the dimensions of their sum and intersection
add up to dim S + dim T.

Proof. Extend a basis of the intersection separately inside S and T. Combine the two
extensions, listing the common basis once. The result spans the sum. In any relation the
extra S terms lie in the intersection, so their coefficients vanish. Independence in T
handles the remaining terms. Counting gives the formula.
-/

theorem dimensionOfSubspaceSum (S T : Submodule K V)
    [FiniteDimensional K S] [FiniteDimensional K T] :
    finrank K ↥(S ⊔ T) + finrank K ↥(S ⊓ T) =
      finrank K S + finrank K T := by
  exact S.finrank_sup_add_finrank_inf_eq T

/-!
Example. Subspaces of dimensions 4 and 5 in a finite-dimensional space have a sum of
dimension 7. Find the dimension of their intersection.

Proof. Insert the three known dimensions into the sum formula. The unknown d satisfies 7+d =
4+5 = 9. Thus exactly two dimensions are shared.
-/

theorem intersectionFromDimensions [FiniteDimensional K V]
    (S T : Submodule K V)
    (h : finrank K S = 4) (k : finrank K T = 5)
    (s : finrank K ↥(S ⊔ T) = 7) : finrank K ↥(S ⊓ T) = 2 := by
  have e := dimensionOfSubspaceSum S T
  omega

/-!
Exercise. If two subspaces of finite-dimensional V are complementary, show their dimensions
add up to dim V.

Hint. In the first exercise set the intersection dimension to zero. In the second, extend
the smaller basis inside the larger subspace.

Solution. Complementarity gives S+T = V and S ∩ T = \{0\}. The latter has dimension zero.
Substituting these identities into the dimension formula leaves only the dimension of V on
the left.
-/

theorem complementaryDimensions [FiniteDimensional K V]
    (S T : Submodule K V) (h : IsCompl S T) :
    finrank K S + finrank K T = finrank K V := by
  exact Submodule.finrank_add_eq_of_isCompl h

/-!
Exercise. If S lies in finite-dimensional T and the two subspaces have equal dimension,
prove S = T.

Hint. In the first exercise set the intersection dimension to zero. In the second, extend
the smaller basis inside the larger subspace.

Solution. A basis of S is independent in T. If T contained a vector outside S, adjoining
that vector would create an independent list longer than dim T. Therefore T has no such
vector.
-/

theorem sameDimensionInclusion (S T : Submodule K V) [FiniteDimensional K T]
    (h : S ≤ T) (d : finrank K S = finrank K T) : S = T := by
  exact Submodule.eq_of_le_of_finrank_eq h d

end

/-!
Reading note. The notation ↥S treats a subspace as a type of vectors with membership proofs.
This permits finrank K S and finrank K V in one dimension calculation.
-/

/-!
## 16. Linear maps and fibers

[Read chapter 16](books/LinearAlgebra.pdf#page=66)

Prerequisites. 11 · Spaces and subspaces • 12 · Generating sets and span.

A map f from V to W is linear over K if f(ax+by)=af(x)+bf(y) for every pair of vectors and
scalars. It sends zero to zero by choosing both scalars zero. Repeated application shows
that f carries every finite combination to the same combination of images. Thus prescribing
images on a basis defines a unique linear map by expansion. A composition of linear maps
preserves combinations, since each map passes the weights through unchanged. Evaluation p ↦
p(t) at a fixed scalar t is linear because polynomial sums and multiples evaluate pointwise.

Example. For f(x,y) = x + y, points (3,0) and (1,2) differ by the kernel vector (2,−2). Both
points give the same reading 3. Subtract coordinates separately and observe that 2+(−2)=0.
-/

theorem f16Two :
    (3 : ℝ) + 0 = 1 + 2 ∧ ((3, 0) : ℝ × ℝ) - (1, 2) = (2, -2) ∧
      (2 : ℝ) + -2 = 0 := by
  norm_num [Prod.ext_iff]

/-!
Theorem. For a linear map f, f(x) = f(y) iff x − y belongs to its kernel.

Proof. The kernel consists of inputs sent to zero. It contains zero and is closed under
linear combinations since a0+b0=0. The image consists of values f(v) and is closed by the
same calculation with arbitrary outputs. A fiber over w is the set of solutions of f(y)=w.
It is empty outside the image. For w=f(x), linearity gives f(y−x)=f(y)−f(x), which vanishes
exactly when f(y)=f(x). Hence every solution is x+k for some k in the kernel, and every such
sum works. For f(x,y)=x+y the lines x+y=0 and x+y=3 share direction (1,−1).
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem equalImages (f : V →ₗ[K] W) (x y : V) :
    f x = f y ↔ x-y ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

end

/-!
Lemma. A point y is in the fiber of f(x) exactly when y=x+k for some k in the kernel of f.
-/

/-!
Proof. When f(y)=f(x), take k=y−x. Linearity gives f(k)=0 and x+k=y. Conversely, if f(k)=0
then f(x+k)=f(x)+0=f(x).
-/

theorem f16Fiber {F E G : Type} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup G] [Module F G] (f : E →ₗ[F] G) (x y : E) :
    f y = f x ↔ ∃ k ∈ LinearMap.ker f, y = x + k := by
  constructor
  · intro h
    exact ⟨y - x, by rw [LinearMap.mem_ker, map_sub, h, sub_self], by abel⟩
  · rintro ⟨k, hk, rfl⟩
    rw [map_add, LinearMap.mem_ker.mp hk, add_zero]

/-!
Scope. Taking a difference describes a fiber over any attained value, without choosing
coordinates. The fiber over zero is a subspace. A nonempty fiber over a nonzero value is a
translate that misses zero.

### Problems
-/

/-!
Exercise. Describe every polynomial of degree at most two mapped to 4 by evaluation at 0.

Hint. The fiber over zero is a subspace. A nonempty fiber over a nonzero value is a
translate that misses zero.

Solution. The constant term must be 4. Thus the fiber is 4 + at + bt², a translate of the
span of t and t².
-/

theorem f16Constant (c a b : ℝ) :
    c + a*0 + b*0^2 = 4 ↔ c = 4 := by
  simp

/-!
Exercise. Parameterize the fiber x+y=3 over ℝ.

Hint. Start at (3,0) and move along the kernel.

Solution. Choose t=−y. Then x=3+t and y=−t. Conversely (3+t)+(−t)=3 for every t.
-/

theorem f16Line (x y : ℝ) :
    x + y = 3 ↔ ∃ t : ℝ, x = 3+t ∧ y = -t := by
  constructor
  · intro h
    exact ⟨-y, by linarith, by ring⟩
  · rintro ⟨t, rfl, rfl⟩
    ring

/-!
Exercise. Prove that a linear map respects a combination of two terms.

Hint. Separate the sum before moving the scalars.

Solution. Applying additivity gives f(ax)+f(by). Homogeneity turns this into af(x)+bf(y).
-/

theorem f16TwoTerms {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G) (a b : ℝ) (x y : E) :
    f (a • x + b • y) = a • f x + b • f y := by
  rw [map_add, map_smul, map_smul]

/-!
Exercise. Prove that f is injective exactly when its kernel is the zero subspace.

Hint. Compare x to zero in one direction, and x−y to zero in the other.

Solution. If f is injective, f(x)=0=f(0) forces x=0. Conversely f(x)=f(y) puts x−y in the
kernel. A zero kernel implies x−y=0 and x=y.
-/

theorem f16Test {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G) :
    Function.Injective f ↔ LinearMap.ker f = ⊥ := by
  exact LinearMap.ker_eq_bot.symm

/-!
### Workshop 13 · Linear maps from prescribed values

How many values must we specify to define a linear map on the whole space? A basis lets us
assign outputs freely and recover every remaining value.

Definition. A map T from V to W over the same field K is linear if T(u+v) = T(u)+T(v) and
T(av) = aT(v). It consequently preserves every finite linear combination.

A vector can have several expressions in a spanning family. A basis removes that ambiguity.
Use its unique coefficients for the proposed images too. Additivity and scalar compatibility
then follow from the corresponding rules for combining coefficient lists.

Reading note. Arbitrary assignments to dependent generators may be inconsistent. Whenever
the inputs satisfy a linear relation, their proposed images must satisfy the same relation.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a linear map T, scalars a,b and vectors u,v, prove T(au+bv) = aT(u)+bT(v).

Proof. First apply additivity to separate the two terms. Each image of a scaled vector then
becomes its scalar times the corresponding image by homogeneity.
-/

theorem imageOfCombination (T : V →ₗ[K] W) (a b : K) (u v : V) :
    T (a • u+b • v) = a • T u+b • T v := by
  rw [map_add, map_smul, map_smul]

/-!
Theorem. Given a basis b of V and arbitrary target values wᵢ in W, there is exactly one
linear map T with T(bᵢ) = wᵢ for all i.

Proof. Expand each input in b and replace each bᵢ by wᵢ with the same coefficient. Unique
coordinates make this unambiguous. Adding or scaling inputs adds or scales coefficients, so
the resulting map is linear. Any linear map with those prescribed images must give the same
expansion.
-/

theorem extendFromBasis {I : Type} (b : Basis I K V) (w : I → W) :
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i := by
  refine ⟨b.constr K w, b.constr_basis K w, ?_⟩
  intro T h
  apply b.ext
  intro i
  rw [h, b.constr_basis]

/-!
Example. A real linear functional T satisfies T(1,0) = 4 and T(0,1) = −1. Compute T(2,−3).

Proof. The input is twice the first coordinate vector minus three times the second.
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
Exercise. Can any real linear map from ℝ to ℝ satisfy T(x) = x+2 for every x?

Hint. For the first exercise test the origin. For the second, apply linearity to the
relation linking the third input to the first two.

Solution. Every linear map takes zero to zero, since applying additivity to 0+0 gives T(0) =
T(0)+T(0). The proposed rule takes zero to 2, making it impossible.
-/

theorem translationNotLinear : ¬∃ T : ℝ →ₗ[ℝ] ℝ, ∀ x, T x = x+2 := by
  rintro ⟨T,h⟩
  have e := h 0
  norm_num at e

/-!
Exercise. If w = 3u−v in a real vector space, prove T(w) = 3T(u)−T(v) for every real linear
functional T.

Hint. For the first exercise test the origin. For the second, apply linearity to the
relation linking the third input to the first two.

Solution. Replace w by its given combination. Linearity preserves subtraction because it
preserves addition and multiplication by −1. Pull the scalar 3 outside to obtain the
required expression.
-/

theorem constrainedThirdImage {E : Type}
    [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] ℝ)
    (u v w : E) (h : w = (3:ℝ) • u - v) : T w = 3*T u - T v := by
  rw [h, map_sub, map_smul, smul_eq_mul]

end

/-!
Reading note. An element of V →ₗ\[K\] W packages a function and its linearity proofs.
Basis.constr turns a family of target values into such a map.
-/

/-!
### Workshop 14 · Algebra of linear maps

Adding two maps and composing them are different operations. When are these operations
defined, and how does distribution connect them?

Definition. Linear maps V → W form a vector space under pointwise operations. Composition ST
means first T then S, requiring the codomain of T to match the domain of S. An endomorphism
has the same domain and codomain.

The outside map receives a linear combination of output vectors. Its own linearity moves
each scalar through the map. This explains why one cannot assume arbitrary nonlinear
postcomposition has the same distribution property.

Reading note. To compare ST and TS first check that both make sense. Even endomorphisms of a
common space can produce different answers in the two orders.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Given maps T,R from V to W and scalars a,b, compute the value of aT+bR at v.

Proof. Scaling a map scales each output, and adding maps adds their outputs at the same
input. Evaluation therefore gives aT(v)+bR(v) by the pointwise definitions.
-/

theorem mapCombinationValue (T R : V →ₗ[K] W) (a b : K) (v : V) :
    (a • T+b • R) v = a • T v+b • R v := by
  rfl

/-!
Theorem. Composing a linear combination of T and R with a linear map S on the left gives the
same linear combination of the composites.

Proof. At v the left side equals S(aT(v)+bR(v)). Linearity of S turns this into
aS(T(v))+bS(R(v)). This is the right side evaluated at the same arbitrary v, proving
equality.
-/

theorem compositionDistributes (S : W →ₗ[K] U) (T R : V →ₗ[K] W) (a b : K) :
    S.comp (a • T+b • R) = a • S.comp T+b • S.comp R := by
  apply LinearMap.ext
  intro v
  simp [map_add, map_smul]

/-!
Example. Combine the first and second coordinate maps on the real plane with weights 2 and
−3. Evaluate the result at (4,1).

Proof. The first map returns 4 and the second returns 1. Weighting their values gives
2·4−3·1 = 5, which equals evaluating the combined linear map.
-/

theorem weightedCoordinates : ((2:ℝ) • LinearMap.fst ℝ ℝ ℝ +
    (-3:ℝ) • LinearMap.snd ℝ ℝ ℝ) (4,1) = 5 := by
  norm_num

/-!
Exercise. For real plane maps D(x,y) = (2x,y) and P(x,y) = (y,x), prove DP and PD differ at
(1,0).

Hint. For the first exercise compare the two orders at (1,0). For the second, expand the
composite at an arbitrary input.

Solution. Applying P first gives (0,1), which D fixes. Applying D first gives (2,0), which P
sends to (0,2). The second coordinates differ, so these two values are distinct.
-/

theorem swapScaleOrder : let D := fun p : ℝ × ℝ => (2*p.1,p.2)
    let P := fun p : ℝ × ℝ => (p.2,p.1)
    D (P (1,0)) ≠ P (D (1,0)) := by
  norm_num

/-!
Exercise. Prove that composing three linear endomorphisms in a fixed order is independent of
the grouping.

Hint. For the first exercise compare the two orders at (1,0). For the second, expand the
composite at an arbitrary input.

Solution. For each v, either grouping first produces C(v), then B(C(v)), then A(B(C(v))).
The two grouped maps agree on every input, so they are equal.
-/

theorem compositionAssociative (A B C : V →ₗ[K] V) :
    (A.comp B).comp C = A.comp (B.comp C) := by
  rfl

end

/-!
Reading note. Use LinearMap.ext to turn equality of linear maps into equality at an
arbitrary vector. The simplifier then unfolds how composition and pointwise operations act.
-/

/-!
### Workshop 15 · Kernels, ranges and solution sets

A system may have many solutions, yet the difference of any two solves a single homogeneous
system. How much does that homogeneous system explain?

Definition. The kernel of a linear map T is the subspace of inputs sent to zero. Its range
is the subspace of actual outputs. Injectivity means equal outputs imply equal inputs.
Surjectivity means every target is attained.

Begin with two solutions of T(x) = y. Their difference lies in the kernel. Conversely,
adding any kernel vector to one solution preserves its image. This gives a complete
description of each nonempty solution set as a translated kernel.

Reading note. A trivial kernel guarantees at most one solution for each target. Existence
for every target requires a separate range argument.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a linear map T and vectors x,y, show T(x) = T(y) iff x−y belongs to ker T.

Proof. The difference x−y belongs to the kernel precisely when T(x−y) vanishes. By linearity
this value is T(x)−T(y). A difference is zero exactly when its two terms agree.
-/

theorem sameImageDifference (T : V →ₗ[K] W) (x y : V) :
    T x = T y ↔ x-y ∈ T.ker := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-!
Theorem. A linear map T is injective exactly when its kernel contains only the zero vector.

Proof. If T is injective and T(x) = 0 = T(0), then x = 0. Conversely, if only zero lies in
the kernel, equal images imply x−y lies in the kernel. Thus x−y = 0 and x = y.
-/

theorem injectiveKernelCriterion (T : V →ₗ[K] W) :
    Function.Injective T ↔ T.ker = ⊥ := by
  exact LinearMap.ker_eq_bot.symm

/-!
Example. Which points (x,y) lie in the kernel of the first-coordinate projection on the real
plane?

Proof. The projection returns x, so its value is zero precisely when x = 0. The value of y
is unrestricted. The kernel is therefore the entire second coordinate axis.
-/

theorem projectionKernel (x y : ℝ) :
    (x,y) ∈ (LinearMap.fst ℝ ℝ ℝ).ker ↔ x = 0 := by
  rw [LinearMap.mem_ker, LinearMap.fst_apply]

/-!
Exercise. Show that a linear map T is surjective iff its range is the whole target.

Hint. First prove the range statement by choosing a preimage. Then translate membership of
an intermediate output in a kernel into a composition equation.

Solution. By definition a target vector belongs to the range precisely when some input maps
to it. Requiring that for every target is equivalent to saying the range has all possible
members.
-/

theorem surjectiveRangeCriterion (T : V →ₗ[K] W) :
    Function.Surjective T ↔ T.range = ⊤ := by
  exact LinearMap.range_eq_top.symm

/-!
Exercise. For composable linear maps T and S, prove that the range of T lies in the kernel
of S iff ST is the zero map.

Hint. First prove the range statement by choosing a preimage. Then translate membership of
an intermediate output in a kernel into a composition equation.

Solution. If the inclusion holds, S(T(x)) = 0 for every x. Conversely, take any vector in
the range and write it as T(x). The vanishing composite says precisely that S kills this
vector.
-/

theorem vanishingComposite (T : V →ₗ[K] W) (S : W →ₗ[K] U) :
    T.range ≤ S.ker ↔ S.comp T = 0 := by
  exact LinearMap.range_le_ker_iff

end

/-!
Reading note. In the lattice of subspaces ⊥ denotes the zero subspace and ⊤ the whole space.
The statement T.ker = ⊥ captures triviality without explicitly quantifying over vectors.
-/

/-!
### Workshop 21 · Products and paired measurements

Two sensors report different linear measurements of the same signal. Which inputs remain
invisible once we observe both readings together?

Definition. The product W × U has coordinatewise vector operations. Linear maps f and g from
V define a paired map x ↦ (f(x),g(x)). Its two outputs can be recovered by coordinate
projections.

The zero vector in W × U is (0,0). Requiring both entries to vanish restricts the allowed
inputs to a common part of two kernels. An input seen by even one sensor cannot belong to
this intersection.

Reading note. Both readings come from the same input. Even if each sensor is individually
surjective, the pair can be constrained to a proper subspace of the output product.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The first and second projections of the paired map x ↦ (f(x),g(x)) recover f and g,
respectively.

Proof. Evaluate the paired map at x. Applying the first projection gives f(x), while
applying the second gives g(x). These pointwise identities hold for every x and therefore
identify the composites.
-/

theorem pairRecovery (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    (LinearMap.fst K W U).comp (f.prod g) = f ∧
    (LinearMap.snd K W U).comp (f.prod g) = g := by
  exact ⟨f.fst_prod g, f.snd_prod g⟩

/-!
Theorem. The kernel of the paired map (f,g) is the intersection of the individual kernels.

Proof. For any x, the pair (f(x),g(x)) vanishes exactly when f(x) and g(x) both vanish. This
is precisely membership of x in both kernels. Thus the two subspaces have identical members.
-/

theorem pairKernel (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g := by
  exact LinearMap.ker_prod f g

/-!
Example. Determine the real inputs (x,y) invisible to both measurements x+2y and 3x−y.

Proof. The second equation forces y = 3x. Substituting into the first gives 7x = 0, so x and
y vanish. The zero input indeed produces two zero outputs.
-/

theorem pairSensorPlane
    (x y : ℝ) : (x+2*y = 0 ∧ 3*x-y = 0) ↔ x = 0 ∧ y = 0 := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

/-!
Exercise. For finite-dimensional V,W, prove dim(V × W) = dim V + dim W.

Hint. Use basis vectors placed separately in each factor for the first exercise. For the
second, look at the first component alone.

Solution. Choose a basis in each factor. Embed the first as vectors (v,0) and the second as
(0,w). Together they span by adding the two components. Projecting any relation onto each
factor proves independence.
-/

theorem pairDimension [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V × W) = finrank K V + finrank K W := by
  exact Module.finrank_prod

/-!
Exercise. Suppose f is injective. Prove that the paired map (f,g) is injective for every
linear map g with the same domain.

Hint. Use basis vectors placed separately in each factor for the first exercise. For the
second, look at the first component alone.

Solution. Equality of the output pairs implies equality of their first components. These are
f(x) and f(y), so injectivity of f already forces x = y, regardless of g.
-/

theorem pairInjective
    (f : V →ₗ[K] W) (g : V →ₗ[K] U) (h : Function.Injective f) :
    Function.Injective (f.prod g) := by
  intro x y e
  exact h (congrArg Prod.fst e)

end

/-!
Reading note. The operation f.prod g pairs maps with the same domain. The lattice symbol ⊓
on submodules denotes their intersection, whereas × builds pairs of elements.
-/

/-!
## 17. Rank and nullity

[Read chapter 17](books/LinearAlgebra.pdf#page=74)

Prerequisites. 13 · Independence and exchange • 16 · Linear maps and fibers.

For f from finite-dimensional V into W, define rank as dim(im f) and nullity as dim(ker f).
The dimension of a subspace cannot exceed that of its ambient space by the independence
bound. A proper subspace has strictly smaller dimension because appending any vector outside
it extends its basis to a longer independent family. Thus if V and W have the same finite
dimension, the image fills W exactly when it has dimension dim V. A linear bijection is an
isomorphism. Its inverse respects combinations since the unique preimage of af(x)+bf(y) is
ax+by.

Example. The map (x,y,z) ↦ (x+y,z) is onto and has kernel spanned by (1,−1,0). Thus 2 + 1 =
3. The pair (a,b) has preimage (a,0,b). An input maps to zero precisely when y=−x and z=0.
Taking x as the parameter gives the stated generator.
-/

theorem f17Onto : Function.Surjective
    (fun p : ℝ × ℝ × ℝ => (p.1+p.2.1, p.2.2)) := by
  rintro ⟨x, y⟩
  exact ⟨(x, 0, y), by simp⟩

theorem f17Kernel (x y z : ℝ) :
    (x+y = 0 ∧ z = 0) ↔ ∃ t : ℝ, x = t ∧ y = -t ∧ z = 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨x, rfl, by linarith, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    simp

/-!
Theorem. For linear f from finite-dimensional V over K, dim(im f) + dim(ker f) = dim V.

Proof. Choose a basis k₁,…,kₛ of the kernel and extend it by u₁,…,uᵣ to a basis of V. Expand
any input in this basis. Applying f kills all k terms, so the images f(uᵢ) span the image.
Suppose their combination with weights aᵢ vanishes. The vector Σᵢ aᵢuᵢ then lies in the
kernel and has an expansion Σⱼ bⱼkⱼ. Subtract these expansions. Independence of the extended
basis forces all aᵢ and bⱼ to vanish. Thus the images form a basis, yielding
rank+nullity=r+s=dim V. In particular injectivity means zero nullity, hence full input rank.
In equal finite dimensions this is equivalent to surjectivity.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem rankNullity [FiniteDimensional K V] (f : V →ₗ[K] W) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) =
      finrank K V := by
  exact f.finrank_range_add_finrank_ker

end

/-!
Scope. The finite-dimensional hypothesis concerns the source of the map. The target may be
larger. Count columns to find the input dimension. A 5×8 matrix acts on eight coordinates,
so its nullity is at least three.

### Problems
-/

/-!
Exercise. Let A be a 5 by 8 matrix of rank 4 over K, acting from K⁸ to K⁵. How many free
parameters occur in a consistent system Ax=b?

Hint. Count columns to find the input dimension. A 5×8 matrix acts on eight coordinates, so
its nullity is at least three.

Solution. The input dimension is 8. Rank–nullity gives dim(ker A)=8−4=4. Choose one solution
p and a basis of the kernel. Every solution equals p plus a unique combination of these four
basis vectors, so there are four freely chosen scalars.
-/

theorem f17FiveByEight {F : Type} [Field F]
    (T : (Fin 8 → F) →ₗ[F] (Fin 5 → F))
    (h : Module.finrank F (LinearMap.range T) = 4) :
    Module.finrank F (LinearMap.ker T) = 4 := by
  have e := T.finrank_range_add_finrank_ker
  rw [h, Module.finrank_pi, Fintype.card_fin] at e
  omega

/-!
Exercise. A map from ℝ⁷ to ℝ⁵ has nullity 3. Find its rank.

Hint. Which dimension is the sum of rank and nullity?

Solution. The input dimension is 7. Subtract 3 to obtain rank 4. In particular, the image is
proper.
-/

theorem f17Rank (T : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
    (h : Module.finrank ℝ (LinearMap.ker T) = 3) :
    Module.finrank ℝ (LinearMap.range T) = 4 := by
  have e := T.finrank_range_add_finrank_ker
  rw [h, Module.finrank_pi, Fintype.card_fin] at e
  omega

/-!
Exercise. Can any linear map from ℝ⁵ into ℝ³ be injective?

Hint. Bound rank by the dimension of the target.

Solution. Rank is at most 3. By rank–nullity at least two input dimensions disappear. The
kernel is nonzero and injectivity fails.
-/

theorem f17Impossible (T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    ¬ Function.Injective T := by
  intro h
  have e := LinearMap.finrank_le_finrank_of_injective h
  simp at e

/-!
Exercise. For a linear endomorphism in finite dimension, prove that injectivity and
surjectivity coincide.

Hint. Compare the rank with the common dimension.

Solution. The kernel is zero exactly when rank equals the dimension of the source. This is
also the dimension of the target, so the image then fills the target. Each implication
reverses.
-/

theorem f17End {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    Function.Injective T ↔ Function.Surjective T := by
  exact LinearMap.injective_iff_surjective

/-!
### Workshop 16 · Rank and nullity

An instrument accepts eight input coordinates but its readings use only five independent
directions. How many independent changes of input could be invisible?

Definition. The rank of T is the dimension of its range. Nullity is the dimension of its
kernel. When V is finite-dimensional, these two dimensions partition the size of any basis
of the domain.

Call the kernel basis u₁,…,uₖ and the added vectors v₁,…,vᵣ. Every input splits into a sum
from the two lists. T kills the first sum and carries the second to a combination of the
T(vⱼ). If that combination is zero, the corresponding input can also be expressed using only
the uᵢ. Uniqueness of coordinates now forces every cⱼ below to vanish.

Reading note. Rank plus nullity counts independent input directions. The target dimension
bounds the rank, but a larger output format alone cannot increase the dimension of the
range.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a linear map with finite-dimensional domain, the rank is at most the dimension of
that domain.

Proof. Map a basis of V into the target. Its images span the range since every input is a
combination of the basis vectors. An independent basis of the range can be no longer than
this spanning family.
-/

theorem rankBoundInput [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K T.range ≤ finrank K V := by
  exact T.finrank_range_le

/-!
Theorem. For every linear map T from finite-dimensional V to W, rank plus nullity equals dim
V.

Proof. Choose a basis of the kernel and extend it to a basis of V. The images of the added
vectors span the range. A relation among those images produces a combination of added
vectors in the kernel. Independence of the extended basis forces all its coefficients to
vanish. Count the two groups.
-/

theorem rankAndNullity [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K T.range + finrank K T.ker = finrank K V := by
  exact T.finrank_range_add_finrank_ker

/-!
Example. A linear map from eight real input coordinates to six real output coordinates has
rank 5. Find its nullity.

Proof. The coordinate domain has dimension 8. Rank–nullity therefore gives 5 plus the kernel
dimension equal to 8. Exactly three independent directions of input variation are lost.
-/

theorem fiveFromEight (T : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (h : finrank ℝ T.range = 5) : finrank ℝ T.ker = 3 := by
  have e := rankAndNullity T
  rw [h, coordinateDimension] at e
  omega

/-!
Exercise. Prove that no linear map from real three-space to the real coordinate plane can be
injective.

Hint. For the first exercise compare domain and range dimensions. For the second, consider
what happens when the rank equals the ambient dimension.

Solution. An injection would carry the three coordinate vectors to an independent family.
The plane has dimension two, so no independent family of three vectors fits there. Thus
injectivity is impossible.
-/

theorem noPlaneInjection (T : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    ¬Function.Injective T := by
  intro h
  have e := LinearMap.finrank_le_finrank_of_injective h
  rw [coordinateDimension, dimensionOfPair] at e
  omega

/-!
Exercise. For a linear endomorphism of a finite-dimensional space, prove injectivity is
equivalent to surjectivity.

Hint. For the first exercise compare domain and range dimensions. For the second, consider
what happens when the rank equals the ambient dimension.

Solution. By rank–nullity, having kernel dimension zero is equivalent to rank equaling dim
V. A zero-dimensional kernel is trivial, and a subspace with full dimension equals V. Apply
the kernel and range criteria to conclude.
-/

theorem finiteEndomorphismCriterion [FiniteDimensional K V] (T : V →ₗ[K] V) :
    Function.Injective T ↔ Function.Surjective T := by
  exact LinearMap.injective_iff_surjective

end

/-!
Reading note. The expressions finrank K T.range and finrank K T.ker count the output and
invisible directions. Mathlib requires finite dimension of the domain for this identity.
-/

/-!
## 18. Four subspaces and products

[Read chapter 18](books/LinearAlgebra.pdf#page=78)

Prerequisites. 7 · Products and transposes • 17 · Rank and nullity.

The four spaces of A are its column space im A, row space im Aᵀ, right nullspace ker A, and
left nullspace ker Aᵀ. Row reduction preserves the row space since each old row is a
combination of the new ones and conversely. In RREF the nonzero rows are independent by
their pivot columns. Those pivot columns are distinct coordinate columns spanning all
reduced columns. Invertible row operations preserve every column relation, so row and column
ranks both equal the pivot count. A rank factorization A=CR uses independent columns of A as
a basis matrix C and records the coordinates of every column in R.

Example. On the plane let A and B be orthogonal projections onto the first and second axes,
respectively. Both have rank one, yet AB has rank zero. Each projection keeps one coordinate
and kills the other. Whatever survives B lies on the second axis, which A kills.
-/

theorem f18Axes :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    (A*B).rank = 0 := by
  intro A B
  have h : A * B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_fin_two]
  rw [h, Matrix.rank_zero]

theorem f18AxisRank (i : Fin 2) :
    (Matrix.diagonal (fun j : Fin 2 => if j = i then (1 : ℝ) else 0)).rank =
      1 := by
  classical
  rw [Matrix.rank_diagonal]
  simp

/-!
Theorem. For compatible finite matrices over K, rank(AB) ≤ min(rank A, rank B).

Proof. Let B map into Kⁿ and A act on Kⁿ. By definition rank(AB)=dim(im(AB)). This image is
contained in im A, giving rank(AB) ≤ rank A. It is also A(im B), generated by applying A to
a basis of im B. Thus rank(AB) ≤ rank B. Restrict A to im B. Its kernel is im B ∩ ker A, so
rank–nullity gives rank B = rank(AB)+dim(im B ∩ ker A). The lost term is at most dim(ker
A)=n−rank A. Rearrangement gives Sylvester’s lower bound rank A + rank B − n ≤ rank(AB).
-/

section
variable {K : Type} [Field K]
variable {m n p : Type} [Fintype n] [Fintype p]

theorem productRank (A : Matrix m n K) (B : Matrix n p K) :
    (A*B).rank ≤ min A.rank B.rank := by
  exact le_min (Matrix.rank_mul_le_left A B) (Matrix.rank_mul_le_right A B)

end

/-!
Scope. The bound uses the two separate rank inequalities for composition. Strict inequality
is possible. Find the part of the image of B that lands in the kernel of A. This is
precisely where a product loses rank.

### Problems
-/

/-!
Exercise. For real matrices A of size n by p, B of size m by n and L of size n by m, suppose
LB=I. Prove rank(BA)=rank A.

Hint. Find the part of the image of B that lands in the kernel of A. This is precisely where
a product loses rank.

Solution. The product bound gives rank(BA) ≤ rank A. On the other hand L(BA)=(LB)A=A, so the
same bound on L(BA) gives rank A ≤ rank(BA).
-/

theorem f18Left {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq J] (B : Matrix I J ℝ) (A : Matrix J L ℝ)
    (P : Matrix J I ℝ) (h : P * B = 1) : (B*A).rank = A.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right B A)
  simpa [← Matrix.mul_assoc, h] using Matrix.rank_mul_le_right P (B*A)

/-!
Exercise. How does transposition change the rank?

Hint. Compare rows of A with columns of Aᵀ.

Solution. The columns of the transpose are exactly the rows. Their span has the same
dimension as the column space by the pivot count.
-/

theorem f18DualRank {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) : A.transpose.rank = A.rank := by
  exact Matrix.rank_transpose A

/-!
Exercise. Explain why the outer product uvᵀ has rank at most one.

Hint. Find a single generator for the columns.

Solution. Column j equals vⱼu. Thus every column lies in the span of u, of dimension at most
one. This includes u=0.
-/

theorem f18Outer {I J : Type} [Fintype J] (u : I → ℝ) (v : J → ℝ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

/-!
Exercise. For ranks 4 and 3 and shared dimension 5, bound rank(AB) from both sides.

Hint. Use the dimension lost on im B.

Solution. At most 5−4=1 dimension of im B is in ker A, so the product has rank at least
3−1=2. The upper bound is min(4,3)=3.
-/

theorem f18Bounds {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I (Fin 5) ℝ) (B : Matrix (Fin 5) J ℝ)
    (a : A.rank = 4) (b : B.rank = 3) :
    2 ≤ (A*B).rank ∧ (A*B).rank ≤ 3 := by
  have l := Matrix.rank_mul_ge A B
  have u := Matrix.rank_mul_le_right A B
  rw [Fintype.card_fin] at l
  omega

/-!
### Workshop 18 · Column spaces, row spaces and rank

Suppose a large table is generated by multiplying two much narrower tables. What can we
infer about its independent rows and columns without computing the product?

Definition. The column rank of a finite matrix is the dimension of the span of its columns.
Row rank uses its rows instead. A factorization A = CR through r intermediate coordinates
expresses each column of A using the r columns of C.

For an m by n matrix choose r independent columns spanning the column space. The resulting C
is m by r. Column j of R consists of the r coefficients needed to rebuild column j of A. Fix
row i in the product. The coefficients in that row of C are now the weights of a combination
of rows of R.

Reading note. The number of intermediate coordinates gives an upper bound. Repeated or
dependent columns in a proposed factorization can make the actual rank strictly smaller.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For compatible matrices A,B over K, each with finitely many columns, prove rank(AB) ≤
min(rank A, rank B).

Proof. Each output of AB is an output of A. Also, the image of AB is obtained by applying A
to the image of B. Applying A to a spanning family preserves spanning of that image and
cannot increase its size. Combine the two bounds.
-/

theorem productRankCeiling {I J L : Type} [Fintype J] [Fintype L]
    (A : Matrix I J K) (B : Matrix J L K) :
    (A*B).rank ≤ min A.rank B.rank := by
  exact Matrix.rank_mul_le A B

/-!
Theorem. The row and column ranks of any finite matrix over K are equal.

Proof. Take a basis of r columns from the matrix and write A = CR using their coordinate
coefficients. Each row of A then lies in the span of the r rows of R, so row rank is at most
column rank. Applying the same argument to the transpose reverses the inequality.
-/

theorem rowColumnRankEquality {I J : Type}
    [Fintype I] [Fintype J] (A : Matrix I J K) :
    finrank K (Submodule.span K (Set.range A.row)) =
      finrank K (Submodule.span K (Set.range A.col)) := by
  rw [← Matrix.rank_eq_finrank_span_row,
      ← Matrix.rank_eq_finrank_span_cols]

/-!
Example. A 5×8 matrix factors as a 5×2 matrix C times a 2×8 matrix R. Prove its rank is at
most two.

Proof. Every column of CR combines the two columns of C. Their span has dimension at most
two. Thus the product rank is at most two even though its shape alone allows five.
-/

theorem narrowProductRank (C : Matrix (Fin 5) (Fin 2) K)
    (R : Matrix (Fin 2) (Fin 8) K) :
    (C*R).rank ≤ 2 := by
  exact (Matrix.rank_mul_le_left C R).trans C.rank_le_width

/-!
Exercise. For vectors u,v over K with v finitely indexed, show that the matrix with entries
uᵢvⱼ has rank at most one.

Hint. For the first exercise inspect the form of every column. For the second, apply the
product inequality once before and once after recovery.

Solution. Column j is vⱼ times u, so every column belongs to the span of one vector. That
space is a line if u is nonzero and the zero space otherwise. Both dimensions are at most
one.
-/

theorem outerProductRankBound {I J : Type}
    [Fintype J] (u : I → K) (v : J → K) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

/-!
Exercise. For compatible finite matrices over K with DB = I, prove that left multiplication
by B preserves the rank of A.

Hint. For the first exercise inspect the form of every column. For the second, apply the
product inequality once before and once after recovery.

Solution. The product bound gives rank(BA) ≤ rank A. On the other hand, D(BA) = (DB)A = A.
Applying the same bound to D(BA) gives rank A ≤ rank(BA). Antisymmetry yields equality.
-/

theorem rankAfterEmbedding {I J L : Type}
    [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    (B : Matrix I J K) (D : Matrix J I K) (A : Matrix J L K)
    (h : D*B = 1) : (B*A).rank = A.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right B A)
  simpa [← Matrix.mul_assoc, h] using Matrix.rank_mul_le_right D (B*A)

end

/-!
Reading note. Matrix.rank counts dimensions over the scalar field. A.row and A.col are
indexed families, and Set.range turns each family into the set whose span is measured.
-/

/-!
## 19. Quotients and exactness

[Read chapter 19](books/LinearAlgebra.pdf#page=82)

Prerequisites. 15 · Sums and direct decompositions • 16 · Linear maps and fibers.

For a subspace S of V, the coset x+S consists of x+s with s in S. The quotient V/S consists
of cosets, written \[x\]. If x+S=y+S then x belongs to y+S, giving x−y in S. Conversely, if
x−y lies in S, adding it or its negative preserves membership in S, so the cosets contain
each other. Define \[x\]+\[y\]=\[x+y\] and a\[x\]=\[ax\]. Changing representatives by s and
t in S changes the outputs by s+t and as, still in S. Hence the operations are well-defined
and inherit the vector laws. The projection x ↦ \[x\] is linear, onto and has kernel S.

Example. Modulo the horizontal axis, (7,2) and (−1,2) agree because (8,0) lies on that axis.
Subtracting the coordinates gives 7−(−1)=8 and 2−2=0. Only the vertical coordinate survives
in the quotient.
-/

theorem f19Difference :
    ((7, 2) : ℝ × ℝ) - (-1, 2) = (8, 0) := by
  norm_num [Prod.ext_iff]

/-!
Theorem. Two vectors give the same class modulo S iff their difference lies in S.

Proof. The class of x is the coset x+S. If the classes coincide, x belongs to y+S, so x−y
belongs to S. Conversely, adding or subtracting an element of S preserves S. If x−y belongs
to S, this shows both inclusions between x+S and y+S.

Factorization. If f kills S then \[x\] ↦ f(x) is well-defined because equal classes
have difference in S. It is linear by the quotient operations and uniquely determined
because every class has a representative. For S=ker f this induced map is injective, since
f(x)=f(y) forces x−y in the kernel, and it is onto im f by definition. Thus V/ker f is
isomorphic to im f. A sequence is exact when at each intermediate space the incoming image
equals the outgoing kernel. The inclusion and projection give a short exact sequence 0 → S →
V → V/S → 0, by injectivity, the computed kernel and surjectivity respectively.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem sameCoset (S : Submodule K V) (x y : V) :
    (Submodule.Quotient.mk x : V ⧸ S) = Submodule.Quotient.mk y ↔
      x-y ∈ S := by
  exact Submodule.Quotient.eq S

end

/-!
Scope. Equality is taken in the quotient by a fixed subspace. The representatives can
differ. An element can have many representatives. Check that a formula on classes gives the
same answer for each representative.

### Problems
-/

/-!
Exercise. Identify real triples modulo the line spanned by (1,1,1) with pairs.

Hint. An element can have many representatives. Check that a formula on classes gives the
same answer for each representative.

Solution. Define T(x,y,z)=(x−z,y−z). It is linear, and T(u,v,0)=(u,v) proves surjectivity.
Its kernel is characterized by x=z and y=z, precisely the multiples of (1,1,1). The first
isomorphism theorem therefore identifies the quotient with ℝ² via \[x,y,z\] ↦ (x−z,y−z).
-/

theorem f19Triples :
    ∃ T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), Function.Surjective T ∧
      (∀ p, p ∈ LinearMap.ker T ↔ ∃ t : ℝ, p = (t, t, t)) ∧
      Nonempty (((ℝ × ℝ × ℝ) ⧸ LinearMap.ker T) ≃ₗ[ℝ] (ℝ × ℝ)) := by
  let T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 - p.2.2, p.2.1 - p.2.2)
      map_add' := by intros; ext <;> simp <;> abel
      map_smul' := by intros; ext <;> simp [mul_sub] }
  have h : Function.Surjective T := by
    rintro ⟨x, y⟩
    exact ⟨(x, y, 0), by simp [T]⟩
  refine ⟨T, h, ?_, ⟨T.quotKerEquivOfSurjective h⟩⟩
  rintro ⟨x, y, z⟩
  rw [LinearMap.mem_ker]
  change ((x-z, y-z) : ℝ × ℝ) = (0, 0) ↔ _
  constructor
  · intro e
    simp [Prod.ext_iff, sub_eq_zero] at e
    exact ⟨z, by rw [e.1, e.2]⟩
  · rintro ⟨t, e⟩
    simp [Prod.ext_iff] at e
    rw [e.1, e.2.1, e.2.2, sub_self]

/-!
Exercise. Show that shifting a vector by an element of S preserves its class.

Hint. Take the difference of the representatives.

Solution. The difference (x+s)−x=s belongs to S. The coset test proves equality.
-/

theorem f19Shift {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (x s : E) (h : s ∈ S) :
    (Submodule.Quotient.mk (x+s) : E ⧸ S) = Submodule.Quotient.mk x := by
  rw [Submodule.Quotient.eq S, add_sub_cancel_left]
  exact h

/-!
Exercise. Show that the class of x is zero exactly for x in S.

Hint. Compare x to the representative 0.

Solution. The zero class is S itself. Equality holds precisely when x−0 belongs to S,
equivalently x belongs to S.
-/

theorem f19Zero {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (x : E) :
    (Submodule.Quotient.mk x : E ⧸ S) = 0 ↔ x ∈ S := by
  exact Submodule.Quotient.mk_eq_zero S

/-!
Exercise. Construct a linear isomorphism from the quotient by the kernel onto the image of
f.

Hint. Send each class to the common value on it.

Solution. Equal classes have differences killed by f, so this gives a well-defined linear
map. Equal values imply equal classes by the same test. Every image value has a preimage
class, proving bijectivity.
-/

theorem f19Iso {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G) :
    ∃ e : (E ⧸ LinearMap.ker f) ≃ₗ[ℝ] LinearMap.range f,
      ∀ x : E, (e (Submodule.Quotient.mk x) : G) = f x := by
  exact ⟨f.quotKerEquivRange, fun _ => rfl⟩

/-!
### Workshop 22 · Quotients and induced maps

A device gives identical readings whenever two inputs differ by an invisible signal. How can
we describe its inputs using only information that affects the output?

Definition. The quotient V/S consists of cosets x+S. Write \[x\] for the class of x. Two
classes agree exactly when x−y belongs to S. The projection π sends x to \[x\].

Injectivity becomes easier after dividing out the kernel. If two classes have the same
image, their representatives differ by a kernel vector. The equality that used to signal
lost information now says the classes already coincide.

Reading note. A formula on classes must give identical outputs for every representative of
the same class. Test the formula first on representatives of the zero class.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a subspace S of V, equality of the classes of x,y is equivalent to x−y belonging
to S.

Proof. Membership of x in y+S is equivalent to x−y lying in S. Whenever it holds,
translating S by x−y leaves S unchanged, so the two cosets coincide. Equal cosets give the
membership immediately.
-/

theorem quotientClassTest (S : Submodule K V) (x y : V) :
    S.mkQ x = S.mkQ y ↔ x-y ∈ S := by
  exact Submodule.Quotient.eq S

/-!
Theorem. For any linear map f, there exists an isomorphism V/ker f → im f taking each class
\[x\] to f(x).

Proof. A difference in the kernel leaves f unchanged, so the rule is well defined. It is
linear on representatives. Equality of images implies the difference lies in the kernel,
proving injectivity on classes. Every element of the range has a representative, proving
surjectivity.
-/

theorem quotientRangeModel (f : V →ₗ[K] W) :
    ∃ e : (V ⧸ LinearMap.ker f) ≃ₗ[K] LinearMap.range f,
      ∀ x, (e ((LinearMap.ker f).mkQ x) : W) = f x := by
  exact ⟨f.quotKerEquivRange, fun x => f.quotKerEquivRange_apply_mk x⟩

/-!
Example. Show that x and x+s give the same input class whenever s belongs to S.

Proof. Subtract x from x+s. The difference is precisely s, hence lies in S. The class test
gives equality even if the two representatives are far apart.
-/

theorem quotientShift (S : Submodule K V) (x s : V) (h : s ∈ S) :
    S.mkQ (x+s) = S.mkQ x := by
  rw [quotientClassTest, add_sub_cancel_left]
  exact h

/-!
Exercise. Prove that dim(V/S) + dim S = dim V when V is finite-dimensional.

Hint. For the first exercise extend a basis of S. For the second, evaluate at an arbitrary
class after choosing a representative.

Solution. Extend a basis of S to one of V. Classes of the added vectors span the quotient. A
relation between these classes would put a combination of added vectors inside S, forcing
its coefficients to vanish by basis independence.
-/

theorem quotientDimension [FiniteDimensional K V] (S : Submodule K V) :
    finrank K (V ⧸ S) + finrank K S = finrank K V := by
  exact S.finrank_quotient_add_finrank

/-!
Exercise. If f vanishes on S, prove that exactly one linear map F from V/S satisfies F ∘ π =
f.

Hint. For the first exercise extend a basis of S. For the second, evaluate at an arbitrary
class after choosing a representative.

Solution. Define F(\[x\]) = f(x). If two representatives differ by s in S, their images
differ by f(s) = 0. Linearity follows on representatives. Every class is represented by some
x, so the equation fixes F everywhere.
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

end

/-!
Reading note. The symbol ⧸ denotes a quotient type. The map S.mkQ is its projection. The
expression LinearMap.range f can also serve as the subtype of outputs equipped with evidence
of membership.
-/

/-!
## 20. Duality and annihilators

[Read chapter 20](books/LinearAlgebra.pdf#page=85)

Prerequisites. 14 · Bases and coordinate maps • 16 · Linear maps and fibers • 19 · Quotients
and exactness.

The algebraic dual V∗ consists of all linear functionals V → K with pointwise operations.
Evaluation pairs φ and x by φ(x). For a finite basis bᵢ, the coordinate functionals εᵢ
extract the ith weight and satisfy εᵢ(bⱼ)=δᵢⱼ. Every φ equals Σᵢ φ(bᵢ)εᵢ by expanding its
input. Testing on each bⱼ forces those coefficients uniquely, so these functionals form the
dual basis. The annihilator of a subspace S consists of all φ vanishing on S. In finite
dimension, extending a basis of S to one of V shows that precisely the dual vectors for the
added basis positions span the annihilator.

Example. For f(x,y) = x−y and φ(t) = 3t, the pullback is the row (3,−3). Evaluate the
composite on (x,y). Distributing 3 over the difference gives the coefficients of x and y in
order.
-/

theorem f20Row (x y : ℝ) : 3*(x-y) = 3*x + (-3)*y := by
  ring

/-!
Theorem. Dualizing g after f gives the dual of f after the dual of g.

Proof. For V → W → U via f then g, pullback runs U∗ → W∗ → V∗. Define f∗(φ)(x)=φ(f(x)). Thus
for any ψ in U∗, evaluating either (g∘f)∗(ψ) or f∗(g∗(ψ)) at x gives ψ(g(f(x))). Equality
for all x gives equal functionals, and equality for all ψ gives equal maps. This uses no
inner product. The evaluation map V → V∗∗ sends x to the functional φ ↦ φ(x). In finite
dimension its values on bᵢ form the dual basis to εᵢ, since evaluation gives δᵢⱼ. Thus it is
an isomorphism, and the formula itself makes no basis choice.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem dualComposition (f : V →ₗ[K] W) (g : W →ₗ[K] U) :
    (g.comp f).dualMap = f.dualMap.comp g.dualMap := by
  exact (LinearMap.dualMap_comp_dualMap f g).symm

end

/-!
Scope. Algebraic duals reverse the order of composition. No inner product enters the
construction. Trace the source and target of a covector. A covector on the output space
pulls back to one on the input space.

### Problems
-/

/-!
Exercise. Find all real functionals on the plane annihilating the line spanned by (2,1).

Hint. Trace the source and target of a covector. A covector on the output space pulls back
to one on the input space.

Solution. Write the functional as ax + by. Vanishing on the generator says 2a + b = 0, so
all are multiples of x − 2y.
-/

theorem f20Annihilate (a b : ℝ) :
    (∀ t : ℝ, a*(2*t)+b*t = 0) ↔
    ∃ c : ℝ, ∀ x y : ℝ, a*x+b*y = c*(x-2*y) := by
  constructor
  · intro h
    have e : b = -2*a := by linarith [h 1]
    exact ⟨a, fun x y => by rw [e]; ring⟩
  · rintro ⟨c, h⟩ t
    rw [h, sub_self, mul_zero]

/-!
Exercise. Evaluate the pullback of φ(t)=2t along f(x,y)=x+3y.

Hint. Substitute f(x,y) into φ.

Solution. The result is 2(x+3y)=2x+6y, with row (2,6).
-/

theorem f20Pull (x y : ℝ) : 2*(x+3*y) = 2*x + 6*y := by
  ring

/-!
Exercise. If S lies in T, which way do their annihilators nest?

Hint. A functional vanishing on T already vanishes on fewer inputs.

Solution. Every functional that kills all of T kills all of S. Hence the annihilator of T is
contained in that of S.
-/

theorem f20Reverse {E : Type} [AddCommGroup E] [Module ℝ E]
    (S T : Submodule ℝ E) (h : S ≤ T) :
    T.dualAnnihilator ≤ S.dualAnnihilator := by
  exact Submodule.dualAnnihilator_anti h

/-!
Exercise. Prove that the pullback along a surjective linear map is injective.

Hint. Write a target vector as an image.

Solution. Suppose φ and ψ have the same pullback. For any y choose x with f(x)=y. Then
φ(y)=φ(f(x))=ψ(f(x))=ψ(y). Pointwise equality gives φ=ψ.
-/

theorem f20Onto {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G)
    (h : Function.Surjective f) : Function.Injective f.dualMap := by
  exact LinearMap.dualMap_injective_of_surjective h

/-!
### Workshop 23 · Functionals and dual coordinates

A vector can be examined by many linear measurements. How can a small list of such
measurements reconstruct every coordinate, and how do the measurements themselves form a
space?

Definition. The algebraic dual V∗ consists of all linear maps V → K. For a finite basis B,
its dual basis consists of coordinate functionals bᵢ∗ satisfying bᵢ∗(bⱼ) = 1 when i = j and
zero otherwise.

A functional is determined by its values on basis vectors because it acts linearly on their
expansions. Conversely an arbitrary list of scalar values prescribes exactly one functional.
This gives as many independent choices as there are basis vectors.

Reading note. A chosen basis identifies vectors with coordinate lists. The dual basis
depends on that choice. Without additional structure there is no preferred identification of
a vector with a functional.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a finite basis B, the ith dual functional applied to bⱼ equals one if j = i and
zero otherwise.

Proof. The coordinate expansion of bⱼ has a single nonzero coefficient at j, equal to one.
The ith coordinate functional reads this coefficient when the indices agree and zero when
they differ.
-/

theorem dualKronecker (B : Basis n K V) (i j : n) :
    B.dualBasis i (B j) = if j = i then 1 else 0 := by
  exact B.dualBasis_apply_self i j

/-!
Theorem. The dual of a finite-dimensional vector space has the same dimension as the
original space.

Proof. Evaluate a relation among the coordinate functionals on each basis vector. The lemma
isolates each coefficient, proving independence. For a functional ℓ, the combination with
coefficients ℓ(bᵢ) agrees with ℓ on each basis vector, proving spanning.
-/

theorem dualDimensionFinite [FiniteDimensional K V] :
    finrank K (Module.Dual K V) = finrank K V := by
  exact Subspace.dual_finrank_eq

/-!
Example. In the real basis (1,1),(2,−1), verify the coordinate formulas (x+2y)/3 and (x−y)/3
on any combination with coefficients a,b.

Proof. The combination is (a+2b,a−b). Insert these coordinates into the first formula to
obtain 3a/3 and into the second to obtain 3b/3. Thus both functionals recover the original
coefficients.
-/

theorem dualTiltedCoordinates (a b : ℝ) :
    (a+2*b+2*(a-b))/3 = a ∧ (a+2*b-(a-b))/3 = b := by
  constructor <;> ring

/-!
Exercise. Show that the ith coefficient of ℓ in the dual basis is ℓ(bᵢ).

Hint. Evaluate the first identity on each basis vector. For the second, first evaluate the
proposed pullback at a general input.

Solution. Expand ℓ as a combination of dual basis elements. Evaluate at bᵢ. All terms vanish
except the ith one, whose basis functional takes value one there. This leaves precisely the
desired coefficient.
-/

theorem dualExpansionCoefficient
    (B : Basis n K V) (l : Module.Dual K V) (i : n) :
    B.dualBasis.repr l i = l (B i) := by
  exact B.dualBasis_repr l i

/-!
Exercise. Given f from V to W and a functional ℓ on W, show that the pulled-back functional
takes x to ℓ(f(x)).

Hint. Evaluate the first identity on each basis vector. For the second, first evaluate the
proposed pullback at a general input.

Solution. Pulling back a measurement means first transforming its input by f, then applying
ℓ. This composite is linear because both factors preserve sums and scalar multiples.
Evaluating it at x gives the formula.
-/

theorem dualPullEvaluation (f : V →ₗ[K] W) (l : Module.Dual K W) (x : V) :
    f.dualMap l x = l (f x) := by
  exact LinearMap.dualMap_apply f l x

end

/-!
Reading note. The notation Module.Dual K V expands to a space of linear maps. The vector
B.dualBasis i is itself a function. Applying it to x extracts the ith coefficient in B.repr
x.
-/

/-!
### Workshop 24 · Dual maps and annihilators

Which measurements become identically zero after a linear transformation? In finite
dimensions these lost measurements explain why the dual map preserves rank while reversing
the direction of the original map.

Definition. For S inside W, the annihilator S⁰ is the collection of functionals on W
vanishing on S. The dual map f∗ sends ℓ to ℓ ∘ f. A functional in its kernel vanishes on the
whole image of f.

For finite-dimensional V and W let r be the rank of f and m the dimension of W. Vanishing on
a basis of its image imposes r independent coordinate conditions. The kernel of f∗ thus has
dimension m−r, leaving rank r.

Reading note. Duality reverses the order of composition. For complex spaces the algebraic
dual uses ordinary transposition in dual bases. Conjugate transposition belongs to inner
product adjoints.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The kernel of the dual map f∗ is the annihilator of the range of f.

Proof. A functional ℓ belongs to ker f∗ exactly when ℓ(f(x)) = 0 for every x. Since the
values f(x) are precisely the range elements, this condition means ℓ belongs to the
annihilator of that range.
-/

theorem dualKernelAnnihilator (f : V →ₗ[K] W) :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator := by
  exact f.ker_dualMap_eq_dualAnnihilator_range

/-!
Theorem. For a linear map between finite-dimensional spaces, the ranks of f and f∗ are
equal.

Proof. Extend a basis of im f to a basis of W. A functional annihilating the image has zero
coefficients on the original list and arbitrary coefficients on the extra list. The lemma
and rank–nullity for f∗ now give the result.
-/

theorem dualRankFinite [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) :
    finrank K (LinearMap.range f.dualMap) =
      finrank K (LinearMap.range f) := by
  exact f.finrank_range_dualMap_eq_finrank_range

/-!
Example. Which real coefficients a,b make the functional ax+by vanish on every vector of the
form (2t,−3t)?

Proof. Evaluating at t = 1 gives the necessary equation 2a−3b = 0. Conversely the value at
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
Exercise. Prove that im f∗ equals the annihilator of ker f.

Hint. For the first exercise use that arbitrary functionals on a subspace extend to the
ambient space. For the second compare transposed entries.

Solution. Every pullback vanishes on ker f. Conversely let ℓ vanish there. The rule f(x) ↦
ℓ(x) is well defined because equal images differ in their inputs by a kernel vector. Extend
this functional from im f to W using a basis extension. Its pullback is ℓ.
-/

theorem dualImageAnnihilator (f : V →ₗ[K] W) :
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator := by
  exact f.range_dualMap_eq_dualAnnihilator_ker

/-!
Exercise. In finite bases B,C show that the matrix of f∗ in the corresponding dual bases is
the transpose of the matrix of f.

Hint. For the first exercise use that arbitrary functionals on a subspace extend to the
ambient space. For the second compare transposed entries.

Solution. Entry (i,j) in the dual matrix is the ith dual coefficient of f∗(cⱼ∗), hence its
value on bᵢ. This is cⱼ∗(f(bᵢ)), exactly entry (j,i) in the original matrix.
-/

theorem dualMatrixTranspose
    (B : Basis n K V) (C : Basis m K W) (f : V →ₗ[K] W) :
    LinearMap.toMatrix C.dualBasis B.dualBasis f.dualMap =
      (LinearMap.toMatrix B C f)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr,
    LinearMap.dualMap_apply, Basis.dualBasis_apply,
    Matrix.transpose_apply, LinearMap.toMatrix_apply]

end

/-!
Reading note. The object dualAnnihilator is a submodule of the dual space. Using finrank on
the range spells out rank and keeps the source and target of each map visible.
-/

/-!
## 21. Determinants and orientation

[Read chapter 21](books/LinearAlgebra.pdf#page=90)

Part 3 · Determinants and spectra. The determinant assigns a signed scaling factor to a
square matrix. Its vanishing detects a lost dimension. Applying the same test to tI−A
detects directions on which A acts by a scalar. We will package that family of determinants
into a polynomial and then substitute the operator itself.

Prerequisites. 7 · Products and transposes • 14 · Bases and coordinate maps.

Two ordered real bases have the same orientation if the change of basis has positive
determinant. In the plane the standard basis declares a counterclockwise turn through less
than half a turn positive. Signed area assigns the opposite sign when the two sides exchange
places. Over an arbitrary field K we keep the algebra and discard the order. In
characteristic two even the two signs coincide.

Example. Columns (3,1) and (1,2) enclose signed area 3·2−1·1 = 5 in the real plane.
-/

theorem s21Example : ((!![3,1;1,2] : Matrix (Fin 2) (Fin 2) ℝ).det) = 5 := by
  norm_num [Matrix.det_fin_two]

/-!
Theorem. For a 2×2 matrix A over K with rows (a,b),(c,d), det A = ad−bc.

Proof. Number rows and columns from 1 to n. An inversion of a permutation π is a pair i < j
with π(i) > π(j). Define ε(π) as −1 raised to the inversion count. Interchanging adjacent
positions changes just one comparison, and exchanging positions i < j takes 2(j−i)−1
adjacent swaps. Thus every swap reverses the sign. Define det A by summing ε(π) ∏ⱼ
A\_\{π(j),j\} over all permutations. Each product uses one entry of every column and every
row, so the sum is linear in each separately. For equal columns pair each permutation with
the one swapping their assigned rows. The products agree and signs cancel, even in
characteristic two. Equal rows work the same way. At I only the identity permutation
contributes, giving 1. In two dimensions the identity contributes ad and the swap
contributes −cb, proving the formula. Exchanging rows reverses the sign by reindexing.
Scaling a row scales every term, and adding a multiple of another row contributes a
repeated-row determinant of zero.
-/

section
variable {K : Type} [Field K]

theorem signedArea (A : Matrix (Fin 2) (Fin 2) K) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  exact Matrix.det_fin_two A

end

/-!
Scope. The two-by-two determinant formula holds over any field. Signed Euclidean area uses
real coordinates. The sign records orientation over the reals. Take an absolute value only
when the question asks for unsigned area.

### Problems
-/

/-!
Exercise. What happens to that area if you exchange the columns and then double the new
first column?

Hint. The sign records orientation over the reals. Take an absolute value only when the
question asks for unsigned area.

Solution. The exchange flips 5 to −5. Scaling one column by 2 gives −10, with geometric area
10.
-/

theorem s21SwapScale : (2:ℝ) * 1 - 3 * 4 = -10 := by
  norm_num

/-!
Exercise. Find the signed area of (1,3) followed by (2,6).

Hint. Compare the two directions.

Solution. The second is twice the first, so the parallelogram collapses. Its signed area is
1·6−2·3 = 0.
-/

theorem s21Flat : (1:ℝ) * 6 - 2 * 3 = 0 := by
  norm_num

/-!
Exercise. Prove that a shear replacing (b,d) by (b+ta,d+tc) preserves signed area.

Hint. Expand the two products.

Solution. The change in area is atc−tac = 0. No division by a coordinate is needed.
-/

theorem s21Shear (a b c d t : ℝ) :
    a * (d+t*c) - (b+t*a) * c = a*d - b*c := by
  ring

/-!
Exercise. Prove row replacement preserves det in every size over K.

Hint. Use linearity in the changed row only.

Solution. For i ≠ j, replacing row i by row i plus c times row j changes the determinant by
c times the determinant with row j copied into row i. Alternation kills this extra term.
-/

theorem s21Replacement {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (i j : n) (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det := by
  exact Matrix.det_updateRow_add_smul_self A h c

/-!
### Workshop 68 · Permutation signs and orientation

Keeping the same vectors while changing their order may change an oriented volume. A
transposition explains the effect of every possible reordering.

Definition. A transposition exchanges two distinct slots. The sign of a finite permutation
is +1 for an even number of transpositions and −1 for an odd number. The list v ∘ σ has
entry v at index σ(i) in its ith slot.

Hold every slot but two fixed and put the same sum of vectors into those two slots. The
expanded evaluation has four terms. The two repeated-vector terms vanish, leaving the sum of
the original and the swapped expression equal to zero.

Reading note. A repeated index in a swap gives the identity permutation. The sign reversal
requires distinct indices. In characteristic two the two signs act identically.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Interchanging two distinct slots of an alternating form negates its value.

Proof. Replace both slots by the sum of their original entries. The evaluation is zero by
repetition. Expand by linearity in each of the two slots. Remove the two repeated terms. The
other two terms are negatives of each other.
-/

theorem alternatingSwapSlots {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (h : i ≠ j) :
    F (v ∘ Equiv.swap i j) = -F v := by
  exact F.map_swap v h

/-!
Theorem. For a permutation σ of finitely many slots, evaluation on v ∘ σ equals the sign of
σ acting on F(v).

Proof. Decompose σ into transpositions by placing one entry at a time in its required
position. Each swap contributes one minus sign by the lemma. The product of these signs is
the permutation sign, giving the result for every ordering.
-/

theorem alternatingPermutation {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : AlternatingMap K V K ι) (v : ι → V) (σ : Equiv.Perm ι) :
    F (v ∘ σ) = Equiv.Perm.sign σ • F v := by
  exact F.map_perm v σ

/-!
Example. For vectors (a,b) and (c,d), compare the signed area after reversing their order
with the original area ad−bc.

Proof. The new signed area is cb−da. Reorder the scalar products and factor out a minus
sign. The result is exactly −(ad−bc).
-/

theorem orientedPlaneReverse (a b c d : K) : c*b-d*a = -(a*d-b*c) := by
  ring

/-!
Exercise. What happens after two swaps of distinct slots, even if the two pairs overlap?

Hint. Track the reversal twice. For the shear of one slot, distribute the sum and discard
the repeated-vector contribution.

Solution. Apply the swap formula to the already permuted list. The second negation cancels
the first. The list may have changed, but the form has its original value.
-/

theorem twoSlotSwaps {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j r s : ι) (h : i ≠ j) (k : r ≠ s) :
    F ((v ∘ Equiv.swap i j) ∘ Equiv.swap r s) = F v := by
  rw [F.map_swap _ k, F.map_swap _ h, neg_neg]

/-!
Exercise. Show that adding c times the jth input to the ith, with i ≠ j, leaves the
alternating evaluation unchanged.

Hint. Track the reversal twice. For the shear of one slot, distribute the sum and discard
the repeated-vector contribution.

Solution. Expand in the changed slot. The first contribution is the original evaluation. In
the second contribution take out c, leaving equal inputs in positions i and j. This
contribution is zero.
-/

theorem slotShear {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (c : K) (h : i ≠ j) :
    F (Function.update v i (v i + c • v j)) = F v := by
  rw [F.map_update_add, F.map_update_smul, F.map_update_self v h,
    smul_zero, add_zero, Function.update_eq_self]

end

/-!
Reading note. The permutation sign is a unit of the integers. Lean writes its action on the
output using the scalar action symbol. This represents either the original value or its
negative.
-/

/-!
### Workshop 69 · Determinants and row operations

A signed volume vanishes on dependent rows and equals one on the standard basis. If a matrix
changes every input to such a volume, what common scale factor appears?

Definition. The determinant of a square matrix is the alternating multilinear function of
its rows normalized to take value one at the identity. The empty determinant is one.

An alternating form on d inputs in dimension d is determined by its value on the ordered
basis. Expand all inputs in the basis. Repetitions vanish, and each remaining ordering
contributes its sign times that one value.

Reading note. Multiplying an entire matrix by c multiplies every row by c. For d rows the
resulting factor is cᵈ, whereas scaling only one row contributes just c.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If two distinct rows of a square matrix are equal, its determinant vanishes.

Proof. The rows are the inputs to the alternating determinant form. The two rows provide
equal inputs in distinct slots, so the defining zero property applies.
-/

theorem duplicateRows (A : Matrix n n K) (i j : n) (h : i ≠ j)
    (e : A i = A j) : A.det = 0 := by
  exact Matrix.det_zero_of_row_eq h e

/-!
Theorem. For square matrices A and B on the same finite index set, the determinant of AB is
the product of their determinants.

Proof. Fix B. Sending the rows of A to the determinant of AB defines another alternating
multilinear form, since each row is transformed by the same linear map. At the identity its
value is det B. Uniqueness up to that scalar gives the product formula.
-/

theorem detMultiplicative (A B : Matrix n n K) : (A*B).det = A.det*B.det := by
  exact Matrix.det_mul A B

/-!
Example. Compute the determinant of the real matrix with rows (2,5) and (3,4).

Proof. In two dimensions the two permutations give the diagonal product and the negative
crossed product. Thus 2·4−5·3 = 8−15 = −7. The sign records reversal of orientation.
-/

theorem orientedAreaNumber : (!![(2:ℝ),5;3,4]).det = -7 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise. Add c times row j to a different row i. Show that the determinant is unchanged.

Hint. For a row operation, expand the changed row. For global scaling, count how many slots
contribute a scalar.

Solution. Use linearity in row i. One term is the original determinant. The second is c
times a determinant with rows i and j equal, hence vanishes by the lemma.
-/

theorem rowAdditionDet (A : Matrix n n K) (i j : n) (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det := by
  exact Matrix.det_updateRow_add_smul_self A h c

/-!
Exercise. Find det(cA) for a square matrix of size d.

Hint. For a row operation, expand the changed row. For global scaling, count how many slots
contribute a scalar.

Solution. Pull c from each row by multilinearity. The d independent scalar factors multiply
to cᵈ. When d is zero, no factor is removed and the empty product is one.
-/

theorem scaleEveryRow (A : Matrix n n K) (c : K) :
    (c • A).det = c ^ Fintype.card n * A.det := by
  exact Matrix.det_smul A c

end

/-!
Reading note. A matrix in Lean is indexed by types. In det\_smul the exponent is
Fintype.card n, the number of row indices. It is not the index type n itself.
-/

/-!
## 22. Volume and invertibility

[Read chapter 22](books/LinearAlgebra.pdf#page=95)

Prerequisites. 8 · One-sided inverses • 21 · Determinants and orientation.

Think of the columns of a real square matrix as edges. Their unsigned volume is |det A|. In
a triangular matrix any permutation other than the identity selects at least one entry on
the forbidden side of the diagonal, because the sums of the row and column indices agree.
Thus its determinant is the product of its diagonal entries. Transposition preserves
determinant by replacing each permutation by its inverse, which has the same sign since
reversing a sequence of swaps preserves its length.

Example. A shear of determinant 1 followed by scaling both coordinates by 3 has determinant
9.
-/

theorem s22Example (t : ℝ) :
    ((3:ℝ) • (!![1,t;0,1] : Matrix (Fin 2) (Fin 2) ℝ)).det = 9 := by
  norm_num [Matrix.det_smul, Matrix.det_fin_two]

/-!
Theorem. For square matrices A,B of the same size, det(AB) = det A · det B.

Proof. Let Aₖ be column k of A. Column j of AB is ∑ₖ B\_\{kj\} Aₖ. Expanding one column
after another gives det(AB) = ∑\_\{f\} (∏ⱼ B\_\{f(j),j\}) det(A\_\{f(1)\},…,A\_\{f(n)\}),
with one summand per function from the n positions to themselves. A repeated value of f
repeats a column, so only injections survive. On a finite set of this size they are
permutations π. Moving the selected columns back to order contributes ε(π). Pulling det A
out leaves precisely the defining sum for det B. Consequently A multiplies volumes by |det
A|. In particular det(A⁻¹) det A = 1 for invertible A. Conversely a singular matrix has
dependent columns and therefore determinant zero by multilinearity and alternation. Scaling
the entire matrix by c contributes n factors of c. Over the reals having determinant 1 does
not force an involution, as a nontrivial plane shear shows.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem detProduct (A B : Matrix n n K) : (A*B).det = A.det * B.det := by
  exact Matrix.det_mul A B

end

/-!
Scope. Multiplicativity includes singular matrices and requires compatible square factors of
the same size. Scaling every entry of an n×n matrix by c multiplies its determinant by c to
the nth power.

### Problems
-/

/-!
Exercise. If a real square A satisfies A² = I, which determinants can it have?

Hint. Scaling every entry of an n×n matrix by c multiplies its determinant by c to the nth
power.

Solution. Take determinants to get (det A)² = 1. Thus det A is 1 or −1. The identity and a
plane reflection realize these signs.
-/

theorem s22Involution {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A * A = 1) :
    A.det = 1 ∨ A.det = -1 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at e
  have z : (A.det - 1) * (A.det + 1) = 0 := by linarith
  rcases mul_eq_zero.mp z with p | p
  · left; linarith
  · right; linarith

/-!
Exercise. Show that transposing a real square matrix preserves determinant.

Hint. Invert the permutation indexing each term.

Solution. The transposed product chooses columns π(i) in rows i. Rename j = π(i) to recover
the original product for π⁻¹, with the same sign.
-/

theorem s22Transpose {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Aᵀ.det = A.det := by
  exact Matrix.det_transpose A

/-!
Exercise. Compute det(cA) in dimension n.

Hint. Count scaled columns.

Solution. Taking c out of each column gives cⁿ det A. In dimension zero the empty product
equals one.
-/

theorem s22Dilation {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (c : K) :
    (c • A).det = c ^ Fintype.card n * A.det := by
  exact Matrix.det_smul A c

/-!
Exercise. Prove that a square matrix over a field is a unit exactly when its determinant is
nonzero.

Hint. Use invertibility to separate independent and dependent columns.

Solution. A unit has an inverse, so its determinant has a multiplicative inverse. If the
columns were dependent, expansion in a redundant column would give zero. Thus nonzero
determinant forces a basis and yields the inverse map.
-/

theorem s22UnitCriterion {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-!
### Workshop 70 · Invertibility and spectral products

An invertible transformation sends a basis to another basis. Determinants quantify this
through nonvanishing, while a spectral factorization computes the same number from scalar
data.

Definition. A square matrix over a field is invertible when it admits a two-sided inverse.
The determinant of an endomorphism is the determinant of its matrix in any one basis used on
both sides.

If the field is algebraically closed, a zero determinant means at least one characteristic
root is zero. Over a smaller field the polynomial might not split. The determinant still
detects singularity because the scalar zero belongs to every field.

Reading note. A trivial kernel is an invertibility test here because the matrix is square
and finite. For a tall rectangular matrix a trivial kernel can coexist with a proper range.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Show that a square matrix and its transpose have the same determinant.

Proof. In the permutation expansion of the transpose, exchange the row and column labels in
each product. This replaces each permutation by its inverse. The sign of a permutation
equals the sign of its inverse, and inversion is a bijection. Thus the total sum is
unchanged.
-/

theorem transposeDeterminant (A : Matrix n n K) : Aᵀ.det = A.det := by
  exact Matrix.det_transpose A

/-!
Theorem. A square matrix over a field is invertible if and only if its determinant is
nonzero.

Proof. For an inverse B, multiplicativity gives det A times det B equal to one. Conversely,
if the columns were dependent, the rows of the transpose would be dependent, forcing a zero
determinant by the lemma and alternation. The independent columns form a basis, giving
invertibility.
-/

theorem detUnitTest (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-!
Example. Evaluate det(SAS⁻¹) for invertible S.

Proof. Multiplicativity produces the three scalar determinants. Move the first and last next
to one another. Their product is det I = 1, leaving det A.
-/

theorem conjugateDet (S A : Matrix n n K) (h : IsUnit S) :
    (S*A*S⁻¹).det = A.det := by
  exact Matrix.det_conj h A

/-!
Exercise. Given a finite basis b, show that the determinant of the representing matrix of T
is the determinant of T.

Hint. Use the same basis on both sides for an operator. For the spectral product,
triangularize and keep every repeated root.

Solution. Changing from b to any basis used to define the operator determinant conjugates
the representing matrix. The preceding calculation shows its determinant cannot change,
which proves the asserted equality.
-/

theorem basisIndependentDet (b : Basis n K V) (T : End K V) :
    (LinearMap.toMatrix b b T).det = LinearMap.det T := by
  exact LinearMap.det_toMatrix b T

/-!
Exercise. Over an algebraically closed field, identify the determinant of A with the product
of all characteristic roots, counted with multiplicity.

Hint. Use the same basis on both sides for an operator. For the spectral product,
triangularize and keep every repeated root.

Solution. Use an upper triangular representative. Its diagonal product gives its determinant
by Lesson 34. Its characteristic polynomial is the product of X minus the diagonal entries,
so the diagonal list is precisely the root multiset. Conjugation preserves both data.
-/

theorem detProductRoots [IsAlgClosed K] (A : Matrix n n K) :
    A.det = A.charpoly.roots.prod := by
  exact Matrix.det_eq_prod_roots_charpoly A

end

/-!
Reading note. IsUnit A asserts existence of an actual inverse in the matrix ring. Over a
field the equivalent condition IsUnit A.det becomes the familiar nonzero test.
-/

/-!
## 23. Minors and the adjugate

[Read chapter 23](books/LinearAlgebra.pdf#page=98)

Prerequisites. 21 · Determinants and orientation • 22 · Volume and invertibility.

A minor is the determinant of a square array cut out by choosing rows and columns in order.
The largest size of a nonzero minor is the rank. Indeed, such a minor proves independence of
its columns. Conversely select r independent columns for rank r and then r independent rows
in the resulting array, using equality of row and column ranks. For square A, delete row i
and column j and multiply the resulting minor by (−1)^(i+j) to get cofactor Cᵢⱼ. The
adjugate transposes this cofactor matrix.

Example. Rows (2,1),(3,2) give determinant 1. The adjugate with rows (2,−1),(−3,2) is the
inverse.
-/

theorem s23Example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;3,2]
    A.det = 1 ∧ A.adjugate = !![2,-1;-3,2] ∧ A * A.adjugate = 1 := by
  dsimp only
  have h : (!![2,1;3,2] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    norm_num [Matrix.det_fin_two]
  exact ⟨h, Matrix.adjugate_fin_two_of _ _ _ _,
    by rw [Matrix.mul_adjugate, h, one_smul]⟩

/-!
Theorem. For every square matrix A over K, A adj(A) = det(A) I.

Proof. Group the permutation terms using entry Aᵢⱼ. Moving row i and column j to the front
costs i+j−2 swaps, so the group sums to Aᵢⱼ Cᵢⱼ. Summing over j gives Laplace expansion.
Entry (i,k) of A adj(A) is ∑ⱼ Aᵢⱼ Cₖⱼ. For i=k this is det A. Otherwise it expands the
determinant with row k replaced by row i, because deleting k erases the replacement. That
determinant vanishes. The column argument gives the reverse identity. Thus for det A ≠ 0 the
inverse is adj(A)/det A. Expanding a determinant with column j replaced by b gives Cramer’s
formula for solution coordinate j after dividing by det A. For rectangular A of size r by n
and B of size n by r, the same expansion as in Chapter 22 groups injections by their ordered
image set S. Its r! orderings contribute det(A\[:,S\]) det(B\[S,:\]). Summing over r-element
S gives Cauchy–Binet.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem adjugateIdentity (A : Matrix n n K) : A * A.adjugate = A.det • 1 := by
  exact Matrix.mul_adjugate A

end

/-!
Scope. The adjugate identity remains valid when the determinant vanishes. Division would
then fail. The adjugate transposes the cofactor matrix. Check the positions of the two
off-diagonal entries in a 2×2 example.

### Problems
-/

/-!
Exercise. Can a singular 2×2 matrix have a nonzero adjugate?

Hint. The adjugate transposes the cofactor matrix. Check the positions of the two
off-diagonal entries in a 2×2 example.

Solution. Yes. For diag(1,0) the adjugate is diag(0,1). Their product is zero as required.
-/

theorem s23Singular :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
    A.det = 0 ∧ A.adjugate = !![0,0;0,1] ∧ A.adjugate ≠ 0 := by
  dsimp only
  rw [Matrix.adjugate_fin_two_of]
  refine ⟨by norm_num [Matrix.det_fin_two], by simp, ?_⟩
  intro h
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
  norm_num at e

/-!
Exercise. Find the top right entry of the product of a two by two matrix and its adjugate.

Hint. The adjugate has second column (−b,a).

Solution. The dot product with row (a,b) is −ab+ba = 0. For diag(1,0) the full adjugate is
diag(0,1), even though no inverse exists.
-/

theorem s23OffDiagonal (a b : ℝ) : a * (-b) + b * a = 0 := by
  ring

/-!
Exercise. Derive the numerator for x in ax+by=u, cx+dy=v.

Hint. Multiply the first equality by d and the second by b.

Solution. Subtracting eliminates y and leaves (ad−bc)x = du−bv. The identity still holds
when ad−bc vanishes.
-/

theorem s23Cramer (a b c d x y u v : ℝ)
    (h : a*x+b*y=u) (k : c*x+d*y=v) :
    (a*d-b*c)*x = d*u-b*v := by
  rw [← h, ← k]
  ring

/-!
Exercise. Establish the adjugate identity with the adjugate on the left over a field.

Hint. Expand along columns.

Solution. Entry (i,j) sums Cₖᵢ Aₖⱼ over k. This either expands the determinant along column
i or replaces that column by a duplicate of column j. The two outcomes are det A and zero
respectively.
-/

theorem s23LeftIdentity {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) : A.adjugate * A = A.det • 1 := by
  exact Matrix.adjugate_mul A

/-!
## 24. Trace and cyclic symmetry

[Read chapter 24](books/LinearAlgebra.pdf#page=100)

Prerequisites. 7 · Products and transposes • 14 · Bases and coordinate maps.

Trace adds the diagonal entries of a square matrix. The trace pairing of compatible
rectangular arrays is (A,B) ↦ tr(AB). It detects every entry of A because pairing with the
matrix unit Eⱼᵢ, whose only 1 sits at (j,i), returns Aᵢⱼ. A commutator is AB−BA for equal
square sizes. A projection P satisfies P²=P, hence every x splits as Px+(x−Px) in its image
and kernel. Their intersection is zero because P fixes its image.

Example. With column A = (1,2)ᵀ and row B = (3,4), AB has diagonal 3,8. The 1×1 product BA
equals 11.
-/

theorem s24Example :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1;2]
    let B : Matrix (Fin 1) (Fin 2) ℝ := !![3,4]
    (A*B).trace = 11 ∧ (B*A).trace = 11 := by
  dsimp only
  rw [Matrix.trace_mul_comm]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-!
Theorem. For A of size m×n and B of size n×m over K, tr(AB) = tr(BA).

Proof. Write A as m by n and B as n by m. Then tr(AB) = ∑ᵢ ∑ⱼ Aᵢⱼ Bⱼᵢ with i running to m
and j to n. The sums are finite, so each ordered pair is counted once in either order.
Commute scalar factors to obtain ∑ⱼ ∑ᵢ Bⱼᵢ Aᵢⱼ = tr(BA). Hence tr(P⁻¹AP) = tr(PP⁻¹A) = tr A
for invertible P. Choosing a basis of the image followed by one of the kernel shows that the
trace of a projection is its rank interpreted in K. Cyclicity does not permit arbitrary
swaps. In size two take A=E₁₁, B=E₁₂ and C=E₂₁. Then ABC=E₁₁ while ACB=0.
-/

section
variable {K : Type} [Field K]
variable {m n : Type} [Fintype m] [Fintype n]

theorem cyclicTrace (A : Matrix m n K) (B : Matrix n m K) :
    (A*B).trace = (B*A).trace := by
  exact Matrix.trace_mul_comm A B

end

/-!
Scope. The two traces can have different matrix sizes. Both index sets must be finite. Trace
permits cyclic rotation of factors. Exchanging only two of three factors needs separate
justification.

### Problems
-/

/-!
Exercise. Can real 3×3 matrices satisfy AB − BA = I?

Hint. Trace permits cyclic rotation of factors. Exchanging only two of three factors needs
separate justification.

Solution. No. Linearity and cyclicity give trace 0 on the left. The right side has trace 3.
-/

theorem s24NoCommutator (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    A*B - B*A ≠ 1 := by
  intro h
  have e := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self,
    Matrix.trace_one] at e
  norm_num at e

/-!
Exercise. Find the trace of the diagonal matrix with entries dᵢ.

Hint. Inspect its diagonal.

Solution. Its ith diagonal entry is dᵢ. Summing yields ∑ᵢ dᵢ.
-/

theorem s24Diagonal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) : (Matrix.diagonal d).trace = ∑ i, d i := by
  exact Matrix.trace_diagonal d

/-!
Exercise. Show that tr(ABC)=tr(CAB) for real arrays of sizes m by n, n by p and p by m.

Hint. Treat AB as one factor.

Solution. Moving C to the front by rectangular cyclicity gives tr(C(AB)). Associativity
finishes the rotation.
-/

theorem s24Rotate {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p m ℝ) :
    (A*B*C).trace = (C*A*B).trace := by
  exact Matrix.trace_mul_cycle A B C

/-!
Exercise. Prove tr(QAP)=tr A for square real matrices with PQ=I.

Hint. Rotate P to the front.

Solution. The rotated product is (PQ)A = A. No calculation of Q is required.
-/

theorem s24Invariance {n : Type} [Fintype n] [DecidableEq n]
    (A P Q : Matrix n n ℝ) (h : P*Q = 1) :
    (Q*A*P).trace = A.trace := by
  rw [Matrix.trace_mul_cycle Q A P, h, one_mul]

/-!
### Workshop 63 · Trace and cyclic products

For rectangular A and B the products AB and BA can even have different sizes. Nevertheless a
particular scalar can be calculated from either one. What is being counted twice?

Definition. The trace of a square matrix is the sum of its diagonal entries. It is linear in
the matrix. A cyclic permutation of factors moves the last factor to the front without
reversing the order of the others.

The terms correspond to an outward step from one index set to the other and a return step.
Changing where the round trip starts just exchanges the two indices. Both index sets must be
finite for the elementary argument here.

Reading note. Cyclic invariance does not license an arbitrary permutation. Swapping two
adjacent factors inside a product of three can change the trace.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Find the trace of the diagonal matrix associated to a family d.

Proof. At each index i the diagonal entry is d(i) by construction. The trace is the sum over
exactly those positions, giving the sum of the family.
-/

theorem traceDiagonalData (d : n → K) : (diagonal d).trace = ∑ i, d i := by
  exact Matrix.trace_diagonal d

/-!
Theorem. For rectangular matrices A and B of mutually reversed sizes, the traces of AB and
BA are equal.

Proof. Expand the ith diagonal entry of AB as the sum over j of AᵢⱼBⱼᵢ. Interchange the two
finite summations and reverse each scalar product. Now the inner sum is the jth diagonal
entry of BA.
-/

theorem traceRectangularPair {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) :
    (A*B).trace = (B*A).trace := by
  exact Matrix.trace_mul_comm A B

/-!
Example. Compute the trace of the real matrix with rows (−3,17) and (5,8).

Proof. Only −3 and 8 lie on the main diagonal. Adding them gives 5. The other entries do not
affect this computation.
-/

theorem traceTwoExample : (!![(-3:ℝ),17;5,8]).trace = 5 := by
  rw [Matrix.trace_fin_two]
  norm_num

/-!
Exercise. For A of size m by n, B of size n by p and C of size p by m, show tr(ABC) =
tr(CAB).

Hint. Group the first two factors in a triple. For the outer product write out its diagonal
before summing.

Solution. View AB as one matrix and C as the other. The rectangular identity gives tr((AB)C)
= tr(C(AB)). Associativity rewrites the right product as (CA)B.
-/

theorem traceThreeFactors {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K)
    (C : Matrix p m K) : (A*B*C).trace = (C*A*B).trace := by
  exact Matrix.trace_mul_cycle A B C

/-!
Exercise. Prove that the trace of the column a times the row b is their coordinate dot
product, without conjugation.

Hint. Group the first two factors in a triple. For the outer product write out its diagonal
before summing.

Solution. The entry in row i and column j is a(i)b(j). Restricting to the diagonal gives the
sum of a(i)b(i), which is the bilinear coordinate product over the field.
-/

theorem traceOuterPair {n : Type} [Fintype n]
    (a b : n → K) :
    (replicateCol Unit a * replicateRow Unit b).trace = a ⬝ᵥ b := by
  exact Matrix.trace_replicateCol_mul_replicateRow a b

end

/-!
Reading note. The types Matrix m n K and Matrix n m K describe possibly different finite
index sets. Trace needs a square matrix, but no equality of those two sets is required.
-/

/-!
### Workshop 64 · Trace as an operator invariant

If the diagonal changes when the basis changes, why can its sum describe an operator
intrinsically? An invariant also supplies a fast obstruction to an operator equation.

Definition. The trace of an endomorphism in finite dimension is the trace of any
representing matrix with the same basis on input and output. A commutator is the difference
ST−TS.

For a complex matrix one can instead compute trace from its eigenvalues with algebraic
multiplicity. Triangularization makes this transparent. All diagonal entries of the
triangular model are roots and the product formula for its characteristic polynomial counts
them correctly.

Reading note. The dimension in the formula tr I = dim V is interpreted in the scalar field.
A positive dimension can become zero in positive characteristic.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a finite basis b, tr T equals the trace of the matrix of T in b.

Proof. Take any basis used to define trace. The matrix in b is conjugate to the original
matrix by a change-of-coordinates matrix. Cyclically move one change-of-coordinates factor
next to its inverse and cancel the two.
-/

theorem operatorMatrixTrace (b : Basis n K V) (T : End K V) :
    LinearMap.trace K V T = (LinearMap.toMatrix b b T).trace := by
  exact LinearMap.trace_eq_matrix_trace K b T

/-!
Theorem. On a finite-dimensional space, conjugating T by an invertible endomorphism S leaves
its trace unchanged.

Proof. Write all maps in one basis. Cyclic invariance sends tr(STS⁻¹) to tr(S⁻¹ST). The
first two factors cancel, giving tr T. The change-of-basis formula converts both matrix
traces back to operator traces.
-/

theorem operatorTraceConjugation [FiniteDimensional K V] (T : End K V) (S : (End K V)ˣ) :
    LinearMap.trace K V (↑S * T * ↑S⁻¹) = LinearMap.trace K V T := by
  exact LinearMap.trace_conj K T S

/-!
Example. Compute the trace of the identity on a finite-dimensional vector space.

Proof. In a basis there is a one in every diagonal position and no other nonzero entry.
Adding one as many times as there are basis vectors gives the dimension viewed in K.
-/

theorem identityTraceValue [FiniteDimensional K V] :
    LinearMap.trace K V 1 = (finrank K V : K) := by
  exact LinearMap.trace_one K V

/-!
Exercise. For endomorphisms S,T on a finite-dimensional space, prove tr(ST−TS) = 0.

Hint. Use linearity and cyclic invariance for the commutator. For the spectral expression,
count repeated diagonal roots separately.

Solution. Linearity makes this trace the difference of the traces of the two products.
Cyclic invariance says those two numbers coincide, so their difference vanishes.
-/

theorem commutatorTraceZero [FiniteDimensional K V] (S T : End K V) :
    LinearMap.trace K V (S*T-T*S) = 0 := by
  rw [map_sub, LinearMap.trace_mul_comm K S T, sub_self]

/-!
Exercise. Over an algebraically closed field, show that the trace of a square matrix equals
the sum of its characteristic roots with multiplicity.

Hint. Use linearity and cyclic invariance for the commutator. For the spectral expression,
count repeated diagonal roots separately.

Solution. Choose an upper triangular representative over the field. Its diagonal entries sum
to the original trace by conjugation invariance. The characteristic polynomial factors into
the linear terms determined by those entries, which therefore comprise exactly the required
multiset.
-/

theorem traceRootList [IsAlgClosed K] (A : Matrix n n K) :
    A.trace = A.charpoly.roots.sum := by
  exact Matrix.trace_eq_sum_roots_charpoly A

end

/-!
Reading note. The superscript ˣ denotes a unit of the operator algebra. Lean packages the
operator, its inverse and both inverse equations, so the proof needs no separate
invertibility assumption.
-/

/-!
## 25. Eigenvectors and invariant lines

[Read chapter 25](books/LinearAlgebra.pdf#page=105)

Prerequisites. 16 · Linear maps and fibers • 17 · Rank and nullity.

For a linear map T from V to itself, a subspace W is invariant when T(W) lies in W. Then T
restricts to W and acts on V/W by sending the coset of x to that of Tx. Representatives
differing by w in W give images differing by Tw in W, so the latter rule is well defined. A
nonzero v satisfying Tv=av is an eigenvector with eigenvalue a. We exclude zero because
T0=a0 for every a. The eigenspace ker(T−aI) includes zero. The spectrum in finite dimensions
consists of the a for which this kernel is nonzero.

Example. The swap operator fixes (1,1) and negates (1,−1). These span its two real
eigenlines.
-/

theorem s25Example (x y : ℝ) :
    ((y,x) = (x,y) ↔ x=y) ∧ ((y,x) = (-x,-y) ↔ x = -y) := by
  simp only [Prod.mk.injEq]
  constructor <;> constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.symm,h⟩
  · exact fun h => h.2
  · intro h
    exact ⟨by linarith,h⟩

/-!
Theorem. If v is an eigenvector of T with eigenvalue a, then T(cv) = a(cv) for every c in K.

Proof. On the line spanned by v every vector is cv. Linearity gives
T(cv)=cT(v)=c(av)=(ca)v=(ac)v=a(cv), since scalars commute. The equation holds even for c=0.
Conversely an invariant line sends a nonzero generator to some multiple of itself, giving an
eigenvector. The field matters. The quarter-turn R(x,y)=(−y,x) squares to −I. A real
eigenvector would give a²=−1, impossible. Over the complex numbers R(1,−i)=(i,1)=i(1,−i),
and conjugating gives eigenvalue −i.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem eigenLine (T : V →ₗ[K] V) (a c : K) (v : V)
    (h : Module.End.HasEigenvector T a v) :
    T (c • v) = a • (c • v) := by
  rw [map_smul, h.apply_eq_smul, smul_comm c a]

end

/-!
Scope. The original eigenvector is nonzero. Its scalar multiple satisfies the equation even
at scalar zero. The zero vector satisfies every homogeneous eigenvalue equation. It cannot
witness an eigenvalue.

### Problems
-/

/-!
Exercise. Does a quarter-turn of the real plane have an eigenvector?

Hint. The zero vector satisfies every homogeneous eigenvalue equation. It cannot witness an
eigenvalue.

Solution. Its square is −I. A real eigenvalue would satisfy a² = −1, which has no real
solution.
-/

theorem s25Rotation (x y a : ℝ) (h : -y = a*x) (k : x = a*y) :
    x = 0 ∧ y = 0 := by
  have z : (a^2 + 1)*y = 0 := by rw [k] at h; linarith
  have hy := (mul_eq_zero.mp z).resolve_left (by positivity)
  exact ⟨by rw [k, hy, mul_zero], hy⟩

/-!
Exercise. Solve the fixed-vector equation for a coordinate swap over the reals.

Hint. Compare first components.

Solution. The first components require y=x. Conversely x=y makes both components agree.
-/

theorem s25Fixed (x y : ℝ) : (y,x) = (x,y) ↔ x = y := by
  simp only [Prod.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨h.symm,h⟩⟩

/-!
Exercise. Prove the sum of two solutions of Tv=av satisfies the same equation.

Hint. Distribute both operations.

Solution. Linearity gives T(u+v)=Tu+Tv=au+av=a(u+v), even when the sum vanishes.
-/

theorem s25Closure {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (a : K) (u v : V)
    (h : T u = a • u) (k : T v = a • v) :
    T (u+v) = a • (u+v) := by
  rw [map_add, h, k, smul_add]

/-!
Exercise. Show that a nonzero vector cannot have two distinct eigenvalues.

Hint. Subtract the two scalar multiples.

Solution. The two multiples equal Tv, so (a−b)v=0. Over a field v ≠ 0 forces a−b=0.
-/

theorem s25Unique {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (a b : K) (v : V) (hv : v ≠ 0)
    (h : T v = a • v) (k : T v = b • v) : a = b := by
  have z : (a-b) • v = 0 := by rw [sub_smul, ← h, ← k, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right hv)

/-!
### Workshop 25 · Degree and evaluation

Why does multiplying two polynomials add their degrees, while the degree of a sum can drop
sharply? The answer lies in the highest surviving coefficient.

Definition. A polynomial is a finite sequence of coefficients, extended by zeros. Write
\[Xᵏ\]p for the coefficient of Xᵏ. Its degree is the largest index with nonzero coefficient,
with degree −∞ for zero. The natural degree sets this exceptional value to 0. Evaluation
substitutes a scalar for the indeterminate X.

Write m and n for the two degrees. For a product term to reach exponent m+n, its exponents i
and j must satisfy i ≤ m, j ≤ n and i+j = m+n. Only i = m and j = n work.

Reading note. The polynomial X^p−X over the field with p elements vanishes at every element.
Over finite fields, function values alone need not identify the coefficients.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. At each scalar a, evaluation carries a product of polynomials to the product of their
evaluations.

Proof. Expand p(a)q(a) as a double sum. Group terms with equal total exponent. The
coefficient of each power of a is the convolution defining the corresponding coefficient of
pq.
-/

theorem polyEvaluateProduct (p q : Polynomial K) (a : K) :
    (p*q).eval a = p.eval a * q.eval a := by
  exact Polynomial.eval_mul

/-!
Theorem. The natural degree of the product of two nonzero polynomials over a field equals
the sum of their degrees.

Proof. Above the sum of the degrees every convolution term has a zero factor. At the sum
itself only the product of the leading coefficients survives. This product is nonzero
because the coefficients belong to a field.
-/

theorem polyHighestTerm (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).natDegree = p.natDegree + q.natDegree := by
  exact Polynomial.natDegree_mul hp hq

/-!
Example. Evaluate (X²+X)−X² at an arbitrary scalar a. What remains of the quadratic terms?

Proof. Substitution gives a²+a−a². The two copies of a² cancel, leaving a. Even sums of
high-degree polynomials can represent a simple function.
-/

theorem polyCancelTop (a : K) :
    ((Polynomial.X^2 + Polynomial.X - Polynomial.X^2) :
      Polynomial K).eval a = a := by
  simp

/-!
Exercise. Bound the natural degree of p+q by the larger of the two natural degrees.

Hint. For the sum inspect high coefficients. For the power start from the constant
polynomial 1 and multiply repeatedly.

Solution. Beyond the larger degree both coefficient lists are zero. Adding their entries at
those indices therefore gives zero as well. If the entire sum cancels its natural degree is
zero.
-/

theorem polyAdditionBound (p q : Polynomial K) :
    (p+q).natDegree ≤ max p.natDegree q.natDegree := by
  exact Polynomial.natDegree_add_le p q

/-!
Exercise. For every polynomial p and natural number k, compute the natural degree of p^k.

Hint. For the sum inspect high coefficients. For the power start from the constant
polynomial 1 and multiply repeatedly.

Solution. The answer is k times the natural degree of p. For nonzero p apply the product
rule k times starting from 1. For zero p the zeroth power is 1 and every positive power is
zero. Both cases give natural degree zero as required.
-/

theorem polyPowerDegree (p : Polynomial K) (k : ℕ) :
    (p^k).natDegree = k * p.natDegree := by
  exact Polynomial.natDegree_pow p k

end

/-!
Reading note. The natural number natDegree takes value zero on the zero polynomial. The
extended value degree distinguishes zero from nonzero constants. The product theorem uses
explicit nonvanishing assumptions.
-/

/-!
### Workshop 26 · Division with remainder

An arbitrary polynomial can have thousands of coefficients. Dividing by a low-degree
polynomial gives a short remainder that still retains useful information about evaluations
at roots.

Definition. Given polynomials p and q with q nonzero, a quotient s and remainder r satisfy p
= qs+r and deg r < deg q. A monic divisor has leading coefficient 1.

Suppose the current dividend has leading term aX^m and the divisor begins with bX^n, where m
≥ n. Subtract (a/b)X^(m−n) times the divisor. Record the multiplier in the quotient and
return to the smaller dividend.

Reading note. For a constant nonzero divisor the remainder must be zero. The convention deg
0 = −∞ makes the required strict inequality valid even then.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Dividing a polynomial p by a nonzero polynomial q gives a remainder of degree
strictly below that of q.

Proof. Cancel successive leading terms whenever the current degree is at least the degree of
q. Each cancellation strictly lowers the degree, so the procedure terminates at zero or at a
polynomial of smaller degree than q.
-/

theorem polyDivisionMeasure (p q : Polynomial K) (h : q ≠ 0) :
    (p % q).degree < q.degree := by
  exact Polynomial.degree_mod_lt p h

/-!
Theorem. For p and nonzero q over a field, there exist s and r with p = qs+r and deg r < deg
q.

Proof. Start with s = 0 and r = p. Each time a multiple tq is removed from r, add t to s.
The sum qs+r is unchanged, and the lemma supplies the final degree bound.
-/

theorem polyDivisionPair (p q : Polynomial K) (h : q ≠ 0) :
    ∃ s r : Polynomial K, p = q*s+r ∧ r.degree < q.degree := by
  exact ⟨p/q, p%q, (EuclideanDomain.div_add_mod p q).symm,
    polyDivisionMeasure p q h⟩

/-!
Example. Verify the division identity X³+1 = (X−1)(X²+X+1)+2 over any field.

Proof. The leading cancellation leaves X²+1. Subtract X(X−1) to obtain X+1, then subtract
X−1 to leave 2. In characteristic two this last constant vanishes.
-/

theorem polyDivideCubic : (Polynomial.X : Polynomial K)^3+1 =
    (Polynomial.X-1)*(Polynomial.X^2+Polynomial.X+1)+2 := by
  ring

/-!
Exercise. If q is monic and p = r+qs with deg r < deg q, prove the computed monic quotient
and remainder equal s and r.

Hint. For uniqueness compare the difference of the remainders with a multiple of q. For the
linear divisor substitute a.

Solution. Subtract the proposed decomposition from the computed one. A nonzero quotient
difference would make its product with q have degree at least deg q. The remainder
difference has smaller degree. Thus both differences vanish.
-/

theorem polyUniqueMonic (p q s r : Polynomial K) (hm : q.Monic)
    (h : r+q*s = p) (hr : r.degree < q.degree) :
    p.divByMonic q = s ∧ p.modByMonic q = r := by
  exact Polynomial.div_modByMonic_unique s r hm ⟨h, hr⟩

/-!
Exercise. Find the remainder on dividing p by the monic polynomial X−a.

Hint. For uniqueness compare the difference of the remainders with a multiple of q. For the
linear divisor substitute a.

Solution. The remainder has degree below one, so it is constant, possibly zero. Substitution
of a kills the divisor and shows that this constant must be p(a).
-/

theorem polyRemainderAtPoint (p : Polynomial K) (a : K) :
    p.modByMonic (Polynomial.X - Polynomial.C a) =
      Polynomial.C (p.eval a) := by
  exact Polynomial.modByMonic_X_sub_C_eq_C_eval p a

end

/-!
Reading note. The operations / and % use field division on polynomials. The related
functions divByMonic and modByMonic also work when coefficients form a ring and the divisor
is monic.
-/

/-!
### Workshop 27 · Roots and multiplicities

When do sample values determine an entire polynomial? A bound on the number of roots
explains why sufficiently many exact measurements certify a polynomial identity.

Definition. A root a satisfies p(a) = 0. For nonzero p its multiplicity is the largest
exponent k for which (X−a)^k divides p. Counting with multiplicity repeats a root k times.

Removing one factor X−a lowers the degree by one. It leaves all factors X−b for b different
from a untouched because these linear factors are relatively prime. Thus the available
degree pays for every occurrence of every root.

Reading note. The zero polynomial vanishes everywhere. Exclude it from any argument that
turns a degree bound into a bound on the number of solutions.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a scalar a, the factor X−a divides p exactly when a is a root of p.

Proof. Division by X−a gives constant remainder p(a). A zero remainder gives divisibility
directly. Conversely if p is a multiple of X−a, substitution of a gives zero.
-/

theorem polyLinearFactor (p : Polynomial K) (a : K) :
    Polynomial.X - Polynomial.C a ∣ p ↔ p.IsRoot a := by
  exact Polynomial.dvd_iff_isRoot

/-!
Theorem. A nonzero polynomial over a field has at most its degree many roots counted with
multiplicity.

Proof. Extract one linear factor per root occurrence. Factors belonging to different roots
are coprime, so the full product divides p. This product has degree equal to the number
extracted, and a divisor of a nonzero polynomial cannot have larger degree.
-/

theorem polyRootBudget (p : Polynomial K) (hp : p ≠ 0) :
    (p.roots.card : WithBot ℕ) ≤ p.degree := by
  exact Polynomial.card_roots hp

/-!
Example. Over any field, determine all roots of (X−a)(X−b), allowing a = b.

Proof. Evaluating at x gives (x−a)(x−b). A field has no zero divisors, so at least one
difference must vanish. Conversely either equality makes the product zero.
-/

theorem polyRootTwoFactors (x a b : K) :
    ((Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C b)).IsRoot x
      ↔ x = a ∨ x = b := by
  simp [Polynomial.IsRoot.def, sub_eq_zero]

/-!
Exercise. If pq is nonzero, show that the multiplicity at a in pq is the sum of the
multiplicities in p and q.

Hint. For the first problem count removable linear factors in both terms. For the second,
study the roots of the difference.

Solution. Remove all powers of X−a from each polynomial. The remaining factors take nonzero
values at a, so their product does too. Therefore precisely the sum of the removed exponents
can be extracted from pq.
-/

theorem polyOccurrenceSum (p q : Polynomial K) (a : K) (h : p*q ≠ 0) :
    (p*q).rootMultiplicity a =
      p.rootMultiplicity a + q.rootMultiplicity a := by
  exact Polynomial.rootMultiplicity_mul h

/-!
Exercise. Prove that two polynomials agreeing at infinitely many scalars are identical.

Hint. For the first problem count removable linear factors in both terms. For the second,
study the roots of the difference.

Solution. Their difference has every point of agreement as a root. If nonzero it would have
only finitely many roots by the degree bound. Hence the difference vanishes as a polynomial.
-/

theorem polyInfiniteAgreement
    (p q : Polynomial K) (h : {x | p.eval x = q.eval x}.Infinite) :
    p = q := by
  exact Polynomial.eq_of_infinite_eval_eq p q h

end

/-!
Reading note. The type Multiset stores repetitions. The multiset p.roots contains a copy for
each occurrence of each root of nonzero p, and its card counts all copies.
-/

/-!
### Workshop 28 · Factorization over the complex numbers

What changes when the coefficient field grows from the reals to the complex numbers? A
quadratic with no real roots can split into linear factors.

Definition. A polynomial splits over a field if it is zero or is a constant times a product
of linear factors in that field. The fundamental theorem of algebra supplies a complex root
for every nonconstant complex polynomial.

The analytic input in the lemma is Liouville’s theorem from complex analysis. In Lean the
root existence theorem is already part of Mathlib. Once a single root is known, the rest of
the factorization follows by division and induction on degree.

Reading note. A factorization formula needs the leading coefficient unless the polynomial is
monic. A nonzero constant has an empty list of roots and an empty product of value one.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every complex polynomial of positive degree has at least one complex root.

Proof. Its modulus tends to infinity at infinity, so it attains a minimum. A nonzero minimum
would make the reciprocal a bounded entire function. Liouville’s theorem would make the
reciprocal constant, contradicting positive degree.
-/

theorem polyComplexRoot (p : Polynomial ℂ) (h : 0 < p.degree) :
    ∃ z, p.IsRoot z := by
  exact Complex.exists_root h

/-!
Theorem. Every complex polynomial equals its leading coefficient times the product of its
monic linear root factors, with repetitions.

Proof. For positive degree find one root, divide out its monic linear factor and apply
induction to the quotient. The leading coefficient stays fixed. A constant is its own
leading coefficient and the empty product is one, also covering zero by convention.
-/

theorem polyComplexSplitting (p : Polynomial ℂ) :
    p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  exact (IsAlgClosed.splits p).eq_prod_roots

/-!
Example. Multiply the complex conjugate root factors X−(u+iv) and X−(u−iv) at an arbitrary
complex input z, with u,v real.

Proof. Regroup the two factors as (z−u)−iv and (z−u)+iv. The difference of squares gives
(z−u)²−i²v², which equals (z−u)²+v² and has real coefficients.
-/

theorem polyPairConjugates (z : ℂ) (u v : ℝ) :
    (z-(u+Complex.I*v))*(z-(u-Complex.I*v)) = (z-u)^2+v^2 := by
  linear_combination -(v:ℂ)^2 * Complex.I_sq

/-!
Exercise. Show that the size of the complex root multiset, taken empty for zero, equals the
natural degree.

Hint. Count the degrees of the extracted factors in the first problem. In the second use the
nonnegativity of real squares.

Solution. For nonzero p take degrees in the factorization. The leading constant contributes
zero and each linear factor contributes one. The zero polynomial has natural degree zero and
an empty root multiset by convention.
-/

theorem polyComplexCount (p : Polynomial ℂ) : p.roots.card = p.natDegree := by
  exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

/-!
Exercise. Show that the polynomial X²+1 has no real root.

Hint. Count the degrees of the extracted factors in the first problem. In the second use the
nonnegativity of real squares.

Solution. At any real input x its square is nonnegative. Adding one makes the value at least
one, which excludes zero. The preceding example with u = 0 and v = 1 gives its complex
factorization.
-/

theorem polyRealObstruction
    (x : ℝ) : ¬ ((Polynomial.X^2+1 : Polynomial ℝ).IsRoot x) := by
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  exact ne_of_gt (by positivity)

end

/-!
Reading note. The library result Complex.exists\_root handles the analytic existence step.
IsAlgClosed.splits packages the repeated algebraic extraction of factors over an
algebraically closed field.
-/

/-!
### Workshop 29 · Invariant directions and eigenvectors

An operator may mix most directions while acting by pure scaling on a few special lines. Can
several such directions hide a linear dependence?

Definition. A subspace U is invariant under T if T sends U into U. A nonzero v satisfying Tv
= λv is an eigenvector with eigenvalue λ. The entire solution space of this equation is the
eigenspace E(λ,T).

Applying T−λⱼI to a relation removes its jth term. Every surviving coefficient is multiplied
by λᵢ−λⱼ. Distinctness ensures these multipliers are nonzero, so this operation shortens a
nontrivial relation involving at least two vectors.

Reading note. Zero belongs to every eigenspace. The eigenvector definition excludes it,
since otherwise every scalar would qualify as an eigenvalue of every operator.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The vectors of the eigenspace for λ are exactly the solutions of Tv = λv.

Proof. The eigenspace is defined by the kernel of T−λI. Expanding (T−λI)v gives Tv−λv, and
this difference is zero precisely when the two vectors agree.
-/

theorem eigMembership (T : End K V) (a : K) (v : V) :
    v ∈ T.eigenspace a ↔ T v = a • v := by
  exact Module.End.mem_eigenspace_iff

/-!
Theorem. Any family of eigenvectors of T indexed by pairwise distinct eigenvalues is
linearly independent.

Proof. If a finite nontrivial relation exists, choose one with the fewest nonzero
coefficients. It has at least two terms because eigenvectors are nonzero. Apply T−λI for one
participating eigenvalue. This produces a shorter nontrivial relation, a contradiction.
-/

theorem eigIndependent {ι : Type} (T : End K V) (a : ι → K)
    (ha : Function.Injective a) (v : ι → V)
    (hv : ∀ i, T.HasEigenvector (a i) (v i)) :
    LinearIndependent K v := by
  exact T.eigenvectors_linearIndependent' a ha v hv

/-!
Example. For the real shear (x,y) ↦ (x+3y,y), determine the entire eigenspace for eigenvalue
1.

Proof. The equation in the second coordinate holds automatically. In the first coordinate
subtract x from both sides to obtain 3y = 0. Thus the solution is exactly the horizontal
axis, including its zero vector.
-/

theorem eigShearDirection (x y : ℝ) : (x+3*y,y) = (x,y) ↔ y = 0 := by
  simp only [Prod.mk.injEq, and_true]
  constructor <;> intro h <;> linarith

/-!
Exercise. Show that the zero eigenspace of T equals its kernel, even when zero is not an
eigenvalue.

Hint. For the first exercise rewrite the equation for membership in a kernel. For the
second, track scalar factors through iteration.

Solution. The equation for membership becomes Tv = 0v = 0, precisely the kernel condition.
If T is injective both subspaces consist solely of zero.
-/

theorem eigZeroKernel (T : End K V) : T.eigenspace 0 = LinearMap.ker T := by
  exact T.eigenspace_zero

/-!
Exercise. Given an eigenvector v for a, prove T^k v = a^k v for all natural numbers k.

Hint. For the first exercise rewrite the equation for membership in a kernel. For the
second, track scalar factors through iteration.

Solution. The zeroth power acts as the identity. If the formula holds at k, applying T gives
T(a^k v) = a^k Tv = a^k av, the formula at k+1.
-/

theorem eigPowerAction (T : End K V) (a : K) (v : V)
    (hv : T.HasEigenvector a v) (k : ℕ) :
    (T^k) v = a^k • v := by
  exact hv.pow_apply k

end

/-!
Reading note. The predicate HasEigenvector combines membership in an eigenspace with
nonvanishing. The primed version of eigenvectors\_linearIndependent accepts any indexing
type and an injective list of eigenvalues.
-/

/-!
## 26. Similarity and characteristic roots

[Read chapter 26](books/LinearAlgebra.pdf#page=114)

Prerequisites. 14 · Bases and coordinate maps • 22 · Volume and invertibility • 25 ·
Eigenvectors and invariant lines.

A change of basis replaces A by P⁻¹AP, called a conjugate or similar matrix. Its
characteristic polynomial is χ(t)=det(tI−A). At a scalar a this vanishes exactly when aI−A
is singular, equivalently when a is an eigenvalue. Its algebraic multiplicity counts factors
t−a in χ. Its geometric multiplicity is the dimension of ker(A−aI). A splitting field
contains all the roots and is generated over K by them. Changing basis preserves rank, trace
and eigenspace dimensions because P gives a bijection of the corresponding vectors and
Chapter 24 handles trace.

Example. Swapping the two basis vectors sends diag(2,5) to diag(5,2). Both polynomials are
(t−2)(t−5).
-/

theorem s26Example (t : ℝ) :
    (!![t-2,0;0,t-5] : Matrix (Fin 2) (Fin 2) ℝ).det = (t-2)*(t-5) ∧
    (!![t-5,0;0,t-2] : Matrix (Fin 2) (Fin 2) ℝ).det = (t-2)*(t-5) := by
  simp [Matrix.det_fin_two, mul_comm]

/-!
Theorem. For square A,P,Q over K with PQ = I, QAP and A have the same characteristic
polynomial.

Proof. First, for square P,Q of equal size, PQ=I makes P surjective. Rank–nullity makes it
injective as well. Since P(QP−I)=0, every column of QP−I is zero. Thus Q=P⁻¹. For square X,Y
of size n work over the polynomial ring in z. Start with the block rows (I,X) and (zY,I).
Subtract zY times the first block row from the second. The resulting block triangular
determinant is det(I−zYX). Starting again and subtracting X times the second row from the
first gives det(I−zXY). These additions preserve determinant by ordinary row replacement.
The determinant of a block triangular matrix is the product of diagonal block determinants
because every surviving permutation must preserve the two blocks. Put z=1/t in the rational
function field and multiply both sides by tⁿ to get χ\_\{XY\}=χ\_\{YX\} as polynomials, even
over finite fields. Now use X=QA and Y=P. Then XY=QAP and YX=PQA=A.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem similarCharpoly (A P Q : Matrix n n K) (h : P*Q = 1) :
    (Q*A*P).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h, one_mul]

end

/-!
Scope. Cyclic invariance of the characteristic polynomial and the one-sided inverse equation
suffice for square matrices. Equal characteristic polynomials leave Jordan block sizes
undetermined. Compare kernels of powers of shifted matrices.

### Problems
-/

/-!
Exercise. Does the characteristic polynomial determine the similarity class?

Hint. Equal characteristic polynomials leave Jordan block sizes undetermined. Compare
kernels of powers of shifted matrices.

Solution. The 2×2 zero matrix and the matrix with sole nonzero entry 1 above the diagonal
both have polynomial t². Their ranks differ, ruling out similarity.
-/

theorem s26Counterexample :
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
    N.charpoly = (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly ∧
    ∀ P Q : Matrix (Fin 2) (Fin 2) ℝ, Q*0*P ≠ N := by
  dsimp only
  constructor
  · rw [Matrix.charpoly_fin_two, Matrix.charpoly_zero]
    simp [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · intro P Q h
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp at e

/-!
Exercise. Check that exchanging the entries 2 and 5 in a diagonal matrix leaves its
characteristic expression unchanged.

Hint. View the two linear factors as scalars.

Solution. Commutativity gives (t−2)(t−5)=(t−5)(t−2) for every t.
-/

theorem s26Swap (t : ℝ) : (t-2)*(t-5) = (t-5)*(t-2) := by
  ring

/-!
Exercise. Prove that a right inverse of a square matrix over a field is also a left inverse.

Hint. Show the matrix has zero kernel.

Solution. PQ=I implies P maps onto the entire space. Its nullity is zero by equal
dimensions. Apply this to P(QP−I)=0 to deduce QP=I.
-/

theorem s26Reverse {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (P Q : Matrix n n K) (h : P*Q = 1) : Q*P = 1 := by
  exact mul_eq_one_comm.mp h

/-!
Exercise. Prove that XY and YX have equal characteristic polynomials for square matrices
over K, even for singular factors.

Hint. Use the two row reductions in the proof.

Solution. The two eliminations give det(I−zXY)=det(I−zYX). Reversing the coefficients with
the common size n gives det(tI−XY)=det(tI−YX). Neither X nor Y was inverted.
-/

theorem s26Products {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (X Y : Matrix n n K) : (X*Y).charpoly = (Y*X).charpoly := by
  exact Matrix.charpoly_mul_comm X Y

/-!
### Workshop 20 · Coordinates and conjugation

Changing basis changes the numerical description of an operator. Which transition matrix
belongs on each side, and how can we check the order without memorizing a formula?

Definition. Write P(C←B) for the matrix whose jth column consists of the coordinates of bⱼ
in basis C. It translates a B-coordinate column to a C-coordinate column. All bases here are
finite.

Start with the jth coordinate column in basis C. Converting to B, applying the B-matrix and
returning to C gives the coordinates of T(cⱼ). These are precisely column j of the desired
matrix.

Reading note. The rightmost matrix acts first. A formula intended to act on C-coordinates
must first convert those coordinates into whatever form the next matrix expects.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For bases B,C of V, multiplying the B-coordinate column of x by P(C←B) gives its
C-coordinate column.

Proof. Expand x in B and take C-coordinates of each term. Linearity gives a sum of the
columns of P(C←B), weighted by the B-coordinates of x. This is matrix multiplication.
-/

theorem basisConversion {I : Type} [Fintype I] (B C : Basis I K V) (x : V) :
    C.toMatrix B *ᵥ (B.repr x) = C.repr x := by
  exact B.toMatrix_mulVec_repr C x

/-!
Theorem. For two bases B,C with a common finite index set, the C-matrix of T equals P(C←B)
times its B-matrix times P(B←C).

Proof. Apply the product to an arbitrary C-coordinate vector. The right factor converts it
to B, the middle factor computes the image in B, and the left factor returns the image in C.
Equality on all coordinate vectors proves equality of matrices.
-/

theorem basisConjugation (B C : Basis n K V) (T : V →ₗ[K] V) :
    LinearMap.toMatrix C C T = C.toMatrix B *
      LinearMap.toMatrix B B T * B.toMatrix C := by
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    C B C B T).symm

/-!
Example. Find real coefficients a,b representing (7,1) as a(1,1)+b(2,−1).

Proof. The coordinates require a+2b = 7 and a−b = 1. Subtracting gives 3b = 6, so b = 2 and
a = 3. Substitution verifies both equations.
-/

theorem basisTiltedPlane
    (a b : ℝ) : (a+2*b = 7 ∧ a-b = 1) ↔ a = 3 ∧ b = 2 := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

/-!
Exercise. Show that changing from D to B and then to C agrees with changing directly from D
to C.

Hint. Trace the intermediate coordinate system in the first exercise. For the inverse
identity, start and finish in the same basis.

Solution. The jth column of the first transition is the B-coordinate column of dⱼ. The next
transition rewrites that same vector in C. The resulting column agrees with the direct
transition for every j.
-/

theorem basisTransitionsCompose {I : Type} [Fintype I] (B C D : Basis I K V) :
    C.toMatrix B * B.toMatrix D = C.toMatrix D := by
  exact C.toMatrix_mul_toMatrix B D

/-!
Exercise. Prove that changing from C to B and back to C gives the identity matrix.

Hint. Trace the intermediate coordinate system in the first exercise. For the inverse
identity, start and finish in the same basis.

Solution. The preceding composition rule reduces the product to P(C←C). Each cⱼ has its jth
coordinate equal to one and all other coordinates zero, giving the identity matrix.
-/

theorem basisTransitionsUndo
    (B C : Basis n K V) : C.toMatrix B * B.toMatrix C = 1 := by
  rw [basisTransitionsCompose, C.toMatrix_self]

end

/-!
Reading note. The expression C.toMatrix B contains the columns of B expressed in C. By
contrast LinearMap.toMatrix B C T lists the images under T with source basis B and target
basis C.
-/

/-!
### Workshop 31 · Why complex eigenvalues exist

A real rotation through a quarter turn has no real eigenline. What feature of the complex
field guarantees that a nonzero finite-dimensional complex space always has one for every
operator?

Definition. An annihilating polynomial p for T satisfies p(T) = 0. Powers of a
finite-dimensional operator lie in a finite-dimensional space of operators, so a nontrivial
linear relation among them provides a nonzero annihilating polynomial.

Over the complex numbers a nonzero annihilator factors into linear factors and a scalar. If
T−λI were injective for every root, their composition would also be injective. The zero
operator cannot be injective on a nonzero space.

Reading note. A nonzero space is essential. On the zero space every vector is zero, so a
purported eigenvector cannot satisfy the defining nonvanishing condition.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every operator on a finite-dimensional vector space over a field admits a monic
annihilating polynomial.

Proof. The powers I,T,T²,… belong to a finite-dimensional endomorphism space. A finite
linear dependence gives a nonzero polynomial evaluating to zero. Divide all coefficients by
its nonzero leading coefficient to make it monic.
-/

theorem opAnnihilatorExists [FiniteDimensional K V] (T : End K V) :
    IsIntegral K T := by
  exact LinearMap.isIntegral T

/-!
Theorem. Every operator on a nonzero finite-dimensional complex vector space has a complex
eigenvalue.

Proof. Choose a monic annihilator. Its degree is positive because the identity is nonzero.
Factor it over the complex numbers. The product of the resulting operators T−λI is zero, so
one factor has a nonzero kernel. A nonzero kernel vector is an eigenvector.
-/

theorem opEigenvalueExists {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : End ℂ E) :
    ∃ a : ℂ, T.HasEigenvalue a := by
  exact T.exists_eigenvalue

/-!
Example. For any real a, show that the equation (−y,x) = a(x,y) forces x = y = 0.

Proof. The second equation gives x = ay. Substitution in the first gives (1+a²)y = 0. Since
the scalar is positive, y = 0 and then x = 0.
-/

theorem opRealQuarterTurn (a x y : ℝ) (h : (-y,x) = (a*x,a*y)) :
    x = 0 ∧ y = 0 := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have e : (1+a^2)*y = 0 := by linear_combination -h₁ - a*h₂
  have hy := (mul_eq_zero.mp e).resolve_left (by positivity)
  exact ⟨by rw [h₂, hy, mul_zero], hy⟩

/-!
Exercise. Prove that a finite-dimensional operator has only finitely many eigenvalues over
its field.

Hint. For finiteness bound the roots of one annihilator. For the last problem look at what
iteration does to an eigenvector.

Solution. Take a monic annihilator over that field. Every eigenvalue is a root, while the
polynomial is nonzero and has only finitely many roots. No splitting assumption is needed.
-/

theorem opSpectrumFinite [FiniteDimensional K V] (T : End K V) :
    Set.Finite {μ | T.HasEigenvalue μ} := by
  exact T.finite_hasEigenvalue

/-!
Exercise. Prove that if a is an eigenvalue of T then a^k is an eigenvalue of T^k for every
natural k.

Hint. For finiteness bound the roots of one annihilator. For the last problem look at what
iteration does to an eigenvector.

Solution. Choose a nonzero eigenvector for a. The power equation from Lesson 29 shows that
the same vector satisfies the eigenvector equation for T^k with scalar a^k, including k = 0.
-/

theorem opPowerEigenvalue
    (T : End K V) (a : K) (ha : T.HasEigenvalue a) (k : ℕ) :
    (T^k).HasEigenvalue (a^k) := by
  exact ha.pow k

end

/-!
Reading note. Nontrivial V expresses that V contains distinct elements, equivalent here to a
nonzero vector. IsIntegral K T asserts existence of a monic polynomial over K annihilating
T.
-/

/-!
## 27. Diagonalization and powers

[Read chapter 27](books/LinearAlgebra.pdf#page=119)

Prerequisites. 25 · Eigenvectors and invariant lines • 26 · Similarity and characteristic
roots.

Arrange a basis of eigenvectors as columns of P. The equations for these columns say AP=PD
with D diagonal, equivalently A=PDP⁻¹. The converse follows by reading the columns of AP=PD.
Vectors with distinct eigenvalues are independent. If a shortest dependence existed,
applying T−aI for one of its eigenvalues a would delete precisely that term and leave a
shorter dependence. For the real swap use columns (1,1) and (1,−1). Their eigenvalues give
D=diag(1,−1).

Example. The swap matrix has eigenvalues 1 and −1. Squaring both eigenvalues gives 1, so its
square is I.
-/

theorem s27Example :
    (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ)^2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-!
Theorem. If PQ = I for square matrices over K, then (QDP)² = QD²P for any D.

Proof. With PQ=I, expand (QDP)² as QD(PQ)DP = QD²P by associativity. The same cancellation
proves (QDP)ᵏ=QDᵏP by induction for k≥1. For k=0 use QP=I. No diagonal hypothesis enters the
cancellation. For diagonal D, each entry simply acquires its kth power. Thus in a recurrence
x\_\{k+1\}=Axₖ each eigencomponent grows or decays in magnitude by |a|ᵏ, and a negative a
alternates signs. Two commuting diagonalizable maps share an eigenbasis. The first map’s
eigenspaces are stable under the second. If the second has distinct eigenvalues b among its
eigenbasis, each projector onto a b-space is the product over c ≠ b of (T−cI)/(b−c), as can
be checked on that basis. These polynomials preserve the stable spaces, thereby splitting
each into common eigenspaces. Combining their bases proves the claim.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem diagonalStep (P Q D : Matrix n n K) (h : P*Q = 1) :
    (Q*D*P)^2 = Q*D^2*P := by
  simp only [pow_two, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P Q, h, one_mul]

end

/-!
Scope. The square identity uses the inverse relation alone. Diagonal structure simplifies
computing the middle power. A diagonalization needs enough independent eigenvectors.
Repeated eigenvalues alone do not rule it out.

### Problems
-/

/-!
Exercise. A real operator scales a basis u,v by 2 and −1 respectively. Compute T³(3u + v).

Hint. A diagonalization needs enough independent eigenvectors. Repeated eigenvalues alone do
not rule it out.

Solution. The factors become 8 and −1. Linearity gives 24u − v.
-/

theorem s27ThirdPower {V : Type} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (u v : V)
    (h : T u = (2:ℝ) • u) (k : T v = (-1:ℝ) • v) :
    T (T (T ((3:ℝ) • u + v))) = (24:ℝ) • u - v := by
  simp only [map_add, map_smul, h, k, smul_smul]
  norm_num [sub_eq_add_neg]

/-!
Exercise. Compute two applications of the coordinate swap.

Hint. Exchange the ordered pair twice.

Solution. The first exchange yields (y,x), the second restores (x,y).
-/

theorem s27SwapTwice (x y : ℝ) :
    Prod.swap (Prod.swap (x,y)) = (x,y) := by
  rfl

/-!
Exercise. Show that commuting real operators preserve each other’s eigenspaces.

Hint. Interchange S and T once.

Solution. For Tx=ax, the relation T(Sx)=S(Tx)=S(ax)=aSx proves the claim. The output may be
zero.
-/

theorem s27Stable {V : Type} [AddCommGroup V] [Module ℝ V]
    (S T : V →ₗ[ℝ] V) (h : ∀ x, T (S x) = S (T x))
    (x : V) (a : ℝ) (k : T x = a • x) : T (S x) = a • S x := by
  rw [h, k, map_smul]

/-!
Exercise. Extend the cancellation to every natural exponent for inverse square matrices.

Hint. Prove the zero exponent first.

Solution. The zero case is QP=I. For the step multiply QDᵏP by QDP, replace the middle PQ by
I and combine DᵏD.
-/

theorem s27AllPowers {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (P Q D : Matrix n n K) (h : P*Q = 1) (k : ℕ) :
    (Q*D*P)^k = Q*D^k*P := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_eq_one_comm.mp h]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Q, h, one_mul]

/-!
### Workshop 33 · Upper triangular matrices and flags

An eigenbasis may be unavailable. A basis whose first j vectors span an invariant subspace
for each j still organizes an operator into a useful triangular shape.

Definition. An upper triangular matrix has entries Aᵢⱼ = 0 for i > j. Equivalently, column j
uses only the first j coordinate directions. A nested chain of subspaces is called a flag.

Each of the first j basis vectors is sent by B into the span of those vectors. Applying A
preserves that same span. In the last two exercises we construct one larger invariant span
directly, without first choosing coordinates.

Reading note. Read each column as an image. If the vector with index j can introduce
components with larger indices, the displayed order fails the upper triangular test.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The sum of two upper triangular matrices of the same size is upper triangular.

Proof. At any position strictly below the diagonal both entries vanish. Since matrix
addition is entrywise, the sum also vanishes there. No condition is imposed on the diagonal
entries.
-/

theorem triSumStable {I : Type} [LinearOrder I] (A B : Matrix I I K)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) :
    (A+B).BlockTriangular id := by
  exact hA.add hB

/-!
Theorem. The product of two upper triangular matrices on the same finite ordered index set
is upper triangular.

Proof. For i > j consider a summand AᵢₖBₖⱼ. Either k < i so the first factor vanishes, or k
≥ i > j so the second vanishes. Every term in the entry sum is therefore zero.
-/

theorem triProductStable {I : Type} [Fintype I] [LinearOrder I]
    (A B : Matrix I I K)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) :
    (A*B).BlockTriangular id := by
  exact hA.mul hB

/-!
Example. Compose the upper triangular shears (x,y) ↦ (x+by,y) and then (x,y) ↦ (x+ay,y).
Identify the resulting parameter.

Proof. The intermediate second coordinate is still y, so the two horizontal increments are
by and ay. Adding them gives (a+b)y. The second coordinate remains unchanged throughout.
-/

theorem triShearsAdd (a b x y : K) :
    (x+b*y+a*y,y) = (x+(a+b)*y,y) := by
  congr 1
  ring

/-!
Exercise. If x lies outside S, prove that adjoining its line produces a strictly larger
subspace.

Hint. For strict growth locate x in the larger span. For invariance show where T sends each
of the two generating subspaces.

Solution. The sum S + span\{x\} contains S. It also contains x since the second summand
does. Equality with S would therefore contradict the choice of x.
-/

theorem triSpanGrowth (S : Submodule K V) (x : V) (hx : x ∉ S) :
    S < S ⊔ Submodule.span K {x} := by
  refine lt_of_le_not_ge le_sup_left (fun h => hx ?_)
  exact (sup_le_iff.mp h).2 (Submodule.subset_span (Set.mem_singleton x))

/-!
Exercise. Suppose S is T-invariant and Tx−ax belongs to S. Show that S + span\{x\} is
invariant.

Hint. For strict growth locate x in the larger span. For invariance show where T sends each
of the two generating subspaces.

Solution. Every element of the enlarged subspace is s+cx. Applying T gives Ts+c(Tx−ax)+cax.
The first two terms lie in S and the last lies in the added line.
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

end

/-!
Reading note. BlockTriangular permits ordered groups of indices. Using id gives each index
its own label. The condition S ≤ S.comap T means that T maps S into itself.
-/

/-!
### Workshop 34 · Constructing a triangular basis

Over an algebraically closed field, how can we continue when the known eigenvectors span
only a proper subspace? For finite-dimensional V, an eigenvector in a quotient supplies the
next direction.

Definition. A complete invariant flag starts at zero and grows to V by adjoining one vector
x at a time. At each step Tx equals a multiple of x plus a vector from the preceding span.
Those successive choices form a triangular basis.

Let xⱼ be the jth vector chosen. Column j uses only the first j directions, because its
remainder belongs to the previous span. The entries below row j are exactly the missing
coordinates.

Reading note. The new vector need not be an eigenvector in V. Its error Tx−ax can be any
vector of the earlier span, since that entire span disappears in the quotient.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For T on a finite-dimensional space over an algebraically closed field and proper
invariant S, some x outside S satisfies Tx−ax ∈ S for some a.

Proof. The induced map on the nonzero quotient V/S has an eigenvector by the argument of
Lesson 31, valid over any algebraically closed field. Choose x representing its nonzero
class. The quotient eigenvector equation means exactly that Tx−ax lies in S.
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
Theorem. Every operator in finite dimension over an algebraically closed field admits a
complete invariant flag, equivalently a triangular basis.

Proof. Begin at zero. From any proper invariant span choose x by the lemma. The last two
exercises in Lesson 33 prove strict growth and invariance. Each step adds exactly one
independent vector. Finite dimension prevents endless growth, so eventually the span equals
V.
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
Example. For the real shear T(x,y) = (x+3y,y), compute T(0,1)−(0,1) in the standard basis.

Proof. The second basis vector goes to (3,1). Subtracting the vector itself gives (3,0), a
multiple of the first basis vector. This is precisely the error permitted in the second step
of the flag.
-/

theorem triSecondColumn : ((0+3*(1:ℝ), (1:ℝ)) - (0,1)) = (3,0) := by
  ext <;> norm_num

/-!
Exercise. Prove that the determinant of an upper triangular matrix is the product of its
diagonal entries.

Hint. For the determinant inspect the permissible permutations. For the polynomial apply the
same triangular calculation to the matrix XI−A.

Solution. In the permutation expansion, a nonzero term must choose in each row i a column at
least i. A permutation with this property fixes the largest index and then each remaining
index in descending order. Only the identity term can contribute.
-/

theorem triDiagonalProduct [LinearOrder n] (A : Matrix n n K)
    (h : A.BlockTriangular id) : A.det = ∏ i, A i i := by
  exact Matrix.det_of_isUpperTriangular h

/-!
Exercise. For upper triangular A, factor the characteristic polynomial det(XI−A) using its
diagonal entries.

Hint. For the determinant inspect the permissible permutations. For the polynomial apply the
same triangular calculation to the matrix XI−A.

Solution. The matrix XI−A remains upper triangular over the polynomial ring. Multiplying its
diagonal entries gives the factors X−Aᵢᵢ, including repetitions, by the same permutation
argument as above.
-/

theorem triPolynomialProduct [LinearOrder n] (A : Matrix n n K)
    (h : A.BlockTriangular id) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (A i i)) := by
  exact Matrix.charpoly_of_isUpperTriangular A h

end

/-!
Reading note. Relation.ReflTransGen records a finite chain, allowing zero steps for a
zero-dimensional space. Each link stores a new vector and a scalar, so the chain encodes a
triangular basis.
-/

/-!
### Workshop 35 · Diagonalization and eigenbases

A triangular matrix still mixes some coordinates. When does a basis make an operator act on
each coordinate independently, and why is this useful for computing high powers?

Definition. A diagonal matrix D has entries dᵢ on its diagonal and zero elsewhere. An
operator is diagonalizable if it has such a matrix in some basis. That basis must consist of
eigenvectors.

If dⱼ is zero then column j is zero and bⱼ is a nonzero kernel vector. No special treatment
is required for this eigenvalue. The column still records T(bⱼ) exactly as the basis
expansion prescribes.

Reading note. An eigenvalue may appear more than once in a diagonal matrix. What matters for
diagonalization is that eigenvectors together form a basis, with no requirement that the
listed eigenvalues be distinct.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Applying a diagonal matrix with diagonal d to a column x gives ith entry dᵢxᵢ.

Proof. The ith row contributes a sum of products with coordinates of x. All terms except
possibly the ith vanish, so the sum reduces to multiplication by dᵢ.
-/

theorem diagCoordinateAction (d x : n → K) (i : n) :
    (Matrix.diagonal d *ᵥ x) i = d i * x i := by
  exact Matrix.mulVec_diagonal d x i

/-!
Theorem. For a finite basis B, the matrix of T is diagonal with entries dⱼ exactly when
T(bⱼ) = dⱼbⱼ for each j.

Proof. Column j of the matrix is the coordinate list of T(bⱼ). In the proposed diagonal
matrix that list has dⱼ in position j and zero elsewhere. Uniqueness of coordinates proves
both directions, including a zero column.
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
Example. Show that the real map T(x,y) = (2x+y,x+2y) scales equal coordinates by 3 and
opposite coordinates by 1.

Proof. Insert (t,t) to get (3t,3t), then insert (t,−t) to get (t,−t). Thus the sum and
difference directions evolve without mixing, despite the cross terms in the original
coordinates.
-/

theorem diagSumDifference (t : ℝ) : (2*t+t,t+2*t) = (3*t,3*t) ∧
    (2*t+(-t),t+2*(-t)) = (t,-t) := by
  simp only [Prod.mk.injEq]
  constructor <;> constructor <;> ring

/-!
Exercise. Compute the kth power of a diagonal matrix for every natural k.

Hint. For powers multiply diagonals repeatedly. For the commutation test compare one entry
of AD with the same entry of DA.

Solution. The answer is diagonal with entries dᵢ^k. For k = 0 the identity has all diagonal
entries equal to one. Multiplying by the original matrix once more multiplies each diagonal
entry by dᵢ and leaves all off-diagonal entries zero.
-/

theorem diagPowerRule (d : n → K) (k : ℕ) :
    (diagonal d)^k = diagonal (fun i => (d i)^k) := by
  exact Matrix.diagonal_pow d k

/-!
Exercise. If A commutes with diagonal D, show Aᵢⱼ = 0 whenever the ith and jth diagonal
values differ.

Hint. For powers multiply diagonals repeatedly. For the commutation test compare one entry
of AD with the same entry of DA.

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

end

/-!
Reading note. The representation B.repr is an injective map to finitely supported
coordinates. Applying its injectivity turns an equality of vectors into equalities of scalar
coordinates.
-/

/-!
## 28. Cayley–Hamilton and polynomials

[Read chapter 28](books/LinearAlgebra.pdf#page=126)

Prerequisites. 23 · Minors and the adjugate • 26 · Similarity and characteristic roots.

Evaluate a scalar polynomial p(t)=∑ cⱼtʲ at A by ∑ cⱼAʲ, with A⁰=I. Since scalars commute
with A, the evaluation respects addition and multiplication. Polynomials evaluating to zero
therefore form an ideal, closed under addition and multiplication by any polynomial. The
minimal polynomial is the monic annihilator of least degree. Existence follows below.
Division with remainder shows every annihilator is a multiple of it, since a nonzero
remainder could be made monic and would give a shorter annihilator.

Example. For rows (1,1),(1,0), the polynomial t²−t−1 implies A² = A + I. Higher powers obey
the Fibonacci recurrence.
-/

theorem s28Example :
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,0]
    ∀ k : ℕ, F^(k+2) = F^(k+1)+F^k := by
  intro F k
  have h : F^2 = F+1 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [pow_add, h, mul_add, mul_one, pow_succ]

/-!
Theorem. Every square matrix over K annihilates its characteristic polynomial.

Proof. The empty matrix case is immediate since its identity is zero. For size n>0 put
χ(t)=∑\_\{j=0\}^n cⱼtʲ. Each cofactor of tI−A has degree at most n−1, so write
adj(tI−A)=∑\_\{j=0\}^\{n−1\} tʲBⱼ and set B\_\{−1\}=Bₙ=0. The adjugate identity gives
(tI−A)adj(tI−A)=χ(t)I. Comparing the coefficient of tʲ gives B\_\{j−1\}−ABⱼ=cⱼI for j from 0
to n. Multiply on the left by Aʲ and sum. In ∑ AʲB\_\{j−1\} the index shift k=j−1 gives
∑\_\{k=0\}^\{n−1\} A^\{k+1\}Bₖ after dropping the zero boundary. This cancels ∑ A^\{j+1\}Bⱼ
exactly because Bₙ=0. The other side is χ(A), proving it vanishes. No matrix coefficient was
commuted past A. If c₀ ≠ 0, isolating c₀I and factoring A out of the remaining terms gives
an inverse polynomial.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem cayleyHamilton (A : Matrix n n K) : Polynomial.aeval A A.charpoly = 0 := by
  exact Matrix.aeval_self_charpoly A

end

/-!
Scope. Polynomial evaluation takes place in the matrix algebra over the coefficient field. A
scalar constant c in a matrix polynomial means cI. Keep matrix coefficients on the same side
in the adjugate proof. The inverse exercise starts after the polynomial relation has been
established.

### Problems
-/

/-!
Exercise. If χ(t) = t²−5t+6 over the reals, express A⁻¹ using A.

Hint. A scalar constant c in a matrix polynomial means cI. Keep matrix coefficients on the
same side in the adjugate proof.

Solution. The relation A²−5A+6I = 0 gives A(5I−A) = 6I. These factors commute, so A⁻¹ =
(5I−A)/6.
-/

theorem s28Inverse {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (h : A^2 - 5*A + 6 = 0) :
    let B := (1/6:ℝ) • (5 - A)
    A*B = 1 ∧ B*A = 1 := by
  have e : A*(5 - A) = 6 := by
    calc
      _ = 6 - (A^2 - 5*A + 6) := by noncomm_ring
      _ = 6 := by rw [h, sub_zero]
  dsimp only
  have k : A * ((1/6:ℝ) • (5 - A)) = 1 := by
    rw [Matrix.mul_smul, e]
    have six : (6:ℝ) • (1 : Matrix n n ℝ) = 6 := by
      simpa using (Nat.cast_smul_eq_nsmul ℝ 6 (1 : Matrix n n ℝ))
    rw [← six, smul_smul]
    norm_num
  exact ⟨k, mul_eq_one_comm.mp k⟩

/-!
Exercise. Verify the quadratic relation of the Fibonacci matrix F with rows (1,1),(1,0).

Hint. Multiply the matrices entry by entry.

Solution. F² has rows (2,1),(1,1), which are the rows of F+I.
-/

theorem s28Fibonacci :
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,0]
    F*F = F+1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-!
Exercise. Deduce a recurrence for powers of any real square F with F²=F+I.

Hint. Multiply on the left by Fᵏ.

Solution. FᵏF² gives F^\{k+2\}, while Fᵏ(F+I)=F^\{k+1\}+Fᵏ.
-/

theorem s28Recurrence {n : Type} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (h : F^2 = F+1) (k : ℕ) :
    F^(k+2) = F^(k+1) + F^k := by
  rw [pow_add, h, mul_add, mul_one, pow_succ]

/-!
Exercise. If p=q m+r and m annihilates A, prove p(A)=r(A).

Hint. Evaluate the polynomial identity as a whole.

Solution. Evaluation gives q(A)m(A)+r(A). The middle factor is zero, so the product
vanishes.
-/

theorem s28Remainder {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (q m r : Polynomial K)
    (h : Polynomial.aeval A m = 0) :
    Polynomial.aeval A (q*m+r) = Polynomial.aeval A r := by
  rw [map_add, map_mul, h, mul_zero, zero_add]

/-!
### Workshop 30 · Polynomials evaluated at operators

A recurrence can involve several powers of the same operator. How much work does it take to
understand their sum on an eigenvector?

Definition. For p(X) = ∑ cⱼX^j define p(T) = ∑ cⱼT^j, with T⁰ the identity. Scalars act as
multiples of the identity. Multiplication in the endomorphism algebra means composition.

Imagine evaluating the expression on a single eigenline. Every occurrence of T on that line
becomes ordinary multiplication by a. Sums and compositions of such actions remain scalar
operations on the same line.

Reading note. The constant polynomial 1 produces the identity operator. Replacing that term
by T changes each value p(a) by a−1 and gives the wrong answer whenever a differs from 1.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For any two scalar polynomials p and q, evaluating pq at T gives p(T)q(T).

Proof. Expand the product of the two operator sums. Scalar factors commute with T, and T^i
T^j equals T^(i+j). Grouping equal powers therefore produces the coefficient convolution for
pq.
-/

theorem opEvalProduct (T : End K V) (p q : Polynomial K) :
    Polynomial.aeval T (p*q) =
      Polynomial.aeval T p * Polynomial.aeval T q := by
  exact map_mul _ p q

/-!
Theorem. If v is an eigenvector of T with eigenvalue a, then p(T)v = p(a)v for every scalar
polynomial p.

Proof. For each j, applying T^j to v multiplies it by a^j. Multiply this equation by the
coefficient cⱼ and sum. Factoring out the common vector leaves exactly ∑ cⱼa^j as the
scalar.
-/

theorem opEvalEigenline (T : End K V) (p : Polynomial K)
    (a : K) (v : V) (hv : T.HasEigenvector a v) :
    (Polynomial.aeval T p) v = p.eval a • v := by
  exact Module.End.aeval_apply_of_hasEigenvector hv

/-!
Example. Compute the action of the polynomial X²−1 evaluated at T on an arbitrary vector v.

Proof. The square term means applying T twice and the constant term gives the identity.
Subtracting these two actions on v therefore gives T(Tv)−v.
-/

theorem opEvalShift (T : End K V) (v : V) :
    (Polynomial.aeval T (Polynomial.X^2-1 : Polynomial K)) v =
      T (T v) - v := by
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sq]
  rfl

/-!
Exercise. Show that p(T) and q(T) commute for arbitrary scalar polynomials p and q.

Hint. In the first problem use commutativity before evaluation. In the second apply the zero
operator to a nonzero eigenvector.

Solution. Replace p(T)q(T) by (pq)(T). Ordinary polynomial multiplication commutes, so the
latter is (qp)(T). Evaluating the product again gives q(T)p(T).
-/

theorem opEvalCommute (T : End K V) (p q : Polynomial K) :
    Commute (Polynomial.aeval T p) (Polynomial.aeval T q) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, mul_comm p q]

/-!
Exercise. If p(T) = 0 and a is an eigenvalue of T, prove p(a) = 0.

Hint. In the first problem use commutativity before evaluation. In the second apply the zero
operator to a nonzero eigenvector.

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

end

/-!
Reading note. Polynomial.aeval T is an algebra homomorphism accepting polynomials. Its
target may be noncommutative. The theorem map\_mul works because the input polynomials are
evaluated at the same operator.
-/

/-!
### Workshop 32 · The minimal polynomial

Many polynomials can annihilate the same operator. Can a single polynomial describe all
annihilators and identify every eigenvalue at once?

Definition. For finite-dimensional V the minimal polynomial m of T is the monic annihilator
of least degree. If two monic candidates have that degree, their difference has smaller
degree and annihilates T, forcing the difference to vanish.

Suppose m = (X−a)q. If q(T) vanished then normalizing q would produce a monic annihilator of
smaller degree. Pick w with q(T)w nonzero. This vector lies in the kernel of T−aI since
m(T)w is zero.

Reading note. The minimal polynomial can have repeated roots. Their exponents encode
information beyond the list of eigenvalues, so deleting repetitions may destroy the
annihilator property.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The minimal polynomial of a finite-dimensional operator vanishes when evaluated at
that operator.

Proof. Existence of a monic annihilator follows from finite dimensionality. Choose one
minimizing the natural number degree. Membership in this collection gives the annihilation
identity for the chosen minimal polynomial.
-/

theorem opMinimalVanishes [FiniteDimensional K V] (T : End K V) :
    Polynomial.aeval T (minpoly K T) = 0 := by
  exact minpoly.aeval K T

/-!
Theorem. For a finite-dimensional operator T, a scalar a is an eigenvalue exactly when it is
a root of the minimal polynomial.

Proof. Every eigenvalue is a root by applying m(T) to an eigenvector. Conversely factor m =
(X−a)q. Minimality gives q(T) ≠ 0, so its image contains a nonzero vector. The equation
(T−aI)q(T) = 0 makes this vector an eigenvector.
-/

theorem opMinimalRoots [FiniteDimensional K V] (T : End K V) (a : K) :
    T.HasEigenvalue a ↔ (minpoly K T).IsRoot a := by
  exact Module.End.hasEigenvalue_iff_isRoot

/-!
Example. Compute the minimal polynomial of the identity on a nonzero vector space over K.

Proof. The polynomial X−1 annihilates the identity. A monic polynomial of smaller degree
would be the constant 1, whose evaluation is the nonzero identity. Thus X−1 is minimal.
-/

theorem opMinimalIdentity [Nontrivial V] :
    minpoly K (1 : End K V) = Polynomial.X - 1 := by
  exact minpoly.one K (End K V)

/-!
Exercise. For finite-dimensional V prove that m divides p exactly when p(T) = 0, where m is
the minimal polynomial of T.

Hint. For the first problem divide by the least-degree monic annihilator. For the second,
compare the degrees of a divisor and a multiple.

Solution. Every multiple of m evaluates to zero. Conversely divide p by m. The remainder
also annihilates T, and any nonzero remainder could be normalized to contradict minimality.
Thus division is exact.
-/

theorem opMinimalDivides
    [FiniteDimensional K V] (T : End K V) (p : Polynomial K) :
    minpoly K T ∣ p ↔ Polynomial.aeval T p = 0 := by
  exact minpoly.dvd_iff

/-!
Exercise. Given a nonzero polynomial p annihilating a finite-dimensional operator T, compare
the degrees of m and p.

Hint. For the first problem divide by the least-degree monic annihilator. For the second,
compare the degrees of a divisor and a multiple.

Solution. By the preceding exercise p = mq for a polynomial q. Both factors are nonzero
because p is nonzero. Adding degrees yields deg p = deg m + deg q ≥ deg m.
-/

theorem opMinimalDegreeBound [FiniteDimensional K V] (T : End K V)
    (p : Polynomial K) (hn : p ≠ 0) (hz : Polynomial.aeval T p = 0) :
    (minpoly K T).degree ≤ p.degree := by
  exact minpoly.degree_le_of_ne_zero K T hn hz

end

/-!
Reading note. The expression minpoly K T depends on the scalar field. The library provides
its annihilation identity directly, while the minimal-degree argument uses finite
dimensionality to ensure a monic annihilator exists.
-/

/-!
## 29. Nilpotence and Jordan chains

[Read chapter 29](books/LinearAlgebra.pdf#page=131)

Prerequisites. 17 · Rank and nullity • 28 · Cayley–Hamilton and polynomials.

An operator N is nilpotent when Nʳ=0 for some positive integer r. Write Kₖ=ker Nᵏ, so K₀=0
and Kₖ lies in K\_\{k+1\}. A Jordan chain of length r is a list of vectors v₁,…,vᵣ with v₁
nonzero, Nv₁=0 and Nvⱼ=v\_\{j−1\} thereafter. For an operator T and scalar a, a nonzero
vector killed by some power of N=T−aI is called a generalized eigenvector. On a chain for N,
the matrix of T is a Jordan block, with diagonal a, ones directly above it and zeros
elsewhere.

Example. The shift e₂ ↦ e₁ ↦ 0 gives a length-two chain. Its kernel has dimension one, while
its square kills both basis vectors.
-/

theorem s29Example (x y : ℝ) :
    let N := fun p : ℝ × ℝ => (p.2,(0:ℝ))
    (N (x,y) = (0,0) ↔ y=0) ∧ N (N (x,y)) = (0,0) := by
  simp

/-!
Theorem. If T(v) = u, T(u) = 0 and u ≠ 0, any relation au + bv = 0 forces a = b = 0.

Proof. Write N for T on this chain. Apply N to au+bv=0 when Nu=0 and Nv=u ≠ 0. This gives bu=0, forcing b=0. Substitution
gives au=0 and then a=0. For a longer chain apply N^\{j−1\} to a relation whose last nonzero
coefficient is in position j. Only that coefficient times v₁ survives, a contradiction. To
build a chain basis for any nilpotent operator in finite dimension, start with a basis of
Kᵣ/K\_\{r−1\} and lift representatives. Descend one layer at a time. N induces an injection
Kₖ/K\_\{k−1\} into K\_\{k−1\}/K\_\{k−2\} for k≥2, since Nx in K\_\{k−2\} implies x in
K\_\{k−1\}. Extend the images to a basis of each next quotient, adding new chain tops. The
representatives form a basis, since at each layer lifting a quotient basis extends a basis
of the preceding subspace. Thus nₖ=dim Kₖ−dim K\_\{k−1\} counts blocks of length at least k,
and nₖ−n\_\{k+1\} counts exact length k. When the characteristic polynomial splits, the next
chapter separates the eigenvalues, giving Jordan form by this construction on each summand.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem chainIndependent (T : V →ₗ[K] V) (u v : V) (a b : K) (hu : u ≠ 0)
    (h : T v = u) (k : T u = 0) (e : a • u + b • v = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b • u = 0 := by
    simpa [map_add, map_smul, h, k] using congrArg T e
  have hb' : b = 0 := (smul_eq_zero.mp hb).resolve_right hu
  have ha : a • u = 0 := by simpa [hb'] using e
  exact ⟨(smul_eq_zero.mp ha).resolve_right hu, hb'⟩

end

/-!
Scope. Both coefficients vanish for an arbitrary relation on the two vectors. Longer chains
require further steps. Differences of consecutive kernel dimensions count blocks of size at
least k. A second difference isolates exact sizes. The block count uses the dimension
increments once the chain decomposition is given.

### Problems
-/

/-!
Exercise. A nilpotent operator on a six-dimensional space has successive kernel dimensions
3,5,6. Find the block sizes.

Hint. Differences of consecutive kernel dimensions count blocks of size at least k. A second
difference isolates exact sizes.

Solution. At power three the kernel fills the space, so no block is longer than three. The
first differences are 3, 2, 1, 0. Their consecutive drops are all one. Equivalently, if
a,b,c count blocks of sizes 1,2,3, the dimensions are a+b+c=3, a+2b+2c=5 and a+2b+3c=6.
Subtraction gives c=1, b=1, a=1.
-/

theorem s29Counts (a b c : ℕ) (h : a+b+c = 3)
    (k : a+2*b+2*c = 5) (m : a+2*b+3*c = 6) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  omega

/-!
Exercise. Show that no vector v with Nv=u ≠ 0 can vanish.

Hint. Use the image of zero.

Solution. If v=0, linearity forces u=N0=0, contradicting the assumption.
-/

theorem s29Top {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (u v : V) (h : N v = u) (k : u ≠ 0) : v ≠ 0 := by
  intro e
  apply k
  rw [← h, e, map_zero]

/-!
Exercise. Prove that a vector killed by Nᵏ is killed by N^\{k+1\}.

Hint. Apply one more copy of N on the left.

Solution. The next power sends x to N(Nᵏx)=N0=0. The case k=0 is included.
-/

theorem s29Nested {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (x : V) (k : ℕ) (h : (N^k) x = 0) :
    (N^(k+1)) x = 0 := by
  rw [pow_succ', mul_apply_eq_comp, h, map_zero]

/-!
Exercise. Prove independence for a chain u,v,w with Nu=0, Nv=u, Nw=v and u ≠ 0.

Hint. Apply N to the original relation and once more to its image.

Solution. A relation au+bv+cw=0 yields bu+cv=0, then cu=0. Thus c=0. Back-substitution
successively gives b=0 and a=0.
-/

theorem s29Three {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (u v w : V) (hu : u ≠ 0) (p : N u = 0)
    (q : N v = u) (r : N w = v) (a b c : K)
    (h : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have k : b • u + c • v = 0 := by
    simpa [map_add, map_smul, p, q, r] using congrArg N h
  have m : c • u = 0 := by
    simpa [map_add, map_smul, p, q] using congrArg N k
  have hc := (smul_eq_zero.mp m).resolve_right hu
  simp only [hc, zero_smul, add_zero] at k
  have hb := (smul_eq_zero.mp k).resolve_right hu
  simp only [hc, hb, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.mp h).resolve_right hu, hb, hc⟩

/-!
### Workshop 57 · Kernels that stop growing

Iterating a map can kill more vectors at each step. How many times can the kernel grow
before every vector that will ever vanish has already vanished?

Definition. Put D = T−λI and Gₖ = ker Dᵏ, starting at k = 0. The generalized eigenspace G is
the union of the Gₖ. A generalized eigenvector must be nonzero.

If two consecutive kernels agree, apply D to a vector in the next kernel. Its image belongs
to the common kernel, so the vector itself belongs to the preceding kernel. Repeating this
argument prevents a later restart.

Reading note. The order k and the scalar λ play separate roles. At order zero the power is
the identity even when λ is zero.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every vector in the kernel of Dᵏ is in the kernel of D to the next power.

Proof. Write the next power as D times Dᵏ. Its value at the given vector is D applied to
zero. A linear map sends zero to zero, proving the inclusion.
-/

theorem shiftedKernelStep (D : End K V) (k : ℕ) :
    LinearMap.ker (D^k) ≤ LinearMap.ker (D^(k+1)) := by
  intro v hv
  rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp,
    LinearMap.mem_ker.mp hv, map_zero]

/-!
Theorem. Let V have dimension d. For any λ and every integer k ≥ d, the order-k generalized
eigenspace equals the order-d one.

Proof. The increasing chain starts at dimension zero. A strict step increases dimension by
at least one, so either equality occurs earlier and persists or the chain has reached all of
V at step d. In both cases subsequent steps change nothing.
-/

theorem shiftedStability [FiniteDimensional K V] (T : End K V) (a : K)
    (k : ℕ) (h : finrank K V ≤ k) :
    T.genEigenspace a k = T.genEigenspace a (finrank K V) := by
  exact T.genEigenspace_eq_genEigenspace_finrank_of_le a h

/-!
Example. Describe the vectors of G₁ using only T and λ.

Proof. Subtracting λv from Tv gives zero exactly when Tv = λv. This is the ordinary
eigenspace test and includes the zero vector, whether or not λ is an eigenvalue.
-/

theorem firstLayer (T : End K V) (a : K) (v : V) :
    v ∈ T.genEigenspace a 1 ↔ T v = a • v := by
  exact Module.End.mem_genEigenspace_one

/-!
Exercise. Identify G₀ for every operator and scalar.

Hint. Use the zeroth power first. For the last question, commute the second map past each
factor of the power.

Solution. A vector belongs to this layer when its image under the identity vanishes. The
only possible vector is zero, so this layer is the zero subspace.
-/

theorem zeroLayer (T : End K V) (a : K) : T.genEigenspace a 0 = ⊥ := by
  exact Module.End.genEigenspace_zero

/-!
Exercise. If T and S commute, prove that S sends each finite layer of T into itself.

Hint. Use the zeroth power first. For the last question, commute the second map past each
factor of the power.

Solution. S commutes with T−λI by distributivity, hence with its kth power by induction.
Applying that power to Sv gives S applied to zero for every v in the layer.
-/

theorem commutingLayer (T S : End K V) (h : Commute T S) (a : K) (k : ℕ) :
    Set.MapsTo S (T.genEigenspace a k) (T.genEigenspace a k) := by
  exact Module.End.mapsTo_genEigenspace_of_comm h a k

end

/-!
Reading note. In genEigenspace the order belongs to the extended naturals. A finite index is
coerced automatically. maxGenEigenspace denotes the union over finite orders.
-/

/-!
### Workshop 58 · Nilpotence and finite inverses

A nilpotent operator can be large on a chosen input even though enough iterations eventually
annihilate every vector. The finite geometric identity detects the effect of this
termination.

Definition. N is nilpotent if Nᵏ = 0 for some natural k. The smallest positive such k is the
nilpotency index on a nonzero space. The same power must work for all inputs.

The cancellation happens in the algebra of operators. Although arbitrary operators may fail
to commute, powers of one operator always commute. The same geometric sum therefore supplies
both a left and a right inverse.

Reading note. The zero operator on a nonzero space has zero as an eigenvalue. The
zero-dimensional space has no eigenvectors at all.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. A nilpotent operator over a field has no eigenvalue other than zero.

Proof. An eigenvector v for a scalar a satisfies Nᵏv = aᵏv. Choose a power killing N. Since
v is nonzero, aᵏ = 0. A field has no nonzero nilpotent scalars, hence a = 0.
-/

theorem nilEigenZero (N : End K V) (a : K) (h : IsNilpotent N)
    (e : N.HasEigenvalue a) : a = 0 := by
  exact (e.isNilpotent_of_isNilpotent h).eq_zero

/-!
Theorem. If N is nilpotent, then I−N is invertible.

Proof. Choose a positive k with Nᵏ = 0. Multiply the sum of the powers from zero through k−1
by I−N. Adjacent terms cancel, leaving I−Nᵏ = I. Multiplication in the opposite order gives
the same identity.
-/

theorem nilFiniteInverse (N : End K V) (h : IsNilpotent N) : IsUnit (1-N) := by
  exact h.isUnit_one_sub

/-!
Example. For N² = 0 compute (I−N)(I+N).

Proof. Distribute both factors. The linear terms cancel, leaving I−N². Substitution of the
given square yields the identity, so the geometric sum stops after just two terms.
-/

theorem nilSquareInverse (N : End K V) (h : N^2 = 0) : (1-N)*(1+N) = 1 := by
  calc
    _ = 1-N^2 := by noncomm_ring
    _ = 1 := by rw [h, sub_zero]

/-!
Exercise. Prove that I+N is invertible whenever N is nilpotent.

Hint. For the positive sign, replace N by −N. For the polynomial test, use the
characteristic polynomial as an annihilating polynomial.

Solution. If Nᵏ = 0 then (−N)ᵏ = (−1)ᵏNᵏ = 0. Apply the previous argument to −N and simplify
the subtraction of a negative operator.
-/

theorem nilPlusUnit (N : End K V) (h : IsNilpotent N) : IsUnit (1+N) := by
  exact h.isUnit_one_add

/-!
Exercise. For a d-dimensional space, prove N is nilpotent exactly when its characteristic
polynomial is Xᵈ.

Hint. For the positive sign, replace N by −N. For the polynomial test, use the
characteristic polynomial as an annihilating polynomial.

Solution. For nilpotent N, adapt a basis to the increasing kernels. N carries each layer
into the previous one, so its matrix is strictly upper triangular and its characteristic
polynomial is Xᵈ. Conversely, Cayley–Hamilton gives Nᵈ = 0.
-/

theorem nilCharTest [FiniteDimensional K V] (N : End K V) :
    IsNilpotent N ↔ N.charpoly = Polynomial.X ^ finrank K V := by
  exact LinearMap.isNilpotent_iff_charpoly N

end

/-!
Reading note. IsUnit (1−N) packages a two-sided inverse in the endomorphism ring. A witness
for IsNilpotent is a natural exponent together with an equality of operators.
-/

/-!
### Workshop 62 · Jordan chains and repeated shears

The identity and a nontrivial shear have the same eigenvalues. The shear drifts farther on
every iteration over the reals. Which part of its matrix records the drift?

Definition. A length-two Jordan chain for λ consists of v,w with v ≠ 0, (T−λI)v = 0 and
(T−λI)w = v. In this ordered pair the associated block has a one just above the diagonal.

The chain vectors are independent. If av+bw = 0, applying T−λI gives bv = 0. Since v is
nonzero this forces b = 0, then a = 0. The ordered pair is therefore a basis of its span.

Reading note. The calculation concerns a single two-dimensional block. Constructing a Jordan
basis for an arbitrary operator is a further existence problem. In positive characteristic
the shear can be periodic.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Multiplying two unit upper triangular two-by-two shears with parameters s,t adds
their parameters.

Proof. In the upper right entry, the first row against the second column gives t+s. The two
diagonal entries remain one, the lower left remains zero, and commutativity of addition
gives the stated order.
-/

theorem shearProduct (s t : K) : !![1,s;0,1] * !![1,t;0,1] = !![1,s+t;0,1] := by
  rw [Matrix.mul_fin_two]
  simp [add_comm]

/-!
Theorem. The kth power of a shear with parameter t is a shear with parameter kt for all
natural k.

Proof. The identity has parameter zero, proving the initial case. At the next step multiply
the kth power by the original shear. The lemma gives kt+t, equal to (k+1)t. Induction
completes the proof.
-/

theorem jordanShearPower (t : K) (k : ℕ) :
    (!![1,t;0,1])^k = !![1,(k:K)*t;0,1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, shearProduct, Nat.cast_succ, add_mul, one_mul]

/-!
Example. Compute the thirtieth power of the real shear with parameter −2.

Proof. The diagonal remains fixed. Each step adds −2 in the upper right position, so thirty
steps give −60. No intermediate matrix powers need to be written down.
-/

theorem shearIteration : (!![1,(-2:ℝ);0,1])^30 = !![1,-60;0,1] := by
  rw [jordanShearPower]
  norm_num

/-!
Exercise. Show that following a shear of parameter −t by one of parameter t gives the
identity.

Hint. Use parameter −t for the inverse. For a presumed eigenvector, compare the nonzero
image under T−λI with the required zero.

Solution. The two shear parameters sum to zero. A unit upper triangular matrix with upper
right entry zero is exactly the identity.
-/

theorem reverseShear (t : K) : !![1,t;0,1] * !![1,-t;0,1] = 1 := by
  rw [shearProduct, add_neg_cancel, Matrix.one_fin_two]

/-!
Exercise. Assume Dv = 0, Dw = v and v ≠ 0, where D is the shifted operator. Prove D²w = 0
but Dw ≠ 0.

Hint. Use parameter −t for the inverse. For a presumed eigenvector, compare the nonzero
image under T−λI with the required zero.

Solution. Substitution gives D²w = Dv = 0. In contrast Dw equals the nonzero vector v. Thus
w belongs to the second kernel layer and lies outside the first.
-/

theorem chainSecondVector (D : End K V) (w v : V) (hu : D v = 0)
    (hw : D w = v) (hv : v ≠ 0) : (D^2) w = 0 ∧ D w ≠ 0 := by
  rw [sq, mul_apply_eq_comp, hw, hu]
  exact ⟨rfl, hv⟩

end

/-!
Reading note. The exponent k is natural, but the upper right entry is a scalar in K. The
explicit cast records how repeated addition is represented in that field.
-/

/-!
## 30. Primary decomposition and projectors

[Read chapter 30](books/LinearAlgebra.pdf#page=137)

Prerequisites. 15 · Sums and direct decompositions • 28 · Cayley–Hamilton and polynomials •
29 · Nilpotence and Jordan chains.

A direct sum U ⊕ W means every vector is uniquely u+w with u in U and w in W. A projector is
an idempotent map P, so P²=P. Since P(x−Px)=0 and P fixes everything in its image, V=im P ⊕
ker P. The complementary projector I−P satisfies P(I−P)=P−P²=0 and (I−P)²=(I−P)−P(I−P)=I−P.
Neither projector has to preserve angles.

Example. With P = diag(1,0), I−P projects onto the complementary axis. Their sum recovers
every vector.
-/

theorem s30Example (x y : ℝ) : (x, (0:ℝ)) + (0,y) = (x,y) := by
  simp

/-!
Theorem. For a square idempotent P over K, P(I−P) = 0 and (I−P)² = I−P.

Proof. Expand P(I−P)=P−P²=0. Expand (I−P)²=I−P−P+P² and replace P² by P. This leaves I−P. In
particular any vector x is the sum Px+(I−P)x of one vector in the image and one killed by P.

Polynomial projectors. Suppose f and g are coprime polynomials and f(T)g(T)=0. Repeated polynomial division
ends in a nonzero constant, because each remainder step preserves the common divisors and
the degrees decrease. Substituting these identities backwards and dividing by the constant
gives Bézout’s identity uf+vg=1. Evaluate it at T. Every x is v(T)g(T)x+u(T)f(T)x. The first
summand is killed by f(T) and the second by g(T), since polynomials in T commute. A vector
killed by both is zero by the same identity, proving the sum direct. The two summand maps
are polynomial projectors because each acts as identity on its own kernel summand and zero
on the other. Iterating over pairwise coprime powers of irreducible factors of an
annihilator gives primary components. For split χ the factors are powers of t−a. On each
component T−aI is nilpotent, completing the Jordan argument. If every factor of the
annihilator is linear and occurs only once, T is the sum of its eigenvalues times their
projectors.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem projectorSplit (P : Matrix n n K) (h : P*P = P) :
    P*(1-P) = 0 ∧ (1-P)^2 = 1-P := by
  have e : P*(1-P) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  exact ⟨e, by rw [pow_two, sub_mul, one_mul, e, sub_zero]⟩

end

/-!
Scope. The complement of an idempotent is idempotent and its product with the original
vanishes. An idempotent can be oblique. For an orthogonal projector also check
self-adjointness.

### Problems
-/

/-!
Exercise. If A² = 3A over the reals, construct projectors onto the 3 and 0 eigenspaces,
allowing zero spaces.

Hint. An idempotent can be oblique. For an orthogonal projector also check self-adjointness.

Solution. Put P = A/3. Then P² = P. On its range A acts as 3I and on the range of I−P it
vanishes. Every vector in either eigenspace is fixed by its respective projector.
-/

theorem s30Projectors {V : Type} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (h : ∀ x, A (A x) = (3:ℝ) • A x) (x : V) :
    let p := (1/3:ℝ) • A x
    A p = (3:ℝ) • p ∧ A (x-p) = 0 ∧
    (A x = (3:ℝ) • x → p = x) ∧ (A x = 0 → x-p = x) := by
  dsimp only
  constructor
  · rw [map_smul, h, smul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, map_smul, h, smul_smul]
    norm_num
  · intro k
    rw [k, smul_smul]
    norm_num
  · intro k
    rw [k, smul_zero, sub_zero]

/-!
Exercise. Show that P fixes every vector in its image if P²=P.

Hint. Write the input as Px.

Solution. For y=Px one has Py=P(Px)=Px=y.
-/

theorem s30Fixed {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (P : V →ₗ[K] V) (h : ∀ x, P (P x) = P x) (y : V)
    (k : y ∈ LinearMap.range P) : P y = y := by
  obtain ⟨x, rfl⟩ := k
  exact h x

/-!
Exercise. Show that the kernels of f(T) and g(T) meet trivially for coprime f,g, without
assuming fg annihilates T.

Hint. Apply the identity uf+vg=1 to a vector in both.

Solution. Both terms vanish on that vector. Their sum acts as identity, so the vector is
zero.
-/

theorem s30Disjoint {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (f g : Polynomial K) (h : IsCoprime f g) :
    Disjoint (LinearMap.ker (Polynomial.aeval T f))
      (LinearMap.ker (Polynomial.aeval T g)) := by
  exact Polynomial.disjoint_ker_aeval_of_isCoprime T h

/-!
Exercise. Find the sum of these two kernels for coprime f,g when fg need not annihilate T.

Hint. Use Bézout only on vectors killed by (fg)(T).

Solution. Both kernels lie inside ker((fg)(T)) because the factors commute. Every x in this
larger kernel splits by x=v(T)g(T)x+u(T)f(T)x into vectors killed by f(T) and g(T)
respectively.
-/

theorem s30Sum {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (f g : Polynomial K) (h : IsCoprime f g) :
    LinearMap.ker (Polynomial.aeval T f) ⊔
      LinearMap.ker (Polynomial.aeval T g) =
      LinearMap.ker (Polynomial.aeval T (f*g)) := by
  exact Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T h

/-!
### Workshop 37 · Commutation and invariant subspaces

Suppose S and T have the same effect in either order. If T has a useful eigenspace, can S
send a vector of that space somewhere else?

Definition. Operators S and T commute when ST = TS. This equality lets one pass S through an
equation involving T. The kernel, image and eigenspaces of T are natural places to test this
idea.

Commutation changes the order in which the operators act. On an eigenvector this brings T
next to the vector, where it can be replaced by scalar multiplication. Linearity then allows
that scalar to pass through S.

Reading note. S can send a nonzero eigenvector of T to zero. The preserved object is the
whole eigenspace, which includes zero, even when individual eigenvectors disappear.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If S and T commute, then T(Sx) = S(Tx) for every vector x.

Proof. Apply the operator equality ST = TS to x. By the definition of operator
multiplication this gives S(Tx) = T(Sx). Read the equality in the reverse direction.
-/

theorem commuteAtVector (S T : End K V) (h : Commute S T) (x : V) :
    T (S x) = S (T x) := by
  exact congrArg (fun F : End K V => F x) h.eq.symm

/-!
Theorem. If S and T commute then S preserves each eigenspace of T.

Proof. Take x with Tx = ax. The lemma gives T(Sx) = S(Tx) = S(ax) = aSx. Thus Sx lies in the
same eigenspace, even if Sx is zero.
-/

theorem commutePreservesEigen (S T : End K V) (h : Commute S T) (a : K)
    (x : V) (hx : x ∈ T.eigenspace a) :
    S x ∈ T.eigenspace a := by
  rw [eigMembership] at hx ⊢
  rw [commuteAtVector S T h, hx, map_smul]

/-!
Example. Show that any two finite diagonal matrices over K of the same size commute.

Proof. Their product is diagonal with ith entry aᵢbᵢ. In the reverse order each entry
becomes bᵢaᵢ. These are equal by commutativity of field multiplication, and both
off-diagonal parts vanish.
-/

theorem commuteTwoScalings
    (a b : n → K) : Commute (diagonal a) (diagonal b) := by
  unfold Commute SemiconjBy
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

/-!
Exercise. Prove that S preserves the image of T whenever S and T commute.

Hint. For the image start with an explicit preimage. For powers move the factors past one
another before collecting them.

Solution. Write an image vector as y = Tx. Then Sy = S(Tx) = T(Sx). The last expression
provides Sx as a preimage, proving that Sy belongs to the image.
-/

theorem commutePreservesRange (S T : End K V) (h : Commute S T)
    (y : V) (hy : y ∈ LinearMap.range T) :
    S y ∈ LinearMap.range T := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨S x, commuteAtVector S T h x⟩

/-!
Exercise. Show that (ST)^k equals S^k T^k whenever S and T commute.

Hint. For the image start with an explicit preimage. For powers move the factors past one
another before collecting them.

Solution. The zeroth powers are identity operators. At the induction step the product S^k
T^k ST allows the new S to pass all k copies of T. Combining the adjacent powers gives the
formula at k+1.
-/

theorem commutePowerProduct (S T : End K V) (h : Commute S T) (k : ℕ) :
    (S*T)^k = S^k * T^k := by
  exact h.mul_pow k

end

/-!
Reading note. The expression Commute S T packages the equality S∗T = T∗S. The projection
h.eq exposes the equality, and Module.End.mul\_apply interprets a product as successive
application.
-/

/-!
### Workshop 38 · Finding a common eigenvector

Two operators can each have eigenvectors without sharing any. Under what conditions does one
operator preserve enough of the other’s structure to guarantee a common direction?

Definition. A common eigenvector is a nonzero v satisfying Sv = av and Tv = bv. The scalars
may be different. A common eigenbasis makes both operators diagonal in the same coordinates.

The restriction of S to an eigenspace of T is an operator from that eigenspace to itself.
This is the precise point where commutation enters. Once an eigenvector of the restriction
is found, the other eigenvector equation holds by membership.

Reading note. Commuting complex operators in positive finite dimension have a common
eigenvector. A common eigenbasis is a stronger demand, which already requires that each
individual operator be diagonalizable.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every nonzero invariant subspace of a finite-dimensional complex operator S contains
an eigenvector of S.

Proof. Restrict S to the invariant subspace. This restriction acts on a nonzero
finite-dimensional complex space, so it admits an eigenvector. Its value in the original
space is nonzero and satisfies the same equation.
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
Theorem. Two commuting operators on a nonzero finite-dimensional complex vector space have a
common eigenvector.

Proof. Choose an eigenvalue b of T. Its eigenspace is nonzero, and commutation makes it
invariant under S. Apply the lemma there. The resulting eigenvector of S also satisfies Tv =
bv and is nonzero.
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
Example. If a nonzero v is a common eigenvector for S and T with scalars a and b, find its
eigenvalue for ST.

Proof. Start with T because it acts first. Then S(Tv) = S(bv) = bSv = bav. Commutativity of
scalars gives ab as the eigenvalue, without requiring the operators themselves to commute.
-/

theorem commonProductValue (S T : End K V) (v : V) (a b : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S*T).HasEigenvector (a*b) v := by
  refine ⟨(eigMembership _ _ _).mpr ?_, hs.2⟩
  rw [mul_apply_eq_comp, ht.apply_eq_smul, map_smul,
    hs.apply_eq_smul, smul_smul, mul_comm b a]

/-!
Exercise. With the same common eigenvector hypotheses, show that S+T has eigenvalue a+b on
v.

Hint. For the sum use linearity of scalar multiplication. For a common eigenbasis compare
both composites on the basis vectors.

Solution. Evaluate the sum on v to obtain Sv+Tv = av+bv. Distributivity combines the two
scalar multiples into (a+b)v. The same vector remains nonzero by assumption.
-/

theorem commonSumValue (S T : End K V) (v : V) (a b : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S+T).HasEigenvector (a+b) v := by
  refine ⟨(eigMembership _ _ _).mpr ?_, hs.2⟩
  rw [LinearMap.add_apply, hs.apply_eq_smul, ht.apply_eq_smul, add_smul]

/-!
Exercise. If S and T act by scalars on every member of the same basis, show that S and T
commute.

Hint. For the sum use linearity of scalar multiplication. For a common eigenbasis compare
both composites on the basis vectors.

Solution. On basis vector bᵢ the two composites act by the products aᵢcᵢ and cᵢaᵢ. The
products agree. Two linear maps agreeing on a basis agree on every linear combination,
proving commutation.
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

end

/-!
Reading note. A subspace in Lean can itself serve as a vector type. The coercion from a
subtype back into V converts the eigenvector equation of a restriction into an equation in
the ambient space.
-/

/-!
### Workshop 59 · Generalized eigenspace decomposition

An operator with too few eigenvectors may still split the whole space into invariant pieces.
Within each piece, subtracting its eigenvalue leaves a nilpotent operator.

Definition. Write G(a) for the union of the kernels of (T−aI)ᵏ. A direct sum means every
vector is a finite sum of vectors from these spaces, uniquely determined component by
component.

For each distinct root a take qₐ to be the product of all other primary factors. No root is
common to all these products. Choose Bézout coefficients hₐ as below. Multiplying the a-term
by its omitted factor restores the full annihilator, so that component lies in G(a).

Reading note. The spanning conclusion needs a splitting hypothesis. A real quarter-turn has
no real eigenvalue on the plane. Algebraic closure guarantees splitting for every operator.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The generalized eigenspaces of any operator over a field form an independent family.

Proof. In a finite relation pick powers killing the individual components. To isolate the
a-component, apply the product of all the other powers. It kills the remaining components.
The product is coprime to the a-power, so the Bézout identity forces the a-component to
vanish too.
-/

theorem primaryPiecesIndependent (T : End K V) : iSupIndep T.maxGenEigenspace := by
  exact T.independent_maxGenEigenspace

/-!
Theorem. Over an algebraically closed field, a finite-dimensional V is the direct sum of all
the generalized eigenspaces of T.

Proof. Factor the characteristic polynomial into primary factors. For each root omit its own
factor from the product. A Bézout combination of these complementary products gives one.
Evaluating at T expresses every vector as a sum of components killed by the respective
factors by Cayley–Hamilton. The lemma gives uniqueness. The zero space is immediate.
-/

theorem primarySplitting [IsAlgClosed K] [FiniteDimensional K V] (T : End K V) :
    iSupIndep T.maxGenEigenspace ∧ (⨆ a, T.maxGenEigenspace a) = ⊤ := by
  exact ⟨primaryPiecesIndependent T, T.iSup_maxGenEigenspace_eq_top⟩

/-!
Example. Show that the ordinary eigenspace for a is contained in G(a).

Proof. Every ordinary eigenvector is killed by one application of T−aI. The same is true of
zero. Since order one is among the finite orders, this proves containment.
-/

theorem ordinaryInside (T : End K V) (a : K) :
    T.eigenspace a ≤ T.maxGenEigenspace a := by
  exact Module.End.eigenspace_le_maxGenEigenspace

/-!
Exercise. Express G(a) as just one layer, assuming dim V = d is finite.

Hint. Use order one for ordinary eigenvectors. For the final two questions use stabilization
and then intersect a shifted image with a kernel.

Solution. Every finite layer with index at most d lies inside the dth by monotonicity. Later
ones equal that layer by stabilization. The union therefore equals the dth layer itself.
-/

theorem primaryAtDimension [FiniteDimensional K V] (T : End K V) (a : K) :
    T.maxGenEigenspace a = T.genEigenspace a (finrank K V) := by
  exact T.maxGenEigenspace_eq_genEigenspace_finrank a

/-!
Exercise. For D = T−aI on a d-dimensional space, show that the range and the kernel of Dᵈ
meet only in zero.

Hint. Use order one for ordinary eigenvectors. For the final two questions use stabilization
and then intersect a shifted image with a kernel.

Solution. If v = Dᵈw and Dᵈv = 0, then D raised to 2d kills w. Stabilization shows that Dᵈ
already kills w. Hence v = 0, and zero belongs to both spaces.
-/

theorem primaryImageDisjoint [FiniteDimensional K V] (T : End K V) (a : K) :
    Disjoint (T.genEigenrange a (finrank K V))
      (T.genEigenspace a (finrank K V)) := by
  exact T.generalized_eigenvec_disjoint_range_ker a

end

/-!
Reading note. The symbol ⨆ is the supremum of subspaces, equivalently their linear span. The
companion iSupIndep assertion makes the sum direct. Both assertions occur in the main
theorem.
-/

/-!
### Workshop 60 · Counting eigenvalue multiplicities

An eigenvalue may appear more often in a polynomial than the dimension of its ordinary
eigenspace suggests. Which space accounts for the missing dimensions?

Definition. For finite-dimensional V the characteristic polynomial is χ(X) = det(XI−T). The
algebraic multiplicity of a is the exponent of X−a in χ. The geometric multiplicity is the
dimension of its ordinary eigenspace.

Use D = T−aI. On ker Dᵈ the restriction of D is nilpotent. On its complementary image it is
injective, hence invertible there. Only the first block contributes a zero root to the
shifted polynomial.

Reading note. A scalar outside the spectrum has multiplicity zero. A repeated root by itself
does not decide whether T is diagonalizable.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a finite-dimensional operator T, a scalar a is an eigenvalue exactly when χ(a) =
0.

Proof. Evaluation gives det(aI−T). This vanishes exactly when the square map aI−T has a
nonzero kernel, which is precisely the existence of a nonzero vector v satisfying Tv = av.
-/

theorem rootSpectrumTest [FiniteDimensional K V] (T : End K V) (a : K) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a := by
  exact T.hasEigenvalue_iff_isRoot_charpoly a

/-!
Theorem. In finite dimension the algebraic multiplicity of a equals the dimension of G(a).

Proof. At d = dim V, the kernel and image of Dᵈ are disjoint by Lesson 59 and their
dimensions add to d. They are D-invariant. In a basis respecting this splitting the shifted
polynomial is a product. The kernel block contributes X to the power dim G(a), and the image
block has nonzero constant coefficient.
-/

theorem primaryMultiplicity [FiniteDimensional K V] (T : End K V) (a : K) :
    finrank K (T.maxGenEigenspace a) = T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_maxGenEigenspace_eq T a

/-!
Example. What is the characteristic polynomial of the identity on a d-dimensional space?

Proof. In every basis XI−I is diagonal with each diagonal entry X−1. Multiplying its d
diagonal entries gives (X−1)ᵈ, including the empty product one when d = 0.
-/

theorem identityCharExample [FiniteDimensional K V] :
    (1 : End K V).charpoly = (Polynomial.X-1)^finrank K V := by
  exact LinearMap.charpoly_one

/-!
Exercise. Bound the dimension of any finite layer Gₖ by the algebraic multiplicity of its
scalar.

Hint. Use the inclusion of kernels of powers for the first bound. For the second, remember
which layer represents the ordinary eigenspace.

Solution. Every vector in the layer lies in G(a) by definition. Subspace inclusion bounds
its dimension by dim G(a). The multiplicity formula identifies this last number.
-/

theorem layerMultiplicityBound [FiniteDimensional K V] (T : End K V) (a : K) (k : ℕ) :
    finrank K (T.genEigenspace a k) ≤ T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_genEigenspace_le T a k

/-!
Exercise. Prove that geometric multiplicity is at most algebraic multiplicity.

Hint. Use the inclusion of kernels of powers for the first bound. For the second, remember
which layer represents the ordinary eigenspace.

Solution. The ordinary eigenspace is the layer of order one. Apply the preceding dimension
bound at that order. A nontrivial generalized chain can make the inclusion strict.
-/

theorem geometricBelowAlgebraic [FiniteDimensional K V] (T : End K V) (a : K) :
    finrank K (T.eigenspace a) ≤ T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_eigenspace_le T a

end

/-!
Reading note. The term T.charpoly.rootMultiplicity a counts factors even when a is not a
root. The root condition in the lemma is therefore logically separate from the dimension
formula.
-/

/-!
### Workshop 61 · Square roots of triangular blocks

A diagonal square root determines the two diagonal entries of a triangular candidate. What
must its remaining entry be, and when can those two root choices obstruct the construction?

Definition. A square root of A is a matrix B with B² = A. Here the block is two by two. Its
diagonal entries are u² and w², supplied with the chosen scalar roots u and w.

For a size-two Jordan block with nonzero complex diagonal λ, choose a scalar square root u
of λ twice. The sum 2u is then nonzero. The off-diagonal entry is forced by a linear
equation even though the original problem is quadratic.

Reading note. A bad choice of roots can create a zero denominator. This disproves that
choice of triangular root, without ruling out other square roots of the matrix.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Square the upper triangular matrix whose rows are (u,t) and (0,w).

Proof. The diagonal entries square because the lower left entry is zero. The upper right
entry is ut+tw, obtained by pairing the first row with the second column. Factor out t to
obtain (u+w)t.
-/

theorem twoBlockSquare (u w t : K) :
    (!![u, t; 0, w] : Matrix (Fin 2) (Fin 2) K)^2 =
    !![u^2, (u+w)*t; 0, w^2] := by
  rw [sq, Matrix.mul_fin_two]
  simp [sq]
  ring

/-!
Theorem. If u+w ≠ 0, the block with diagonal u²,w² and upper right entry b has a triangular
square root with upper right entry b/(u+w).

Proof. Use the lemma with t = b/(u+w). Nonvanishing of u+w makes the product (u+w)t equal to
b. The diagonal terms are already correct and the lower left entry remains zero.
-/

theorem triangularRoot (u w b : K) (h : u+w ≠ 0) :
    (!![u, b/(u+w); 0,w] : Matrix (Fin 2) (Fin 2) K)^2 =
    !![u^2, b; 0,w^2] := by
  rw [twoBlockSquare, mul_div_cancel₀ _ h]

/-!
Example. Find a real square root of the matrix with rows (4,9) and (0,1).

Proof. Take u = 2 and w = 1. The sum is 3, so divide 9 by 3. The matrix with rows (2,3) and
(0,1) squares to the required matrix.
-/

theorem blockRootExample : (!![(2:ℝ),3;0,1])^2 = !![4,9;0,1] := by
  rw [twoBlockSquare]
  norm_num

/-!
Exercise. Show that every triangular candidate with diagonal u,−u has a diagonal square,
regardless of its upper right entry t.

Hint. Use opposite diagonal roots in the first question. For the second, compare the
off-diagonal entries before using cancellation.

Solution. The coefficient of t is u−u = 0. Both diagonal squares equal u². Thus the square
is diagonal with equal diagonal entries for every t.
-/

theorem oppositeRootsCancel (u t : K) : (!![u,t;0,-u])^2 = !![u^2,0;0,u^2] := by
  rw [twoBlockSquare]
  simp

/-!
Exercise. For u+w ≠ 0, prove that triangular matrices with these fixed diagonal entries and
equal squares have equal upper right entries.

Hint. Use opposite diagonal roots in the first question. For the second, compare the
off-diagonal entries before using cancellation.

Solution. Take entry (0,1) in the equality of squares. It yields (u+w)s = (u+w)t. Cancel the
nonzero factor. Fixing both diagonal choices is essential to this uniqueness statement.
-/

theorem rootEntryUnique (u w s t : K) (h : u+w ≠ 0)
    (e : (!![u,s;0,w])^2 = (!![u,t;0,w])^2) : s = t := by
  rw [twoBlockSquare, twoBlockSquare] at e
  exact mul_left_cancel₀ h (congrArg (fun A => A 0 1) e)

end

/-!
Reading note. The two-row matrix notation constructs a matrix indexed by Fin 2 in each
direction. The lemma isolates the only entry for which square root choices interact.
-/

/-!
## 31. Inner products and inequalities

[Read chapter 31](books/LinearAlgebra.pdf#page=147)

Part 4 · Geometry and approximation. An inner product turns algebraic questions into
questions of distance. Projecting a point onto a line gives a residual perpendicular to that
line. Repeating this construction leads to orthogonal bases, least squares and singular
directions. Over complex scalars the first argument of the inner product is conjugate
linear.

Prerequisites. 11 · Spaces and subspaces • 20 · Duality and annihilators.

On a real or complex vector space an inner product is linear in its second slot, conjugate
symmetric and positive definite, meaning ⟨x,x⟩ is real, positive for x ≠ 0 and zero at zero.
Thus ⟨cx,y⟩=conj(c)⟨x,y⟩. Our coordinates give ⟨x,y⟩=∑ conj(xᵢ)yᵢ. Length is ‖x‖=√⟨x,x⟩ and
distance is ‖x−y‖. For nonzero real vectors, the quotient ⟨x,y⟩/(‖x‖‖y‖) is the cosine of
their angle. Subtract the mean from each data vector before taking this quotient to obtain
the correlation of two nonconstant lists.

Example. For x = (1,2), y = (2,1), the dot product is 4 and the product of lengths is 5.
-/

theorem s31Example :
    ((1:ℝ)*2 + 2*1 = 4) ∧
    Real.sqrt (1^2+2^2) * Real.sqrt (2^2+1^2) = 5 := by
  norm_num

/-!
Theorem. In a real inner product space, |⟨x,y⟩| ≤ ‖x‖ ‖y‖.

Proof. If y=0 both sides of Cauchy–Schwarz vanish. Otherwise put d=⟨x,y⟩ over the reals.
Positivity gives 0 ≤ ‖x−ty‖² = ‖x‖²−2td+t²‖y‖². Taking t=d/‖y‖² and multiplying through by
‖y‖² gives d² ≤ ‖x‖²‖y‖². Taking nonnegative square roots gives |d| ≤ ‖x‖‖y‖. Equality
occurs precisely when the residual is zero. In complex spaces choose t=⟨y,x⟩/‖y‖². The cross
terms combine to −2 Re(t⟨x,y⟩), and the last term is |t|²‖y‖², giving the same estimate with
complex modulus. Expanding ‖x+y‖² and bounding twice the real part by 2‖x‖‖y‖ yields the
triangle inequality after taking square roots. In the example both lengths are √5, so
‖x‖‖y‖=5.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cauchySchwarz (x y : H) : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := by
  exact norm_inner_le_norm (𝕜 := ℝ) x y

end

/-!
Scope. This absolute-value inequality is stated for real inner products, without a dimension
bound. In the complex case one argument is conjugated. Check the convention before pulling a
scalar through an inner product.

### Problems
-/

/-!
Exercise. Find the maximum of 3x + 4y on x² + y² = 1.

Hint. In the complex case one argument is conjugated. Check the convention before pulling a
scalar through an inner product.

Solution. The bound is ‖(3,4)‖ = 5. The point (3/5,4/5) lies on the circle and attains 5.
-/

theorem s31Maximum :
    (∀ x y : ℝ, x^2+y^2 = 1 → 3*x+4*y ≤ 5) ∧
    ((3/5:ℝ)^2 + (4/5:ℝ)^2 = 1 ∧ 3*(3/5:ℝ) + 4*(4/5:ℝ) = 5) := by
  constructor
  · intro x y h
    nlinarith [sq_nonneg (x-3/5), sq_nonneg (y-4/5)]
  · norm_num

/-!
Exercise. Check the squared Cauchy–Schwarz gap for vectors (1,2) and (2,1).

Hint. Use squared lengths to avoid radicals.

Solution. The gap is 5·5−4²=9. Its positivity agrees with the fact that the vectors point in
different directions.
-/

theorem s31Gap : (1^2+2^2:ℝ)*(2^2+1^2) - (1*2+2*1)^2 = 9 := by
  norm_num

/-!
Exercise. Derive the two-coordinate squared Cauchy–Schwarz bound for real numbers a,b,c,d.

Hint. Look for the square of a determinant.

Solution. The difference (a²+b²)(c²+d²)−(ac+bd)² expands to (ad−bc)², which is nonnegative.
-/

theorem s31Planar (a b c d : ℝ) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  nlinarith [sq_nonneg (a*d-b*c)]

/-!
Exercise. Prove the reverse triangle inequality in any real inner product space.

Hint. Apply the triangle inequality to x=(x−y)+y and then exchange x and y.

Solution. The two applications bound both ‖x‖−‖y‖ and its negative by ‖x−y‖, since reversing
a difference preserves its length. This is precisely the absolute-value bound.
-/

theorem s31Reverse {H : Type} [NormedAddCommGroup H] (x y : H) :
    |‖x‖ - ‖y‖| ≤ ‖x-y‖ := by
  rw [abs_le]
  have h := norm_add_le (x-y) y
  have k := norm_add_le (y-x) x
  rw [sub_add_cancel] at h
  rw [sub_add_cancel, norm_sub_rev y x] at k
  constructor <;> linarith

/-!
### Workshop 39 · Inner products and perpendicular vectors

Knowing the lengths of two vectors does not determine the length of their sum. What extra
measurement tells us whether they reinforce or cancel each other?

Definition. On a real space, an inner product is a symmetric bilinear pairing with ⟨x,x⟩
positive for x ≠ 0. Put ‖x‖ = √⟨x,x⟩. Vectors are orthogonal when their inner product
vanishes.

Two cross terms appear when the inner product expands. Their equality uses real symmetry. In
a complex space they are conjugates, and their sum becomes twice the real part of one term.

Reading note. The zero vector is orthogonal to every vector, including itself. Do not divide
by its length when trying to form a unit vector.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. In a real inner product space, ⟨x,x⟩ vanishes exactly when x is zero.

Proof. Positive definiteness makes the self-pairing strictly positive for every nonzero
vector. Conversely bilinearity gives ⟨0,0⟩ = 0, proving that zero is the sole exception.
-/

theorem innerDefinite (x : H) : ⟪x, x⟫ = 0 ↔ x = 0 := by
  exact inner_self_eq_zero

/-!
Theorem. The squared length of x+y is ‖x‖²+2⟨x,y⟩+‖y‖² for real inner product spaces.

Proof. Pair x+y with itself and distribute in both arguments. The two diagonal terms give
the squared lengths. Symmetry identifies the two remaining terms, producing twice the inner
product.
-/

theorem expandNormSum (x y : H) :
    ‖x+y‖^2 = ‖x‖^2 + 2*⟪x, y⟫ + ‖y‖^2 := by
  exact norm_add_sq_real x y

/-!
Example. Orthogonal vectors of lengths three and four have a sum of length five.

Proof. Their mixed term vanishes. The squared length of the sum is therefore 3²+4² = 25. A
norm is nonnegative, so only the positive square root is possible.
-/

theorem orthogonalFive (x y : H) (h : ⟪x, y⟫ = 0)
    (hx : ‖x‖ = 3) (hy : ‖y‖ = 4) : ‖x+y‖ = 5 := by
  have e := expandNormSum x y
  rw [h, hx, hy] at e
  nlinarith [norm_nonneg (x+y)]

/-!
Exercise. Show that the squared diagonal lengths of a parallelogram sum to twice the sum of
the squares of two adjacent side lengths.

Hint. For the first exercise expand both squared norms. For the second, subtract those same
expansions instead of adding them.

Solution. Represent the diagonals by x+y and x−y. Their expanded squares contain opposite
mixed terms, which cancel. The two copies of each squared side length remain.
-/

theorem parallelogramIdentity (x y : H) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Exercise. Recover the real inner product from the difference between the squared lengths of
x+y and x−y.

Hint. For the first exercise expand both squared norms. For the second, subtract those same
expansions instead of adding them.

Solution. Subtract the expansion for x−y from that for x+y. Both diagonal terms cancel,
leaving four times the pairing. Division by four recovers ⟨x,y⟩.
-/

theorem recoverRealPairing (x y : H) :
    ⟪x, y⟫ = (‖x+y‖^2 - ‖x-y‖^2)/4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

end

/-!
Reading note. The variable H carries a real inner product. The notation ⟪x, y⟫ selects that
pairing. The norm in the same expression comes from its compatible normed group structure.
-/

/-!
### Workshop 40 · Cauchy–Schwarz and the triangle inequality

A direction measurement should never exceed the total length of a vector. How can we justify
that intuition using only the axioms of an inner product?

Definition. The Cauchy–Schwarz inequality bounds the absolute pairing by the product of the
lengths. For nonzero real vectors, dividing by that product gives a number in \[−1,1\], the
cosine of their angle.

The vector x−ty measures what remains after subtracting a multiple of y. Choosing t to make
that remainder perpendicular to y removes the cross term. A nonnegative squared remainder
becomes the desired inequality after clearing the denominator.

Reading note. If a norm in the denominator is zero, the corresponding vector vanishes. Treat
this case before dividing by the squared length.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For real t, the square of ‖x−ty‖ is ‖x‖²−2t⟨x,y⟩+t²‖y‖².

Proof. Use the squared difference identity with ty as the second vector. Bilinearity gives
the factor t in the pairing, and squaring the norm of ty removes the sign of t.
-/

theorem distanceQuadratic (x y : H) (t : ℝ) :
    ‖x-t • y‖^2 = ‖x‖^2-2*t*⟪x, y⟫+t^2*‖y‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-!
Theorem. For any two vectors in a real inner product space, |⟨x,y⟩| ≤ ‖x‖ ‖y‖.

Proof. If y = 0 both sides vanish. Otherwise put t = ⟨x,y⟩/‖y‖² in the distance quadratic.
Nonnegativity gives ⟨x,y⟩² ≤ ‖x‖²‖y‖² after multiplication by ‖y‖². Take nonnegative roots.
-/

theorem cauchyReal (x y : H) : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := by
  exact abs_real_inner_le_norm x y

/-!
Example. Measuring x against a unit vector e yields |⟨e,x⟩| ≤ ‖x‖.

Proof. Cauchy–Schwarz supplies the bound ‖e‖ ‖x‖. The norm of a unit vector is exactly one,
so multiplication leaves the length of x unchanged.
-/

theorem unitMeasurement (e x : H) (he : ‖e‖ = 1) :
    |⟪e, x⟫| ≤ ‖x‖ := by
  simpa [he] using cauchyReal e x

/-!
Exercise. Derive ‖x+y‖ ≤ ‖x‖+‖y‖ for real inner product spaces.

Hint. For the first exercise compare squared lengths of sums. For the second write x as the
sum of y and a displacement.

Solution. Expand the left square and bound ⟨x,y⟩ above by ‖x‖ ‖y‖ using Cauchy–Schwarz. This
gives the square of the proposed right side. Both sides are nonnegative, so taking roots
preserves order.
-/

theorem triangleFromPairing (x y : H) : ‖x+y‖ ≤ ‖x‖+‖y‖ := by
  have h := (le_abs_self _).trans (cauchyReal x y)
  nlinarith [expandNormSum x y, norm_nonneg x, norm_nonneg y,
    norm_nonneg (x+y)]

/-!
Exercise. Show that the absolute difference of two lengths cannot exceed the length of the
difference.

Hint. For the first exercise compare squared lengths of sums. For the second write x as the
sum of y and a displacement.

Solution. Write x = (x−y)+y and apply the triangle inequality. This bounds ‖x‖−‖y‖. Swap x
and y to get the opposite bound, using symmetry of distance.
-/

theorem reverseLength (x y : H) : |‖x‖ - ‖y‖| ≤ ‖x-y‖ := by
  rw [abs_le]
  have h := triangleFromPairing (x-y) y
  have k := triangleFromPairing (y-x) x
  rw [sub_add_cancel] at h
  rw [sub_add_cancel, norm_sub_rev] at k
  constructor <;> linarith

end

/-!
Reading note. In Lean the bars around a real pairing denote absolute value. The double bars
around a vector denote its norm. Both sides of the comparison have type ℝ.
-/

/-!
## 32. Orthogonality and distance

[Read chapter 32](books/LinearAlgebra.pdf#page=152)

Prerequisites. 31 · Inner products and inequalities.

The symbol x ⊥ y means ⟨x,y⟩=0. For a subspace S, the orthogonal complement S⊥ consists of
all vectors perpendicular to every vector in S. It is a subspace by linearity. In three
dimensions the complement of the xy-plane consists exactly of multiples of (0,0,1), as
testing the first two coordinate vectors shows. A list is orthonormal if each length is one
and distinct members are mutually perpendicular.

Example. For (3,0) and (0,4), the squared length of the sum is 9 + 16 = 25.
-/

theorem s32Example : ((3:ℝ)+0)^2 + (0+4)^2 = 25 := by
  norm_num

/-!
Theorem. Orthogonal x and y in a real inner product space satisfy ‖x+y‖² = ‖x‖² + ‖y‖².

Proof. Over the reals expand ⟨x+y,x+y⟩ as ⟨x,x⟩+2⟨x,y⟩+⟨y,y⟩. Orthogonality kills the middle
term, proving Pythagoras. With a minus sign it becomes −2⟨x,y⟩. Adding gives the
parallelogram law and subtracting recovers 4⟨x,y⟩. Over the complex numbers this difference
recovers only four times the real part. Replace y by iy and negate the difference to recover
four times the imaginary part. Thus 1 and i give equal lengths of sum and difference despite
nonzero pairing. For an orthonormal list e₁,…,eᵣ put p=∑ⱼ ⟨eⱼ,x⟩ eⱼ. Then ⟨eₖ,x−p⟩=0 by
direct expansion, so x−p is perpendicular to p. Pythagoras now gives Bessel’s inequality ∑ⱼ
|⟨eⱼ,x⟩|² = ‖p‖² ≤ ‖x‖², with equality exactly when x=p.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem pythagoras (x y : H) (h : inner ℝ x y = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real, h, mul_zero, add_zero]

end

/-!
Scope. The squared-norm identity assumes real orthogonality and permits zero vectors. In a
complex space equal lengths of x+y and x−y force only the real part of the inner product to
vanish.

### Problems
-/

/-!
Exercise. If real vectors satisfy ‖x+y‖ = ‖x−y‖, must they be orthogonal?

Hint. In a complex space equal lengths of x+y and x−y force only the real part of the inner
product to vanish.

Solution. Subtract the squared lengths. Their difference is 4⟨x,y⟩, so the inner product
vanishes.
-/

theorem s32EqualLengths {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (h : ‖x+y‖ = ‖x-y‖) : inner ℝ x y = 0 := by
  have e : ‖x+y‖^2 = ‖x-y‖^2 := by rw [h]
  rw [norm_add_sq_real, norm_sub_sq_real] at e
  linarith

/-!
Exercise. Compute the squared distance between (3,0) and (0,4).

Hint. Subtract the coordinates.

Solution. The difference (3,−4) has squared length 9+16=25.
-/

theorem s32Distance : (3:ℝ)^2 + (-4:ℝ)^2 = 25 := by
  norm_num

/-!
Exercise. Verify the parallelogram law over the reals.

Hint. Add the squared length expansions.

Solution. The cross terms cancel, leaving twice each original squared length.
-/

theorem s32Parallelogram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Exercise. Recover the real inner product from four times its value expressed as a difference
of squares.

Hint. Subtract rather than add the expansions.

Solution. The two pure squared lengths disappear. The two remaining terms have opposite
signs before subtraction, so their difference is 4⟨x,y⟩.
-/

theorem s32Polarization {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x+y‖^2 - ‖x-y‖^2 = 4 * inner ℝ x y := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
## 33. Projection and best approximation

[Read chapter 33](books/LinearAlgebra.pdf#page=154)

Prerequisites. 30 · Primary decomposition and projectors • 32 · Orthogonality and distance.

For a nonzero real direction u, a point tu on its line has perpendicular residual when
0=⟨u,x−tu⟩=⟨u,x⟩−t‖u‖². Thus the projection is p=(⟨x,u⟩/‖u‖²)u. Its matrix is uuᵀ/(uᵀu). For
a real subspace S with orthonormal basis as columns of Q, the projection matrix P=QQᵀ sums
the components along those columns. Then x=Px+(I−P)x splits into a component in S and a
normal component in S⊥.

Example. The closest point on y = x to (4,0) is (2,2). The residual (2,−2) is perpendicular
to (1,1).
-/

theorem s33Example (t : ℝ) :
    (4-t)^2+(0-t)^2 = 8+2*(t-2)^2 := by
  ring

/-!
Theorem. If the real residual x−p is perpendicular to q−p, then ‖x−p‖² ≤ ‖x−q‖².

Proof. Take p in S with x−p perpendicular to every vector in S, and take any competitor q in
S. Since q−p belongs to S, expanding x−q=(x−p)−(q−p) gives ‖x−q‖²=‖x−p‖²+‖q−p‖². The added
square vanishes exactly for q=p, so p is the unique nearest point. Reflection across S keeps
the first component and negates the normal component, giving 2P−I. In contrast I−2P reflects
across S⊥. For the plane with normal (1,1,1), the normal component of (3,1,2) has
coefficient (3+1+2)/3=2, so the distance to the plane is 2√3.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem bestPoint (x p q : H) (h : inner ℝ (x-p) (q-p) = 0) :
    ‖x-p‖^2 ≤ ‖x-q‖^2 := by
  have e : x-q = (x-p)-(q-p) := by abel
  rw [e, norm_sub_sq_real (x-p) (q-p), h, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end

/-!
Scope. The comparison is with one competitor. To minimize over a set, check the hypothesis
for every competitor. Perpendicularity to one direction suffices for a line. To minimize
over a plane, test all its independent directions.

### Problems
-/

/-!
Exercise. Find the closest point on the plane x + y + z = 0 to (3,1,2).

Hint. Perpendicularity to one direction suffices for a line. To minimize over a plane, test
all its independent directions.

Solution. Subtract a multiple t of (1,1,1) to make the sum 0. Since 6−3t = 0, the answer is
(1,−1,0).
-/

theorem s33Plane (x y z : ℝ) (h : x+y+z=0) :
    (x-3)^2+(y-1)^2+(z-2)^2 = 12+(x-1)^2+(y+1)^2+z^2 := by
  linarith

/-!
Exercise. Check the perpendicularity of the residual at (2,2) for the diagonal line and
target (4,0).

Hint. Dot the residual with (1,1).

Solution. The dot product is 2−2=0, as required.
-/

theorem s33Residual : ((4:ℝ)-2)*1 + (0-2)*1 = 0 := by
  norm_num

/-!
Exercise. Show that no other diagonal point is as close to (4,0).

Hint. Complete the square in t for the point (t,t).

Solution. The squared distance is 8+2(t−2)². It is at most 8 exactly when t=2.
-/

theorem s33Diagonal (t : ℝ) : (4-t)^2 + t^2 ≤ 8 ↔ t = 2 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (t-2)]
  · rintro rfl
    norm_num

/-!
Exercise. Prove uniqueness for the nearest point using only the perpendicular residual and
an equally good competitor.

Hint. Show the displacement has zero norm.

Solution. Write the squared distance as the sum of the optimal squared distance and ‖q−p‖².
The assumed upper bound forces ‖q−p‖² ≤ 0. Hence q−p=0.
-/

theorem s33Unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x p q : H) (h : inner ℝ (x-p) (q-p) = 0)
    (k : ‖x-q‖^2 ≤ ‖x-p‖^2) : q = p := by
  have e : x-q = (x-p)-(q-p) := by abel
  rw [e, norm_sub_sq_real, h, mul_zero, sub_zero] at k
  have z : ‖q-p‖ = 0 := by nlinarith [sq_nonneg ‖q-p‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp z)

/-!
### Workshop 43 · Orthogonal complements and projections

To split a vector into a component along a subspace and a perpendicular remainder, which
conditions determine the two components uniquely?

Definition. For a real subspace S, the orthogonal complement Sᗮ consists of all vectors
perpendicular to every member of S. In finite dimensions the orthogonal projection P sends x
to its unique component in S along Sᗮ.

Subtract the projection components along an orthonormal basis of S. What remains is
perpendicular to every basis vector and thus to their whole span. The proposed splitting is
unique because S and its orthogonal complement intersect only at zero.

Reading note. The ambient space need not have finite dimension here. We assume that the
subspace being projected onto has finite dimension, so an orthonormal basis of it exists.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. The orthogonal projection of x onto a finite-dimensional real subspace S belongs to
S.

Proof. Choose an orthonormal basis of S. The projection is the sum of the corresponding
coordinate components of x. Each summand lies in S, so their sum does too.
-/

theorem projectionRange (S : Submodule ℝ H) [FiniteDimensional ℝ S] (x : H) :
    S.starProjection x ∈ S := by
  exact S.starProjection_apply_mem x

/-!
Theorem. For finite-dimensional S and every real vector x, exactly one p in S satisfies x−p
∈ Sᗮ.

Proof. Project onto an orthonormal basis of S to obtain p. Its residual pairs to zero with
every basis vector and hence with S. For two candidates p,q, their difference lies in both S
and Sᗮ. Its squared length vanishes, proving uniqueness.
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
Example. A three-dimensional subspace S of a five-dimensional real inner product space has
orthogonal complement of dimension two.

Proof. An orthonormal basis of S followed by one of Sᗮ gives a basis of the whole space by
orthogonal splitting. Thus their dimensions add to five. Subtracting three gives two.
-/

theorem perpendicularDimension [FiniteDimensional ℝ H] (S : Submodule ℝ H)
    (h : finrank ℝ H = 5) (k : finrank ℝ S = 3) :
    finrank ℝ Sᗮ = 2 := by
  have e := S.finrank_add_finrank_orthogonal
  omega

/-!
Exercise. Prove that projecting twice onto the same finite-dimensional subspace has the same
effect as projecting once.

Hint. For the first exercise project a vector already in S. For the second compute the
component along a unit vector.

Solution. The first projection belongs to S. It already decomposes as itself plus the zero
vector in Sᗮ. By uniqueness the second projection must leave it unchanged.
-/

theorem projectTwice (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x : H) : S.starProjection (S.starProjection x) = S.starProjection x := by
  exact Submodule.starProjection_eq_self_iff.mpr (projectionRange S x)

/-!
Exercise. For a real unit vector e, express the orthogonal projection of x onto its span.

Hint. For the first exercise project a vector already in S. For the second compute the
component along a unit vector.

Solution. The candidate ⟨e,x⟩e is a multiple of e. The residual is perpendicular to e by the
unit residual identity and therefore perpendicular to the entire line. Uniqueness proves the
formula.
-/

theorem projectUnitLine (e x : H) (h : ‖e‖ = 1) :
    (Submodule.span ℝ {e}).starProjection x = ⟪e, x⟫ • e := by
  exact Submodule.starProjection_unit_singleton ℝ h x

end

/-!
Reading note. The map S.starProjection returns a vector of the ambient space, so it can be
subtracted from x directly. The notation Sᗮ names the orthogonal complement in Lean.
-/

/-!
## 34. Gram–Schmidt and QR

[Read chapter 34](books/LinearAlgebra.pdf#page=157)

Prerequisites. 13 · Independence and exchange • 33 · Projection and best approximation.

Given n independent real columns a₁,…,aₙ of length m, seek A=QR with Q having orthonormal
columns and R upper triangular with positive diagonal. This is thin QR, with Q of size m by
n and R of size n by n. A square Q with QᵀQ=I is called orthogonal. Full QR extends the
columns of Q to an orthonormal basis of the whole space and appends zero rows to R.

Example. Subtracting the component of (3,4) along (1,0) leaves (0,4). Dividing by 4 gives
the second unit vector.
-/

theorem s34Example : ((3:ℝ),(4:ℝ)) - (3:ℝ) • ((1:ℝ),(0:ℝ)) = (0,4) := by
  norm_num [Prod.ext_iff]

/-!
Theorem. If u is a real unit vector, then v−⟨u,v⟩u is perpendicular to u.

Proof. Suppose q₁,…,q\_\{j−1\} are orthonormal and span the preceding columns. Set
rᵢⱼ=⟨qᵢ,aⱼ⟩ for i<j and w=aⱼ−∑\_\{i<j\}rᵢⱼqᵢ. Taking the inner product with qₖ leaves
⟨qₖ,aⱼ⟩−rₖⱼ=0. For a single unit u this is the identity ⟨u,v−⟨u,v⟩u⟩=⟨u,v⟩−⟨u,v⟩·1.
Independence forces w ≠ 0. Put rⱼⱼ=‖w‖ and qⱼ=w/rⱼⱼ. The expanded list is orthonormal and
spans the first j inputs, since aⱼ=∑\_\{i≤j\}rᵢⱼqᵢ. Starting with the empty list proves the
factorization column by column. A zero residual signals dependence, so stop or skip the
column and pivot to an independent one. Classical Gram–Schmidt takes all coefficients
against aⱼ. The modified procedure subtracts one projection at a time and measures against
the current residual. Exact orthogonality makes these equal in exact arithmetic. In floating
point the modified procedure can reduce the influence of previously unremoved components,
and a second pass may be needed.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem orthogonalStep (u v : H) (h : ‖u‖ = 1) :
    inner ℝ u (v - inner ℝ u v • u) = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      h, one_pow, mul_one, sub_self]

end

/-!
Scope. A single orthogonalization step uses a unit direction. Normalizing the result
requires a nonzero residual. The unit-length hypothesis removes the denominator. For an
arbitrary nonzero u, divide by its squared norm.

### Problems
-/

/-!
Exercise. Apply Gram–Schmidt to (1,1) followed by (1,0).

Hint. The unit-length hypothesis removes the denominator. For an arbitrary nonzero u, divide
by its squared norm.

Solution. The first unit vector is (1,1)/√2. Subtract (1/2,1/2) from (1,0), then normalize
to obtain (1,−1)/√2.
-/

theorem s34NormalizedPair :
    let a := (Real.sqrt 2)⁻¹
    a*a+a*a = 1 ∧ a*a+a*(-a) = 0 ∧ a*a+(-a)*(-a) = 1 := by
  dsimp only
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have k : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, h, one_div]
  constructor
  · nlinarith
  constructor
  · ring
  · nlinarith

/-!
Exercise. Compute the squared length after removing the horizontal part of (3,4).

Hint. The first component becomes zero.

Solution. The residual is (0,4) and its squared length is 16.
-/

theorem s34Length : ((3:ℝ)-3)^2 + 4^2 = 16 := by
  norm_num

/-!
Exercise. Show that a projection coefficient against a unit vector is forced by
orthogonality.

Hint. Expand ⟨u,v−tu⟩=0.

Solution. Linearity gives ⟨u,v⟩−t⟨u,u⟩=0. Substituting ⟨u,u⟩=1 gives t=⟨u,v⟩.
-/

theorem s34Coefficient {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (t : ℝ) (h : ‖u‖ = 1) (k : inner ℝ u (v-t • u) = 0) :
    t = inner ℝ u v := by
  rw [inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h] at k
  linarith

/-!
Exercise. For a thin real QR factorization with orthonormal columns prove AᵀA=RᵀR.

Hint. Move the transposition through the product.

Solution. Expanding gives RᵀQᵀQR. The middle product is the n by n identity even if Q is
rectangular. Removing it gives RᵀR.
-/

theorem s34Gram {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (R : Matrix n n ℝ) (h : Qᵀ*Q = 1) :
    (Q*R)ᵀ*(Q*R) = Rᵀ*R := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ Q, h, one_mul]

/-!
### Workshop 41 · Orthonormal lists and Gram–Schmidt

How can a skew coordinate system be straightened while keeping each successive span
unchanged? The key is to remove components in directions already chosen.

Definition. An orthonormal list consists of unit vectors perpendicular in pairs.
Gram–Schmidt subtracts the components along earlier unit vectors and divides the resulting
residual by its length.

At stage j the new residual differs from vⱼ by a combination of older directions.
Subtracting these terms preserves the span in both directions. The residual is perpendicular
to every old direction because each corresponding coefficient was chosen to cancel its
pairing.

Reading note. A zero residual means the input lies in the span already constructed.
Independent inputs exclude this possibility, so normalization is legitimate at every step.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If ‖e‖ = 1, the vector x−⟨e,x⟩e is perpendicular to e.

Proof. Pair the residual with e and distribute across the subtraction. Bilinearity gives
⟨e,x⟩−⟨e,x⟩⟨e,e⟩. The final self-pairing equals ‖e‖² = 1, so the two terms cancel exactly.
-/

theorem unitResidual (e x : H) (h : ‖e‖ = 1) :
    ⟪e, x-⟪e, x⟫ • e⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [h]

/-!
Theorem. For an independent finite list of real vectors, normalized Gram–Schmidt yields an
orthonormal list with the same span.

Proof. Proceed by induction. Subtracting the earlier projections makes the new residual
perpendicular to the earlier unit vectors. Dependence would follow if it vanished. Normalize
it. The triangular subtraction and nonzero rescaling preserve each successive span,
including the final one.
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
Example. For a unit vector e perpendicular to z, removing the e component from 3e+z leaves
exactly z.

Proof. The pairing of e with 3e+z is three times its squared norm plus zero, hence three.
Subtracting 3e from the original sum leaves z.
-/

theorem removeThreeCopies (e z : H) (h : ‖e‖ = 1) (k : ⟪e, z⟫ = 0) :
    (3:ℝ) • e+z-⟪e, (3:ℝ) • e+z⟫ • e = z := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [h, k]

/-!
Exercise. Prove that an orthonormal family in a real inner product space is linearly
independent.

Hint. For the first exercise test a relation against each list member. For the second
compare the original and residual vectors before normalization.

Solution. Take a finite linear relation and pair its sum with any indexed vector in the
relation. Every other coefficient disappears by orthogonality. Unit length forces the
selected coefficient to vanish.
-/

theorem orthonormalIndependent {ι : Type} (u : ι → H) (h : Orthonormal ℝ u) :
    LinearIndependent ℝ u := by
  exact h.linearIndependent

/-!
Exercise. Prove that the unnormalized Gram–Schmidt residuals through index j span exactly
the original prefix, even for dependent input.

Hint. For the first exercise test a relation against each list member. For the second
compare the original and residual vectors before normalization.

Solution. Each residual is an original vector minus a combination of previous residuals.
Induction puts each residual inside the original prefix span. Solving this identity for the
original vector proves the reverse inclusion, even when some residuals vanish.
-/

theorem gramPrefix {r : ℕ} (v : Fin r → H) (j : Fin r) :
    Submodule.span ℝ (InnerProductSpace.gramSchmidt ℝ v '' Set.Iic j) =
      Submodule.span ℝ (v '' Set.Iic j) := by
  exact InnerProductSpace.span_gramSchmidt_Iic ℝ v j

end

/-!
Reading note. The finite list has type Fin r → H. Mathlib distinguishes the unnormalized
gramSchmidt residual from gramSchmidtNormed, which rescales each nonzero residual to length
one.
-/

/-!
### Workshop 42 · Coordinates and linear functionals

A linear functional assigns one number to a vector. Can all of its values be recovered by
measuring against a single fixed vector?

Definition. In a finite-dimensional real inner product space every linear functional is
continuous. Its representing vector y satisfies F(x) = ⟨y,x⟩ for every x. This is the
finite-dimensional Riesz representation theorem.

If e₁ through eₙ is an orthonormal basis, the values F(eᵢ) are the coordinates of the
desired vector. Inserting that vector into the inner product reconstructs F on each basis
vector and therefore on all finite linear combinations.

Reading note. For complex scalars these lessons use Mathlib’s convention that the second
argument is linear. Switching conventions changes where conjugation enters the coordinate
formula.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a finite orthonormal basis b of a real inner product space, x equals the sum of
⟨bᵢ,x⟩bᵢ.

Proof. Expand x in b and pair with bᵢ. Orthogonality eliminates all terms except the ith,
and the self-pairing equals one. This identifies every coefficient in the expansion.
-/

theorem orthogonalCoordinates {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (x : H) :
    ∑ i, ⟪b i, x⟫ • b i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

/-!
Theorem. On a finite-dimensional real inner product space, every linear functional F has a
unique vector y representing it by F(x) = ⟨y,x⟩.

Proof. Choose an orthonormal basis and sum F(bᵢ)bᵢ over it. Pairing this sum with x gives F
applied to the coordinate expansion of x. For uniqueness, the difference between two
representatives is orthogonal to itself and hence zero.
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
Example. The real functional on pairs given by 2x−3y is the dot product with (2,−3).

Proof. The standard coordinate directions have functional values 2 and −3. Their weighted
sum is (2,−3). The dot product with (x,y) is 2x+(−3)y, exactly the proposed functional.
-/

theorem planarFunctional (x y : ℝ) : 2*x-3*y =
    ⟪(WithLp.toLp 2 ![(2:ℝ), -3] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![x, y]⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

/-!
Exercise. Show that if ⟨u,x⟩ = ⟨v,x⟩ for every x in a real inner product space, then u = v.

Hint. For the first exercise test the difference of the representing vectors. For the second
expand x in orthonormal coordinates and pair with x.

Solution. Subtract the two pairings and insert x = u−v. The resulting self-pairing of u−v
vanishes. Positive definiteness makes the difference zero, so the two vectors agree.
-/

theorem equalMeasurements (u v : H) (h : ∀ x : H, ⟪u, x⟫ = ⟪v, x⟫) :
    u = v := by
  exact ext_inner_right ℝ h

/-!
Exercise. Show that the sum of squared real coordinates in a finite orthonormal basis equals
the squared norm.

Hint. For the first exercise test the difference of the representing vectors. For the second
expand x in orthonormal coordinates and pair with x.

Solution. Pair the expansion of x with x. Distribute across its finite sum, moving each real
coefficient outside. Each coefficient meets an identical inner product, producing its
square.
-/

theorem finiteParseval {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (x : H) :
    ∑ i, ⟪b i, x⟫^2 = ‖x‖^2 := by
  have h := congrArg (fun z : H => ⟪z, x⟫) (orthogonalCoordinates b x)
  simpa only [sum_inner, real_inner_smul_left, pow_two,
    real_inner_self_eq_norm_sq] using h

end

/-!
Reading note. A linear functional is written H →ₗ\[ℝ\] ℝ. The conversion
toContinuousLinearMap is available here because the domain is finite dimensional. The
inverse of toDual supplies a representative.
-/

/-!
### Workshop 52 · QR and Cholesky factorizations

An orthonormal basis adapted to a list of columns can simplify the entire matrix. Why do the
coefficients below the diagonal disappear?

Definition. For square real data, QR represents each column in an orthonormal basis Q with
upper triangular coefficient matrix R. Cholesky seeks a triangular factor R with A = RᵀR for
a positive definite A.

A zero residual means the column already lies in the preceding span. When completing the
orthogonal family, add missing directions perpendicular to all nonzero residuals. Every
column remains a combination of directions with indices no larger than its own.

Reading note. A dependent input column produces a zero Gram–Schmidt residual. A completed
orthonormal basis still yields a triangular coefficient matrix, although R may then be
singular.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For real columns v and an orthonormal basis b with the same finite indexing, the
coefficients ⟨bᵢ,vⱼ⟩ reconstruct column j.

Proof. Apply the orthonormal coordinate expansion separately to vⱼ. Pairing with each basis
vector reads off that coordinate, and weighting the basis vectors by those numbers
reconstructs the column.
-/

theorem qrExpansion {r : ℕ} (b : OrthonormalBasis (Fin r) ℝ H)
    (v : Fin r → H) (j : Fin r) :
    ∑ i, ⟪b i, v j⟫ • b i = v j := by
  exact orthogonalCoordinates b (v j)

/-!
Theorem. For r real vectors in dimension r, an orthonormal basis exists in which column i
has zero coefficients at all later indices j > i.

Proof. Run Gram–Schmidt in column order. Keep the nonzero normalized residuals at their
original indices. Fill discarded positions by completing these vectors to an orthonormal
basis. Each original column belongs to the span of retained residuals through its own index,
hence has no later component.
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
Example. With orthonormal directions e,f, find the coefficients of the second column 2e+5f
along these directions.

Proof. Pairing with e gives 2⟨e,e⟩+5⟨e,f⟩ = 2. Pairing with f kills the first term instead,
leaving 5. Thus the second column of R is (2,5).
-/

theorem qrColumnExample (e f : H) (u : ‖e‖ = 1) (v : ‖f‖ = 1)
    (h : ⟪e, f⟫ = 0) :
    ⟪e, (2:ℝ) • e+(5:ℝ) • f⟫ = 2 ∧ ⟪f, (2:ℝ) • e+(5:ℝ) • f⟫ = 5 := by
  have k : ⟪f, e⟫ = 0 := (real_inner_comm _ _).trans h
  simp [inner_add_right, real_inner_smul_right, u, v, h, k]

/-!
Exercise. For real square matrices Q,R satisfying QᵀQ = I, prove (QR)ᵀ(QR) = RᵀR.

Hint. For the first exercise substitute QR into the Gram product. For the second multiply
the proposed triangular factor by its transpose in the specified order.

Solution. Transpose the product and reassociate the four factors so that Qᵀ and Q are
adjacent. Substitute the identity and simplify. No invertibility of R is needed.
-/

theorem qrGram {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (h : Qᵀ*Q = 1) : (Q*R)ᵀ*(Q*R) = Rᵀ*R := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
    h, Matrix.one_mul]

/-!
Exercise. Verify that the upper triangular matrix R with rows (2,1) and (0,3) satisfies RᵀR
= \[\[4,2\],\[2,10\]\].

Hint. For the first exercise substitute QR into the Gram product. For the second multiply
the proposed triangular factor by its transpose in the specified order.

Solution. The diagonal entries of the Gram matrix are the squared column lengths, 4 and 1+9
= 10. The two off-diagonal entries are the column dot product 2.
-/

theorem choleskyPlane :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;0,3]
    Rᵀ * R = !![4,2;2,10] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end

/-!
Reading note. The equality h matches the ambient dimension to the number of columns. A
coordinate of v i along the later basis vector b j vanishes when i < j.
-/

/-!
## 35. Least squares and normal equations

[Read chapter 35](books/LinearAlgebra.pdf#page=164)

Prerequisites. 18 · Four subspaces and products • 33 · Projection and best approximation •
34 · Gram–Schmidt and QR.

When A has m rows and n columns with m>n, the system is overdetermined. Even with
inconsistent data b one can minimize ‖b−Ax‖². Project b onto im A by using an orthonormal
basis of the column space. Its projection equals Ax for some x, so a minimizer exists. The
residual r=b−Ax is perpendicular to every column exactly when Aᵀr=0, giving the normal
equations AᵀAx=Aᵀb. These equations suffice by the nearest-point theorem. Conversely a
minimizer must give the unique projected point.

Example. The matrix with rows (1,2),(2,4) has rank one. Its Gram matrix has rows
(5,10),(10,20), again rank one.
-/

theorem s35Example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,2;2,4]
    Aᵀ*A = !![5,10;10,20] ∧ (Aᵀ*A).rank = A.rank ∧
    A = Matrix.vecMulVec ![1,2] ![1,2] := by
  dsimp only
  refine ⟨?_, Matrix.rank_transpose_mul_self _, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec]

/-!
Theorem. For every real matrix A, rank(AᵀA) = rank A.

Proof. AᵀA is n by n. If Ax=0 then AᵀAx=0. Conversely AᵀAx=0 gives 0=xᵀAᵀAx=‖Ax‖², hence
Ax=0. By rank–nullity both ranks equal n minus the same nullity. The fitted vector is
unique, but the coefficients are unique only with full column rank. Otherwise adding any
kernel vector preserves the fit. Minimum coefficient norm selects one of these minimizers.
For positive weights wᵢ, replacing each row and observation by √wᵢ times itself minimizes ∑
wᵢrᵢ². In unweighted regression with full column rank, the fitted vector is Hb with
H=A(AᵀA)⁻¹Aᵀ by the normal equations. The diagonal entry Hᵢᵢ measures the change in fitted
observation i per unit change in bᵢ, while rᵢ records its discrepancy.
-/

section
variable {m n : Type} [Fintype m] [Fintype n]

theorem gramRank (A : Matrix m n ℝ) : (Aᵀ * A).rank = A.rank := by
  exact Matrix.rank_transpose_mul_self A

end

/-!
Scope. The real Gram matrix retains the rank of the rectangular factor. The kernel identity
underlies this equality. Forming a Gram matrix can square the spectral condition number.
Exact rank preservation does not imply numerical stability.

### Problems
-/

/-!
Exercise. Find the least-squares constant fitting observations 1, 2 and 6.

Hint. Forming a Gram matrix can square the spectral condition number. Exact rank
preservation does not imply numerical stability.

Solution. The design column is all ones. The normal equation is 3c = 9, so c = 3. The
residuals −2, −1 and 3 sum to zero.
-/

theorem s35Constant (c : ℝ) :
    (1-c)^2+(2-c)^2+(6-c)^2 ≤ 14 ↔ c = 3 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (c-3)]
  · rintro rfl
    norm_num

/-!
Exercise. Check the residual sum for the constant fit to 1, 2 and 6.

Hint. Subtract 3 from each observation.

Solution. The residual vector (−2,−1,3) pairs to zero with the all-ones design column.
-/

theorem s35ResidualSum : ((1:ℝ)-3) + (2-3) + (6-3) = 0 := by
  norm_num

/-!
Exercise. Fit a constant to 1 and 5 with weights 3 and 1. Find the minimizer and value.

Hint. Complete the square in the weighted loss.

Solution. The loss is 3(1−c)²+(5−c)²=12+4(c−2)². Its minimum is 12, attained only at 2.
-/

theorem s35Weighted (c : ℝ) : 3*(1-c)^2+(5-c)^2 ≤ 12 ↔ c = 2 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (c-2)]
  · rintro rfl
    norm_num

/-!
Exercise. Show why changing coefficients along a kernel direction leaves the fitted vector
unchanged.

Hint. Use additivity of matrix multiplication by a vector.

Solution. If Av=0 then A(x+v)=Ax+Av=Ax. Therefore the residuals and every weighted loss are
identical.
-/

theorem s35SameFit {m n : Type} [Fintype n] (A : Matrix m n ℝ)
    (x v : n → ℝ) (h : A *ᵥ v = 0) : A *ᵥ (x+v) = A *ᵥ x := by
  rw [Matrix.mulVec_add, h, add_zero]

/-!
### Workshop 44 · Nearest points and least squares

Many inconsistent systems ask for the closest attainable output. Why can walking within the
output space never improve on the perpendicular projection?

Definition. For a linear map A, least squares minimizes ‖b−Ax‖. The pseudoinverse picks the
minimum-norm input among such minimizers. In finite dimensions the closest output is the
projection onto the range.

Split x−y at the projected point. The first piece leaves the subspace perpendicularly and
the second stays inside. Their squared lengths add. This also shows that equality of the two
fitting errors forces y to be the projection.

Reading note. A unique closest output can have many preimages. They differ by kernel
vectors. The minimum-norm choice is the one perpendicular to the kernel.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For finite-dimensional real S, the projection residual x−Px is perpendicular to any y
in S.

Proof. The residual lies in Sᗮ. Its pairing with every member of S therefore vanishes by the
definition of the orthogonal complement and symmetry of the real inner product.
-/

theorem projectionResidualPair (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ⟪x-S.starProjection x, y⟫ = 0 := by
  exact Submodule.starProjection_inner_eq_zero x y hy

/-!
Theorem. For y in a finite-dimensional real subspace S, ‖x−y‖² equals ‖x−Px‖² plus ‖Px−y‖².

Proof. Write x−y as (x−Px)+(Px−y). The second vector lies in S by closure under subtraction.
The first is perpendicular to S, so the cross term in the norm expansion vanishes.
-/

theorem projectionErrorSplit (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ‖x-y‖^2 =
    ‖x-S.starProjection x‖^2 + ‖S.starProjection x-y‖^2 := by
  have h := projectionResidualPair S x _ (S.sub_mem (projectionRange S x) hy)
  simpa only [sub_add_sub_cancel, h, mul_zero, add_zero] using
    expandNormSum (x-S.starProjection x) (S.starProjection x-y)

/-!
Example. Fitting a single real number t to the observations 2 and 6 gives squared loss
8+2(t−4)².

Proof. The residuals are 2−t and 6−t. Their squares sum to 2t²−16t+40. Completing the square
gives 8+2(t−4)², exposing a minimum at the sample mean four.
-/

theorem fitConstantPair (t : ℝ) : (2-t)^2 + (6-t)^2 = 8+2*(t-4)^2 := by
  ring

/-!
Exercise. For any y in finite-dimensional S, show ‖x−Px‖ ≤ ‖x−y‖.

Hint. For the first exercise discard one squared norm. For the second separate the
coordinates into a visible coordinate and a free one.

Solution. The squared distance to y equals the squared projection error plus the nonnegative
term ‖Px−y‖². The inequality for the distances follows by nonnegativity of norms.
-/

theorem projectionNearest (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ‖x-S.starProjection x‖ ≤ ‖x-y‖ := by
  nlinarith [projectionErrorSplit S x y hy, sq_nonneg ‖S.starProjection x-y‖,
    norm_nonneg (x-y)]

/-!
Exercise. Among preimages (b,t) of b under the first-coordinate map, show squared length is
minimal exactly when t = 0.

Hint. For the first exercise discard one squared norm. For the second separate the
coordinates into a visible coordinate and a free one.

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

end

/-!
Reading note. The explicit hypothesis hy puts the competitor inside S. In the proof
S.sub\_mem uses closure under subtraction to put the projected point minus the competitor
there as well.
-/

/-!
## 36. Adjoints and unitary maps

[Read chapter 36](books/LinearAlgebra.pdf#page=167)

Prerequisites. 20 · Duality and annihilators • 31 · Inner products and inequalities.

A linear functional f in a finite-dimensional complex inner product space has the form
f(x)=⟨u,x⟩. Indeed in an orthonormal basis eⱼ choose u with coordinates conj(f(eⱼ)) and
expand x. If two vectors represent f, pairing their difference with itself proves equality.
This is the finite Riesz correspondence. Applying it to x ↦ ⟨y,Ax⟩ defines the adjoint A∗ by
⟨A∗y,x⟩=⟨y,Ax⟩. In orthonormal coordinates it has matrix Aᴴ with entries conj(Aⱼᵢ), reducing
to Aᵀ over the reals. The dual map acts on functionals by composition and needs no inner
product.

Example. For the row A = \[1 i\], Aᴴ is the column (1,−i)ᵀ and AAᴴ equals 2.
-/

theorem s36Example : (1:ℂ)*1 + Complex.I * (-Complex.I) = 2 := by
  rw [mul_neg, Complex.I_mul_I]
  norm_num

/-!
Theorem. For compatible complex matrices, (AB)ᴴ = BᴴAᴴ, where H denotes conjugate transpose.

Proof. For A of size m by n and B of size n by p, entry (j,i) of (AB)ᴴ is conj(∑ₖ AᵢₖBₖⱼ)=∑ₖ
conj(Bₖⱼ)conj(Aᵢₖ). Conjugation preserves sums and products, and the scalars commute. The
resulting entry belongs to BᴴAᴴ. Transposing and conjugating twice returns A. A square
operator is self-adjoint when A∗=A, normal when A∗A=AA∗, and unitary when A∗A=AA∗=I. A
unitary preserves inner products since ⟨Ux,Uy⟩=⟨x,U∗Uy⟩=⟨x,y⟩. In particular it preserves
lengths, even though its eigenvalues can be nonreal.
-/

section
variable {m n p : Type} [Fintype n]

theorem adjointReverse (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A*B)ᴴ = Bᴴ * Aᴴ := by
  exact Matrix.conjTranspose_mul A B

end

/-!
Scope. Conjugation is essential over complex scalars. The shared summation index is finite.
A complex transpose alone does not generally preserve lengths. Test the one-dimensional
multiplier i.

### Problems
-/

/-!
Exercise. Is diag(i,−1) unitary? Is it self-adjoint?

Hint. A complex transpose alone does not generally preserve lengths. Test the
one-dimensional multiplier i.

Solution. Its adjoint is diag(−i,−1), giving identity when multiplied by the original. It is
unitary but differs from its adjoint.
-/

theorem s36Unitary :
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-1]
    Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ Uᴴ ≠ U := by
  dsimp only
  have h : (!![Complex.I,0;0,-1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      !![Complex.I,0;0,-1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h, mul_eq_one_comm.mp h, ?_⟩
  intro k
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) k
  norm_num at e

/-!
Exercise. Check that conjugate transposition is an involution for rectangular complex
matrices.

Hint. Take two conjugates of the same scalar entry.

Solution. The two transpositions restore the index order, and conjugating the entry twice
restores its value.
-/

theorem s36Twice {m n : Type} (A : Matrix m n ℂ) : Aᴴᴴ = A := by
  exact Matrix.conjTranspose_conjTranspose A

/-!
Exercise. Show that AᴴA is self-adjoint for a rectangular complex matrix.

Hint. Reverse the order while taking the adjoint.

Solution. Taking the adjoint gives Aᴴ(Aᴴ)ᴴ=AᴴA because taking two adjoints restores A.
-/

theorem s36Gram {m n : Type} [Fintype m] (A : Matrix m n ℂ) :
    (Aᴴ*A)ᴴ = Aᴴ*A := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-!
Exercise. Prove that a product of complex unitary matrices has a left inverse equal to its
adjoint.

Hint. Cancel the inner pair first.

Solution. For UᴴU=VᴴV=I, one gets (UV)ᴴUV=Vᴴ(UᴴU)V=VᴴV=I.
-/

theorem s36Product {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (h : Uᴴ*U = 1) (k : Vᴴ*V = 1) :
    (U*V)ᴴ*(U*V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U, h, one_mul, k]

/-!
### Workshop 45 · Adjoints as transported measurements

A linear transformation acts on vectors, and a measuring device pairs its outputs with a
test vector. Can that measurement be performed before the transformation instead?

Definition. The adjoint A∗ of a map A between finite-dimensional inner product spaces
satisfies ⟨A∗y,x⟩ = ⟨y,Ax⟩. The examples below use real operators on one space, where an
orthonormal matrix representation turns the adjoint into a transpose.

A measurement on the output of AB is first moved through A, then through B. That order is
forced by the evaluation rule for composition. Testing against every x identifies the
resulting vector uniquely by nondegeneracy.

Reading note. For complex spaces replace transpose by conjugate transpose. In an arbitrary
basis the inner product also contributes a Gram matrix, so a plain transpose can fail.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a real operator A in finite dimensions, ⟨A∗y,x⟩ equals ⟨y,Ax⟩.

Proof. Fix y and consider the functional sending x to ⟨y,Ax⟩. Its unique representing vector
is A∗y by construction. Pairing that vector with x gives the equality.
-/

theorem adjointPair [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H)
    (x y : H) : ⟪LinearMap.adjoint A y, x⟫ = ⟪y, A x⟫ := by
  exact LinearMap.adjoint_inner_left A x y

/-!
Theorem. For real finite-dimensional operators A,B, the adjoint of AB is B∗A∗.

Proof. For arbitrary y,x, pair y with A(Bx). Moving A across gives ⟨A∗y,Bx⟩. Moving B across
gives ⟨B∗A∗y,x⟩. This identifies the adjoint of AB by uniqueness of the representing vector.
-/

theorem adjointReverses [FiniteDimensional ℝ H] (A B : H →ₗ[ℝ] H) :
    LinearMap.adjoint (A.comp B) =
      (LinearMap.adjoint B).comp (LinearMap.adjoint A) := by
  exact LinearMap.adjoint_comp A B

/-!
Example. For the shear (x,y) ↦ (x+2y,y), moving the test pair (u,v) to the input gives
(u,2u+v).

Proof. The measured output is u(x+2y)+vy. Collect the coefficients of x and y separately.
They are u and 2u+v, yielding the claimed input pairing for all four coordinates.
-/

theorem shearMeasurement (x y u v : ℝ) :
    u*(x+2*y)+v*y = u*x+(2*u+v)*y := by
  ring

/-!
Exercise. Prove that taking the adjoint twice returns the original real finite-dimensional
operator.

Hint. For the first exercise move both stars across a pairing. For the second take the
measurement of an unchanged input.

Solution. The pairing of A∗∗x with y is the pairing of x with A∗y. By the defining identity
this equals the pairing of Ax with y. Every test vector gives agreement.
-/

theorem adjointTwice [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    LinearMap.adjoint (LinearMap.adjoint A) = A := by
  exact LinearMap.adjoint_adjoint A

/-!
Exercise. Determine the adjoint of the identity on a finite-dimensional real inner product
space.

Hint. For the first exercise move both stars across a pairing. For the second take the
measurement of an unchanged input.

Solution. The identity leaves each vector unchanged. Both sides of the adjoint relation
therefore reduce to the same original pairing. Uniqueness gives the identity as its own
adjoint.
-/

theorem identityAdjoint [FiniteDimensional ℝ H] :
    LinearMap.adjoint (LinearMap.id : H →ₗ[ℝ] H) = LinearMap.id := by
  exact LinearMap.adjoint_id

end

/-!
Reading note. The expression A.comp B applies B first. The notation LinearMap.adjoint A uses
finite-dimensionality to turn each output functional into a vector of the input space.
-/

/-!
### Workshop 51 · Isometries and unitary maps

An isometry leaves every vector length unchanged. Can it alter the angle between two nonzero
vectors, or conceal a nontrivial kernel?

Definition. A linear isometry preserves every norm. A surjective linear isometry is
orthogonal over the reals and unitary over the complex numbers. Its inverse reverses the
transformation while also preserving lengths.

Preserving all lengths preserves the lengths of sums and differences. The real polarization
identity therefore recovers every pairing. Transport one copy of U through the pairing and
test against arbitrary vectors to recover the identity operator.

Reading note. An isometric embedding can miss points of the target. For instance, including
a line as the first axis in a plane preserves distances but is not onto.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. A real linear isometry of a space into itself preserves all inner products.

Proof. Recover ⟨Ux,Uy⟩ by subtracting squared lengths of Ux+Uy and Ux−Uy, then dividing by
four. Linearity and norm preservation turn these into the corresponding quantities for x and
y.
-/

theorem isometryPair (U : H →ₗᵢ[ℝ] H) (x y : H) :
    ⟪U x, U y⟫ = ⟪x, y⟫ := by
  exact U.inner_map_map x y

/-!
Theorem. A bounded linear map U on a real Hilbert space preserves every length iff U∗U = I.

Proof. Preserved lengths give preserved pairings by polarization. Moving the first operator
through the pairing gives ⟨x,U∗Uy⟩ = ⟨x,y⟩ for all x,y, forcing U∗U = I. Conversely this
identity gives equal squared lengths by taking y = x.
-/

theorem isometryAdjointTest [CompleteSpace H] (U : H →L[ℝ] H) :
    (∀ x, ‖U x‖ = ‖x‖) ↔ (ContinuousLinearMap.adjoint U).comp U = 1 := by
  exact ContinuousLinearMap.norm_map_iff_adjoint_comp_self U

/-!
Example. Verify norm preservation for the plane rotation (x,y) ↦ ((3x−4y)/5,(4x+3y)/5) by
comparing squared norms.

Proof. Expand the squared coordinates. The mixed terms cancel, leaving (9+16)x²/25 plus
(16+9)y²/25. This gives the original squared norm x²+y² for every pair.
-/

theorem planeRotationEnergy (x y : ℝ) :
    ((3*x-4*y)/5)^2 + ((4*x+3*y)/5)^2 = x^2+y^2 := by
  ring

/-!
Exercise. Prove that a real linear isometry preserves the distance between any two inputs.

Hint. For the first exercise apply the isometry to a difference. For the second compare the
defining adjoint equation with the inverse relation.

Solution. The image difference Ux−Uy is U(x−y) by linearity. The norm of this vector equals
‖x−y‖ by the defining property of the isometry.
-/

theorem isometryDistance (U : H →ₗᵢ[ℝ] H) (x y : H) :
    ‖U x-U y‖ = ‖x-y‖ := by
  rw [← map_sub, U.norm_map]

/-!
Exercise. Prove that the adjoint of a surjective linear isometry U of a real Hilbert space
is its inverse.

Hint. For the first exercise apply the isometry to a difference. For the second compare the
defining adjoint equation with the inverse relation.

Solution. Every y can be written Uv with v = U⁻¹y. Then ⟨Ux,y⟩ = ⟨Ux,Uv⟩ = ⟨x,v⟩. The
defining property uniquely identifies U⁻¹ as the adjoint.
-/

theorem unitaryInverseAdjoint [CompleteSpace H] (U : H ≃ₗᵢ[ℝ] H) :
    ContinuousLinearMap.adjoint (U.toContinuousLinearEquiv : H →L[ℝ] H) =
      (U.symm.toContinuousLinearEquiv : H →L[ℝ] H) := by
  exact U.adjoint_eq_symm

end

/-!
Reading note. LinearIsometry encodes length preservation, while LinearIsometryEquiv also
includes an inverse. The main criterion starts from a continuous linear map and recognizes
when it preserves lengths.
-/

/-!
## 37. The finite spectral theorem

[Read chapter 37](books/LinearAlgebra.pdf#page=171)

Prerequisites. 25 · Eigenvectors and invariant lines • 34 · Gram–Schmidt and QR • 36 ·
Adjoints and unitary maps.

A real symmetric map satisfies ⟨Tx,y⟩=⟨x,Ty⟩. Its complex counterpart is Hermitian. The
spectral theorem gives an orthonormal eigenbasis and therefore T=∑ aPₐ, with Pₐ the
orthogonal projection onto the a-eigenspace. The formula follows by testing on each basis
vector. An orthonormal eigenbasis is stronger than real eigenvalues alone. For instance the
upper triangular matrix with rows (1,1),(0,1) has only eigenvalue 1 and just one eigenline.

Example. Rows (2,1),(1,2) give orthogonal eigenvectors (1,1),(1,−1) with eigenvalues 3 and
1.
-/

theorem s37Example :
    (((2:ℝ)+1, (1:ℝ)+2) = (3,3)) ∧
    (((2:ℝ)-1, (1:ℝ)-2) = (1,-1)) ∧ (1:ℝ)*1 + 1*(-1) = 0 := by
  norm_num

/-!
Theorem. A symmetric endomorphism T of a finite-dimensional real inner product space admits
an orthonormal basis of eigenvectors.

Proof. Induct on real dimension, starting with the empty basis. In positive dimension
orthonormal coordinates identify the unit sphere with a closed bounded subset of a
finite-dimensional Euclidean space, hence compact by Heine–Borel. The continuous quadratic
function ⟨Tx,x⟩ therefore attains a maximum a there at u. For y ⊥ u, substitute
(u+ty)/‖u+ty‖ and multiply by the positive denominator 1+t²‖y‖². Symmetry gives
2t⟨Tu,y⟩+t²(⟨Ty,y⟩−a‖y‖²) ≤ 0. Dividing by t>0 and then taking t to zero gives ⟨Tu,y⟩ ≤ 0.
Using −y gives the opposite inequality. Hence Tu=au. For y ⊥ u, ⟨Ty,u⟩=⟨y,Tu⟩=0, so the
restriction to u⊥ is symmetric. Induction supplies its orthonormal eigenbasis, to which we
add u. Over the complex numbers the fundamental theorem of algebra gives an eigenvector in
each positive dimension. Normalize it, extend to an orthonormal basis and triangularize the
remaining diagonal block by induction. This is Schur triangularization. For a normal
triangular matrix the first row and column have equal squared lengths by normality, forcing
every off-diagonal entry of the first row to vanish. The remaining block is normal.
Repeating proves diagonalization. A Hermitian matrix is normal and its diagonal entries in
this basis are real.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem spectralBasis [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ H)) ℝ H, ∀ i,
      ∃ a : ℝ, Module.End.HasEigenvector T a (b i) := by
  refine ⟨h.eigenvectorBasis rfl, fun i => ?_⟩
  exact ⟨h.eigenvalues rfl i, h.hasEigenvector_eigenvectorBasis rfl i⟩

end

/-!
Scope. Symmetry and finite real dimension supply an entire orthonormal eigenbasis, including
repeated eigenvalues. A real matrix can have only real eigenvalues and still lack an
orthonormal eigenbasis. Check symmetry separately.

### Problems
-/

/-!
Exercise. Diagonalize the real matrix with rows (0,2),(2,0) orthogonally.

Hint. A real matrix can have only real eigenvalues and still lack an orthonormal eigenbasis.
Check symmetry separately.

Solution. Use Q with columns (1,1)/√2 and (1,−1)/√2. Direct multiplication gives QᵀAQ =
diag(2,−2).
-/

theorem s37Diagonalize :
    let a := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![a,a;a,-a]
    Qᵀ*Q = 1 ∧ Qᵀ*!![0,2;2,0]*Q = !![2,0;0,-2] := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]
  dsimp only
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    nlinarith

/-!
Exercise. For the symmetric matrix with rows (2,1),(1,2), compute the eigenvalue on (1,−1).

Hint. Inspect both row products.

Solution. The products are 1 and −1, reproducing the vector. The eigenvalue is 1.
-/

theorem s37Difference :
    ((2:ℝ)*1 + 1*(-1), (1:ℝ)*1 + 2*(-1)) = (1,-1) := by
  norm_num

/-!
Exercise. Prove that the orthogonal complement of a real symmetric operator’s eigenline is
invariant.

Hint. Move T to the other inner-product slot.

Solution. If Tu=au and ⟨x,u⟩=0, then ⟨Tx,u⟩=⟨x,Tu⟩=a⟨x,u⟩=0.
-/

theorem s37Invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) (u x : H) (a : ℝ)
    (k : T u = a • u) (e : inner ℝ x u = 0) : inner ℝ (T x) u = 0 := by
  rw [h x u, k, real_inner_smul_right, e, mul_zero]

/-!
Exercise. Prove that eigenvectors for distinct eigenvalues of a real symmetric map are
perpendicular.

Hint. Evaluate ⟨Tx,y⟩ using the two eigenvector equations.

Solution. Symmetry equates a⟨x,y⟩ with b⟨x,y⟩. Since a−b is nonzero, cancelling it proves
orthogonality.
-/

theorem s37Distinct {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) (x y : H) (a b : ℝ)
    (p : T x = a • x) (q : T y = b • y) (k : a ≠ b) :
    inner ℝ x y = 0 := by
  have e := h x y
  rw [p, q, real_inner_smul_left, real_inner_smul_right] at e
  have z : (a-b)*inner ℝ x y = 0 := by rw [sub_mul, e, sub_self]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr k)

/-!
### Workshop 46 · Self-adjoint and normal operators

A rotation is rarely its own transpose. Yet applying a rotation and then its transpose works
in either order. Which larger class of operators shares this behavior?

Definition. A real or complex operator T is self-adjoint when T∗ = T, and normal when T∗T =
TT∗. The norm characterization below works for bounded operators on a real Hilbert space,
including every finite-dimensional real case.

For this real Hilbert space argument the difference D = T∗T−TT∗ is self-adjoint. If ⟨x,Dx⟩
vanishes for every x, expand the same expression at x+y and subtract the two diagonal
expressions. The remaining pairing 2⟨x,Dy⟩ vanishes, forcing D = 0.

Reading note. Pointwise equality ‖Tx‖ = ‖T∗x‖ is stronger than equality of the operator
norms. The latter holds for every bounded operator on a Hilbert space.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every self-adjoint bounded operator on a real Hilbert space is normal.

Proof. Replace T∗ by T in the products T∗T and TT∗. Both products now equal T², so they
commute exactly as the normality condition requires.
-/

theorem selfAdjointNormal [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsSelfAdjoint T) : IsStarNormal T := by
  exact h.isStarNormal

/-!
Theorem. A bounded operator on a real Hilbert space is normal exactly when T and T∗ give
equal lengths on every vector.

Proof. Moving an adjoint across the pairing identifies the squared lengths with ⟨x,T∗Tx⟩ and
⟨x,TT∗x⟩. Equality follows from normality. Conversely their difference gives a self-adjoint
operator with zero quadratic form. Polarization forces that operator to vanish.
-/

theorem normalNormTest [CompleteSpace H] (T : H →L[ℝ] H) :
    IsStarNormal T ↔ ∀ x, ‖T x‖ = ‖ContinuousLinearMap.adjoint T x‖ := by
  exact ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint

/-!
Example. For the shear (x,y) ↦ (x+2y,y), the squared lengths of the image and transpose
image of (1,0) differ.

Proof. The shear fixes (1,0), giving squared length one. Its transpose sends (1,0) to (1,2),
giving five. This single input violates the norm condition for normality.
-/

theorem shearNormMismatch : (1+2*0 : ℝ)^2 + 0^2 ≠ 1^2 + (2*1+0)^2 := by
  norm_num

/-!
Exercise. If T is a normal bounded operator on a real Hilbert space, show T∗x = 0 iff Tx =
0.

Hint. For the first exercise compare the two image lengths with zero. For the second move T
across the perpendicularity condition.

Solution. The two vectors have equal norms by the normality test. One is zero precisely when
its norm vanishes. The same condition therefore holds for the other.
-/

theorem normalKernels [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsStarNormal T) (x : H) :
    ContinuousLinearMap.adjoint T x = 0 ↔ T x = 0 := by
  exact ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff h x

/-!
Exercise. Prove that the orthogonal complement of the range of a bounded normal real Hilbert
space operator T equals its kernel.

Hint. For the first exercise compare the two image lengths with zero. For the second move T
across the perpendicularity condition.

Solution. A vector y is perpendicular to every Tx precisely when T∗y pairs to zero with
every x. Thus the complement is the kernel of T∗. Normality identifies this with the kernel
of T.
-/

theorem normalRangePerp [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsStarNormal T) :
    (LinearMap.range T.toLinearMap)ᗮ = LinearMap.ker T.toLinearMap := by
  exact ContinuousLinearMap.IsStarNormal.orthogonal_range h

end

/-!
Reading note. H →L\[ℝ\] H denotes a continuous linear operator. CompleteSpace H ensures that
each bounded operator has an adjoint, even when no finite dimension is assumed.
-/

/-!
### Workshop 47 · The real spectral theorem

A symmetric matrix can mix coordinates in the standard basis. Can we rotate the coordinate
axes so that it merely scales each one?

Definition. A real operator T is symmetric when ⟨Tx,y⟩ = ⟨x,Ty⟩ for all x,y. In finite
dimensions the real spectral theorem provides an orthonormal basis of eigenvectors.

At a maximizing unit vector u, test the Rayleigh quotient ⟨Tw,w⟩/‖w‖² at w = u+tv with v
perpendicular to u. Its derivative at zero is 2⟨Tu,v⟩. This must vanish, so Tu lies on the
line through u. The remaining perpendicular space is invariant.

Reading note. Symmetry is crucial. A quarter turn in the real plane preserves every length,
yet has no real eigenvector because it sends every nonzero vector to a perpendicular
direction.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If a real symmetric operator sends x to ax and y to by with a ≠ b, then x and y are
orthogonal.

Proof. Move the operator across the inner product. The resulting equality is a⟨x,y⟩ =
b⟨x,y⟩. Subtract and use a−b ≠ 0 to conclude that the inner product vanishes.
-/

theorem distinctSymmetricModes (T : H →ₗ[ℝ] H) (h : T.IsSymmetric)
    (x y : H) (a b : ℝ) (ha : T x = a • x)
    (hb : T y = b • y) (k : a ≠ b) : ⟪x, y⟫ = 0 := by
  have e := h x y
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right] at e
  exact (mul_eq_zero.mp (show (a-b)*⟪x, y⟫ = 0 by
    rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr k)

/-!
Theorem. Every symmetric operator on a finite-dimensional real inner product space has an
orthonormal eigenbasis with real eigenvalues.

Proof. In positive dimension maximize ⟨Tx,x⟩ on the compact unit sphere. Varying the
maximizing vector in perpendicular directions shows it is an eigenvector. Symmetry preserves
its perpendicular complement. Induct on dimension there, then restore the first unit vector.
The zero space uses the empty basis.
-/

theorem realSpectralBasis [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ H)) ℝ H,
      ∃ d : Fin (finrank ℝ H) → ℝ, ∀ i, T (b i) = d i • b i := by
  refine ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, fun i => ?_⟩
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    h.apply_eigenvectorBasis rfl i

/-!
Example. For the real matrix with rows (3,1) and (1,3), the vector (1,−1) is an eigenvector
of eigenvalue two.

Proof. Multiplication gives coordinates 3−1 = 2 and 1−3 = −2. The result is twice the
original vector. Its first coordinate is one, so the vector is nonzero.
-/

theorem symmetricPlaneMode : ((3*1+1*(-1), 1*1+3*(-1)) : ℝ × ℝ) =
    (2*1, 2*(-1)) ∧ ((1,-1) : ℝ × ℝ) ≠ 0 := by
  norm_num [Prod.ext_iff]

/-!
Exercise. Show that the perpendicular complement of any eigenspace of a symmetric real
operator is invariant.

Hint. For the first exercise move T through a pairing. For the second apply the spectral
conclusion to the span of all eigenspaces.

Solution. Take x perpendicular to the eigenspace and y inside it. Then ⟨y,Tx⟩ = ⟨Ty,x⟩ =
λ⟨y,x⟩ = 0. Thus Tx is perpendicular to every vector in the eigenspace.
-/

theorem symmetricComplement (T : H →ₗ[ℝ] H) (h : T.IsSymmetric)
    (a : ℝ) (x : H) (hx : x ∈ (Module.End.eigenspace T a)ᗮ) :
    T x ∈ (Module.End.eigenspace T a)ᗮ := by
  exact h.invariant_orthogonalComplement_eigenspace a x hx

/-!
Exercise. In the finite-dimensional real symmetric case, prove that the orthogonal
complement of the sum of all eigenspaces is zero.

Hint. For the first exercise move T through a pairing. For the second apply the spectral
conclusion to the span of all eigenspaces.

Solution. Each member of the orthonormal eigenbasis lies in one of the eigenspaces. Their
sum therefore contains a basis and is the whole space. A vector perpendicular to everything
is perpendicular to itself and vanishes.
-/

theorem noMissingModes [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] H)
    (h : T.IsSymmetric) : (⨆ a, Module.End.eigenspace T a)ᗮ = ⊥ := by
  exact h.orthogonalComplement_iSup_eigenspaces_eq_bot

end

/-!
Reading note. The natural number finrank ℝ H gives the size of the finite index type. The
proof uses the basis and the eigenvalue function attached to the same symmetry witness.
-/

/-!
### Workshop 48 · Complex spectral decompositions

Complex eigenvalues can occur even for rotations. Which additional property forces the
eigenvalues back onto the real axis while preserving orthogonal diagonalization?

Definition. For a complex inner product, this text pairs vectors conjugate-linearly in the
first slot and linearly in the second. A complex operator is Hermitian when ⟨Tx,y⟩ = ⟨x,Ty⟩
for all x,y. We prove its spectral theorem and then study commuting Hermitian pairs.

A normal matrix can be studied through the commuting Hermitian parts A = (T+T∗)/2 and B =
(T−T∗)/(2i). The joint eigenspaces in the second exercise explain why simultaneous
diagonalization is useful. On each, A+iB acts by a single complex scalar.

Reading note. A normal operator may have nonreal eigenvalues. The real-eigenvalue conclusion
in this lesson uses the stronger self-adjoint hypothesis. Multiplication by i illustrates
the distinction.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every eigenvalue of a complex Hermitian operator has imaginary part zero.

Proof. Choose a nonzero eigenvector x. Moving T from one argument to the other gives
conjugate(λ)‖x‖² = λ‖x‖². The squared length is positive, so λ equals its conjugate and has
zero imaginary part.
-/

theorem hermitianEigenvalueReal {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (h : T.IsSymmetric)
    (z : ℂ) (hz : Module.End.HasEigenvalue T z) : z.im = 0 := by
  exact Complex.conj_eq_iff_im.mp (h.conj_eigenvalue_eq_self hz)

/-!
Theorem. A Hermitian operator on a finite-dimensional complex inner product space has an
orthonormal eigenbasis with real eigenvalues.

Proof. In positive dimension the characteristic polynomial has a complex root. Normalize an
eigenvector for it. Its eigenvalue is real by the lemma. The perpendicular complement is
invariant by self-adjointness, so induction gives the remaining orthonormal eigenvectors,
ending with the empty basis.
-/

theorem complexHermitianBasis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      ∃ d : Fin (finrank ℂ E) → ℝ, ∀ i, T (b i) = (d i : ℂ) • b i := by
  exact ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl,
    h.apply_eigenvectorBasis rfl⟩

/-!
Example. The scalar i commutes with its conjugate, although that conjugate differs from i.

Proof. Conjugation sends i to −i. Multiplication in ℂ is commutative, so both products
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
Exercise. Show that a real scalar multiplying a complex vector in the first slot can move
outside the pairing unchanged.

Hint. For the first exercise conjugate a real scalar. For the second restrict one operator
to each eigenspace of the other.

Solution. Conjugate linearity ordinarily conjugates the first scalar. A real number embedded
into ℂ has zero imaginary part, so conjugation fixes it. This leaves precisely the original
scalar outside.
-/

theorem realScalarPairing {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) (a : ℝ) :
    inner ℂ ((a : ℂ) • u) v = (a : ℂ)*inner ℂ u v := by
  rw [inner_smul_left, Complex.conj_ofReal]

/-!
Exercise. For two commuting Hermitian operators on a finite-dimensional complex space, prove
that their joint eigenspaces span the space.

Hint. For the first exercise conjugate a real scalar. For the second restrict one operator
to each eigenspace of the other.

Solution. Decompose into eigenspaces of A. Commutation sends each such space into itself
under B. The restriction of B remains Hermitian and therefore has an orthonormal eigenbasis
there. The combined lists span the whole space by joint eigenvectors.
-/

theorem jointHermitianSpan {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A B : E →ₗ[ℂ] E) (a : A.IsSymmetric) (b : B.IsSymmetric)
    (h : Commute A B) :
    (⨆ r, ⨆ s, Module.End.eigenspace A r ⊓ Module.End.eigenspace B s) = ⊤ := by
  exact a.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute b h

end

/-!
Reading note. A complex space E needs its own scalar structure. The expression (d i : ℂ)
embeds a real eigenvalue into the scalar field of the eigenvector before multiplication.
-/

/-!
## 38. Quadratic forms and positivity

[Read chapter 38](books/LinearAlgebra.pdf#page=178)

Prerequisites. 35 · Least squares and normal equations • 37 · The finite spectral theorem.

A real quadratic form Q(x)=xᵀAx with symmetric A becomes xᴴAx for Hermitian A over the
complex numbers. Positive semidefinite means Q(x)≥0 for every x. Positive definite requires
strict positivity on nonzero vectors, and negative definite requires strict negativity
there. The change x=Py for invertible P replaces A by PᴴAP, called congruence. Spectral
coordinates diagonalize Q. The number of positive entries is the largest dimension of a
subspace on which Q is positive definite, since any larger subspace meets the nonpositive
coordinate space by the dimension formula. Applying the same argument to −Q and subtracting
from the total dimension determines both remaining counts. This proves Sylvester’s law of
inertia.

Example. For A = \[1 2\], the Gram form on real vectors is (x+2y)². It vanishes on (−2,1).
-/

theorem s38Example (x y : ℝ) :
    x*(x+2*y)+y*(2*x+4*y) = (x+2*y)^2 ∧ ((-2:ℝ)+2*1)^2=0 := by
  constructor
  · ring
  · norm_num

/-!
Theorem. For every complex matrix A the Gram matrix AᴴA is positive semidefinite.

Proof. For any complex rectangular A the matrix AᴴA equals its adjoint and
xᴴAᴴAx=(Ax)ᴴ(Ax)=∑ᵢ |(Ax)ᵢ|² ≥ 0. It is positive definite exactly when Ax=0 forces x=0. To
test a Hermitian matrix by leading principal minors, split off its first entry a. If a>0,
completing the square with lower column b and trailing block C gives
a|x₁+bᴴy/a|²+yᴴ(C−bbᴴ/a)y. The second matrix has successive leading determinants equal to
the corresponding larger original determinants divided by a, by block elimination. Recursion
gives positive pivots exactly when all leading principal minors are positive. Conversely
positivity forces a>0 and positivity of the smaller form by making the first square zero.
Absorb the square roots of the pivots into the upper triangular factor R of these completed
squares to obtain the Cholesky factorization A=RᴴR.
-/

section
variable {m n : Type} [Fintype m]

theorem positiveGram (A : Matrix m n ℂ) : (Aᴴ * A).PosSemidef := by
  exact Matrix.posSemidef_conjTranspose_mul_self A

end

/-!
Scope. Gram positivity allows a nontrivial kernel. Strict positivity needs injectivity of
the factor. A positive diagonal alone cannot certify positive definiteness. Off-diagonal
terms may make a quadratic form negative.

### Problems
-/

/-!
Exercise. Classify 2x² + 4xy + 5y² over the reals.

Hint. A positive diagonal alone cannot certify positive definiteness. Off-diagonal terms may
make a quadratic form negative.

Solution. Complete the square to obtain 2(x+y)² + 3y². Both terms vanish together only at
(0,0), so the form is positive definite.
-/

theorem s38Definite (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < 2*x^2+4*x*y+5*y^2 := by
  by_cases k : y = 0
  · have hx := h.resolve_right (not_not.mpr k)
    rw [k]
    nlinarith [sq_pos_of_ne_zero hx]
  · nlinarith [sq_nonneg (x+y), sq_pos_of_ne_zero k]

/-!
Exercise. Give a nonzero vector on which the form (x+2y)² vanishes.

Hint. Choose y=1 and solve for x.

Solution. Taking x=−2 gives zero, so the form fails strict positivity.
-/

theorem s38Null : ((-2:ℝ)+2*1)^2 = 0 := by
  norm_num

/-!
Exercise. Show that a positive diagonal alone does not ensure positivity. Test the form
x²+4xy+y² at (1,−1).

Hint. Remember that the cross term changes sign.

Solution. The matrix has diagonal entries 1 and 1, but the value at (1,−1) is 1−4+1=−2.
-/

theorem s38Indefinite : (1:ℝ)^2 + 4*1*(-1) + (-1)^2 < 0 := by
  norm_num

/-!
Exercise. Find a division-free square-completion identity for ax²+2bxy+cy².

Hint. Multiply the form by a before completing the first square.

Solution. Expanding (ax+by)² gives the required first two terms. The remaining coefficient
is ac−b², so aQ=(ax+by)²+(ac−b²)y².
-/

theorem s38Complete (a b c x y : ℝ) :
    a*(a*x^2+2*b*x*y+c*y^2) = (a*x+b*y)^2+(a*c-b^2)*y^2 := by
  ring

/-!
### Workshop 49 · Positive operators and squared lengths

A matrix assembled from squared errors should never produce a negative quadratic value.
Which operator construction guarantees this before any entries are computed?

Definition. A real operator P is positive if it is symmetric and ⟨x,Px⟩ ≥ 0 for every x.
Positive definite means the inequality is strict for every nonzero x.

Symmetry alone does not determine the sign of a quadratic form. The key step is moving
exactly one copy of A through the pairing. The resulting two arguments are identical, so
their inner product cannot be negative.

Reading note. Positivity permits a kernel. The zero operator is positive. Replacing a weak
inequality by a strict one would exclude many Gram operators used in least squares.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For every real operator A in finite dimensions and vector x, ⟨x,A∗Ax⟩ equals ‖Ax‖².

Proof. Apply the adjoint relation with the output test vector Ax. Moving A∗ to the other
side leaves ⟨Ax,Ax⟩, which is the squared norm by definition.
-/

theorem gramEnergy [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) :
    ⟪x, LinearMap.adjoint A (A x)⟫ = ‖A x‖^2 := by
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-!
Theorem. For every linear operator A on a finite-dimensional real inner product space, the
Gram operator A∗A is positive.

Proof. The adjoint of A∗A is A∗A by reversal and involution, proving symmetry. Its quadratic
form equals ‖Ax‖² by the previous identity. This is nonnegative for every input, as
required.
-/

theorem gramPositive [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    ((LinearMap.adjoint A).comp A).IsPositive := by
  exact LinearMap.isPositive_adjoint_comp_self A

/-!
Example. For real coordinates x,y the quadratic form 2x²−2xy+y² is nonnegative.

Proof. Write the form as x²+(x−y)² by completing the square. It is the energy of the output
(x,x−y), so both summands are nonnegative.
-/

theorem positiveEnergyPlane (x y : ℝ) :
    0 ≤ 2*x^2-2*x*y+y^2 := by
  nlinarith [sq_nonneg x, sq_nonneg (x-y)]

/-!
Exercise. Show that the sum of two positive real operators remains positive.

Hint. For the first exercise add the quadratic forms. For the second apply the energy
identity at a vector in the Gram kernel.

Solution. Symmetry is preserved by addition because the inner product distributes over sums.
The quadratic form of the sum is the sum of two nonnegative real numbers at each vector.
-/

theorem positiveSum (A B : H →ₗ[ℝ] H)
    (a : A.IsPositive) (b : B.IsPositive) : (A+B).IsPositive := by
  exact a.add b

/-!
Exercise. For a finite-dimensional real operator A, prove A∗Ax = 0 iff Ax = 0.

Hint. For the first exercise add the quadratic forms. For the second apply the energy
identity at a vector in the Gram kernel.

Solution. If A∗Ax vanishes, the Gram energy identity gives ‖Ax‖² = 0. A zero norm implies Ax
= 0. Conversely applying A∗ to zero gives zero by linearity.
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

end

/-!
Reading note. The predicate LinearMap.IsPositive combines symmetry with a nonnegative
quadratic form. In the formal term the composition (LinearMap.adjoint A).comp A applies A
first.
-/

/-!
### Workshop 50 · Square roots of positive operators

For the scalar 9 we can choose a nonnegative square root. Does scaling each eigendirection
separately produce a square root of an operator?

Definition. A square root of P is an operator R with R² = P. For a finite-dimensional
positive real operator, use its orthonormal eigenbasis and take the nonnegative square root
of each eigenvalue.

A basis lets us prescribe the images of its members independently. Squaring the constructed
map multiplies each chosen factor by itself. Agreement with P on the basis then suffices for
agreement on every vector by linearity.

Reading note. Operator squaring means composition. Squaring each matrix entry separately has
no reason to agree with the matrix product unless the matrix has special structure.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every entry of the spectral list of a positive finite-dimensional real operator P is
nonnegative.

Proof. Pair Peᵢ with the corresponding unit eigenvector eᵢ. The result is its eigenvalue
times ‖eᵢ‖², hence exactly the eigenvalue. Positivity says that this number cannot be
negative.
-/

theorem positiveSpectrum [FiniteDimensional ℝ H]
    (P : H →ₗ[ℝ] H) (h : P.IsPositive) (i : Fin (finrank ℝ H)) :
    0 ≤ h.isSymmetric.eigenvalues rfl i := by
  exact h.nonneg_eigenvalues rfl i

/-!
Theorem. Every positive operator on a finite-dimensional real inner product space admits a
linear square root.

Proof. Let eᵢ be an orthonormal eigenbasis for P with eigenvalues dᵢ ≥ 0. Define R on this
basis by Reᵢ = √dᵢ eᵢ and extend linearly. Then R²eᵢ = dᵢeᵢ = Peᵢ. Equality on the basis
proves R² = P.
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
Example. For the real map scaling coordinates by 9 and 4, verify that scaling by 3 and 2
gives a square root.

Proof. Apply the candidate scaling twice. The first coordinate acquires the factor 3·3 = 9
and the second acquires the factor 2·2 = 4. Thus the original scaling is recovered.
-/

theorem diagonalRootExample (x y : ℝ) :
    (3*(3*x), 2*(2*y)) = (9*x, 4*y) := by
  ext <;> ring

/-!
Exercise. If a,b ≥ 0 give equal squared scales, prove a = b.

Hint. For the first exercise use that both candidate scalars are nonnegative. For the second
rewrite the composite using associativity.

Solution. The equality implies (a−b)(a+b) = 0. If the first factor vanishes the result
follows. If the second vanishes, both nonnegative numbers must be zero, again giving
equality.
-/

theorem nonnegativeScaleUnique (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 = b^2) : a = b := by
  exact (sq_eq_sq₀ ha hb).mp h

/-!
Exercise. Show that any linear square root R of a real operator P commutes with P.

Hint. For the first exercise use that both candidate scalars are nonnegative. For the second
rewrite the composite using associativity.

Solution. Replace P by R composed with itself. In both orders, each input has R applied
three times. Associativity of composition proves the claimed equality independently of
positivity.
-/

theorem rootCommutes (R P : H →ₗ[ℝ] H) (h : R.comp R = P) :
    R.comp P = P.comp R := by
  rw [← h]
  rfl

end

/-!
Reading note. The command Basis.constr extends chosen values on a basis to a linear map.
Basis.ext proves equality of two linear maps by testing only those basis vectors.
-/

/-!
## 39. Singular values and low rank

[Read chapter 39](books/LinearAlgebra.pdf#page=183)

Prerequisites. 35 · Least squares and normal equations • 37 · The finite spectral theorem •
38 · Quadratic forms and positivity.

For a real m by n matrix choose an orthonormal eigenbasis vᵢ of AᵀA, with eigenvalues σᵢ² in
decreasing order. Their nonnegative square roots are singular values. Keep the first
min(m,n), allowing zeros. For σᵢ>0 set uᵢ=Avᵢ/σᵢ. These are orthonormal since
⟨Avᵢ,Avⱼ⟩=σⱼ²⟨vᵢ,vⱼ⟩. Complete them to a basis of the target. Then A=UΣVᵀ with Σ rectangular
diagonal, because a zero eigenvalue implies Avᵢ=0. This is the full singular value
decomposition. Keeping min(m,n) paired columns gives the thin version. Writing H=∑ σᵢvᵢvᵢᵀ
and W=∑ uᵢvᵢᵀ over positive indices gives the polar decomposition A=WH. Here W is an
isometry on the span of the retained right vectors. A numerical rank counts σᵢ above a
chosen tolerance.

Example. For diag(5,−2), take v = e₂, u = −e₂, σ = 2. The corresponding Gram eigenvalue is
4.
-/

theorem s39Example :
    ((5:ℝ)*0, (-2:ℝ)*1) = (0,2*(-1)) ∧
    ((5:ℝ)*0, (-2:ℝ)*(-1)) = (0,2*1) ∧ (2:ℝ)^2 = 4 := by
  norm_num

/-!
Theorem. If real A,v,u,σ satisfy Av = σu and Aᵀu = σv, then (AᵀA)v = σ²v, even for σ = 0.

Proof. From Av=σu and Aᵀu=σv one obtains AᵀAv=Aᵀ(σu)=σAᵀu=σ²v, also when σ=0. The
Eckart–Young–Mirsky theorem says that retaining the first k terms of ∑ σᵢuᵢvᵢᵀ minimizes the
error among matrices of rank at most k in every norm invariant under orthogonal factors on
both sides. Here is the spectral and Frobenius proof. For any B of rank at most k, ker B
meets the span of the first k+j right vectors in dimension at least j by rank–nullity. On
that intersection A−B stretches every unit vector by at least σ\_\{k+j\}. Pick a unit vector
there perpendicular to the first j−1 right singular vectors of A−B. Its stretch is at most
the jth singular value of A−B by orthonormal expansion. Thus each error singular value is at
least the corresponding discarded one, a bound attained by truncation. Taking the largest
gives spectral error σ\_\{k+1\}, and summing squares gives squared Frobenius error
∑\_\{i>k\}σᵢ². For k at least the rank the error is zero. In dimension two any rank-one
competitor has a one-dimensional kernel, which supplies the unit vector in the example.
-/

section
variable {m n : Type} [Fintype m] [Fintype n]

theorem singularTriplet (A : Matrix m n ℝ) (v : n → ℝ) (u : m → ℝ) (s : ℝ)
    (h : A *ᵥ v = s • u) (k : Aᵀ *ᵥ u = s • v) :
    (Aᵀ * A) *ᵥ v = s^2 • v := by
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, k, smul_smul, pow_two]

end

/-!
Scope. Both singular equations are hypotheses. The squared equation remains valid at
singular value zero. A zero singular value is allowed. Recovering a left vector by dividing
by a singular value requires a positive value. The lower bound calculation takes a unit
kernel vector as input.

### Problems
-/

/-!
Exercise. Find a best rank-one approximation to diag(5,−2) in spectral norm.

Hint. A zero singular value is allowed. Recovering a left vector by dividing by a singular
value requires a positive value.

Solution. Keep diag(5,0), giving error 2. Any rank-one matrix kills a unit vector. On it the
original stretches by at least 2, proving optimality.
-/

theorem s39LowerBound (a b c d x y : ℝ) (h : x^2+y^2=1)
    (p : a*x+b*y=0) (q : c*x+d*y=0) :
    4 ≤ (5*x-(a*x+b*y))^2 + (-2*y-(c*x+d*y))^2 := by
  rw [p, q]
  nlinarith [sq_nonneg x]

/-!
Exercise. Check the squared stretch of diag(5,−2) on e₂.

Hint. Apply the matrix first.

Solution. The image is (0,−2), whose squared norm is 4.
-/

theorem s39Stretch : (5*0:ℝ)^2 + (-2*1:ℝ)^2 = 4 := by
  norm_num

/-!
Exercise. Bound the squared error of retaining diag(5,0) on any unit vector.

Hint. Only the second component survives in the error.

Solution. For x²+y²=1 the squared error is 4y²=4−4x² ≤ 4. The preceding exercise gives
equality.
-/

theorem s39Truncation (x y : ℝ) (h : x^2+y^2=1) :
    (5*x-5*x)^2 + (-2*y)^2 ≤ 4 := by
  nlinarith [sq_nonneg x]

/-!
Exercise. Prove the left singular-vector equation for AAᵀ from the two coupled relations.

Hint. Apply A to Aᵀu=σv.

Solution. Linearity gives A(Aᵀu)=A(σv)=σAv=σ²u. The proof never divides by σ.
-/

theorem s39Left {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (v : n → ℝ) (u : m → ℝ) (s : ℝ) (h : A *ᵥ v = s • u)
    (k : Aᵀ *ᵥ u = s • v) : (A * Aᵀ) *ᵥ u = s^2 • u := by
  rw [← Matrix.mulVec_mulVec, k, Matrix.mulVec_smul, h, smul_smul, pow_two]

/-!
### Workshop 53 · Singular directions and their lengths

A rectangular map cannot generally be diagonalized as an endomorphism. Is there still a
choice of perpendicular input directions whose images remain perpendicular?

Definition. For a real linear map A between finite-dimensional inner product spaces, choose
an orthonormal eigenbasis b of A∗A. The singular values are the nonnegative square roots of
its eigenvalues, equivalently the lengths ‖Abᵢ‖.

The adjoint converts a comparison of two output vectors into an input pairing. Since the
second input is a Gram eigenvector, only a scalar remains. Off-diagonal pairings vanish, and
diagonal pairings reveal the squared output lengths.

Reading note. An image of length zero has no direction to normalize. Keep that input in the
right basis, but omit its zero contribution when listing left singular vectors.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a finite-dimensional real map A, if A∗Ay = dy, then ⟨Ax,Ay⟩ = d⟨x,y⟩ for every x.

Proof. Move the first occurrence of A through the pairing. The resulting second argument
A∗Ay equals dy. Linearity in that argument brings d outside, leaving the original input
pairing.
-/

theorem gramImagePair {D : Type} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ H] [FiniteDimensional ℝ D]
    (A : H →ₗ[ℝ] D) (x y : H) (d : ℝ)
    (h : LinearMap.adjoint A (A y) = d • y) : ⟪A x, A y⟫ = d*⟪x, y⟫ := by
  rw [← LinearMap.adjoint_inner_right, h, real_inner_smul_right]

/-!
Theorem. For any linear map between finite-dimensional real inner product spaces, some
orthonormal input basis has pairwise perpendicular images.

Proof. The Gram operator A∗A is positive, hence symmetric. Apply the real spectral theorem
to choose an orthonormal eigenbasis b. For distinct indices the preceding lemma gives
⟨Abᵢ,Abⱼ⟩ = dⱼ⟨bᵢ,bⱼ⟩ = 0, even when an image vanishes.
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
Example. Verify the two scalar equalities √((−5)²) = 5 and √(2²) = 2 over the reals.

Proof. Squaring gives 25 and 4. The square root selects the nonnegative numbers 5 and 2. For
the real diagonal map with entries −5 and 2, these are the lengths of its perpendicular
coordinate images and hence its singular values.
-/

theorem signedDiagonalLengths :
    Real.sqrt ((-5 : ℝ)^2) = 5 ∧ Real.sqrt (2^2) = 2 := by
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  norm_num

/-!
Exercise. For a finite-dimensional real operator A and unit input x with A∗Ax = dx, prove
‖Ax‖² = d.

Hint. For the first exercise pair with the input eigenvector. For the second test the
squared length of its image against zero.

Solution. Set both arguments of the image pairing formula equal to x. The output
self-pairing is its squared length, while the input self-pairing is one. Thus only d
remains.
-/

theorem singularLengthFormula [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) (d : ℝ) (u : ‖x‖ = 1)
    (h : LinearMap.adjoint A (A x) = d • x) : ‖A x‖^2 = d := by
  simpa only [real_inner_self_eq_norm_sq, u, one_pow, mul_one] using
    gramImagePair A x x d h

/-!
Exercise. Show that the singular scale of a unit Gram eigenvector is zero iff its eigenvalue
is zero.

Hint. For the first exercise pair with the input eigenvector. For the second test the
squared length of its image against zero.

Solution. The preceding result identifies the eigenvalue with the square of the image
length. A real square is zero exactly when its base is zero, proving both implications.
-/

theorem vanishingSingularScale [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) (d : ℝ) (u : ‖x‖ = 1)
    (h : LinearMap.adjoint A (A x) = d • x) : ‖A x‖ = 0 ↔ d = 0 := by
  rw [← singularLengthFormula A x d u h]
  simp

end

/-!
Reading note. The symbol D names an independent output space. The expression
(LinearMap.adjoint A).comp A acts on H, so the real spectral theorem needs no assumption
that H and D have equal dimensions.
-/

/-!
### Workshop 54 · Singular value decomposition

Once perpendicular input directions have perpendicular images, the map splits into
independent stretches. How can we reconstruct every output while avoiding division by zero?

Definition. Use a right orthonormal basis b with perpendicular images. Put σᵢ = ‖Abᵢ‖ and uᵢ
= Abᵢ/σᵢ for σᵢ positive. In the compact SVD omit zero terms, or represent their directions
by zero for summation.

Expand x in the right basis and apply A term by term. Nonzero images contribute their length
times a unit vector. Zero images contribute nothing. Scaling preserves orthogonality between
distinct images, so the active left vectors are orthonormal.

Reading note. Only the left vectors with positive singular values belong to the orthonormal
family. The formal sum uses the zero vector in every inactive slot.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Every real vector y equals its length times its normalized direction, using direction
zero at the zero vector.

Proof. If y vanishes, both sides vanish. Otherwise its norm is nonzero, so multiplying by
the norm cancels its reciprocal and leaves the original vector unchanged.
-/

theorem restoreDirection (y : H) : ‖y‖ • (‖y‖⁻¹ • y) = y := by
  by_cases h : y = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-!
Theorem. Every linear map A between finite-dimensional real inner product spaces admits an
orthonormal basis b of the domain with perpendicular images and the displayed SVD expansion,
using zero inactive directions.

Proof. Choose b by the singular input basis theorem. Apply A to the coordinate expansion of
x, using linearity across the finite sum. For each image use the preceding restoration
identity, then collect the scalar coefficient and length. Orthogonality follows from the
basis choice.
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
Example. Write the planar output (4x,0) as a single singular contribution using the first
coordinate direction.

Proof. The two input directions have images (4,0) and (0,0). Only the first survives. Its
scale is four, its input coefficient x, and its unit output direction (1,0).
-/

theorem rankOneOutput (x : ℝ) : (4*x, (0:ℝ)) = (4*x) • ((1:ℝ), (0:ℝ)) := by
  simp

/-!
Exercise. For a nonzero real vector y, prove that its normalized direction has length one.

Hint. For the first exercise take the norm after rescaling. For the second pull each scalar
outside the pairing and use perpendicularity.

Solution. The norm of a scalar multiple is the absolute scalar times the norm. Since ‖y‖ is
positive, its reciprocal is positive as well, and the product equals one.
-/

theorem activeDirectionUnit (y : H) (h : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-!
Exercise. Prove that normalizing two perpendicular nonzero real vectors preserves
perpendicularity. The zero convention also works if a vector vanishes.

Hint. For the first exercise take the norm after rescaling. For the second pull each scalar
outside the pairing and use perpendicularity.

Solution. By bilinearity the new pairing is the original one multiplied by two reciprocal
lengths. Its value is zero because the original pairing is zero, without needing
cancellation.
-/

theorem normalizedPerpendicular (u v : H) (h : ⟪u, v⟫ = 0) :
    ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫ = 0 := by
  rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

end

/-!
Reading note. Lean defines the reciprocal of zero as zero. The normalization identity
handles the zero case separately and uses scalar cancellation only when the norm is nonzero.
-/

/-!
### Workshop 55 · Operator norm and truncation

Suppose a plane map stretches two perpendicular directions by different amounts. If one
direction must be discarded, how much worst-case error is unavoidable?

Definition. For a bounded linear map A, the operator norm is the smallest nonnegative C such
that ‖Ax‖ ≤ C‖x‖ for every x. In the plane model A = diag(a,b), assume a ≥ b ≥ 0. A
competing plane map of rank at most one has a nonzero kernel.

For rank at most one, rank–nullity supplies a nonzero null vector. Normalize it and evaluate
the error there. The second exercise proves the matching upper bound by retaining the first
coordinate direction. Together these identify the optimal error b.

Reading note. The lower bound uses a unit vector killed by the competitor, which need not be
a coordinate vector. The proof below treats the two-dimensional diagonal model.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. A bounded linear operator A on a real inner product space satisfies ‖Ax‖ ≤ ‖A‖ ‖x‖
for each vector x.

Proof. If x vanishes, both sides vanish. Otherwise normalize x to length one. Its image has
norm at most the supremum over the unit ball. Rescaling gives the inequality.
-/

theorem operatorNormEnvelope (A : H →L[ℝ] H) (x : H) :
    ‖A x‖ ≤ ‖A‖ * ‖x‖ := by
  exact A.le_opNorm x

/-!
Theorem. If a ≥ b ≥ 0 and a planar matrix B kills a unit vector (x,y), its squared error
against diag(a,b) there is at least b².

Proof. The competitor contributes zero at this vector. Subtract b²(x²+y²) from the squared
output length. The remaining quantity is (a²−b²)x², nonnegative because a ≥ b ≥ 0. Use x²+y²
= 1 to conclude.
-/

theorem planarTruncationLower (a b p q r s x y : ℝ)
    (h : b ≤ a) (k : 0 ≤ b) (u : x^2+y^2 = 1)
    (h₁ : p*x+q*y = 0) (h₂ : r*x+s*y = 0) :
    b^2 ≤ (a*x-(p*x+q*y))^2 + (b*y-(r*x+s*y))^2 := by
  rw [h₁, h₂, sub_zero, sub_zero]
  have e : 0 ≤ a^2-b^2 := by nlinarith
  nlinarith [mul_nonneg e (sq_nonneg x), congrArg (b^2 * ·) u]

/-!
Example. For diag(7,2), keeping only the first stretch gives squared error four on the
second unit vector.

Proof. The full map sends (0,1) to (0,2). The retained first stretch sends it to (0,0).
Squaring the difference coordinates and adding gives four, so the error length is two.
-/

theorem discardedAxisExample : (7*0-7*0 : ℝ)^2 + (2*1-0)^2 = 4 := by
  norm_num

/-!
Exercise. Show that on the unit circle the squared output of diag(a,b) is at most a² when a
≥ b ≥ 0.

Hint. For the first exercise compare each squared stretch with a². For the second observe
that the discarded coordinate has magnitude at most one.

Solution. Replace b²y² by its upper bound a²y². Adding the first coordinate square gives
a²(x²+y²) = a². Equality occurs on the first coordinate axis.
-/

theorem planarStretchUpper (a b x y : ℝ) (h : b ≤ a) (k : 0 ≤ b)
    (u : x^2+y^2 = 1) : (a*x)^2 + (b*y)^2 ≤ a^2 := by
  have e : 0 ≤ a^2-b^2 := by nlinarith
  nlinarith [mul_nonneg e (sq_nonneg y), congrArg (a^2 * ·) u]

/-!
Exercise. For any real a,b, show that discarding the second output of diag(a,b) costs at
most b² in squared error on unit inputs.

Hint. For the first exercise compare each squared stretch with a². For the second observe
that the discarded coordinate has magnitude at most one.

Solution. The first coordinate error is zero. The remaining square is b²y², at most b²
because the unit condition gives y² = 1−x² ≤ 1 and b² is nonnegative.
-/

theorem planarTruncationUpper (a b x y : ℝ) (u : x^2+y^2 = 1) :
    (a*x-a*x)^2 + (b*y-0)^2 ≤ b^2 := by
  have e : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg b)]

end

/-!
Reading note. The coefficients p,q,r,s describe the two rows of B. The hypotheses u, h₁ and
h₂ encode a unit kernel witness directly, so the calculation can be checked using real
arithmetic.
-/

/-!
### Workshop 56 · Polar factors and volume change

A planar map can stretch, rotate and reverse orientation. Which features affect the size of
the image of a unit square, and which only change its position or orientation?

Definition. A polar factorization has the form A = UP with P positive and U orthogonal in
the real square case. For a square SVD the volume factor is the absolute determinant, equal
to the product of nonnegative singular scales.

For a square orthogonal matrix Q, taking determinants in QᵀQ = I gives det(Q)² = 1. Its
determinant can change a sign but contributes unit magnitude. After removing both orthogonal
factors, only the diagonal scales remain.

Reading note. A zero scale collapses the image into lower dimension. The volume formula
still holds. In the polar model the isometric action on a collapsed direction need not be
unique.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For any square real matrix Q with QᵀQ = I, its determinant has absolute value one.

Proof. Apply the determinant to the matrix equality. Transposition leaves it unchanged and
multiplication multiplies determinants. Thus det(Q)² = 1. Both real roots have absolute
value one.
-/

theorem orthogonalVolume {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ)
    (h : Qᵀ*Q = 1) : |Q.det| = 1 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
  nlinarith [sq_abs Q.det, abs_nonneg Q.det]

/-!
Theorem. If A = Q diag(s) R with square real orthogonal Q,R and nonnegative scales, then
|det A| equals their product.

Proof. Multiply the three determinants. Each orthogonal determinant has absolute value one
by the lemma. The middle determinant is the product of the diagonal entries. It is
nonnegative, so taking the absolute value leaves that product unchanged.
-/

theorem singularVolumeProduct {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (s : Fin r → ℝ) (h : Qᵀ*Q = 1) (k : Rᵀ*R = 1)
    (p : ∀ i, 0 ≤ s i) : |(Q * Matrix.diagonal s * R).det| = ∏ i, s i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
    abs_mul, orthogonalVolume Q h, orthogonalVolume R k, one_mul, mul_one]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => p i)

/-!
Example. For a planar diagonal map with signed scales −3 and 5, find the absolute
determinant.

Proof. The determinant of a diagonal matrix is the product of its diagonal entries. The
result is −15. The negative sign records orientation reversal, while the area factor is 15.
-/

theorem planeAreaFactor :
    |(!![-3,0;0,5] : Matrix (Fin 2) (Fin 2) ℝ).det| = 15 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise. Factor the map (x,y) ↦ (−3x,5y) as nonnegative coordinate scaling followed by
reflection of the first coordinate.

Hint. For the first exercise separate the reflection from the stretch. For the second use
the nonnegative product and a zero factor.

Solution. First stretch by three and five to get (3x,5y). Reflection sends (u,v) to (−u,v),
producing (−3x,5y). The scaling has positive diagonal entries and the reflection preserves
squared lengths.
-/

theorem planePolarFactors (x y : ℝ) :
    (fun p : ℝ × ℝ => (-p.1, p.2)) (3*x,5*y) = (-3*x,5*y) := by
  simp

/-!
Exercise. Under the square orthogonal factor hypotheses, prove that a zero diagonal scale
forces the determinant to vanish.

Hint. For the first exercise separate the reflection from the stretch. For the second use
the nonnegative product and a zero factor.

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

end

/-!
Reading note. Matrix.diagonal s builds the diagonal matrix of a finite family. The proof
combines multiplicativity of det, the scalar absolute product rule, and the formula for a
diagonal determinant.
-/

/-!
## 40. Pseudoinverses and inverse problems

[Read chapter 40](books/LinearAlgebra.pdf#page=192)

Prerequisites. 30 · Primary decomposition and projectors • 35 · Least squares and normal
equations • 39 · Singular values and low rank.

The Moore–Penrose inverse of a real m by n matrix A is the n by m matrix G satisfying AGA=A,
GAG=G, (AG)ᵀ=AG and (GA)ᵀ=GA. With A=UΣVᵀ put G=A⁺=VΣ⁺Uᵀ, where Σ⁺ transposes the
rectangular shape, reciprocates positive diagonal entries and leaves zeros unchanged. On
each singular coordinate the products AG and GA then have diagonal entries one for active
directions and zero elsewhere. This verifies all four identities.

Example. For A = \[1 1\], take G = (1/2,1/2)ᵀ. Then AG = 1 while GA projects onto the
diagonal line.
-/

theorem s40Example (x y : ℝ) :
    (1/2:ℝ)+1/2=1 ∧ ((1/2:ℝ)*(x+y),(1/2:ℝ)*(x+y)) =
    ((x+y)/2,(x+y)/2) := by
  constructor
  · norm_num
  · simp only [Prod.mk.injEq]
    constructor <;> ring

/-!
Theorem. If a rectangular A and a compatible G satisfy AGA = A, then AG is idempotent.

Proof. Even AGA=A alone gives (AG)²=(AGA)G=AG. With all four identities AG is the orthogonal
projector onto im A because it is symmetric, takes values there and fixes Ax. Similarly GA
is symmetric idempotent and ker(GA)=ker A by AGA=A, so GA projects onto (ker A)⊥. If H is
another such inverse, uniqueness of orthogonal projection gives AG=AH and GA=HA. Then
G=GAG=HAG=HAH=H. Now AGb is the unique nearest fitted point to b, and Gb belongs to (ker A)⊥
since GAG=G. Every other least-squares solution adds a kernel vector, increasing squared
length by its squared norm. Very small singular values magnify measurement errors. Truncated
inversion discards directions below a threshold. Tikhonov regularization minimizes
‖Ax−b‖²+λ‖x‖² with λ>0. Completing the square in each singular coordinate replaces 1/σ by
σ/(σ²+λ) and sets every null coordinate to zero.
-/

section
variable {K : Type} [Field K]
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

theorem innerInverse (A : Matrix m n K) (G : Matrix n m K) (h : A*G*A = A) :
    (A*G)^2 = A*G := by
  rw [pow_two, ← Matrix.mul_assoc, h]

end

/-!
Scope. One generalized-inverse equation gives idempotence. Orthogonal projection requires
extra symmetry. One generalized inverse identity gives an idempotent. Inspect the remaining
Penrose equations before asserting uniqueness.

### Problems
-/

/-!
Exercise. Find the minimum-length real vector solving x + y = 6.

Hint. One generalized inverse identity gives an idempotent. Inspect the remaining Penrose
equations before asserting uniqueness.

Solution. Write (x,y) = (3,3) + (t,−t). The squared norm is 18 + 2t², minimized uniquely at
t = 0.
-/

theorem s40Minimum (x y : ℝ) (h : x+y=6) :
    x^2+y^2 ≤ 18 ↔ x=3 ∧ y=3 := by
  have k : y = 6-x := by linarith
  rw [k]
  constructor
  · intro e
    have p : x=3 := by nlinarith [sq_nonneg (x-3)]
    rw [p]
    norm_num
  · rintro ⟨p,_⟩
    rw [p]
    norm_num

/-!
Exercise. Prove that GA is idempotent under the single assumption AGA=A.

Hint. Locate AGA inside the square.

Solution. Associativity gives (GA)²=G(AGA)=GA.
-/

theorem s40OtherSide {K m n : Type} [Field K] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) (G : Matrix n m K)
    (h : A*G*A = A) : (G*A)^2 = G*A := by
  rw [pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc A G A, h]

/-!
Exercise. Show algebraically that G=H if GAG=G, HAH=H and both associated projector pairs
agree.

Hint. Change one projector at a time.

Solution. First replace GA by HA in GAG. Then reassociate HAG as H(AG) and replace AG by AH
to obtain HAH=H.
-/

theorem s40Unique {K m n : Type} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) (G H : Matrix n m K) (p : G*A*G = G)
    (q : H*A*H = H) (u : A*G = A*H) (v : G*A = H*A) : G = H := by
  calc
    G = G*A*G := p.symm
    _ = H*A*H := by rw [v, Matrix.mul_assoc, u, ← Matrix.mul_assoc]
    _ = H := q

/-!
Exercise. Prove the one-coordinate Tikhonov minimum when (s²+λ)t=sb and λ>0.

Hint. Subtract the loss at t from the loss at a competitor x.

Solution. Expansion and the defining equation reduce the difference to (s²+λ)(x−t)². This is
nonnegative, so t minimizes the regularized loss.
-/

theorem s40Filter (s b x t l : ℝ) (hl : 0 < l) (h : (s^2+l)*t=s*b) :
    (s*t-b)^2+l*t^2 ≤ (s*x-b)^2+l*x^2 := by
  have e : (s*x-b)^2+l*x^2-((s*t-b)^2+l*t^2) =
      (s^2+l)*(x-t)^2 := by
    linear_combination 2*(x-t)*h
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ (s^2+l)*(x-t)^2))

/-!
## 41. Modules and torsion

[Read chapter 41](books/LinearAlgebra.pdf#page=194)

Part 5 · Algebraic structures. Changing the scalar system changes the proof. In a ring,
cancellation can fail. A pairing takes two inputs, and a tensor product collects its
separate linearity relations. Use kernels and images from Part 2 to recognize the
constraints imposed by symmetry.

Prerequisites. 11 · Spaces and subspaces • 19 · Quotients and exactness.

A commutative ring has addition and multiplication as in a field, but a nonzero element can
lack an inverse. A module uses the same vector axioms with ring scalars. A free module has a
basis. For a vector x the scalars killing it form its annihilator ideal, closed under
addition and multiplication by arbitrary scalars. Over the integers x is torsion if this
ideal contains a nonzero integer. In the quotient by 12ℤ, two integers represent the same
element when their difference is a multiple of 12.

Example. In the integers modulo 12, three copies of 4 and four copies of 3 both give zero.
Their sum is 7, and the product multiplier 3·4 gives 84, also zero modulo 12.
-/

theorem case41 :
    (3*4 : ZMod 12) = 0 ∧ (4*3 : ZMod 12) = 0 ∧
    ((3*4)*(4+3) : ZMod 12) = 0 := by
  decide

/-!
Theorem. In a module over a commutative ring, if ax = 0 and by = 0 then ab annihilates x +
y.

Proof. Distribute ab over the sum. Write (ab)x as b(ax) and (ab)y as a(by). Each term
vanishes by its own hypothesis.
-/

section


theorem annihilatorProduct {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (a b : R) (x y : M) (hx : a • x = 0) (hy : b • y = 0) :
    (a*b) • (x+y) = 0 := by
  rw [smul_add, mul_comm a b, SemigroupAction.mul_smul, hx,
    mul_comm b a, SemigroupAction.mul_smul, hy]
  simp

end

/-!
Scope. In a commutative ring a product annihilator can vanish or fail to have minimal order.
A nonzero scalar may kill a nonzero vector in a module over a ring. Field cancellation is a
stronger property.

### Problems
-/

/-!
Exercise. Modulo 12 find the smallest positive multiplier killing 4+2. Is the product 3·6 of
the individual orders minimal?

Hint. A nonzero scalar may kill a nonzero vector in a module over a ring. Field cancellation
is a stronger property.

Solution. The sum is 6. Multiplication by one leaves 6, whereas twice 6 is 12. The
multiplier 18 gives 108, also divisible by 12, but 18 exceeds 2.
-/

theorem workshop41 : (2 * (4 + 2) % 12 = 0) ∧
    (∀ n : ℕ, 0 < n → n * (4 + 2) % 12 = 0 → 2 ≤ n) ∧
    (3 * 6 * (4 + 2) % 12 = 0) ∧ 2 < 3 * 6 := by
  refine ⟨rfl, ?_, rfl, by decide⟩
  intro n hn h
  omega

/-!
Workshop. In the free module ℤ² the row (3,4) tests the family (2t,3−t). Study the integer
lift of the reading before reducing modulo 12. Write F(t) = 3·(2·t)+4·(3−t).

Example. In this model t = 2 gives F(t) = 3·(2·(2))+4·(3−(2)) = 16.
-/

theorem lab41Reading :
    (3*(2*(2))+4*(3-(2)) : ℝ) = 16 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t + 12. The coefficients in ascending order are 12, 2 and
0.
-/

theorem lab41Collect (t : ℝ) :
    3*(2*t)+4*(3-t) = 2*t + 12 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 2·h. This increment is
independent of the starting input.
-/

theorem lab41Increment (t h : ℝ) :
    3*(2*(t+h))+4*(3-(t+h)) - (3*(2*t)+4*(3-t)) = 2*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 2 is nonzero. Subtract 12 and divide by 2. Thus t = (y − (12))/(2).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab41Inverse (t y : ℝ) :
    3*(2*t)+4*(3-t) = y ↔ t = (y-(12))/(2) := by
  constructor <;> intro he <;> linarith

/-!
## 42. Smith normal form

[Read chapter 42](books/LinearAlgebra.pdf#page=196)

Prerequisites. 22 · Volume and invertibility • 41 · Modules and torsion.

A principal ideal domain is an integral domain whose ideals each have one generator. Over ℤ
the generator of the ideal of entries is their greatest common divisor. In Smith reduction,
swap rows and columns, change signs and add integer multiples to reduce the pivot by
Euclidean division. If it fails to divide a remaining entry, bring that entry into its row
and reduce again. Positive pivots decrease, so this process terminates. The diagonal factors
divide their successors. A square integer change of basis is unimodular when its determinant
is ±1.

Example. Take the diagonal matrix with entries 3 and 4 over the integers. Swapping the rows
turns the determinant 3·4 into −4·3. For each integer d, divisibility by d is unchanged
because multiplication by −1 is reversible.
-/

theorem case42 (d : ℤ) :
    (3 : ℤ)*4-0*0 = 12 ∧ (0 : ℤ)*0-4*3 = -12 ∧
    (d ∣ -12 ↔ d ∣ 12) := by
  norm_num

/-!
Theorem. Over a commutative ring, if square P and Q have unit determinants, then d divides
det(PAQ) iff d divides det A.

Proof. The determinant of PAQ is det P times det A times det Q. Multiplying by units
preserves divisibility because the factors can be undone by multiplication by their
inverses.
-/

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem unimodularDivisors {R : Type} [CommRing R] (P A Q : Matrix n n R) (d : R)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    d ∣ (P*A*Q).det ↔ d ∣ A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, hQ.dvd_mul_right, hP.dvd_mul_left]

end

/-!
Scope. This compares divisibility of determinants under unimodular changes, a single
invariant of Smith reduction. Over the integers, invertible changes of basis have
determinant 1 or −1. A nonzero integer determinant alone is insufficient.

### Problems
-/

/-!
Exercise. Reduce diag(6,10) to Smith form. Check the entries obtained with left multiplier
having rows (1,1),(5,6) and right multiplier having rows (2,−5),(−1,3).

Hint. Over the integers, invertible changes of basis have determinant 1 or −1. A nonzero
integer determinant alone is insufficient.

Solution. Both multipliers have determinant one. Left multiplication gives rows
(6,10),(30,60). Dotting with the two new columns gives rows (2,0),(0,30). The entries are
positive and 2 divides 30, so these are the Smith factors.
-/

theorem workshop42 :
    (1 : ℤ)*6*2 + 1*10*(-1) = 2 ∧
    1*6*(-5) + 1*10*3 = (0 : ℤ) ∧
    5*6*2 + 6*10*(-1) = (0 : ℤ) ∧
    5*6*(-5) + 6*10*3 = (30 : ℤ) ∧
    (2 : ℤ) ∣ 30 := by
  norm_num

/-!
Workshop. Track the determinant of the integer array with rows (t,2) and (3,t+1). A zero
determinant prevents a full set of nonzero Smith factors. Write F(t) = t·(t+1)−2·3.

Example. In this model t = 2 gives F(t) = (2)·((2)+1)−2·3 = 0.
-/

theorem lab42Reading :
    ((2)*((2)+1)-2*3 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t² + t − 6, only the linear term changes sign. Subtraction gives −2·t.
-/

theorem lab42Reversal (t : ℝ) :
    (-t)*((-t)+1)-2*3 - (t*(t+1)-2*3) = -2*t := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (−1/2))² + (−25/4). The square is nonnegative, so the minimum is
−25/4, attained at −1/2.
-/

theorem lab42Sharp (t : ℝ) :
    (t*(t+1)-2*3 ≥ -25/4) ∧
    ((-1/2)*((-1/2)+1)-2*3 : ℝ) = -25/4 := by
  constructor
  · nlinarith [sq_nonneg (t - (-1/2))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (2))·(t − (−3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −3.
-/

theorem lab42Recover (t : ℝ) :
    t*(t+1)-2*3 = 0 ↔ t = 2 ∨ t = -3 := by
  have he : (t*(t+1)-2*3) - (0) =
      (1)*(t-(2))*(t-(-3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 43. Cyclic modules and rational form

[Read chapter 43](books/LinearAlgebra.pdf#page=198)

Prerequisites. 28 · Cayley–Hamilton and polynomials • 30 · Primary decomposition and
projectors • 42 · Smith normal form.

Make a vector space into a module over K\[t\] by letting t act as T. The vectors p(T)v form
the cyclic subspace generated by v. A first relation among v,Tv,… writes the last power in
terms of earlier ones. In that ordered basis T shifts every column except the last, whose
coefficients encode the relation. This is a companion matrix. A polynomial that kills a
single vector need not kill the whole space.

Example. Let J(x,y) = (−y,x) on the real plane. A second turn sends the point to (−x,−y),
while four turns restore the input. Thus J²+I and J⁴−I vanish on every vector.
-/

theorem case43 (v : ℝ × ℝ) :
    let J := fun p : ℝ × ℝ => (-p.2,p.1)
    J (J v) = -v ∧ J (J (J (J v))) = v := by
  simp [Prod.ext_iff]

/-!
Theorem. If p(T) = 0 for an endomorphism T over K, then every polynomial multiple pq also
annihilates T.

Proof. Evaluation at a fixed endomorphism respects multiplication because all powers of T
multiply by adding exponents and the scalar coefficients commute with T. Hence (pq)(T) =
0·q(T) = 0.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem annihilatingMultiple (T : Module.End K V) (p q : Polynomial K)
    (h : Polynomial.aeval T p = 0) :
    Polynomial.aeval T (p*q) = 0 := by
  rw [map_mul, h, zero_mul]

end

/-!
Scope. Closure under polynomial multiplication holds for every annihilator, independent of
minimality. An annihilating polynomial need not have smallest degree. Use division with
remainder to test minimality.

### Problems
-/

/-!
Exercise. For the real quarter-turn J(x,y) = (−y,x), show that aJ+bI = 0 forces a = b = 0.
Why does this settle the polynomial remainder test?

Hint. An annihilating polynomial need not have smallest degree. Use division with remainder
to test minimality.

Solution. Apply the map to (1,0) to get (b,a) = (0,0). Dividing a polynomial by t²+1 leaves
a remainder at+b. Since J² = −I, any annihilating polynomial gives just this zero remainder
map. Thus the remainder coefficients vanish.
-/

theorem workshop43 (a b : ℝ)
    (h : ∀ x y : ℝ, a * (-y) + b*x = 0 ∧ a*x + b*y = 0) :
    a = 0 ∧ b = 0 := by
  have k := h 1 0
  simpa [and_comm] using k

/-!
Workshop. For a quarter-turn J, the determinant of tI−J tests whether t can be a real
eigenvalue. Its off-diagonal entries are 1 and −1. Write F(t) = t·t−1·(−1).

Example. In this model t = 1 gives F(t) = (1)·(1)−1·(−1) = 2.
-/

theorem lab43Reading :
    ((1)*(1)-1*(-1) : ℝ) = 2 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t² + 1. The coefficients in ascending order are 1, 0 and 1.
-/

theorem lab43Collect (t : ℝ) :
    t*t-1*(-1) = t^2 + 1 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(1)·p + (0). Set p = 0. Both
values become (1) + (1)·h².
-/

theorem lab43Symmetry (h : ℝ) :
    ((0)+h)*((0)+h)-1*(-1) =
      ((0)-h)*((0)-h)-1*(-1) := by
  ring

/-!
Exercise. Find every real input giving the reading 2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab43Recover (t : ℝ) :
    t*t-1*(-1) = 2 ↔ t = 1 ∨ t = -1 := by
  have he : (t*t-1*(-1)) - (2) =
      (1)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 44. Bilinear and quadratic forms

[Read chapter 44](books/LinearAlgebra.pdf#page=200)

Prerequisites. 20 · Duality and annihilators • 38 · Quadratic forms and positivity.

A bilinear form is linear in each argument separately. It is symmetric if swapping arguments
changes nothing. A matrix M represents it by xᵀMy. Replacing coordinates by P changes the
matrix to PᵀMP, a congruence. Its radical consists of vectors pairing to zero with every
vector. The quadratic form is the diagonal value. Recovering a symmetric pairing from
diagonal values by polarization requires that 2 be invertible.

Example. For the Euclidean dot product take x = (1,2) and y = (2,1). The squared lengths of
x+y, x and y are 18, 5 and 5. Their difference 18−5−5 is 8, twice the dot product 4.
-/

theorem case44 :
    ((1+2)^2 + (2+1)^2 : ℝ) - (1^2+2^2) - (2^2+1^2) =
      2*(1*2+2*1) ∧ (2*(1*2+2*1) : ℝ) = 8 := by
  norm_num

/-!
Theorem. For symmetric bilinear B, put Q(x) = B(x,x). Then Q(x+y) − Q(x) − Q(y) = 2B(x,y)
over any field.

Proof. Expand in both slots. Removing the two diagonal terms leaves B(x,y) + B(y,x), twice
the first term by symmetry.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem polarizationIdentity (B : V →ₗ[K] V →ₗ[K] K)
    (h : ∀ u v, B u v = B v u) (x y : V) :
    B (x+y) (x+y) - B x x - B y y = 2 * B x y := by
  simp only [map_add, LinearMap.add_apply, h y x]
  ring

end

/-!
Scope. The identity includes characteristic two, where division by two is unavailable. In
characteristic two, the coefficient 2 vanishes. Recovering a bilinear form by dividing the
polarization identity by two fails.

### Problems
-/

/-!
Exercise. Over the field of two elements, show that the pairing B((x,y),(u,v)) = xv+yu has
zero quadratic function although B is nonzero.

Hint. In characteristic two, the coefficient 2 vanishes. Recovering a bilinear form by
dividing the polarization identity by two fails.

Solution. On the diagonal the value is xy+yx = 2xy = 0. On the two coordinate vectors the
value is 1. Hence the pairing and the zero form have identical quadratic functions.
-/

theorem workshop44 :
    (∀ x y : ZMod 2, x*y + y*x = 0) ∧
    (1 * 1 + 0 * 0 : ZMod 2) ≠ 0 := by
  decide

/-!
Workshop. Restrict the quadratic form with matrix rows (2,1) and (1,3) to vectors (t,1).
Keep both cross terms. Write F(t) = 2·t²+2·t+3.

Example. In this model t = −2 gives F(t) = 2·(−2)^2+2·(−2)+3 = 7.
-/

theorem lab44Reading :
    (2*(-2)^2+2*(-2)+3 : ℝ) = 7 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2·t² + 2·t + 3, only the linear term changes sign. Subtraction gives
−4·t.
-/

theorem lab44Reversal (t : ℝ) :
    2*(-t)^2+2*(-t)+3 - (2*t^2+2*t+3) = -4*t := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 4·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab44Difference (t h : ℝ) :
    2*(t+h)^2+2*(t+h)+3 +
      2*(t-h)^2+2*(t-h)+3 -
      2*(2*t^2+2*t+3) = 4*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 7.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (−2))·(t − (1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = −2 or t = 1.
-/

theorem lab44Recover (t : ℝ) :
    2*t^2+2*t+3 = 7 ↔ t = -2 ∨ t = 1 := by
  have he : (2*t^2+2*t+3) - (7) =
      (2)*(t-(-2))*(t-(1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
### Workshop 65 · Bilinear forms and symmetry

A bilinear form accepts two vectors and returns a scalar. Its diagonal values can lose
information. What part of the original form is still visible when both inputs are the same?

Definition. A bilinear form B on V is linear in each input with the other fixed. It is
symmetric if B(x,y) = B(y,x) and alternating if B(x,x) = 0 for every x. Write q(x) = B(x,x).

The right side only records the symmetric sum of the two cross terms. When B is symmetric
and two is invertible, divide the sum by two to recover B(x,y). An alternating form
contributes nothing at all to the diagonal.

Reading note. Over ℂ a bilinear form is linear in both arguments. A complex inner product
instead conjugates one argument.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For every bilinear form B, show that B(ax,by) = ab B(x,y).

Proof. Holding the second input fixed, pull out a by linearity in the first input. Now hold
the first vector fixed and pull out b. Associativity combines the scalar factors.
-/

theorem bilinearScale (B : V →ₗ[K] V →ₗ[K] K) (x y : V) (a b : K) :
    B (a • x) (b • y) = a*b*B x y := by
  simp [map_smul, mul_assoc, mul_left_comm]

/-!
Theorem. For q(x) = B(x,x), the difference q(x+y)−q(x)−q(y) equals B(x,y)+B(y,x).

Proof. Expand B(x+y,x+y) in the first variable. Expand each resulting functional in the
second variable. Of the four terms, subtracting the two pure diagonal evaluations leaves
exactly the two mixed evaluations.
-/

theorem bilinearCrossTerms (B : V →ₗ[K] V →ₗ[K] K) (x y : V) :
    B (x+y) (x+y) - B x x - B y y = B x y + B y x := by
  simp only [map_add, LinearMap.add_apply]
  ring

/-!
Example. On K², show that the expression x₁y₂−x₂y₁ vanishes when y = x.

Proof. Substitute the two coordinates of x in both positions. The products are x₁x₂ and
x₂x₁. Commutativity of field multiplication makes them equal, so subtraction gives zero.
-/

theorem planeAlternates (x : Fin 2 → K) : x 0*x 1-x 1*x 0 = 0 := by
  ring

/-!
Exercise. Prove that every alternating bilinear form satisfies B(x,y) = −B(y,x).

Hint. Translate a vanishing cross-term sum into a negative. For the other exercise, use
linearity once in each variable.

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
Exercise. If q comes from B, prove that q(ax) = a²q(x).

Hint. Translate a vanishing cross-term sum into a negative. For the other exercise, use
linearity once in each variable.

Solution. The same factor a occurs in both inputs. Use bilinear scaling with the two scalar
arguments equal and the two vector arguments equal. Their product is a squared.
-/

theorem bilinearDiagonalScale (B : V →ₗ[K] V →ₗ[K] K) (x : V) (a : K) :
    B (a • x) (a • x) = a^2*B x x := by
  rw [bilinearScale, sq]

end

/-!
Reading note. The curried type V →ₗ\[K\] V →ₗ\[K\] K returns a functional after the first
input. The first map\_add produces a sum of functionals. Evaluation distributes over that
sum.
-/

/-!
### Workshop 66 · Quadratic forms and polarization

A measurement of the form Q(x) can conceal interactions between coordinates. Taking three
measurements makes the mixed term observable without examining a matrix.

Definition. A quadratic form Q scales by the square of a scalar, and its polar form P(x,y) =
Q(x+y)−Q(x)−Q(y) is bilinear. For real or complex inputs, half of P is the symmetric form
associated to Q.

The cross term of x²+4xy+3y² has coefficient four, whereas its symmetric matrix has
off-diagonal entries two. Multiplying the row, matrix and column counts both off-diagonal
positions. This explains the factor two in polarization.

Reading note. In characteristic two the equation P(x,x) = 2Q(x) cannot be inverted by
division. The polarization identity with a denominator two requires an explicit hypothesis.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For a quadratic form Q, its polar form is additive in its first input.

Proof. By definition a quadratic form has a bilinear polar form. Fix the second input z. The
resulting functional is linear, so its value on x+y is the sum of its values at x and at y.
-/

theorem polarAddition (Q : QuadraticForm K V) (x y z : V) :
    QuadraticMap.polar Q (x+y) z =
    QuadraticMap.polar Q x z + QuadraticMap.polar Q y z := by
  exact Q.polar_add_left x y z

/-!
Theorem. Let B be symmetric and Q(x) = B(x,x). Then 2B(x,y) equals the polar form of Q at
x,y.

Proof. The cross-term identity gives the two mixed values. Symmetry identifies B(y,x) with
B(x,y), and their sum becomes twice B(x,y). This argument does not divide by two.
-/

theorem symmetricPolarization (B : V →ₗ[K] V →ₗ[K] K)
    (h : ∀ u v, B u v = B v u) (x y : V) :
    2*B x y = B (x+y) (x+y)-B x x-B y y := by
  rw [bilinearCrossTerms, h y x, two_mul]

/-!
Example. Rewrite the real quadratic x²+4xy+3y² as a difference of two squares.

Proof. Complete the square using the first two terms. The square of x+2y supplies 4y², one
y² more than needed. Subtract that surplus to obtain (x+2y)²−y².
-/

theorem squareCompletion (x y : ℝ) : x^2+4*x*y+3*y^2 = (x+2*y)^2-y^2 := by
  ring

/-!
Exercise. Prove Q(−x) = Q(x) for every quadratic form.

Hint. For the sign change use degree-two homogeneity. For the final equality expand the two
polar evaluations and compare the argument order.

Solution. View −x as the scalar multiple (−1)x. Homogeneity supplies a factor (−1)(−1),
which is one. The value is therefore unchanged.
-/

theorem quadraticSign (Q : QuadraticForm K V) (x : V) : Q (-x) = Q x := by
  simp

/-!
Exercise. Show that reversing the order of the inputs of the polar form has no effect.

Hint. For the sign change use degree-two homogeneity. For the final equality expand the two
polar evaluations and compare the argument order.

Solution. The sum x+y agrees with y+x. The two diagonal quantities subtracted from Q(x+y)
also have the same sum in either order. The whole difference therefore agrees after the
exchange.
-/

theorem polarSymmetric (Q : QuadraticForm K V) (x y : V) :
    QuadraticMap.polar Q x y = QuadraticMap.polar Q y x := by
  exact QuadraticMap.polar_comm Q x y

end

/-!
Reading note. QuadraticMap.polar is defined for functions by subtraction. A QuadraticForm
carries the extra laws. Keeping those levels separate explains why symmetry of the polar
expression needs so little.
-/

/-!
## 45. Symplectic vector spaces

[Read chapter 45](books/LinearAlgebra.pdf#page=205)

Prerequisites. 44 · Bilinear and quadratic forms.

An alternating pairing ω obeys ω(x,x)=0. It is nondegenerate when only zero pairs to zero
with every vector. Such a pairing is symplectic. In a symplectic plane ω((x,y),(u,v))=xv−yu.
A transformation preserving it is symplectic. A line is isotropic since every two of its
vectors are proportional. In the plane it is already maximal among isotropic subspaces.

Example. Use the shear S(x,y) = (x+2y,y), so t = 2. The unit square has fixed bottom edge,
while the top moves two units right, from (0,1),(1,1) to (2,1),(3,1). Its new side vectors
(1,0) and (2,1) still have signed area one.
-/

theorem case45 (x : ℝ) :
    let S := fun p : ℝ × ℝ => (p.1+2*p.2,p.2)
    S (x,0) = (x,0) ∧ S (x,1) = (x+2,1) ∧
    S (0,1) = (2,1) ∧ S (1,1) = (3,1) ∧ (1*1-0*2 : ℝ) = 1 := by
  norm_num

/-!
Theorem. For any t in K the shear (x,y) ↦ (x + ty,y) preserves the standard alternating form
on K².

Proof. For two transformed vectors the pairing becomes (x + ty)v − y(u + tv). The two extra
terms tyv and ytv cancel, leaving xv − yu.
-/

section
variable {K : Type} [Field K]

theorem symplecticShear (t x y u v : K) :
    (x+t*y)*v - y*(u+t*v) = x*v-y*u := by
  ring

end

/-!
Scope. A simultaneous shear of two vectors preserves their alternating pairing for every
field parameter. In higher even dimensions determinant one alone does not force preservation
of the symplectic form.

### Problems
-/

/-!
Exercise. For which a,b is (x,y) ↦ (ax,by) symplectic on K²?

Hint. In higher even dimensions determinant one alone does not force preservation of the
symplectic form.

Solution. The pairing is multiplied by ab. Testing on the standard basis forces ab = 1,
which also suffices for all pairs.
-/

theorem workshop45 {F : Type} [Field F] (a b : F) :
    (∀ x y u v : F, a*x*(b*v) - b*y*(a*u) = x*v-y*u) ↔ a*b = 1 := by
  constructor
  · intro h
    simpa using h 1 0 0 1
  · intro h x y u v
    calc
      _ = a*b*(x*v-y*u) := by ring
      _ = _ := by rw [h, one_mul]

/-!
Workshop. Scale the horizontal coordinate by 1+t and the vertical by 1−t. Measure the signed
area of the transformed unit square, in contrast to a shear. Write F(t) = (1+t)·(1−t).

Example. In this model t = 2 gives F(t) = (1+(2))·(1−(2)) = −3.
-/

theorem lab45Reading :
    ((1+(2))*(1-(2)) : ℝ) = -3 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 1 − t². The coefficients in ascending order are 1, 0 and
−1.
-/

theorem lab45Collect (t : ℝ) :
    (1+t)*(1-t) = 1 - t^2 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (−1)·(t − (0))² + (1). The square is nonnegative, so the maximum is 1,
attained at 0.
-/

theorem lab45Sharp (t : ℝ) :
    ((1+t)*(1-t) ≤ 1) ∧
    ((1+(0))*(1-(0)) : ℝ) = 1 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading −3.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−1)·(t − (2))·(t − (−2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −2.
-/

theorem lab45Recover (t : ℝ) :
    (1+t)*(1-t) = -3 ↔ t = 2 ∨ t = -2 := by
  have he : ((1+t)*(1-t)) - (-3) =
      (-1)*(t-(2))*(t-(-2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 46. Multilinear maps and tensors

[Read chapter 46](books/LinearAlgebra.pdf#page=207)

Prerequisites. 14 · Bases and coordinate maps • 20 · Duality and annihilators.

A tensor product turns bilinear measurements into linear ones. Start with formal linear
combinations of pairs. Take the quotient by the span of every relation expressing additivity
and scalar compatibility in either position. Write x ⊗ y for the class of a pair. Such pure
tensors span the quotient, although their sums need not be pure. Evaluating a linear
functional against one slot is called contraction.

Example. Let L be the linear lift of the real dot product. Pairing e₁ = (1,0) with e₂ =
(0,1) gives L(e₁ ⊗ e₂) = 0. Pairing e₁ with itself gives L(e₁ ⊗ e₁) = 1.
-/

theorem case46 (L : (ℝ × ℝ) ⊗[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x y : ℝ × ℝ, L (x ⊗ₜ[ℝ] y) = x.1*y.1 + x.2*y.2) :
    L ((1,0) ⊗ₜ[ℝ] (0,1)) = 0 ∧ L ((1,0) ⊗ₜ[ℝ] (1,0)) = 1 := by
  rw [h, h]
  norm_num

/-!
Theorem. Every bilinear map B from V × W to U over K has exactly one linear extension on V ⊗
W taking x ⊗ y to B(x,y).

Proof. On the free space on pairs, extend the assigned values linearly. Bilinearity kills
the defining relations, so the map descends to the quotient. Pure tensors span that
quotient, forcing uniqueness.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem tensorExtension (B : V →ₗ[K] W →ₗ[K] U) :
    ∃! F : V ⊗[K] W →ₗ[K] U, ∀ x y, F (x ⊗ₜ[K] y) = B x y := by
  refine ⟨TensorProduct.lift B, fun x y => ?_, fun F h => ?_⟩
  · exact TensorProduct.lift.tmul x y
  · exact TensorProduct.ext' fun x y => (h x y).trans
      (TensorProduct.lift.tmul x y).symm

end

/-!
Scope. The tensor product supplies both existence and uniqueness of a linear lift of a
bilinear map. The tensor map accepts arbitrary sums of pure tensors. Verifying bilinearity
is what makes that extension well defined.

### Problems
-/

/-!
Exercise. Let L be the linear functional on the tensor square of the real plane induced by
the dot product. Compute L((1,1) ⊗ (2,−1)).

Hint. The tensor map accepts arbitrary sums of pure tensors. Verifying bilinearity is what
makes that extension well defined.

Solution. The lifting identity evaluates a pure tensor by the original pairing. The two
coordinate products add to 1·2 + 1·(−1) = 1.
-/

theorem workshop46 (L : (ℝ × ℝ) ⊗[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x y : ℝ × ℝ, L (x ⊗ₜ[ℝ] y) = x.1*y.1 + x.2*y.2) :
    L ((1,1) ⊗ₜ[ℝ] (2,-1)) = 1 := by
  rw [h]
  norm_num

/-!
Workshop. Contract (t,1) ⊗ (2,t−3) with the dot product. The two coordinate products
contribute separately. Write F(t) = t·2+1·(t−3).

Example. In this model t = 1 gives F(t) = (1)·2+1·((1)−3) = 0.
-/

theorem lab46Reading :
    ((1)*2+1*((1)-3) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 3·t − 3, only the linear term changes sign. Subtraction gives −6·t.
-/

theorem lab46Reversal (t : ℝ) :
    (-t)*2+1*((-t)-3) - (t*2+1*(t-3)) = -6*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 3·h. This increment is
independent of the starting input.
-/

theorem lab46Increment (t h : ℝ) :
    (t+h)*2+1*((t+h)-3) - (t*2+1*(t-3)) = 3*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 3 is nonzero. Subtract −3 and divide by 3. Thus t = (y − (−3))/(3).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab46Inverse (t y : ℝ) :
    t*2+1*(t-3) = y ↔ t = (y-(-3))/(3) := by
  constructor <;> intro he <;> linarith

/-!
### Workshop 71 · The universal property of tensors

A bilinear operation in two variables becomes linear after changing its domain. The tensor
product is designed to make this conversion unambiguous for every target space.

Definition. The tensor product V ⊗ W is generated by pure tensors x ⊗ y, subject to
linearity in each input and the identification (ax) ⊗ y = x ⊗ (ay). Equal tensors can have
different sum representations.

One construction starts with a free vector space on formal pairs. Impose the bilinear rules
by quotienting by the span of their differences. A bilinear map vanishes on those
differences after linear extension, so its value is well defined on each quotient class.

Reading note. A general tensor is a finite sum of pure tensors. Treating every tensor as a
single pure tensor would lose essential information.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. For vectors x,y and scalar a, show that a can be moved from the first input of a pure
tensor to the second.

Proof. Linearity in the first variable makes (ax) ⊗ y equal to a times x ⊗ y. Linearity in
the second gives x ⊗ (ay) equal to that same scalar multiple.
-/

theorem tensorBalance (x : V) (y : W) (a : K) :
    (a • x) ⊗ₜ[K] y = x ⊗ₜ[K] (a • y) := by
  exact TensorProduct.smul_tmul a x y

/-!
Theorem. Every bilinear map B from V and W to U factors uniquely as a linear map on V ⊗ W
taking x ⊗ y to B(x,y).

Proof. Assign the proposed values on generators and extend linearly to formal sums.
Bilinearity respects each defining relation, so the assignment descends to the tensor
product. Any two linear maps agreeing on all generators agree on every sum, giving
uniqueness.
-/

theorem bilinearLiftUnique (B : V →ₗ[K] W →ₗ[K] U) :
    ∃! L : V ⊗[K] W →ₗ[K] U, ∀ x y, L (x ⊗ₜ[K] y) = B x y := by
  refine ⟨TensorProduct.lift B, fun x y => ?_, fun L h => ?_⟩
  · exact TensorProduct.lift.tmul x y
  · exact TensorProduct.ext' fun x y => (h x y).trans
      (TensorProduct.lift.tmul x y).symm

/-!
Example. Expand (u+v) ⊗ (x+y) into four pure tensors.

Proof. Separate the first sum to get u ⊗ (x+y) plus v ⊗ (x+y). In each of these two terms
split the second sum. This yields exactly the four pairings.
-/

theorem tensorExpansion (u v : V) (x y : W) :
    (u+v) ⊗ₜ[K] (x+y) = (u ⊗ₜ[K] x + u ⊗ₜ[K] y) +
      (v ⊗ₜ[K] x + v ⊗ₜ[K] y) := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]

/-!
Exercise. Show that the canonical exchange of factors sends x ⊗ y to y ⊗ x.

Hint. Follow each pure tensor through the defining rule for a map. To prove equality, check
the maps on a generating set.

Solution. The reversed pairing is bilinear, so it induces a linear map in the required
direction. Swapping again gives the identity on the generators. Hence this is precisely the
canonical equivalence of the two tensor products.
-/

theorem tensorSwap (x : V) (y : W) :
    TensorProduct.comm K V W (x ⊗ₜ[K] y) = y ⊗ₜ[K] x := by
  exact TensorProduct.comm_tmul K V W x y

/-!
Exercise. For endomorphisms S and T on the two factors, evaluate the induced map S ⊗ T at x
⊗ y.

Hint. Follow each pure tensor through the defining rule for a map. To prove equality, check
the maps on a generating set.

Solution. The assignment (x,y) ↦ Sx ⊗ Ty is bilinear because S and T are linear. Its unique
linear extension is the induced map on the tensor product, so the value must be Sx ⊗ Ty.
-/

theorem tensorMapPair (S : End K V) (T : End K W) (x : V) (y : W) :
    TensorProduct.map S T (x ⊗ₜ[K] y) = S x ⊗ₜ[K] T y := by
  exact TensorProduct.map_tmul S T x y

end

/-!
Reading note. The command refine first proposes TensorProduct.lift B as a witness.
TensorProduct.ext' closes uniqueness from agreement on every pure tensor, without specifying
coordinates for the surrounding spaces.
-/

/-!
### Workshop 72 · Tensor bases and geometry

Why does a product of vector spaces add dimensions while a tensor product multiplies them? A
coordinate in the tensor product records a pair of basis labels.

Definition. Given bases b and c, the tensor basis is indexed by pairs (i,j) with vector bᵢ ⊗
cⱼ. For real inner product spaces the canonical pairing of pure tensors multiplies the
pairings in the two factors.

Let b∗ᵢ and c∗ⱼ denote coordinate functionals. The product b∗ᵢ(x)c∗ⱼ(y) is bilinear. Its
lift reads one chosen coefficient of a tensor expansion. Applying it to a vanishing sum
forces that coefficient to vanish, one pair at a time.

Reading note. The product rule for norms below concerns a pure tensor. For sums, one must
include cross terms when expanding the squared norm.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. Evaluate the tensor basis associated with b and c at the pair (i,j).

Proof. Its construction pairs the two labeled basis vectors by the tensor map. The lifted
products of coordinate functionals read one at the chosen pair and zero on every other pair,
identifying this vector as bᵢ ⊗ cⱼ.
-/

theorem pairedBasisElement {ι κ : Type} (b : Basis ι K V) (c : Basis κ K W)
    (i : ι) (j : κ) : b.tensorProduct c (i,j) = b i ⊗ₜ[K] c j := by
  exact Basis.tensorProduct_apply b c i j

/-!
Theorem. For finite-dimensional spaces over the same field, the dimension of their tensor
product is the product of their dimensions.

Proof. Choose a basis of each space. Bilinearity expands every pure tensor in the paired
family. This suffices for spanning, and the lifted coordinate products establish
independence. The size of the Cartesian product of the two finite index sets is the product
of their sizes.
-/

theorem pairedDimension [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V ⊗[K] W) = finrank K V * finrank K W := by
  exact Module.finrank_tensorProduct

/-!
Example. If V has dimension two and W has dimension three, find the dimension of V ⊗ W.

Proof. A two-element basis paired with a three-element basis gives two rows of three labels
each. By the dimension formula these six labels account for the entire tensor product.
-/

theorem tensorTwoByThree [FiniteDimensional K V] [FiniteDimensional K W]
    (hv : finrank K V = 2) (hw : finrank K W = 3) :
    finrank K (V ⊗[K] W) = 6 := by
  rw [pairedDimension, hv, hw]

/-!
Exercise. For four vectors of the same real inner product space, evaluate the inner product
of x ⊗ y and u ⊗ v.

Hint. For the two geometry questions, start from the defining inner product on pure tensors,
then specialize both arguments to the same vector.

Solution. First pair x with u and y with v. Multiplying the two numbers gives a pairing
bilinear in each tensor’s two generating inputs. It extends in each argument by the
universal property. This is the defining product inner product.
-/

theorem tensorRealPairing (x y u v : H) :
    ⟪x ⊗ₜ[ℝ] y, u ⊗ₜ[ℝ] v⟫ = ⟪x,u⟫ * ⟪y,v⟫ := by
  exact TensorProduct.inner_tmul ℝ x u y v

/-!
Exercise. Find the norm of x ⊗ y in the tensor square of a real inner product space.

Hint. For the two geometry questions, start from the defining inner product on pure tensors,
then specialize both arguments to the same vector.

Solution. The squared norm is the self-pairing. By the preceding result this equals
‖x‖²‖y‖². Both lengths are nonnegative, so taking the nonnegative square root gives ‖x‖‖y‖.
-/

theorem tensorRealLength (x y : H) : ‖x ⊗ₜ[ℝ] y‖ = ‖x‖ * ‖y‖ := by
  exact TensorProduct.norm_tmul x y

end

/-!
Reading note. The space H in the last two declarations has a real inner product. The tensor
product uses the same base field in both factors. In contrast, the dimension theorem uses
arbitrary fields and ordinary vector spaces.
-/

/-!
## 47. Alternating maps and exterior powers

[Read chapter 47](books/LinearAlgebra.pdf#page=212)

Prerequisites. 21 · Determinants and orientation • 46 · Multilinear maps and tensors.

An alternating map is multilinear and vanishes when two arguments agree. The exterior power
is the quotient of the tensor power by the span of tensors with repeated arguments. The
class of a pure tensor is a wedge. A map T acts on every factor and respects the
repeated-vector relations. In dimension two the coefficient of e₁ ∧ e₂ measures signed area.

Example. The area form takes (2,0),(0,3) to 2·3−0·0 = 6. Reversing the arguments gives
0·0−3·2 = −6. This is the sign change for one exchange.
-/

theorem case47 :
    (2*3-0*0 : ℝ) = 6 ∧ (0*0-3*2 : ℝ) = -6 := by norm_num

/-!
Theorem. Interchanging two distinct slots of an alternating multilinear map over K negates
the value.

Proof. Insert the sum of the two arguments in both slots. The result is zero by alternation.
Expand the two sums. Repeated-argument terms vanish, so the original and swapped values add
to zero.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem alternatingSwap {I : Type} [DecidableEq I] (f : V [⋀^I]→ₗ[K] W) (v : I → V)
    {i j : I} (h : i ≠ j) : f (v ∘ Equiv.swap i j) = -f v := by
  exact f.map_swap v h

end

/-!
Scope. The two slots must be distinct. In characteristic two the sign change has no visible
effect. In characteristic two, skew symmetry alone cannot force repeated arguments to give
zero. Alternation includes that condition.

### Problems
-/

/-!
Exercise. Over the reals compute (e₁ + e₂) ∧ (e₁ − e₂).

Hint. In characteristic two, skew symmetry alone cannot force repeated arguments to give
zero. Alternation includes that condition.

Solution. The self-products vanish. The cross terms give −e₁ ∧ e₂ + e₂ ∧ e₁ = −2e₁ ∧ e₂.
-/

theorem workshop47 {E M : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup M] [Module ℝ M] (w : E →ₗ[ℝ] E →ₗ[ℝ] M)
    (h : ∀ v, w v v = 0) (u v : E) :
    w (u+v) (u-v) = (-2 : ℝ) • w u v := by
  have e := h (u+v)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at e
  simp only [map_add, LinearMap.add_apply, map_sub, h, neg_smul, two_smul]
  rw [eq_neg_of_add_eq_zero_right e]
  abel

/-!
Workshop. Wedge (1,t) with (t,4) and follow the coefficient of e₁ ∧ e₂. Zero marks
collinearity. Write F(t) = 1·4−t·t.

Example. In this model t = 2 gives F(t) = 1·4−(2)·(2) = 0.
-/

theorem lab47Reading :
    (1*4-(2)*(2) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 4 − t². The coefficients in ascending order are 4, 0 and
−1.
-/

theorem lab47Collect (t : ℝ) :
    1*4-t*t = 4 - t^2 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute −2·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab47Difference (t h : ℝ) :
    1*4-(t+h)*(t+h) +
      1*4-(t-h)*(t-h) -
      2*(1*4-t*t) = -2*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−1)·(t − (2))·(t − (−2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −2.
-/

theorem lab47Recover (t : ℝ) :
    1*4-t*t = 0 ↔ t = 2 ∨ t = -2 := by
  have he : (1*4-t*t) - (0) =
      (-1)*(t-(2))*(t-(-2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
### Workshop 67 · Alternating forms detect dependence

A repeated vector makes an alternating expression vanish. Multilinearity then turns this
obvious obstruction into a test that applies to any linearly dependent input list.

Definition. An alternating form F on a finite family of slots is linear in each slot
separately and is zero whenever two different slots contain equal vectors. The notation v\[i
← x\] replaces slot i by x.

In a dependence choose one coefficient different from zero. Divide by it to solve for that
vector. After expanding, the other slots have not changed. Hence each surviving expression
has a vector appearing twice, which is exactly the defining obstruction.

Reading note. For one fixed form, a zero output alone need not imply dependence. The zero
form vanishes even on a basis.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If vᵢ = vⱼ for i ≠ j, every alternating form evaluates to zero on v.

Proof. The distinct indices specify two different arguments of the form. Their values
coincide, so the defining vanishing condition for an alternating map applies directly.
-/

theorem repeatedSlotZero {ι : Type} (F : AlternatingMap K V K ι) (v : ι → V)
    (i j : ι) (h : v i = v j) (e : i ≠ j) : F v = 0 := by
  exact F.map_eq_zero_of_eq v h e

/-!
Theorem. An alternating scalar form on finitely many slots vanishes on a linearly dependent
family.

Proof. Express one vector as a linear combination of the others using a nonzero coefficient
in a relation. Linearity expands the form into a sum of evaluations with repeated vectors.
All summands vanish by the lemma. An empty combination also contributes zero.
-/

theorem dependentSlots {ι : Type} [Fintype ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (h : ¬ LinearIndependent K v) : F v = 0 := by
  exact F.map_linearDependent v h

/-!
Example. Replace the ith vector by the jth, with i ≠ j. Find the new value of F.

Proof. The update puts vⱼ into the ith slot while leaving slot j untouched. Two distinct
slots are now equal. The evaluation is therefore zero independently of the original value.
-/

theorem copiedSlot {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (h : i ≠ j) :
    F (Function.update v i (v j)) = 0 := by
  exact F.map_update_self v h

/-!
Exercise. Prove that replacing one slot by zero makes the whole form zero.

Hint. Set just one input to zero. To show independence, argue by contradiction using the
main theorem.

Solution. Hold all other inputs fixed. In the remaining variable the form is a linear
functional. Its value at the zero vector is zero by additivity and cancellation.
-/

theorem vanishingSlot {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i : ι) : F (Function.update v i 0) = 0 := by
  exact F.map_update_zero v i

/-!
Exercise. If a finite input list gives a nonzero alternating evaluation, prove that the
vectors are independent.

Hint. Set just one input to zero. To show independence, argue by contradiction using the
main theorem.

Solution. A dependence would imply zero evaluation by the theorem. That contradicts the
supplied nonzero value, so the family is linearly independent.
-/

theorem nonzeroDetects {ι : Type} [Fintype ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (h : F v ≠ 0) : LinearIndependent K v := by
  by_contra e
  exact h (dependentSlots F v e)

end

/-!
Reading note. AlternatingMap K V K ι designates scalar output and an index type ι. Using
Function.update alters one coordinate while keeping all other coordinates fixed.
-/

/-!
## 48. Projective spaces and Grassmannians

[Read chapter 48](books/LinearAlgebra.pdf#page=215)

Prerequisites. 47 · Alternating maps and exterior powers.

Projective points are lines through zero. Multiplying homogeneous coordinates by a common
nonzero scalar preserves the point. A Grassmannian records k-dimensional subspaces. Describe
a two-plane by the rows of a full-rank two-row matrix. Changing its row basis multiplies all
two-column minors by the same nonzero determinant. These minors, taken up to scale, are its
Plücker coordinates.

Example. For four columns a = (1,0), b = (0,1), c = (1,1), d = (1,2), the six minors are
1,1,2,−1,−1,1 in the order ab, ac, ad, bc, bd, cd. The three signed products are 1, 1, −2
and cancel.
-/

theorem case48 :
    let p := fun x y : ℝ × ℝ => x.1*y.2-x.2*y.1
    let a : ℝ × ℝ := (1,0)
    let b : ℝ × ℝ := (0,1)
    let c : ℝ × ℝ := (1,1)
    let d : ℝ × ℝ := (1,2)
    p a b * p c d = 1 ∧ -(p a c * p b d) = 1 ∧
    p a d * p b c = -2 ∧
    p a b*p c d - p a c*p b d + p a d*p b c = 0 := by
  norm_num

/-!
Theorem. For columns a,b,c,d in K², write \[ab\] for their two-column minor. Then
\[ab\]\[cd\] − \[ac\]\[bd\] + \[ad\]\[bc\] = 0.

Proof. Expand each minor as the difference of two products. In the twelve resulting
monomials each choice of two columns supplying the first coordinates occurs twice with
opposite signs.
-/

section
variable {K : Type} [Field K]

theorem pluckerFour (a b c d : K × K) :
    let p := fun x y : K × K => x.1*y.2-x.2*y.1
    p a b * p c d - p a c * p b d + p a d * p b c = 0 := by
  dsimp
  ring

end

/-!
Scope. This relation is a necessary test on six minors of four plane vectors. A collection
of candidate minors must satisfy compatibility relations before it describes a plane.

### Problems
-/

/-!
Exercise. Can p₁₂ = p₃₄ = 1 with all other minors zero come from a two-plane in K⁴?

Hint. A collection of candidate minors must satisfy compatibility relations before it
describes a plane.

Solution. Substitution gives 1 − 0 + 0 = 1. Since 1 ≠ 0, no matrix representing the plane
has those minors.
-/

theorem workshop48 {F : Type} [Field F] (a b c d : F × F) :
    let p := fun x y : F × F => x.1*y.2-x.2*y.1
    ¬ (p a b = 1 ∧ p c d = 1 ∧ p a c = 0 ∧ p a d = 0) := by
  intro p h
  obtain ⟨hab,hcd,hac,had⟩ := h
  have e : p a b * p c d - p a c * p b d + p a d * p b c = 0 := by
    dsimp [p]
    ring
  simp [hab,hcd,hac,had] at e

/-!
Workshop. Take the first two columns to be the coordinate vectors and the last two to be
(1,t),(t,2). Inspect the last minor. The first minor stays one throughout. Write F(t) =
1·2−t·t.

Example. In this model t = 1 gives F(t) = 1·2−(1)·(1) = 1.
-/

theorem lab48Reading :
    (1*2-(1)*(1) : ℝ) = 1 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2 − t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab48Reversal (t : ℝ) :
    1*2-(-t)*(-t) - (1*2-t*t) = 0 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (−1)·(t − (0))² + (2). The square is nonnegative, so the maximum is 2,
attained at 0.
-/

theorem lab48Sharp (t : ℝ) :
    (1*2-t*t ≤ 2) ∧
    (1*2-(0)*(0) : ℝ) = 2 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 1.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−1)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab48Recover (t : ℝ) :
    1*2-t*t = 1 ↔ t = 1 ∨ t = -1 := by
  have he : (1*2-t*t) - (1) =
      (-1)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 49. Representations and intertwiners

[Read chapter 49](books/LinearAlgebra.pdf#page=217)

Prerequisites. 16 · Linear maps and fibers • 20 · Duality and annihilators • 25 ·
Eigenvectors and invariant lines.

A group has an associative product, an identity and an inverse for each element. A
representation assigns invertible maps A(g) with A(gh)=A(g)A(h) and A(1)=I. A
subrepresentation is a subspace stable under all these maps. An irreducible representation
is nonzero and has no proper nonzero subrepresentation. An intertwiner satisfies FA(g)=B(g)F
for each g.

Example. The sum functional F(x,y) = x+y is unchanged by swapping the two coordinates. It
intertwines the swap with the identity on the real line. Its kernel is the line of pairs
(t,−t).
-/

theorem case49 (x y : ℝ) :
    y+x = x+y ∧ (x+y = 0 ↔ ∃ t : ℝ, (x,y) = (t,-t)) := by
  refine ⟨add_comm _ _, ?_⟩
  constructor
  · intro h
    exact ⟨x, by simp [show y = -x by linarith]⟩
  · rintro ⟨t,h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp

/-!
Theorem. If F intertwines two indexed families of linear operators A and B, then ker F is
invariant under every A(g).

Proof. For x in ker F, the intertwining relation gives F(A(g)x) = B(g)F(x) = B(g)0 = 0. The
calculation requires no group law.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem intertwinerKernel {G : Type} (A : G → Module.End K V)
    (B : G → Module.End K W)
    (F : V →ₗ[K] W) (h : ∀ g x, F (A g x) = B g (F x))
    (g : G) (x : V) (hx : x ∈ LinearMap.ker F) :
    A g x ∈ LinearMap.ker F := by
  rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp hx, map_zero]

end

/-!
Scope. Invariance of the kernel only needs an intertwining identity for each operator in the
family. Invariance of the kernel only uses the intertwining relation. A group law is
unnecessary for this step.

### Problems
-/

/-!
Exercise. What follows for a nonzero intertwiner between irreducible real representations?

Hint. Invariance of the kernel only uses the intertwining relation. A group law is
unnecessary for this step.

Solution. The kernel is invariant by the intertwining identity. It cannot be the whole
domain, so irreducibility forces it to be zero. Every image vector Tx is carried to
T(A(g)x), again an image vector. Since the image is nonzero, irreducibility forces it to be
the entire target. Thus T is bijective.
-/

theorem workshop49 {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {G : Type}
    (A : G → Module.End ℝ E) (B : G → Module.End ℝ F)
    (T : E →ₗ[ℝ] F) (hn : T ≠ 0) (h : ∀ g x, T (A g x) = B g (T x))
    (irE : ∀ S : Submodule ℝ E, (∀ g x, x ∈ S → A g x ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (irF : ∀ S : Submodule ℝ F, (∀ g x, x ∈ S → B g x ∈ S) →
      S = ⊥ ∨ S = ⊤) : Function.Bijective T := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply Or.resolve_right (irE _ ?_) (mt LinearMap.ker_eq_top.mp hn)
    intro g x hx
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp hx, map_zero]
  · apply LinearMap.range_eq_top.mp
    apply Or.resolve_left (irF _ ?_) (mt LinearMap.range_eq_bot.mp hn)
    rintro g y ⟨x, rfl⟩
    exact ⟨A g x, h g x⟩

/-!
Workshop. Let the group of order two swap the coordinates. Measure the defect of invariance
of the row (1,t) at (2,5) by subtracting its original value from its value after the swap.
Write F(t) = (5+2·t)−(2+5·t).

Example. In this model t = 1 gives F(t) = (5+2·(1))−(2+5·(1)) = 0.
-/

theorem lab49Reading :
    ((5+2*(1))-(2+5*(1)) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 3 − 3·t. The coefficients in ascending order are 3, −3 and
0.
-/

theorem lab49Collect (t : ℝ) :
    (5+2*t)-(2+5*t) = 3 - 3*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −3·h. This increment is
independent of the starting input.
-/

theorem lab49Increment (t h : ℝ) :
    (5+2*(t+h))-(2+5*(t+h)) - ((5+2*t)-(2+5*t)) = -3*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −3 is nonzero. Subtract 3 and divide by −3. Thus t = (y − (3))/(−3).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab49Inverse (t y : ℝ) :
    (5+2*t)-(2+5*t) = y ↔ t = (y-(3))/(-3) := by
  constructor <;> intro he <;> linarith

/-!
## 50. Matrix groups and Lie algebras

[Read chapter 50](books/LinearAlgebra.pdf#page=219)

Prerequisites. 7 · Products and transposes • 24 · Trace and cyclic symmetry • 49 ·
Representations and intertwiners.

Invertible square matrices form a group under multiplication. Near its identity a
differentiable curve has a first-order term I+tA. Multiplying two such curves in opposite
orders exposes AB−BA at second order when the curves are I+tA and I+tB. This bracket is
bilinear, alternating and satisfies the Jacobi identity. These three properties define a Lie
algebra.

Example. For the real matrix units E₁₂ and E₂₁, the first product is the projection onto the
first axis and the reverse product projects onto the second. Their commutator is diag(1,−1).
-/

theorem case50 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;1,0]
    A*B = !![1,0;0,0] ∧ B*A = !![0,0;0,1] ∧
    A*B-B*A = !![1,0;0,-1] := by
  dsimp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two]

/-!
Theorem. The bracket \[A,B\] = AB − BA of square matrices over K satisfies \[A,\[B,C\]\] +
\[B,\[C,A\]\] + \[C,\[A,B\]\] = 0.

Proof. Expand all three double brackets. By associativity each ordering of A,B,C occurs once
positively and once negatively. No two factors need to commute.
-/

section
variable {K : Type} [Field K]

theorem commutatorJacobi {I : Type} [Fintype I] (A B C : Matrix I I K) :
    let b := fun X Y : Matrix I I K => X*Y-Y*X
    b A (b B C) + b B (b C A) + b C (b A B) = 0 := by
  dsimp
  noncomm_ring

end

/-!
Scope. The Jacobi identity uses associativity of matrix multiplication. Pairwise commutation
is unnecessary. Expand brackets without changing factor order. In the Jacobi identity the
cancellation works word by word.

### Problems
-/

/-!
Exercise. Show that trace-zero real square matrices are closed under the commutator bracket.

Hint. Expand brackets without changing factor order. In the Jacobi identity the cancellation
works word by word.

Solution. For any real square matrices A and B of the same size, linearity gives tr(AB−BA) =
tr(AB)−tr(BA). Cyclicity makes this difference zero, even without separate trace
assumptions.
-/

theorem workshop50 {I : Type} [Fintype I] (A B : Matrix I I ℝ) :
    (A*B - B*A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-!
Workshop. Use upper and lower shears with the same parameter t. Subtract the top left entry
of the matrix product L(t)U(t) from that of U(t)L(t). Write F(t) = 1+t·t−1.

Example. In this model t = 3 gives F(t) = 1+(3)·(3)−1 = 9.
-/

theorem lab50Reading :
    (1+(3)*(3)-1 : ℝ) = 9 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab50Reversal (t : ℝ) :
    1+(-t)*(-t)-1 - (1+t*t-1) = 0 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 2·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab50Difference (t h : ℝ) :
    1+(t+h)*(t+h)-1 +
      1+(t-h)*(t-h)-1 -
      2*(1+t*t-1) = 2*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 9.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (3))·(t − (−3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3 or t = −3.
-/

theorem lab50Recover (t : ℝ) :
    1+t*t-1 = 9 ↔ t = 3 ∨ t = -3 := by
  have he : (1+t*t-1) - (9) =
      (1)*(t-(3))*(t-(-3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 51. Induced norms and duality

[Read chapter 51](books/LinearAlgebra.pdf#page=221)

Part 6 · Matrix and operator analysis. The absolute value on scalars is replaced by a norm
on vectors. A norm vanishes only at zero, scales by the absolute value of a scalar, and
obeys the triangle inequality. A bounded linear operator increases every length by at most a
fixed finite factor.

Prerequisites. 31 · Inner products and inequalities • 39 · Singular values and low rank.

The induced norm is the smallest nonnegative C bounding ‖Ax‖ by C‖x‖ for every x.
Equivalently on a nonzero space take the supremum of the ratios over nonzero inputs. The
dual norm uses the same rule for a functional. Testing a particular vector gives a lower
bound. To prove equality one also needs a uniform upper bound.

Example. The diagonal maps A = diag(3,1) and B = diag(2,1) stretch the first axis by 3 and
2. On any (x,y), their squared outputs are bounded by 9 and 4 times x²+y². The product has
bound 36, attained on (1,0), so the three operator norms are 3, 2 and 6.
-/

theorem case51 (x y : ℝ) :
    (3*x)^2+y^2 ≤ 9*(x^2+y^2) ∧ (2*x)^2+y^2 ≤ 4*(x^2+y^2) ∧
    (3*(2*x))^2+y^2 ≤ 36*(x^2+y^2) ∧
    ((3*(2*1))^2+0^2 : ℝ) = 36 := by
  refine ⟨?_,?_,?_,by norm_num⟩ <;> nlinarith [sq_nonneg y]

/-!
Theorem. For bounded linear operators A,B on a real inner product space, the operator norm
of A after B is at most ‖A‖‖B‖.

Proof. For every x, ‖A(Bx)‖ ≤ ‖A‖‖Bx‖ ≤ ‖A‖‖B‖‖x‖. The nonnegative factor ‖A‖‖B‖ is an
admissible bound in the definition of the operator norm.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem compositionBound (A B : H →L[ℝ] H) : ‖A.comp B‖ ≤ ‖A‖ * ‖B‖ := by
  exact A.opNorm_comp_le B

end

/-!
Scope. The operator norm controls composition of bounded linear maps on a real inner product
space. Equality in the norm product bound can fail if the top output direction of one factor
misses the top input direction of the other.

### Problems
-/

/-!
Exercise. Use the two coordinate projections on the real plane. Give sharp squared-norm
bounds for each and compute their composition.

Hint. Equality in the norm product bound can fail if the top output direction of one factor
misses the top input direction of the other.

Solution. Each output has squared length x² or y², bounded by x²+y². Equality occurs on the
corresponding unit coordinate vector, so both operator norms are one. Projecting (0,y) onto
the first axis gives zero for every y.
-/

theorem workshop51 (x y : ℝ) :
    x^2 ≤ x^2+y^2 ∧ y^2 ≤ x^2+y^2 ∧
    ((1 : ℝ)^2 = 1^2+0^2) ∧ ((1 : ℝ)^2 = 0^2+1^2) ∧
    (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (0,y) = (0,0) := by
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),
    le_add_of_nonneg_left (sq_nonneg _), by norm_num, by norm_num, rfl⟩

/-!
Workshop. For A=diag(3,1) and vector (t,2), measure the slack in the squared estimate with
proposed bound 3. Write F(t) = 9·(t²+2²)−((3·t)²+2²).

Example. In this model t = 2 gives F(t) = 9·((2)^2+2^2)−((3·(2))^2+2^2) = 32.
-/

theorem lab51Reading :
    (9*((2)^2+2^2)-((3*(2))^2+2^2) : ℝ) = 32 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 32. The coefficients in ascending order are 32, 0 and 0.
-/

theorem lab51Collect (t : ℝ) :
    9*(t^2+2^2)-((3*t)^2+2^2) = 32 := by
  ring

/-!
Exercise. Can two distinct parameters yield the same slack?

Hint. Compare zero and one.

Solution. Both give 32 because all variable terms cancel. The slack cannot distinguish these
two inputs.
-/

theorem lab51Collision :
    (9*((0)^2+2^2)-((3*(0))^2+2^2) : ℝ) = 9*((1)^2+2^2)-((3*(1))^2+2^2) ∧ (0 : ℝ) ≠ 1 := by
  norm_num

/-!
Exercise. Replace the proposed bound 3 by 2. Does it still hold for every input?

Hint. Look far along the fast axis.

Solution. At t=2 the squared image length is 40, while four times the squared input length
is 32. The proposed estimate fails.
-/

theorem lab51Obstruction :
    (3*(2:ℝ))^2+2^2 > 4*(2^2+2^2) := by
  norm_num

/-!
## 52. Positive cones and order

[Read chapter 52](books/LinearAlgebra.pdf#page=223)

Prerequisites. 38 · Quadratic forms and positivity • 44 · Bilinear and quadratic forms.

A real symmetric matrix D is positive semidefinite if xᵀDx ≥ 0 for every x, and positive
definite if the inequality is strict for every nonzero x. Positive semidefinite matrices
form a cone, closed under sums and nonnegative scaling. The Loewner order A ⪯ B means that
B−A lies in this cone. Compression tests only vectors of the form Cx.

Example. For A = I and B = diag(3,2), the difference B−A is diag(2,1). The compression by
the column (1,−1)ᵀ is the scalar 2·1²+1·(−1)² = 3.
-/

theorem case52 :
    ((3-1)*1^2 + (2-1)*(-1)^2 : ℝ) = 3 := by norm_num

/-!
Theorem. For square real matrices A,B with B − A positive semidefinite, CᵀBC − CᵀAC is
positive semidefinite for every compatible real C.

Proof. Factor the difference as Cᵀ(B − A)C. It is symmetric since B − A is symmetric, and
its quadratic form on x equals that of B − A on Cx, hence is nonnegative.
-/

section


theorem congruenceOrder {I J : Type} [Fintype I] [Finite J] (A B : Matrix I I ℝ)
    (C : Matrix I J ℝ) (h : (B-A).PosSemidef) :
    (Cᴴ * B * C - Cᴴ * A * C).PosSemidef := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact h.conjTranspose_mul_mul_same C

end

/-!
Scope. Congruence preserves semidefinite order even for singular rectangular compression
maps. Congruence preserves nonnegativity. A nontrivial kernel of the compressing matrix can
destroy strict positivity.

### Problems
-/

/-!
Exercise. Let C have two identical columns (a,b). Show that CᵀIC cannot be positive definite
by testing (1,−1).

Hint. Congruence preserves nonnegativity. A nontrivial kernel of the compressing matrix can
destroy strict positivity.

Solution. The vector is nonzero. Its image has coordinates a−a and b−b. Their squares sum to
zero, so the quadratic form vanishes there despite the strict positivity of I.
-/

theorem workshop52 :
    ((1,-1) : ℝ × ℝ) ≠ 0 ∧
    (∀ a b : ℝ, (a*1+a*(-1))^2 + (b*1+b*(-1))^2 = 0) := by
  constructor
  · simp
  · intro a b
    ring

/-!
Workshop. For difference diag(2,1) and one-column test C=(t,−1)ᵀ, evaluate the compressed
form. Write F(t) = 2·t²+(−1)².

Example. In this model t = 1 gives F(t) = 2·(1)^2+(−1)^2 = 3.
-/

theorem lab52Reading :
    (2*(1)^2+(-1)^2 : ℝ) = 3 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2·t² + 1, only the linear term changes sign. Subtraction gives 0.
-/

theorem lab52Reversal (t : ℝ) :
    2*(-t)^2+(-1)^2 - (2*t^2+(-1)^2) = 0 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(2)·p + (0). Set p = 0. Both
values become (1) + (2)·h².
-/

theorem lab52Symmetry (h : ℝ) :
    2*((0)+h)^2+(-1)^2 =
      2*((0)-h)^2+(-1)^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 3.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab52Recover (t : ℝ) :
    2*t^2+(-1)^2 = 3 ↔ t = 1 ∨ t = -1 := by
  have he : (2*t^2+(-1)^2) - (3) =
      (2)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 53. Spectral bounds and localization

[Read chapter 53](books/LinearAlgebra.pdf#page=225)

Prerequisites. 37 · The finite spectral theorem • 51 · Induced norms and duality.

The spectrum is the set of scalars λ for which A−λI is not invertible. For finite complex
matrices its largest modulus is the spectral radius. The Rayleigh quotient of x ≠ 0 is
⟨Ax,x⟩/‖x‖². On an eigenvector this gives the eigenvalue. For symmetric matrices an
orthonormal eigenbasis turns this quotient into a weighted average, with weights
proportional to squared coordinates.

Example. For diag(−4,2) the first coordinate vector has eigenvalue −4. The squared length
16x²+4y² never exceeds 16(x²+y²), with equality at (1,0). Thus the Euclidean operator norm
is exactly 4.
-/

theorem case53 (x y : ℝ) :
    (-4*x)^2 + (2*y)^2 ≤ 16*(x^2+y^2) ∧
    ((-4*1)^2+(2*0)^2 : ℝ) = 16 := by
  exact ⟨by nlinarith [sq_nonneg y], by norm_num⟩

/-!
Theorem. If x is a unit vector in a real inner product space and a bounded linear operator A
satisfies Ax = λx, then |λ| ≤ ‖A‖.

Proof. The vector norm of λx equals |λ| because x has norm 1. Substitute Ax and apply ‖Ax‖ ≤
‖A‖‖x‖.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem unitEigenvalueBound (A : H →L[ℝ] H) (x : H) (t : ℝ)
    (hx : ‖x‖ = 1) (h : A x = t • x) : |t| ≤ ‖A‖ := by
  simpa only [h, norm_smul, Real.norm_eq_abs, hx, mul_one]
    using A.le_opNorm x

end

/-!
Scope. The norm bound applies to each real eigenvalue witnessed by a unit vector. An
eigenvalue of small magnitude does not rule out a large norm. A nonzero nilpotent matrix
illustrates the distinction.

### Problems
-/

/-!
Exercise. Find the only possible eigenvalue of (x,y) ↦ (5y,0). What does the image of the
second unit vector tell you?

Hint. An eigenvalue of small magnitude does not rule out a large norm. A nonzero nilpotent
matrix illustrates the distinction.

Solution. If the eigenvalue were nonzero, the second equation would force y = 0, and the
first would then force x = 0. The first coordinate vector realizes eigenvalue zero. The
second unit vector maps to (5,0), so the operator norm is at least five.
-/

theorem workshop53 (x y t : ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (ht : 5*y = t*x) (hz : 0 = t*y) : t = 0 := by
  by_contra hn
  have hy := (mul_eq_zero.mp hz.symm).resolve_left hn
  rw [hy, mul_zero] at ht
  exact hne.elim (fun h => h ((mul_eq_zero.mp ht.symm).resolve_left hn))
    (fun h => h hy)

/-!
Workshop. Test the squared norm bound 4 for diag(−4,2) on (1,t). How far below the proposed
upper bound is the squared output? Write F(t) = 16·(1+t²)−(16+4·t²).

Example. In this model t = 1 gives F(t) = 16·(1+(1)^2)−(16+4·(1)^2) = 12.
-/

theorem lab53Reading :
    (16*(1+(1)^2)-(16+4*(1)^2) : ℝ) = 12 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 12·t². The coefficients in ascending order are 0, 0 and 12.
-/

theorem lab53Collect (t : ℝ) :
    16*(1+t^2)-(16+4*t^2) = 12*t^2 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 24·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab53Difference (t h : ℝ) :
    16*(1+(t+h)^2)-(16+4*(t+h)^2) +
      16*(1+(t-h)^2)-(16+4*(t-h)^2) -
      2*(16*(1+t^2)-(16+4*t^2)) = 24*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 12.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (12)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab53Recover (t : ℝ) :
    16*(1+t^2)-(16+4*t^2) = 12 ↔ t = 1 ∨ t = -1 := by
  have he : (16*(1+t^2)-(16+4*t^2)) - (12) =
      (12)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (12 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
### Workshop 36 · Locating eigenvalues by row sums

Computing an exact eigenvalue can be difficult. Can we enclose every eigenvalue in regions
found by scanning the entries, even if the matrix fails to diagonalize?

Definition. The ith Gershgorin disk of a complex matrix has center Aᵢᵢ and radius rᵢ equal
to the sum of absolute values of its off-diagonal row entries. Strict row diagonal dominance
means rᵢ < |Aᵢᵢ| for all i.

Select i so |vᵢ| is maximal. This number is positive since v is nonzero. After moving the
diagonal term to the left in row i, each term on the right is bounded by |Aᵢⱼ| times the
same number |vᵢ|.

Reading note. An eigenvalue lies in at least one disk. An individual disk may contain no
eigenvalues, so overlapping disks do not automatically assign one eigenvalue per row.
-/

section
variable {K V W U : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Lemma. If a complex coordinate u is nonzero and |(z−c)u| ≤ r|u|, then |z−c| ≤ r.

Proof. Multiplicativity of the absolute value rewrites the left side as |z−c||u|. The common
positive factor |u| can be divided out without reversing the inequality.
-/

theorem gershCancel (z c u : ℂ) (r : ℝ) (hu : u ≠ 0)
    (h : ‖(z-c)*u‖ ≤ r*‖u‖) : ‖z-c‖ ≤ r := by
  rw [norm_mul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)

/-!
Theorem. Every eigenvalue of a finite square complex matrix belongs to one of its closed
Gershgorin disks.

Proof. Take a nonzero eigenvector and choose a largest coordinate in absolute value. In that
row move the diagonal term across the equation. The triangle inequality bounds |(λ−Aᵢᵢ)vᵢ|
by rᵢ|vᵢ|. Apply the lemma to obtain the desired disk.
-/

theorem gershDisks (A : Matrix n n ℂ) (z : ℂ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) z) :
    ∃ i, z ∈ Metric.closedBall (A i i)
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  exact eigenvalue_mem_ball h

/-!
Example. For a real candidate x satisfying |x−2| ≤ 1 or |x−8| ≤ 2, compute the two possible
closed intervals.

Proof. The first inequality is equivalent to −1 ≤ x−2 ≤ 1. Adding 2 gives the interval
\[1,3\]. Adding 8 to the bounds in the second inequality gives \[6,10\].
-/

theorem gershRealIntervals (x : ℝ) : (|x-2| ≤ 1 ∨ |x-8| ≤ 2) ↔
    (1 ≤ x ∧ x ≤ 3) ∨ (6 ≤ x ∧ x ≤ 10) := by
  rw [abs_le, abs_le]
  apply or_congr <;> constructor <;> rintro ⟨h,k⟩ <;>
    constructor <;> linarith

/-!
Exercise. Prove that a strictly row diagonally dominant complex matrix has nonzero
determinant.

Hint. For strict row dominance rule out zero from every disk. For column dominance apply the
row criterion to the transpose.

Solution. Strict dominance places zero outside every disk. Hence zero cannot be an
eigenvalue. A singular square matrix would have a nonzero kernel vector and therefore
eigenvalue zero. The determinant criterion for singularity now gives the claim.
-/

theorem gershRowInvertible (A : Matrix n n ℂ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) :
    A.det ≠ 0 := by
  exact det_ne_zero_of_sum_row_lt_diag h

/-!
Exercise. Prove that strict column diagonal dominance also forces the determinant of a
complex matrix to be nonzero.

Hint. For strict row dominance rule out zero from every disk. For column dominance apply the
row criterion to the transpose.

Solution. Each column of A becomes a row of its transpose, with the same diagonal entry.
Apply the row result to the transpose and use invariance of the determinant under
transposition.
-/

theorem gershColumnInvertible (A : Matrix n n ℂ)
    (h : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ < ‖A j j‖) :
    A.det ≠ 0 := by
  exact det_ne_zero_of_sum_col_lt_diag h

end

/-!
Reading note. The type Metric.closedBall includes boundary points. The expression
Finset.univ.erase k removes precisely the diagonal index from the finite sum of absolute
values in row k.
-/

/-!
## 54. Majorization and mixing

[Read chapter 54](books/LinearAlgebra.pdf#page=228)

Prerequisites. 52 · Positive cones and order • 53 · Spectral bounds and localization.

Sort two vectors in decreasing order. The first majorizes the second when every initial sum
is at least as large and the total sums agree. A two-coordinate mix has a matrix with
nonnegative entries and all row and column sums one. Its outputs lie between the original
extremes. The algebraic formula also makes sense beyond the mixing interval, where those
weights may have opposite signs.

Example. Equal mixing of 5 and 1 gives 3 and 3. The sum remains 6, while the sum of squares
drops from 26 to 18.
-/

theorem case54 :
    ((5+1)/2 : ℝ) = 3 ∧ (3+3 : ℝ) = 5+1 ∧
    (5^2+1^2 : ℝ) = 26 ∧ (3^2+3^2 : ℝ) = 18 ∧ (18 : ℝ) < 26 := by
  norm_num

/-!
Theorem. For reals a,b and 0 ≤ t ≤ 1 put u = ta + (1−t)b and v = (1−t)a + tb. Then u² + v² ≤
a² + b².

Proof. Subtract the mixed sum of squares from the original one. Expansion gives
2t(1−t)(a−b)², a product of nonnegative factors.
-/

section


theorem mixingSquares (a b t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    (t*a+(1-t)*b)^2 + ((1-t)*a+t*b)^2 ≤ a^2+b^2 := by
  have e :=
    mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) (sq_nonneg (a-b))
  linarith

end

/-!
Scope. Two real coordinates mix with complementary nonnegative weights. Their squared sum
can decrease. For a nontrivial mix, equality of the two sums of squares forces a = b. Check
this by factoring the gap.

### Problems
-/

/-!
Exercise. For distinct real numbers a,b, when does the sum of squares stay constant under
the complementary mixing weights t and 1−t?

Hint. For a nontrivial mix, equality of the two sums of squares forces a = b. Check this by
factoring the gap.

Solution. The loss equals 2t(1−t)(a−b)². Since the final factor is positive, only t = 0 or t
= 1 can give equality. Each endpoint merely preserves or exchanges the coordinates.
-/

theorem workshop54 (a b t : ℝ) (h : a ≠ b) :
    (t*a+(1-t)*b)^2 + ((1-t)*a+t*b)^2 = a^2+b^2 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro e
    have q : t*(1-t)*(a-b)^2 = 0 := by linarith
    have k := (mul_eq_zero.mp q).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr h))
    exact (mul_eq_zero.mp k).imp_right (fun ht => by linarith)
  · rintro (rfl|rfl) <;> ring

/-!
Workshop. Mix 5 and 1. Study the sum of the two squared outputs for real t, distinguishing
admissible weights in \[0,1\] from extrapolation. Write F(t) = (1+4·t)²+(5−4·t)².

Example. In this model t = 1/2 gives F(t) = (1+4·(1/2))^2+(5−4·(1/2))^2 = 18.
-/

theorem lab54Reading :
    ((1+4*(1/2))^2+(5-4*(1/2))^2 : ℝ) = 18 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 32·t² − 32·t + 26, only the linear term changes sign. Subtraction
gives 64·t.
-/

theorem lab54Reversal (t : ℝ) :
    (1+4*(-t))^2+(5-4*(-t))^2 - ((1+4*t)^2+(5-4*t)^2) = 64*t := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (32)·(t − (1/2))² + (18). The square is nonnegative, so the minimum is 18,
attained at 1/2.
-/

theorem lab54Sharp (t : ℝ) :
    ((1+4*t)^2+(5-4*t)^2 ≥ 18) ∧
    ((1+4*(1/2))^2+(5-4*(1/2))^2 : ℝ) = 18 := by
  constructor
  · nlinarith [sq_nonneg (t - (1/2))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 18.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (32)·(t − (1/2))·(t − (1/2)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 1/2.
-/

theorem lab54Recover (t : ℝ) :
    (1+4*t)^2+(5-4*t)^2 = 18 ↔ t = 1/2 := by
  have he : ((1+4*t)^2+(5-4*t)^2) - (18) =
      (32)*(t-(1/2))*(t-(1/2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (32 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 55. Perturbations and residuals

[Read chapter 55](books/LinearAlgebra.pdf#page=230)

Prerequisites. 51 · Induced norms and duality • 53 · Spectral bounds and localization.

For an approximate eigenpair (λ,x) the residual is Bx−λx. Rescaling x rescales this
quantity, so fix ‖x‖=1 when comparing pairs. An operator perturbation E changes the action
on x by Ex. A small residual certifies a small defect in the equation. When two eigenvalues
nearly coincide, many directions can have small defects.

Example. Add 0.02 to the bottom-left entry of diag(1,3). At e₁ with eigenvalue estimate one,
the residual is (0,0.02). The perturbation sends (x,y) to (0,0.02x), so its norm bound 0.02
is attained at that same e₁.
-/

theorem case55 (x y : ℝ) :
    (0.02*x)^2 ≤ 0.02^2*(x^2+y^2) ∧
    ((1-1)^2+(0.02*1)^2 : ℝ) = 0.02^2 := by
  exact ⟨by nlinarith [sq_nonneg y], by norm_num⟩

/-!
Theorem. Suppose Ax = λx with ‖x‖ = 1 for bounded linear operators A,B on a real inner
product space. Then ‖Bx − λx‖ ≤ ‖B − A‖.

Proof. Replace λx by Ax. The residual is (B−A)x, so the operator norm bound and ‖x‖ = 1 give
the inequality.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem eigenResidual (A B : H →L[ℝ] H) (x : H) (t : ℝ)
    (hx : ‖x‖ = 1) (h : A x = t • x) : ‖B x - t • x‖ ≤ ‖B-A‖ := by
  simpa only [_root_.sub_apply, h, hx, mul_one]
    using (B-A).le_opNorm x

end

/-!
Scope. A unit eigenvector of the original operator gives a residual bound for the perturbed
operator. A small residual does not by itself guarantee proximity to an eigenvalue for a
strongly nonnormal matrix.

### Problems
-/

/-!
Exercise. For the unit diagonal vector (x,x) with x² = 1/2 and B = diag(1,1+ε), compute the
squared residual at 1 and the squared distance to the horizontal axis.

Hint. A small residual does not by itself guarantee proximity to an eigenvalue for a
strongly nonnormal matrix.

Solution. The squared length is twice 1/2. The residual is (0,εx), of squared length ε²/2.
The squared distance to the axis stays at x² = 1/2 even as ε approaches zero.
-/

theorem workshop55 (x ε : ℝ) (h : x^2 = 1/2) :
    x^2+x^2 = 1 ∧ (x-x)^2+((1+ε)*x-x)^2 = ε^2/2 ∧ x^2 = 1/2 := by
  refine ⟨by linarith, ?_, h⟩
  calc
    _ = ε^2*x^2 := by ring
    _ = _ := by rw [h]; ring

/-!
Workshop. Perturb the first column of diag(1,3) by (t,2t). At e₁ and λ=1, compute the
squared residual. Write F(t) = t²+(2·t)².

Example. In this model t = 1/10 gives F(t) = (1/10)^2+(2·(1/10))^2 = 1/20.
-/

theorem lab55Reading :
    ((1/10)^2+(2*(1/10))^2 : ℝ) = 1/20 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 5·t². The coefficients in ascending order are 0, 0 and 5.
-/

theorem lab55Collect (t : ℝ) :
    t^2+(2*t)^2 = 5*t^2 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(5)·p + (0). Set p = 0. Both
values become (0) + (5)·h².
-/

theorem lab55Symmetry (h : ℝ) :
    ((0)+h)^2+(2*((0)+h))^2 =
      ((0)-h)^2+(2*((0)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 1/20.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (5)·(t − (1/10))·(t − (−1/10)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 1/10 or t = −1/10.
-/

theorem lab55Recover (t : ℝ) :
    t^2+(2*t)^2 = 1/20 ↔ t = 1/10 ∨ t = -1/10 := by
  have he : (t^2+(2*t)^2) - (1/20) =
      (5)*(t-(1/10))*(t-(-1/10)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (5 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 56. Resolvents and pseudospectra

[Read chapter 56](books/LinearAlgebra.pdf#page=232)

Prerequisites. 8 · One-sided inverses • 55 · Perturbations and residuals.

For complex z with zI−T invertible, its inverse R(z) is the resolvent. The ε-pseudospectrum
consists of the spectrum together with points where ‖R(z)‖ exceeds 1/ε, for ε positive. A
triangular shear can amplify the inverse even far from its eigenvalues. In deriving inverse
identities, keep each inverse on the side where its defining cancellation is valid.

Example. For scalar operators A = 2 and B = 5, use R = 1/2 and S = 1/5. Their difference is
3/10, the same result as multiplying the gap 5−2 by both inverses.
-/

theorem case56 :
    (1/2 : ℝ)-1/5 = 3/10 ∧ (1/2 : ℝ)*(5-2)*(1/5) = 3/10 := by
  norm_num

/-!
Theorem. For square matrices over K, if RA = I and BS = I then R − S = R(B−A)S.

Proof. Distribute the middle difference. The first term RBS equals R by BS = I. The second
term RAS equals S by RA = I. Keep the factors in order.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem inverseDifference (R A B S : Matrix n n K) (h : R*A = 1) (k : B*S = 1) :
    R-S = R*(B-A)*S := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc R B S, k, h]
  simp

end

/-!
Scope. The two specified inverse equations suffice for the difference identity, without
spectral estimates. Keep the order of the two inverses fixed. Testing only diagonal examples
can hide an invalid reordering.

### Problems
-/

/-!
Exercise. For real square matrices set R = (zI−T)⁻¹ and S = (wI−T)⁻¹ wherever defined.
Express R−S.

Hint. Keep the order of the two inverses fixed. Testing only diagonal examples can hide an
invalid reordering.

Solution. The inverse-difference identity factors R−S as R((wI−T)−(zI−T))S. The middle term
is (w−z)I, so the result is (w−z)RS.
-/

theorem workshop56 {I : Type} [Fintype I] [DecidableEq I]
    (T R S : Matrix I I ℝ) (z w : ℝ)
    (h : R * (z • 1 - T) = 1) (k : (w • 1 - T) * S = 1) :
    R-S = (w-z) • (R*S) := by
  calc
    _ = R*((w • 1-T)-(z • 1-T))*S := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc R (w • 1-T), k, h]
      simp
    _ = _ := by
      rw [sub_sub_sub_cancel_right, ← sub_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]

/-!
Workshop. At z=1 let T have just one nonzero entry t above its diagonal. The inverse I+T
sends e₂ to (t,1). Study its squared length. Write F(t) = t²+1.

Example. In this model t = 3 gives F(t) = (3)^2+1 = 10.
-/

theorem lab56Reading :
    ((3)^2+1 : ℝ) = 10 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t² + 1, only the linear term changes sign. Subtraction gives 0.
-/

theorem lab56Reversal (t : ℝ) :
    (-t)^2+1 - (t^2+1) = 0 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 2·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab56Difference (t h : ℝ) :
    (t+h)^2+1 +
      (t-h)^2+1 -
      2*(t^2+1) = 2*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 10.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (3))·(t − (−3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3 or t = −3.
-/

theorem lab56Recover (t : ℝ) :
    t^2+1 = 10 ↔ t = 3 ∨ t = -3 := by
  have he : (t^2+1) - (10) =
      (1)*(t-(3))*(t-(-3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 57. Matrix functions and approximation

[Read chapter 57](books/LinearAlgebra.pdf#page=234)

Prerequisites. 43 · Cyclic modules and rational form • 56 · Resolvents and pseudospectra.

Write p(T) as a finite sum of scalar multiples of powers, with T⁰=I. To evaluate
efficiently, start with the leading coefficient times I and repeatedly multiply by T and add
the next coefficient times I. This is Horner evaluation. It needs no convergence assumption.
Infinite series would also require control of the tails.

Example. Two polynomial expressions in T, namely I+T and T²−I, give T³+T²−T−I in either
order. To see the cancellation, distribute and group equal powers of T.
-/

theorem case57 {R : Type} [Ring R] (T : R) :
    (1+T)*(T^2-1) = T^3+T^2-T-1 ∧
    (T^2-1)*(1+T) = T^3+T^2-T-1 := by
  constructor <;> noncomm_ring

/-!
Theorem. Any two polynomial functions of the same endomorphism T over K commute.

Proof. The product p(T)q(T) equals (pq)(T). Multiplication of scalar polynomials commutes,
so this is (qp)(T) = q(T)p(T).
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem polynomialCommutation (T : Module.End K V) (p q : Polynomial K) :
    Polynomial.aeval T p * Polynomial.aeval T q =
      Polynomial.aeval T q * Polynomial.aeval T p := by
  rw [← map_mul, ← map_mul, mul_comm p q]

end

/-!
Scope. Polynomial functions of one endomorphism commute, even in a noncommutative
endomorphism algebra. Polynomials of a single operator commute. Changing the operator in one
of the polynomials can break the calculation.

### Problems
-/

/-!
Exercise. Show that diag(1,0) cannot be a real polynomial in the two-dimensional identity
matrix, even though it commutes with that identity.

Hint. Polynomials of a single operator commute. Changing the operator in one of the
polynomials can break the calculation.

Solution. If p were such a polynomial, then p(I) = p(1)I would have equal diagonal entries.
The required entries would make p(1) equal to both zero and one.
-/

theorem workshop57 (p : Polynomial ℝ) :
    Polynomial.aeval (1 : Matrix (Fin 2) (Fin 2) ℝ) p ≠
      !![1, 0; 0, 0] := by
  intro h
  have e := Polynomial.aeval_algHom_apply
    (Algebra.ofId ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (1 : ℝ) p
  simp only [map_one] at e
  rw [e] at h
  have a := congrArg (fun M => M 0 0) h
  have b := congrArg (fun M => M 1 1) h
  simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] at a b
  linarith

/-!
Workshop. On an eigenvector with eigenvalue t, apply the polynomial filter (T+I)(T−2I).
Measure the signed multiplier. Write F(t) = (t+1)·(t−2).

Example. In this model t = 2 gives F(t) = ((2)+1)·((2)−2) = 0.
-/

theorem lab57Reading :
    (((2)+1)*((2)-2) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t² − t − 2. The coefficients in ascending order are −2, −1
and 1.
-/

theorem lab57Collect (t : ℝ) :
    (t+1)*(t-2) = t^2 - t - 2 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (1/2))² + (−9/4). The square is nonnegative, so the minimum is
−9/4, attained at 1/2.
-/

theorem lab57Sharp (t : ℝ) :
    ((t+1)*(t-2) ≥ -9/4) ∧
    (((1/2)+1)*((1/2)-2) : ℝ) = -9/4 := by
  constructor
  · nlinarith [sq_nonneg (t - (1/2))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (2))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −1.
-/

theorem lab57Recover (t : ℝ) :
    (t+1)*(t-2) = 0 ↔ t = 2 ∨ t = -1 := by
  have he : ((t+1)*(t-2)) - (0) =
      (1)*(t-(2))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 58. Hilbert spaces and adjoints

[Read chapter 58](books/LinearAlgebra.pdf#page=236)

Prerequisites. 33 · Projection and best approximation • 36 · Adjoints and unitary maps • 51
· Induced norms and duality.

A sequence is Cauchy when distances between sufficiently late terms become arbitrarily
small. A Hilbert space is an inner product space where each Cauchy sequence converges in the
space. The adjoint satisfies ⟨T∗x,y⟩=⟨x,Ty⟩ over the reals. In orthonormal coordinates it is
the transpose. The notation T∗T denotes composition.

Example. If T(x,y) = (2x,3y), then T∗T = diag(4,9). The inner product of T∗Tv with v is
4x²+9y², exactly the squared length of Tv. At v = (1,1) the two values are 13.
-/

theorem case58 (x y : ℝ) :
    (4*x)*x+(9*y)*y = (2*x)^2+(3*y)^2 ∧
    ((2*1)^2+(3*1)^2 : ℝ) = 13 := by
  exact ⟨by ring, by norm_num⟩

/-!
Theorem. For every bounded linear operator T on a real Hilbert space, the inner product of
T∗Tx with x equals ‖Tx‖².

Proof. Move T∗ to the second slot using the definition of adjoint. The result is the inner
product of Tx with itself, the square of its norm.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem adjointEnergy [CompleteSpace H] (T : H →L[ℝ] H) (x : H) :
    inner ℝ (ContinuousLinearMap.adjoint T (T x)) x = ‖T x‖^2 := by
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

end

/-!
Scope. Completeness provides the bounded adjoint on the real Hilbert space. The formula for
the adjoint uses the chosen inner product. A different metric can change the adjoint of the
same matrix.

### Problems
-/

/-!
Exercise. Prove that T∗T and T have the same kernel.

Hint. The formula for the adjoint uses the chosen inner product. A different metric can
change the adjoint of the same matrix.

Solution. If Tx = 0 then T∗Tx = 0 by linearity. Conversely T∗Tx = 0 makes ‖Tx‖² vanish,
forcing Tx = 0.
-/

theorem workshop58 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (x : E) :
    T.adjoint (T x) = 0 ↔ T x = 0 := by
  constructor
  · intro h
    have e : inner ℝ (T.adjoint (T x)) x = 0 := by rw [h, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro h
    rw [h, map_zero]

/-!
Workshop. Let T=diag(2,3) act on (t,1). Track the squared norm of the output. Write F(t) =
(2·t)²+3².

Example. In this model t = 1 gives F(t) = (2·(1))^2+3^2 = 13.
-/

theorem lab58Reading :
    ((2*(1))^2+3^2 : ℝ) = 13 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 4·t² + 9, only the linear term changes sign. Subtraction gives 0.
-/

theorem lab58Reversal (t : ℝ) :
    (2*(-t))^2+3^2 - ((2*t)^2+3^2) = 0 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(4)·p + (0). Set p = 0. Both
values become (9) + (4)·h².
-/

theorem lab58Symmetry (h : ℝ) :
    (2*((0)+h))^2+3^2 =
      (2*((0)-h))^2+3^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 13.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (4)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab58Recover (t : ℝ) :
    (2*t)^2+3^2 = 13 ↔ t = 1 ∨ t = -1 := by
  have he : ((2*t)^2+3^2) - (13) =
      (4)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (4 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 59. Compactness and Fredholm theory

[Read chapter 59](books/LinearAlgebra.pdf#page=238)

Prerequisites. 58 · Hilbert spaces and adjoints.

In a metric space a set is compact exactly when every sequence in it has a subsequence
converging to a point of the set. Relative compactness asks that its closure be compact. An
operator is compact if the unit ball has relatively compact image. In a finite-dimensional
real inner product space the closed unit ball is compact by the closed and bounded
criterion. In larger spaces one must check this step separately.

Example. The projection (x,y) ↦ (x,0) sends the Euclidean closed unit disk onto a closed
line segment. Indeed x²+y² ≤ 1 implies |x| ≤ 1, and each eligible x occurs by setting y = 0.
-/

theorem case59 (x : ℝ) : (∃ y : ℝ, x^2+y^2 ≤ 1) ↔ |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · rintro ⟨y,h⟩
    constructor <;> nlinarith [sq_nonneg y]
  · rintro ⟨h,k⟩
    exact ⟨0, by nlinarith⟩

/-!
Theorem. A linear endomorphism of a finite-dimensional real inner product space sends the
closed unit ball to a compact set.

Proof. Finite-dimensional Heine–Borel makes the ball compact. Every linear map on this
finite-dimensional space is continuous, and continuous images of compact sets are compact.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem compactBallImage [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] H) :
    IsCompact (T '' Metric.closedBall 0 1) := by
  let : ProperSpace H := FiniteDimensional.proper ℝ H
  exact (isCompact_closedBall (0 : H) 1).image T.continuous_of_finiteDimensional

end

/-!
Scope. Compactness here uses finite dimension and continuity. The unit ball itself may fail
compactness in infinite dimensions. In infinite dimensions a closed bounded ball can fail to
be compact. An orthonormal sequence is a direct test.

### Problems
-/

/-!
Exercise. Distinct unit coordinate vectors in the real square-summable sequence space have
distance √2. Show that no subsequence is Cauchy.

Hint. In infinite dimensions a closed bounded ball can fail to be compact. An orthonormal
sequence is a direct test.

Solution. Take tolerance one. Beyond any proposed index, successive terms of a subsequence
have distinct original indices, hence distance √2 greater than one. This also prevents
compactness of the closed unit ball.
-/

theorem workshop59 {E : Type} [MetricSpace E] (v : ℕ → E)
    (h : ∀ i j, i ≠ j → dist (v i) (v j) = Real.sqrt 2)
    (f : ℕ → ℕ) (hf : StrictMono f) : ¬ CauchySeq (v ∘ f) := by
  intro hc
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc 1 (by norm_num)
  have e := hN N le_rfl (N+1) (Nat.le_succ N)
  change dist (v (f N)) (v (f (N+1))) < 1 at e
  rw [h _ _ (hf (Nat.lt_succ_self N)).ne] at e
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-!
Workshop. To track the separation of two different coordinate directions after diagonal
scaling, take images (1,0) and (0,t). Measure squared distance. Write F(t) = (1−0)²+(0−t)².

Example. In this model t = 1 gives F(t) = (1−0)^2+(0−(1))^2 = 2.
-/

theorem lab59Reading :
    ((1-0)^2+(0-(1))^2 : ℝ) = 2 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t² + 1. The coefficients in ascending order are 1, 0 and 1.
-/

theorem lab59Collect (t : ℝ) :
    (1-0)^2+(0-t)^2 = t^2 + 1 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 2·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab59Difference (t h : ℝ) :
    (1-0)^2+(0-(t+h))^2 +
      (1-0)^2+(0-(t-h))^2 -
      2*((1-0)^2+(0-t)^2) = 2*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab59Recover (t : ℝ) :
    (1-0)^2+(0-t)^2 = 2 ↔ t = 1 ∨ t = -1 := by
  have he : ((1-0)^2+(0-t)^2) - (2) =
      (1)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 60. Trace ideals and energy

[Read chapter 60](books/LinearAlgebra.pdf#page=240)

Prerequisites. 24 · Trace and cyclic symmetry • 39 · Singular values and low rank • 59 ·
Compactness and Fredholm theory.

The Frobenius inner product sums entrywise products. Its squared norm adds squared column
lengths. This same sum is the trace of the Gram matrix. In an infinite orthonormal basis the
corresponding sum of squared image norms need not be finite. Finiteness is the
Hilbert–Schmidt condition. The finite calculation below involves no rearrangement of an
infinite series.

Example. For rows (1,2,0) and (−1,0,3), the squared column lengths are 2, 4 and 9. Adding
gives Gram trace 15.
-/

theorem case60 :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1,2,0;-1,0,3]
    (Aᵀ*A).trace = 15 := by
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-!
Theorem. For a finite real rectangular matrix A, tr(AᵀA) equals the sum of the squares of
all entries.

Proof. Diagonal entry j of AᵀA is the dot product of column j with itself. Summing those
squares over columns counts every entry once.
-/

section


theorem frobeniusEnergy {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    (Aᵀ*A).trace = ∑ j, ∑ i, (A i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

end

/-!
Scope. Both finite sums give the square of the real Frobenius norm. Trace of the Gram matrix
sums squared singular values. The spectral norm uses the largest singular value.

### Problems
-/

/-!
Exercise. For real Q with QᵀQ = I prove equality of the squared Frobenius norms of QA and A.

Hint. Trace of the Gram matrix sums squared singular values. The spectral norm uses the
largest singular value.

Solution. The Gram matrix of QA is AᵀQᵀQA = AᵀA by associativity. The traces give the two
squared norms.
-/

theorem workshop60 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (Q : Matrix I I ℝ) (A : Matrix I J ℝ) (hq : Qᵀ*Q = 1) :
    ((Q*A)ᵀ*(Q*A)).trace = (Aᵀ*A).trace := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q,
    hq, Matrix.one_mul]

/-!
Workshop. Replace the last entry of the worked matrix by t and sum the squares of its six
entries. Write F(t) = 1+2²+0+(−1)²+0+t².

Example. In this model t = 3 gives F(t) = 1+2^2+0+(−1)^2+0+(3)^2 = 15.
-/

theorem lab60Reading :
    (1+2^2+0+(-1)^2+0+(3)^2 : ℝ) = 15 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t² + 6, only the linear term changes sign. Subtraction gives 0.
-/

theorem lab60Reversal (t : ℝ) :
    1+2^2+0+(-1)^2+0+(-t)^2 - (1+2^2+0+(-1)^2+0+t^2) = 0 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (0))² + (6). The square is nonnegative, so the minimum is 6,
attained at 0.
-/

theorem lab60Sharp (t : ℝ) :
    (1+2^2+0+(-1)^2+0+t^2 ≥ 6) ∧
    (1+2^2+0+(-1)^2+0+(0)^2 : ℝ) = 6 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 15.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (3))·(t − (−3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3 or t = −3.
-/

theorem lab60Recover (t : ℝ) :
    1+2^2+0+(-1)^2+0+t^2 = 15 ↔ t = 3 ∨ t = -3 := by
  have he : (1+2^2+0+(-1)^2+0+t^2) - (15) =
      (1)*(t-(3))*(t-(-3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 61. Conditioning and sensitivity

[Read chapter 61](books/LinearAlgebra.pdf#page=242)

Part 7 · Numerical linear algebra. Distinguish a small change in the equations from a small
change in their solution. A residual measures the first. An inverse bound connects it to the
second. Every arithmetic identity in these experiments uses exact scalars unless rounding is
explicitly introduced.

Prerequisites. 8 · One-sided inverses • 31 · Inner products and inequalities • 39 · Singular
values and low rank.

Absolute sensitivity compares changes in solution and data. For invertible A, multiplying a
right-side error by A⁻¹ shows why the smallest stretch matters. Divide the error estimate by
‖x‖ and use ‖b‖ ≤ ‖A‖‖x‖ for b=Ax ≠ 0 to obtain the relative factor κ(A)=‖A‖‖A⁻¹‖. A large
factor permits large amplification in some directions.

Example. The map A = diag(1,0.01) takes a solution change (0,1) to a data change (0,0.01).
Its inverse is diag(1,100), whose squared output is at most 10,000 times the squared input.
The change along the second axis attains this bound.
-/

theorem case61 (x y : ℝ) :
    x^2+(100*y)^2 ≤ 10000*(x^2+y^2) ∧ (100*0.01 : ℝ) = 1 ∧
    ((100*0.01)^2 : ℝ) = 10000*0.01^2 := by
  exact ⟨by nlinarith [sq_nonneg x], by norm_num, by norm_num⟩

/-!
Theorem. Let A act linearly on a real inner product space with bounded linear left inverse
B. Then ‖x−y‖ ≤ ‖B‖ ‖Ax−Ay‖.

Proof. Linearity gives B(Ax−Ay) = BAx−BAy = x−y. Apply the operator norm bound to the data
difference.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem solutionSensitivity (A : H →ₗ[ℝ] H) (B : H →L[ℝ] H)
    (h : ∀ z, B (A z) = z) (x y : H) :
    ‖x-y‖ ≤ ‖B‖ * ‖A x - A y‖ := by
  simpa only [map_sub, h] using B.le_opNorm (A x - A y)

end

/-!
Scope. This is an absolute sensitivity bound assuming a bounded left inverse. A bound for
absolute error becomes a relative bound only after checking the relevant denominators.

### Problems
-/

/-!
Exercise. Bound the squared lengths under diag(3,1/5) and its inverse. Deduce the Euclidean
condition number.

Hint. A bound for absolute error becomes a relative bound only after checking the relevant
denominators.

Solution. The squared lengths are 9x²+y²/25 and x²/9+25y². Bound these by 9 and 25 times the
original squared length. The first and second unit axes respectively attain equality. The
maximal stretches multiply to 3·5 = 15.
-/

theorem workshop61 (x y : ℝ) :
    (3*x)^2 + (y/5)^2 ≤ 3^2*(x^2+y^2) ∧
    (x/3)^2 + (5*y)^2 ≤ 5^2*(x^2+y^2) ∧
    (3 : ℝ)*5 = 15 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-!
Workshop. For diag(1,0.01), perturb the data by (1,t). Calculate the squared change of the
solution using the inverse diagonal. Write F(t) = 1+(100·t)².

Example. In this model t = 1/100 gives F(t) = 1+(100·(1/100))^2 = 2.
-/

theorem lab61Reading :
    (1+(100*(1/100))^2 : ℝ) = 2 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 10000·t² + 1. The coefficients in ascending order are 1, 0
and 10000.
-/

theorem lab61Collect (t : ℝ) :
    1+(100*t)^2 = 10000*t^2 + 1 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(10000)·p + (0). Set p = 0. Both
values become (1) + (10000)·h².
-/

theorem lab61Symmetry (h : ℝ) :
    1+(100*((0)+h))^2 =
      1+(100*((0)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (10000)·(t − (1/100))·(t − (−1/100)). Since the leading
factor is nonzero, the zero-product law gives exactly t = 1/100 or t = −1/100.
-/

theorem lab61Recover (t : ℝ) :
    1+(100*t)^2 = 2 ↔ t = 1/100 ∨ t = -1/100 := by
  have he : (1+(100*t)^2) - (2) =
      (10000)*(t-(1/100))*(t-(-1/100)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (10000 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 62. Residuals and backward error

[Read chapter 62](books/LinearAlgebra.pdf#page=244)

Prerequisites. 61 · Conditioning and sensitivity.

A forward error compares a computed answer with the exact one. A backward error asks how
much the input must change to make the answer exact. With A fixed and only b adjustable, the
residual b−Ax is the negative of that adjustment. In rounded arithmetic the computed
residual can itself lose accuracy when two nearby numbers are subtracted.

Example. In 3x = 1 use x = 0.33. The residual is 1−3·0.33 = 0.01. The right-hand side must
decrease by this amount, giving 0.99 for an exact match.
-/

theorem case62 :
    (1-3*0.33 : ℝ) = 0.01 ∧ (3*0.33 : ℝ) = 1-0.01 ∧
    (1-0.01 : ℝ) = 0.99 := by norm_num

/-!
Theorem. For a linear map A and candidate x, Ax = b + d iff d = −(b−Ax).

Proof. Subtract b from the equation to isolate d. Reversing the subtraction negates the
residual. Conversely, adding this correction to b recovers Ax.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem rhsPerturbation (A : V →ₗ[K] W) (x : V) (b d : W) :
    A x = b + d ↔ d = -(b - A x) := by
  rw [neg_sub, eq_sub_iff_add_eq, add_comm, eq_comm]

end

/-!
Scope. The perturbation affects only the right-hand side and is exactly the negative
residual. State which inputs may move. Correcting b alone and perturbing both A and b give
different backward errors.

### Problems
-/

/-!
Exercise. Can residual 0.001 accompany absolute error 1?

Hint. State which inputs may move. Correcting b alone and perturbing both A and b give
different backward errors.

Solution. Yes. For 0.001x = 0.001, take x = 0. Its residual is 0.001 but the exact solution
is 1.
-/

theorem workshop62 :
    (0.001 : ℝ)*1 = 0.001 ∧ (0.001 : ℝ)-0.001*0 = 0.001 ∧
    |(1 : ℝ)-0| = 1 := by
  norm_num

/-!
Workshop. For the candidate t in 3x=1 measure the signed residual in exact arithmetic. Write
F(t) = 1−3·t.

Example. In this model t = 33/100 gives F(t) = 1−3·(33/100) = 1/100.
-/

theorem lab62Reading :
    (1-3*(33/100) : ℝ) = 1/100 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 1 − 3·t, only the linear term changes sign. Subtraction gives 6·t.
-/

theorem lab62Reversal (t : ℝ) :
    1-3*(-t) - (1-3*t) = 6*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −3·h. This increment is
independent of the starting input.
-/

theorem lab62Increment (t h : ℝ) :
    1-3*(t+h) - (1-3*t) = -3*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −3 is nonzero. Subtract 1 and divide by −3. Thus t = (y − (1))/(−3).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab62Inverse (t y : ℝ) :
    1-3*t = y ↔ t = (y-(1))/(-3) := by
  constructor <;> intro he <;> linarith

/-!
## 63. Orthogonal transformations

[Read chapter 63](books/LinearAlgebra.pdf#page=246)

Prerequisites. 9 · Triangular systems and LU • 33 · Projection and best approximation • 34 ·
Gram–Schmidt and QR.

A real orthogonal matrix Q satisfies QᵀQ=I and preserves squared lengths. A Householder
reflector uses P=uuᵀ for a unit normal u. It negates the normal component and fixes its
perpendicular complement. Idempotence alone ensures that a second application undoes the
first. The additional symmetry of P ensures length preservation.

Example. With P the horizontal projection, I−2P reflects across the vertical axis.
Subtracting twice (3,0) from (3,4) gives (−3,4). The next projection is (−3,0), so a second
reflection returns (3,4).
-/

theorem case63 :
    let P := fun p : ℝ × ℝ => (p.1,(0 : ℝ))
    let R := fun p : ℝ × ℝ => p - (2 : ℝ) • P p
    R (3,4) = (-3,4) ∧ R (-3,4) = (3,4) := by
  norm_num [Prod.ext_iff]

/-!
Theorem. For a linear projection P on a real inner product space with P² = P, applying I−2P
twice gives the identity.

Proof. Expand (I−2P)² = I−4P+4P². Idempotence cancels the last two terms. The algebra also
holds for oblique projections.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem reflectTwice (P : H →ₗ[ℝ] H) (h : ∀ x, P (P x) = P x) (x : H) :
    x - (2:ℝ) • P x - (2:ℝ) • P (x - (2:ℝ) • P x) = x := by
  rw [map_sub, map_smul, h]
  module

end

/-!
Scope. Idempotence gives an involution. An orthogonal reflection additionally requires a
self-adjoint projection. An involution need not preserve lengths. For a Householder
reflection choose an orthogonal projection.

### Problems
-/

/-!
Exercise. Which unit normal gives a reflector taking (0,2) to (2,0)?

Hint. An involution need not preserve lengths. For a Householder reflection choose an
orthogonal projection.

Solution. Take u = (−1,1) divided by √2. Twice the projection of (0,2) onto u is (−2,2).
Subtraction gives (2,0).
-/

theorem workshop63 :
    let a := 1 / Real.sqrt 2
    (-a)^2+a^2 = 1 ∧ 0-2*(2*a)*(-a) = 2 ∧ 2-2*(2*a)*a = 0 := by
  have h : (1 / Real.sqrt 2)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  dsimp
  constructor
  · rw [neg_sq, h]
    norm_num
  · constructor <;> linarith

/-!
Workshop. With P the horizontal projection, vary the coefficient in I−tP. On (3,4), track
the squared output length. The reflection at t=2 is across the vertical axis. Write F(t) =
(3−3·t)²+4².

Example. In this model t = 2 gives F(t) = (3−3·(2))^2+4^2 = 25.
-/

theorem lab63Reading :
    ((3-3*(2))^2+4^2 : ℝ) = 25 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 9·t² − 18·t + 25. The coefficients in ascending order are
25, −18 and 9.
-/

theorem lab63Collect (t : ℝ) :
    (3-3*t)^2+4^2 = 9*t^2 - 18*t + 25 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (9)·(t − (1))² + (16). The square is nonnegative, so the minimum is 16,
attained at 1.
-/

theorem lab63Sharp (t : ℝ) :
    ((3-3*t)^2+4^2 ≥ 16) ∧
    ((3-3*(1))^2+4^2 : ℝ) = 16 := by
  constructor
  · nlinarith [sq_nonneg (t - (1))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 25.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (9)·(t − (2))·(t − (0)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = 0.
-/

theorem lab63Recover (t : ℝ) :
    (3-3*t)^2+4^2 = 25 ↔ t = 2 ∨ t = 0 := by
  have he : ((3-3*t)^2+4^2) - (25) =
      (9)*(t-(2))*(t-(0)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (9 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 64. Computing eigenvalues

[Read chapter 64](books/LinearAlgebra.pdf#page=248)

Prerequisites. 26 · Similarity and characteristic roots • 34 · Gram–Schmidt and QR • 63 ·
Orthogonal transformations.

In a QR step write A=QR with Q orthogonal and R upper triangular. The next matrix RQ equals
QᵀAQ. Subtracting a scalar shift before this step and restoring it afterwards gives a
related iteration. The identity below explains why eigenvalues survive a step. An iteration
can preserve eigenvalues without making progress toward triangular form.

Example. Let Q exchange the two coordinates and let R = diag(2,8). The two products have
zero diagonals, with off-diagonal entries 8,2 or 2,8 respectively. Both determinants of tI
minus the product equal t²−16.
-/

theorem case64 (t : ℝ) :
    (!![t,-8;-2,t] : Matrix (Fin 2) (Fin 2) ℝ).det = t^2-16 ∧
    (!![t,-2;-8,t] : Matrix (Fin 2) (Fin 2) ℝ).det = t^2-16 := by
  constructor <;> simp [Matrix.det_fin_two] <;> ring

/-!
Theorem. For square Q,R over K, QR and RQ have the same characteristic polynomial.

Proof. Start with block rows (tI,Q) and (R,I). Eliminate Q using the lower row to get
det(tI−QR). Over K(t), eliminate R instead to get tⁿ det(I−RQ/t) = det(tI−RQ), where n is
the matrix size.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem qrSpectrum (Q R : Matrix n n K) :
    (Q*R).charpoly = (R*Q).charpoly := by
  exact Matrix.charpoly_mul_comm Q R

end

/-!
Scope. The cyclic exchange of square factors preserves the characteristic polynomial even
for singular factors. Exact preservation of the characteristic polynomial says nothing by
itself about the speed of QR convergence.

### Problems
-/

/-!
Exercise. Let Q and R be real square matrices of equal size, with Q invertible. Give a
direct similarity between QR and RQ.

Hint. Exact preservation of the characteristic polynomial says nothing by itself about the
speed of QR convergence.

Solution. Take P = Q⁻¹. Multiplying QR on the left by P and on the right by Q gives (PQ)RQ =
RQ by associativity.
-/

theorem workshop64 {I : Type} [Fintype I] [DecidableEq I]
    (Q R P : Matrix I I ℝ) (h : P*Q = 1) :
    P*(Q*R)*Q = R*Q := by
  rw [← Matrix.mul_assoc P, h, Matrix.one_mul]

/-!
Workshop. Take Q to be the coordinate swap and R=diag(2,8). For the product QR, evaluate the
determinant of tI−QR by the two-by-two rule. Write F(t) = t·t−8·2.

Example. In this model t = 4 gives F(t) = (4)·(4)−8·2 = 0.
-/

theorem lab64Reading :
    ((4)*(4)-8*2 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t² − 16, only the linear term changes sign. Subtraction gives 0.
-/

theorem lab64Reversal (t : ℝ) :
    (-t)*(-t)-8*2 - (t*t-8*2) = 0 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(1)·p + (0). Set p = 0. Both
values become (−16) + (1)·h².
-/

theorem lab64Symmetry (h : ℝ) :
    ((0)+h)*((0)+h)-8*2 =
      ((0)-h)*((0)-h)-8*2 := by
  ring

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (4))·(t − (−4)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 4 or t = −4.
-/

theorem lab64Recover (t : ℝ) :
    t*t-8*2 = 0 ↔ t = 4 ∨ t = -4 := by
  have he : (t*t-8*2) - (0) =
      (1)*(t-(4))*(t-(-4)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 65. Sparse direct solvers

[Read chapter 65](books/LinearAlgebra.pdf#page=250)

Prerequisites. 10 · Block systems and complements.

Represent a symmetric sparsity pattern by a graph with one vertex per variable. Connect
distinct vertices for each potentially nonzero off-diagonal entry. Eliminating a vertex
updates pairs of its remaining neighbors. An entry created at a previously zero position is
fill. The order of pivots therefore affects storage even for exactly equivalent systems.

Example. In a three-vertex path, the two endpoints have no direct coupling. Eliminating the
middle vertex with diagonal 2 and edge entries −1 updates the zero corner to −1/2. This
creates a connection between the endpoints.
-/

theorem case65 :
    (0-(-1)/2*(-1) : ℝ) = -1/2 ∧ (-1/2 : ℝ) ≠ 0 := by norm_num

/-!
Theorem. If a,b,c in K are nonzero, a zero entry updated by elimination with pivot a and
couplings c,b becomes 0−(c/a)b ≠ 0.

Proof. The quotient c/a is nonzero. Its product with b is nonzero, and negation preserves
nonvanishing.
-/

section
variable {K : Type} [Field K]

theorem fillEntry {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    0 - c/a*b ≠ 0 := by
  rw [zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hc ha) hb)

end

/-!
Scope. This single fill entry starts at zero and has nonzero couplings and pivot. New
nonzeros increase storage even when the answer is unchanged. Record fill before comparing
two orderings.

### Problems
-/

/-!
Exercise. For the three-vertex path, how does a zero coupling at an endpoint prevent
off-diagonal fill?

Hint. New nonzeros increase storage even when the answer is unchanged. Record fill before
comparing two orderings.

Solution. Each endpoint has just one neighbor. For a pair of distinct remaining vertices, at
least one of the couplings b and c is zero. Consequently the update 0−(c/a)b is zero for
every admissible pivot a.
-/

theorem workshop65 (a c b : ℝ) (h : b = 0 ∨ c = 0) :
    0 - (c/a)*b = 0 := by
  rcases h with rfl | rfl <;> simp

/-!
Workshop. Start with zero in the corner, pivot 2 and equal couplings t. Apply the scalar
Schur update to the corner. Write F(t) = 0−t/2·t.

Example. In this model t = −1 gives F(t) = 0−(−1)/2·(−1) = −1/2.
-/

theorem lab65Reading :
    (0-(-1)/2*(-1) : ℝ) = -1/2 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = −t²/2. The coefficients in ascending order are 0, 0 and
−1/2.
-/

theorem lab65Collect (t : ℝ) :
    0-t/2*t = -t^2/2 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute −h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab65Difference (t h : ℝ) :
    0-(t+h)/2*(t+h) +
      0-(t-h)/2*(t-h) -
      2*(0-t/2*t) = -h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading −1/2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−1/2)·(t − (−1))·(t − (1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = −1 or t = 1.
-/

theorem lab65Recover (t : ℝ) :
    0-t/2*t = -1/2 ↔ t = -1 ∨ t = 1 := by
  have he : (0-t/2*t) - (-1/2) =
      (-1/2)*(t-(-1))*(t-(1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-1/2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 66. Krylov spaces and shifts

[Read chapter 66](books/LinearAlgebra.pdf#page=252)

Prerequisites. 12 · Generating sets and span • 28 · Cayley–Hamilton and polynomials.

The order-k Krylov space is the span of v,Av,…,A to the power k−1 applied to v. Replacing A
by A−sI produces powers that are combinations of the old powers of no higher degree.
Reversing the shift gives the reverse containment. The one-step membership test below is the
first instance. Dependence ends the growth of the space.

Example. Take v = (1,0) and Av = (0,1). The shift Av−3v gives (−3,1). To span (x,y) with the
shifted pair, take y copies of (−3,1) and x+3y copies of (1,0). The horizontal adjustments
cancel.
-/

theorem case66 (x y : ℝ) :
    ((0:ℝ)-3*1, (1:ℝ)-3*0) = (-3,1) ∧
    ((x+3*y)*1 + y*(-3), (x+3*y)*0 + y*1) = (x,y) := by
  constructor
  · norm_num
  · apply Prod.ext <;> dsimp <;> ring

/-!
Theorem. Let S be a linear subspace containing v. For linear A and scalar s, Av−sv lies in S
iff Av lies in S.

Proof. The vector sv belongs to S. Add it to the shifted vector to recover Av, or subtract
it from Av to obtain the shift.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem shiftedMembership (S : Submodule K V) (A : V →ₗ[K] V)
    (v : V) (s : K) (h : v ∈ S) : A v - s • v ∈ S ↔ A v ∈ S := by
  have k := S.smul_mem s h
  exact ⟨fun e => by simpa using S.add_mem e k, fun e => S.sub_mem e k⟩

end

/-!
Scope. The inclusion of the starting vector in the subspace permits removal of a scalar
shift. Check that the starting vector lies in the subspace. Adding its multiple is then a
reversible operation inside that space.

### Problems
-/

/-!
Exercise. If v ≠ 0 and Av = 5v, how large is the Krylov space generated by v?

Hint. Check that the starting vector lies in the subspace. Adding its multiple is then a
reversible operation inside that space.

Solution. Every power sends v to a scalar multiple of v. The sequence starts with v itself,
so the space has dimension one.
-/

theorem workshop66 {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (v : E) (hv : v ≠ 0) (h : A v = (5 : ℝ) • v)
    (k : ℕ) :
    (A^k) v = (5 : ℝ)^k • v ∧ finrank ℝ (ℝ ∙ v) = 1 := by
  refine ⟨?_, finrank_span_singleton hv⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

/-!
Workshop. For v=e₁ and Av=(3,1), measure the squared norm after subtracting tv. The second
coordinate cannot be changed by this shift. Write F(t) = (3−t)²+1.

Example. In this model t = 3 gives F(t) = (3−(3))^2+1 = 1.
-/

theorem lab66Reading :
    ((3-(3))^2+1 : ℝ) = 1 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t² − 6·t + 10, only the linear term changes sign. Subtraction gives
12·t.
-/

theorem lab66Reversal (t : ℝ) :
    (3-(-t))^2+1 - ((3-t)^2+1) = 12*t := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (3))² + (1). The square is nonnegative, so the minimum is 1,
attained at 3.
-/

theorem lab66Sharp (t : ℝ) :
    ((3-t)^2+1 ≥ 1) ∧
    ((3-(3))^2+1 : ℝ) = 1 := by
  constructor
  · nlinarith [sq_nonneg (t - (3))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 1.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (3))·(t − (3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3.
-/

theorem lab66Recover (t : ℝ) :
    (3-t)^2+1 = 1 ↔ t = 3 := by
  have he : ((3-t)^2+1) - (1) =
      (1)*(t-(3))*(t-(3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 67. Conjugate gradients

[Read chapter 67](books/LinearAlgebra.pdf#page=254)

Prerequisites. 32 · Orthogonality and distance • 38 · Quadratic forms and positivity • 66 ·
Krylov spaces and shifts.

For symmetric positive definite A, the energy at x is xᵀAx/2−bᵀx. Along x+tp its change is
−t⟨p,r⟩+t²⟨p,Ap⟩/2, where r=b−Ax. Completing the square gives the minimizing step when p is
nonzero. Conjugate directions have zero pairing through A. The single line search below
needs only a nonzero denominator.

Example. With A = diag(2,1) and p = r = (1,1), the numerator is 2 and the denominator is 3.
At α = 2/3 the new residual is (−1/3,1/3). Its dot product with p is zero.
-/

theorem case67 :
    let a : ℝ := (1*1+1*1)/(1*2+1*1)
    a = 2/3 ∧ (1-a*2,1-a*1) = (-1/3,1/3) ∧
    1*(1-a*2)+1*(1-a*1) = 0 := by norm_num

/-!
Theorem. For a linear operator A on a real inner product space, put α = ⟨p,r⟩ divided by
⟨p,Ap⟩ with nonzero denominator. Then r−αAp is orthogonal to p.

Proof. Take the inner product with p and distribute. The subtracted term is α⟨p,Ap⟩ = ⟨p,r⟩,
leaving zero.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cgOrthogonality (A : H →ₗ[ℝ] H) (p r : H) (h : ⟪p, A p⟫ ≠ 0) :
    ⟪p, r - (⟪p, r⟫ / ⟪p, A p⟫) • A p⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h, sub_self]

end

/-!
Scope. A nonzero denominator gives orthogonality after one step. Convergence of the
iteration requires more. A zero search direction makes the step undefined. Positive
definiteness protects the denominator only for nonzero directions.

### Problems
-/

/-!
Exercise. In a real inner product space take A = 4I and p = r ≠ 0. Compute the line-search
step α and the new residual r−αAp.

Hint. A zero search direction makes the step undefined. Positive definiteness protects the
denominator only for nonzero directions.

Solution. The numerator is ‖r‖², and the denominator is four times that positive number.
Thus α = 1/4 and the new residual is r−r = 0.
-/

theorem workshop67 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E) (hr : r ≠ 0) :
    let a := ⟪r,r⟫ / ⟪r,(4 : ℝ) • r⟫
    a = 1/4 ∧ r - a • ((4 : ℝ) • r) = 0 := by
  have h : ⟪r,r⟫ / ⟪r,(4 : ℝ) • r⟫ = 1/4 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hn := norm_ne_zero_iff.mpr hr
    field_simp
  dsimp
  rw [h, smul_smul]
  norm_num

/-!
Workshop. With A=diag(2,1) and p=r=(1,1), measure the new residual against p after a trial
step t. Write F(t) = (1−2·t)+(1−t).

Example. In this model t = 2/3 gives F(t) = (1−2·(2/3))+(1−(2/3)) = 0.
-/

theorem lab67Reading :
    ((1-2*(2/3))+(1-(2/3)) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2 − 3·t. The coefficients in ascending order are 2, −3 and
0.
-/

theorem lab67Collect (t : ℝ) :
    (1-2*t)+(1-t) = 2 - 3*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −3·h. This increment is
independent of the starting input.
-/

theorem lab67Increment (t h : ℝ) :
    (1-2*(t+h))+(1-(t+h)) - ((1-2*t)+(1-t)) = -3*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −3 is nonzero. Subtract 2 and divide by −3. Thus t = (y − (2))/(−3).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab67Inverse (t y : ℝ) :
    (1-2*t)+(1-t) = y ↔ t = (y-(2))/(-3) := by
  constructor <;> intro he <;> linarith

/-!
## 68. Minimum residual methods

[Read chapter 68](books/LinearAlgebra.pdf#page=256)

Prerequisites. 33 · Projection and best approximation • 35 · Least squares and normal
equations • 66 · Krylov spaces and shifts.

Let x vary in an affine search space x₀+S. The residual b−Ax varies by vectors in A(S). A
minimum occurs when the residual is perpendicular to every available change. To see
necessity, minimize its squared length along each line. Sufficiency follows from the
squared-length identity below. GMRES uses a Krylov space for S.

Example. For r = (0,2) and d = (3,0) the dot product vanishes. The change adds nine to the
original squared length four, producing thirteen.
-/

theorem case68 :
    (0*3+2*0 : ℝ) = 0 ∧ (0^2+2^2 : ℝ) = 4 ∧
    ((0+3)^2+(2+0)^2 : ℝ) = 13 := by norm_num

/-!
Theorem. For orthogonal r,d in a real inner product space, ‖r‖² ≤ ‖r+d‖².

Proof. Pythagoras expresses the right side as ‖r‖² + ‖d‖². The extra term is nonnegative. In
GMRES, d ranges over changes in residual within the search space.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem residualMinimum (r d : H) (h : ⟪r, d⟫ = 0) :
    ‖r‖^2 ≤ ‖r+d‖^2 := by
  rw [pow_two, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r d h]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

end

/-!
Scope. Orthogonality to each allowed displacement supplies a residual comparison in a real
inner product space. A minimum residual need not give the minimum solution error when the
inverse strongly amplifies a direction.

### Problems
-/

/-!
Exercise. Minimize the norm of (1,3)−t(1,1) over real t.

Hint. A minimum residual need not give the minimum solution error when the inverse strongly
amplifies a direction.

Solution. Require the residual to be perpendicular to (1,1). This gives 4−2t = 0. At t = 2
the residual is (−1,1), and any change adds an orthogonal vector.
-/

theorem workshop68 (t : ℝ) :
    2 ≤ (1-t)^2+(3-t)^2 ∧ ((1-t)^2+(3-t)^2 = 2 ↔ t = 2) := by
  have h : (1-t)^2+(3-t)^2 = 2 + 2*(t-2)^2 := by ring
  rw [h]
  constructor
  · nlinarith [sq_nonneg (t-2)]
  · constructor
    · intro he
      have : (t-2)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    · intro he
      rw [he]
      norm_num

/-!
Workshop. For target (1,3) and direction (1,1), measure the squared residual at coefficient
t. Write F(t) = (1−t)²+(3−t)².

Example. In this model t = 2 gives F(t) = (1−(2))^2+(3−(2))^2 = 2.
-/

theorem lab68Reading :
    ((1-(2))^2+(3-(2))^2 : ℝ) = 2 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2·t² − 8·t + 10, only the linear term changes sign. Subtraction gives
16·t.
-/

theorem lab68Reversal (t : ℝ) :
    (1-(-t))^2+(3-(-t))^2 - ((1-t)^2+(3-t)^2) = 16*t := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 4·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab68Difference (t h : ℝ) :
    (1-(t+h))^2+(3-(t+h))^2 +
      (1-(t-h))^2+(3-(t-h))^2 -
      2*((1-t)^2+(3-t)^2) = 4*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (2))·(t − (2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2.
-/

theorem lab68Recover (t : ℝ) :
    (1-t)^2+(3-t)^2 = 2 ↔ t = 2 := by
  have he : ((1-t)^2+(3-t)^2) - (2) =
      (2)*(t-(2))*(t-(2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 69. Preconditioning

[Read chapter 69](books/LinearAlgebra.pdf#page=258)

Prerequisites. 17 · Rank and nullity • 65 · Sparse direct solvers • 67 · Conjugate
gradients.

Left preconditioning replaces Ax=b by BAx=Bb. A useful B makes the transformed system easier
to solve and is cheap to apply. Right preconditioning substitutes x=By instead, requiring
that the desired solution be reachable. For a matrix with nonzero diagonal, Jacobi scaling
divides each equation by its own diagonal entry.

Example. For A = diag(1,100), scale the second equation by 0.01. Applied to a general vector
(x,y), the resulting coefficient map sends (x,y) to (x,0.01·100y) = (x,y). The right-hand
side must be scaled in the same row.
-/

theorem case69 (x y : ℝ) : (x,0.01*(100*y)) = (x,y) := by
  exact Prod.ext rfl (by dsimp; ring)

/-!
Theorem. For linear A and injective linear B, BAx = Bb iff Ax = b.

Proof. Injectivity cancels B in the transformed equation. Applying B to the original
equation gives the converse.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem preconditionedSolutions (A : V →ₗ[K] W) (B : W →ₗ[K] U) (x : V) (b : W)
    (h : Function.Injective B) : B (A x) = B b ↔ A x = b := by
  exact h.eq_iff

end

/-!
Scope. An injective left transformation preserves both directions of the solution test.
Dropping injectivity may create spurious transformed solutions. Try a preconditioner that
kills the residual.

### Problems
-/

/-!
Exercise. Exhibit a vector that solves the horizontal projection of the equation v = 0
without solving the original equation.

Hint. Dropping injectivity may create spurious transformed solutions. Try a preconditioner
that kills the residual.

Solution. The vector (0,1) has first coordinate zero yet is itself nonzero. Projection
erases its second coordinate.
-/

theorem workshop69 :
    ∃ v : ℝ × ℝ, v.1 = 0 ∧ v ≠ 0 := by
  exact ⟨(0,1), rfl, by simp⟩

/-!
Workshop. For A=diag(1,100), multiply the second row by t. Record the signed discrepancy
between its new diagonal and the first diagonal. Write F(t) = 100·t−1.

Example. In this model t = 1/100 gives F(t) = 100·(1/100)−1 = 0.
-/

theorem lab69Reading :
    (100*(1/100)-1 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 100·t − 1. The coefficients in ascending order are −1, 100
and 0.
-/

theorem lab69Collect (t : ℝ) :
    100*t-1 = 100*t - 1 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 100·h. This increment is
independent of the starting input.
-/

theorem lab69Increment (t h : ℝ) :
    100*(t+h)-1 - (100*t-1) = 100*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 100 is nonzero. Subtract −1 and divide by 100. Thus t = (y −
(−1))/(100). Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab69Inverse (t y : ℝ) :
    100*t-1 = y ↔ t = (y-(-1))/(100) := by
  constructor <;> intro he <;> linarith

/-!
## 70. Iterative refinement

[Read chapter 70](books/LinearAlgebra.pdf#page=260)

Prerequisites. 62 · Residuals and backward error • 69 · Preconditioning.

An initial approximation y has error x−y. Recompute the residual and use a cheaper
approximate inverse B to estimate a correction. With the same B at every step the exact
error propagates by I−BA. If its norm is below one, the errors shrink geometrically.
Rounding in the residual or update adds a new term to this recurrence.

Example. For A = 2I and B = 0.4I the error update e−BAe is e−0.8e = 0.2e. Two exact steps
therefore leave 0.04 times the original error.
-/

theorem case70 (e : ℝ) :
    e-0.4*(2*e) = 0.2*e ∧ 0.2*(0.2*e) = 0.04*e := by
  constructor <;> ring

/-!
Theorem. For linear A,B with Ax = b, the error after updating y to y+B(b−Ay) is
(x−y)−BA(x−y).

Proof. Replace b by Ax. Linearity rewrites the residual as A(x−y). Regrouping the
subtraction gives the claim.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem refinementError (A : V →ₗ[K] W) (B : W →ₗ[K] V)
    (x y : V) (b : W) (h : A x = b) :
    x - (y+B (b-A y)) = (x-y) - B (A (x-y)) := by
  rw [map_sub A, h, sub_add_eq_sub_sub]

end

/-!
Scope. This is the exact error after a correction. Decay under iteration needs a separate
contraction estimate. Convergence needs control of repeated error propagation. An exact
update formula alone gives no contraction rate.

### Problems
-/

/-!
Exercise. For A = 2I and B = βI, which real scalars β make the refinement shrink every
nonzero error?

Hint. Convergence needs control of repeated error propagation. An exact update formula alone
gives no contraction rate.

Solution. The error factor is 1−2β. Its absolute value is below one exactly when −1 < 1−2β <
1, which simplifies to 0 < β < 1.
-/

theorem workshop70 (b : ℝ) : |1-2*b| < 1 ↔ 0 < b ∧ b < 1 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Workshop. Use A=2I and B=tI twice. For an initial unit error in one coordinate, measure the
signed error after both updates. Write F(t) = (1−2·t)².

Example. In this model t = 2/5 gives F(t) = (1−2·(2/5))^2 = 1/25.
-/

theorem lab70Reading :
    ((1-2*(2/5))^2 : ℝ) = 1/25 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 4·t² − 4·t + 1, only the linear term changes sign. Subtraction gives
8·t.
-/

theorem lab70Reversal (t : ℝ) :
    (1-2*(-t))^2 - ((1-2*t)^2) = 8*t := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(4)·p + (−4). Set p = 1/2. Both
values become (0) + (4)·h².
-/

theorem lab70Symmetry (h : ℝ) :
    (1-2*((1/2)+h))^2 =
      (1-2*((1/2)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 1/25.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (4)·(t − (2/5))·(t − (3/5)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2/5 or t = 3/5.
-/

theorem lab70Recover (t : ℝ) :
    (1-2*t)^2 = 1/25 ↔ t = 2/5 ∨ t = 3/5 := by
  have he : ((1-2*t)^2) - (1/25) =
      (4)*(t-(2/5))*(t-(3/5)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (4 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 71. Spectral graph theory

[Read chapter 71](books/LinearAlgebra.pdf#page=262)

Part 8 · Models and applications. A matrix can store an edge difference, one step of an
evolution, or a measurement. Decide what its coordinates mean before multiplying. For a
finite probability model, give each outcome a nonnegative weight and require the weights to
sum to one. The mean is the sum of values times weights.

Prerequisites. 18 · Four subspaces and products • 37 · The finite spectral theorem • 38 ·
Quadratic forms and positivity.

A weighted graph has vertices and edges, each edge carrying a nonnegative weight. Give an
edge an arbitrary orientation and take the difference of the endpoint values. Collecting
these differences gives the incidence action. Squaring, weighting and adding yields the
quadratic form of the Laplacian D−W, with W the symmetric weight matrix and D its diagonal
of row sums.

Example. Consider the path of three vertices with values (1,3,2) and unit edge weights. The
edge differences are −2 and 1, so the total energy is (1−3)²+(3−2)² = 4+1 = 5.
-/

theorem case71 :
    ((1-3)^2 : ℝ) = 4 ∧ ((3-2)^2 : ℝ) = 1 ∧
    ((1-3)^2+(3-2)^2 : ℝ) = 5 := by norm_num

/-!
Theorem. For an edge of real weight w ≥ 0, the Laplacian contribution xw(x−y)+yw(y−x) is
nonnegative.

Proof. Group the two terms as w(x−y)². Both factors are nonnegative. Summing this identity
over edges gives the graph energy.
-/

section


theorem edgeEnergy (w x y : ℝ) (hw : 0 ≤ w) : 0 ≤ x*(w*(x-y)) + y*(w*(y-x)) := by
  have e : x*(w*(x-y)) + y*(w*(y-x)) = w*(x-y)^2 := by ring
  rw [e]
  exact mul_nonneg hw (sq_nonneg _)

end

/-!
Scope. One nonnegative edge weight contributes nonnegative energy. Summation gives the graph
energy. Nonnegative edge weights matter. With a negative weight, a nonzero difference
contributes negative energy.

### Problems
-/

/-!
Exercise. Prove the zero-energy criterion for a path of three vertices with positive real
edge weights a and b.

Hint. Nonnegative edge weights matter. With a negative weight, a nonzero difference
contributes negative energy.

Solution. Both terms a(x−y)² and b(y−z)² are nonnegative. A zero sum forces both terms to
vanish. Positivity gives x = y = z. Conversely these equalities kill both differences.
-/

theorem workshop71 (a b x y z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(x-y)^2 + b*(y-z)^2 = 0 ↔ x = y ∧ y = z := by
  constructor
  · intro h
    have e := mul_nonneg ha.le (sq_nonneg (x-y))
    have f := mul_nonneg hb.le (sq_nonneg (y-z))
    have i : a*(x-y)^2 = 0 := by linarith
    have j : b*(y-z)^2 = 0 := by linarith
    simp [ha.ne', hb.ne', sub_eq_zero] at i j
    exact ⟨i,j⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-!
Workshop. Consider the three-vertex path with unit weights and values (1,t,2). Add the two
edge energies. Write F(t) = (1−t)²+(t−2)².

Example. In this model t = 3 gives F(t) = (1−(3))^2+((3)−2)^2 = 5.
-/

theorem lab71Reading :
    ((1-(3))^2+((3)-2)^2 : ℝ) = 5 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t² − 6·t + 5. The coefficients in ascending order are 5,
−6 and 2.
-/

theorem lab71Collect (t : ℝ) :
    (1-t)^2+(t-2)^2 = 2*t^2 - 6*t + 5 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 4·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab71Difference (t h : ℝ) :
    (1-(t+h))^2+((t+h)-2)^2 +
      (1-(t-h))^2+((t-h)-2)^2 -
      2*((1-t)^2+(t-2)^2) = 4*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 5.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (3))·(t − (0)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3 or t = 0.
-/

theorem lab71Recover (t : ℝ) :
    (1-t)^2+(t-2)^2 = 5 ↔ t = 3 ∨ t = 0 := by
  have he : ((1-t)^2+(t-2)^2) - (5) =
      (2)*(t-(3))*(t-(0)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 72. Markov chains and mixing

[Read chapter 72](books/LinearAlgebra.pdf#page=264)

Prerequisites. 6 · Matrices as actions • 26 · Similarity and characteristic roots • 71 ·
Spectral graph theory.

A row-stochastic matrix has nonnegative entries and row sums one. Its entry in row i and
column j gives the probability of moving from i to j. A row distribution evolves by right
multiplication. A stationary distribution stays fixed. A chain may have a stationary law
while starting elsewhere produces a periodic orbit. The all-ones vector tests the row sums
alone.

Example. A fair two-state reset has every entry 1/2. Each row sums to one. Every product
entry of its square is 1/4+1/4 = 1/2, so a second reset leaves the distribution unchanged.
-/

theorem case72 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,1/2;1/2,1/2]
    (∀ i, ∑ j, P i j = 1) ∧ P*P = P := by
  intro P
  constructor
  · intro i
    fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,Fin.sum_univ_two]

/-!
Theorem. If real square matrices P and Q both fix the all-ones vector, their product fixes
it too.

Proof. Evaluate (PQ)1 as P(Q1). First replace Q1 by 1, then replace P1 by 1. This preserves
row sums without requiring nonnegative entries.
-/

section
variable {n : Type} [Fintype n]

theorem rowSumProduct (P Q : Matrix n n ℝ) (hp : P *ᵥ 1 = 1)
    (hq : Q *ᵥ 1 = 1) : (P*Q) *ᵥ 1 = 1 := by
  rw [← Matrix.mulVec_mulVec, hq, hp]

end

/-!
Scope. Products preserve the vector of ones. A transition matrix must also have nonnegative
entries. Row sums of one are insufficient for a transition matrix. Nonnegative entries are
also required.

### Problems
-/

/-!
Exercise. Show that the stochastic swap matrix alternates between two distinct powers at
even and odd exponents.

Hint. Row sums of one are insufficient for a transition matrix. Nonnegative entries are also
required.

Solution. Both rows are nonnegative and sum to one. The square is the identity by direct
multiplication. Every even power is a power of that identity, and every odd power is one
further swap. The top-left entries distinguish these two matrices.
-/

theorem workshop72 (k : ℕ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
    P^(2*k) = 1 ∧ P^(2*k+1) = P ∧ P ≠ 1 := by
  intro P
  have h : P^2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,pow_two,Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]
  rw [pow_succ, pow_mul, h, one_pow, one_mul]
  refine ⟨rfl, rfl, ?_⟩
  intro e
  have q := congrArg (fun M => M 0 0) e
  norm_num [P] at q

/-!
Workshop. At each step a two-state chain switches sides with probability t. Two switches or
two stays return it to its starting point. Use 0 ≤ t ≤ 1 for probabilities. Write F(t) =
t²+(1−t)².

Example. In this model t = 1/2 gives F(t) = (1/2)^2+(1−(1/2))^2 = 1/2.
-/

theorem lab72Reading :
    ((1/2)^2+(1-(1/2))^2 : ℝ) = 1/2 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2·t² − 2·t + 1, only the linear term changes sign. Subtraction gives
4·t.
-/

theorem lab72Reversal (t : ℝ) :
    (-t)^2+(1-(-t))^2 - (t^2+(1-t)^2) = 4*t := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (2)·(t − (1/2))² + (1/2). The square is nonnegative, so the minimum is 1/2,
attained at 1/2.
-/

theorem lab72Sharp (t : ℝ) :
    (t^2+(1-t)^2 ≥ 1/2) ∧
    ((1/2)^2+(1-(1/2))^2 : ℝ) = 1/2 := by
  constructor
  · nlinarith [sq_nonneg (t - (1/2))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 1/2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (1/2))·(t − (1/2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1/2.
-/

theorem lab72Recover (t : ℝ) :
    t^2+(1-t)^2 = 1/2 ↔ t = 1/2 := by
  have he : (t^2+(1-t)^2) - (1/2) =
      (2)*(t-(1/2))*(t-(1/2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 73. Fourier methods and convolution

[Read chapter 73](books/LinearAlgebra.pdf#page=266)

Prerequisites. 7 · Products and transposes • 36 · Adjoints and unitary maps.

A discrete Fourier transform pairs data with complex waves. For length n the entry at
frequency k sums xⱼ exp(−2πijk/n) over j from 0 to n−1. At length two these weights reduce
to 1 and −1. Normalization by the square root of the length changes energy scaling. The
unnormalized transform used here keeps the arithmetic visible.

Example. The input (3,1) gives sum 4 and difference 2. Input energy 3²+1² = 10 doubles to
4²+2² = 20 before normalization.
-/

theorem case73 :
    ((3:ℝ)+1,(3:ℝ)-1) = (4,2) ∧ (3^2+1^2 : ℝ) = 10 ∧
    (4^2+2^2 : ℝ) = 20 := by norm_num

/-!
Theorem. For real inputs x,y, the two-point Fourier transform (x+y,x−y) doubles squared
norm.

Proof. Expand both squares. The cross terms cancel, leaving twice each original square.
Dividing both outputs by √2 therefore preserves length.
-/

section


theorem butterflyEnergy (x y : ℝ) : (x+y)^2 + (x-y)^2 = 2*(x^2+y^2) := by
  ring

end

/-!
Scope. The factor of two comes from the unnormalized real two-point transform. State the
Fourier normalization before comparing input and output energies. The unnormalized butterfly
doubles squared norm.

### Problems
-/

/-!
Exercise. Recover the real inputs x,y from the unnormalized Fourier outputs x+y = 7 and x−y
= −3.

Hint. State the Fourier normalization before comparing input and output energies. The
unnormalized butterfly doubles squared norm.

Solution. Adding the equations gives 2x = 4. Subtracting the second from the first gives 2y
= 10. The solution (2,5) also checks directly.
-/

theorem workshop73 (x y : ℝ) : x+y = 7 ∧ x-y = -3 ↔ x = 2 ∧ y = 5 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Workshop. Use data (3,t). Add the squared sum and the squared difference to measure total
output energy. Write F(t) = (3+t)²+(3−t)².

Example. In this model t = 1 gives F(t) = (3+(1))^2+(3−(1))^2 = 20.
-/

theorem lab73Reading :
    ((3+(1))^2+(3-(1))^2 : ℝ) = 20 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t² + 18. The coefficients in ascending order are 18, 0
and 2.
-/

theorem lab73Collect (t : ℝ) :
    (3+t)^2+(3-t)^2 = 2*t^2 + 18 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(2)·p + (0). Set p = 0. Both
values become (18) + (2)·h².
-/

theorem lab73Symmetry (h : ℝ) :
    (3+((0)+h))^2+(3-((0)+h))^2 =
      (3+((0)-h))^2+(3-((0)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 20.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab73Recover (t : ℝ) :
    (3+t)^2+(3-t)^2 = 20 ↔ t = 1 ∨ t = -1 := by
  have he : ((3+t)^2+(3-t)^2) - (20) =
      (2)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 74. Linear dynamics and time stepping

[Read chapter 74](books/LinearAlgebra.pdf#page=268)

Prerequisites. 26 · Similarity and characteristic roots • 61 · Conditioning and sensitivity.

For x′=Ax, forward Euler replaces the derivative by the forward difference over a nonzero
time step h. Solving this equation gives the update x+hAx. On an eigenline its effect is
multiplication by a scalar. Repeating the step raises that scalar to successive powers, so
the modulus determines growth or decay.

Example. For μ = −4 and h = 1/4 the Euler multiplier is 1+(1/4)(−4) = 0, so the numerical
solution loses that mode after one step. The exact multiplier exp(−1) is still positive.
-/

theorem case74 :
    (1+(1/4)*(-4) : ℝ) = 0 ∧ 0 < Real.exp ((1/4)*(-4)) := by
  exact ⟨by norm_num, Real.exp_pos _⟩

/-!
Theorem. For a linear map A on a real inner product space with Av = μv, one explicit Euler
step of size h from v gives (1+hμ)v.

Proof. Substitute the mode equation into v+hAv. Combine the two scalar actions and factor
out v.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem eulerMode (A : H →ₗ[ℝ] H) (v : H) (μ h : ℝ) (hv : A v = μ • v) :
    v + h • A v = (1+h*μ) • v := by
  rw [hv, add_smul, one_smul, SemigroupAction.mul_smul]

end

/-!
Scope. The Euler multiplier follows from the eigen-equation. Stability depends on its
absolute value. A stable continuous mode may become unstable under a large Euler step.
Inspect the discrete multiplier.

### Problems
-/

/-!
Exercise. For μ = −4, which real step sizes make a nonzero mode strictly decrease in norm?

Hint. A stable continuous mode may become unstable under a large Euler step. Inspect the
discrete multiplier.

Solution. Require |1−4h| < 1. The two inequalities give 0 < h < 1/2. At the upper endpoint
the mode only changes sign.
-/

theorem workshop74 (h : ℝ) : |1-4*h| < 1 ↔ 0 < h ∧ h < 1/2 := by
  rw [abs_lt]
  constructor <;> rintro ⟨e,k⟩ <;> constructor <;> linarith

/-!
Workshop. On the mode μ=−4 measure the multiplier after two equal Euler steps t. Interpret
positive t as a forward time step. Write F(t) = (1−4·t)².

Example. In this model t = 1/4 gives F(t) = (1−4·(1/4))^2 = 0.
-/

theorem lab74Reading :
    ((1-4*(1/4))^2 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 16·t² − 8·t + 1, only the linear term changes sign. Subtraction gives
16·t.
-/

theorem lab74Reversal (t : ℝ) :
    (1-4*(-t))^2 - ((1-4*t)^2) = 16*t := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 32·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab74Difference (t h : ℝ) :
    (1-4*(t+h))^2 +
      (1-4*(t-h))^2 -
      2*((1-4*t)^2) = 32*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (16)·(t − (1/4))·(t − (1/4)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 1/4.
-/

theorem lab74Recover (t : ℝ) :
    (1-4*t)^2 = 0 ↔ t = 1/4 := by
  have he : ((1-4*t)^2) - (0) =
      (16)*(t-(1/4))*(t-(1/4)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (16 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 75. Control and observability

[Read chapter 75](books/LinearAlgebra.pdf#page=270)

Prerequisites. 20 · Duality and annihilators • 74 · Linear dynamics and time stepping.

A discrete linear control system updates a state x to Ax+Bu from input u. Its output is Cx.
Starting at zero, two inputs reach exactly the sums ABu+Bv. A functional vanishing on all
such states detects an unreachable direction when it is nonzero. Observability instead
concerns recovering the initial state from recorded outputs.

Example. Let A swap coordinates and Br = (r,0). From zero, inputs u then v give state (u,0)
and then (v,u). If the row (a,b) annihilates every final state, use inputs (0,1) and (1,0)
to get a = b = 0.
-/

theorem case75 (a b : ℝ) :
    (∀ u v : ℝ, a*v + b*u = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 1, by simpa using h 1 0⟩
  · rintro ⟨rfl,rfl⟩ u v
    simp

/-!
Theorem. For linear A,B and functional f, f annihilates all two-step states ABu+Bv from zero
iff f vanishes on both im B and im AB.

Proof. Set u = 0 to isolate Bv and v = 0 to isolate ABu. Conversely, if f vanishes on both
images then linearity makes it vanish on every sum.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem twoStepAnnihilator (A : V →ₗ[K] V) (B : W →ₗ[K] V) (f : V →ₗ[K] K) :
    (∀ u v, f (A (B u) + B v) = 0) ↔
      (∀ v, f (B v) = 0) ∧ (∀ u, f (A (B u)) = 0) := by
  constructor
  · intro h
    exact ⟨fun v => by simpa using h 0 v, fun u => by simpa using h u 0⟩
  · rintro ⟨b, a⟩ u v
    rw [map_add, a, b, add_zero]

end

/-!
Scope. The two-step reachable states start at zero and allow the two inputs to vary
independently. The first input experiences an additional application of A. Swapping the
input order can change the final state.

### Problems
-/

/-!
Exercise. The state update swaps two coordinates and the sensor reads the first coordinate.
Recover the initial state from outputs 3 and 7 with no input.

Hint. The first input experiences an additional application of A. Swapping the input order
can change the final state.

Solution. Initially the sensor reads x = 3. After the swap the first coordinate equals the
old second coordinate, so y = 7. The initial state is (3,7).
-/

theorem workshop75 (v : ℝ × ℝ) :
    v.1 = 3 ∧ (Prod.swap v).1 = 7 ↔ v = (3,7) := by
  rw [Prod.ext_iff]
  rfl

/-!
Workshop. Use the coordinate swap for A and Br=(r,0). With inputs t and 3, the final state
is (3,t). Read it with the sensor (2,−1). Write F(t) = 2·3−t.

Example. In this model t = 7 gives F(t) = 2·3−(7) = −1.
-/

theorem lab75Reading :
    (2*3-(7) : ℝ) = -1 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 6 − t. The coefficients in ascending order are 6, −1 and 0.
-/

theorem lab75Collect (t : ℝ) :
    2*3-t = 6 - t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −h. This increment is independent
of the starting input.
-/

theorem lab75Increment (t h : ℝ) :
    2*3-(t+h) - (2*3-t) = -h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −1 is nonzero. Subtract 6 and divide by −1. Thus t = (y − (6))/(−1).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab75Inverse (t y : ℝ) :
    2*3-t = y ↔ t = (y-(6))/(-1) := by
  constructor <;> intro he <;> linarith

/-!
## 76. Discretizing differential equations

[Read chapter 76](books/LinearAlgebra.pdf#page=272)

Prerequisites. 65 · Sparse direct solvers • 71 · Spectral graph theory • 74 · Linear
dynamics and time stepping.

On a uniform spatial grid, differences of neighboring slopes approximate a second
derivative. With step ratio r equal to diffusivity times the time step divided by squared
grid spacing, the explicit heat update adds r times x−2y+z to y. Nonnegative weights prevent
the new value exceeding the previous maximum. Boundary values have to be supplied
separately.

Example. For adjacent temperatures (1,5,3) take r = 1/4. The weights are 1/4, 1/2 and 1/4.
The new value 1/4+5/2+3/4 = 3.5 lies below the old maximum 5.
-/

theorem case76 :
    ((1/4)*1 + (1-2*(1/4))*5 + (1/4)*3 : ℝ) = 3.5 ∧
    (3.5:ℝ) < 5 := by norm_num

/-!
Theorem. If real x,y,z ≤ M and 0 ≤ r ≤ 1/2, the heat update rx+(1−2r)y+rz is at most M.

Proof. Each weight is nonnegative. Replacing the three values by M gives an upper bound. The
weights sum to one, so that bound is M.
-/

section


theorem heatMaximum (x y z M r : ℝ) (hx : x ≤ M) (hy : y ≤ M)
    (hz : z ≤ M) (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    r*x + (1-2*r)*y + r*z ≤ M := by
  linarith [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hz hr,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-2*r by linarith)]

end

/-!
Scope. The three nonnegative weights sum to one in the stated time-step range. The maximum
bound depends on nonnegative coefficients. For r above 1/2 the central coefficient changes
sign.

### Problems
-/

/-!
Exercise. Show why the upper bound by the largest of three input temperatures can fail in
the heat update at r = 3/4.

Hint. The maximum bound depends on nonnegative coefficients. For r above 1/2 the central
coefficient changes sign.

Solution. Take temperatures (1,0,1). The neighbors each contribute 3/4 and the center
contributes zero. The result 3/2 exceeds the old maximum 1.
-/

theorem workshop76 :
    (3/4 : ℝ)*1 + (1-2*(3/4))*0 + (3/4)*1 = 3/2 ∧ (1 : ℝ) < 3/2 := by
  norm_num

/-!
Workshop. For three adjacent values (1,5,3), compute the new center at ratio t. The
admissible explicit range here is \[0,1/2\]. Write F(t) = t·1+(1−2·t)·5+t·3.

Example. In this model t = 1/4 gives F(t) = (1/4)·1+(1−2·(1/4))·5+(1/4)·3 = 7/2.
-/

theorem lab76Reading :
    ((1/4)*1+(1-2*(1/4))*5+(1/4)*3 : ℝ) = 7/2 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 5 − 6·t, only the linear term changes sign. Subtraction gives 12·t.
-/

theorem lab76Reversal (t : ℝ) :
    (-t)*1+(1-2*(-t))*5+(-t)*3 - (t*1+(1-2*t)*5+t*3) = 12*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −6·h. This increment is
independent of the starting input.
-/

theorem lab76Increment (t h : ℝ) :
    (t+h)*1+(1-2*(t+h))*5+(t+h)*3 - (t*1+(1-2*t)*5+t*3) = -6*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −6 is nonzero. Subtract 5 and divide by −6. Thus t = (y − (5))/(−6).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab76Inverse (t y : ℝ) :
    t*1+(1-2*t)*5+t*3 = y ↔ t = (y-(5))/(-6) := by
  constructor <;> intro he <;> linarith

/-!
## 77. Regression and principal components

[Read chapter 77](books/LinearAlgebra.pdf#page=274)

Prerequisites. 35 · Least squares and normal equations • 39 · Singular values and low rank.

Center observations by subtracting their mean. The resulting columns sum to zero. A
covariance matrix is the Gram matrix of centered columns divided by the chosen sample
normalizer. A first principal direction is a unit vector maximizing variance after
projection. Centering itself solves a least-squares problem, as the two-point computation
shows.

Example. For the observations 1 and 5, use the mean 3. The deviations −2 and 2 give squared
loss 8. Moving the center to 4 changes the deviations to −3 and 1, raising the loss to 10.
-/

theorem case77 :
    ((1+5)/2 : ℝ) = 3 ∧ ((1-3)^2+(5-3)^2 : ℝ) = 8 ∧
    ((1-4)^2+(5-4)^2 : ℝ) = 10 := by norm_num

/-!
Theorem. For real observations x,y and any center c, the squared loss equals (x−y)² divided
by 2 plus twice the squared distance from c to their mean.

Proof. Expand both expressions and collect coefficients of c. The common quadratic is
2c²−2(x+y)c+x²+y². The center penalty vanishes only at the mean.
-/

section


theorem centerPair (x y c : ℝ) : (x-c)^2 + (y-c)^2 =
    (x-y)^2 / 2 + 2*(c-(x+y)/2)^2 := by
  ring

end

/-!
Scope. The identity compares the two-sample loss with its value at the mean, for every real
center. Center the observations before interpreting eigenvectors of the Gram matrix as
principal directions of variation.

### Problems
-/

/-!
Exercise. For centered samples ±(2,1) and a unit direction (x,y), maximize the squared
projection (2x+y)² and identify the first principal line.

Hint. Center the observations before interpreting eigenvectors of the Gram matrix as
principal directions of variation.

Solution. Expand (2x+y)²+(x−2y)² = 5(x²+y²) = 5. Equality in the bound of five occurs
exactly at x = 2y. This gives the line through (2,1), and both signs of the sample have the
same squared projection.
-/

theorem workshop77 (x y : ℝ) (h : x^2+y^2 = 1) :
    (2*x+y)^2 ≤ 5 ∧ ((2*x+y)^2 = 5 ↔ x = 2*y) := by
  have e : (2*x+y)^2 + (x-2*y)^2 = 5 := by linarith
  constructor
  · nlinarith [sq_nonneg (x-2*y)]
  · constructor
    · intro k
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (x-2*y)^2 = 0))
    · intro k
      rw [sub_eq_zero.mpr k] at e
      simpa using e

/-!
Workshop. Use observations 1 and 5. Treat the proposed common center t as the unknown and
measure total squared loss. Write F(t) = (1−t)²+(5−t)².

Example. In this model t = 3 gives F(t) = (1−(3))^2+(5−(3))^2 = 8.
-/

theorem lab77Reading :
    ((1-(3))^2+(5-(3))^2 : ℝ) = 8 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t² − 12·t + 26. The coefficients in ascending order are
26, −12 and 2.
-/

theorem lab77Collect (t : ℝ) :
    (1-t)^2+(5-t)^2 = 2*t^2 - 12*t + 26 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 4·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab77Difference (t h : ℝ) :
    (1-(t+h))^2+(5-(t+h))^2 +
      (1-(t-h))^2+(5-(t-h))^2 -
      2*((1-t)^2+(5-t)^2) = 4*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 8.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (3))·(t − (3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3.
-/

theorem lab77Recover (t : ℝ) :
    (1-t)^2+(5-t)^2 = 8 ↔ t = 3 := by
  have he : ((1-t)^2+(5-t)^2) - (8) =
      (2)*(t-(3))*(t-(3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 78. Convex and semidefinite programs

[Read chapter 78](books/LinearAlgebra.pdf#page=276)

Prerequisites. 24 · Trace and cyclic symmetry • 38 · Quadratic forms and positivity.

A convex set contains the segment between any two members. A semidefinite program optimizes
a linear objective subject to affine restrictions and a positive semidefinite constraint. To
certify a lower bound, express the excess above it as a trace of a positive semidefinite
matrix. Such a trace is nonnegative because each diagonal entry is a quadratic form on a
coordinate vector.

Example. For C = diag(2,5) and t = 2, the difference C−tI is diag(0,3). With row B = (3,1),
the energy is 2·3²+5·1² = 23. The lower bound is twice the squared length, or 20, and the
gap equals the contribution 3·1².
-/

theorem case78 :
    (2*3^2+5*1^2 : ℝ) = 23 ∧ (2*(3^2+1^2) : ℝ) = 20 ∧
    (23-20 : ℝ) = 3*1^2 ∧ (20:ℝ) ≤ 23 := by norm_num

/-!
Theorem. For real square C with C−tI positive semidefinite and real B of compatible size,
tr(BCBᵀ) ≥ t tr(BBᵀ).

Proof. The congruence B(C−tI)Bᵀ is positive semidefinite. Its trace is nonnegative.
Distribute the product and use linearity of trace.
-/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem traceCertificate (C : Matrix n n ℝ) (B : Matrix m n ℝ) (t : ℝ)
    (h : (C - t • (1 : Matrix n n ℝ)).PosSemidef) :
    t * (B * Bᵀ).trace ≤ (B*C*Bᵀ).trace := by
  have g := (h.mul_mul_conjTranspose_same B).trace_nonneg
  simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] using g

end

/-!
Scope. A positive semidefinite difference yields a trace lower bound under rectangular
congruence. A feasible dual bound can certify suboptimality of a candidate even before the
exact optimum is known.

### Problems
-/

/-!
Exercise. For C = diag(2,5), which unit rows B = (x,y) attain the lower bound BCBᵀ = 2?

Hint. A feasible dual bound can certify suboptimality of a candidate even before the exact
optimum is known.

Solution. Use x²+y² = 1 to turn the expression into 2+3y². Equality forces y = 0. The unit
constraint gives x = ±1, and both rows attain equality.
-/

theorem workshop78 (x y : ℝ) (h : x^2+y^2 = 1) :
    2*x^2+5*y^2 = 2 ↔ (x = 1 ∨ x = -1) ∧ y = 0 := by
  constructor
  · intro e
    have hy := sq_eq_zero_iff.mp (by linarith : y^2 = 0)
    have hx : (x-1)*(x+1) = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hx).imp (fun a => by linarith) (fun b => by linarith),
      hy⟩
  · rintro ⟨_,rfl⟩
    linarith

/-!
Workshop. Use C=diag(2,5), lower bound 2 and row (3,t). Subtract twice the squared row norm
from the measured energy. Write F(t) = 2·3²+5·t²−2·(3²+t²).

Example. In this model t = 1 gives F(t) = 2·3^2+5·(1)^2−2·(3^2+(1)^2) = 3.
-/

theorem lab78Reading :
    (2*3^2+5*(1)^2-2*(3^2+(1)^2) : ℝ) = 3 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 3·t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab78Reversal (t : ℝ) :
    2*3^2+5*(-t)^2-2*(3^2+(-t)^2) - (2*3^2+5*t^2-2*(3^2+t^2)) = 0 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (3)·(t − (0))² + (0). The square is nonnegative, so the minimum is 0,
attained at 0.
-/

theorem lab78Sharp (t : ℝ) :
    (2*3^2+5*t^2-2*(3^2+t^2) ≥ 0) ∧
    (2*3^2+5*(0)^2-2*(3^2+(0)^2) : ℝ) = 0 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 3.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (3)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab78Recover (t : ℝ) :
    2*3^2+5*t^2-2*(3^2+t^2) = 3 ↔ t = 1 ∨ t = -1 := by
  have he : (2*3^2+5*t^2-2*(3^2+t^2)) - (3) =
      (3)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (3 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 79. Quantum states and channels

[Read chapter 79](books/LinearAlgebra.pdf#page=278)

Prerequisites. 24 · Trace and cyclic symmetry • 36 · Adjoints and unitary maps • 38 ·
Quadratic forms and positivity.

A density matrix is positive semidefinite with trace one over the complex numbers. Its
diagonal in an orthonormal measurement basis gives the probabilities of the basis outcomes.
A unitary change ρ ↦ UρUᴴ transports states and preserves the trace. Purity is the trace of
the square and can distinguish states with the same trace.

Example. The state diag(0.7,0.3) has nonnegative entries summing to one on the diagonal.
Swapping the two levels conjugates it to diag(0.3,0.7). The trace stays one while the two
outcome probabilities exchange places.
-/

theorem case79 :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![0.7,0;0,0.3]
    S*D*Sᵀ = !![0.3,0;0,0.7] ∧ D.trace = 1 ∧ (S*D*Sᵀ).trace = 1 := by
  intro S D
  have e : S*D*Sᵀ = !![0.3,0;0,0.7] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S,D,Matrix.mul_apply,Fin.sum_univ_two]
  rw [e]
  norm_num [D, Matrix.trace, Fin.sum_univ_two]

/-!
Theorem. For a complex matrix U with UᴴU = I and compatible square ρ, tr(UρUᴴ) = tr(ρ).

Proof. Cyclically move the last factor to the front. Substitute UᴴU = I. Multiplication by
the identity leaves ρ unchanged.
-/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem isometryTrace (U : Matrix m n ℂ) (ρ : Matrix n n ℂ) (h : Uᴴ * U = 1) :
    (U * ρ * Uᴴ).trace = ρ.trace := by
  rw [Matrix.trace_mul_cycle, h, Matrix.one_mul]

end

/-!
Scope. A complex isometry preserves trace even when the matrix being transformed fails
positivity. A trace-preserving operation can change purity. Compare the trace of the square
before and after the operation.

### Problems
-/

/-!
Exercise. For diag(2,−1), compute the trace and the quadratic form on the second coordinate
vector. Can it be a density matrix?

Hint. A trace-preserving operation can change purity. Compare the trace of the square before
and after the operation.

Solution. The trace is 2−1 = 1 but the form at (0,1) is 2·0²−1² = −1. A density matrix must
be positive semidefinite.
-/

theorem workshop79 :
    (2 : ℝ) + (-1) = 1 ∧ (2 : ℝ)*0^2 - 1^2 < 0 := by norm_num

/-!
Workshop. Take a diagonal state (t,1−t) with t between zero and one. Measure its purity
before swapping levels. Write F(t) = t²+(1−t)².

Example. In this model t = 7/10 gives F(t) = (7/10)^2+(1−(7/10))^2 = 29/50.
-/

theorem lab79Reading :
    ((7/10)^2+(1-(7/10))^2 : ℝ) = 29/50 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t² − 2·t + 1. The coefficients in ascending order are 1,
−2 and 2.
-/

theorem lab79Collect (t : ℝ) :
    t^2+(1-t)^2 = 2*t^2 - 2*t + 1 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(2)·p + (−2). Set p = 1/2. Both
values become (1/2) + (2)·h².
-/

theorem lab79Symmetry (h : ℝ) :
    ((1/2)+h)^2+(1-((1/2)+h))^2 =
      ((1/2)-h)^2+(1-((1/2)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 29/50.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (7/10))·(t − (3/10)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 7/10 or t = 3/10.
-/

theorem lab79Recover (t : ℝ) :
    t^2+(1-t)^2 = 29/50 ↔ t = 7/10 ∨ t = 3/10 := by
  have he : (t^2+(1-t)^2) - (29/50) =
      (2)*(t-(7/10))*(t-(3/10)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 80. Learning and reverse differentiation

[Read chapter 80](books/LinearAlgebra.pdf#page=280)

Prerequisites. 20 · Duality and annihilators • 36 · Adjoints and unitary maps • 77 ·
Regression and principal components.

A linear layer sends x to Ax. If a change h produces output change Ah, an output sensitivity
g assigns it the scalar gᵀAh. This equals (Aᵀg)ᵀh, identifying the sensitivity on the input.
A composition sends perturbations forward in one order and sensitivities backward in the
reverse order. No inverse matrix is needed.

Example. Suppose B swaps the input coordinates and A is the row (2,3). An output sensitivity
of 4 becomes (8,12) under Aᵀ, then (12,8) under Bᵀ. Its action on (x,y) is 12x+8y =
4(2y+3x).
-/

theorem case80 (x y : ℝ) :
    ((2:ℝ)*4,(3:ℝ)*4) = (8,12) ∧
    Prod.swap ((8,12) : ℝ × ℝ) = (12,8) ∧
    12*x+8*y = 4*(2*y+3*x) := by
  exact ⟨by norm_num, rfl, by ring⟩

/-!
Theorem. For real matrices A,B and output sensitivity g of compatible sizes, (AB)ᵀg =
Bᵀ(Aᵀg).

Proof. Transpose the product, reversing the factors. Associativity of matrix action gives
the two successive applications. This avoids assembling AB.
-/

section
variable {m n p : Type} [Fintype m] [Fintype n]

theorem reverseLayers (A : Matrix m n ℝ) (B : Matrix n p ℝ) (g : m → ℝ) :
    (A*B)ᵀ *ᵥ g = Bᵀ *ᵥ (Aᵀ *ᵥ g) := by
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

end

/-!
Scope. Two real linear layers propagate a sensitivity by successive transposes in reverse
order. Backpropagate in reverse order. Shapes along the reverse pass should match the inputs
of the forward maps.

### Problems
-/

/-!
Exercise. A maps 16 features to 4 outputs and B maps 128 inputs to 16 features. Give both
reverse shapes.

Hint. Backpropagate in reverse order. Shapes along the reverse pass should match the inputs
of the forward maps.

Solution. Aᵀ has shape 16×4, producing 16 sensitivities. Bᵀ has shape 128×16, returning one
sensitivity per input.
-/

theorem workshop80 (A : Matrix (Fin 4) (Fin 16) ℝ)
    (B : Matrix (Fin 16) (Fin 128) ℝ) (g : Fin 4 → ℝ) :
    let x : Fin 16 → ℝ := Aᵀ *ᵥ g
    let y : Fin 128 → ℝ := Bᵀ *ᵥ x
    y = (A*B)ᵀ *ᵥ g := by
  rw [Matrix.transpose_mul]
  exact Matrix.mulVec_mulVec g Bᵀ Aᵀ

/-!
Workshop. The forward map swaps coordinates and then applies row (2,3). With output
sensitivity 4, test its backward action against input perturbation (t,1). Write F(t) =
4·(2·1+3·t).

Example. In this model t = 1 gives F(t) = 4·(2·1+3·(1)) = 20.
-/

theorem lab80Reading :
    (4*(2*1+3*(1)) : ℝ) = 20 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 12·t + 8, only the linear term changes sign. Subtraction gives −24·t.
-/

theorem lab80Reversal (t : ℝ) :
    4*(2*1+3*(-t)) - (4*(2*1+3*t)) = -24*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 12·h. This increment is
independent of the starting input.
-/

theorem lab80Increment (t h : ℝ) :
    4*(2*1+3*(t+h)) - (4*(2*1+3*t)) = 12*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 12 is nonzero. Subtract 8 and divide by 12. Thus t = (y − (8))/(12).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab80Inverse (t y : ℝ) :
    4*(2*1+3*t) = y ↔ t = (y-(8))/(12) := by
  constructor <;> intro he <;> linarith

/-!
## 81. Finite fields and linear codes

[Read chapter 81](books/LinearAlgebra.pdf#page=282)

Part 9 · Discrete and exact methods. Exact computation depends on the permitted scalars. A
field permits division by nonzero pivots. A ring may instead require a divisibility
argument. We also replace matrix entries by the dimensions of images and use those
dimensions to distinguish systems of maps.

Prerequisites. 14 · Bases and coordinate maps • 17 · Rank and nullity.

A finite field has finitely many elements. In the binary field, 1+1=0. A linear block code
of length n is a subspace of the coordinate space of length n. Each row of a generator
matrix is a word, and their combinations give all words. A parity check is a row vanishing
on the code. Hamming distance counts the positions where two words differ.

Example. Encode a pair of bits (u,v) as (u,v,u+v) over the binary field. The first two bits
recover the input and the three bits sum to zero. The words are 000, 011, 101 and 110.
-/

theorem case81 (u v : ZMod 2) :
    u+v+(u+v) = 0 ∧
    ((u,v,u+v) = (0,0,0) ∨ (u,v,u+v) = (0,1,1) ∨
     (u,v,u+v) = (1,0,1) ∨ (u,v,u+v) = (1,1,0)) := by
  revert u v
  decide

/-!
Theorem. A finite vector space over a field with q elements has qᵏ elements when its
dimension is k. This counts all words in a k-dimensional linear code.

Proof. Choose a basis of k vectors. Every coefficient tuple produces a word and each word
has exactly one tuple. There are q independent choices in each of the k positions.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem linearCodeSize [Fintype K] [Fintype V] :
    Fintype.card V = Fintype.card K ^ finrank K V := by
  exact Module.card_eq_pow_finrank

end

/-!
Scope. The cardinality formula needs a finite field and a finite vector space over it. Count
message coordinates using the dimension of the code. Its ambient block length can be larger.

### Problems
-/

/-!
Exercise. For a ternary word of length five with coordinate sum zero, prove uniqueness of
the final symbol and count the choices for the first four.

Hint. Count message coordinates using the dimension of the code. Its ambient block length
can be larger.

Solution. The last symbol is the additive inverse of the sum of the others. Since all four
preliminary symbols are unrestricted, the number of such words is 3⁴ = 81.
-/

theorem workshop81 :
    Fintype.card (Fin 4 → ZMod 3) = 81 ∧
    ∀ a b c d : ZMod 3, ∃! e : ZMod 3, a+b+c+d+e = 0 := by
  constructor
  · simp [ZMod.card]
  · intro a b c d
    refine ⟨-(a+b+c+d), by simp, ?_⟩
    intro e h
    exact eq_neg_of_add_eq_zero_right h

/-!
Workshop. Before reducing modulo two, evaluate the integer parity sum of the lifted word
(t,1,t+1). Every integer input should give an even reading. Write F(t) = t+1+(t+1).

Example. In this model t = 1 gives F(t) = (1)+1+((1)+1) = 4.
-/

theorem lab81Reading :
    ((1)+1+((1)+1) : ℝ) = 4 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t + 2. The coefficients in ascending order are 2, 2 and
0.
-/

theorem lab81Collect (t : ℝ) :
    t+1+(t+1) = 2*t + 2 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 2·h. This increment is
independent of the starting input.
-/

theorem lab81Increment (t h : ℝ) :
    (t+h)+1+((t+h)+1) - (t+1+(t+1)) = 2*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 2 is nonzero. Subtract 2 and divide by 2. Thus t = (y − (2))/(2).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab81Inverse (t y : ℝ) :
    t+1+(t+1) = y ↔ t = (y-(2))/(2) := by
  constructor <;> intro he <;> linarith

/-!
## 82. Representable matroids

[Read chapter 82](books/LinearAlgebra.pdf#page=284)

Prerequisites. 13 · Independence and exchange • 15 · Sums and direct decompositions.

A representable matroid assigns vectors to a finite set of labels and records which
subfamilies are independent. A circuit is a minimal dependent family. The rank of a set of
labels is the dimension of their span. Its closure adds all labels whose vectors already lie
there. Different labels may stand for proportional vectors, so intersecting sets can lose
information about intersecting spans.

Example. In the real plane take S = \{e₁\} and T = \{2e₁\}. The vectors are different, so
the sets do not intersect. Each line contains the other generator since e₁ = (1/2)(2e₁). The
union has rank one and the empty intersection has rank zero, giving 1+0 < 1+1.
-/

theorem case82 :
    let u : ℝ × ℝ := (1,0)
    let v : ℝ × ℝ := (2,0)
    u ≠ v ∧ v = (2 : ℝ) • u ∧ u = (1/2 : ℝ) • v ∧
    (1+0 : ℕ) < 1+1 := by
  norm_num [Prod.ext_iff]

/-!
Theorem. For sets S,T in a finite-dimensional vector space, let r(S) be the dimension of its
span. Then r(S∪T) + r(S∩T) ≤ r(S) + r(T).

Proof. The span of the union is the sum of the two spans. The span of the intersection lies
inside their intersection. The dimension formula for the two spans gives the bound.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem spanSubmodular [FiniteDimensional K V] (S T : Set V) :
    let r := fun s : Set V => finrank K (Submodule.span K s)
    r (S ∪ T) + r (S ∩ T) ≤ r S + r T := by
  dsimp
  rw [Submodule.span_union,
    ← Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K S) (Submodule.span K T)]
  have h : Submodule.span K (S ∩ T) ≤
      Submodule.span K S ⊓ Submodule.span K T := by
    exact le_inf (Submodule.span_mono Set.inter_subset_left)
      (Submodule.span_mono Set.inter_subset_right)
  exact Nat.add_le_add_left (Submodule.finrank_mono h) _

end

/-!
Scope. The rank of a set means the dimension of its span. Intersections of spans can be
larger than expected. Two spans can meet in vectors generated by neither set’s common
elements. This accounts for a strict rank inequality.

### Problems
-/

/-!
Exercise. For the independent coordinate vectors indexed by 1,2,3 compare the ranks of the
subsets indexed by S = \{1,2\} and T = \{2,3\}, their union and intersection.

Hint. Two spans can meet in vectors generated by neither set’s common elements. This
accounts for a strict rank inequality.

Solution. Every subfamily of a basis is independent, so each rank equals the cardinality of
its index set. Neither set contains the other. The union and intersection have sizes three
and one, and 3+1 = 2+2.
-/

theorem workshop82 :
    let S : Finset ℕ := {1,2}
    let T : Finset ℕ := {2,3}
    ¬ S ⊆ T ∧ ¬ T ⊆ S ∧
    (S ∪ T).card + (S ∩ T).card = S.card + T.card := by
  decide

/-!
Workshop. For columns (1,t) and (t,1), take the signed minor as an independence test. A
nonzero value means the pair has rank two. Write F(t) = 1·1−t·t.

Example. In this model t = 1 gives F(t) = 1·1−(1)·(1) = 0.
-/

theorem lab82Reading :
    (1*1-(1)*(1) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 1 − t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab82Reversal (t : ℝ) :
    1*1-(-t)*(-t) - (1*1-t*t) = 0 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(−1)·p + (0). Set p = 0. Both
values become (1) + (−1)·h².
-/

theorem lab82Symmetry (h : ℝ) :
    1*1-((0)+h)*((0)+h) =
      1*1-((0)-h)*((0)-h) := by
  ring

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−1)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab82Recover (t : ℝ) :
    1*1-t*t = 0 ↔ t = 1 ∨ t = -1 := by
  have he : (1*1-t*t) - (0) =
      (-1)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 83. Fraction-free exact elimination

[Read chapter 83](books/LinearAlgebra.pdf#page=286)

Prerequisites. 9 · Triangular systems and LU • 23 · Minors and the adjugate • 42 · Smith
normal form.

In an integral domain nonzero factors can be cancelled. Fraction-free elimination forms
cross products before dividing by the previous pivot. A minor identity explains the exact
division in a three-row calculation. If that pivot vanishes, reorder before using the
division. The polynomial identity itself still holds.

Example. Start with rows (2,1,1),(3,2,4),(1,0,2). The four minors sharing the upper-left
pivot give rows (1,5),(−1,3). Their determinant is 1·3−5·(−1) = 8. Dividing by the pivot 2
gives the original determinant 4.
-/

theorem case83 :
    (2*2-1*3 : ℤ) = 1 ∧ (2*4-1*3 : ℤ) = 5 ∧
    (2*0-1*1 : ℤ) = -1 ∧ (2*2-1*1 : ℤ) = 3 ∧
    (1*3-5*(-1) : ℤ) = 2*4 ∧
    (!![2,1,1;3,2,4;1,0,2] : Matrix (Fin 3) (Fin 3) ℤ).det = 4 := by
  norm_num [Matrix.det_fin_three]

/-!
Theorem. Take a 3×3 matrix over a commutative ring with rows (a,b,c),(d,e,f),(g,h,i).
Collect the four 2×2 minors sharing its top-left pivot into a 2×2 matrix in row and column
order. Its determinant equals a times the original determinant.

Proof. Arrange the minors as rows (ae−bd,af−cd),(ah−bg,ai−cg). Expand their determinant. The
terms bcdg cancel, and factoring out a leaves the original cofactor expansion.
-/

section


theorem condensationThree {R : Type} [CommRing R] (a b c d e f g h i : R) :
    (a*e-b*d)*(a*i-c*g) - (a*f-c*d)*(a*h-b*g) =
       a*(a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)) := by
  ring

end

/-!
Scope. The expanded three-by-three identity holds over any commutative ring, including at a
zero pivot. The polynomial identity remains valid when a = 0. A division-based elimination
algorithm would need a different pivot.

### Problems
-/

/-!
Exercise. Compute the determinant with rows (2,1,0),(1,3,1),(0,1,2) by condensation.

Hint. The polynomial identity remains valid when a = 0. A division-based elimination
algorithm would need a different pivot.

Solution. The condensed rows are (5,2) and (2,4). The new determinant is 20 − 4 = 16. The
original determinant is 16 divided by 2, namely 8.
-/

theorem workshop83 :
    (2 : ℤ)*3-1*1 = 5 ∧ (2 : ℤ)*1-0*1 = 2 ∧
    (2 : ℤ)*1-1*0 = 2 ∧ (2 : ℤ)*2-0*0 = 4 ∧
    (5 : ℤ)*4-2*2 = 2*8 ∧
    (!![2,1,0;1,3,1;0,1,2] : Matrix (Fin 3) (Fin 3) ℤ).det = 8 := by
  norm_num [Matrix.det_fin_three]

/-!
Workshop. For tridiagonal rows (2,1,0),(1,t,1),(0,1,2), condense around 2. The new rows are
(2t−1,2),(2,4). Return the determinant after dividing by 2. Write F(t) = ((2·t−1)·4−2·2)/2.

Example. In this model t = 3 gives F(t) = ((2·(3)−1)·4−2·2)/2 = 8.
-/

theorem lab83Reading :
    (((2*(3)-1)*4-2*2)/2 : ℝ) = 8 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 4·t − 4. The coefficients in ascending order are −4, 4 and
0.
-/

theorem lab83Collect (t : ℝ) :
    ((2*t-1)*4-2*2)/2 = 4*t - 4 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 4·h. This increment is
independent of the starting input.
-/

theorem lab83Increment (t h : ℝ) :
    ((2*(t+h)-1)*4-2*2)/2 - (((2*t-1)*4-2*2)/2) = 4*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 4 is nonzero. Subtract −4 and divide by 4. Thus t = (y − (−4))/(4).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab83Inverse (t y : ℝ) :
    ((2*t-1)*4-2*2)/2 = y ↔ t = (y-(-4))/(4) := by
  constructor <;> intro he <;> linarith

/-!
## 84. Chain complexes and homology

[Read chapter 84](books/LinearAlgebra.pdf#page=288)

Prerequisites. 17 · Rank and nullity • 19 · Quotients and exactness.

A chain complex consists of consecutive boundary maps whose composites vanish. At a given
space the cycles are the kernel of the outgoing map and the boundaries form the incoming
image. Homology is the quotient of cycles by boundaries. Its dimension measures what the
image misses. Exactness means the quotient is zero.

Example. With f(t) = (t,0,0) and g(x,y,z) = z, every image of f is killed by g. A cycle has
z = 0 and decomposes as (x,0,0)+(0,y,0). Modulo the image of f only y remains, giving a
one-dimensional homology space.
-/

theorem case84 (x y z : ℝ) :
    z = 0 ↔ ∃ a b : ℝ, (x,y,z) = (a,0,0) + (0,b,0) := by
  constructor
  · intro h
    exact ⟨x,y,by simp [h]⟩
  · rintro ⟨a,b,h⟩
    simpa using congrArg (fun p => p.2.2) h

/-!
Theorem. If f maps U to V and g maps V to W linearly, V is finite-dimensional and gf = 0,
then rank f + rank g ≤ dim V.

Proof. Every element f(u) lies in ker g because g(f(u)) = 0. Thus rank f ≤ dim ker g. Add
rank g and use rank–nullity at V.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem chainRankBound [FiniteDimensional K V] (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (h : g.comp f = 0) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.range g) ≤
      finrank K V := by
  rw [add_comm, ← g.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left (Submodule.finrank_mono
    (LinearMap.range_le_ker_iff.mpr h)) _

end

/-!
Scope. A vanishing composite gives a rank bound. Equality corresponds to exactness in the
middle. A zero composite gives containment. To prove exactness, establish equality of the
image and the kernel.

### Problems
-/

/-!
Exercise. On a nine-dimensional real vector space let endomorphisms f and g have ranks four
and five and zero composite gf. Is the complex exact at the middle term?

Hint. A zero composite gives containment. To prove exactness, establish equality of the
image and the kernel.

Solution. Rank–nullity gives the kernel of g dimension four. It contains the image of f of
the same dimension, forcing equality.
-/

theorem workshop84 {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f g : E →ₗ[ℝ] E)
    (h : g.comp f = 0) (hd : finrank ℝ E = 9)
    (hf : finrank ℝ (LinearMap.range f) = 4)
    (hg : finrank ℝ (LinearMap.range g) = 5) :
    LinearMap.range f = LinearMap.ker g := by
  apply Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.mpr h)
  have e := g.finrank_range_add_finrank_ker
  omega

/-!
Workshop. With middle dimension 12 and incoming rank 3, vary the outgoing rank t. Use rank
and nullity to compute the homology dimension for admissible integer ranks. Write F(t) =
12−t−3.

Example. In this model t = 5 gives F(t) = 12−(5)−3 = 4.
-/

theorem lab84Reading :
    (12-(5)-3 : ℝ) = 4 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 9 − t, only the linear term changes sign. Subtraction gives 2·t.
-/

theorem lab84Reversal (t : ℝ) :
    12-(-t)-3 - (12-t-3) = 2*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −h. This increment is independent
of the starting input.
-/

theorem lab84Increment (t h : ℝ) :
    12-(t+h)-3 - (12-t-3) = -h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −1 is nonzero. Subtract 9 and divide by −1. Thus t = (y − (9))/(−1).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab84Inverse (t y : ℝ) :
    12-t-3 = y ↔ t = (y-(9))/(-1) := by
  constructor <;> intro he <;> linarith

/-!
## 85. Hodge Laplacians

[Read chapter 85](books/LinearAlgebra.pdf#page=290)

Prerequisites. 58 · Hilbert spaces and adjoints • 71 · Spectral graph theory • 84 · Chain
complexes and homology.

With consecutive maps B and A, the two operators A∗A and BB∗ measure outgoing and incoming
components. Their sum is the Hodge Laplacian. A vector it kills is harmonic. For AB=0 in
finite dimension, the incoming image lies inside the cycles. Its orthogonal complement
within those cycles gives a unique representative of each homology class, by orthogonal
projection.

Example. Let A(x,y,z) = z and B(t) = (t,0,0). The adjoints respectively insert a last
coordinate and select the first. Thus A∗A+BB∗ sends (x,y,z) to (x,0,z), and only the second
coordinate is free in the kernel.
-/

theorem case85 (x y z : ℝ) :
    (((0,0,z) : ℝ × ℝ × ℝ) + (x,0,0) = 0 ↔
      ∃ t : ℝ, (x,y,z) = (0,t,0)) := by
  simp [Prod.ext_iff]

/-!
Theorem. For bounded linear maps B from E to H and A from H to F between real Hilbert
spaces, (A∗A + BB∗)x = 0 iff Ax = 0 and B∗x = 0. Here ∗ denotes the adjoint.

Proof. Pair the equation with x. The adjoint identities give ‖Ax‖² + ‖B∗x‖² = 0, so both
vectors vanish. Conversely the two conditions kill each summand separately.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem harmonicKernel {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace H] [CompleteSpace E] [CompleteSpace F]
    (A : H →L[ℝ] F) (B : E →L[ℝ] H) (x : H) :
    A.adjoint (A x) + B (B.adjoint x) = 0 ↔
      A x = 0 ∧ B.adjoint x = 0 := by
  constructor
  · intro h
    have e : inner ℝ (A.adjoint (A x) + B (B.adjoint x)) x =
        inner ℝ (0 : H) x := congrArg (fun y : H => inner ℝ y x) h
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right B,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      inner_zero_left] at e
    constructor <;> apply norm_eq_zero.mp <;> nlinarith
  · rintro ⟨h,k⟩
    simp [h, k]

end

/-!
Scope. The kernel test uses only adjoints and squared norms. Interpreting it as homology
also requires a zero composite. The kernel identity uses positivity and adjoints. To
interpret it as homology, also check the chain condition.

### Problems
-/

/-!
Exercise. Take both maps to be the identity on the real line. Compute the Laplacian and its
kernel, then test whether the composite vanishes.

Hint. The kernel identity uses positivity and adjoints. To interpret it as homology, also
check the chain condition.

Solution. Both adjoints equal the identity, so the Laplacian takes x to x+x = 2x. Its kernel
is zero, as is the intersection of the two kernels. The composite sends one to one, showing
a zero composite is unnecessary for this identity.
-/

theorem workshop85 :
    (∀ x : ℝ, x+x = 0 ↔ x = 0) ∧
    (∀ x : ℝ, x+x = 2*x) ∧ (id (id (1:ℝ))) ≠ 0 := by
  refine ⟨fun x => ?_, fun x => by ring, by norm_num⟩
  constructor <;> intro k <;> linarith

/-!
Workshop. For the Laplacian diag(1,0,1) and x=(t,5,2), evaluate the energy ⟨Δx,x⟩. Write
F(t) = t²+0·5²+2².

Example. In this model t = 0 gives F(t) = (0)^2+0·5^2+2^2 = 4.
-/

theorem lab85Reading :
    ((0)^2+0*5^2+2^2 : ℝ) = 4 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t² + 4. The coefficients in ascending order are 4, 0 and 1.
-/

theorem lab85Collect (t : ℝ) :
    t^2+0*5^2+2^2 = t^2 + 4 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(1)·p + (0). Set p = 0. Both
values become (4) + (1)·h².
-/

theorem lab85Symmetry (h : ℝ) :
    ((0)+h)^2+0*5^2+2^2 =
      ((0)-h)^2+0*5^2+2^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 4.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (0))·(t − (0)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 0.
-/

theorem lab85Recover (t : ℝ) :
    t^2+0*5^2+2^2 = 4 ↔ t = 0 := by
  have he : (t^2+0*5^2+2^2) - (4) =
      (1)*(t-(0))*(t-(0)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 86. Quivers and persistence modules

[Read chapter 86](books/LinearAlgebra.pdf#page=292)

Prerequisites. 18 · Four subspaces and products • 49 · Representations and intertwiners.

A quiver is a directed graph. A representation places a vector space at each vertex and a
linear map on each arrow. An isomorphism changes bases at vertices and makes every arrow
diagram commute. A persistence module along a finite ordered list uses forward arrows
between successive positions. Ranks of the composite maps detect features surviving several
positions.

Example. One arrow between rational planes may be the zero map, the first-coordinate
projection or the identity. Their images are respectively the zero subspace, a line and the
entire plane. The ranks 0, 1 and 2 distinguish the three representations.
-/

theorem case86 :
    (0 : Matrix (Fin 2) (Fin 2) ℚ).rank = 0 ∧
    (Matrix.diagonal ![(1:ℚ),0]).rank = 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
  rw [Matrix.rank_zero, Matrix.rank_diagonal, Matrix.rank_one, Fintype.card_fin]
  decide

/-!
Theorem. Two rectangular matrices of the same size have equal rank if each factors through
the other.

Proof. From B = PAQ, the product rank bounds give rank B ≤ rank(PA) ≤ rank A. Apply the same
reasoning to A = RBS for the reverse inequality. Invertible basis changes provide both
factorizations.
-/

section
variable {K : Type} [Field K]

theorem arrowRank {I J : Type} [Fintype I] [Fintype J] (A B : Matrix I J K)
    (P R : Matrix I I K) (Q S : Matrix J J K)
    (h : B = P*A*Q) (k : A = R*B*S) : A.rank = B.rank := by
  apply le_antisymm
  · rw [k]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end

/-!
Scope. The two factorizations imply opposite rank inequalities, with no invertibility
assumption. Inspect ranks of longer paths as well as individual arrows. Path data can
distinguish chains of identical local ranks.

### Problems
-/

/-!
Exercise. For P(x,y) = (x,0) and Q(x,y) = (0,y), compare the composites PP and QP. Why do
the individual ranks fail to distinguish these two chains?

Hint. Inspect ranks of longer paths as well as individual arrows. Path data can distinguish
chains of identical local ranks.

Solution. Each arrow has a coordinate line as image. Projecting twice onto the first axis
fixes the first projection, which takes (1,0) to itself. Projecting next onto the second
axis kills every image. Thus the equal individual ranks mask distinct composite ranks.
-/

theorem workshop86 :
    let P := fun v : ℝ × ℝ => (v.1, (0 : ℝ))
    let Q := fun v : ℝ × ℝ => ((0 : ℝ), v.2)
    (∀ v, P (P v) = P v) ∧ (∀ v, Q (P v) = 0) ∧
    (∃ v, P (P v) ≠ 0) := by
  exact ⟨fun _ => rfl, fun _ => rfl, (1,0), by simp⟩

/-!
Workshop. Two successive maps have matrices diag(1,t) and diag(t,1). Study the determinant
of their composite to detect a drop in rank. Write F(t) = (1·t)·(t·1).

Example. In this model t = 0 gives F(t) = (1·(0))·((0)·1) = 0.
-/

theorem lab86Reading :
    ((1*(0))*((0)*1) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab86Reversal (t : ℝ) :
    (1*(-t))*((-t)*1) - ((1*t)*(t*1)) = 0 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 2·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab86Difference (t h : ℝ) :
    (1*(t+h))*((t+h)*1) +
      (1*(t-h))*((t-h)*1) -
      2*((1*t)*(t*1)) = 2*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (0))·(t − (0)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 0.
-/

theorem lab86Recover (t : ℝ) :
    (1*t)*(t*1) = 0 ↔ t = 0 := by
  have he : ((1*t)*(t*1)) - (0) =
      (1)*(t-(0))*(t-(0)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 87. Universal properties in vector spaces

[Read chapter 87](books/LinearAlgebra.pdf#page=294)

Prerequisites. 15 · Sums and direct decompositions • 19 · Quotients and exactness • 46 ·
Multilinear maps and tensors.

A product is specified by its two projections and a rule for pairing any maps with common
domain. Its universal property asks for existence and uniqueness of the pairing. In vector
spaces the finite product also admits coordinate injections. A map out of it is the sum of
its restrictions to the two injected factors, which is the coproduct property.

Example. Suppose the first coordinate of H(x) is 2x and the second is −x for every real x.
Equality of both projections forces H(x) = (2x,−x). These values also define a linear map by
the separate coordinate rules.
-/

theorem case87 (H : ℝ → ℝ × ℝ) (h : ∀ x, (H x).1 = 2*x)
    (k : ∀ x, (H x).2 = -x) :
    H = fun x => (2*x,-x) := by
  funext x
  exact Prod.ext (h x) (k x)

/-!
Theorem. Given linear maps f from V to W and g from V to U, there is exactly one linear map
from V to W × U with first projection f and second projection g.

Proof. Assign x to (f(x),g(x)). Coordinatewise operations give linearity. Any other map with
the required projections has exactly the same two coordinates at every x.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem productUniversal (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    ∃! h : V →ₗ[K] W × U, (LinearMap.fst K W U).comp h = f ∧
      (LinearMap.snd K W U).comp h = g := by
  refine ⟨f.prod g, ⟨f.fst_prod g, f.snd_prod g⟩, ?_⟩
  rintro h ⟨h₁,h₂⟩
  apply LinearMap.ext
  intro x
  exact Prod.ext (LinearMap.congr_fun h₁ x) (LinearMap.congr_fun h₂ x)

end

/-!
Scope. Both coordinate projections are prescribed. Together they determine exactly one
linear map. A map into a product is determined by its components. Uniqueness follows only
after checking both projections.

### Problems
-/

/-!
Exercise. Find the kernel of the paired map when f(x,y,z) = x+y and g(x,y,z) = y+z.

Hint. A map into a product is determined by its components. Uniqueness follows only after
checking both projections.

Solution. Both coordinates must vanish. Thus x = z = −y and the kernel is the line spanned
by (1,−1,1).
-/

theorem workshop87 (x y z : ℝ) :
    x+y = 0 ∧ y+z = 0 ↔ ∃ t : ℝ, x = t ∧ y = -t ∧ z = t := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨x, rfl, by linarith, by linarith⟩
  · rintro ⟨t,rfl,rfl,rfl⟩
    simp

/-!
Workshop. Pair f(t)=2t with g(t)=−t and apply the output row (3,4). Compute the total
reading. Write F(t) = 3·(2·t)+4·(−t).

Example. In this model t = 2 gives F(t) = 3·(2·(2))+4·(−(2)) = 4.
-/

theorem lab87Reading :
    (3*(2*(2))+4*(-(2)) : ℝ) = 4 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t. The coefficients in ascending order are 0, 2 and 0.
-/

theorem lab87Collect (t : ℝ) :
    3*(2*t)+4*(-t) = 2*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 2·h. This increment is
independent of the starting input.
-/

theorem lab87Increment (t h : ℝ) :
    3*(2*(t+h))+4*(-(t+h)) - (3*(2*t)+4*(-t)) = 2*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 2 is nonzero. Subtract 0 and divide by 2. Thus t = (y − (0))/(2).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab87Inverse (t y : ℝ) :
    3*(2*t)+4*(-t) = y ↔ t = (y-(0))/(2) := by
  constructor <;> intro he <;> linarith

/-!
## 88. Matrix pencils and polynomial systems

[Read chapter 88](books/LinearAlgebra.pdf#page=296)

Prerequisites. 22 · Volume and invertibility • 43 · Cyclic modules and rational form • 86 ·
Quivers and persistence modules.

A linear pencil is a family A−tB. A square pencil is regular when its determinant is not the
zero polynomial. A finite generalized eigenvalue is a scalar where a nonzero vector lies in
the kernel. Strict equivalence multiplies both matrices on the left and right by fixed
invertible factors. Their determinant factors cannot create or remove a root.

Example. For A = diag(2,3) and B = diag(1,0), the pencil determinant is 3(2−t). A row swap
gives −3(2−t). Either expression vanishes exactly at t = 2.
-/

theorem case88 (t : ℝ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![2-t,0;0,3]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0,3;2-t,0]
    P.det = 3*(2-t) ∧ Q.det = -3*(2-t) ∧
    (P.det = 0 ↔ t = 2) ∧ (Q.det = 0 ↔ t = 2) := by
  intro P Q
  have hp : P.det = 3*(2-t) := by simp [P, Matrix.det_fin_two, mul_comm]
  have hq : Q.det = -3*(2-t) := by simp [Q, Matrix.det_fin_two]
  rw [hp, hq]
  simp [sub_eq_zero]
  exact eq_comm

/-!
Theorem. For square matrices over K, det(PAQ − tPBQ) = det P · det(A − tB) · det Q.

Proof. Distribute the factors in P(A − tB)Q. The scalar t commutes with the factors, giving
PAQ − tPBQ. Determinant multiplicativity now gives the identity. When P and Q are
invertible, their nonzero determinants preserve every singular parameter t.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem pencilDeterminant (P A B Q : Matrix n n K) (t : K) :
    (P*A*Q - t • (P*B*Q)).det = P.det * (A-t • B).det * Q.det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]

end

/-!
Scope. The determinant identity allows singular multipliers. Preservation of the singular
parameters needs invertibility. A pencil can be identically singular. Test regularity before
interpreting isolated determinant roots.

### Problems
-/

/-!
Exercise. In the real pencil A−tB, what happens to the determinant at every parameter if a
singular square matrix P multiplies the pencil on the left?

Hint. A pencil can be identically singular. Test regularity before interpreting isolated
determinant roots.

Solution. By multiplicativity the new determinant is det(P) det(A−tB). Its first factor
vanishes, so the transformed determinant cannot distinguish any isolated singular parameter.
-/

theorem workshop88 {I : Type} [Fintype I] [DecidableEq I]
    (P A B : Matrix I I ℝ) (hp : P.det = 0) (t : ℝ) :
    (P*(A-t • B)).det = 0 := by
  rw [Matrix.det_mul, hp, zero_mul]

/-!
Workshop. Use A=diag(2,3) and B=diag(1,0). Compute the determinant before any change of
basis. Write F(t) = (2−t)·(3−0·t).

Example. In this model t = 2 gives F(t) = (2−(2))·(3−0·(2)) = 0.
-/

theorem lab88Reading :
    ((2-(2))*(3-0*(2)) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 6 − 3·t, only the linear term changes sign. Subtraction gives 6·t.
-/

theorem lab88Reversal (t : ℝ) :
    (2-(-t))*(3-0*(-t)) - ((2-t)*(3-0*t)) = 6*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −3·h. This increment is
independent of the starting input.
-/

theorem lab88Increment (t h : ℝ) :
    (2-(t+h))*(3-0*(t+h)) - ((2-t)*(3-0*t)) = -3*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −3 is nonzero. Subtract 6 and divide by −3. Thus t = (y − (6))/(−3).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab88Inverse (t y : ℝ) :
    (2-t)*(3-0*t) = y ↔ t = (y-(6))/(-3) := by
  constructor <;> intro he <;> linarith

/-!
## 89. Tropical matrix products

[Read chapter 89](books/LinearAlgebra.pdf#page=298)

Prerequisites. 6 · Matrices as actions • 71 · Spectral graph theory.

In min-plus arithmetic, the sum of alternatives means their minimum and concatenation adds
costs. A matrix product minimizes Aᵢₖ+Bₖⱼ over the intermediate vertex k. Associativity
amounts to taking the same minimum over all intermediate choices. Each path must use one
edge per layer. Negative costs in these finite layers cause no difficulty.

Example. Start at costs (1,4), use the two rows (2,6) and (0,1), and finish at costs (3,1).
The four paths cost 6, 8, 7 and 6. Two different paths attain the minimum six.
-/

theorem case89 :
    1+2+3 = 6 ∧ 1+6+1 = 8 ∧ 4+0+3 = 7 ∧ 4+1+1 = 6 ∧
    min (min (1+2+3) (1+6+1)) (min (4+0+3) (4+1+1)) = 6 := by
  decide

/-!
Theorem. With two choices at each of two intermediate layers, minimizing total real path
cost from the start forward or from the finish backward gives the same answer.

Proof. Write the starting costs as a,b, the transition rows as (c,d),(e,f), and the terminal
costs as g,h. Addition distributes over minimum, so both orders minimize the four costs
a+c+g, a+d+h, b+e+g, b+f+h.
-/

section


theorem twoStatePaths (a b c d e f g h : ℝ) :
    min (min (a+c) (b+e) + g) (min (a+d) (b+f) + h) =
      min (a + min (c+g) (d+h)) (b + min (e+g) (f+h)) := by
  simp only [min_add, add_min, add_assoc, min_assoc]
  rw [min_left_comm (b+(e+g))]

end

/-!
Scope. The two min-plus evaluation orders range over the same four path costs. Choose one
convention throughout. The min-plus and max-plus conventions optimize opposite quantities.

### Problems
-/

/-!
Exercise. Start at costs (1,4), pass through costs with rows (2,6),(0,1), and finish at
costs (3,0). Minimize the total in both orders.

Hint. Choose one convention throughout. The min-plus and max-plus conventions optimize
opposite quantities.

Solution. First minimize arrival costs at the last two states to get (3,5). The final
minimum is min(6,5) = 5. Working backward gives remaining costs (5,1), then min(6,5) = 5
again.
-/

theorem workshop89 :
    min (min (1+2) (4+0) + 3) (min (1+6) (4+1) + 0) = 5 ∧
    min (1 + min (2+3) (6+0)) (4 + min (0+3) (1+0)) = 5 := by
  decide

/-!
Workshop. For two routes of costs 2+t and 5−t, measure the signed gap, first minus second.
Its sign chooses the cheaper route. A tie is a zero of the gap. Write F(t) = (2+t)−(5−t).

Example. In this model t = 3/2 gives F(t) = (2+(3/2))−(5−(3/2)) = 0.
-/

theorem lab89Reading :
    ((2+(3/2))-(5-(3/2)) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t − 3. The coefficients in ascending order are −3, 2 and
0.
-/

theorem lab89Collect (t : ℝ) :
    (2+t)-(5-t) = 2*t - 3 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 2·h. This increment is
independent of the starting input.
-/

theorem lab89Increment (t h : ℝ) :
    (2+(t+h))-(5-(t+h)) - ((2+t)-(5-t)) = 2*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 2 is nonzero. Subtract −3 and divide by 2. Thus t = (y − (−3))/(2).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab89Inverse (t y : ℝ) :
    (2+t)-(5-t) = y ↔ t = (y-(-3))/(2) := by
  constructor <;> intro he <;> linarith

/-!
## 90. Bilinear complexity of multiplication

[Read chapter 90](books/LinearAlgebra.pdf#page=300)

Prerequisites. 7 · Products and transposes • 46 · Multilinear maps and tensors.

A bilinear algorithm first forms linear combinations separately in each input. It then
multiplies pairs of combinations and recombines their products linearly. Strassen uses seven
such multiplications at size two. If the entries are blocks the products need not commute,
so each left-input factor must stay on the left. Addition and data movement have separate
costs.

Example. Take rows (1,2),(3,4) and (5,6),(7,8). The seven products in order are 65, 35, −2,
8, 24, 22 and −30. They recombine to rows (19,22),(43,50), the same entries as direct
multiplication.
-/

theorem case90 :
    let p : ℤ := (1+4)*(5+8)
    let q : ℤ := (3+4)*5
    let r : ℤ := 1*(6-8)
    let s : ℤ := 4*(7-5)
    let t : ℤ := (1+2)*8
    let u : ℤ := (3-1)*(5+6)
    let v : ℤ := (2-4)*(7+8)
    (p,q,r,s,t,u,v) = (65,35,-2,8,24,22,-30) ∧
    (p+s-t+v,r+t,q+s,p-q+r+u) = (19,22,43,50) := by
  norm_num

/-!
Theorem. For 2×2 matrices with rows (a,b),(c,d) and (e,f),(g,h) over any ring, the four
product entries can be reconstructed from seven block multiplications.

Proof. Set p=(a+d)(e+h), q=(c+d)e, r=a(f−h), s=d(g−e), t=(a+b)h, u=(c−a)(e+f) and
v=(b−d)(g+h). Expand p+s−t+v, r+t, q+s and p−q+r+u. Cancelling terms in order gives ae+bg,
af+bh, ce+dg and cf+dh.
-/

section


theorem sevenProducts {R : Type} [Ring R] (a b c d e f g h : R) :
    let p := (a+d)*(e+h)
    let q := (c+d)*e
    let r := a*(f-h)
    let s := d*(g-e)
    let t := (a+b)*h
    let u := (c-a)*(e+f)
    let v := (b-d)*(g+h)
    p+s-t+v = a*e+b*g ∧ r+t = a*f+b*h ∧
      q+s = c*e+d*g ∧ p-q+r+u = c*f+d*h := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

end

/-!
Scope. The four reconstructed entries are exact ring identities. The count excludes
additions and data movement. The count of block multiplications omits additions, data motion
and intermediate storage.

### Problems
-/

/-!
Exercise. For 8×8 inputs count scalar multiplications under three levels of the
seven-product recursion and compare with classical multiplication.

Hint. The count of block multiplications omits additions, data motion and intermediate
storage.

Solution. Each level replaces one multiplication by seven of half the dimension. Three
levels give 7³ = 343 scalar products against 8³ = 512 classically. The count excludes
additions.
-/

theorem workshop90 : 7^3 = 343 ∧ 8^3 = 512 ∧ 343 < 512 := by decide

/-!
Workshop. Take matrices with rows (1,t),(3,4) and (5,6),(7,8). Compute entry (1,1) with
indices starting at one, as a target for the seven-product method. Write F(t) = 1·5+t·7.

Example. In this model t = 2 gives F(t) = 1·5+(2)·7 = 19.
-/

theorem lab90Reading :
    (1*5+(2)*7 : ℝ) = 19 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 7·t + 5, only the linear term changes sign. Subtraction gives −14·t.
-/

theorem lab90Reversal (t : ℝ) :
    1*5+(-t)*7 - (1*5+t*7) = -14*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 7·h. This increment is
independent of the starting input.
-/

theorem lab90Increment (t h : ℝ) :
    1*5+(t+h)*7 - (1*5+t*7) = 7*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 7 is nonzero. Subtract 5 and divide by 7. Thus t = (y − (5))/(7).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab90Inverse (t y : ℝ) :
    1*5+t*7 = y ↔ t = (y-(5))/(7) := by
  constructor <;> intro he <;> linarith

/-!
## 91. Transporting generalized eigenvectors

[Read chapter 91](books/LinearAlgebra.pdf#page=302)

Part 10 · Scientific computing. Large equations often have a small hidden variable. A
boundary value can determine the interiors of several regions, and a low-dimensional update
can change a large inverse. Check dimensions, invertibility and which side a map acts on
before reducing an equation.

Prerequisites. 26 · Similarity and characteristic roots • 43 · Cyclic modules and rational
form • 64 · Computing eigenvalues • 88 · Matrix pencils and polynomial systems.

A generalized eigenvector of a pair here means a nonzero vector v satisfying Av=μBv. Left
multiplication changes the residual. Right multiplication changes how a candidate vector is
represented. Injectivity on the left prevents losing a nonzero residual. On the right one
must separately check that the transported vector is nonzero.

Example. For A = diag(4,9) and B = diag(2,3), the determinant of A−μB factors as
(4−2μ)(9−3μ). The roots are 2 and 3. Multiplication by any nonzero determinant preserves
exactly these roots.
-/

theorem case91 (m d : ℝ) (hd : d ≠ 0) :
    d*((4-2*m)*(9-3*m)) = 0 ↔ m = 2 ∨ m = 3 := by
  simp only [mul_eq_zero, hd, false_or]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-!
Theorem. For linear A,B,R and injective linear L, LARx = μLBRx iff A(Rx) = μB(Rx).

Proof. Move μ through L by linearity and cancel L by injectivity. The reverse implication
follows by applying L. To transport eigenvectors, also check Rx ≠ 0.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem pencilTransport (A B : V →ₗ[K] W) (R : U →ₗ[K] V)
    (L : W →ₗ[K] W) (h : Function.Injective L) (μ : K) (x : U) :
    L (A (R x)) = μ • L (B (R x)) ↔ A (R x) = μ • B (R x) := by
  rw [← map_smul L, h.eq_iff]

end

/-!
Scope. Cancellation uses injectivity on the left. An eigenvector interpretation also
requires a nonzero transported vector. An injective left transformation preserves the
equation. A proposed eigenvector still needs a nonzero transformed input.

### Problems
-/

/-!
Exercise. For A = I and B = diag(1,0), exhibit a nonzero vector in the kernel of B. Why does
the reduction to B⁻¹A fail?

Hint. An injective left transformation preserves the equation. A proposed eigenvector still
needs a nonzero transformed input.

Solution. The second coordinate vector maps to zero. Since zero also maps to zero, B is
noninjective and has no inverse. In the homogeneous pencil this direction corresponds to an
infinite eigenvalue.
-/

theorem workshop91 :
    (∃ v : ℝ × ℝ, v ≠ 0 ∧ (v.1,(0 : ℝ)) = 0) ∧
    ¬ Function.Injective (fun v : ℝ × ℝ => (v.1,(0 : ℝ))) := by
  refine ⟨⟨(0,1), by simp, rfl⟩, ?_⟩
  intro hi
  have h : ((0,1) : ℝ × ℝ) = (0,0) := hi rfl
  norm_num at h

/-!
Workshop. For A=diag(4,9), B=diag(2,3), inspect the determinant of A−tB. It vanishes when a
nonzero vector can solve the pencil equation. Write F(t) = (4−2·t)·(9−3·t).

Example. In this model t = 3 gives F(t) = (4−2·(3))·(9−3·(3)) = 0.
-/

theorem lab91Reading :
    ((4-2*(3))*(9-3*(3)) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 6·t² − 30·t + 36. The coefficients in ascending order are
36, −30 and 6.
-/

theorem lab91Collect (t : ℝ) :
    (4-2*t)*(9-3*t) = 6*t^2 - 30*t + 36 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(6)·p + (−30). Set p = 5/2. Both
values become (−3/2) + (6)·h².
-/

theorem lab91Symmetry (h : ℝ) :
    (4-2*((5/2)+h))*(9-3*((5/2)+h)) =
      (4-2*((5/2)-h))*(9-3*((5/2)-h)) := by
  ring

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (6)·(t − (3))·(t − (2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3 or t = 2.
-/

theorem lab91Recover (t : ℝ) :
    (4-2*t)*(9-3*t) = 0 ↔ t = 3 ∨ t = 2 := by
  have he : ((4-2*t)*(9-3*t)) - (0) =
      (6)*(t-(3))*(t-(2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (6 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 92. Sylvester and Lyapunov equations

[Read chapter 92](books/LinearAlgebra.pdf#page=304)

Prerequisites. 25 · Eigenvectors and invariant lines • 56 · Resolvents and pseudospectra •
75 · Control and observability.

A Sylvester equation AX−XB=C is linear in an unknown matrix X. For diagonal A and B the
entry equation is (aᵢ−bⱼ)xᵢⱼ=cᵢⱼ. Equal entries make that equation either inconsistent or
free. Evaluating at an eigenvector on the right generalizes this column calculation. A
continuous Lyapunov equation has the related form AX+XAᵀ=C.

Example. With A = diag(3,5), Bv = 2v and Cv = (2,6), set Xv = (x,y). The shifted equation
reads (3x−2x,5y−2y) = (2,6). Hence x = 2 and y = 2.
-/

theorem case92 (x y : ℝ) :
    3*x-2*x = 2 ∧ 5*y-2*y = 6 ↔ x = 2 ∧ y = 2 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Theorem. Suppose AX−XB = C for linear maps and Bv = μv. Then A(Xv)−μXv = Cv.

Proof. Evaluate the operator equation at v. Replace Bv by μv and use linearity of X. Thus an
eigenbasis of B reduces the columns to shifted systems.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem sylvesterMode (A : W →ₗ[K] W) (B : V →ₗ[K] V)
    (X C : V →ₗ[K] W) (μ : K) (v : V)
    (e : ∀ w, A (X w) - X (B w) = C w) (h : B v = μ • v) :
    A (X v) - μ • X v = C v := by
  simpa only [h, map_smul] using e v

end

/-!
Scope. The map equation and a single mode of the right operator give a necessary shifted
equation. When spectra overlap, a Sylvester equation may have many solutions or none. Test
the forcing on the shared mode.

### Problems
-/

/-!
Exercise. For A = diag(1,3) and B = \[1\], which columns C give a solution?

Hint. When spectra overlap, a Sylvester equation may have many solutions or none. Test the
forcing on the shared mode.

Solution. The shifted diagonal is (0,2). Over the reals C must have first entry zero. The
first entry of X is free and the second is half that of C.
-/

theorem workshop92 (c d : ℝ) :
    (∃ x y : ℝ, x-x = c ∧ 3*y-y = d) ↔ c = 0 := by
  constructor
  · rintro ⟨x,y,h,_⟩
    linarith
  · intro h
    exact ⟨0,d/2, by linarith, by linarith⟩

/-!
Workshop. Fix a diagonal entry of A at 5 and a right eigenvalue at 2. For proposed column
component t and target 6, measure the residual. Write F(t) = 5·t−2·t−6.

Example. In this model t = 2 gives F(t) = 5·(2)−2·(2)−6 = 0.
-/

theorem lab92Reading :
    (5*(2)-2*(2)-6 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 3·t − 6, only the linear term changes sign. Subtraction gives −6·t.
-/

theorem lab92Reversal (t : ℝ) :
    5*(-t)-2*(-t)-6 - (5*t-2*t-6) = -6*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 3·h. This increment is
independent of the starting input.
-/

theorem lab92Increment (t h : ℝ) :
    5*(t+h)-2*(t+h)-6 - (5*t-2*t-6) = 3*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 3 is nonzero. Subtract −6 and divide by 3. Thus t = (y − (−6))/(3).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab92Inverse (t y : ℝ) :
    5*t-2*t-6 = y ↔ t = (y-(-6))/(3) := by
  constructor <;> intro he <;> linarith

/-!
## 93. Toeplitz matrices and displacement rank

[Read chapter 93](books/LinearAlgebra.pdf#page=306)

Prerequisites. 18 · Four subspaces and products • 73 · Fourier methods and convolution • 92
· Sylvester and Lyapunov equations.

Toeplitz entries are constant along each diagonal. Shifting both indices by one leaves the
overlapping region unchanged, so a suitable difference of shifted arrays is supported on the
boundary. More generally the displacement of X for A and B is AX−XB. Its rank measures how
many independent columns are needed to describe this defect.

Example. When AX = XB and BY = YC, move A through X and then move B through Y. This gives
A(XY) = (XY)C, so the product has zero displacement.
-/

theorem case93 {R : Type} [Semigroup R] (A B C X Y : R)
    (h : A*X = X*B) (k : B*Y = Y*C) :
    A*(X*Y) = (X*Y)*C := by
  rw [← mul_assoc, h, mul_assoc, k, ← mul_assoc]

/-!
Theorem. For compatible linear maps, AXY−XYC = (AX−XB)Y + X(BY−YC).

Proof. Distribute both terms on the right. Associativity makes the middle terms −XBY and XBY
cancel. This expresses a product displacement through the factor displacements.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

theorem displacementProduct (A : U →ₗ[K] U) (B : W →ₗ[K] W) (C : V →ₗ[K] V)
    (X : W →ₗ[K] U) (Y : V →ₗ[K] W) (v : V) :
    A (X (Y v)) - X (Y (C v)) =
    (A (X (Y v)) - X (B (Y v))) + X (B (Y v) - Y (C v)) := by
  rw [map_sub, sub_add_sub_cancel]

end

/-!
Scope. This pointwise expansion separates two displacements and needs no inverse. A
displacement-rank bound concerns the transformed matrix. The original matrix may still be
invertible.

### Problems
-/

/-!
Exercise. For square real matrices with rank D at most two and rank E at most three, bound
the rank of the product displacement DY+XE.

Hint. A displacement-rank bound concerns the transformed matrix. The original matrix may
still be invertible.

Solution. Each composition has rank bounded by the corresponding displacement rank. The
image of the sum lies in the sum of the two images. Grassmann bounds its dimension by 2+3 =
5.
-/

theorem workshop93 {I : Type} [Fintype I] (D E X Y : Matrix I I ℝ)
    (hD : D.rank ≤ 2) (hE : E.rank ≤ 3) :
    (D*Y + X*E).rank ≤ 5 := by
  let L := (D*Y).mulVecLin
  let M := (X*E).mulVecLin
  have sub : LinearMap.range (D*Y + X*E).mulVecLin ≤
      LinearMap.range L ⊔ LinearMap.range M := by
    rintro z ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨L x, ⟨x,rfl⟩, M x, ⟨x,rfl⟩,
      (Matrix.add_mulVec _ _ _).symm⟩
  apply (Submodule.finrank_mono sub).trans
  have e := (LinearMap.range L).finrank_sup_add_finrank_inf_eq (LinearMap.range M)
  have a : finrank ℝ (LinearMap.range L) ≤ 2 :=
    (Matrix.rank_mul_le_left D Y).trans hD
  have b : finrank ℝ (LinearMap.range M) ≤ 3 :=
    (Matrix.rank_mul_le_right X E).trans hE
  omega

/-!
Workshop. On scalar blocks set A=5, B=3, C=1, X=t and Y=t−1. Add the two transported
displacements and compare with the defect of XY. Write F(t) =
(5·t−t·3)·(t−1)+t·(3·(t−1)−(t−1)).

Example. In this model t = 2 gives F(t) = (5·(2)−(2)·3)·((2)−1)+(2)·(3·((2)−1)−((2)−1)) = 8.
-/

theorem lab93Reading :
    ((5*(2)-(2)*3)*((2)-1)+(2)*(3*((2)-1)-((2)-1)) : ℝ) = 8 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 4·t² − 4·t. The coefficients in ascending order are 0, −4
and 4.
-/

theorem lab93Collect (t : ℝ) :
    (5*t-t*3)*(t-1)+t*(3*(t-1)-(t-1)) = 4*t^2 - 4*t := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (4)·(t − (1/2))² + (−1). The square is nonnegative, so the minimum is −1,
attained at 1/2.
-/

theorem lab93Sharp (t : ℝ) :
    ((5*t-t*3)*(t-1)+t*(3*(t-1)-(t-1)) ≥ -1) ∧
    ((5*(1/2)-(1/2)*3)*((1/2)-1)+(1/2)*(3*((1/2)-1)-((1/2)-1)) : ℝ) = -1 := by
  constructor
  · nlinarith [sq_nonneg (t - (1/2))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 8.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (4)·(t − (2))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −1.
-/

theorem lab93Recover (t : ℝ) :
    (5*t-t*3)*(t-1)+t*(3*(t-1)-(t-1)) = 8 ↔ t = 2 ∨ t = -1 := by
  have he : ((5*t-t*3)*(t-1)+t*(3*(t-1)-(t-1))) - (8) =
      (4)*(t-(2))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (4 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 94. Low-rank inverse updates

[Read chapter 94](books/LinearAlgebra.pdf#page=308)

Prerequisites. 8 · One-sided inverses • 10 · Block systems and complements • 18 · Four
subspaces and products.

A product FG through a small intermediate space changes the identity by low rank. The
smaller solve involves I+GF. To solve (I+FG)y=x, introduce the auxiliary variable z=Gy. Then
y=x−Fz and (I+GF)z=Gx. This derivation explains the order of every factor and the need for
the smaller inverse.

Example. For real scalars F = 2 and G = 3, the inner inverse is T = 1/7. The updated factor
is 1−2·(1/7)·3 = 1/7. Multiplication by the outer factor 1+2·3 returns one.
-/

theorem case94 :
    (1-2*(1/7)*3 : ℝ) = 1/7 ∧
    ((1+2*3)*(1-2*(1/7)*3) : ℝ) = 1 := by norm_num

/-!
Theorem. If a linear T is a right inverse of I+GF, then I−FTG is a right inverse of I+FG for
linear F,G.

Proof. Write y = x−FTGx. Then Gy = Gx−GFTGx = TGx by the inverse relation at Gx.
Substituting gives y+FGy = x.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem woodburyRight (F : W →ₗ[K] V) (G : V →ₗ[K] W)
    (T : W →ₗ[K] W) (h : ∀ z, T z + G (F (T z)) = z) (x : V) :
    (x - F (T (G x))) + F (G (x - F (T (G x)))) = x := by
  rw [map_sub G, ← eq_sub_iff_add_eq.mpr (h (G x)), sub_add_cancel]

end

/-!
Scope. The identity transfers a right inverse across the product in a normalized update.
Match the size of the small inverse to GF. Even if FG and GF have different sizes the update
remains meaningful.

### Problems
-/

/-!
Exercise. On the real plane let F send a to (a,0), and G send (x,y) to 2x. Find the updated
inverse.

Hint. Match the size of the small inverse to GF. Even if FG and GF have different sizes the
update remains meaningful.

Solution. GF multiplies by 2, so T divides by 3. Subtracting FTG(x,y) = (2x/3,0) gives
(x/3,y).
-/

theorem workshop94 (x y : ℝ) :
    (x - 2*x/3,y) = (x/3,y) ∧
    (x/3 + 2*(x/3),y) = (x,y) := by
  constructor <;> apply Prod.ext <;> dsimp <;> ring

/-!
Workshop. In the scalar case F=2 and G=3, try t as the small inverse. Compute the residual
of the proposed large inverse 1−6t by multiplying by 7 and subtracting one. Write F(t) =
7·(1−6·t)−1.

Example. In this model t = 1/7 gives F(t) = 7·(1−6·(1/7))−1 = 0.
-/

theorem lab94Reading :
    (7*(1-6*(1/7))-1 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 6 − 42·t, only the linear term changes sign. Subtraction gives 84·t.
-/

theorem lab94Reversal (t : ℝ) :
    7*(1-6*(-t))-1 - (7*(1-6*t)-1) = 84*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −42·h. This increment is
independent of the starting input.
-/

theorem lab94Increment (t h : ℝ) :
    7*(1-6*(t+h))-1 - (7*(1-6*t)-1) = -42*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −42 is nonzero. Subtract 6 and divide by −42. Thus t = (y − (6))/(−42).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab94Inverse (t y : ℝ) :
    7*(1-6*t)-1 = y ↔ t = (y-(6))/(-42) := by
  constructor <;> intro he <;> linarith

/-!
## 95. Domain decomposition and interfaces

[Read chapter 95](books/LinearAlgebra.pdf#page=310)

Prerequisites. 10 · Block systems and complements • 65 · Sparse direct solvers • 76 ·
Discretizing differential equations.

Split the unknowns into interior variables and shared interface values. For fixed interface
data the interior equations can often be solved independently. Substitute those solutions
into the remaining equations. Their coefficient is the Schur complement. Once the interface
is known, the same interior solves reconstruct the full state.

Example. In 2x+y = 5 and x+3y = 5, use the first equation to set x = (5−y)/2. Substitution
gives 5/2+(5/2)y = 5. The interface variable is y = 1 and recovery gives x = 2.
-/

theorem case95 (x y : ℝ) :
    2*x+y = 5 ∧ x+3*y = 5 ↔ x = 2 ∧ y = 1 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Theorem. For linear C,D,T,B, recovering x = T(f−By) gives Cx+Dy = CTf + (Dy−CTBy).

Proof. Expand T(f−By) by linearity. Apply C and group terms depending on y. With T the
inverse of the interior block, only the interface equation remains.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem interfaceResidual (C : V →ₗ[K] W) (D : W →ₗ[K] W)
    (T : V →ₗ[K] V) (B : W →ₗ[K] V) (f : V) (y : W) :
    C (T (f-B y)) + D y = C (T f) + (D y - C (T (B y))) := by
  rw [map_sub T, map_sub C, sub_add_eq_add_sub, add_sub_assoc]

end

/-!
Scope. Substitution eliminates the interior unknown. The formula assumes the recovery map
has already been supplied. Form the reduced operator and reduced right side together.
Recover eliminated variables only after the interface solve.

### Problems
-/

/-!
Exercise. Two interiors satisfy 2x+y = 0 and 4z+y = 0. Reduce x+z+3y = 9 to the interface y.

Hint. Form the reduced operator and reduced right side together. Recover eliminated
variables only after the interface solve.

Solution. Insert x = −y/2 and z = −y/4. The interface coefficient is 3−1/2−1/4 = 9/4, giving
y = 4.
-/

theorem workshop95 (x y z : ℝ) :
    2*x+y = 0 ∧ 4*z+y = 0 ∧ x+z+3*y = 9 ↔
      x = -2 ∧ y = 4 ∧ z = -1 := by
  constructor <;> rintro ⟨a,b,c⟩ <;> repeat' first | constructor | linarith

/-!
Workshop. For interface value t recover x=(5−t)/2 from the first equation of the worked
system. Measure the signed defect in the second equation. Write F(t) = (5−t)/2+3·t−5.

Example. In this model t = 1 gives F(t) = (5−(1))/2+3·(1)−5 = 0.
-/

theorem lab95Reading :
    ((5-(1))/2+3*(1)-5 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 5·t/2 − 5/2. The coefficients in ascending order are −5/2,
5/2 and 0.
-/

theorem lab95Collect (t : ℝ) :
    (5-t)/2+3*t-5 = 5*t/2 - 5/2 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 5·h/2. This increment is
independent of the starting input.
-/

theorem lab95Increment (t h : ℝ) :
    (5-(t+h))/2+3*(t+h)-5 - ((5-t)/2+3*t-5) = 5*h/2 := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 5/2 is nonzero. Subtract −5/2 and divide by 5/2. Thus t = (y −
(−5/2))/(5/2). Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab95Inverse (t y : ℝ) :
    (5-t)/2+3*t-5 = y ↔ t = (y-(-5/2))/(5/2) := by
  constructor <;> intro he <;> linarith

/-!
## 96. Multigrid and coarse corrections

[Read chapter 96](books/LinearAlgebra.pdf#page=312)

Prerequisites. 69 · Preconditioning • 76 · Discretizing differential equations • 95 · Domain
decomposition and interfaces.

A prolongation P lifts coarse coordinates, and a restriction R collects fine residuals. The
coarse matrix is RAP. An exact coarse solve can eliminate errors representable by P. Other
errors may survive, so a two-level scheme also uses a local smoothing step. Repeating the
construction on smaller grids gives a multilevel method.

Example. Use the identity for A and T. Let P duplicate a scalar and R average a pair. Then
R(Pz) = (z+z)/2 = z, so the coarse correction removes (3,3) exactly.
-/

theorem case96 (z : ℝ) :
    (z+z)/2 = z ∧ ((3:ℝ)-(3+3)/2,(3:ℝ)-(3+3)/2) = (0,0) := by
  exact ⟨by ring, by norm_num⟩

/-!
Theorem. If T is a left inverse of the coarse operator RAP, the error map e ↦ e−PTRAe
annihilates every e = Pz.

Proof. Substitute e = Pz. The correction becomes P applied to T(RAPz), which equals Pz.
Subtraction leaves zero.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem coarseExact (A : V →ₗ[K] V) (P : W →ₗ[K] V)
    (R : V →ₗ[K] W) (T : W →ₗ[K] W)
    (h : ∀ z, T (R (A (P z))) = z) (z : W) :
    P z - P (T (R (A (P z)))) = 0 := by
  rw [h, sub_self]

end

/-!
Scope. A left inverse on the coarse space removes every error in the prolongation range. A
coarse correction removes only the components that the chosen coarse space can represent.

### Problems
-/

/-!
Exercise. With A and T equal to identities, let R average the entries and let P duplicate a
scalar. Compute the coarse correction on (1,−1).

Hint. A coarse correction removes only the components that the chosen coarse space can
represent.

Solution. The average of 1 and −1 is zero. Prolonging zero gives the zero vector, so
subtracting the correction leaves the oscillating error (1,−1).
-/

theorem workshop96 :
    let r := ((1:ℝ)+(-1))/2
    r = 0 ∧ (1-r,-1-r) = (1,-1) := by norm_num

/-!
Workshop. With restriction equal to averaging and prolongation equal to duplication, start
with (3,t). Measure the first component left after coarse correction. Write F(t) =
3−(3+t)/2.

Example. In this model t = 3 gives F(t) = 3−(3+(3))/2 = 0.
-/

theorem lab96Reading :
    (3-(3+(3))/2 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 3/2 − t/2, only the linear term changes sign. Subtraction gives t.
-/

theorem lab96Reversal (t : ℝ) :
    3-(3+(-t))/2 - (3-(3+t)/2) = t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −h/2. This increment is
independent of the starting input.
-/

theorem lab96Increment (t h : ℝ) :
    3-(3+(t+h))/2 - (3-(3+t)/2) = -h/2 := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −1/2 is nonzero. Subtract 3/2 and divide by −1/2. Thus t = (y −
(3/2))/(−1/2). Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab96Inverse (t y : ℝ) :
    3-(3+t)/2 = y ↔ t = (y-(3/2))/(-1/2) := by
  constructor <;> intro he <;> linarith

/-!
## 97. Inverse problems and regularization

[Read chapter 97](books/LinearAlgebra.pdf#page=314)

Prerequisites. 40 · Pseudoinverses and inverse problems • 61 · Conditioning and sensitivity
• 77 · Regression and principal components.

An inverse problem asks for an input from measurements. Small measurement error can lead to
large changes in the recovered input. A regularized fit minimizes a data loss F plus a
weight times a penalty G. In Tikhonov regularization these can be squared norms of a
residual and of the unknown. The comparison below needs only the two stated optimality
inequalities.

Example. Set F(z) = (z−2)² and G(z) = z². At weight zero the minimum occurs at 2. At weight
one the objective becomes 2(z−1)²+2, minimized at 1. The penalty therefore drops from 4 to
1.
-/

theorem case97 (z : ℝ) :
    0 ≤ (z-2)^2 ∧ (z-2)^2+z^2 = 2*(z-1)^2+2 ∧
    2 ≤ (z-2)^2+z^2 ∧ (2^2 : ℝ) = 4 ∧ (1^2 : ℝ) = 1 := by
  exact ⟨sq_nonneg _, by ring, by nlinarith [sq_nonneg (z-1)],
    by norm_num, by norm_num⟩

/-!
Theorem. For real α < β, suppose x beats or ties y for loss F+αG and y beats or ties x for
F+βG. Then G(y) ≤ G(x).

Proof. Add the two inequalities so F cancels. Rearrange to (β−α)(G(y)−G(x)) ≤ 0. The first
factor is positive, giving the result.
-/

section


theorem penaltyMonotonicity {X : Type} (F G : X → ℝ) (x y : X)
    (a b : ℝ) (h : a < b)
    (hx : F x + a*G x ≤ F y + a*G y)
    (hy : F y + b*G y ≤ F x + b*G x) : G y ≤ G x := by
  by_contra! k
  linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]

end

/-!
Scope. Two comparison inequalities suffice for monotonicity. Global minimizers automatically
give those comparisons. Monotonicity of the penalty does not guarantee uniqueness of a
minimizer. It compares achieved penalty values.

### Problems
-/

/-!
Exercise. For F(z) = (z−2)² and G(z) = z², minimize F+3G and compute the unpenalized loss
there.

Hint. Monotonicity of the penalty does not guarantee uniqueness of a minimizer. It compares
achieved penalty values.

Solution. Completing the square gives 4(z−1/2)²+3. This attains the minimum three only at z
= 1/2, where the data loss is (−3/2)² = 9/4.
-/

theorem workshop97 (z : ℝ) :
    3 ≤ (z-2)^2 + 3*z^2 ∧
    ((z-2)^2 + 3*z^2 = 3 ↔ z = 1/2) ∧ ((1:ℝ)/2-2)^2 = 9/4 := by
  have e : (z-2)^2 + 3*z^2 = 4*(z-1/2)^2 + 3 := by ring
  rw [e]
  refine ⟨by nlinarith [sq_nonneg (z-1/2)], ?_, by norm_num⟩
  constructor
  · intro h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (z-1/2)^2 = 0))
  · intro h
    rw [h]
    norm_num

/-!
Workshop. Use target 2 and penalty weight 3. Track the sum of squared misfit and weighted
squared parameter. Write F(t) = (t−2)²+3·t².

Example. In this model t = 1/2 gives F(t) = ((1/2)−2)^2+3·(1/2)^2 = 3.
-/

theorem lab97Reading :
    (((1/2)-2)^2+3*(1/2)^2 : ℝ) = 3 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 4·t² − 4·t + 4. The coefficients in ascending order are 4,
−4 and 4.
-/

theorem lab97Collect (t : ℝ) :
    (t-2)^2+3*t^2 = 4*t^2 - 4*t + 4 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(4)·p + (−4). Set p = 1/2. Both
values become (3) + (4)·h².
-/

theorem lab97Symmetry (h : ℝ) :
    (((1/2)+h)-2)^2+3*((1/2)+h)^2 =
      (((1/2)-h)-2)^2+3*((1/2)-h)^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 3.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (4)·(t − (1/2))·(t − (1/2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1/2.
-/

theorem lab97Recover (t : ℝ) :
    (t-2)^2+3*t^2 = 3 ↔ t = 1/2 := by
  have he : ((t-2)^2+3*t^2) - (3) =
      (4)*(t-(1/2))*(t-(1/2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (4 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 98. Matrix completion and factor models

[Read chapter 98](books/LinearAlgebra.pdf#page=316)

Prerequisites. 18 · Four subspaces and products • 39 · Singular values and low rank • 78 ·
Convex and semidefinite programs.

A mask specifies the entries that have been observed. Filling the others while imposing a
rank bound is matrix completion. For a two-row, two-column array, rank one means the rows
span a line. With a nonzero first entry the first row spans that line. This supplies a
testable constraint involving all four entries and a division whose denominator can be
checked.

Example. The matrix with rows (2,6) and (5,d) has determinant 2d−30. A zero determinant
therefore forces d = 15. For this value the second row is 5/2 times the nonzero first row,
so the completed matrix has rank one.
-/

theorem case98 (d : ℝ) :
    ((!![2,6;5,d] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 ↔ d = 15) ∧
    ((5/2:ℝ)*2,(5/2:ℝ)*6) = (5,15) := by
  constructor
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor <;> intro h <;> linarith
  · norm_num

/-!
Theorem. For a matrix with rows (a,b) and (c,d) over a field, rank one and a ≠ 0 imply ad =
bc and d = bc/a.

Proof. The first row is nonzero. Since the row space has dimension one, the second row is a
multiple of the first. Its first entry forces the multiplier to be c/a. Its second entry
must therefore be (c/a)b. Multiplying by a gives ad = bc. Equivalently, rank one excludes a
nonzero two-by-two determinant, since such a determinant would force rank two. The formal
calculation uses this second argument and then divides by the nonzero pivot.
-/

section
variable {K : Type} [Field K]

theorem rankOneCompletion (a b c d : K) (ha : a ≠ 0)
    (h : a * d = b * c) : d = b * c / a := by
  apply (eq_div_iff ha).mpr
  rw [mul_comm d a, h]

theorem completeFromRank (A : Matrix (Fin 2) (Fin 2) K)
    (h : A.rank = 1) (ha : A 0 0 ≠ 0) :
    A 0 0 * A 1 1 = A 0 1 * A 1 0 ∧
      A 1 1 = A 0 1 * A 1 0 / A 0 0 := by
  have hd : A.det = 0 := by
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    rw [h, Fintype.card_fin] at hr
    exact (by decide : (1 : ℕ) ≠ 2) hr
  rw [Matrix.det_fin_two, sub_eq_zero] at hd
  exact ⟨hd, rankOneCompletion _ _ _ _ ha hd⟩

end

/-!
Scope. The first implication uses the minor equation. The second derives it from matrix rank
one and rules out division by zero. A minor equation determines a missing corner only when
the pivot is nonzero. Record which entries were observed.

### Problems
-/

/-!
Exercise. For rows (0,0) and (3,t), describe the image for every real t. Is the missing
entry unique under a rank-one constraint?

Hint. A minor equation determines a missing corner only when the pivot is nonzero. Record
which entries were observed.

Solution. The first output always vanishes. Every (0,z) occurs by taking input (z/3,0). The
image therefore equals the vertical axis for every t, giving rank one independently of the
missing entry.
-/

theorem workshop98 (t : ℝ) :
    (∀ x y : ℝ, (0*x+0*y, 3*x+t*y) = (0,3*x+t*y)) ∧
    (∀ z : ℝ, ∃ x y : ℝ, (0*x+0*y, 3*x+t*y) = (0,z)) := by
  refine ⟨fun x y => by simp, fun z => ⟨z/3,0,?_⟩⟩
  simp
  ring

/-!
Workshop. Use observed rows (2,6) and (5,t). Take their determinant as the consistency
defect for a rank-one completion. Write F(t) = 2·t−6·5.

Example. In this model t = 15 gives F(t) = 2·(15)−6·5 = 0.
-/

theorem lab98Reading :
    (2*(15)-6*5 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2·t − 30, only the linear term changes sign. Subtraction gives −4·t.
-/

theorem lab98Reversal (t : ℝ) :
    2*(-t)-6*5 - (2*t-6*5) = -4*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 2·h. This increment is
independent of the starting input.
-/

theorem lab98Increment (t h : ℝ) :
    2*(t+h)-6*5 - (2*t-6*5) = 2*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 2 is nonzero. Subtract −30 and divide by 2. Thus t = (y − (−30))/(2).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab98Inverse (t y : ℝ) :
    2*t-6*5 = y ↔ t = (y-(-30))/(2) := by
  constructor <;> intro he <;> linarith

/-!
## 99. Polynomial eigenvalue problems

[Read chapter 99](books/LinearAlgebra.pdf#page=318)

Prerequisites. 28 · Cayley–Hamilton and polynomials • 64 · Computing eigenvalues • 91 ·
Transporting generalized eigenvectors.

For the quadratic pencil D+μC+μ²M a mode consists of a scalar μ and a nonzero vector x
annihilated by that pencil. Set y=μx to trade the quadratic term for an extra variable. The
resulting two equations are linear in the enlarged state for fixed μ, with coefficients
affine in μ.

Example. In the scalar oscillator D = 4, C = 0 and M = 1, any nonzero mode requires μ²+4 =
0. Over the complex numbers the polynomial factors as (μ−2i)(μ+2i). The two possible values
are 2i and −2i.
-/

theorem case99 (t : ℂ) :
    t^2+4 = 0 ↔ t = 2*Complex.I ∨ t = -(2*Complex.I) := by
  have h : t^2+4 = (t-2*Complex.I)*(t+2*Complex.I) := by
    rw [mul_comm (t-2*Complex.I), ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-!
Theorem. Given y = μx, the companion equation −Dx−Cy = μMy is equivalent to Dx+μCx+μ²Mx = 0
for linear maps D,C,M.

Proof. Substitute y = μx, then move scalars outside C and M. Combine the two factors μ and
collect all terms on one side.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem quadraticMode (D C M : V →ₗ[K] V) (x y : V) (μ : K)
    (h : y = μ • x) : -D x - C y = μ • M y ↔
      D x + μ • C x + μ^2 • M x = 0 := by
  rw [h, map_smul C, map_smul M, pow_two, SemigroupAction.mul_smul,
      sub_eq_add_neg, ← neg_add, neg_eq_iff_add_eq_zero]

end

/-!
Scope. Substitution gives the companion equivalence. An eigenmode requires a nonzero first
component vector. Check that an eigenvector of the companion problem produces a nonzero
vector in the original problem.

### Problems
-/

/-!
Exercise. With D = 2, C = 3 and M = 1, find both modes and their companion vectors for x =
1.

Hint. Check that an eigenvector of the companion problem produces a nonzero vector in the
original problem.

Solution. Factor μ²+3μ+2 as (μ+1)(μ+2). The values −1 and −2 give vectors (1,−1) and (1,−2).
-/

theorem workshop99 (t : ℝ) :
    (-2 - 3*t = t*t ↔ t = -1 ∨ t = -2) := by
  constructor
  · intro e
    have h : (t+1)*(t+2) = 0 := by linarith
    exact (mul_eq_zero.mp h).imp (fun a => by linarith) (fun b => by linarith)
  · rintro (rfl|rfl) <;> norm_num

/-!
Workshop. For a scalar damped oscillator with D=2, C=3 and M=1, evaluate the characteristic
polynomial at trial mode t. Write F(t) = 2+3·t+t².

Example. In this model t = −1 gives F(t) = 2+3·(−1)+(−1)^2 = 0.
-/

theorem lab99Reading :
    (2+3*(-1)+(-1)^2 : ℝ) = 0 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t² + 3·t + 2. The coefficients in ascending order are 2, 3
and 1.
-/

theorem lab99Collect (t : ℝ) :
    2+3*t+t^2 = t^2 + 3*t + 2 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (−3/2))² + (−1/4). The square is nonnegative, so the minimum is
−1/4, attained at −3/2.
-/

theorem lab99Sharp (t : ℝ) :
    (2+3*t+t^2 ≥ -1/4) ∧
    (2+3*(-3/2)+(-3/2)^2 : ℝ) = -1/4 := by
  constructor
  · nlinarith [sq_nonneg (t - (-3/2))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 0.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (−1))·(t − (−2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = −1 or t = −2.
-/

theorem lab99Recover (t : ℝ) :
    2+3*t+t^2 = 0 ↔ t = -1 ∨ t = -2 := by
  have he : (2+3*t+t^2) - (0) =
      (1)*(t-(-1))*(t-(-2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 100. Projection and model reduction

[Read chapter 100](books/LinearAlgebra.pdf#page=320)

Prerequisites. 49 · Representations and intertwiners • 66 · Krylov spaces and shifts • 75 ·
Control and observability.

A lifting map P represents a large state by fewer coordinates. A reduced update B is exact
on the represented states if AP=PB. Otherwise the defect AP−PB introduces a fresh error at
each step. The proof for powers explains why exactness for one update is sufficient,
including at the zeroth step.

Example. Take A = diag(2,3), Pz = (z,0), and Bz = 2z. Then A(Pz) = (2z,0) = P(Bz). After k
steps the lifted state is (2ᵏz,0), agreeing with every full update on this axis.
-/

theorem case100 (z : ℝ) (k : ℕ) :
    let A := fun v : ℝ × ℝ => (2*v.1,3*v.2)
    A^[k] (z,0) = (2^k*z,0) := by
  intro A
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    simp [A, mul_assoc]

/-!
Theorem. If the full and reduced linear operators A,B satisfy AP = PB for a lifting map P,
then AᵏP = PBᵏ for every natural k.

Proof. At k = 0 both sides equal P. Apply A to the identity for k. Use AP = PB to move A
past P and gain the next power of B.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem reducedPowers (A : Module.End K V) (B : Module.End K W)
    (P : W →ₗ[K] V) (h : ∀ z, A (P z) = P (B z)) (k : ℕ) (z : W) :
    (A^k) (P z) = P ((B^k) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' B, mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

end

/-!
Scope. Exact intertwining propagates to all natural powers, including the zeroth power. An
exactly invariant reduced space stays invariant for all powers. Approximate invariance
requires a separate error estimate.

### Problems
-/

/-!
Exercise. For A = diag(2,3) and Pz = (z,z), can any scalar B satisfy AP = PB?

Hint. An exactly invariant reduced space stays invariant for all powers. Approximate
invariance requires a separate error estimate.

Solution. At z = 1 the full update gives (2,3). Every lifted reduced state has equal
coordinates, so even this first update fails.
-/

theorem workshop100 : ¬ ∃ b : ℝ, ((2,3) : ℝ × ℝ) = (b,b) := by
  rintro ⟨b,h⟩
  have e := Prod.ext_iff.mp h
  norm_num at e
  linarith

/-!
Workshop. Lift z to (z,z), take A=diag(2,3) and choose a scalar reduced multiplier t. At z=1
measure the squared one-step mismatch. Write F(t) = (2−t)²+(3−t)².

Example. In this model t = 5/2 gives F(t) = (2−(5/2))^2+(3−(5/2))^2 = 1/2.
-/

theorem lab100Reading :
    ((2-(5/2))^2+(3-(5/2))^2 : ℝ) = 1/2 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 2·t² − 10·t + 13, only the linear term changes sign. Subtraction gives
20·t.
-/

theorem lab100Reversal (t : ℝ) :
    (2-(-t))^2+(3-(-t))^2 - ((2-t)^2+(3-t)^2) = 20*t := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(2)·p + (−10). Set p = 5/2. Both
values become (1/2) + (2)·h².
-/

theorem lab100Symmetry (h : ℝ) :
    (2-((5/2)+h))^2+(3-((5/2)+h))^2 =
      (2-((5/2)-h))^2+(3-((5/2)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 1/2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (5/2))·(t − (5/2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 5/2.
-/

theorem lab100Recover (t : ℝ) :
    (2-t)^2+(3-t)^2 = 1/2 ↔ t = 5/2 := by
  have he : ((2-t)^2+(3-t)^2) - (1/2) =
      (2)*(t-(5/2))*(t-(5/2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or, or_self]

/-!
## 101. Random spectra and moments

[Read chapter 101](books/LinearAlgebra.pdf#page=322)

Part 11 · Randomness, tensors and operators. A random variable assigns a number to each
outcome. Two finite experiments are independent if each joint outcome has probability equal
to the product of its marginal probabilities. Variance is the mean squared deviation from
the mean. Start by checking a matrix identity at each outcome before averaging.

Prerequisites. 24 · Trace and cyclic symmetry • 37 · The finite spectral theorem • 60 ·
Trace ideals and energy.

A random matrix assigns a matrix to each outcome. For a finite experiment the expectation of
a quantity is its probability-weighted average. The empirical spectral distribution of a
symmetric matrix puts mass 1/n at each eigenvalue with multiplicity. Its second moment is
the mean of their squares, so diagonalization reduces this statistic to a trace for each
outcome.

Example. Take the real symmetric matrix with rows (0,2) and (2,0). Squaring gives diagonal
entries 4 and 4, with zero off the diagonal. Thus tr(A²) = 8, agreeing with the sum of all
squared entries.
-/

theorem case101 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,2;2,0]
    A^2 = !![4,0;0,4] ∧ (A^2).trace = 8 ∧
    (0^2+2^2+2^2+0^2 : ℝ) = 8 := by
  intro A
  have e : A^2 = !![4,0;0,4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,pow_two,Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [e]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-!
Theorem. For a real symmetric matrix A, tr(A²) equals the sum of all squared entries.

Proof. Replace the first factor by Aᵀ. Each diagonal entry of AᵀA is a column norm squared.
Sum over the columns. For a random matrix this holds for each outcome before taking
expectations.
-/

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem secondMoment (A : Matrix n n ℝ) (h : Aᵀ = A) :
    (A^2).trace = ∑ j, ∑ i, (A i j)^2 := by
  rw [pow_two]
  calc
    (A * A).trace = (Aᵀ * A).trace := by rw [h]
    _ = ∑ j, ∑ i, (A i j)^2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, pow_two]

end

/-!
Scope. The symmetric trace identity is deterministic. A limiting spectral distribution
requires probabilistic hypotheses. A moment identity for each realization does not establish
a limiting spectral distribution.

### Problems
-/

/-!
Exercise. Let A be real symmetric of positive size n with each entry of square 1/n. Compute
tr(A²)/n.

Hint. A moment identity for each realization does not establish a limiting spectral
distribution.

Solution. There are n² entries, each contributing 1/n to the trace identity. This gives
tr(A²) = n and hence normalized trace one, the mean squared eigenvalue by orthogonal
diagonalization.
-/

theorem workshop101 (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hs : Aᵀ = A)
    (h : ∀ i j, (A i j)^2 = 1/(n:ℝ)) :
    (A^2).trace / (n:ℝ) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : (A^2).trace = ∑ j, ∑ i, (A i j)^2 := by
    calc
      _ = (Aᵀ*A).trace := by rw [hs, pow_two]
      _ = _ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.transpose_apply, pow_two]
  rw [e]
  simp [h, nsmul_eq_mul, hn']

/-!
Workshop. For a symmetric two-by-two matrix with diagonal zero and both off-diagonal entries
t, calculate the normalized trace of the square. Write F(t) = (t·t+t·t)/2.

Example. In this model t = 2 gives F(t) = ((2)·(2)+(2)·(2))/2 = 4.
-/

theorem lab101Reading :
    (((2)*(2)+(2)*(2))/2 : ℝ) = 4 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t². The coefficients in ascending order are 0, 0 and 1.
-/

theorem lab101Collect (t : ℝ) :
    (t*t+t*t)/2 = t^2 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 2·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab101Difference (t h : ℝ) :
    ((t+h)*(t+h)+(t+h)*(t+h))/2 +
      ((t-h)*(t-h)+(t-h)*(t-h))/2 -
      2*((t*t+t*t)/2) = 2*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 4.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (2))·(t − (−2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −2.
-/

theorem lab101Recover (t : ℝ) :
    (t*t+t*t)/2 = 4 ↔ t = 2 ∨ t = -2 := by
  have he : ((t*t+t*t)/2) - (4) =
      (1)*(t-(2))*(t-(-2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 102. Covariance in high dimensions

[Read chapter 102](books/LinearAlgebra.pdf#page=324)

Prerequisites. 35 · Least squares and normal equations • 77 · Regression and principal
components • 101 · Random spectra and moments.

Place observations in rows and subtract the mean of each feature column. The centered
columns lie in the hyperplane perpendicular to the all-ones vector. A Gram matrix records
their pairwise dot products. The sample covariance divides this matrix by m−1 for m greater
than one. Such scaling preserves the kernel. With more features than observations this
kernel must be large.

Example. A data matrix with three observations of ten features maps ten coordinates into
three. Its Gram matrix has ten rows and ten columns but the same rank as the data, at most
three even before centering.
-/

theorem case102 (X : Matrix (Fin 3) (Fin 10) ℝ) :
    (Xᵀ*X).rank ≤ 3 := by
  rw [Matrix.rank_transpose_mul_self]
  exact Matrix.rank_le_height X

/-!
Theorem. If a real data matrix X has m rows, the rank of XᵀX is at most m.

Proof. The Gram matrix has the same kernel as X by the squared norm identity. Thus they have
equal rank, and the image of X lies in m-dimensional coordinate space.
-/

section
variable {m n : Type} [Fintype m] [Fintype n]

theorem covarianceRank (X : Matrix m n ℝ) : (Xᵀ*X).rank ≤ Fintype.card m := by
  rw [Matrix.rank_transpose_mul_self]
  exact Matrix.rank_le_card_height X

end

/-!
Scope. The row count bounds Gram rank. Centering can lower this upper bound further.
Centering removes a degree of freedom in sample space, so the attainable rank can be smaller
than the sample count.

### Problems
-/

/-!
Exercise. A centered 50 by 200 data matrix X has rank at most 49 because every column is
perpendicular to the all-ones vector. Deduce a lower bound for the nullity of XᵀX.

Hint. Centering removes a degree of freedom in sample space, so the attainable rank can be
smaller than the sample count.

Solution. The Gram matrix has the same rank as X. Rank–nullity in dimension 200 gives
nullity at least 200−49 = 151.
-/

theorem workshop102 (X : Matrix (Fin 50) (Fin 200) ℝ) (h : X.rank ≤ 49) :
    151 ≤ finrank ℝ (LinearMap.ker (Xᵀ * X).mulVecLin) := by
  have e := (Xᵀ * X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at e
  have r : finrank ℝ (LinearMap.range (Xᵀ * X).mulVecLin) ≤ 49 :=
    (Matrix.rank_transpose_mul_self X).le.trans h
  omega

/-!
Workshop. For the centered feature column (t,−t,0), take the sample variance with divisor
two. Write F(t) = (t²+(−t)²+0)/2.

Example. In this model t = 3 gives F(t) = ((3)^2+(−(3))^2+0)/2 = 9.
-/

theorem lab102Reading :
    (((3)^2+(-(3))^2+0)/2 : ℝ) = 9 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab102Reversal (t : ℝ) :
    ((-t)^2+(-(-t))^2+0)/2 - ((t^2+(-t)^2+0)/2) = 0 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (0))² + (0). The square is nonnegative, so the minimum is 0,
attained at 0.
-/

theorem lab102Sharp (t : ℝ) :
    ((t^2+(-t)^2+0)/2 ≥ 0) ∧
    (((0)^2+(-(0))^2+0)/2 : ℝ) = 0 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 9.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (3))·(t − (−3)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 3 or t = −3.
-/

theorem lab102Recover (t : ℝ) :
    (t^2+(-t)^2+0)/2 = 9 ↔ t = 3 ∨ t = -3 := by
  have he : ((t^2+(-t)^2+0)/2) - (9) =
      (1)*(t-(3))*(t-(-3)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 103. Matrix concentration

[Read chapter 103](books/LinearAlgebra.pdf#page=326)

Prerequisites. 38 · Quadratic forms and positivity • 52 · Positive cones and order • 101 ·
Random spectra and moments.

Independent signs take every joint sign pattern with equal probability. In the square of a
signed sum, averaging cancels terms with a single occurrence of a given sign. The remaining
matrix is a second moment. Bounding the probability of large deviations requires further
estimates. One must keep AB and BA distinct throughout the expansion.

Example. Give two real square matrices independent uniform signs. Averaging the squares of
all four possible signed sums cancels both cross products. The result is A²+B², with no need
to commute A and B.
-/

theorem case103 {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) :
    (A+B)^2 + (A-B)^2 + (-A+B)^2 + (-A-B)^2 =
      4*(A^2+B^2) := by
  noncomm_ring

/-!
Theorem. For real square matrices A,B, (A+B)² + (A−B)² = 2(A²+B²) without a commutation
assumption.

Proof. The first square contributes AB and BA. The second contributes −AB and −BA. Both
ordered products cancel, leaving twice the two pure squares.
-/

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem signVariance (A B : Matrix n n ℝ) :
    (A+B)^2 + (A-B)^2 = 2*(A^2+B^2) := by
  noncomm_ring

end

/-!
Scope. Opposite signs cancel both mixed products before taking norms or expectations. A
formula for an averaged square supplies variance information. A tail estimate also needs
probabilistic hypotheses.

### Problems
-/

/-!
Exercise. For A = diag(3,0) and B = diag(0,4), compute the variance proxy norm ‖A²+B²‖₂.

Hint. A formula for an averaged square supplies variance information. A tail estimate also
needs probabilistic hypotheses.

Solution. The sum is diag(9,16). Its largest singular value is 16. The variance scale after
taking a square root is 4.
-/

theorem workshop103 (x y : ℝ) :
    (9*x)^2 + (16*y)^2 ≤ 16^2*(x^2+y^2) ∧
    ((9*0)^2 + (16*1)^2 : ℝ) = 16^2 ∧ Real.sqrt 16 = 4 := by
  refine ⟨by nlinarith [sq_nonneg x], by norm_num, ?_⟩
  rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num

/-!
Workshop. At a common eigenvector with scalar actions 3 and t, average the squared outputs
over equal and opposite signs. Write F(t) = ((3+t)²+(3−t)²)/2.

Example. In this model t = 4 gives F(t) = ((3+(4))^2+(3−(4))^2)/2 = 25.
-/

theorem lab103Reading :
    (((3+(4))^2+(3-(4))^2)/2 : ℝ) = 25 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t² + 9. The coefficients in ascending order are 9, 0 and 1.
-/

theorem lab103Collect (t : ℝ) :
    ((3+t)^2+(3-t)^2)/2 = t^2 + 9 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(1)·p + (0). Set p = 0. Both
values become (9) + (1)·h².
-/

theorem lab103Symmetry (h : ℝ) :
    ((3+((0)+h))^2+(3-((0)+h))^2)/2 =
      ((3+((0)-h))^2+(3-((0)-h))^2)/2 := by
  ring

/-!
Exercise. Find every real input giving the reading 25.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (4))·(t − (−4)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 4 or t = −4.
-/

theorem lab103Recover (t : ℝ) :
    ((3+t)^2+(3-t)^2)/2 = 25 ↔ t = 4 ∨ t = -4 := by
  have he : (((3+t)^2+(3-t)^2)/2) - (25) =
      (1)*(t-(4))*(t-(-4)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 104. Random embeddings and sketches

[Read chapter 104](books/LinearAlgebra.pdf#page=328)

Prerequisites. 17 · Rank and nullity • 31 · Inner products and inequalities • 103 · Matrix
concentration.

A sketch is a linear map used to replace a large object by fewer measurements. A subspace
embedding bounds lengths above and below on a specified subspace. The lower bound prevents
distinct inputs there from colliding. Outside that subspace a kernel can remain. A random
choice describes how the map is drawn. The test below concerns a fixed realization.

Example. Scale the plane by diag(1/2,2). The squared output is x²/4+4y². Subtracting a
quarter of the squared input leaves 15y²/4, which is nonnegative. Hence the lower norm
factor is 1/2, sharp on the first axis.
-/

theorem case104 (x y : ℝ) :
    (x/2)^2+(2*y)^2 - (x^2+y^2)/4 = 15*y^2/4 ∧
    (x^2+y^2)/4 ≤ (x/2)^2+(2*y)^2 := by
  exact ⟨by ring, by nlinarith [sq_nonneg y]⟩

/-!
Theorem. A linear endomorphism S of a real inner product space satisfying c‖x‖ ≤ ‖Sx‖ for
all x with c > 0 is injective.

Proof. If Sx = Sy, apply the lower bound to x−y. It gives c‖x−y‖ ≤ 0. Positivity forces
‖x−y‖ = 0, hence x = y.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem embeddingInjective (S : H →ₗ[ℝ] H) (c : ℝ) (hc : 0 < c)
    (h : ∀ x, c*‖x‖ ≤ ‖S x‖) : Function.Injective S := by
  intro x y he
  have e := h (x-y)
  rw [map_sub, he, sub_self, norm_zero] at e
  by_contra hn
  exact (not_lt_of_ge e) (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

end

/-!
Scope. A uniform positive lower bound implies injectivity. Random construction of such a map
is a separate question. Distinguish a lower bound on one fixed subspace from a lower bound
on the whole ambient space.

### Problems
-/

/-!
Exercise. Can a real linear map from eight coordinates to four satisfy a uniform positive
lower norm bound?

Hint. Distinguish a lower bound on one fixed subspace from a lower bound on the whole
ambient space.

Solution. Such a bound would make a nonzero difference impossible between two inputs with
equal outputs. The map would be injective, forcing eight to be at most four, a contradiction
independent of the choice of norms.
-/

theorem workshop104 (S : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (c : ℝ) (hc : 0 < c) : ¬ ∀ x, c*‖x‖ ≤ ‖S x‖ := by
  intro h
  have hi : Function.Injective S := by
    intro x y he
    have e := h (x-y)
    rw [map_sub, he, sub_self, norm_zero] at e
    by_contra hn
    exact (not_lt_of_ge e) (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  have d := LinearMap.finrank_le_finrank_of_injective hi
  norm_num [Module.finrank_pi] at d

/-!
Workshop. For S=diag(1/2,2), test the squared lower bound 1/4 at (1,t). Record output energy
minus the proposed minimum. Write F(t) = (1/2)²+(2·t)²−(1+t²)/4.

Example. In this model t = 1 gives F(t) = (1/2)^2+(2·(1))^2−(1+(1)^2)/4 = 15/4.
-/

theorem lab104Reading :
    ((1/2)^2+(2*(1))^2-(1+(1)^2)/4 : ℝ) = 15/4 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 15·t²/4, only the linear term changes sign. Subtraction gives 0.
-/

theorem lab104Reversal (t : ℝ) :
    (1/2)^2+(2*(-t))^2-(1+(-t)^2)/4 - ((1/2)^2+(2*t)^2-(1+t^2)/4) = 0 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute 15·h²/2. Thus a
nonzero step detects the quadratic term here.
-/

theorem lab104Difference (t h : ℝ) :
    (1/2)^2+(2*(t+h))^2-(1+(t+h)^2)/4 +
      (1/2)^2+(2*(t-h))^2-(1+(t-h)^2)/4 -
      2*((1/2)^2+(2*t)^2-(1+t^2)/4) = 15*h^2/2 := by
  ring

/-!
Exercise. Find every real input giving the reading 15/4.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (15/4)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab104Recover (t : ℝ) :
    (1/2)^2+(2*t)^2-(1+t^2)/4 = 15/4 ↔ t = 1 ∨ t = -1 := by
  have he : ((1/2)^2+(2*t)^2-(1+t^2)/4) - (15/4) =
      (15/4)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (15/4 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 105. Randomized range finding

[Read chapter 105](books/LinearAlgebra.pdf#page=330)

Prerequisites. 33 · Projection and best approximation • 39 · Singular values and low rank •
104 · Random embeddings and sketches.

A range finder probes A with columns of Ω. An orthonormal basis Q of the resulting column
space gives the projector QQᵀ. The residual operator measures the output discarded by the
projector. A test using the construction probes alone is guaranteed to vanish, so reserve a
fresh column to check a different direction.

Example. With A = diag(9,1), Ω = e₁ and P the first-axis projection, the sketch is (9,0).
Its projection is unchanged. The residual operator sends (x,y) to (0,y), so it has norm one
despite vanishing on Ω.
-/

theorem case105 (x y : ℝ) :
    ((9*x,y) - (9*x,0) : ℝ × ℝ) = (0,y) ∧
    y^2 ≤ x^2+y^2 ∧ ((1:ℝ)^2 = 0^2+1^2) := by
  exact ⟨by simp, le_add_of_nonneg_left (sq_nonneg _),
    by norm_num⟩

/-!
Theorem. If a square real matrix P fixes the sketch Y = AΩ, then (A−PA)Ω = 0.

Proof. Distribute the product and reassociate (PA)Ω as P(AΩ). The two terms now coincide by
the hypothesis.
-/

section
variable {m n p : Type} [Fintype m] [Fintype n]

theorem rangeResidual (A : Matrix m n ℝ) (Ω : Matrix n p ℝ) (P : Matrix m m ℝ)
    (h : P*(A*Ω) = A*Ω) : (A-P*A)*Ω = 0 := by
  rw [Matrix.sub_mul, Matrix.mul_assoc, h, sub_self]

end

/-!
Scope. The residual vanishes on the construction sketch. Fresh probes can still detect
error. Use a fresh probe to test the residual. A vector already used to construct the range
may give a zero diagnostic by design.

### Problems
-/

/-!
Exercise. For A = diag(9,1) and P = diag(1,0), compare the residual A−PA on the construction
vector e₁ and a fresh probe e₂.

Hint. Use a fresh probe to test the residual. A vector already used to construct the range
may give a zero diagnostic by design.

Solution. The first column is fixed by P, giving residual zero. The second column is killed
by P, giving residual e₂. Testing only the construction column conceals the second error.
-/

theorem workshop105 :
    let A := fun v : ℝ × ℝ => (9*v.1,v.2)
    let P := fun v : ℝ × ℝ => (v.1,(0 : ℝ))
    A (1,0) - P (A (1,0)) = 0 ∧ A (0,1) - P (A (0,1)) = (0,1) := by
  norm_num [Prod.ext_iff]

/-!
Workshop. For A=diag(9,1) and projection onto the first axis, test the residual on (1,t).
Measure the squared length discarded. Write F(t) = (9−9)²+(t−0)².

Example. In this model t = 1 gives F(t) = (9−9)^2+((1)−0)^2 = 1.
-/

theorem lab105Reading :
    ((9-9)^2+((1)-0)^2 : ℝ) = 1 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t². The coefficients in ascending order are 0, 0 and 1.
-/

theorem lab105Collect (t : ℝ) :
    (9-9)^2+(t-0)^2 = t^2 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (1)·(t − (0))² + (0). The square is nonnegative, so the minimum is 0,
attained at 0.
-/

theorem lab105Sharp (t : ℝ) :
    ((9-9)^2+(t-0)^2 ≥ 0) ∧
    ((9-9)^2+((0)-0)^2 : ℝ) = 0 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 1.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (1))·(t − (−1)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 1 or t = −1.
-/

theorem lab105Recover (t : ℝ) :
    (9-9)^2+(t-0)^2 = 1 ↔ t = 1 ∨ t = -1 := by
  have he : ((9-9)^2+(t-0)^2) - (1) =
      (1)*(t-(1))*(t-(-1)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 106. Tensor networks and contractions

[Read chapter 106](books/LinearAlgebra.pdf#page=332)

Prerequisites. 46 · Multilinear maps and tensors • 60 · Trace ideals and energy.

The Kronecker product indexes each row and column by a pair. Its entry at ((i,k),(j,l)) is
AᵢⱼBₖₗ. Contracting a shared index means summing products over its range. A tensor network
collects several arrays linked by contracted indices. The dimension of a shared index is its
bond dimension. Taking the trace closes both index pairs.

Example. For A = diag(1,2) and B = diag(3,4), group the diagonal entries of the Kronecker
product by the index of A. The first pair is (3,4) and the next is (6,8). Their sum 21
equals (1+2)(3+4).
-/

theorem case106 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![3,0;0,4]
    (A ⊗ₖ B).trace = 21 ∧ ((1+2)*(3+4) : ℝ) = 21 := by
  intro A B
  rw [Matrix.trace_kronecker]
  norm_num [A,B, Matrix.trace, Fin.sum_univ_two]

/-!
Theorem. For square matrices over K, tr(A ⊗ B) = tr(A) tr(B).

Proof. Diagonal entries are products AᵢᵢBⱼⱼ indexed by pairs. Sum first over j, factor out
Aᵢᵢ, then sum over i.
-/

section
variable {K : Type} [Field K]
variable {m n : Type} [Fintype m] [Fintype n]

theorem tensorTrace (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  exact Matrix.trace_kronecker A B

end

/-!
Scope. The trace factors for the Kronecker product of two finite square matrices. Check
index ordering when reshaping. A permutation can change the displayed factors while leaving
the trace intact.

### Problems
-/

/-!
Exercise. What trace does a product of three 2×2 identity matrices under ⊗ have?

Hint. Check index ordering when reshaping. A permutation can change the displayed factors
while leaving the trace intact.

Solution. Each trace is 2. Applying the formula twice gives 2³ = 8, agreeing with the
identity in dimension eight.
-/

theorem workshop106 :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    ((I ⊗ₖ I) ⊗ₖ I).trace = 8 := by
  dsimp
  rw [Matrix.trace_kronecker, Matrix.trace_kronecker]
  norm_num [Matrix.trace_one]

/-!
Workshop. Use diagonal factors (1,t) and (3,4). Sum the four diagonal products
independently. Write F(t) = 1·3+1·4+t·3+t·4.

Example. In this model t = 2 gives F(t) = 1·3+1·4+(2)·3+(2)·4 = 21.
-/

theorem lab106Reading :
    (1*3+1*4+(2)*3+(2)*4 : ℝ) = 21 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 7·t + 7, only the linear term changes sign. Subtraction gives −14·t.
-/

theorem lab106Reversal (t : ℝ) :
    1*3+1*4+(-t)*3+(-t)*4 - (1*3+1*4+t*3+t*4) = -14*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 7·h. This increment is
independent of the starting input.
-/

theorem lab106Increment (t h : ℝ) :
    1*3+1*4+(t+h)*3+(t+h)*4 - (1*3+1*4+t*3+t*4) = 7*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 7 is nonzero. Subtract 7 and divide by 7. Thus t = (y − (7))/(7).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab106Inverse (t y : ℝ) :
    1*3+1*4+t*3+t*4 = y ↔ t = (y-(7))/(7) := by
  constructor <;> intro he <;> linarith

/-!
## 107. Tensor rank and degeneration

[Read chapter 107](books/LinearAlgebra.pdf#page=334)

Prerequisites. 48 · Projective spaces and Grassmannians • 106 · Tensor networks and
contractions.

A pure tensor is a product of one vector in each slot. Tensor rank counts the least number
of pure terms in a sum. Border rank permits a limit of such sums. Over the reals in finite
coordinates, convergence means convergence of every entry. The cubic identity below tracks
one entry of a varying pure tensor. It separates first-order terms from higher-order errors.

Example. Perturb each of three scalar factors 1 to 1+t. For t ≠ 0, subtract the original
product and divide by t. Expansion gives 3+3t+t². The constant 3 is the sum of the three
single-factor changes, so the quotient tends to 3.
-/

theorem case107 (t : ℝ) (h : t ≠ 0) :
    ((1+t)^3-1)/t = 3+3*t+t^2 := by
  apply (div_eq_iff h).mpr
  ring

/-!
Theorem. For real a,b,c,x,y,z,t the product (a+tx)(b+ty)(c+tz) equals abc plus t times the
one-variation terms, t² times the two-variation terms and t³xyz.

Proof. Choose a term from each factor. Of the eight choices, exactly three select one
varying entry, three select two, and one each selects zero or three. This is also the
coordinate calculation for a product of three vectors.
-/

section


theorem tangentExpansion (a b c x y z t : ℝ) :
    (a+t*x)*(b+t*y)*(c+t*z) = a*b*c +
       t*(x*b*c+a*y*c+a*b*z) + t^2*(x*y*c+x*b*z+a*y*z) + t^3*x*y*z := by
  ring

end

/-!
Scope. The scalar cubic expansion represents one coordinate of a tensor perturbation.
Convergence of a sequence of low-rank decompositions does not imply convergence of the
individual factors.

### Problems
-/

/-!
Exercise. Expand the difference quotient of the single tensor coordinate (a+tx)(b+ty)(c+tz)
for t nonzero. Which term remains as t tends to zero?

Hint. Convergence of a sequence of low-rank decompositions does not imply convergence of the
individual factors.

Solution. After removing abc and dividing by t, the result is xbc+ayc+abz plus
t(xyc+xbz+ayz)+t²xyz. Only the first three summands survive in the limit. The quotient of
the full products is a sum of two scaled pure tensors, which gives a border-rank bound of
two for the limit.
-/

theorem workshop107 (a b c x y z t : ℝ) (ht : t ≠ 0) :
    ((a+t*x)*(b+t*y)*(c+t*z)-a*b*c)/t =
      (x*b*c+a*y*c+a*b*z) + t*(x*y*c+x*b*z+a*y*z) + t^2*x*y*z := by
  apply (div_eq_iff ht).mpr
  ring

/-!
Workshop. Perturb the first two factors in a single entry and hold the third at 2. Subtract
the baseline and its linear prediction to isolate the nonlinear remainder. Write F(t) =
(1+t)·(3−t)·2−6−4·t.

Example. In this model t = 1/2 gives F(t) = (1+(1/2))·(3−(1/2))·2−6−4·(1/2) = −1/2.
-/

theorem lab107Reading :
    ((1+(1/2))*(3-(1/2))*2-6-4*(1/2) : ℝ) = -1/2 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = −2·t². The coefficients in ascending order are 0, 0 and −2.
-/

theorem lab107Collect (t : ℝ) :
    (1+t)*(3-t)*2-6-4*t = -2*t^2 := by
  ring

/-!
Exercise. Calculate F(t+h)+F(t−h)−2F(t). Can it detect a quadratic contribution?

Hint. Pair the two terms before subtracting the center twice.

Solution. The constant and linear terms cancel. The two squares contribute −4·h². Thus a
nonzero step detects the quadratic term here.
-/

theorem lab107Difference (t h : ℝ) :
    (1+(t+h))*(3-(t+h))*2-6-4*(t+h) +
      (1+(t-h))*(3-(t-h))*2-6-4*(t-h) -
      2*((1+t)*(3-t)*2-6-4*t) = -4*h^2 := by
  ring

/-!
Exercise. Find every real input giving the reading −1/2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−2)·(t − (1/2))·(t − (−1/2)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 1/2 or t = −1/2.
-/

theorem lab107Recover (t : ℝ) :
    (1+t)*(3-t)*2-6-4*t = -1/2 ↔ t = 1/2 ∨ t = -1/2 := by
  have he : ((1+t)*(3-t)*2-6-4*t) - (-1/2) =
      (-2)*(t-(1/2))*(t-(-1/2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 108. Geometry of low-rank models

[Read chapter 108](books/LinearAlgebra.pdf#page=336)

Prerequisites. 39 · Singular values and low rank • 48 · Projective spaces and Grassmannians
• 78 · Convex and semidefinite programs.

The factors in UVᵀ can change even when their product stays fixed. An invertible change in
the internal coordinates can be undone in the other factor. To find the first variation,
replace the factors by U+tX and V+tY. The coefficient of t is the tangent velocity. The
remaining product of the increments measures the second-order error.

Example. Scale one real factor by 1+t and the other by 1−t. The product becomes (1−t²) times
its old value. In each entry the linear changes cancel, leaving only the second-order term.
-/

theorem case108 (u v t : ℝ) :
    ((1+t)*u)*((1-t)*v) = (1-t^2)*(u*v) ∧
    ((1+t)*u)*((1-t)*v) - u*v = -(t^2)*(u*v) := by
  constructor <;> ring

/-!
Theorem. For real rectangular matrices U,V and perturbations X,Y of matching sizes,
(U+X)(V+Y)ᵀ − UVᵀ = XVᵀ + UYᵀ + XYᵀ.

Proof. Distribute transpose across the sum, expand the four products and cancel UVᵀ. Scaling
X and Y by t makes the final term quadratic in t.
-/

section
variable {m n p : Type} [Fintype p]

theorem tangentFactor (U X : Matrix m p ℝ) (V Y : Matrix n p ℝ) :
    (U+X)*(V+Y)ᵀ - U*Vᵀ = X*Vᵀ + U*Yᵀ + X*Yᵀ := by
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

end

/-!
Scope. The exact change includes the quadratic cross term as well as both first-order terms.
Factor coordinates are redundant. A zero first variation can arise from a nonzero change of
coordinates.

### Problems
-/

/-!
Exercise. Show that X = UR and Y = −VRᵀ produce zero first variation for any compatible
square R.

Hint. Factor coordinates are redundant. A zero first variation can arise from a nonzero
change of coordinates.

Solution. Substitute to obtain URVᵀ − U(RVᵀ). The two terms cancel by associativity. This is
a direction changing factor coordinates.
-/

theorem workshop108 {I J R : Type} [Fintype R]
    (U : Matrix I R ℝ) (V : Matrix J R ℝ) (D : Matrix R R ℝ) :
    (U*D)*Vᵀ + U*(-(V*Dᵀ))ᵀ = 0 := by
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]

/-!
Workshop. For a single product 2·3, scale the two factors by opposite relative changes.
Track the difference from 6. Write F(t) = 2·(1+t)·3·(1−t)−6.

Example. In this model t = 1/10 gives F(t) = 2·(1+(1/10))·3·(1−(1/10))−6 = −3/50.
-/

theorem lab108Reading :
    (2*(1+(1/10))*3*(1-(1/10))-6 : ℝ) = -3/50 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = −6·t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab108Reversal (t : ℝ) :
    2*(1+(-t))*3*(1-(-t))-6 - (2*(1+t)*3*(1-t)-6) = 0 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (−6)·(t − (0))² + (0). The square is nonnegative, so the maximum is 0,
attained at 0.
-/

theorem lab108Sharp (t : ℝ) :
    (2*(1+t)*3*(1-t)-6 ≤ 0) ∧
    (2*(1+(0))*3*(1-(0))-6 : ℝ) = 0 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading −3/50.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−6)·(t − (1/10))·(t − (−1/10)). Since the leading
factor is nonzero, the zero-product law gives exactly t = 1/10 or t = −1/10.
-/

theorem lab108Recover (t : ℝ) :
    2*(1+t)*3*(1-t)-6 = -3/50 ↔ t = 1/10 ∨ t = -1/10 := by
  have he : (2*(1+t)*3*(1-t)-6) - (-3/50) =
      (-6)*(t-(1/10))*(t-(-1/10)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-6 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 109. Completely positive maps

[Read chapter 109](books/LinearAlgebra.pdf#page=338)

Prerequisites. 36 · Adjoints and unitary maps • 79 · Quantum states and channels • 106 ·
Tensor networks and contractions.

A positive map preserves positive semidefinite matrices. Complete positivity asks for this
even when the map acts entrywise on matrices of blocks of any size. A Kraus sum adds terms
KᵢρKᵢᴴ. Each term preserves positivity by congruence, including after adjoining identity
factors. Preserving trace is a separate condition on the sum of KᵢᴴKᵢ.

Example. On two coordinates use the complementary projections P = diag(1,0) and Q =
diag(0,1). The sum of their squares is I. The channel PρP+QρQ takes any matrix with rows
(a,b),(c,d) to diag(a,d), removing both off-diagonal entries.
-/

theorem case109 (a b c d : ℂ) :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;0,1]
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;c,d]
    P*P+Q*Q = 1 ∧ P*D*P+Q*D*Q = !![a,0;0,d] := by
  intro P Q D
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P,Q,D]

/-!
Theorem. If a finite complex family Kᵢ satisfies ∑ KᵢᴴKᵢ = I, then ∑ Kᵢ ρ Kᵢᴴ has trace
tr(ρ) for every compatible square ρ.

Proof. Move the trace inside the sum. Cycle each final Kᵢᴴ to the front, then factor out ρ
on the right. Completeness reduces the product to Iρ.
-/

section
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]

theorem krausTrace (F : p → Matrix m n ℂ) (ρ : Matrix n n ℂ)
    (h : ∑ i, (F i)ᴴ * F i = 1) :
    (∑ i, F i * ρ * (F i)ᴴ).trace = ρ.trace := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle (F _) ρ]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, h, one_mul]

end

/-!
Scope. The Kraus normalization gives trace preservation for every compatible input matrix.
Trace preservation alone does not imply complete positivity. The Kraus form supplies
additional structure.

### Problems
-/

/-!
Exercise. Compare the purity tr(ρ²) of the real matrix with all entries 1/2 and the diagonal
matrix obtained by deleting its off-diagonal entries.

Hint. Trace preservation alone does not imply complete positivity. The Kraus form supplies
additional structure.

Solution. The first matrix squares to itself and has trace one. After the deletion, the
square is diagonal with entries 1/4 and trace 1/2. Trace conservation allows a change in
purity.
-/

theorem workshop109 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,1/2;1/2,1/2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,0;0,1/2]
    (A^2).trace = 1 ∧ (B^2).trace = 1/2 := by
  norm_num [pow_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-!
Workshop. Start with equal diagonal entries 1/2 and real off-diagonal entries t, with
magnitude at most 1/2. Measure the loss of purity when the off-diagonal entries are erased.
Write F(t) = (1/4+t²+t²+1/4)−1/2.

Example. In this model t = 1/2 gives F(t) = (1/4+(1/2)^2+(1/2)^2+1/4)−1/2 = 1/2.
-/

theorem lab109Reading :
    ((1/4+(1/2)^2+(1/2)^2+1/4)-1/2 : ℝ) = 1/2 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 2·t². The coefficients in ascending order are 0, 0 and 2.
-/

theorem lab109Collect (t : ℝ) :
    (1/4+t^2+t^2+1/4)-1/2 = 2*t^2 := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(2)·p + (0). Set p = 0. Both
values become (0) + (2)·h².
-/

theorem lab109Symmetry (h : ℝ) :
    (1/4+((0)+h)^2+((0)+h)^2+1/4)-1/2 =
      (1/4+((0)-h)^2+((0)-h)^2+1/4)-1/2 := by
  ring

/-!
Exercise. Find every real input giving the reading 1/2.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (2)·(t − (1/2))·(t − (−1/2)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 1/2 or t = −1/2.
-/

theorem lab109Recover (t : ℝ) :
    (1/4+t^2+t^2+1/4)-1/2 = 1/2 ↔ t = 1/2 ∨ t = -1/2 := by
  have he : ((1/4+t^2+t^2+1/4)-1/2) - (1/2) =
      (2)*(t-(1/2))*(t-(-1/2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 110. Operator algebras and symmetry

[Read chapter 110](books/LinearAlgebra.pdf#page=340)

Prerequisites. 49 · Representations and intertwiners • 50 · Matrix groups and Lie algebras •
58 · Hilbert spaces and adjoints.

An algebra is a vector space with a bilinear multiplication. The commutant of A consists of
matrices X satisfying XA=AX. Closure under addition and scalar multiplication follows by
distributing. Closure under products uses associativity. For a diagonal A, each entry
equation compares the two diagonal values at its row and column.

Example. For A = diag(1,1,2), matrices with a free two-by-two upper block and a scalar last
block commute with A. Left and right multiplication both preserve the upper block and double
the last scalar.
-/

theorem case110 (a b c d t : ℂ) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0;0,1,0;0,0,2]
    let X : Matrix (Fin 3) (Fin 3) ℂ := !![a,b,0;c,d,0;0,0,t]
    X*A = A*X := by
  intro A X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,X,Matrix.mul_apply,Fin.sum_univ_three,mul_comm]

/-!
Theorem. If complex square matrices X and Y commute with A, then XY also commutes with A.

Proof. Reassociate (XY)A to X(YA). Move A across Y and then across X using the two
hypotheses. Reassociate to A(XY).
-/

section
variable {n : Type} [Fintype n]

theorem commutantClosed (A X Y : Matrix n n ℂ) (h : X*A = A*X) (k : Y*A = A*Y) :
    X*Y*A = A*(X*Y) := by
  rw [Matrix.mul_assoc, k, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

end

/-!
Scope. Products remain in the commutant of a fixed complex matrix, even if the two factors
do not commute. A commutant is an algebra. Two members of it need not commute with each
other.

### Problems
-/

/-!
Exercise. Determine the commutant of diag(1,2) over the complex numbers.

Hint. A commutant is an algebra. Two members of it need not commute with each other.

Solution. Entry (i,j) must satisfy (aᵢ−aⱼ)Xᵢⱼ = 0. Distinct diagonal values force both
off-diagonal entries to vanish. Every diagonal matrix works.
-/

theorem workshop110 (a b c d : ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,2]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;c,d]
    X*A = A*X ↔ b = 0 ∧ c = 0 := by
  intro A X
  constructor
  · intro h
    have hb := congrArg (fun M => M 0 1) h
    have hc := congrArg (fun M => M 1 0) h
    simp [X,A,Matrix.mul_apply,Fin.sum_univ_two] at hb hc
    constructor
    · linear_combination hb
    · linear_combination -hc
  · rintro ⟨rfl,rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,A,Matrix.mul_apply,Fin.sum_univ_two]
    ring

/-!
Workshop. Let A=diag(1,2). For X with upper-right entry t, compute the upper-right entry of
XA−AX. A nonzero defect rules out commutation. Write F(t) = t·2−1·t.

Example. In this model t = 3 gives F(t) = (3)·2−1·(3) = 3.
-/

theorem lab110Reading :
    ((3)*2-1*(3) : ℝ) = 3 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t, only the linear term changes sign. Subtraction gives −2·t.
-/

theorem lab110Reversal (t : ℝ) :
    (-t)*2-1*(-t) - (t*2-1*t) = -2*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = h. This increment is independent
of the starting input.
-/

theorem lab110Increment (t h : ℝ) :
    (t+h)*2-1*(t+h) - (t*2-1*t) = h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 1 is nonzero. Subtract 0 and divide by 1. Thus t = (y − (0))/(1).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab110Inverse (t y : ℝ) :
    t*2-1*t = y ↔ t = (y-(0))/(1) := by
  constructor <;> intro he <;> linarith

/-!
## 111. Stochastic trace estimation

[Read chapter 111](books/LinearAlgebra.pdf#page=342)

Part 12 · Research workshops. Begin an investigation with a claim that could fail. Specify
the dimensions, permitted inputs and error being measured. First solve a case small enough
to check by hand. Next vary one parameter while holding the others fixed. A counterexample
rejects a universal claim. A successful instance establishes only that instance.

Prerequisites. 24 · Trace and cyclic symmetry • 60 · Trace ideals and energy • 105 ·
Randomized range finding.

A Rademacher variable is equally likely to be 1 or −1. For a vector of independent such
entries, zᵢ²=1 and distinct coordinates have mean product zero. In the sum for zᵀAz the
expected off-diagonal contributions vanish. This gives a trace estimator using matrix-vector
products. Its variance is the mean squared deviation from the expected value.

Example. For the symmetric matrix with rows (1,4),(4,2), the probes (1,1) and (1,−1) give
1+4+4+2 = 11 and 1−4−4+2 = −5. Their mean is 3, exactly the trace, although each individual
reading misses by eight.
-/

theorem case111 :
    (1+4+4+2 : ℝ) = 11 ∧ (1-4-4+2 : ℝ) = -5 ∧
    ((11+(-5))/2 : ℝ) = 1+2 := by norm_num

/-!
Theorem. For a real matrix with rows (a,b),(c,d), averaging the quadratic forms on (1,1) and
(1,−1) gives a+d.

Proof. The two values are a+b+c+d and a−b−c+d. Their average cancels the off-diagonal terms
exactly. This is the complete sign average in dimension two, since negating a probe changes
nothing.
-/

section


theorem probePair (a b c d : ℝ) : ((a+b+c+d)+(a-b-c+d))/2 = a+d := by
  ring

end

/-!
Scope. Averaging both sign patterns yields the exact trace in dimension two. Record the cost
of the basis used for deflation. Ignoring it favors methods with expensive setup.

### Problems
-/

/-!
Exercise. Find the variance when choosing uniformly between probe values 11 and −5.

Hint. Record the cost of the basis used for deflation. Ignoring it favors methods with
expensive setup.

Solution. Their mean is three. Subtracting it gives deviations 8 and −8. Each square is 64,
so averaging gives variance 64.
-/

theorem workshop111 :
    ((11-3)^2 + (-5-3)^2 : ℝ) / 2 = 64 := by norm_num

/-!
Workshop. Vary both off-diagonal entries of the worked matrix to t. The two distinct
readings are 3+2t and 3−2t. Track their variance. Write F(t) = ((3+2·t−3)²+(3−2·t−3)²)/2.

Example. In this model t = 4 gives F(t) = ((3+2·(4)−3)^2+(3−2·(4)−3)^2)/2 = 64.
-/

theorem lab111Reading :
    (((3+2*(4)-3)^2+(3-2*(4)-3)^2)/2 : ℝ) = 64 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 4·t². The coefficients in ascending order are 0, 0 and 4.
-/

theorem lab111Collect (t : ℝ) :
    ((3+2*t-3)^2+(3-2*t-3)^2)/2 = 4*t^2 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (4)·(t − (0))² + (0). The square is nonnegative, so the minimum is 0,
attained at 0.
-/

theorem lab111Sharp (t : ℝ) :
    (((3+2*t-3)^2+(3-2*t-3)^2)/2 ≥ 0) ∧
    (((3+2*(0)-3)^2+(3-2*(0)-3)^2)/2 : ℝ) = 0 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 64.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (4)·(t − (4))·(t − (−4)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 4 or t = −4.
-/

theorem lab111Recover (t : ℝ) :
    ((3+2*t-3)^2+(3-2*t-3)^2)/2 = 64 ↔ t = 4 ∨ t = -4 := by
  have he : (((3+2*t-3)^2+(3-2*t-3)^2)/2) - (64) =
      (4)*(t-(4))*(t-(-4)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (4 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 112. Block Krylov approximation

[Read chapter 112](books/LinearAlgebra.pdf#page=344)

Prerequisites. 66 · Krylov spaces and shifts • 105 · Randomized range finding.

Starting from a block of columns, a block Krylov space contains their images under
successive powers of T up to a chosen degree. A polynomial filter multiplies each
eigencomponent by the polynomial evaluated at its eigenvalue. Putting a root at an unwanted
eigenvalue removes its component. The cost of an inaccurate root is visible even in a
two-dimensional block.

Example. Take A = diag(7,2) and start from (1,1). Applying A gives (7,2). Subtracting twice
the start gives (5,0), thereby canceling the unwanted second mode exactly.
-/

theorem case112 :
    ((7:ℝ)-2*1,(2:ℝ)-2*1) = (5,0) := by norm_num

/-!
Theorem. If T is linear over K and Tu = au, Tv = bv, then T(u+v)−b(u+v) = (a−b)u.

Proof. Distribute T and the scalar b. The two bv terms cancel, leaving au−bu. This is a
degree-one filter with a zero at b.
-/

section
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

theorem twoModeFilter (T : V →ₗ[K] V) (u v : V) (a b : K)
    (h : T u = a • u) (k : T v = b • v) :
    T (u+v) - b • (u+v) = (a-b) • u := by
  rw [map_add, h, k, smul_add, sub_smul]
  abel

end

/-!
Scope. The filter identity assumes exact eigen-equations. Estimated unwanted eigenvalues can
leave leakage. A filter that suppresses an unwanted mode may also attenuate the wanted one
when the spectral gap is small.

### Problems
-/

/-!
Exercise. For diag(7,2) and starting vector (1,1), use filter t−2.1. What absolute ratio of
unwanted to wanted components remains?

Hint. A filter that suppresses an unwanted mode may also attenuate the wanted one when the
spectral gap is small.

Solution. Subtract 2.1 from each eigenvalue. The filtered vector is (4.9,−0.1), and the
absolute ratio is 0.1/4.9 = 1/49.
-/

theorem workshop112 :
    (7:ℝ)-2.1 = 4.9 ∧ (2:ℝ)-2.1 = -0.1 ∧
    |((2:ℝ)-2.1)/(7-2.1)| = 1/49 := by norm_num

/-!
Workshop. For eigenvalues 7 and 2, apply T−tI to (1,1). Measure the squared unwanted
component. Write F(t) = (2−t)².

Example. In this model t = 21/10 gives F(t) = (2−(21/10))^2 = 1/100.
-/

theorem lab112Reading :
    ((2-(21/10))^2 : ℝ) = 1/100 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t² − 4·t + 4, only the linear term changes sign. Subtraction gives
8·t.
-/

theorem lab112Reversal (t : ℝ) :
    (2-(-t))^2 - ((2-t)^2) = 8*t := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(1)·p + (−4). Set p = 2. Both
values become (0) + (1)·h².
-/

theorem lab112Symmetry (h : ℝ) :
    (2-((2)+h))^2 =
      (2-((2)-h))^2 := by
  ring

/-!
Exercise. Find every real input giving the reading 1/100.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (1)·(t − (21/10))·(t − (19/10)). Since the leading
factor is nonzero, the zero-product law gives exactly t = 21/10 or t = 19/10.
-/

theorem lab112Recover (t : ℝ) :
    (2-t)^2 = 1/100 ↔ t = 21/10 ∨ t = 19/10 := by
  have he : ((2-t)^2) - (1/100) =
      (1)*(t-(21/10))*(t-(19/10)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (1 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 113. Mixed-precision convergence

[Read chapter 113](books/LinearAlgebra.pdf#page=346)

Prerequisites. 61 · Conditioning and sensitivity • 70 · Iterative refinement.

Low precision in an approximate solve can leave a fraction q of the preceding error. A
separately rounded residual can add a bounded amount δ. When 0 ≤ q < 1 and δ ≥ 0, the scalar
recurrence has fixed point L. Iterating the displacement bound multiplies the initial
displacement by q at each step. This controls an upper bound and does not force the actual
error to equal L.

Example. With q = 1/2, δ = 0.001 and e = 0.010, the upper bound qe+δ for the next error is
0.006. The fixed point L of this bounding rule is 0.002 because L = L/2+0.001.
-/

theorem case113 :
    ((1/2)*0.010+0.001 : ℝ) = 0.006 ∧
    (0.001/(1-1/2) : ℝ) = 0.002 ∧
    (0.002 : ℝ) = 0.002/2+0.001 := by norm_num

/-!
Theorem. For real q < 1 and errors satisfying e′ ≤ qe + δ, displacement from L = δ/(1−q)
obeys e′−L ≤ q(e−L).

Proof. The scalar L solves L = qL + δ because 1−q is nonzero. Subtract this equality from
the assumed bound. Iterating the inequality additionally needs q ≥ 0.
-/

section


theorem errorFloor (q e f d : ℝ) (hq : q < 1) (h : f ≤ q*e+d) :
    f-d/(1-q) ≤ q*(e-d/(1-q)) := by
  have a := div_mul_cancel₀ d (sub_ne_zero.mpr hq.ne')
  linarith

end

/-!
Scope. This is a one-step bound. Iterating inequalities in the same direction requires a
nonnegative multiplier. The floor from an upper bound is not a guaranteed lower limit.
Observed errors may fall below it.

### Problems
-/

/-!
Exercise. For q = 0.8, how small must δ be to guarantee L ≤ 10⁻⁶?

Hint. The floor from an upper bound is not a guaranteed lower limit. Observed errors may
fall below it.

Solution. Multiply through by 1−q = 0.2. The condition is δ ≤ 2·10⁻⁷. The bound is the fixed
point of the bounding recurrence.
-/

theorem workshop113 (d : ℝ) :
    d / (1-0.8) ≤ 1/1000000 ↔ d ≤ 2/10000000 := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-0.8)]
  norm_num

/-!
Workshop. Set q=1/2 and δ=1/1000. Starting at error bound t, apply the bounding recurrence
twice. Write F(t) = (t/2+1/1000)/2+1/1000.

Example. In this model t = 1/100 gives F(t) = ((1/100)/2+1/1000)/2+1/1000 = 1/250.
-/

theorem lab113Reading :
    (((1/100)/2+1/1000)/2+1/1000 : ℝ) = 1/250 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t/4 + 3/2000. The coefficients in ascending order are
3/2000, 1/4 and 0.
-/

theorem lab113Collect (t : ℝ) :
    (t/2+1/1000)/2+1/1000 = t/4 + 3/2000 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = h/4. This increment is
independent of the starting input.
-/

theorem lab113Increment (t h : ℝ) :
    ((t+h)/2+1/1000)/2+1/1000 - ((t/2+1/1000)/2+1/1000) = h/4 := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 1/4 is nonzero. Subtract 3/2000 and divide by 1/4. Thus t = (y −
(3/2000))/(1/4). Reversing the operations verifies this input. Each operation was
invertible.
-/

theorem lab113Inverse (t y : ℝ) :
    (t/2+1/1000)/2+1/1000 = y ↔ t = (y-(3/2000))/(1/4) := by
  constructor <;> intro he <;> linarith

/-!
## 114. Spectral graph sparsification

[Read chapter 114](books/LinearAlgebra.pdf#page=348)

Prerequisites. 52 · Positive cones and order • 71 · Spectral graph theory • 103 · Matrix
concentration.

An energy sparsifier uses fewer edges while keeping every quadratic form near its original
value. A single random edge estimate is simpler. Keep the edge with probability p and divide
its weight by p if retained. An unbiased estimate has the original energy as its mean. A
single realization can still discard an important direction.

Example. With weight 3, drop 2 and retention probability 1/4, the original edge energy is
12. On retention use energy 12/(1/4) = 48. On deletion use zero. Their weighted mean is 12.
-/

theorem case114 :
    (3*2^2 : ℝ) = 12 ∧ (12/(1/4) : ℝ) = 48 ∧
    ((1/4)*48+(3/4)*0 : ℝ) = 12 := by norm_num

/-!
Theorem. For a real edge of weight w with drop d kept with probability p in (0,1\], the mean
of the reweighted energy is wd².

Proof. A kept edge contributes wd²/p and an omitted edge contributes zero. Multiply each by
its probability and add. Cancelling the nonzero p proves the identity.
-/

section


theorem edgeReweight (w d p : ℝ) (hp : 0 < p) (_hu : p ≤ 1) :
    p*(w*d^2/p) + (1-p)*0 = w*d^2 := by
  rw [mul_zero, add_zero, mul_div_cancel₀ _ hp.ne']

end

/-!
Scope. The two-outcome mean concerns one reweighted edge. Simultaneous spectral control
requires additional estimates. An unbiased estimator can miss a bridge in a particular
trial. Test connectivity as well as mean edge energy.

### Problems
-/

/-!
Exercise. An edge of energy 12 is kept with probability 1/4 and reweighted to 48. Verify its
mean, and show that losing it violates a relative tolerance of one half.

Hint. An unbiased estimator can miss a bridge in a particular trial. Test connectivity as
well as mean edge energy.

Solution. The mean is 48/4 plus the zero contribution of a lost edge, hence 12. Losing the
edge has probability 3/4 and gives zero, strictly below the required lower bound six. Thus
unbiasedness alone cannot guarantee simultaneous preservation.
-/

theorem workshop114 :
    (1:ℝ)/4*48 + (1-1/4)*0 = 12 ∧ (1:ℝ)-1/4 = 3/4 ∧
    (0:ℝ) < (1-1/2)*12 := by norm_num

/-!
Workshop. For weight 3, drop t and retention probability 1/4, track the expected energy by
summing both possible contributions. Write F(t) = (1/4)·(3·t²/(1/4))+(3/4)·0.

Example. In this model t = 2 gives F(t) = (1/4)·(3·(2)^2/(1/4))+(3/4)·0 = 12.
-/

theorem lab114Reading :
    ((1/4)*(3*(2)^2/(1/4))+(3/4)*0 : ℝ) = 12 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 3·t², only the linear term changes sign. Subtraction gives 0.
-/

theorem lab114Reversal (t : ℝ) :
    (1/4)*(3*(-t)^2/(1/4))+(3/4)*0 - ((1/4)*(3*t^2/(1/4))+(3/4)*0) = 0 := by
  ring

/-!
Exercise. Where is the extremum of the real polynomial? Give a sharp bound.

Hint. Complete a square. Pay attention to its coefficient.

Solution. F(t) = (3)·(t − (0))² + (0). The square is nonnegative, so the minimum is 0,
attained at 0.
-/

theorem lab114Sharp (t : ℝ) :
    ((1/4)*(3*t^2/(1/4))+(3/4)*0 ≥ 0) ∧
    ((1/4)*(3*(0)^2/(1/4))+(3/4)*0 : ℝ) = 0 := by
  constructor
  · nlinarith [sq_nonneg (t - (0))]
  · norm_num

/-!
Exercise. Find every real input giving the reading 12.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (3)·(t − (2))·(t − (−2)). Since the leading factor is
nonzero, the zero-product law gives exactly t = 2 or t = −2.
-/

theorem lab114Recover (t : ℝ) :
    (1/4)*(3*t^2/(1/4))+(3/4)*0 = 12 ↔ t = 2 ∨ t = -2 := by
  have he : ((1/4)*(3*t^2/(1/4))+(3/4)*0) - (12) =
      (3)*(t-(2))*(t-(-2)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (3 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 115. Tensor network conditioning

[Read chapter 115](books/LinearAlgebra.pdf#page=350)

Prerequisites. 51 · Induced norms and duality • 106 · Tensor networks and contractions • 108
· Geometry of low-rank models.

A gauge inserts a change of basis and its inverse along a shared tensor index. The
contracted array stays fixed. Intermediate entries, however, may grow large. If one inverse
is perturbed, the adjacent factor can amplify the error. A useful diagnostic compares the
norm of the represented array with the product of the factor norms.

Example. With both exterior factors equal to I take G = diag(100,0.01) and H =
diag(0.01,100). Their product is I. Each factor stretches a coordinate axis by 100 and
stretches no vector by more. Thus the product of their norms is 10,000 but the norm of the
product is one.
-/

theorem case115 (x y : ℝ) :
    ((100*(0.01*x),0.01*(100*y)) : ℝ × ℝ) = (x,y) ∧
    (100*x)^2+(0.01*y)^2 ≤ 10000*(x^2+y^2) ∧
    (0.01*x)^2+(100*y)^2 ≤ 10000*(x^2+y^2) ∧
    (100*100 : ℝ) = 10000 := by
  refine ⟨?_,?_,?_,by norm_num⟩
  · exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  · nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg x]

/-!
Theorem. For compatible real matrices with a square internal pair G,H satisfying GH = I,
(UG)(HV) = UV.

Proof. By associativity the internal product GH sits between U and V. Replace it by the
identity. The represented map survives even though the factors may have very different
norms.
-/

section
variable {m n p : Type} [Fintype n] [DecidableEq n]

theorem bondGauge (U : Matrix m n ℝ) (V : Matrix n p ℝ) (G H : Matrix n n ℝ)
    (h : G*H = 1) : (U*G)*(H*V) = U*V := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G H, h, Matrix.one_mul]

end

/-!
Scope. The internal factors cancel in exact arithmetic. Their individual norms may still be
large. The same contracted tensor admits many internal scales. Intermediate norms reveal
sensitivity hidden by the final norm.

### Problems
-/

/-!
Exercise. For bounded endomorphisms on one real normed space with GH = I, bound the change
after replacing H by H+E in UGHV.

Hint. The same contracted tensor admits many internal scales. Intermediate norms reveal
sensitivity hidden by the final norm.

Solution. Expanding gives UGHV+UGEV. The first term equals UV by the inverse relation.
Applying the operator norm composition bound three times gives the product of the norms of
U, G, E and V.
-/

theorem workshop115 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U G H D V : E →L[ℝ] E) (h : G.comp H = ContinuousLinearMap.id ℝ E) :
    ‖(U.comp G).comp ((H+D).comp V) - U.comp V‖ ≤
      ‖U‖ * ‖G‖ * ‖D‖ * ‖V‖ := by
  have eq : (U.comp G).comp ((H+D).comp V) - U.comp V =
      ((U.comp G).comp D).comp V := by
    ext x
    have hx : G (H (V x)) = V x := DFunLike.congr_fun h (V x)
    simp [hx]
  rw [eq]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul_of_nonneg_right (U.opNorm_comp_le G) (norm_nonneg _)

/-!
Workshop. In one internal direction use multipliers 100 and 1/100. Add t to the latter.
Measure the signed defect from the identity. Write F(t) = 100·(1/100+t)−1.

Example. In this model t = 1/100 gives F(t) = 100·(1/100+(1/100))−1 = 1.
-/

theorem lab115Reading :
    (100*(1/100+(1/100))-1 : ℝ) = 1 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 100·t. The coefficients in ascending order are 0, 100 and
0.
-/

theorem lab115Collect (t : ℝ) :
    100*(1/100+t)-1 = 100*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 100·h. This increment is
independent of the starting input.
-/

theorem lab115Increment (t h : ℝ) :
    100*(1/100+(t+h))-1 - (100*(1/100+t)-1) = 100*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 100 is nonzero. Subtract 0 and divide by 100. Thus t = (y − (0))/(100).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab115Inverse (t y : ℝ) :
    100*(1/100+t)-1 = y ↔ t = (y-(0))/(100) := by
  constructor <;> intro he <;> linarith

/-!
## 116. Adapters and effective rank

[Read chapter 116](books/LinearAlgebra.pdf#page=352)

Prerequisites. 18 · Four subspaces and products • 80 · Learning and reverse differentiation
• 108 · Geometry of low-rank models.

An adapter changes a weight matrix by BA with inner dimension r. Each output lies in the
column space of B. The inner dimension therefore limits the number of independent update
directions. This upper bound alone cannot tell how many singular values remain large. Adding
updates can introduce new directions or cancel old ones.

Example. For a 4096 by 4096 weight, factors of shapes 4096 by 8 and 8 by 4096 use 65,536
entries. Every output lies in the span of the eight columns of the left factor, so the
update has rank at most eight.
-/

theorem case116 {I : Type} (B : Matrix I (Fin 8) ℝ)
    (A : Matrix (Fin 8) I ℝ) [Fintype I] :
    4096*8+8*4096 = 65536 ∧ (B*A).rank ≤ 8 := by
  refine ⟨by decide, ?_⟩
  exact (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_card_width B)

/-!
Theorem. If a real update factors as BA with B of width r, its rank is at most r.

Proof. The columns of BA are linear combinations of the r columns of B. Their span therefore
has dimension at most r, even when both outside dimensions are much larger.
-/

section
variable {m n p : Type} [Fintype n] [Fintype p]

theorem adapterRank (B : Matrix m n ℝ) (A : Matrix n p ℝ) :
    (B*A).rank ≤ Fintype.card n := by
  exact (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_card_width B)

end

/-!
Scope. The intermediate width bounds algebraic rank and says nothing about prediction
quality. The rank budget is an upper bound. Inspect the singular spectrum before
interpreting it as effective dimension.

### Problems
-/

/-!
Exercise. Over the rationals, can two rank-one adapters have sum of rank two?

Hint. The rank budget is an upper bound. Inspect the singular spectrum before interpreting
it as effective dimension.

Solution. Use diag(1,0) and diag(0,1). Each diagonal matrix has one nonzero entry and hence
rank one. Their sum is the two-dimensional identity.
-/

theorem workshop116 :
    let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1,0]
    let Q : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![0,1]
    P.rank = 1 ∧ Q.rank = 1 ∧ (P+Q).rank = 2 := by
  intro P Q
  have h : P+Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Q,Matrix.diagonal,Matrix.one_apply]
  rw [h, Matrix.rank_one, Fintype.card_fin]
  unfold P Q
  rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
  decide

/-!
Workshop. Add the rank-one update diag(1,0) to diag(0,t). Monitor the determinant of their
sum, allowing the second update to vanish at zero. Write F(t) = 1·t−0·0.

Example. In this model t = 1 gives F(t) = 1·(1)−0·0 = 1.
-/

theorem lab116Reading :
    (1*(1)-0*0 : ℝ) = 1 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = t, only the linear term changes sign. Subtraction gives −2·t.
-/

theorem lab116Reversal (t : ℝ) :
    1*(-t)-0*0 - (1*t-0*0) = -2*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = h. This increment is independent
of the starting input.
-/

theorem lab116Increment (t h : ℝ) :
    1*(t+h)-0*0 - (1*t-0*0) = h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 1 is nonzero. Subtract 0 and divide by 1. Thus t = (y − (0))/(1).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab116Inverse (t y : ℝ) :
    1*t-0*0 = y ↔ t = (y-(0))/(1) := by
  constructor <;> intro he <;> linarith

/-!
## 117. Streaming attention

[Read chapter 117](books/LinearAlgebra.pdf#page=354)

Prerequisites. 73 · Fourier methods and convolution • 80 · Learning and reverse
differentiation.

Softmax assigns weights proportional to exp(sᵢ). For a block, subtract its largest score m
before exponentiating. Store the sum of the scaled weights and their weighted value sum. To
merge two blocks take the larger maximum M and multiply both sums from each block by
exp(m−M). The common factor cancels when dividing. This keeps only running sums and a
maximum.

Example. Blocks of masses 3 and 1 have means 2 and 10. The common-scale numerator is
3·2+1·10 = 16 and the total mass is 4. The merged mean is 4. Averaging the two means without
the masses would give 6.
-/

theorem case117 :
    ((3*2+1*10)/(3+1) : ℝ) = 4 ∧ ((2+10)/2 : ℝ) = 6 := by norm_num

/-!
Theorem. For positive real weights a,b and real values x,y, the merged mean equals x +
b(y−x)/(a+b).

Proof. Multiply by a+b, which is positive. Expanding (a+b)x + b(y−x) cancels bx and leaves
ax+by. This applies componentwise after both blocks use a common exponential scale.
-/

section


theorem weightedMerge (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*x+b*y)/(a+b) = x+b*(y-x)/(a+b) := by
  have hab : a+b ≠ 0 := (add_pos ha hb).ne'
  field_simp
  ring

end

/-!
Scope. The formula combines positive masses on a common scale and applies to each component
separately. A common exponential scale is essential. Raw block sums belonging to distinct
maxima cannot be combined directly.

### Problems
-/

/-!
Exercise. Two blocks store local masses 2 and 1 with score maxima 0 and log 2. What masses
share the larger scale?

Hint. A common exponential scale is essential. Raw block sums belonging to distinct maxima
cannot be combined directly.

Solution. Multiply the first by exp(−log 2) = 1/2 and leave the second unchanged. The
common-scale masses are 1 and 1, so the means now carry equal weight.
-/

theorem workshop117 :
    2 * Real.exp (0 - Real.log 2) = 1 ∧
    1 * Real.exp (Real.log 2 - Real.log 2) = 1 := by
  rw [zero_sub, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-!
Workshop. With masses 3 and 1 on a common scale, fix the first mean at 2 and vary the second
mean t. Compute the merged output. Write F(t) = (3·2+1·t)/(3+1).

Example. In this model t = 10 gives F(t) = (3·2+1·(10))/(3+1) = 4.
-/

theorem lab117Reading :
    ((3*2+1*(10))/(3+1) : ℝ) = 4 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = t/4 + 3/2. The coefficients in ascending order are 3/2, 1/4
and 0.
-/

theorem lab117Collect (t : ℝ) :
    (3*2+1*t)/(3+1) = t/4 + 3/2 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = h/4. This increment is
independent of the starting input.
-/

theorem lab117Increment (t h : ℝ) :
    (3*2+1*(t+h))/(3+1) - ((3*2+1*t)/(3+1)) = h/4 := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 1/4 is nonzero. Subtract 3/2 and divide by 1/4. Thus t = (y −
(3/2))/(1/4). Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab117Inverse (t y : ℝ) :
    (3*2+1*t)/(3+1) = y ↔ t = (y-(3/2))/(1/4) := by
  constructor <;> intro he <;> linarith

/-!
## 118. Quantized matrix products

[Read chapter 118](books/LinearAlgebra.pdf#page=356)

Prerequisites. 51 · Induced norms and duality • 61 · Conditioning and sensitivity • 80 ·
Learning and reverse differentiation.

Quantization represents an entry approximately by a scale times an integer offset from a
chosen zero point. Write the reconstructed matrices as A+E and B+F. The errors include
clipping and rounding in the inputs. Multiplying the reconstructed values exactly isolates
the contribution of the input errors. A rounded accumulator would introduce another error.

Example. For a = 2, b = 3, e = 0.1 and f = −0.2, the terms af, eb and ef are −0.4, 0.3 and
−0.02. Adding gives −0.12. Directly multiplying the perturbed factors gives 5.88 instead of
6.
-/

theorem case118 :
    (2*(-0.2) : ℝ) = -0.4 ∧ (0.1*3 : ℝ) = 0.3 ∧
    (0.1*(-0.2) : ℝ) = -0.02 ∧
    ((2+0.1)*(3-0.2) : ℝ) = 5.88 ∧
    ((2+0.1)*(3-0.2)-2*3 : ℝ) = -0.12 := by norm_num

/-!
Theorem. For real matrices A,B with matching perturbations E,F, (A+E)(B+F)−AB = AF + EB +
EF.

Proof. Distribute both products. The unperturbed term AB cancels. Keeping EF makes the
formula exact even for large perturbations.
-/

section
variable {m n p : Type} [Fintype n]

theorem twoErrors (A E : Matrix m n ℝ) (B F : Matrix n p ℝ) :
    (A+E)*(B+F) - A*B = A*F + E*B + E*F := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

end

/-!
Scope. Exact expansion includes the product of perturbations. Additional rounding during
accumulation needs a separate model. Report per-channel errors alongside an average. A small
global error can mask a severe outlier.

### Problems
-/

/-!
Exercise. For bounded endomorphisms of a real normed space, suppose both original operator
norms are at most 1 and both perturbation norms at most 0.01. Bound the product error.

Hint. Report per-channel errors alongside an average. A small global error can mask a severe
outlier.

Solution. The triangle inequality and submultiplicativity give three bounds. Adding them
produces 0.01+0.01+0.0001 = 0.0201. This covers input perturbations alone.
-/

theorem workshop118 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B X Y : E →L[ℝ] E) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hx : ‖X‖ ≤ 0.01) (hy : ‖Y‖ ≤ 0.01) :
    ‖(A+X).comp (B+Y) - A.comp B‖ ≤ 0.0201 := by
  have e : (A+X).comp (B+Y) - A.comp B = A.comp Y + X.comp B + X.comp Y := by
    ext x
    simp only [_root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, map_add]
    abel
  rw [e]
  have i := (A.opNorm_comp_le Y).trans
    (mul_le_mul ha hy (norm_nonneg Y) zero_le_one)
  have j := (X.opNorm_comp_le B).trans
    (mul_le_mul hx hb (norm_nonneg B) (by norm_num))
  have k := (X.opNorm_comp_le Y).trans
    (mul_le_mul hx hy (norm_nonneg Y) (by norm_num))
  linarith [norm_add_le (A.comp Y + X.comp B) (X.comp Y),
    norm_add_le (A.comp Y) (X.comp B)]

/-!
Workshop. Perturb scalar factors 2 and 3 by t and −2t. Measure the signed difference from
their exact product. Write F(t) = (2+t)·(3−2·t)−6.

Example. In this model t = 1/10 gives F(t) = (2+(1/10))·(3−2·(1/10))−6 = −3/25.
-/

theorem lab118Reading :
    ((2+(1/10))*(3-2*(1/10))-6 : ℝ) = -3/25 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = −2·t² − t, only the linear term changes sign. Subtraction gives 2·t.
-/

theorem lab118Reversal (t : ℝ) :
    (2+(-t))*(3-2*(-t))-6 - ((2+t)*(3-2*t)-6) = 2*t := by
  ring

/-!
Exercise. Find a center p for which F(p+h)=F(p−h) for every real h.

Hint. Set the coefficient of h in the shifted expression to zero.

Solution. The linear coefficient after shifting by p is 2·(−2)·p + (−1). Set p = −1/4. Both
values become (1/8) + (−2)·h².
-/

theorem lab118Symmetry (h : ℝ) :
    (2+((-1/4)+h))*(3-2*((-1/4)+h))-6 =
      (2+((-1/4)-h))*(3-2*((-1/4)-h))-6 := by
  ring

/-!
Exercise. Find every real input giving the reading −3/25.

Hint. Subtract the specified reading. One root is known from the calculation.

Solution. The difference factors as (−2)·(t − (1/10))·(t − (−3/5)). Since the leading factor
is nonzero, the zero-product law gives exactly t = 1/10 or t = −3/5.
-/

theorem lab118Recover (t : ℝ) :
    (2+t)*(3-2*t)-6 = -3/25 ↔ t = 1/10 ∨ t = -3/5 := by
  have he : ((2+t)*(3-2*t)-6) - (-3/25) =
      (-2)*(t-(1/10))*(t-(-3/5)) := by ring
  rw [← sub_eq_zero, he]
  have hn : (-2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hn, false_or]

/-!
## 119. GPU tiling and kernel fusion

[Read chapter 119](books/LinearAlgebra.pdf#page=358)

Prerequisites. 7 · Products and transposes • 90 · Bilinear complexity of multiplication •
118 · Quantized matrix products.

Tiling partitions a product into rectangular blocks. Each output block sums products over
the shared block index. Fusion evaluates a later operation before an intermediate array has
to be written out. The algebra below permits reassociation in exact arithmetic. A memory
cost comparison must also specify which blocks fit in fast storage and how often they are
reused.

Example. Choose A = 2I, B = 3I, C = −I and D = I. Combining the products first gives (6−1)X
= 5X. The two separate branches give 6X and −X, whose sum agrees in exact arithmetic.
-/

theorem case119 {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) :
    ((2:ℝ)*3+(-1)*1) • x = (5:ℝ) • x ∧
    (2:ℝ) • ((3:ℝ) • x) + (-1:ℝ) • ((1:ℝ) • x) = (5:ℝ) • x := by
  constructor <;> module

/-!
Theorem. Over a field, (AB + CD)X = A(BX) + C(DX) for square matrices of the same size.

Proof. Distribute the multiplication by X on the right, then reassociate each chain without
exchanging any factors. Both expressions are equal in exact arithmetic.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n]

theorem tiledProduct (A B C D X : Matrix n n K) :
    (A*B+C*D)*X = A*(B*X)+C*(D*X) := by
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]

end

/-!
Scope. Field arithmetic justifies reassociation. A rounded computation can follow a
different reduction path. Preserve the exact input bit patterns in the two runs. A
difference in input rounding would confound a comparison.

### Problems
-/

/-!
Exercise. Check the rounding interval for −999·1.01 to three significant decimal digits and
compare (1000−999)·1.01 with 1000·1.01 plus the rounded product.

Hint. Preserve the exact input bit patterns in the two runs. A difference in input rounding
would confound a comparison.

Solution. The product −1008.99 lies strictly between −1015 and −1005, so rounding to the
nearest ten gives −1010. The first expression gives 1.01 and the second gives 1010−1010 = 0.
-/

theorem workshop119 :
    (1000-999 : ℚ)*1.01 = 1.01 ∧
    (-1015:ℚ) < (-999)*1.01 ∧ (-999:ℚ)*1.01 < -1005 ∧
    (1000:ℚ)*1.01 - 1010 = 0 := by norm_num

/-!
Workshop. Set A=2I, B=3I, C=−I and D=I. Take one entry of X equal to t. Track the sum of
contributions at that entry. Write F(t) = 2·(3·t)+(−1)·(1·t).

Example. In this model t = 2 gives F(t) = 2·(3·(2))+(−1)·(1·(2)) = 10.
-/

theorem lab119Reading :
    (2*(3*(2))+(-1)*(1*(2)) : ℝ) = 10 := by
  norm_num

/-!
Exercise. Find a polynomial for F with like powers collected.

Hint. Distribute each product before combining terms of equal degree.

Solution. Expanding gives F(t) = 5·t. The coefficients in ascending order are 0, 5 and 0.
-/

theorem lab119Collect (t : ℝ) :
    2*(3*t)+(-1)*(1*t) = 5*t := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = 5·h. This increment is
independent of the starting input.
-/

theorem lab119Increment (t h : ℝ) :
    2*(3*(t+h))+(-1)*(1*(t+h)) - (2*(3*t)+(-1)*(1*t)) = 5*h := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope 5 is nonzero. Subtract 0 and divide by 5. Thus t = (y − (0))/(5).
Reversing the operations verifies this input. Each operation was invertible.
-/

theorem lab119Inverse (t y : ℝ) :
    2*(3*t)+(-1)*(1*t) = y ↔ t = (y-(0))/(5) := by
  constructor <;> intro he <;> linarith

/-!
## 120. Certified numerical linear algebra

[Read chapter 120](books/LinearAlgebra.pdf#page=360)

Prerequisites. 51 · Induced norms and duality • 61 · Conditioning and sensitivity • 113 ·
Mixed-precision convergence.

An a posteriori bound uses information computed after an approximation is available. Given
Ax★=b and candidate x, write x★−x as B(b−Ax)+(I−BA)(x★−x). Bound the norm of the first term
by r and the operator norm of the defect by q. A certificate needs rigorous upper bounds.
Rational data or outward-rounded intervals can supply them.

Example. Suppose e ≤ d ≤ 0.003+0.25e. Combining the inequalities and subtracting one quarter
of e gives 0.75e ≤ 0.003. Division by 0.75 yields the certified upper bound e ≤ 0.004.
-/

theorem case120 (e d : ℝ) (h : e ≤ d) (k : d ≤ 0.003+0.25*e) :
    e ≤ 0.004 := by
  linarith

/-!
Theorem. For real d,r,e,q with q < 1, if d ≤ r + qe and e ≤ d, then e ≤ r/(1−q).

Proof. Chain the two bounds to obtain e ≤ r + qe. Move qe to the left and factor out e.
Division by the positive 1−q preserves the inequality.
-/

section


theorem certifiedBound (d r e q : ℝ) (hq : q < 1) (h : d ≤ r+q*e) (k : e ≤ d) :
    e ≤ r/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  linarith

end

/-!
Scope. The scalar certificate requires both input inequalities and a strictly positive
denominator. If q reaches one, division by 1−q is unavailable. The failure of this
certificate alone does not show the solver failed.

### Problems
-/

/-!
Exercise. For bounded endomorphisms A and B on one real normed space with Ay = b, prove the
residual certificate for ‖y−x‖ when ‖I−BA‖ < 1.

Hint. If q reaches one, division by 1−q is unavailable. The failure of this certificate
alone does not show the solver failed.

Solution. Write y−x = B(b−Ax)+(I−BA)(y−x). The triangle inequality and operator bound give
the residual norm plus ‖I−BA‖ times the error norm. Move this term left and divide by the
positive denominator 1−‖I−BA‖.
-/

theorem workshop120 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x y b : E) (hy : A y = b)
    (hq : ‖ContinuousLinearMap.id ℝ E - B.comp A‖ < 1) :
    ‖y-x‖ ≤ ‖B (b-A x)‖ / (1-‖ContinuousLinearMap.id ℝ E - B.comp A‖) := by
  let D := ContinuousLinearMap.id ℝ E - B.comp A
  have e : y-x = B (b-A x) + D (y-x) := by
    simp only [D, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub, hy]
    abel
  have m : ‖y-x‖ ≤ ‖B (b-A x)‖ + ‖D‖ * ‖y-x‖ := by
    calc
      _ = ‖B (b-A x) + D (y-x)‖ := congrArg norm e
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (D.le_opNorm _) _)
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  change ‖y-x‖ * (1-‖D‖) ≤ _
  linarith

/-!
Workshop. With residual bound 3/1000 and defect factor 1/4, measure the slack in the
inequality t ≤ r+qt. A negative value excludes t as the error. Write F(t) = 3/1000+t/4−t.

Example. In this model t = 1/250 gives F(t) = 3/1000+(1/250)/4−(1/250) = 0.
-/

theorem lab120Reading :
    (3/1000+(1/250)/4-(1/250) : ℝ) = 0 := by
  norm_num

/-!
Exercise. Evaluate the change F(−t)−F(t) for the real polynomial, even outside the physical
range.

Hint. Compare coefficients of odd powers.

Solution. From F(t) = 3/1000 − 3·t/4, only the linear term changes sign. Subtraction gives
3·t/2.
-/

theorem lab120Reversal (t : ℝ) :
    3/1000+(-t)/4-(-t) - (3/1000+t/4-t) = 3*t/2 := by
  ring

/-!
Exercise. How much does the reading change when the input increases by an arbitrary
increment h?

Hint. Subtract the original value after substitution.

Solution. The constant term cancels, leaving F(t+h)−F(t) = −3·h/4. This increment is
independent of the starting input.
-/

theorem lab120Increment (t h : ℝ) :
    3/1000+(t+h)/4-(t+h) - (3/1000+t/4-t) = -3*h/4 := by
  ring

/-!
Exercise. Recover a real input from any target reading y and prove uniqueness.

Hint. Separate the constant part of F, then divide by the slope.

Solution. The slope −3/4 is nonzero. Subtract 3/1000 and divide by −3/4. Thus t = (y −
(3/1000))/(−3/4). Reversing the operations verifies this input. Each operation was
invertible.
-/

theorem lab120Inverse (t y : ℝ) :
    3/1000+t/4-t = y ↔ t = (y-(3/1000))/(-3/4) := by
  constructor <;> intro he <;> linarith

/-!
[Proof index and verification](books/LinearAlgebra.pdf#page=634)
-/

end MathBooks.LinearAlgebra
end
