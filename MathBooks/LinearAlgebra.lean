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
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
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

Parts 1–4 form a first course. Parts 5–12 offer focused introductions. Each chapter has at
least four exercises. A workshop develops a related argument and adds two problems. A
practice lab explores the chapter’s model through three of its problems.

Try each exercise before opening its hint. In print, follow the link beside its number to
the solution and back. Scope notes give the hypotheses. Appendices A, B and C cover
analysis, probability and Lean. Long Lean proofs appear in Appendix D in print. Online,
open the proof beside its statement.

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

Quantifiers. For every real x there exists a real y with y>x, since y=x+1 works. Reversing
the order would demand a single y greater than every x. Taking x=y disproves that claim. For
induction on ℕ prove the initial case at zero and show that the result at n implies the
result at n+1. A failure would otherwise have a least index, neither zero nor a possible
successor.

Finite sums. The symbol Σ adds one term for each index in a finite set and returns zero for
the empty set. Distributivity lets us factor out a common scalar. Associativity and
commutativity permit any bijective reindexing. A double sum adds one term per ordered pair,
so reversing the order of the two finite sums leaves the total unchanged.

Completeness. Every nonempty set of reals bounded above has a least upper bound, its
supremum. This real number bounds the set and no smaller number does. In particular for each
ε>0 some element exceeds the supremum minus ε. Appendix A uses this fact to pass from bounds
to attained extrema.

Scalars. Chapter 1 states the field laws. The characteristic of a field is the least
positive number of copies of 1 that sum to zero, or zero when no such number exists. For a
prime p, identify integers differing by a multiple of p to obtain ℤ/pℤ. Addition and
multiplication respect the identification. A nonzero residue a has gcd(a,p)=1, so the
Euclidean algorithm yields ua+vp=1 and u represents an inverse. For p=2 the two residues are
0 and 1 with 1+1=0.

Polynomials. K\[t\] consists of finite formal sums of powers of t with coefficients in K.
Equality compares every coefficient, padding by zeros. Add matching coefficients and
multiply by distributing and adding exponents. Thus (1+t)(1−t)=1−t². The degree of a nonzero
polynomial is the highest exponent with nonzero coefficient. Over a finite field different
formal polynomials can give the same function. Over ℤ/2ℤ, t² and t agree at both inputs but
have different coefficients.

Notation. K is a field and V, W are vector spaces. A column in Kⁿ is an ordered list of n
scalars. An m by n matrix has m rows and n columns. Ax consists of the row sums of products
with x. The transpose Aᵀ exchanges indices, Aᴴ also conjugates. For a linear map T, ker T
denotes inputs sent to zero and im T denotes its image. Rank is the dimension of this image.

Notation. The span of S contains all finite linear combinations from S. Dimension counts
basis vectors in finite dimension. The trace tr A sums diagonal entries. The characteristic
polynomial is χ\_A(t)=det(tI−A). The adjugate adj A is the transpose of the cofactor matrix.
For Hermitian matrices of the same size, A ⪯ B means that B−A is positive semidefinite.
Our complex inner products are conjugate-linear in the first slot and linear in the
second. Thus ⟨iu,v⟩=−i⟨u,v⟩ and ⟨u,iv⟩=i⟨u,v⟩.

## Reading a Lean proof

The project uses Lean 4.36.0, Mathlib and Verso v4.36.0. In a scratch file, import Mathlib
supplies the full library. The book imports the individual modules it uses. A variable in
braces is inferred from context. Square brackets request a structure such as a field. In a
proof, rw substitutes equals, exact supplies a term of the goal type and ring checks
polynomial identities.

For example, the declaration scalarCancel in Theorem 1.1 quantifies over a field K. Its input ha rules out zero, so
multiplication by the inverse of a is legitimate. In each section the Lean signature records
the domain and the precise claim. The scope notes distinguish computations in coordinates
from conclusions about whole spaces.

### Appendix A · Analysis for finite-dimensional arguments

Distance. A metric d assigns a nonnegative distance to each pair. The distance is zero
exactly for equal points, is symmetric and satisfies d(x,z) ≤ d(x,y)+d(y,z). A norm is
positive away from zero, vanishes there, satisfies ‖cx‖=|c|‖x‖ and obeys the triangle
inequality. Taking d(x,y)=‖x−y‖ gives a metric. The reverse triangle inequality follows by
writing x=(x−y)+y and then interchanging x and y.

Limits. A sequence xₙ tends to x when for every ε>0 there is N such that n≥N implies
d(xₙ,x)<ε. A Cauchy sequence instead has d(xₙ,xₘ)<ε for all n,m≥N. In a complete space every
Cauchy sequence has a limit. For example, 1/(n+1) tends to zero since it suffices to take
N>1/ε. The space ℓ² consists of scalar sequences with finite sum of squared absolute values.
Its norm is the square root of that sum. Infinite sums here are limits of partial sums.

Continuity. For each ε>0, continuity of f at x asks for δ>0 such that d(x,y)<δ implies
d(f(x),f(y))<ε. This condition takes convergent sequences to sequences with the expected
limit. A bound ‖Tv‖≤C‖v‖ for linear T works with δ=ε/(1+C) for C≥0. Conversely continuity at
zero gives δ such that inputs of norm below δ have outputs of norm below one. Apply this to
δv/(2‖v‖) for v≠0 to get a bound with C=2/δ. In Euclidean coordinates, bounding the sum of
column lengths already gives a finite C.

Compactness. A set is closed if limits of convergent sequences in it remain in it, and
bounded if contained in a ball of finite radius. In a metric space compactness is equivalent
to every sequence having a subsequence converging in the set. In real Euclidean space this
is equivalent to being closed and bounded. To see the useful direction of Heine–Borel,
bisect a containing box in each coordinate and retain a box containing infinitely many
sequence terms. Repeat, choosing successively later terms. The diameters tend to zero and
completeness gives a limit, which lies in the closed set. In reverse, unboundedness gives a
sequence escaping every ball and failure of closure gives a sequence converging outside the
set.

Extrema. A continuous real function on a nonempty compact set has bounded values, since a
sequence of values growing without bound would have a convergent subsequence. Choose values
within 1/n of the supremum for positive n. Compactness supplies a convergent subsequence of
inputs. Its limit attains the supremum by continuity. Apply this to the negative function
for the minimum. The unit sphere in positive finite dimension is closed and bounded. On the
whole plane, a continuous function tending to infinity at infinity achieves a minimum by
restricting it to a sufficiently large closed disk.

Variation. The derivative at zero is the limit of (f(t)−f(0))/t as nonzero t tends to zero.
At an interior maximum the right quotients are nonpositive and the left ones nonnegative, so
a derivative must vanish. For real symmetric A expand (x+th)ᵀA(x+th) to obtain the linear
coefficient 2hᵀAx. For unit x and h perpendicular to x, the denominator ‖x+th‖²=1+t²‖h‖²
contributes no linear term. Thus a maximizing Rayleigh vector satisfies hᵀAx=0 in every
tangent direction, forcing Ax to lie on its line.

Exponential scale. Define exp(t) by the sum of tⁿ/n! over n≥0. Beyond 2|t| the absolute
terms decrease at least geometrically. Multiplying the absolutely convergent series and
using the binomial formula gives exp(s+t)=exp(s)exp(t). Hence exp(t) is a nonzero square,
its reciprocal is exp(−t), and it increases strictly since exp(h)>1 for h>0. The series
gives continuity at zero and the product law transports it to every point. It grows without
bound as t increases, so continuity gives every positive value. Its inverse log takes
products to sums. Scaling every exponential in a ratio by exp(−m) thus preserves that ratio.

### Appendix B · Finite probability

A finite experiment has outcomes ω in a nonempty finite set Ω, with weights p(ω)≥0 summing
to one. The probability of an event is the sum of its weights. A random variable X is a
function on Ω. Its mean E X is the sum of p(ω)X(ω). A matrix mean is computed entrywise.
Distributing this sum proves E(aX+bY)=a E X+b E Y without any independence assumption.

For a real X put μ=E X. The variance E((X−μ)²) equals E(X²)−μ² by expansion. Independence
means the probability of X=x and Y=y equals the product of their individual probabilities
for every pair of values. Summing xy against these probabilities gives E(XY)=E X E Y.
Consequently independent centered variables have zero cross term in the variance of a sum.
The converse fails. For X uniform on −1,0,1, X and X² have zero covariance by symmetry, yet
knowing X determines X².

A Rademacher variable takes values −1 and 1 with equal probability. Its mean is zero and its
square is always one. For independent such signs εᵢ, E(εᵢεⱼ) equals one when i=j and zero
otherwise. Expanding εᵀAε therefore leaves exactly the trace in expectation. One realization
can still have a large error. The diagonal contribution is fixed, while the two off-diagonal
entries of a symmetric two-by-two matrix contribute twice their common value times a random
sign.

Sampling with replacement repeats the same distribution independently, permitting duplicate
draws. A sample mean of m independent copies with variance v has variance v/m, since the
centered cross terms vanish. If every outcome i has selection probability pᵢ>0, returning
Bᵢ/pᵢ for the sampled i has mean ∑ᵢ Bᵢ by cancellation. Omitting a nonzero summand with zero
selection probability destroys that argument. Finite expectations alone give no guarantee of
a uniform bound over all test vectors.

### Appendix C · Notation and Lean tactics

Read the type before the proof. A colon separates a name from its type in Lean. An
underscore in a name is a literal character. A separate underscore is an argument Lean
infers from the surrounding type. Thus Matrix.adjugate\_fin\_two\_of followed by four
inferred arguments uses the same theorem name as a call with explicit arguments. A subscript
in the prose labels a coordinate.

Notation. K denotes a field and V a space. AddCommGroup V supplies commutative addition with
inverses. Module K V supplies scalar action. Fintype I supplies a finite enumeration for
sums. Finite I asserts finiteness without choosing one. DecidableEq I provides a test for
equality. Fin n counts from zero through n−1. NormedAddCommGroup supplies a norm compatible
with addition and distance. InnerProductSpace supplies a compatible pairing.

Notation. V →ₗ K W in a schematic reading denotes a K-linear map from V to W. Lean encloses
the scalar type in square brackets after the arrow. The analogous symbols ≃ₗ and →L denote a
linear equivalence and a continuous linear map. A superscript ˣ describes units in a
multiplicative structure. The symbol • is scalar multiplication and ⊗ₜ denotes a tensor of
elements. Kᵐ is represented by functions from Fin m to K.

Notation. Module.finrank counts dimension in finite dimension. For subspaces, ⊥ is the zero
subspace, ⊤ is the whole space, ⊓ is intersection, ⊔ is sum and ⧸ forms a quotient. The
superscript ᗮ marks orthogonal complement. LinearMap.ker and LinearMap.range are kernel and
image. The dual map pulls functionals backwards. An adjoint requires an inner product,
conjugate-linear in its first slot and linear in its second here.

Notation. Aᵀ transposes, Aᴴ conjugates and transposes, and A ∗ᵥ x means matrix action,
written with an ASCII asterisk before ᵥ in Lean. Matrix.rank is the maximal size of an
independent set of columns. Matrix.trace sums diagonal entries. Matrix.det is the
determinant and Matrix.charpoly is det(tI−A). For real symmetric matrices A ⪯ B means that
xᵀ(B−A)x≥0 for every x.

Reading a goal. exact supplies a proof of the required type. refine supplies a term with
open subgoals. obtain introduces consequences of a fact. rcases separates alternatives or
unpacks witnesses. funext reduces equality of functions to values. ext reduces equality to
components. congrArg applies a function to an equality. rw replaces equals and simp applies
a collection of oriented simplifications.

Choosing a calculation. ring normalizes commutative polynomial expressions. noncomm\_ring
preserves factor order. abel collects additive terms and module handles scalar actions.
field\_simp clears denominators with the needed nonzero conditions. linear\_combination
forms a specified weighted sum of equations. linarith combines linear inequalities.
nlinarith adds polynomial preprocessing. positivity proves sign conditions and norm\_num
computes explicit numerical expressions.

Discrete goals. omega handles linear arithmetic over natural numbers and integers. decide
evaluates a decidable proposition. fin\_cases splits an element of an explicitly finite type
into possible values. None of these tactics changes the hypotheses of the printed statement.
Check those hypotheses before applying the result to a model.

### Further reading by subject

Matrices and operators · Chapters 21–60. Roger A. Horn and Charles R. Johnson, Matrix
Analysis, second edition, Cambridge University Press, 2013. Rajendra Bhatia, Matrix
Analysis, Springer, 1997. Compare their treatments of eigenvalue inequalities, singular
values and unitarily invariant norms, including Ky Fan norms.

Computation · Chapters 56 and 61–70. Gene H. Golub and Charles F. Van Loan, Matrix
Computations, fourth edition, Johns Hopkins University Press, 2013. Lloyd N. Trefethen and
David Bau III, Numerical Linear Algebra, SIAM, 1997. For nonnormal matrices see Lloyd N.
Trefethen and Mark Embree, Spectra and Pseudospectra, Princeton University Press, 2005.

Accuracy and solvers · Chapters 61–69, 96, 113 and 119. Nicholas J. Higham, Accuracy and
Stability of Numerical Algorithms, second edition, SIAM, 2002. Yousef Saad, Iterative
Methods for Sparse Linear Systems, second edition, SIAM, 2003. William L. Briggs, Van Emden
Henson and Steve F. McCormick, A Multigrid Tutorial, second edition, SIAM, 2000.

Models · Chapters 72, 78 and 79. David A. Levin and Yuval Peres, Markov Chains and Mixing
Times, second edition, American Mathematical Society, 2017, with contributions by Elizabeth
L. Wilmer. Stephen Boyd and Lieven Vandenberghe, Convex Optimization, Cambridge University
Press, 2004. Michael A. Nielsen and Isaac L. Chuang, Quantum Computation and Quantum
Information, tenth anniversary edition, Cambridge University Press, 2010. The quantum
reference also covers Chapter 109.

Topology and tensors · Chapters 86 and 106–107. Herbert Edelsbrunner and John Harer,
Computational Topology, American Mathematical Society, 2010. Tamara G. Kolda and Brett W.
Bader, Tensor Decompositions and Applications, SIAM Review 51 (2009), 455–500. DOI
10.1137/07070111X.

Probability · Chapters 101–104. Greg W. Anderson, Alice Guionnet and Ofer Zeitouni, An
Introduction to Random Matrices, Cambridge University Press, 2010. Roman Vershynin,
High-Dimensional Probability, Cambridge University Press, 2018. Sanjoy Dasgupta and Anupam
Gupta, An elementary proof of a theorem of Johnson and Lindenstrauss, Random Structures and
Algorithms 22 (2003), 60–65. DOI 10.1002/rsa.10073.
-/

/-!
## 1. Scalars and proof

[Read chapter 1](books/LinearAlgebra.pdf#page=20)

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

Build ℤ/5ℤ by identifying integers whose difference is a multiple of five. Every class has a
unique representative among 0,1,2,3,4. Add and multiply representatives and take the
remainder. For instance 3·2=6 represents 1, so division by 3 here means multiplication by 2.

Example 1.1. Suppose 3x=3y over the reals. Divide both sides by the nonzero scalar 3 to
obtain x=y. With multiplier zero the equation would hold for every pair, including x=1 and
y=2.
-/

theorem f01Real (x y : ℝ) (h : 3*x = 3*y) : x = y := by
  linarith

/-!
Theorem 1.1. In a field, ax = ay and a ≠ 0 imply x = y.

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
### Problems
-/

/-!
Exercise 1.1. Solve 3x = 1 in the field of five elements.

Hint. List the multiples of 3 until a remainder is 1.

Solution. Since 3·2 = 6 ≡ 1 modulo 5, multiply by 2 to get x = 2. Cancellation gives
uniqueness.
-/

theorem f01Residue (x : Fin 5) : 3 * x = 1 ↔ x = 2 := by
  revert x
  decide

/-!
Exercise 1.2. Can zero distinguish 1 from 0 by multiplication in a field?

Hint. Evaluate both products.

Solution. Both products are zero by distributivity, although 1 ≠ 0. Dropping the nonzero
hypothesis makes cancellation false.
-/

theorem f01Failure {F : Type} [Field F] :
    (0 : F) * 1 = 0 * 0 ∧ (1 : F) ≠ 0 := by
  simp

/-!
Exercise 1.3. Prove that a scalar cannot have two distinct multiplicative inverses.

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
Exercise 1.4. Show that distinct inputs remain distinct under multiplication by a nonzero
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

Definition. In the complex field every z has a unique expression a+bi with real a,b and i² =
−1. Its conjugate is a−bi.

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
Lemma 1.1. Show that the multiplicative inverse of i in the complex field is −i.

Proof. The product i(−i) equals −i², hence 1. Commutativity gives the same product in the
other order. This exhibits −i as the inverse.
-/

theorem imaginaryInverse : Complex.I⁻¹ = -Complex.I := by
  exact Complex.inv_I

/-!
Theorem 1.2. For real a,b, multiplying a+bi by a−bi gives the real number a²+b².

Proof. Use the difference of two squares to rewrite the product as a²−b²i². Insert i² = −1.
This turns the subtraction into addition and leaves no imaginary term.

For a+bi ≠ 0, at least one of a² and b² is positive. We can therefore divide by a+bi by
multiplying by (a−bi)/(a²+b²). For example, the inverse of 2+3i is (2−3i)/13. Multiplying
back gives 13/13=1.
-/

theorem conjugateScalarProduct (a b : ℝ) :
    (a+b*Complex.I)*(a-b*Complex.I) = (a:ℂ)^2+(b:ℂ)^2 := by
  rw [← sq_sub_sq, mul_pow, Complex.I_sq]
  ring

/-!
Example 1.2. Multiply 2+3i by 4−i, expressing the answer in real and imaginary parts.

Calculation. Expanding yields 8−2i+12i−3i². Replace the last term by 3. Combining the
remaining contributions gives 11 for the real part and 10 for the imaginary part.
-/

theorem complexPairCalculation :
    (2+3*Complex.I)*(4-Complex.I) = 11+10*Complex.I := by
  linear_combination -3 * Complex.I_sq

/-!
Exercise 1.5. Prove that four successive multiplications by i return every complex number z
to its starting value.

Hint. First compute i² and square again.

Solution. Each pair of multiplications contributes i² = −1. Combining two such pairs gives
(−1)(−1) = 1. Multiplication by this scalar fixes every z, including zero.
-/

theorem fourTurns (z : ℂ) : Complex.I^4 * z = z := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Complex.I_sq]
  ring

/-!
Exercise 1.6. Solve iz = w for z over the complex numbers and verify the equivalence in both
directions.

Hint. For the equation in z, multiply both sides by the inverse of i.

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
Scope. Cancellation needs a nonzero multiplier. In a field that condition supplies a
multiplicative inverse.
-/

/-!
## 2. Vectors and combinations

[Read chapter 2](books/LinearAlgebra.pdf#page=23)

Prerequisites. 1 · Scalars and proof.

Start with a field K. An ordered n-tuple assigns one scalar to each of n positions. Add
tuples and scale them entry by entry. More generally, a vector space over K has an addition that is associative and
commutative, has a zero vector and gives each vector an additive inverse. This structure
is called an abelian group. Scalars act on the vectors according to the laws 1v = v,
(ab)v = a(bv), a(u+v) = au+av and (a+b)v = av+bv. These rules hold pointwise for functions from any set to K, including
tuples. A linear combination is a finite sum of scalar multiples. In ℝ² the opposite corner
of the parallelogram on u,v is u+v because the paths u then v and v then u agree.

The binary field is ℤ/2ℤ from Chapter 0. In particular 1+1=0. Distinguish the scalar zero
from the zero vector. Multiplying any vector by the former produces the latter. For
polynomials, adding the same polynomial to both sides of an equation preserves equality
coefficient by coefficient.

Example 2.1. For v = (1,−2), adding 3v and −v gives (2,−4) = 2v. In the first coordinate add
3 and −1. In the second add −6 and 2. The two sums are exactly twice the entries of v. See
Figure 2.
-/

theorem f02Twice (v : ℝ × ℝ) : (3 : ℝ) • v + -v = (2 : ℝ) • v := by
  module

theorem f02Point : (2 : ℝ) • ((1, -2) : ℝ × ℝ) = (2, -4) := by
  ext <;> norm_num

/-!
Theorem 2.1. For any vector v over K, av + bv = (a + b)v.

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
### Problems
-/

/-!
Exercise 2.1. Express (7,1) using u = (1,1) and v = (1,−1).

Hint. If the weights are a,b then a+b=7 and a−b=1. Add the equations first.

Solution. The two coordinates require a + b = 7 and a − b = 1. Adding gives a = 4, then b =
3.
-/

theorem f02Weights (a b : ℝ) :
    (a + b = 7 ∧ a - b = 1) ↔ (a = 4 ∧ b = 3) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise 2.2. In the binary plane, add (1,1) and (1,0).

Hint. Reduce each sum modulo 2.

Solution. First coordinates sum to 0 and second coordinates to 1. The result is (0,1).
-/

theorem f02Binary :
    ((1, 1) : Fin 2 × Fin 2) + (1, 0) = (0, 1) := by
  decide

/-!
Exercise 2.3. Find the value of af + bg at a point t for real-valued functions.

Hint. Apply the pointwise definitions in order.

Solution. First scale the value f(t) by a and the value g(t) by b. Adding the resulting
numbers gives af(t)+bg(t).
-/

theorem f02Value {X : Type} (f g : X → ℝ) (a b : ℝ) (t : X) :
    (a • f + b • g) t = a * f t + b * g t := by
  rfl

/-!
Exercise 2.4. Show that the displacement from u−v to u+v is independent of u.

Hint. Subtract the starting position.

Solution. The difference (u+v)−(u−v) equals u+v−u+v. Commuting terms and cancelling u gives
v+v.
-/

theorem f02Displacement {E : Type} [AddCommGroup E] (u v : E) :
    (u + v) - (u - v) = v + v := by
  abel

/-!
Exercise 2.5. Suppose u, v and w belong to a vector space over an arbitrary field. If
u+w=v+w, must u and v agree, even over a field with two elements?

Hint. Which group operation undoes translation by w?

Solution. Add −w on the right. Associativity turns the two expressions into u+(w−w) and
v+(w−w), hence into u and v. In characteristic two the additive inverse of w happens to be w
itself. The same proof applies.
-/

theorem cancelTranslation {V : Type} [AddCommGroup V] (u v w : V)
    (h : u+w = v+w) : u = v := by
  exact add_right_cancel h

/-!
### Workshop 2 · Coordinates as functions

A column vector can be long, yet verifying an identity between two columns requires only one
calculation with an arbitrary coordinate.

Definition. For a finite index set I, write Kᴵ for the functions from I to K. Equality means
agreement at every index. Addition and scalar multiplication are performed separately at
each coordinate.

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
Lemma 2.1. For tuples x,y indexed by I with entries of any common type, equality holds
exactly when x(j) = y(j) at every j.

Proof. Equal functions have the same value at any chosen input. Conversely, if all values
match, their assignments agree everywhere on the shared index set. Function extensionality
then gives equality.
-/

theorem tupleIdentity {I A : Type} (x y : I → A) : x = y ↔ ∀ j, x j = y j := by
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-!
Theorem 2.2. For scalars a,b and tuples x,y, the jth entry of ax + by is ax(j) + by(j).

Proof. By pointwise addition the required entry is the sum of the jth entries of ax and by.
Pointwise scaling gives a times x(j) and b times y(j) respectively.

First form the two scaled tuples. At coordinate j the results are a times the old jth entry
and b times its counterpart. Adding now accesses only those two entries. There is no
interaction between different indices.
-/

theorem combinationEntry {I : Type} (a b : K) (x y : I → K) (j : I) :
    (a • x + b • y) j = a*x j + b*y j := by
  rfl

/-!
Example 2.2. Compute 3(2,−1) − 2(1,4) in the real coordinate plane.

Calculation. The scaled pairs are (6,−3) and (2,8). Subtracting component by component gives
6−2 = 4 and −3−8 = −11, so the resulting pair is (4,−11).
-/

theorem scaledCoordinatePair :
    (3:ℝ) • ((2,-1) : ℝ × ℝ) - (2:ℝ) • ((1,4) : ℝ × ℝ) =
    (4,-11) := by
  ext <;> norm_num

/-!
Exercise 2.6. Can a real scalar times (1,0) equal (5,1)? Prove your answer.

Hint. Compare the second entries.

Solution. All multiples of the proposed vector have second coordinate zero. The requested
target has second coordinate one. Equality would therefore force the contradiction 0 = 1.
-/

theorem impossibleScale : ¬∃ t : ℝ, t • ((1,0) : ℝ × ℝ) = (5,1) := by
  rintro ⟨t,h⟩
  have e := congrArg Prod.snd h
  norm_num at e

/-!
Exercise 2.7. Determine all real a,b satisfying (a+b,a−b) = (9,3).

Hint. Add the two coordinate equations before subtracting them.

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

Definition. Translation by v sends x to x+v. Subtraction is addition of the inverse, so
translation by −v undoes this operation.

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
Lemma 2.2. For vectors u,x,y, prove that u+x = u+y forces x = y.

Proof. Add −u on the left of both sides. Associativity groups each inverse with u. The two
copies of −u+u become zero, which disappears under addition.
-/

theorem vectorCancelLeft (u x y : V) (h : u+x = u+y) : x = y := by
  exact add_left_cancel h

/-!
Theorem 2.3. For vectors u,v,x, the equation u+x = v holds exactly when x = v−u.

Proof. Subtract u from both sides of u+x = v. Commutativity and associativity cancel the
added vector on the left, leaving x = v−u. Adding u back recovers the original equality.

For polynomials the same rule works coefficient by coefficient. For instance, if
(1+t)+p(t)=3+t², then p(t)=2−t+t². The missing linear term on the right has coefficient
zero, so the coefficient of t in p must be −1.
-/

theorem translationEquation (u v x : V) : u+x = v ↔ x = v-u := by
  rw [add_comm u x, eq_sub_iff_add_eq]

/-!
Example 2.3. Solve (2,−3) + x = (7,1) in the real coordinate plane.

Calculation. Subtract (2,−3) from (7,1). The first coordinate becomes 7−2 = 5 and the second
becomes 1−(−3) = 4. Thus x = (5,4) is the unique solution.
-/

theorem pairTranslation (x : ℝ × ℝ) : (2,-3)+x = (7,1) ↔ x = (5,4) := by
  rw [translationEquation]
  norm_num

/-!
Exercise 2.8. Which vectors x satisfy x+x = x? Show that the answer is precisely the zero
vector.

Hint. Subtract x.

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
Exercise 2.9. Verify that the displacements v−u and w−v add to w−u for any three vectors.

Hint. Replace each difference by a sum and its inverse.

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
field law for inverses answers this question.

Definition. Scalar multiplication satisfies 1v = v, (ab)v = a(bv), (a+b)v = av+bv and a(u+v)
= au+av. Together with the additive laws these are the vector space axioms.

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
Lemma 2.3. Multiplying any vector by the scalar zero gives the zero vector.

Proof. Let w = 0v. Distributing (0+0)v shows w = w+w. The additive cancellation result for
an idempotent vector gives w = 0.
-/

theorem zeroScalarActs (v : V) : (0:K) • v = 0 := by
  exact zero_smul K v

/-!
Theorem 2.4. For a scalar a in K and v in V, av = 0 iff a = 0 or v = 0.

Proof. Assume av = 0. If a is nonzero, act by its inverse. The left side becomes 1v = v, and
the right side remains zero by distributivity. Conversely either zero factor gives zero.

There are two cases before any division. If a vanishes, there is nothing to recover.
Otherwise its field inverse acts on both sides of the equation. This separates scalar
arithmetic from the structure of the underlying vectors.
-/

theorem zeroScalarCriterion (a : K) (v : V) : a • v = 0 ↔ a = 0 ∨ v = 0 := by
  exact smul_eq_zero

/-!
Example 2.4. Simplify (a+b)v − av for arbitrary scalars a,b and a vector v.

Calculation. Distributivity over scalar addition expands the first term as av+bv.
Subtracting av cancels its contribution, leaving bv regardless of the dimension of V.
-/

theorem collectRepeatedVector (a b : K) (v : V) :
    (a+b) • v - a • v = b • v := by
  rw [add_smul, add_sub_cancel_left]

/-!
Exercise 2.10. Suppose v is nonzero and av = bv. Prove a = b.

Hint. Put the two coefficients on one side.

Solution. Move all terms to one side and factor out v to obtain (a−b)v = 0. Since the vector
is nonzero, the scalar factor must vanish. Therefore a = b.
-/

theorem coefficientCancel (a b : K) (v : V) (hv : v ≠ 0) (h : a • v = b • v) :
    a = b := by
  exact smul_left_injective K hv h

/-!
Exercise 2.11. Suppose a is a nonzero scalar and au = av. Prove u = v.

Hint. Factor a out of the vector difference.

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
Scope. The scalars share a single vector. No independence hypothesis enters this
distributive law.
-/

/-!
## 3. Lines, planes and affine coordinates

[Read chapter 3](books/LinearAlgebra.pdf#page=29)

Prerequisites. 2 · Vectors and combinations.

With tuple arithmetic available, distinguish positions from displacements. The difference of
two points is a vector, and adding a vector to a point moves it. The line through distinct
points x,y consists of x+t(y−x) for scalar t. Its barycentric weights 1−t and t interpolate
between the endpoints for real 0 ≤ t ≤ 1 and extrapolate outside that interval. More
generally, weights summing to 1 define an affine combination of points. An implicit plane in
three-space is ax+by+cz=d with at least one coefficient nonzero. Substituting a line into
this equation gives a single scalar equation.

Definition. An affine combination is a finite sum of vectors with scalar weights whose sum
is one. Adding the same translation to all inputs adds it exactly once to the output.

Example 3.1. The midpoint of (0,2) and (4,0) is (2,1). Shifting both by (1,1) moves it to
(3,2). Average the two x coordinates and the two y coordinates separately. A common shift is
added twice in the numerator and divided by two. See Figure 3.
-/

theorem f03Shift :
    (((0+4)/2, (2+0)/2) : ℝ × ℝ) = (2,1) ∧
    (((0+1+(4+1))/2, (2+1+(0+1))/2) : ℝ × ℝ) = (3,2) := by
  norm_num

/-!
Theorem 3.1. Translating both endpoints by z translates (1−t)x + ty by z.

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
### Problems
-/

/-!
Exercise 3.1. Where does (1,2,0) + t(2,−1,3) meet x + y + z = 7?

Hint. Compute the sum of the three coordinates as a function of t.

Solution. The coordinate sum is 3 + 4t, so t = 1. Substitution gives (3,1,3).
-/

theorem f03Meet (t : ℝ) :
    (1 + 2*t) + (2 - t) + 3*t = 7 ↔ t = 1 := by
  constructor <;> intro h <;> linarith

theorem f03Point :
    ((1 + 2*1, 2 - 1, 3*1) : ℝ × ℝ × ℝ) = (3, 1, 3) := by
  norm_num

/-!
Exercise 3.2. Find the midpoint of (0,2) and (4,0).

Hint. Use equal weights with total 1.

Solution. Both weights equal 1/2. Averaging the first coordinates gives 2 and averaging the
second gives 1.
-/

theorem f03Midpoint :
    (((0 + 4) / 2, (2 + 0) / 2) : ℝ × ℝ) = (2, 1) := by
  norm_num

/-!
Exercise 3.3. Which point of (1+t,2−t,t) lies in the plane x+y=4?

Hint. Add the first two coordinates.

Solution. Their sum is always 3, so there is no intersection.
-/

theorem f03Parallel (t : ℝ) : (1 + t) + (2 - t) ≠ 4 := by
  linarith

/-!
Exercise 3.4. If a weighted sum of two real points respects every translation, what must a+b
be?

Hint. Translate two origins by one unit.

Solution. Use x=y=0 and z=1. The left side becomes a+b and the right side is 1. This proves
necessity even if negative weights are allowed.
-/

theorem f03Necessary (a b : ℝ)
    (h : ∀ x y z : ℝ, a*(x+z)+b*(y+z) = a*x+b*y+z) :
    a + b = 1 := by
  simpa using h 0 0 1

/-!
Scope. The weights sum to one even when the parameter lies outside the real unit interval.
-/

/-!
## 4. Elimination as an equivalence

[Read chapter 4](books/LinearAlgebra.pdf#page=31)

Prerequisites. 1 · Scalars and proof • 3 · Lines, planes and affine coordinates.

A matrix is a rectangular array of scalars. Each row of an augmented matrix \[A | b\] lists
the coefficients of one linear equation followed by its right side. For a proposed input,
subtract the right side from the left to form a residual. A solution makes all residuals
vanish. Swapping equations merely reorders the tests. Scaling an entire equation by a
nonzero scalar is reversed by scaling by its inverse. Adding c times one row to another is
reversed by adding −c times the unchanged row. Forward elimination clears entries below
successive leading coefficients, leaving equations to solve from the bottom upward.

The vertical bar in an augmented row separates coefficients from the right side. Watch
both sides of that bar as the two lines in Figure 4 are replaced by a simpler pair.
If the prospective pivot is zero, look below it. Swap in a later row with a nonzero entry
in the same column. If none exists, move one column to the right instead.

Example 4.1. In x + y = 3 and 2x + 3y = 7, subtract twice the first row. Then y = 1 and x =
2. The new second equation has coefficients 2−2=0 and 3−2=1. Its right side is 7−6=1.
Substitution back into the original two equations checks the pair. See Figure 4.
-/

theorem f04Intersection (x y : ℝ) :
    (x+y = 3 ∧ 2*x+3*y = 7) ↔ (x = 2 ∧ y = 1) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Theorem 4.1. For residuals r and s over a field K, the conditions r=0 and s=0 are
equivalent to r=0 and s+cr=0, for every c in K.

Proof. Fix the proposed input. If both residuals vanish, then s+cr vanishes. Conversely,
if r=0 and s+cr=0, subtract cr to recover s=0. All the other rows retain their residuals.

Now follow a sequence of operations. Each swap reorders the tests. Each nonzero scaling
can be undone by division. Theorem 4.1 treats an addition. Composing the equivalences
preserves the solution set at every step. Changing the coefficients alone would break
the argument because the changed row would no longer have residual s+cr.
-/

section
variable {K : Type} [Field K]

theorem rowReplace (r s c : K) : (r = 0 ∧ s = 0) ↔ (r = 0 ∧ s+c*r = 0) := by
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by simpa [h] using k⟩

end

/-!
Theorem 4.2. For real parameters a,b,c the system x+y=a and x+by=c has a unique solution
if b≠1. If b=1 it is consistent exactly when c=a, in which case every y is allowed.

Proof. Keep the first row and subtract it from the second. The new equation is
(b−1)y=c−a. A nonzero pivot fixes y and hence x. A zero pivot tests only the constants.
In either case add the first row back to recover the original system, so no solutions
were lost.
-/

theorem pivotDichotomy (a b c x y : ℝ) :
    (x+y=a ∧ x+b*y=c) ↔
      x=a-y ∧ (if b=1 then c=a else y=(c-a)/(b-1)) := by
  by_cases h : b=1
  · rw [ite_eq_left h, h]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  · rw [ite_eq_right h, eq_div_iff (sub_ne_zero.mpr h)]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

/-!
Example 4.2. Solve the real system with augmented rows (1,1,1 | 6), (2,3,1 | 11), (1,2,3 |
14).

Calculation. Subtract twice row one from row two and once row one from row three. The new
rows are (0,1,−1 | −1) and (0,1,2 | 8). Their difference gives 3z=9. Back substitution
gives z=3, y=2 and x=1. The original totals are 6, 11 and 14. Checking these totals proves
existence. Reversibility proves that the list of solutions is complete.
-/

theorem threeRowEquivalence (x y z : ℝ) :
    (x+y+z = 6 ∧ 2*x+3*y+z = 11 ∧ x+2*y+3*z = 14) ↔
    (x = 1 ∧ y = 2 ∧ z = 3) := by
  constructor
  · rintro ⟨h, k, l⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-!
### Problems
-/

/-!
Exercise 4.1. Solve 2x − y = 4 and 6x + y = 12 by one row replacement.

Hint. The coefficients of y are opposites. Which single row addition will remove y?

Solution. Replace the second equation by the sum. This gives 8x=16, hence x=2. The first
equation then gives 4−y=4 and y=0. The pair (2,0) satisfies both original equations.
Alternatively, subtracting three times row one from row two gives 4y=0 and then x=2.
-/

theorem f04Solve (x y : ℝ) :
    (2*x-y = 4 ∧ 6*x+y = 12) ↔ (x = 2 ∧ y = 0) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise 4.2. Reverse a row replacement s ↦ s+cr while retaining r.

Hint. Apply the negative multiplier.

Solution. Adding (−c)r gives s+cr−cr=s.
-/

theorem f04Reverse {F : Type} [Field F] (s c r : F) :
    (s + c*r) + (-c)*r = s := by
  ring

/-!
Exercise 4.3. Show that multiplying a residual by a nonzero scalar preserves its zero set.

Hint. Use the zero-product property.

Solution. A field product vanishes only when one factor does. Since the multiplier cannot
vanish, the residual must. The converse follows by multiplication by zero.
-/

theorem f04Scale {F : Type} [Field F] (c r : F) (hc : c ≠ 0) :
    c * r = 0 ↔ r = 0 := by
  simp [mul_eq_zero, hc]

/-!
Exercise 4.4. Replace the second equation of x+y=3, 2x+3y=7 to isolate y. Prove equivalence.

Hint. Subtract twice the entire first equation.

Solution. The new right side is 7−2·3=1. Subtraction gives y=1. Conversely adding twice
x+y=3 to y=1 restores 2x+3y=7.
-/

theorem f04Replace (x y : ℝ) :
    (x + y = 3 ∧ 2*x + 3*y = 7) ↔ (x + y = 3 ∧ y = 1) := by
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

/-!
Scope. Both directions concern the vanishing of two residuals, including the right-hand
sides.
-/

/-!
## 5. Pivots and free parameters

[Read chapter 5](books/LinearAlgebra.pdf#page=34)

Prerequisites. 4 · Elimination as an equivalence.

Row operations put a matrix in echelon form when zero rows are last and the first nonzero
entry, or pivot, of each successive nonzero row lies farther right. Reduced echelon form
(RREF) requires each pivot to be 1 and alone in its column. Earlier pivot columns remain
fixed because the new row vanishes there. Each step uses a new column, so the procedure
terminates. Nonpivot coefficient columns correspond to free variables.

Step 1. Start at the left. Among the rows still unused, find the first column with a
nonzero entry. If none remains, stop.

Step 2. Bring a row with such an entry to the top of the unused rows. Divide the entire
row, including its right side, by that entry.

Step 3. Subtract multiples of this row from every other row to clear the pivot column.
Mark the row used and return to Step 1, looking only to the right of that pivot.

For a consistent system, assign one parameter to each free column. A pivot in the
augmented column instead produces a row saying 0=1. Check for this obstruction before
counting the free parameters.

Example 5.1. For x + 2y = 5, put y = t. The solutions are (5−2t,t), a whole line over the
reals. Subtract twice the second coordinate to determine x. Conversely, adding 2t to 5−2t
always recovers 5. See Figure 5.
-/

theorem f05Line (x y : ℝ) : x + 2*y = 5 ↔ x = 5 - 2*y := by
  rw [eq_sub_iff_add_eq]

/-!
Theorem 5.1. Over K, x + ay = b iff x = b − ay.

Proof. Subtract ay from both sides to obtain x=b−ay. Adding ay back recovers the original
equation. These operations are inverses in the additive group of K.
-/

section
variable {K : Type} [Field K]

theorem freeVariable (x a y b : K) : x + a*y = b ↔ x = b - a*y := by
  exact eq_sub_iff_add_eq.symm

end

/-!
Notation. Omit zero rows. The type Fin m → Fin n → F describes m rows of n entries indexed
from zero. The function p records the pivot of each row. The condition red says pivot
columns are unit columns. The condition lead requires zeros before the pivot.

Lemma 5.1. Every combination x of reduced rows Aᵢ is reconstructed as the sum of x(p(i))Aᵢ.

Proof. Inspect a pivot column p(i) in a representation of x. The ith row contributes its
coefficient and all other rows contribute zero. Thus every weight is forced. Equivalently
the formula holds for each generating row and is preserved by sums and scaling.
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

/-!
Lemma 5.2. The first nonzero coordinate k of a vector in the reduced row space must be a
pivot.

Proof. Suppose k is not a pivot. In Lemma 5.1 the weight of each row with pivot p(i)<k is
x(p(i))=0. Each row with pivot p(i)>k has zero entry at k. Thus every summand vanishes at
k, contradicting x(k)≠0.
-/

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

/-!
Theorem 5.2. If two reduced matrices have the same row space, each nonzero row of the
first occurs in the second.

Proof. Every pivot of the first matrix is the first nonzero position of a row in the common
space. By Lemma 5.2 it is also a pivot of the second. Reversing the roles gives equality of
the pivot sets. Each row has value one at its own pivot and zero at all others. Lemma 5.1
applied to the second matrix reconstructs that row as the single row with the matching
pivot. Distinct rows cannot share a pivot, since the pivot column would need both 1 and 0
in the same position. Sorting by pivot therefore fixes the list.

Reading note. The Lean conclusion takes one row i of A and finds it in B. Apply the same
result with the matrices exchanged to get equality of the row sets. The argument about
sorting explains how the ordered version follows. The code needs no ordering of the rows
themselves.
-/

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
Theorem 5.3. Over a field, two families of reduced rows with the same span have exactly
the same set of rows, even if the rows are presented in different orders.

Proof. Take a row from the first family. The pivot argument of Theorem 5.2 identifies a
row of the second family equal to it. Now take a row of the second family and apply that
argument with the roles reversed. These two inclusions prove equality. Sorting by leading
position recovers the usual printed form. Zero rows are omitted throughout.
-/

theorem reducedRowSets {F : Type} [Field F] {m n r : ℕ}
    (A : Fin m → Fin n → F) (B : Fin r → Fin n → F)
    (p : Fin m → Fin n) (q : Fin r → Fin n)
    (ha : ∀ i j, A i (p j) = if i = j then 1 else 0)
    (hb : ∀ i j, B i (q j) = if i = j then 1 else 0)
    (la : ∀ i j, j < p i → A i j = 0)
    (lb : ∀ i j, j < q i → B i j = 0)
    (hs : Submodule.span F (Set.range A) = Submodule.span F (Set.range B)) :
    Set.range A = Set.range B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact f05ReducedRows A B p q ha hb la lb hs i
  · rintro _ ⟨j,rfl⟩
    exact f05ReducedRows B A q p hb ha lb la hs.symm j

/-!
Theorem 5.4. If both pivot lists are strictly increasing, there is an order-preserving
bijection between the nonzero row indices that matches both the rows and their pivots.

Proof. Given a row of A, use Theorem 5.2 to find an equal row in B. Their first nonzero
positions coincide. Otherwise one row would be zero at the other row’s pivot, where
equality requires a one. Strict increase makes this match unique, and ordering the pivots
orders the matched rows. Applying Theorem 5.2 with A and B interchanged shows that every
row of B occurs. Thus the match is onto. It works even when both lists are empty.

Reading note. The two matrices may start with different numbers of rows. The order
isomorphism compares their lists after zero rows are removed. For matrices of the same
original shape, the unmatched trailing positions must all be zero in both arrays.
Elementary row operations preserve the row space because each new row is a combination of
the old rows and the inverse operation gives the reverse inclusion. Thus any two
reductions of the same matrix produce the same RREF.
-/

theorem f05ReducedOrdered {F : Type} [Field F] {m n r : ℕ}
    (A : Fin m → Fin n → F) (B : Fin r → Fin n → F)
    (p : Fin m → Fin n) (q : Fin r → Fin n)
    (ha : ∀ i j, A i (p j) = if i = j then 1 else 0)
    (hb : ∀ i j, B i (q j) = if i = j then 1 else 0)
    (la : ∀ i j, j < p i → A i j = 0)
    (lb : ∀ i j, j < q i → B i j = 0)
    (hs : Submodule.span F (Set.range A) = Submodule.span F (Set.range B))
    (hp : StrictMono p) (hq : StrictMono q) :
    ∃ e : Fin m ≃o Fin r, ∀ i, A i = B (e i) ∧ p i = q (e i) := by
  have rows (i : Fin m) : ∃ j, B j = A i :=
    f05ReducedRows A B p q ha hb la lb hs i
  choose f hf using rows
  have pivot (i : Fin m) : p i = q (f i) := by
    rcases lt_trichotomy (p i) (q (f i)) with l | e | g
    · have h := lb (f i) _ l
      rw [hf, ha] at h
      simp at h
    · exact e
    · have h := la i _ g
      rw [← hf i, hb] at h
      simp at h
  have mono : StrictMono f := by
    intro i j h
    exact hq.lt_iff_lt.mp (by rw [← pivot, ← pivot]; exact hp h)
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := f05ReducedRows B A q p hb ha lb la hs.symm j
    refine ⟨i, ?_⟩
    by_contra h
    have e := congrFun ((hf i).trans hi) (q j)
    simp [hb, h] at e
  exact ⟨mono.orderIsoOfSurjective f onto, fun i => ⟨(hf i).symm, pivot i⟩⟩

/-!
Example 5.2. The reduced rows (1,0,2 | 3) and (0,1,−1 | 4) have pivots in columns 1 and 2.
Describe every solution. What changes if we append (0,0,0 | 1)?

Calculation. Read column 3 as the free coordinate z=t. Solving the two rows gives x=3−2t
and y=4+t. Every t gives a solution by substitution, and the third coordinate recovers the
parameter uniquely. The extra row rules out all values of t without changing either
coefficient pivot.
-/

theorem reducedFamily (x y z : ℝ) :
    ((x+2*z = 3 ∧ y-z = 4) ↔ ∃ t : ℝ, x = 3-2*t ∧ y = 4+t ∧ z = t) ∧
    ¬ (x+2*z = 3 ∧ y-z = 4 ∧ (0 : ℝ) = 1) := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rintro ⟨h,k⟩
    exact ⟨z, by linarith, by linarith, rfl⟩
  · rintro ⟨t,rfl,rfl,rfl⟩
    constructor <;> ring

/-!
### Problems
-/

/-!
Exercise 5.1. Replace the contradictory row of Example 5.2 by x+y+z=c.
For which real c does the system still have solutions?

Hint. Add the first two rows, including their right sides. Compare the sum with the new row.

Solution. The two rows add to x+y+z=7, so any solution forces c=7. Conversely, when
c=7 the third equation is redundant. Every triple (3−2t,4+t,t) remains a solution.
The choice t=0 gives a witness. Any other c makes the system inconsistent.
-/

theorem f05Family (x y z c : ℝ) :
    (x+2*z=3 ∧ y-z=4 ∧ x+y+z=c) ↔ (c=7 ∧ x=3-2*z ∧ y=4+z) := by
  constructor <;> rintro ⟨h,k,l⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem f05Compatibility (c : ℝ) :
    (∃ x y z : ℝ, x+2*z=3 ∧ y-z=4 ∧ x+y+z=c) ↔ c=7 := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ((f05Family x y z c).mp h).1
  · rintro rfl
    exact ⟨3,4,0,by norm_num⟩

/-!
Exercise 5.2. When does the zero row 0x+0y=c hold?

Hint. Evaluate its left side.

Solution. It holds exactly when c=0. In that case it holds for every x and y.
-/

theorem f05Zero {F : Type} [Field F] (x y c : F) :
    0*x + 0*y = c ↔ c = 0 := by
  simp [eq_comm]

/-!
Exercise 5.3. Parameterize x+y+z=1 with two free coordinates and prove that every solution
occurs.

Hint. Choose y and z themselves as parameters.

Solution. Every solution satisfies x=1−y−z. Conversely any such x gives x+y+z=1 by
cancellation. The last two coordinates recover the parameters.
-/

theorem f05Plane {F : Type} [Field F] (x y z : F) :
    x + y + z = 1 ↔ x = 1 - y - z := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm x z y]

/-!
Exercise 5.4. Rows (1,0,a),(0,1,b) and (1,0,c),(0,1,d) satisfy the following inclusion.
Every combination of the first pair is a combination of the second. In particular this holds
for equal row spaces. Why must a=c and b=d?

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
Scope. A nonpivot unknown is free once consistency has been checked. Theorem 5.2 compares
rows without ordering them. Theorem 5.3 identifies the row sets. Theorem 5.4 adds the
order hypotheses. The zero rows are omitted throughout the comparison.
-/

/-!
## 6. Matrices as actions

[Read chapter 6](books/LinearAlgebra.pdf#page=39)

Prerequisites. 2 · Vectors and combinations • 5 · Pivots and free parameters.

Write Aᵢⱼ for the entry in row i and column j of an m by n matrix. It takes an n-component
column x to an m-component column Ax. Row i is the linear functional x ↦ Σⱼ Aᵢⱼ xⱼ, a
scalar-valued rule respecting sums and scalar multiples by distributivity. Inserting the
column eⱼ with a single 1 at j selects column j of A. The identity matrix I has columns eⱼ
and fixes every input. Composition reads from right to left. The swap has rows (0,1),(1,0)
and doubling the first coordinate uses rows (2,0),(0,1).

Two matrices agree exactly when all their corresponding entries agree. Addition adds
corresponding entries and scalar multiplication scales each one. An m by n matrix accepts n
inputs and produces m outputs. Check intermediate dimensions before multiplying. For rows
(2,1) and (−1,3) the input (4,2) gives (2·4+2,−4+3·2)=(10,2).

Example 6.1. If B swaps coordinates and A doubles the first, AB sends (3,5) to (10,3). BA
sends it to (5,6). In the first order the swap puts 5 in the first position before doubling.
In the other order it moves the doubled 3 into the second position.
-/

theorem f06Order :
    let A := fun x : ℝ × ℝ => (2*x.1, x.2)
    let B := fun x : ℝ × ℝ => (x.2, x.1)
    A (B (3, 5)) = (10, 3) ∧ B (A (3, 5)) = (5, 6) := by
  norm_num

/-!
Theorem 6.1. For compatible matrices A, B and vector x over K, A(Bx) = (AB)x.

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
### Problems
-/

/-!
Exercise 6.1. Which product is defined for A of size 2×3 and B of size 3×4?

Hint. Match the column count of the left factor to the row count of the right.

Solution. The inner dimensions in AB match, so AB is 2×4. In BA the inner dimensions are 4
and 2, which disagree.
-/

theorem f06Sizes (A : Matrix (Fin 2) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 4) ℝ) :
    (∃ C : Matrix (Fin 2) (Fin 4) ℝ, A * B = C) ∧
      Fintype.card (Fin 4) ≠ Fintype.card (Fin 2) := by
  exact ⟨⟨A * B, rfl⟩, by simp⟩

/-!
Exercise 6.2. What does the identity matrix do to an arbitrary column?

Hint. Look at a single row.

Solution. Only the diagonal term survives in row i and its coefficient is 1. Thus the ith
output is xᵢ for every i.
-/

theorem f06Identity {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) :
    (1 : Matrix I I ℝ).mulVec x = x := by
  exact Matrix.one_mulVec x

/-!
Exercise 6.3. Recover column j of A from a single input.

Hint. Use the jth coordinate column.

Solution. Choose the input equal to 1 at j and 0 elsewhere. The row sum then keeps only the
coefficient Aᵢⱼ, yielding column j.
-/

theorem f06Column {I J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (j : J) :
    A.mulVec (Pi.single j 1) = A.col j := by
  exact Matrix.mulVec_single_one A j

/-!
Exercise 6.4. Show that a matrix sends ax+y to a(Ax)+Ay.

Hint. First separate the sum, then take the scalar out of the finite sum.

Solution. Each row gives Σⱼ Aᵢⱼ(axⱼ+yⱼ) = a Σⱼ Aᵢⱼxⱼ + Σⱼ Aᵢⱼyⱼ. Equality of all entries
gives the result.
-/

theorem f06Linear {I J : Type} [Fintype J]
    (A : Matrix I J ℝ) (x y : J → ℝ) (a : ℝ) :
    A.mulVec (a • x + y) = a • A.mulVec x + A.mulVec y := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]

/-!
Exercise 6.5. A has two rows and three columns. B has four rows and two columns. Decide
which order of multiplication is defined and give the output size. Does BA being square
enter the test?

Hint. Write down the source and target dimensions of both actions.

Solution. The outputs of A are pairs, exactly what B consumes. BA is four by three. The
attempted product AB would feed four entries into a rule for three entries. Compatibility
concerns the middle dimensions alone.
-/

theorem rectangularOrder (A : Matrix (Fin 2) (Fin 3) ℝ)
    (B : Matrix (Fin 4) (Fin 2) ℝ) :
    (∃ C : Matrix (Fin 4) (Fin 3) ℝ, C = B*A) ∧
      Fintype.card (Fin 3) ≠ Fintype.card (Fin 4) := by
  exact ⟨⟨_, rfl⟩, by decide⟩

/-!
Scope. The middle and input indices are finite because they index sums. The output rows can
be arbitrary.
-/

/-!
## 7. Products and transposes

[Read chapter 7](books/LinearAlgebra.pdf#page=41)

Prerequisites. 6 · Matrices as actions.

Matrix multiplication pairs rows with columns. A column u times a row vᵀ gives the outer
product with entries uᵢvⱼ. Taking u=eᵢ and v=eⱼ produces the matrix unit Eᵢⱼ with just one
nonzero entry. In size two, E₁₂E₂₁=E₁₁ whereas E₂₁E₁₂=E₂₂. This disproves commutativity.
Partitioning the shared index into groups lets us multiply matrices in blocks, because the
sum over that index splits into sums over the groups. The transpose exchanges rows with
columns, so (Aᵀ)ᵢⱼ=Aⱼᵢ.

The matrix of ST is the matrix of S multiplied on the right by that of T, provided the two
bases at the intermediate space coincide. Apply T first and S second. Appendix C explains
why a sum in Lean may ask for an enumeration even when the abstract statement requires only
finiteness.

Example 7.1. For A = \[1 2\] and B = \[3 4\]ᵀ the scalar AB is 11, as is BᵀAᵀ. Multiply
corresponding entries and add. Reversing the scalar factors preserves the two products.
-/

theorem f07Scalar : (1 : ℝ)*3 + 2*4 = 11 ∧ 3*1 + (4 : ℝ)*2 = 11 := by
  norm_num

/-!
Theorem 7.1. Over a field, the transpose of AB is BᵀAᵀ.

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
Theorem 7.2. Multiply two conforming two-by-two block matrices by the row–column rule. For
block rows (A,B),(C,D) and (E,F),(G,H) the product has rows (AE+BG,AF+BH),(CE+DG,CF+DH).

Proof. Split the intermediate index into the disjoint sets for the two block columns of the
first factor. In an upper left entry, the first sum is the corresponding entry of AE and the
second is that of BG. Using the second output block column replaces E,G by F,H. Using the
second block row replaces A,B by C,D. This accounts for every entry, even if a block is
empty.
-/

theorem multiplyPartitioned {I J L M N P K : Type} [Field K] [Fintype L] [Fintype M]
    (A : Matrix I L K) (B : Matrix I M K) (C : Matrix J L K) (D : Matrix J M K)
    (E : Matrix L N K) (F : Matrix L P K) (G : Matrix M N K) (H : Matrix M P K) :
    fromBlocks A B C D * fromBlocks E F G H =
      fromBlocks (A*E+B*G) (A*F+B*H) (C*E+D*G) (C*F+D*H) :=
  Matrix.fromBlocks_multiply ..

/-!
### Problems
-/

/-!
Exercise 7.1. For column vectors u = (1,2) and v = (3,−1), compute uvᵀ and its transpose.

Hint. The ith row of the product is the ith entry of u times the row vᵀ.

Solution. The rows of uvᵀ are (3,−1) and (6,−2). Its transpose has rows (3,6) and (−1,−2),
as does vuᵀ.
-/

theorem f07Outer :
    Matrix.vecMulVec ![(1 : ℝ), 2] ![3, -1] = !![3, -1; 6, -2] ∧
    Matrix.vecMulVec ![(3 : ℝ), -1] ![1, 2] = !![3, 6; -1, -2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.vecMulVec_apply]

/-!
Exercise 7.2. Show that transposing twice recovers a matrix.

Hint. Track the index pair.

Solution. The pair (i,j) becomes (j,i) and then (i,j). All entries return to their original
locations.
-/

theorem f07Twice {I J : Type} (A : Matrix I J ℝ) :
    A.transpose.transpose = A := by
  rfl

/-!
Exercise 7.3. Transpose the outer product uvᵀ for arbitrary real columns.

Hint. Compute just one entry.

Solution. Entry (i,j) of the transpose is uⱼvᵢ=vᵢuⱼ. Hence (uvᵀ)ᵀ=vuᵀ.
-/

theorem f07Flip {I J : Type} (u : I → ℝ) (v : J → ℝ) :
    (Matrix.vecMulVec u v).transpose = Matrix.vecMulVec v u := by
  ext i j
  exact mul_comm (u j) (v i)

/-!
Exercise 7.4. Verify directly that E₁₂ and E₂₁ do not commute in size two.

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
### Workshop 5 · Matrix entries and composition

A linear map T respects sums and scalar multiples. In a basis b, each input has a unique
expansion x=∑ⱼ xⱼbⱼ. Then T(x)=∑ⱼ xⱼT(bⱼ), so the images of the basis vectors determine
T. Chapters 13 and 14 explain how to choose such a basis. For now the coordinate vectors
in Kⁿ suffice. What operation on their
coordinate tables models applying two maps in succession?

Definition. Given input basis b and output basis c, column j of the matrix of T lists the
coordinates of T(bⱼ) in c. The product entry (i,j) sums row i of the left matrix times
column j of the right matrix.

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
Lemma 7.1. The (i,j) entry of the matrix of linear T relative to finite bases b,c is the ith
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
Theorem 7.3. For linear maps T from V to W and S from W to U with finite bases b,c,d, the
matrix of S ∘ T is M(d←c,S) M(c←b,T). Here M(c←b,T) converts input coordinates in b to
output coordinates in c. The right factor acts first.

Proof. Expand T(bⱼ) in basis c. Applying S gives a combination of the vectors S(cₖ) with
exactly those coefficients. Its ith coordinate in d is the sum over k of the (i,k) entry for
S times the (k,j) entry for T. This holds for every i,j.

For the swap T and the doubling map S of Example 6.1, the columns of the product are
S(T(e₁))=(0,1) and S(T(e₂))=(2,0). Acting on (3,5) gives 3(0,1)+5(2,0)=(10,3).
-/

theorem coordinateTableComposition {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Finite L]
    (b : Basis I K V) (c : Basis J K W) (d : Basis L K U)
    (S : W →ₗ[K] U) (T : V →ₗ[K] W) :
    LinearMap.toMatrix b d (S.comp T) =
      LinearMap.toMatrix c d S * LinearMap.toMatrix b c T := by
  exact LinearMap.toMatrix_comp b c d S T

/-!
Example 7.2. Multiply the real matrix with rows (2,1),(−1,3) by the matrix with rows
(0,4),(1,−2).

Calculation. The first output row is (2·0+1·1, 2·4+1·(−2)) = (1,6). The second row is
((−1)·0+3·1, (−1)·4+3·(−2)) = (3,−10).
-/

theorem twoByTwoProduct : (!![2,1; -1,3] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![0,4; 1,-2] = !![1,6; 3,-10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Exercise 7.5. For compatible matrices A and B over K with A having finitely many columns,
prove that transposing their product gives BᵀAᵀ.

Hint. Expand a single transposed entry.

Solution. Entry (i,j) of the transpose is the sum of AⱼₖBₖᵢ over k. Commuting the scalar
factors gives the sum of BₖᵢAⱼₖ, which is entry (i,j) of BᵀAᵀ.
-/

theorem transposeReversesOrder {I J L : Type}
    [Fintype J] (A : Matrix I J K) (B : Matrix J L K) :
    (A*B)ᵀ = Bᵀ*Aᵀ := by
  exact Matrix.transpose_mul A B

/-!
Exercise 7.6. For compatible matrices A,B over K with finite column sets and a compatible
column x, prove A(Bx) = (AB)x.

Hint. Interchange two finite sums without changing their indexing sets.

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
Scope. The inner index is finite. Commutativity of scalars allows the order reversal under
transpose.
-/

/-!
## 8. One-sided inverses

[Read chapter 8](books/LinearAlgebra.pdf#page=45)

Prerequisites. 6 · Matrices as actions.

Given an m by n matrix A, a left inverse L satisfies LA=I of size n. A right inverse R
satisfies AR=I of size m. Both L and R have size n by m. A map is injective when equal
outputs force equal inputs. It is surjective when every target has a preimage. A left
inverse recovers every input and thus implies injectivity. A right inverse supplies a
preimage Ry for every y and thus implies surjectivity. In reduced form injectivity requires
n pivot columns, forcing n ≤ m. Surjectivity requires m pivots, forcing m ≤ n.

For the inclusion i(t)=(t,0) and projection p(x,y)=x, the composite pi fixes every scalar.
The reverse composite ip deletes y. Thus rectangular matrices can have one-sided inverses
even though no two-sided inverse exists for unequal finite dimensions.

Example 8.1. Embedding x as (x,0) has the first-coordinate projection as a left inverse.
This explains why the embedding can be cancelled. Projecting (x,0) recovers x. Equal
embedded pairs therefore give equal original inputs on taking the first coordinate.
-/

theorem f08Embedding :
    let J := fun x : ℝ => (x, (0 : ℝ))
    Function.LeftInverse Prod.fst J ∧ Function.Injective J := by
  exact ⟨fun _ => rfl, fun _ _ h => congrArg Prod.fst h⟩

/-!
Theorem 8.1. If LA = I and AB = AC over K, then B = C, even for rectangular A.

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
Theorem 8.2. A bijective linear map f has a linear inverse.

Proof. Each y has a unique preimage g(y). Write x=g(y) and z=g(w). Linearity gives
f(ax+bz)=ay+bw. The unique preimage of this combination is therefore ax+bz. This proves
g(ay+bw)=ag(y)+bg(w). The identities gf=I and fg=I follow by construction.
-/

theorem inverseOfBijection {K V W : Type} [Field K] [AddCommGroup V]
    [AddCommGroup W] [Module K V] [Module K W]
    (f : V →ₗ[K] W) (h : Function.Bijective f) :
    ∃ g : W →ₗ[K] V, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  let e := LinearEquiv.ofBijective f h
  exact ⟨e.symm.toLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩

/-!
Example 8.2. The inclusion of the real line into the plane along the first axis has no
right inverse, even among arbitrary functions.

Calculation. A right inverse must supply a preimage of (0,1). Every result of the
inclusion has second coordinate zero. Equating the second coordinates would give 0=1.
Compare Example 8.1, where recovery works in the other order.
-/

theorem noPlaneRecovery (g : ℝ × ℝ → ℝ) :
    ¬ Function.RightInverse g (fun x : ℝ => (x, (0 : ℝ))) := by
  intro h
  have e : (0 : ℝ) = 1 := congrArg Prod.snd (h (0,1))
  exact zero_ne_one e

/-!
### Problems
-/

/-!
Exercise 8.1. Does a right inverse suffice to cancel A on the left?

Hint. Try the map that forgets the second coordinate and the map that appends a zero.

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
Exercise 8.2. Show that any function with a left inverse is injective.

Hint. Apply the left inverse to an equality of outputs.

Solution. If f(x)=f(y), then g(f(x))=g(f(y)). The two sides reduce to x and y.
-/

theorem f08Injective {X Y : Type} (f : X → Y) (g : Y → X)
    (h : Function.LeftInverse g f) : Function.Injective f := by
  exact h.injective

/-!
Exercise 8.3. Show that a right inverse implies surjectivity.

Hint. Start with any target y.

Solution. By definition f(g(y))=y. The element g(y) is the required preimage.
-/

theorem f08Surjective {X Y : Type} (f : X → Y) (g : Y → X)
    (h : Function.RightInverse g f) : Function.Surjective f := by
  exact fun y => ⟨g y, h y⟩

/-!
Exercise 8.4. If both a left and a right inverse exist, prove they agree.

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
### Workshop 6 · When a linear map can be reversed

A linear measurement loses information when two inputs produce the same reading. If the
input and output dimensions match, can preserving distinct inputs also guarantee every
output is attainable?

Definition. An isomorphism is a linear bijection. Its inverse is linear because applying the
original map to a proposed linear combination recovers the desired combination of outputs.
Isomorphic spaces have such a map between them.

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
Lemma 8.1. If an isomorphism e from V to W exists and V,W are finite-dimensional, their
dimensions agree.

Proof. An isomorphism sends an independent list to an independent list by injectivity.
Surjectivity makes the image of a spanning list span. Thus a basis is transported to a basis
of the same size.
-/

theorem isoCarryDimension [FiniteDimensional K V] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : finrank K V = finrank K W := by
  exact e.finrank_eq

/-!
Theorem 8.3. Two finite-dimensional vector spaces over the same field are isomorphic exactly
when their dimensions agree.

Proof. Lemma 8.1 proves necessity. Conversely take bases with matching index sets and send
each vector of the first basis to the corresponding vector of the second. Extending linearly
gives a map with inverse defined by the reverse matching.

To see why matching bases works, take the coordinate column of a vector in the first basis
and reconstruct using the second. Reversing those two operations returns the original vector
because its basis expansion is unique.
-/

theorem isoDimensionTest [FiniteDimensional K V] [FiniteDimensional K W] :
    Nonempty (V ≃ₗ[K] W) ↔ finrank K V = finrank K W := by
  exact ⟨fun ⟨e⟩ => isoCarryDimension e,
    fun h => ⟨LinearEquiv.ofFinrankEq V W h⟩⟩

/-!
Example 8.3. Recover both coordinates from the shear (x,y) ↦ (x+ty,y) for an arbitrary
scalar t.

Calculation. The second output is unchanged. Subtract t times that output from the first to
recover x. Indeed (x+ty)−ty = x, over every field and for every t.
-/

theorem isoShearUndo (x y t : K) : (x+t*y-t*y,y) = (x,y) := by
  rw [add_sub_cancel_right]

/-!
Exercise 8.5. Prove that a linear operator on a finite-dimensional space is injective
exactly when it is surjective.

Hint. Calculate the missing kernel dimension.

Solution. By rank–nullity the kernel has dimension zero precisely when the image has full
dimension. These two conditions respectively express injectivity and surjectivity because
the source and target are the same finite-dimensional space.
-/

theorem isoEndCriteria [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f := by
  exact LinearMap.injective_iff_surjective

/-!
Exercise 8.6. Suppose L is a left inverse of f and R is a right inverse. Show that L and R
coincide.

Hint. Apply both proposed inverses to a common input.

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
Scope. A left inverse suffices for cancellation. Rectangular factors need no two-sided
inverse.
-/

/-!
## 9. Triangular systems and LU

[Read chapter 9](books/LinearAlgebra.pdf#page=49)

Prerequisites. 4 · Elimination as an equivalence • 7 · Products and transposes.

An upper triangular matrix vanishes below the diagonal. Back substitution solves it from the
last row upward when all diagonal entries are nonzero. A lower triangular matrix reverses
this order. A unit lower matrix has diagonal entries 1. Left multiplication by an
elimination matrix adds a multiple of one row to another. Its inverse restores that row. A
permutation matrix reorders rows. Real partial pivoting selects the remaining entry of
largest absolute value in the current column. A zero maximum means there is no pivot there.
The record PA=LU lets us solve Ly=Pb and then Ux=y for many right sides b.

For a nonsingular square matrix, elimination gives PA=LU with a row permutation P, a unit
lower triangular L and upper triangular U. To see existence, swap a nonzero first entry into
pivot position. Such an entry exists since the first column cannot vanish. Elimination
leaves a nonsingular trailing block, since a kernel vector there could be lifted by solving
the first row. Factor that smaller block recursively, applying its permutation also to the
multipliers already recorded. Reversing the elimination gives L. The empty matrix starts the
induction.

Without swaps, the first j leading determinant equals the product of the first j pivots
because the leading triangular blocks multiply to that leading square. Conversely, if all
leading determinants are nonzero, eliminating the first pivot divides every remaining
leading determinant by that pivot. Induction therefore avoids all swaps. For rows
(0,1),(2,3), the permutation with rows (0,1),(1,0) produces an upper triangular matrix
immediately.

Example 9.1. For rows (2,1) and (6,5), the multiplier is 3 and the second pivot is 2. Their
pivot product is 4. The ratio of first entries is 6/2. Subtracting three copies of the first
row leaves (0,5−3) in the second row.
-/

theorem f09Pivot :
    (6 : ℝ)/2 = 3 ∧ (5 : ℝ) - 3*1 = 2 ∧ (2 : ℝ)*2 = 4 := by
  norm_num

/-!
Theorem 9.1. For a ≠ 0 in K, the second pivot d − (c/a)b satisfies a(d − (c/a)b) = ad − bc.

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
Theorem 9.2. For a two-by-two matrix over a field with rows (a,b),(c,d) and a nonzero, a
unit lower triangular factor with multiplier c/a and an upper triangular factor with pivots
a and d−cb/a reproduce the matrix.

Proof. The first row is unchanged. The product in the lower left is (c/a)a=c and in the
lower right it is (c/a)b+d−(c/a)b=d. Only the first pivot was divided out. The second may
vanish.
-/

theorem twoPivotLU {K : Type} [Field K] (a b c d : K) (h : a ≠ 0) :
    !![1,0;c/a,1] * !![a,b;0,d-c/a*b] = !![a,b;c,d] := by
  simp [div_mul_cancel₀ _ h]

/-!
### Problems
-/

/-!
Exercise 9.1. Factor the matrix with rows (4,2) and (2,5) as LU.

Hint. Choose the multiplier to remove the 2 under the first pivot 4.

Solution. The multiplier is 1/2. Use L with rows (1,0),(1/2,1) and U with rows (4,2),(0,4).
The second row of LU is (2,5).
-/

theorem f09Numeric :
    !![(1 : ℝ), 0; 1/2, 1] * !![4, 2; 0, 4] = !![4, 2; 2, 5] := by
  rw [Matrix.mul_fin_two]
  norm_num

/-!
Exercise 9.2. Solve 2x+y=7, 3y=9.

Hint. Work upward from row two.

Solution. The last row fixes y=3. Then 2x=4 gives x=2. Substitution recovers 7 and 9.
-/

theorem f09Back (x y : ℝ) :
    (2*x+y = 7 ∧ 3*y = 9) ↔ (x = 2 ∧ y = 3) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise 9.3. Check the two-by-two LU factorization with arbitrary nonzero first pivot.

Hint. Only the bottom row changes.

Solution. The new bottom left entry is (c/a)a=c and the bottom right is (c/a)b+(d−(c/a)b)=d.
The top row is unchanged.
-/

theorem f09General {F : Type} [Field F] (a b c d : F) (ha : a ≠ 0) :
    !![1, 0; c/a, 1] * !![a, b; 0, d-c/a*b] = !![a, b; c, d] := by
  rw [Matrix.mul_fin_two]
  simp [div_mul_cancel₀ _ ha]

/-!
Exercise 9.4. Verify the three-row factorization PA=LU above by direct multiplication.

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
Exercise 9.5. A matrix has rows (0,1) and (2,3). Does its zero first pivot imply
singularity? Compute the determinant and describe the row exchange.

Hint. Compare the determinant before and after the exchange.

Solution. The determinant is 0·3−1·2=−2. Swap the two rows to get an upper triangular matrix
with diagonal 2,1. Its determinant is 2. A row swap reverses the sign and reveals two usable
pivots.
-/

theorem swapAtZeroPivot :
    (!![(0:ℝ),1;2,3]).det = -2 ∧ (!![(2:ℝ),3;0,1]).det = 2 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 9.6. The rows are (2,3) and (4,6). What happens at the second pivot? Prove that the
matrix has no inverse.

Hint. Try to find a nonzero input with zero output.

Solution. Subtract twice the first row from the second. Its two entries vanish. The vector
(3,−2) is sent to zero. A left inverse would recover this nonzero input from zero,
impossible for a linear map. Equivalently, the determinant vanishes.
-/

theorem singularSecondPivot :
    ¬ IsUnit (!![(2:ℝ),3;4,6]) ∧
    (!![(2:ℝ),3;4,6]).det = 0 ∧
    ((2:ℝ)*3+3*(-2) = 0 ∧ (4:ℝ)*3+6*(-2) = 0) := by
  norm_num [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]

/-!
Scope. Nonzero first pivot permits division. The resulting second pivot may still vanish.
-/

/-!
## 10. Block systems and complements

[Read chapter 10](books/LinearAlgebra.pdf#page=52)

Prerequisites. 8 · One-sided inverses • 9 · Triangular systems and LU.

Split a system into Ax+By=r and Cx+Dy=s with A,D square and B,C of compatible sizes. Assume
A has inverse E. Then x=E(r−By), so the second equation becomes Sy=s−CEr with Schur
complement S=D−CEB. Every solution of this reduced system gives a unique x by the displayed
formula. A saddle system has blocks A,B,Bᵀ,0 and arises when the second equation imposes a
constraint. Its reduced block is −BᵀEB. No assumption on D alone ensures S is invertible.

What if S=0? For x+2y=3 and 2x+4y=s, elimination gives 0·y=s−6. At s=6 any y works and
x=3−2y. At s=7 no y works. Both systems have the same nonzero first pivot and zero second
pivot.

Example 10.1. For rows (2,1) and (3,4) with right side (5,10), elimination gives 5y = 5, so
y = 1 and x = 2. Double the second equation and subtract three copies of the first. The x
terms cancel, leaving (8−3)y=20−15. Substitution checks both equations.
-/

theorem f10Solve (x y : ℝ) :
    (2*x+y = 5 ∧ 3*x+4*y = 10) ↔ (x = 2 ∧ y = 1) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Theorem 10.1. If ax + by = r and cx + dy = s over K, then (ad−cb)y = as−cr.

Proof. Multiply the second equation by a and subtract c times the first. The x terms
cancel because ac=ca. The remaining terms give (ad−cb)y=as−cr. We never divide by a, so
the implication still holds at a=0. At a=c=0 it reduces to 0=0 and cannot detect
inconsistency.
-/

section
variable {K : Type} [Field K]

theorem reducedSystem (a b c d x y r s : K) (h : a*x+b*y = r) (k : c*x+d*y = s) :
    (a*d-c*b)*y = a*s-c*r := by
  rw [← h, ← k]
  ring

end

/-!
Theorem 10.2. Let a real matrix M have block rows (A,B) and (C,D), with square diagonal blocks. If A and
S=D−CA⁻¹B are invertible, put E=A⁻¹ and F=S⁻¹. The inverse of M has block rows
(E+EBFCE,−EBF) and (−FCE,F).

Proof. Given right sides r,s, the first row gives x=E(r−By). Substitution into the second
gives Sy=s−CEr. Thus y=Fs−FCEr and x=(E+EBFCE)r−EBFs. The formulas solve the original
equations for every r,s and both steps are reversible. The unique solution operator is
therefore the inverse. Matrix.fromBlocks₁₁Invertible builds the inverse from the two pivot
assumptions by block elimination.
-/

theorem schurSolveInverse {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    [Invertible A] [Invertible (D - C * ⅟A * B)] :
    letI := Matrix.fromBlocks₁₁Invertible A B C D
    ⅟(Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (⅟A + ⅟A * B * ⅟(D - C * ⅟A * B) * C * ⅟A)
        (-(⅟A * B * ⅟(D - C * ⅟A * B))) (-(⅟(D - C * ⅟A * B) * C * ⅟A))
        (⅟(D - C * ⅟A * B)) := by
  let := Matrix.fromBlocks₁₁Invertible A B C D
  exact Matrix.invOf_fromBlocks₁₁_eq A B C D

/-!
Theorem 10.3. For real unknowns x,y in x+by=r and cx+cby=s the Schur complement vanishes.
The system has a solution exactly when s=cr.

Proof. The second left side is c times the first, so consistency forces s=cr. Conversely
choose y=0 and x=r. In fact every y gives a solution with x=r−by. In this example a zero
reduced coefficient tests the data before it says anything about uniqueness.
-/

theorem zeroSchurConsistency (b c r s : ℝ) :
    (∃ x y : ℝ, x+b*y = r ∧ c*x+c*b*y = s) ↔ s = c*r := by
  constructor
  · rintro ⟨x,y,h,k⟩
    rw [← h, ← k]
    ring
  · intro h
    exact ⟨r,0,by simp,by simp [h]⟩

/-!
### Problems
-/

/-!
Exercise 10.1. Why can a zero reduced coefficient fail to imply inconsistency?

Hint. Distinguish a row that says 0=0 from one that says 0=1.

Solution. Take x + y = 2 and 2x + 2y = 4. Reduction gives 0 = 0, and every (2−t,t) is a
solution.
-/

theorem f10Many (t : ℝ) :
    (2-t) + t = 2 ∧ 2*(2-t) + 2*t = 4 := by
  constructor <;> ring

/-!
Exercise 10.2. Test consistency of x+y=2, 2x+2y=5.

Hint. Compare twice row one to row two.

Solution. Doubling row one forces 2x+2y=4. This contradicts 5, so the system is
inconsistent.
-/

theorem f10Conflict (x y : ℝ) : ¬ (x+y = 2 ∧ 2*x+2*y = 5) := by
  rintro ⟨h, k⟩
  linarith

/-!
Exercise 10.3. Reduce x+by=r, cx+dy=s to an equivalent triangular pair over a field.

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
Exercise 10.4. Under EA=I, prove that the lower triangular array with rows (I,0),(CE,I)
times the upper triangular array with rows (A,B),(0,D−CEB) has block rows (A,B),(C,D).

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
Scope. Every solution satisfies this reduced equation. Recovering a solution may require an
additional pivot.
-/

/-!
## 11. Spaces and subspaces

[Read chapter 11](books/LinearAlgebra.pdf#page=54)

Part 2 · Vector spaces and linear maps. The differences of solutions to Ax=b solve Ax=0.
That observation separates the shape of the solution set from its location. We now study
collections closed under linear combinations and the maps that preserve those combinations.
How many independent parameters does a measurement leave undetermined?

Prerequisites. 2 · Vectors and combinations.

Use the vector space laws from Chapter 2. Polynomials form such a space by adding
coefficients of equal powers, with only finitely many nonzero coefficients. Sequences use
the same operations with no finiteness restriction. In the plane the line y=x passes through
zero and is closed under sums and scaling. Its translate y=x+1 excludes zero, even though
its direction is unchanged.

In K\[t\] the constant coefficient of t²+1 is 1. A sequence such as (1,1,1,…) need not have
finite support. Both settings use pointwise addition of coefficients. Containing zero is
necessary for a subspace, yet the union of the two coordinate axes contains zero and fails
addition. Closure under addition and all scalar multiples, together with nonemptiness,
suffices.

Example 11.1. Real triples with x + y + z = 0 form a plane containing (1,−1,0) and (0,1,−1).
Every combination with coefficients a,b is (a,−a+b,−b), whose sum is zero. Conversely, take
a=x and b=−z. The middle entry then equals y by the given equation. The first and last
entries determine a,b uniquely. See Figure 11.
-/

theorem f11Plane (x y z : ℝ) :
    x + y + z = 0 ↔ ∃ a b : ℝ, x = a ∧ y = -a+b ∧ z = -b := by
  constructor
  · intro h
    exact ⟨x, -z, rfl, by linarith, by ring⟩
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    ring

/-!
Theorem 11.1. A subspace containing x and y contains ax + by for every a,b in K.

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
Lemma 11.1. The intersection of any two subspaces is a subspace. In particular every linear
combination of two common vectors is common to both.

Proof. Both spaces contain zero. If x,y belong to both, then the closure laws in the first
put ax+by in the first. Apply the same laws in the second to put the same vector there.
These two memberships are exactly membership in the intersection. This also gives closure
under subtraction by taking b=−1.
-/

theorem commonVectors {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S T : Submodule K V) {x y : V} (hx : x ∈ S ⊓ T) (hy : y ∈ S ⊓ T)
    (a b : K) : a • x + b • y ∈ S ⊓ T := by
  exact (S ⊓ T).add_mem ((S ⊓ T).smul_mem a hx) ((S ⊓ T).smul_mem b hy)

/-!
### Problems
-/

/-!
Exercise 11.1. Is the set of polynomials with p(1) = 1 a subspace?

Hint. Evaluate the zero polynomial at 1.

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
Exercise 11.2. Why is the translated line y=x+1 excluded from the subspaces of the real
plane?

Hint. Test the origin.

Solution. Substitution gives 0=1, which is false. Every subspace contains zero.
-/

theorem f11Translate :
    ¬ ∃ S : Submodule ℝ (ℝ × ℝ), ∀ p : ℝ × ℝ, p ∈ S ↔ p.2 = p.1 + 1 := by
  rintro ⟨S, h⟩
  have e := (h 0).mp S.zero_mem
  norm_num at e

/-!
Exercise 11.3. Prove that x−y stays in S∩T whenever both vectors belong to S∩T.

Hint. Use subtraction in each subspace.

Solution. Each of S and T contains x and y, hence also −y and x+(−y). The difference
therefore belongs to their intersection.
-/

theorem f11Both {E : Type} [AddCommGroup E] [Module ℝ E]
    (S T : Submodule ℝ E) (x y : E) (hx : x ∈ S ⊓ T) (hy : y ∈ S ⊓ T) :
    x - y ∈ S ⊓ T := by
  exact (S ⊓ T).sub_mem hx hy

/-!
Exercise 11.4. Construct a subspace whose underlying set is a given nonempty set closed
under addition and scaling.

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
### Workshop 7 · Recognizing subspaces

The equations x+2y = 0 and x+2y = 1 define parallel lines. Why does only one inherit the
vector space operations of the plane?

Definition. A subspace is a subset containing zero and closed under addition and
multiplication by all scalars. The inherited operations automatically obey the ambient
algebraic identities.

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
Lemma 11.2. A subspace S containing x and y contains every combination ax+by with a,b in K.

Proof. Scalar closure puts ax and by in S separately. Additive closure then puts their sum
in S. Neither coefficient is required to be nonzero.
-/

theorem twoTermClosure (S : Submodule K V) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (a b : K) : a • x + b • y ∈ S := by
  exact S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)

/-!
Theorem 11.2. Every nonempty subset of V closed under all two-term linear combinations is
the underlying set of a subspace.

Proof. Take any z in the set. The combination 0z+0z yields zero. For x,y in the set, 1x+1y
gives x+y. For any scalar a the expression ax+0z gives ax. These are precisely the closure
conditions.

The single test covers all three requirements. Use both coefficients zero to obtain the
origin, both one to get addition and the second zero to get a scalar multiple. Nonemptiness
supplies the initial vectors needed by the first specialization.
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
Example 11.2. Prove that the real pairs satisfying x+2y = 0 constitute a subspace.

Calculation. The zero pair satisfies the equation. Evaluating the left side at a combination
of two pairs gives the same combination of their left sides, which is zero. Apply the
two-term test.
-/

theorem homogeneousPlaneLine : ∃ S : Submodule ℝ (ℝ × ℝ),
    (S : Set (ℝ × ℝ)) = {p | p.1 + 2*p.2 = 0} := by
  apply buildSubspace _ ⟨(0,0), by norm_num⟩
  intro x hx y hy a b
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  linear_combination a * hx + b * hy

/-!
Exercise 11.5. Can the real pairs satisfying x+2y = 1 be the underlying set of a subspace?

Hint. First test the translated line at zero.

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
Exercise 11.6. Prove that a vector belongs to the intersection subspace of a family
precisely when it belongs to every member.

Hint. Turn membership in every subspace into one universal statement about the index.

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
Scope. Closure follows from subspace membership for both inputs, with arbitrary scalar
coefficients.
-/

/-!
## 12. Generating sets and span

[Read chapter 12](books/LinearAlgebra.pdf#page=58)

Prerequisites. 11 · Spaces and subspaces.

The span of a subset s of V consists of finite linear combinations of its members. The empty
combination gives zero, so even the empty set spans the zero space. Concatenating two
combinations adds them, and multiplying all coefficients scales one. Thus span(s) is a
subspace. The column space of a matrix consists of its outputs, since Ax combines the
columns with weights xⱼ. For a linear rule T, the cyclic span of v uses v,Tv,T²v,… as
generators, each combination finite. Reapplying T shifts the list by one place and stays
inside the span.

The empty sum equals zero, so the span of the empty set is the zero subspace. Removing a
generator already in the span of the others preserves that span by substitution. For an
operator T the shorthand T²v means T(Tv). Chapter 27 studies higher powers.

Example 12.1. The span of (1,1) and (2,2) is the line of equal coordinates. The second
generator adds no direction. Any combination is (a+2b,a+2b). For the converse use the first
generator with coefficient x and the second with coefficient zero. See Figure 12.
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
Theorem 12.1. The span of a set s lies in a subspace U iff every member of s lies in U.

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
### Problems
-/

/-!
Exercise 12.1. Is (1,2,4) in the span of (1,0,1) and (0,1,1)?

Hint. The first two coordinates already force both coefficients. Check the last coordinate.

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
Exercise 12.2. What is the span of the empty subset of V?

Hint. Count the terms available.

Solution. Only the sum with zero terms is possible. Its value is zero, so the span equals
the zero subspace.
-/

theorem f12Empty {E : Type} [AddCommGroup E] [Module ℝ E] :
    Submodule.span ℝ (∅ : Set E) = ⊥ := by
  exact Submodule.span_empty

/-!
Exercise 12.3. Prove that adjoining a redundant generator v leaves the span unchanged.

Hint. Prove both inclusions by minimality.

Solution. The old generators and v all lie in the old span, so the new span lies inside it.
The original set is contained in the enlarged one, yielding the reverse inclusion.
-/

theorem f12Insert {E : Type} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (v : E) (h : v ∈ Submodule.span ℝ s) :
    Submodule.span ℝ (insert v s) = Submodule.span ℝ s := by
  exact Submodule.span_insert_eq_span h

/-!
Exercise 12.4. Does a polynomial of degree at most one with prescribed values a,b at 0 and 1
have unique coefficients?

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
### Workshop 8 · Span and redundant generators

You have a set of allowed vectors and may add and scale them repeatedly. Which vectors are
reachable, and when can one generator be discarded?

Definition. A linear combination is a finite sum of scalar multiples. The span of S contains
all such sums of members of S, including the empty sum zero. It is the smallest subspace
containing S.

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
Lemma 12.1. For vectors u,v, membership of v in the span of u is equivalent to v = au for
some scalar a.

Proof. A finite sum of multiples of u combines into one multiple whose coefficient is the
sum of the coefficients. Conversely a single multiple is already an allowed combination.
-/

theorem oneGenerator (u v : V) :
    v ∈ Submodule.span K {u} ↔ ∃ a : K, a • u = v := by
  exact Submodule.mem_span_singleton

/-!
Theorem 12.2. The span of a set S is contained in a subspace U if and only if every
generator in S belongs to U.

Proof. Each generator is a member of its span, proving one implication. Conversely, scalar
multiplication in U handles each term in a finite combination. Repeated addition keeps the
sum in U, including zero for an empty sum.

To bound a span from above, test only its generators. Closure of the target subspace takes
care of every finite combination at once. In the reverse direction, one coefficient equal to
one shows that the generator itself is already a combination.
-/

theorem spanBoundByGenerators (S : Set V) (P : Submodule K V) :
    Submodule.span K S ≤ P ↔ S ⊆ (P : Set V) := by
  exact Submodule.span_le

/-!
Example 12.2. Show that (4,7) belongs to the real span of (1,1) and (0,1).

Calculation. The first coordinate forces coefficient 4 on the first generator. To reach 7 in
the second coordinate, add 3 copies of the other generator. Thus 4(1,1)+3(0,1) = (4,7).
-/

theorem twoGeneratorWitness :
    ((4,7) : ℝ × ℝ) ∈ Submodule.span ℝ {(1,1),(0,1)} := by
  apply Submodule.mem_span_pair.mpr
  exact ⟨4,3,by ext <;> norm_num⟩

/-!
Exercise 12.5. Decide whether the real pair (2,5) belongs to the span of (1,2).

Hint. First decide what the two coordinates of any multiple must satisfy.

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
Exercise 12.6. Suppose v already belongs to the span of S. Prove adjoining v to S leaves the
span unchanged.

Hint. Test whether the extra generator enlarges the smallest containing subspace.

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
Scope. Both implications hold for an arbitrary generating set, including the empty set.
-/

/-!
## 13. Independence and exchange

[Read chapter 13](books/LinearAlgebra.pdf#page=62)

Prerequisites. 12 · Generating sets and span.

A linear relation on a finite indexed family is a list of coefficients whose weighted sum is
zero. Independence means every relation has only zero coefficients. A basis is an
independent spanning family. If a relation has a nonzero coefficient, solve for that vector
by division. Deleting it leaves the span unchanged. Starting with any finite generating list
and deleting until no such relation exists gives a basis, including the empty basis of the
zero space. A space admitting a finite generating list is finite-dimensional.

Distinct vectors can be dependent. For u≠0 over ℝ the vectors u and 2u are distinct but
twice the first minus the second vanishes. To extend an independent list in finite
dimension, scan a fixed finite spanning list, appending a vector only when it lies outside
the current span. Such an addition preserves independence because a relation with nonzero
new coefficient would express that vector using earlier ones. Every scanned vector belongs
to the final span. The process ends after one pass through the original list.

In arbitrary dimension we use Zorn’s lemma as a choice principle. Order the independent
supersets of a given independent set by inclusion. The original set is a member. Every
chain, meaning a totally ordered subcollection, has an upper bound. For a nonempty chain
take its union. A finite relation in that union already occurs in a single member because
the finitely many contributing members are nested. For the empty chain take the original
set. Zorn’s lemma gives a maximal member, which spans by the adjoining argument.

Example 13.1. The three vectors e₁, e₂ and e₁+e₂ span the real plane, but the third is
redundant. The coefficients 1, 1 and −1 give a zero combination. Neither coordinate
axis contains the vector (1,1).
-/

theorem f13Three (x y : ℝ × ℝ) :
    x + y + (-1 : ℝ) • (x+y) = 0 := by
  rw [neg_one_smul, add_neg_cancel]

/-!
Theorem 13.1. In finite-dimensional V over K, an independent family indexed by a finite type
n has at most dim V members.

Proof. Exchange argument. Given an independent list u₁,…,uᵣ and a spanning list of length n,
insert the u vectors in order. At stage k write uₖ using the earlier inserted vectors and
remaining old ones. An old vector must have a nonzero coefficient, since otherwise uₖ would
depend on its predecessors. Solve for that old vector and replace it by uₖ. This retains
spanning and consumes one old position, proving r ≤ n. Using each of two bases as the
spanning list in turn proves equal size, called dim V. Taking a basis for the initial
spanning list gives the bound for any finite index set. In a plane, for instance, start with the single vector (1,1) and scan (1,0),(0,1). Adjoin
(1,0). Skip (0,1), which is already (1,1)−(1,0).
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
Example 13.2. Start in ℝ⁴ with u=(1,1,0,0), v=(0,1,1,0) and r=(1,2,1,0). Can we complete
this list to a basis by appending one vector? If we may first shorten the list, which
coordinate vectors should we append?

Calculation. Since r=u+v, the coefficients 1,1,−1 already give a zero relation. Giving
every new vector weight zero preserves that relation. Discard r. The first and third
entries of au+bv force a=b=0 when the sum vanishes. The remaining pair is independent.

Try the coordinate vectors in order. The first, e₁, cannot be au+bv, since its first and
third entries would give a=1 and b=0 while its second entry is zero. Now e₂=u−e₁ and
e₃=v−e₂ are already available. Every vector so far has fourth entry zero. Append e₄.

To check the answer directly, write au+bv+ce₁+de₄=(x,y,z,w). Comparing entries gives
a+c=x, a+b=y, b=z and d=w. Read from the last two equations to get a=y−z, b=z, c=x−y+z and
d=w. Substitution verifies existence for every target. Uniqueness with the zero target
proves independence. Hence u,v,e₁,e₄ form a basis.
-/

theorem redundantCoordinateVector :
    ((1,1,0,0) : ℝ × ℝ × ℝ × ℝ) + (0,1,1,0) = (1,2,1,0) := by
  norm_num [Prod.ext_iff]

theorem fourDimensionalCompletion (x y z w a b c d : ℝ) :
    (a+c = x ∧ a+b = y ∧ b = z ∧ d = w) ↔
      (a = y-z ∧ b = z ∧ c = x-y+z ∧ d = w) := by
  constructor <;> rintro ⟨p,q,r,s⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem uniqueFourVectorExpansion (x y z w : ℝ) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      c.1 + c.2.2.1 = x ∧ c.1 + c.2.1 = y ∧
        c.2.1 = z ∧ c.2.2.2 = w := by
  refine ⟨(y-z, z, x-y+z, w), (fourDimensionalCompletion _ _ _ _ _ _ _ _).mpr
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨a,b,c,d⟩ h
  exact Prod.ext ((fourDimensionalCompletion _ _ _ _ a b c d).mp h).1
    (by simpa only [Prod.mk.injEq] using
      ((fourDimensionalCompletion _ _ _ _ a b c d).mp h).2)

/-!
Example 13.3. Extend the same u and v from Example 13.2 using a different pair of
coordinate vectors. Can we complete the basis without using the first coordinate vector?

Calculation. Try e₃ and e₄. A combination with coefficients a,b,c,d has coordinates
(a,a+b,b+c,d). Matching (x,y,z,w) first forces a=x and b=y−x. The third coordinate then
forces c=z−y+x, and d=w. Conversely those coefficients reproduce every target. Existence
gives spanning. Applying uniqueness to the zero target gives independence. Compare Exercise
13.9 for a third choice of coordinate vectors.
-/

theorem fourSpaceCoordinates (a b c d x y z w : ℝ) :
    (a = x ∧ a+b = y ∧ b+c = z ∧ d = w) ↔
    (a = x ∧ b = y-x ∧ c = z-y+x ∧ d = w) := by
  constructor <;> rintro ⟨h,k,l,m⟩ <;>
    exact ⟨h, by linarith, by linarith, m⟩

/-!
### Problems
-/

/-!
Exercise 13.1. Can four real polynomials of degree at most two be independent?

Hint. Count the monomials from degree zero through degree two.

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
Exercise 13.2. Can an independent family in a real vector space contain the zero vector?

Hint. Use coefficient 1 on that vector.

Solution. Putting coefficient 1 on the zero vector and 0 elsewhere gives a nontrivial zero
relation. Hence the family is dependent.
-/

theorem f13Nonzero {I E : Type} [AddCommGroup E] [Module ℝ E]
    (v : I → E) (h : LinearIndependent ℝ v) (i : I) : v i ≠ 0 := by
  exact h.ne_zero i

/-!
Exercise 13.3. Prove the deletion step for a relation ax+y=0 with a ≠ 0. Express x in terms
of y.

Hint. First isolate ax.

Solution. The equation gives ax=−y. Applying a⁻¹ to both sides leaves x=a⁻¹(−y). Here y may
stand for the sum of all the other terms.
-/

theorem f13Delete {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    (x y : E) (a : F) (ha : a ≠ 0) (h : a • x + y = 0) :
    x = a⁻¹ • (-y) := by
  rw [← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ ha]

/-!
Exercise 13.4. Prove that any two finite bases of the same real vector space have the
same number of vectors.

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
### Workshop 9 · Independent families and zero relations

If two different coefficient lists produce the same vector, subtracting them gives a
nontrivial expression for zero. How can we detect this in a pair?

Definition. A family is linearly independent over K when every finite linear combination
equal to zero has all coefficients zero. A relation with even one nonzero coefficient proves
dependence.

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
Lemma 13.1. Every vector in a linearly independent family is nonzero.

Proof. If one vector vanished, giving it coefficient one and every other vector coefficient
zero would produce a zero combination with a nonzero coefficient. That contradicts
independence.
-/

theorem independentNonzero {I : Type}
    (v : I → V) (h : LinearIndependent K v) (i : I) :
    v i ≠ 0 := by
  exact h.ne_zero i

/-!
Theorem 13.2. An ordered pair (u,v) is independent iff v is nonzero and no multiple of v
equals u.

Proof. An independent pair cannot contain zero or satisfy u−cv = 0. Conversely, in au+bv = 0
a nonzero a would imply u = (−b/a)v. Thus a = 0, and v ≠ 0 forces b = 0.

To solve au+bv = 0 for u, division by a requires a ≠ 0. If a vanishes instead, the remaining
equation bv = 0 forces b = 0 using the separate hypothesis v ≠ 0. Both conditions in the
criterion matter.
-/

theorem pairCriterion (w : Fin 2 → V) : LinearIndependent K w ↔
    w 1 ≠ 0 ∧ ∀ a : K, a • w 1 ≠ w 0 := by
  exact linearIndependent_fin2

/-!
Example 13.4. Show that the real vectors (1,3) and (0,2) are independent.

Calculation. The second vector is nonzero because its second entry is 2. Every multiple of
it has first coordinate zero, whereas (1,3) has first coordinate one. The pair criterion
applies.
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
Exercise 13.5. If the first member of a pair equals c times the second, prove that the pair
is dependent.

Hint. For a proportional pair use the multiplier itself as a witness.

Solution. The hypothesized scalar c witnesses a forbidden equality in the pair criterion.
Explicitly, taking coefficients 1 and −c gives zero with a nonzero first coefficient.
-/

theorem multiplePairDependent (w : Fin 2 → V) (c : K) (h : w 0 = c • w 1) :
    ¬LinearIndependent K w := by
  intro k
  exact (linearIndependent_fin2.mp k).2 c h.symm

/-!
Exercise 13.6. Show that an independent indexed family assigns distinct vectors to distinct
indices.

Hint. For repeated indices subtract one copy from the other.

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
Lemma 13.2. If x belongs to the span after adjoining y to S, write x = ay+z with z in the
old span.

Proof. Choose a finite combination representing x. Group the terms involving y and let their
combined coefficient be a. The other terms use members of S only, so their sum z lies in its
span.
-/

theorem separateNewGenerator {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S)) :
    ∃ a : K, ∃ z ∈ Submodule.span K S, x = a • y + z := by
  exact Submodule.mem_span_insert.mp h

/-!
Theorem 13.3. If x belongs to the span of S with y adjoined but lies outside the span of S,
then y belongs to the span of S with x adjoined.

Proof. Write x = ay+z with z in the old span. The coefficient a is nonzero, since otherwise
x = z. Solving gives y = a⁻¹(x−z), a combination of x and elements of S.

Collect every occurrence of y under one coefficient. If this coefficient vanished, the
remaining expression would place x in the old span. This contradiction licenses division and
identifies a vector whose replacement preserves the span.
-/

theorem exchangeGenerator {S : Set V} {x y : V}
    (h : x ∈ Submodule.span K (insert y S))
    (k : x ∉ Submodule.span K S) :
    y ∈ Submodule.span K (insert x S) := by
  exact mem_span_insert_exchange h k

/-!
Example 13.5. Recover (0,1) from the real generators (1,0) and (3,2).

Calculation. Half of the second vector has vertical coordinate 1 and horizontal coordinate
3/2. Subtracting 3/2 copies of the first gives (0,1), exhibiting the old vertical vector
after replacement.
-/

theorem replaceVerticalVector :
    ((0,1) : ℝ × ℝ) ∈ Submodule.span ℝ {(1,0),(3,2)} := by
  apply Submodule.mem_span_pair.mpr
  exact ⟨-3/2,1/2,by ext <;> norm_num⟩

/-!
Exercise 13.7. Under the exchange hypotheses, prove that adjoining x or adjoining y to S
produces the same span.

Hint. Check both directions of inclusion.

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
Exercise 13.8. Show that any independent subset S of a vector space is contained in the
range of some basis.

Hint. Ask why a maximal independent family must span.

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
Exercise 13.9. In Example 13.2 replace e₁ in the completed basis by e₂. Do u,v,e₂,e₄ still
form a basis? Recover the coefficients for a target (x,y,z,w).

Hint. The first, third and fourth coordinates each involve just one unknown weight. Use
the second coordinate last.

Solution. The new combination is (a,a+b+c,b,d), so a=x, b=z, d=w and c=y−x−z. These four
values reproduce the target. For target zero they are all zero, proving independence. Thus
this second choice also gives a basis.
-/

theorem replaceFirstBySecond (x y z w a b c d : ℝ) :
    (a = x ∧ a+b+c = y ∧ b = z ∧ d = w) ↔
      (a = x ∧ b = z ∧ c = y-x-z ∧ d = w) := by
  constructor <;> rintro ⟨p,q,r,s⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-!
Reading note. The expression insert y S adjoins a generator to a set. LinearIndepOn K id S
tests independence of the vectors of S indexed by themselves.
-/

/-!
Scope. The finite independent family has cardinality bounded by dimension. Equality is a
separate basis criterion.
-/

/-!
## 14. Bases and coordinate maps

[Read chapter 14](books/LinearAlgebra.pdf#page=69)

Prerequisites. 13 · Independence and exchange.

Fix a finite ordered basis B=(b₁,…,bₙ). For x=Σᵢ cᵢbᵢ, its coordinate column \[x\] in B
records the coefficients in that order. Existence follows from spanning. Subtracting two
expansions yields a zero relation, so independence gives uniqueness. Coordinates preserve
addition and scaling by combining expansions termwise. Reconstruction is their inverse,
making the coordinate map a linear isomorphism, meaning a reversible linear map. To pass
from B to another basis D, use the columns \[bᵢ\] in D. Multiplication then reconstructs
\[x\] in D with the same weights. This passive change alters the description while fixing x.

The coordinates of (x,y) in the basis (1,1),(1,−1) are (x+y)/2 and (x−y)/2. Substitution
recovers (x,y). In characteristic two, defined in Chapter 0, the two vectors coincide. Even
for an infinite algebraic basis a coordinate list has finite support, meaning only finitely
many weights are nonzero.

Example 14.1. In the ordered basis (1,1),(1,−1), the vector (1,1) has coordinates (1,0). The
equations are a+b=1 and a−b=1. Their sum gives a=1, and then b=0. See Figure 14.
-/

theorem f14First (a b : ℝ) :
    (a+b = 1 ∧ a-b = 1) ↔ (a = 1 ∧ b = 0) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Theorem 14.1. The coordinates of basis vector bᵢ in its own basis are 1 at i and 0
elsewhere.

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
### Problems
-/

/-!
Exercise 14.1. Find the coordinates of (3,1) in that basis. What happens when its order is
reversed?

Hint. Add the two coordinate equations. Then reverse the positions of the weights.

Solution. Solve a + b = 3 and a − b = 1 to get (2,1). Reversing the basis swaps the
coordinates to (1,2).
-/

theorem f14Order (a b : ℝ) :
    ((a+b = 3 ∧ a-b = 1) ↔ (a = 2 ∧ b = 1)) ∧
    ((a+b = 3 ∧ -a+b = 1) ↔ (a = 1 ∧ b = 2)) := by
  constructor <;> constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise 14.2. What standard coordinates correspond to weights 3 and −2 on u and v?

Hint. Sum first components and subtract the weights for the second.

Solution. The resulting coordinates are 3+(−2)=1 and 3−(−2)=5.
-/

theorem f14Rebuild : ((3 + -2, 3 - -2) : ℝ × ℝ) = (1, 5) := by
  norm_num

/-!
Exercise 14.3. Recover both oblique weights for every real pair (x,y), proving the converse
too.

Hint. Add the coordinate equations, then subtract them.

Solution. Adding gives 2a=x+y and subtracting gives 2b=x−y. Conversely the sum of the two
proposed halves is x and their difference is y.
-/

theorem f14Recover (a b x y : ℝ) :
    (a+b = x ∧ a-b = y) ↔ (a = (x+y)/2 ∧ b = (x-y)/2) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-!
Exercise 14.4. Show that agreeing in every coordinate of one basis forces equality of
vectors.

Hint. Reconstruct each vector.

Solution. Equality of all entries gives identical coordinate columns. Applying the inverse
coordinate map to them recovers the original vectors, which are therefore equal.
-/

theorem f14Agree {I E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis I ℝ E) (x y : E)
    (h : ∀ i, b.repr x i = b.repr y i) : x = y := by
  exact b.repr.injective (Finsupp.ext h)

/-!
### Workshop 11 · Bases and the uniqueness of coordinates

Why can two numbers describe a point of the plane even when the chosen axes are oblique? The
reconstruction must exist and must be unique.

Definition. A basis is a linearly independent spanning family. With a finite basis b, the
coordinates of v are the scalars cᵢ such that v equals the sum of cᵢbᵢ. The chosen order
matters.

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
Lemma 14.1. For a finite basis b and a vector v, combining the basis vectors with their
coordinates in v recovers v.

Proof. The coordinates of v encode a finite expansion of v. Extending its coefficient list
by zero at unused indices has no effect, so summing over every basis index still gives v.
-/

theorem basisReconstruction {I : Type} [Fintype I] (b : Basis I K V) (v : V) :
    ∑ i, b.repr v i • b i = v := by
  exact b.sum_repr v

/-!
Theorem 14.2. For every finite basis b of V and every v, there is exactly one coefficient
tuple c whose expansion equals v.

Proof. Existence follows from reconstruction. Given another expression, subtract the two
sums term by term. Independence forces every coefficient difference to vanish, hence the two
tuples agree at every index.

Spanning answers the existence question. Independence answers uniqueness after subtracting
two expressions. Keeping the two steps separate also diagnoses failure. A vector outside the
span has no coordinates, while a nonzero relation produces two expansions of zero.
-/

theorem uniqueCoordinateTuple {I : Type}
    [Fintype I] (b : Basis I K V) (v : V) :
    ∃! c : I → K, ∑ i, c i • b i = v := by
  refine ⟨b.equivFun v, b.sum_equivFun v, ?_⟩
  intro c h
  apply b.equivFun.symm.injective
  rw [b.equivFun_symm_apply, h, b.equivFun.symm_apply_apply]

/-!
Example 14.2. Determine all real a,b for which a(1,2)+b(1,−1) equals (4,5).

Calculation. The coordinate equations are a+b = 4 and 2a−b = 5. Adding gives 3a = 9, so a =
3 and b = 1. Substitution verifies both coordinates.
-/

theorem obliqueCoordinates (a b : ℝ) :
    a • ((1,2) : ℝ × ℝ) + b • ((1,-1) : ℝ × ℝ) = (4,5) ↔
    a = 3 ∧ b = 1 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 14.5. Find the jth coordinate of basis vector bᵢ in its own basis.

Hint. Write the coordinates of a single generator.

Solution. The coefficient list having one at i and zero elsewhere reconstructs bᵢ. Since
every basis expansion is unique, its jth entry must be one for j = i and zero otherwise.
-/

theorem coordinatesOfBasisMember {I : Type}
    [DecidableEq I] (b : Basis I K V) (i j : I) :
    b.repr (b i) j = if i = j then 1 else 0 := by
  exact b.repr_self_apply i j

/-!
Exercise 14.6. If two vectors have identical coordinates in a fixed basis, prove they are
equal.

Hint. Reconstruct the vectors from their matching lists.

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
### Workshop 12 · Dimension and the exchange bound

Could a clever choice of vectors shrink a basis from five entries to four? Exchange gives a
counting argument that works without determinants.

Definition. A space is finite-dimensional if a finite family spans it. Its dimension is the
size of any basis. A spanning family can contain unnecessary vectors, and an independent one
may still require further directions.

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
Lemma 14.2. In a finite-dimensional space, every basis indexed by a finite set I has size
dim V.

Proof. Compare two finite bases by exchanging the vectors of the first into the second.
Independent vectors consume separate positions. Reversing the comparison forces equal sizes.
Thus counting the indices of any basis yields the dimension.
-/

theorem basisSizeInvariant {I : Type} [Fintype I] (b : Basis I K V) :
    finrank K V = Fintype.card I := by
  exact finrank_eq_card_basis b

/-!
Theorem 14.3. For a finite-dimensional space, every independent list of length r has length
at most that of any spanning list of length s.

Proof. Insert the independent vectors successively into the spanning list. The next vector
is outside the span of those already inserted. By exchange one remaining original vector can
be replaced while keeping the list spanning. After s steps no original position remains, so
r ≤ s.

Here is the obstruction when r>s. After s insertions, the first s independent vectors
span V. The next one must then lie in their span, contradicting independence. This also
covers s=0 because the empty list spans only the zero space.
-/

theorem exchangeLengthBound [FiniteDimensional K V] {r s : ℕ}
    (u : Fin r → V) (v : Fin s → V) (hu : LinearIndependent K u)
    (hv : Submodule.span K (Set.range v) = ⊤) : r ≤ s := by
  simpa using hu.fintype_card_le_finrank.trans
    (finrank_le_of_span_eq_top hv)

/-!
Example 14.3. Compute the dimension of the real coordinate plane over the real field.

Calculation. The vectors (1,0) and (0,1) span by the coordinate decomposition. A zero
combination forces both coefficients to vanish, so they are independent. This basis has two
members.
-/

theorem dimensionOfPair : finrank ℝ (ℝ × ℝ) = 2 := by
  simp [finrank_prod, finrank_self]

/-!
Exercise 14.7. Prove that the space of K-valued tuples indexed by Fin d has dimension d,
including d = 0.

Hint. Count coordinate vectors.

Solution. Use the d coordinate vectors. Every tuple is the sum of these vectors weighted by
its entries. A zero combination has each coordinate zero, proving independence. For d = 0
the empty family spans the zero space.
-/

theorem coordinateDimension (d : ℕ) : finrank K (Fin d → K) = d := by
  simp

/-!
Exercise 14.8. Can four vectors in the three-dimensional real coordinate space be
independent?

Hint. Suppose all four are independent and compare their number with the dimension.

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
Scope. These are the coordinates in the same basis. The index set can be infinite.
-/

/-!
## 15. Sums and direct decompositions

[Read chapter 15](books/LinearAlgebra.pdf#page=74)

Prerequisites. 11 · Spaces and subspaces • 14 · Bases and coordinate maps.

Subspaces S,T of V have sum S+T=\{s+t | s in S, t in T\}. Their intersection contains
exactly the vectors common to both. The external direct sum consists of ordered pairs (s,t)
with componentwise operations. Adding the components maps it onto S+T. This is one-to-one
precisely when S∩T=\{0\}, in which case the sum inside V is called direct. Indeed s+t=s′+t′
gives s−s′=t′−t in the intersection. Conversely a nonzero common vector w gives w+0=0+w with
different components. In a direct sum the two component projections are linear by
uniqueness, add to the identity and kill one another’s images.

When testing independence, an entire sum of vectors can belong to the intersection even when
its individual summands do not. Keep track of which basis represents that sum.

Example 15.1. Two distinct planes through 0 in three-space meet in a line, giving 3 + 1 = 2
+ 2. Their sum has dimension at least three since one plane contains a direction outside the
other. It fills the ambient space. The dimension formula below then leaves one dimension in
common. See Figure 15.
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
Theorem 15.1. For finite-dimensional subspaces S,T, dim(S+T) + dim(S∩T) = dim S + dim T.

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
### Problems
-/

/-!
Exercise 15.1. Two subspaces of dimensions 4 and 5 span a 7-dimensional space. Is their sum
direct?

Hint. Use the dimensions to solve for the dimension of the intersection.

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
Exercise 15.2. In ℝ³, intersect the coordinate planes x=0 and z=0. Give a parameterization.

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
Exercise 15.3. When S∩T=\{0\}, prove equality of both components from equality of two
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
Exercise 15.4. Let P be a linear projection, so P(Px)=Px. Show that x−Px is killed by P.

Hint. Apply P to the difference.

Solution. Linearity gives P(x−Px)=Px−P(Px). Idempotence reduces this to Px−Px=0.
-/

theorem f15Projection {E : Type} [AddCommGroup E] [Module ℝ E]
    (P : E →ₗ[ℝ] E) (h : ∀ x, P (P x) = P x) (x : E) :
    P (x - P x) = 0 := by
  rw [map_sub, h, sub_self]

/-!
### Workshop 13 · Sums and uniqueness of components

If a vector is assembled from two allowed directions, can a different choice of parts give
the same total? The overlap controls the answer.

Definition. The sum S+T consists of vectors s+t with s in S and t in T. It is direct,
written S ⊕ T, when each such decomposition is unique. The sum need not equal V.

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
Lemma 15.1. For subspaces S,T, a vector z lies in their sum exactly when z = s+t for
suitable s in S and t in T.

Proof. Sums of this form contain zero and are closed under addition and scaling by
regrouping components. They contain both subspaces and lie in every subspace containing
both. Thus they form the smallest common containing subspace.
-/

theorem membershipInSum (S T : Submodule K V) (z : V) :
    z ∈ S ⊔ T ↔ ∃ s ∈ S, ∃ t ∈ T, s+t = z := by
  exact Submodule.mem_sup

/-!
Theorem 15.2. If S and T intersect trivially, equal sums s+t = u+v with s,u in S and t,v in
T have identical components.

Proof. Rearrange to get s−u = v−t. The left side lies in S, the right side in T. Their
common value must be zero. Thus s = u, and cancellation gives t = v.

Transfer all S terms to one side and all T terms to the other. The difference s₁−s₂ belongs
to S by subtraction and to T by equality with t₂−t₁. Uniqueness reduces to analyzing just
this one vector.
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
Example 15.2. Verify that a real pair (x,y) has exactly the axis components (x,0) and (0,y).

Calculation. Writing a proposed decomposition as (a,0)+(0,b) gives (a,b). Equality with
(x,y) forces a = x and b = y. Conversely those two choices give the required pair.
-/

theorem coordinateAxisSplit (a b x y : ℝ) :
    (a,0) + (0,b) = (x,y) ↔ a = x ∧ b = y := by
  simp [Prod.ext_iff]

/-!
Exercise 15.5. If any two equal S+T decompositions have equal first components, prove that S
and T intersect trivially.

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
Exercise 15.6. Express any real pair (x,y) as (a,a)+(b,−b) and establish uniqueness of the
two coefficients.

Hint. Split the pair along the two diagonals.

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
### Workshop 14 · Counting dimensions in a sum

Two three-dimensional subspaces can span fewer than six dimensions. How much does their
intersection reduce the number of independent directions available?

Definition. For subspaces S,T the intersection S ∩ T collects common directions. The sum S+T
is generated by both together. The dimension formula compensates for counting common
directions twice.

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
Lemma 15.2. Every subspace S of a finite-dimensional V has dimension at most dim V.

Proof. A basis of S remains linearly independent when its vectors are viewed in V. Comparing
this independent family with a basis of V gives the bound.
-/

theorem subspaceDimensionBound [FiniteDimensional K V] (S : Submodule K V) :
    finrank K S ≤ finrank K V := by
  exact S.finrank_le

/-!
Theorem 15.3. For finite-dimensional subspaces S,T, the dimensions of their sum and
intersection add up to dim S + dim T.

Proof. Theorem 15.1 counts basis vectors. We can also count the redundancy in adding a
pair. Choose bases of S and T. Placing their vectors in separate slots gives a basis of
S×T, since the two coordinates can be expanded independently. Each pair (s,t) gives s+t
in S+T, and every vector of S+T occurs.

The pairs giving zero are exactly (x,−x) for x in S∩T. A basis of S∩T gives a basis of
these pairs by placing each basis vector in the first slot and its negative in the
second. Extend this list to a basis of S×T. The sums from the added pairs span S+T
because the original pairs contribute zero. A relation among those sums would make a
combination of added pairs a zero-sum pair. Uniqueness of coordinates forces all its
added coefficients to vanish. Counting the two groups gives the formula. This is the
mechanism behind Theorem 17.1.
-/

theorem dimensionOfSubspaceSum (S T : Submodule K V)
    [FiniteDimensional K S] [FiniteDimensional K T] :
    finrank K ↥(S ⊔ T) + finrank K ↥(S ⊓ T) =
      finrank K S + finrank K T := by
  exact S.finrank_sup_add_finrank_inf_eq T

/-!
Example 15.3. Subspaces of dimensions 4 and 5 in a finite-dimensional space have a sum of
dimension 7. Find the dimension of their intersection.

Calculation. Insert the three known dimensions into the sum formula. The unknown d satisfies
7+d = 4+5 = 9. Thus exactly two dimensions are shared.
-/

theorem intersectionFromDimensions [FiniteDimensional K V]
    (S T : Submodule K V)
    (h : finrank K S = 4) (k : finrank K T = 5)
    (s : finrank K ↥(S ⊔ T) = 7) : finrank K ↥(S ⊓ T) = 2 := by
  have e := dimensionOfSubspaceSum S T
  omega

/-!
Exercise 15.7. If two subspaces of finite-dimensional V are complementary, show their
dimensions add up to dim V.

Hint. Set the intersection dimension to zero.

Solution. Complementarity gives S+T = V and S ∩ T = \{0\}. The latter has dimension zero.
Substituting these identities into the dimension formula leaves only the dimension of V on
the left.
-/

theorem complementaryDimensions [FiniteDimensional K V]
    (S T : Submodule K V) (h : IsCompl S T) :
    finrank K S + finrank K T = finrank K V := by
  exact Submodule.finrank_add_eq_of_isCompl h

/-!
Exercise 15.8. If S lies in finite-dimensional T and the two subspaces have equal dimension,
prove S = T.

Hint. Extend the smaller basis inside the larger subspace.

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
Scope. Only the summands need finite dimension. The ambient vector space may be
infinite-dimensional.
-/

/-!
## 16. Linear maps and fibers

[Read chapter 16](books/LinearAlgebra.pdf#page=79)

Prerequisites. 11 · Spaces and subspaces • 12 · Generating sets and span.

A map f from V to W is linear over K if f(ax+by)=af(x)+bf(y) for every pair of vectors and
scalars. It sends zero to zero by choosing both scalars zero. Repeated application shows
that f carries every finite combination to the same combination of images. Thus prescribing
images on a basis defines a unique linear map by expansion. A composition of linear maps
preserves combinations, since each map passes the weights through unchanged. Evaluation p ↦
p(t) at a fixed scalar t is linear because polynomial sums and multiples evaluate pointwise.

Let S swap two coordinates and T double the first one. At (1,0), ST returns (0,2) and TS
returns (0,1). Addition of maps commutes, but composition need not.

Example 16.1. For f(x,y) = x + y, points (3,0) and (1,2) differ by the kernel vector (2,−2).
Both points give the same reading 3. Subtract coordinates separately and observe that
2+(−2)=0. See Figure 16.
-/

theorem f16Two :
    (3 : ℝ) + 0 = 1 + 2 ∧ ((3, 0) : ℝ × ℝ) - (1, 2) = (2, -2) ∧
      (2 : ℝ) + -2 = 0 := by
  norm_num [Prod.ext_iff]

/-!
Theorem 16.1. For a linear map f, f(x) = f(y) iff x − y belongs to its kernel.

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
Lemma 16.1. A point y is in the fiber of f(x) exactly when y=x+k for some k in the kernel of
f.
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
### Problems
-/

/-!
Exercise 16.1. Describe every polynomial of degree at most two mapped to 4 by evaluation at
0.

Hint. Only the constant coefficient survives at zero.

Solution. The constant term must be 4. Thus the fiber is 4 + at + bt², a translate of the
span of t and t².
-/

theorem f16Constant (c a b : ℝ) :
    c + a*0 + b*0^2 = 4 ↔ c = 4 := by
  simp

/-!
Exercise 16.2. Parameterize the fiber x+y=3 over ℝ.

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
Exercise 16.3. Prove that a linear map respects a combination of two terms.

Hint. Separate the sum before moving the scalars.

Solution. Applying additivity gives f(ax)+f(by). Homogeneity turns this into af(x)+bf(y).
-/

theorem f16TwoTerms {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G) (a b : ℝ) (x y : E) :
    f (a • x + b • y) = a • f x + b • f y := by
  rw [map_add, map_smul, map_smul]

/-!
Exercise 16.4. Prove that f is injective exactly when its kernel is the zero subspace.

Hint. Compare x to zero in one direction, and x−y to zero in the other.

Solution. If f is injective, f(x)=0=f(0) forces x=0. Conversely f(x)=f(y) puts x−y in the
kernel. A zero kernel implies x−y=0 and x=y.
-/

theorem f16Test {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G) :
    Function.Injective f ↔ LinearMap.ker f = ⊥ := by
  exact LinearMap.ker_eq_bot.symm

/-!
### Workshop 15 · Linear maps from prescribed values

How many values must we specify to define a linear map on the whole space? A basis lets us
assign outputs freely and recover every remaining value.

Definition. A map T from V to W over the same field K is linear if T(u+v) = T(u)+T(v) and
T(av) = aT(v). It consequently preserves every finite linear combination.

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
Lemma 16.2. For a linear map T, scalars a,b and vectors u,v, prove T(au+bv) = aT(u)+bT(v).

Proof. First apply additivity to separate the two terms. Each image of a scaled vector then
becomes its scalar times the corresponding image by homogeneity.
-/

theorem imageOfCombination (T : V →ₗ[K] W) (a b : K) (u v : V) :
    T (a • u+b • v) = a • T u+b • T v := by
  rw [map_add, map_smul, map_smul]

/-!
Theorem 16.2. Given a basis b of V and arbitrary target values wᵢ in W, there is exactly one
linear map T with T(bᵢ) = wᵢ for all i.

Proof. Expand each input in b and replace each bᵢ by wᵢ with the same coefficient. Unique
coordinates make this unambiguous. Adding or scaling inputs adds or scales coefficients, so
the resulting map is linear. Any linear map with those prescribed images must give the same
expansion.

A vector can have several expressions in a spanning family. A basis removes that ambiguity.
Use its unique coefficients for the proposed images too. Additivity and scalar compatibility
then follow from the corresponding rules for combining coefficient lists.
-/

theorem extendFromBasis {I : Type} (b : Basis I K V) (w : I → W) :
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i := by
  refine ⟨b.constr K w, b.constr_basis K w, ?_⟩
  intro T h
  apply b.ext
  intro i
  rw [h, b.constr_basis]

/-!
Example 16.2. A real linear functional T satisfies T(1,0) = 4 and T(0,1) = −1. Compute
T(2,−3).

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
Exercise 16.5. Can any real linear map from ℝ to ℝ satisfy T(x) = x+2 for every x?

Hint. Compare T(0+0) with T(0)+T(0), then test the proposed formula at zero.

Solution. Every linear map takes zero to zero, since applying additivity to 0+0 gives T(0) =
T(0)+T(0). The proposed rule takes zero to 2, making it impossible.
-/

theorem translationNotLinear : ¬∃ T : ℝ →ₗ[ℝ] ℝ, ∀ x, T x = x+2 := by
  rintro ⟨T,h⟩
  have e := h 0
  norm_num at e

/-!
Exercise 16.6. If w = 3u−v in a real vector space, prove T(w) = 3T(u)−T(v) for every real
linear functional T.

Hint. Apply linearity to the relation linking the third input to the first two.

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
### Workshop 16 · Algebra of linear maps

Adding two maps and composing them are different operations. When are these operations
defined, and how does distribution connect them?

Definition. Linear maps V → W form a vector space under pointwise operations. Composition ST
means first T then S, requiring the codomain of T to match the domain of S. An endomorphism
has the same domain and codomain.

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
Lemma 16.3. Given maps T,R from V to W and scalars a,b, compute the value of aT+bR at v.

Proof. Scaling a map scales each output, and adding maps adds their outputs at the same
input. Evaluation therefore gives aT(v)+bR(v) by the pointwise definitions.
-/

theorem mapCombinationValue (T R : V →ₗ[K] W) (a b : K) (v : V) :
    (a • T+b • R) v = a • T v+b • R v := by
  rfl

/-!
Theorem 16.3. Composing a linear combination of T and R with a linear map S on the left
gives the same linear combination of the composites.

Proof. At v the left side equals S(aT(v)+bR(v)). Linearity of S turns this into
aS(T(v))+bS(R(v)). This is the right side evaluated at the same arbitrary v, proving
equality.

The outside map receives a linear combination of output vectors. Its own linearity moves
each scalar through the map. This explains why one cannot assume arbitrary nonlinear
postcomposition has the same distribution property.
-/

theorem compositionDistributes (S : W →ₗ[K] U) (T R : V →ₗ[K] W) (a b : K) :
    S.comp (a • T+b • R) = a • S.comp T+b • S.comp R := by
  apply LinearMap.ext
  intro v
  simp [map_add, map_smul]

/-!
Example 16.3. Combine the first and second coordinate maps on the real plane with weights 2
and −3. Evaluate the result at (4,1).

Calculation. The first map returns 4 and the second returns 1. Weighting their values gives
2·4−3·1 = 5, which equals evaluating the combined linear map.
-/

theorem weightedCoordinates : ((2:ℝ) • LinearMap.fst ℝ ℝ ℝ +
    (-3:ℝ) • LinearMap.snd ℝ ℝ ℝ) (4,1) = 5 := by
  norm_num

/-!
Exercise 16.7. For real plane maps D(x,y) = (2x,y) and P(x,y) = (y,x), prove DP and PD
differ at (1,0).

Hint. Compare the two orders at (1,0).

Solution. Applying P first gives (0,1), which D fixes. Applying D first gives (2,0), which P
sends to (0,2). The second coordinates differ, so these two values are distinct.
-/

theorem swapScaleOrder : let D := fun p : ℝ × ℝ => (2*p.1,p.2)
    let P := fun p : ℝ × ℝ => (p.2,p.1)
    D (P (1,0)) ≠ P (D (1,0)) := by
  norm_num

/-!
Exercise 16.8. Prove that composing three linear endomorphisms in a fixed order is
independent of the grouping.

Hint. Expand the composite at an arbitrary input.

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
### Workshop 17 · Kernels, ranges and solution sets

A system may have many solutions, yet the difference of any two solves a single homogeneous
system. How much does that homogeneous system explain?

Definition. The kernel of a linear map T is the subspace of inputs sent to zero. Its range
is the subspace of actual outputs. Injectivity means equal outputs imply equal inputs.
Surjectivity means every target is attained.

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
Lemma 16.4. For a linear map T and vectors x,y, show T(x) = T(y) iff x−y belongs to ker T.

Proof. The difference x−y belongs to the kernel precisely when T(x−y) vanishes. By linearity
this value is T(x)−T(y). A difference is zero exactly when its two terms agree.
-/

theorem sameImageDifference (T : V →ₗ[K] W) (x y : V) :
    T x = T y ↔ x-y ∈ T.ker := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-!
Theorem 16.4. A linear map T is injective exactly when its kernel contains only the zero
vector.

Proof. If T is injective and T(x) = 0 = T(0), then x = 0. Conversely, if only zero lies in
the kernel, equal images imply x−y lies in the kernel. Thus x−y = 0 and x = y.

Begin with two solutions of T(x) = y. Their difference lies in the kernel. Conversely,
adding any kernel vector to one solution preserves its image. This gives a complete
description of each nonempty solution set as a translated kernel.
-/

theorem injectiveKernelCriterion (T : V →ₗ[K] W) :
    Function.Injective T ↔ T.ker = ⊥ := by
  exact LinearMap.ker_eq_bot.symm

/-!
Example 16.4. Which points (x,y) lie in the kernel of the first-coordinate projection on the
real plane?

Calculation. The projection returns x, so its value is zero precisely when x = 0. The value
of y is unrestricted. The kernel is therefore the entire second coordinate axis.
-/

theorem projectionKernel (x y : ℝ) :
    (x,y) ∈ (LinearMap.fst ℝ ℝ ℝ).ker ↔ x = 0 := by
  rw [LinearMap.mem_ker, LinearMap.fst_apply]

/-!
Exercise 16.9. Show that a linear map T is surjective iff its range is the whole target.

Hint. First prove the range statement by choosing a preimage.

Solution. By definition a target vector belongs to the range precisely when some input maps
to it. Requiring that for every target is equivalent to saying the range has all possible
members.
-/

theorem surjectiveRangeCriterion (T : V →ₗ[K] W) :
    Function.Surjective T ↔ T.range = ⊤ := by
  exact LinearMap.range_eq_top.symm

/-!
Exercise 16.10. For composable linear maps T and S, prove that the range of T lies in the
kernel of S iff ST is the zero map.

Hint. Translate membership of an intermediate output in a kernel into a composition
equation.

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
### Workshop 18 · Products and paired measurements

Two sensors report different linear measurements of the same signal. Which inputs remain
invisible once we observe both readings together?

Definition. The product W × U has coordinatewise vector operations. Linear maps f and g from
V define a paired map x ↦ (f(x),g(x)). Its two outputs can be recovered by coordinate
projections.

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
Lemma 16.5. The first and second projections of the paired map x ↦ (f(x),g(x)) recover f and
g, respectively.

Proof. Evaluate the paired map at x. Applying the first projection gives f(x), while
applying the second gives g(x). These pointwise identities hold for every x and therefore
identify the composites.
-/

theorem pairRecovery (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    (LinearMap.fst K W U).comp (f.prod g) = f ∧
    (LinearMap.snd K W U).comp (f.prod g) = g := by
  exact ⟨f.fst_prod g, f.snd_prod g⟩

/-!
Theorem 16.5. The kernel of the paired map (f,g) is the intersection of the individual
kernels.

Proof. For any x, the pair (f(x),g(x)) vanishes exactly when f(x) and g(x) both vanish. This
is precisely membership of x in both kernels. Thus the two subspaces have identical members.

The zero vector in W × U is (0,0). Requiring both entries to vanish restricts the allowed
inputs to a common part of two kernels. An input seen by even one sensor cannot belong to
this intersection.
-/

theorem pairKernel (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g := by
  exact LinearMap.ker_prod f g

/-!
Example 16.5. Determine the real inputs (x,y) invisible to both measurements x+2y and 3x−y.

Calculation. The second equation forces y = 3x. Substituting into the first gives 7x = 0, so
x and y vanish. The zero input indeed produces two zero outputs.
-/

theorem pairSensorPlane
    (x y : ℝ) : (x+2*y = 0 ∧ 3*x-y = 0) ↔ x = 0 ∧ y = 0 := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

/-!
Exercise 16.11. For finite-dimensional V,W, prove dim(V × W) = dim V + dim W.

Hint. Use basis vectors placed separately in each factor.

Solution. Choose a basis in each factor. Embed the first as vectors (v,0) and the second as
(0,w). Together they span by adding the two components. Projecting any relation onto each
factor proves independence.
-/

theorem pairDimension [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V × W) = finrank K V + finrank K W := by
  exact Module.finrank_prod

/-!
Exercise 16.12. Suppose f is injective. Prove that the paired map (f,g) is injective for
every linear map g with the same domain.

Hint. Look at the first component alone.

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
Scope. Taking a difference describes a fiber over any attained value, without choosing
coordinates.
-/

/-!
## 17. Rank and nullity

[Read chapter 17](books/LinearAlgebra.pdf#page=87)

Prerequisites. 13 · Independence and exchange • 16 · Linear maps and fibers.

For f from finite-dimensional V into W, define rank as dim(im f) and nullity as dim(ker f).
The dimension of a subspace cannot exceed that of its ambient space by the independence
bound. A proper subspace has strictly smaller dimension because appending any vector outside
it extends its basis to a longer independent family. Thus if V and W have the same finite
dimension, the image fills W exactly when it has dimension dim V. A linear bijection is an
isomorphism. Its inverse respects combinations since the unique preimage of af(x)+bf(y) is
ax+by.

Return to the opening question. If a matrix with five rows and eight columns has rank r,
then r≤5 and its kernel has dimension 8−r≥3. A target outside the image gives no solution.
Every attainable target gives a translate of that kernel. Thus a consistent system has
infinitely many real solutions, or q raised to the power 8−r over a field with q elements.

Example 17.1. The map (x,y,z) ↦ (x+y,z) is onto and has kernel spanned by (1,−1,0). Thus 2 +
1 = 3. The pair (a,b) has preimage (a,0,b). An input maps to zero precisely when y=−x and
z=0. Taking x as the parameter gives the stated generator.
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
Theorem 17.1. For linear f from finite-dimensional V over K, dim(im f) + dim(ker f) = dim V.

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
Lemma 17.1. Every linear map from eight real coordinates to five has a kernel of
dimension at least three. No consistency assumption is needed.

Proof. Its image is a subspace of a five-dimensional space, so its rank is at most five.
By Theorem 17.1, the rank and the dimension of the kernel add to eight. Even if the rank
is as large as possible, three dimensions remain in the kernel.
-/

theorem invisibleDirections (T : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) :
    3 ≤ finrank ℝ T.ker := by
  have h := T.range.finrank_le
  have e := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h e
  omega

/-!
Theorem 17.2. Let T map K⁸ linearly to K⁵ with rank r. Suppose T(p)=b. Then the kernel has
dimension at least three, and the solutions of T(x)=b are in bijection with the tuples in
K of length 8−r.

Proof. The image is a subspace of K⁵, so r≤5. Theorem 17.1 gives dim(ker T)=8−r≥3. By
Lemma 16.1, subtracting p takes each solution into the kernel. Conversely every kernel
vector z gives a solution z+p. These operations undo each other. Choose a basis of the
kernel and take coordinates as in Chapter 14. This second bijection gives exactly 8−r
parameters, each independently chosen from K.

Reading note. The original system and the homogeneous system share the same directions of
motion. Only the homogeneous system is guaranteed to contain zero. The Lean proof builds a
bijection of sets, so it does not assume the solution set is a vector space.
-/

theorem fiveByEightFiber {K : Type} [Field K]
    (T : (Fin 8 → K) →ₗ[K] (Fin 5 → K)) (b : Fin 5 → K)
    (p : Fin 8 → K) (hp : T p = b) :
    3 ≤ finrank K T.ker ∧
      Nonempty ({x // T x = b} ≃ (Fin (8 - finrank K T.range) → K)) := by
  have e := T.finrank_range_add_finrank_ker
  have r := T.range.finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at e r
  refine ⟨by omega, ?_⟩
  let translate : {x // T x = b} ≃ T.ker :=
    { toFun := fun x => ⟨x.1 - p, by rw [LinearMap.mem_ker, map_sub, x.2, hp, sub_self]⟩
      invFun := fun z => ⟨z.1 + p, by rw [map_add, LinearMap.mem_ker.mp z.2, zero_add, hp]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 p)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right z.1 p) }
  have d : 8 - finrank K T.range = finrank K T.ker := by omega
  rw [d]
  exact ⟨translate.trans (Module.finBasis K T.ker).equivFun.toEquiv⟩

/-!
Theorem 17.3. For T as in Theorem 17.2, a target outside the image has no preimages. If K
is a field with q elements and the target lies in the image, the number of solutions is q
raised to the power 8−r.

Proof. An input x with T(x)=b would itself witness membership of b in the image. For an
attainable b choose a preimage p. There are q choices for each coordinate in Theorem 17.2,
giving the stated product. Over the reals, varying the first coordinate alone already
gives infinitely many solutions.
-/

theorem fiveByEightCount {K : Type} [Field K] [Fintype K]
    (T : (Fin 8 → K) →ₗ[K] (Fin 5 → K)) (b : Fin 5 → K)
    (p : Fin 8 → K) (hp : T p = b) :
    Nat.card {x // T x = b} = (Fintype.card K) ^ (8 - finrank K T.range) := by
  obtain ⟨e⟩ := (fiveByEightFiber T b p hp).2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem fiveByEightOutside {K : Type} [Field K]
    (T : (Fin 8 → K) →ₗ[K] (Fin 5 → K)) (b : Fin 5 → K) (h : b ∉ T.range) :
    ¬ ∃ x, T x = b := by
  exact h

/-!
Example 17.2. For the map (x,y,z) ↦ (x+y,z), describe the fiber over any (a,b) directly.
Compare the direction of this fiber with the kernel in Example 17.1.

Calculation. Write y=t. The other coordinates must be x=a−t and z=b. In the reverse
direction, substitution sends every such triple to (a,b). The difference from (a,0,b) is t
times (−1,1,0), the negative of the kernel generator. The target moves the line without
rotating it.
-/

theorem translatedKernelFiber (a b x y z : ℝ) :
    (x+y = a ∧ z = b) ↔ ∃ t : ℝ, x = a-t ∧ y = t ∧ z = b := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨y,by linarith,rfl,k⟩
  · rintro ⟨t,rfl,rfl,rfl⟩
    exact ⟨by ring,rfl⟩

/-!
### Problems
-/

/-!
Exercise 17.1. Let A be a 5 by 8 matrix of rank 4 over K, acting from K⁸ to K⁵. How many
free parameters occur in a consistent system Ax=b?

Hint. Subtract the rank from the number of columns. Keep the consistency condition separate.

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
Exercise 17.2. A linear map from ℝ⁷ to ℝ⁵ has nullity 3. Find its rank.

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
Exercise 17.3. Can any linear map from ℝ⁵ into ℝ³ be injective?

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
Exercise 17.4. For a linear endomorphism in finite dimension, prove that injectivity and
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
### Workshop 19 · How many inputs give the same reading?

An instrument accepts eight input coordinates but its readings use only five independent
directions. How many independent changes of input could be invisible?

Definition. A fiber over b is the set of inputs mapped to b. Once a point p in this set is
known, every other point differs from p by a kernel vector, since T(x−p)=b−b=0.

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
Lemma 17.2. For a linear map with finite-dimensional domain, the rank is at most the
dimension of that domain.

Proof. Map a basis of V into the target. Its images span the range since every input is a
combination of the basis vectors. An independent basis of the range can be no longer than
this spanning family.
-/

theorem rankBoundInput [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K T.range ≤ finrank K V := by
  exact T.finrank_range_le

/-!
Theorem 17.4. Every attainable output of a real linear map T from eight coordinates to
five has a whole line of distinct preimages. More precisely, for each input p there is an
injective function g from ℝ to the input space with T(g(t))=T(p) for every t.

Proof. If T were injective, the images of eight independent coordinate vectors would be
independent in dimension five. Choose u≠v with T(u)=T(v). Their difference d=u−v is
nonzero and T(d)=0. Put g(t)=p+td. Linearity gives T(g(t))=T(p). If g(t)=g(s),
cancellation gives (t−s)d=0. As d≠0, we get t=s. The line lies inside a fiber with at
least three free directions by Lemma 17.1. An output outside the image still has no
preimage.
-/

theorem lineOfSolutions (T : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) (p : Fin 8 → ℝ) :
    ∃ g : ℝ → Fin 8 → ℝ, Function.Injective g ∧ ∀ t, T (g t) = T p := by
  have h : ¬ Function.Injective T := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    simp at e
  have bad : ∃ u v, T u = T v ∧ u ≠ v := by
    by_contra! hin
    apply h
    intro u v huv
    exact hin u v huv
  obtain ⟨u,v,he,hn⟩ := bad
  refine ⟨fun t => p + t • (u-v), ?_, ?_⟩
  · intro a b hab
    have e : (a-b) • (u-v) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hn))
  · intro t
    simp [map_sub, he]

/-!
Example 17.3. A linear map from eight real input coordinates to six real output coordinates
has rank 5. Find its nullity.

Calculation. The coordinate domain has dimension 8. Rank–nullity therefore gives 5 plus the
kernel dimension equal to 8. Exactly three independent directions of input variation are
lost.
-/

theorem fiveFromEight (T : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (h : finrank ℝ T.range = 5) : finrank ℝ T.ker = 3 := by
  have e := rankNullity T
  rw [h, coordinateDimension] at e
  omega

/-!
Exercise 17.5. Prove that no linear map from real three-space to the real coordinate plane
can be injective.

Hint. Compare domain and range dimensions.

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
Exercise 17.6. Use T(x,y,z)=(x+y,0). Give the full solution set of T(x,y,z)=(a,b).
Explain why a two-dimensional kernel alone cannot decide consistency.

Hint. Inspect the second coordinate before introducing any parameters.

Solution. The second coordinate forces b=0. When this holds, take y=s and z=t freely,
then x=a−s. Conversely these triples all map to (a,0). The same map with the same kernel
misses every (a,b) with b≠0.
-/

theorem flatSensor (a b x y z : ℝ) :
    ((x+y,(0 : ℝ)) = (a,b)) ↔
      b=0 ∧ ∃ s t : ℝ, (x,y,z) = (a-s,s,t) := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := Prod.mk.inj h
    exact ⟨v.symm, y, z, by rw [← u, add_sub_cancel_right]⟩
  · rintro ⟨rfl,s,t,h⟩
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2.1, sub_add_cancel]


end

/-!
Lemma 17.3. For every linear map T and every input p, there is a bijection from the fiber
over T(p) to the kernel of T.

Proof. Send x to x−p. Since T(x)=T(p), linearity gives T(x−p)=0. In the reverse direction send
a kernel vector z to z+p. Its image is 0+T(p), the required reading. Subtracting and adding
the same p in either order restores the input. The maps are inverses even if the kernel
consists only of zero.
-/

theorem nonemptyFiberKernel {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) (p : V) :
    Nonempty ({x : V // T x = T p} ≃ T.ker) := by
  refine ⟨{
    toFun := fun x => ⟨x.val - p, ?_⟩
    invFun := fun z => ⟨z.val + p, ?_⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel x.val p)
    right_inv := fun z => Subtype.ext (add_sub_cancel_right z.val p) }⟩
  · rw [LinearMap.mem_ker, map_sub, x.property, sub_self]
  · rw [map_add, LinearMap.mem_ker.mp z.property, zero_add]

/-!
Theorem 17.5. Let K be a field with q elements and let T map Kⁿ linearly into Kᵐ with rank r. Each
attainable reading comes from exactly q^(n−r) inputs.

Proof. By Lemma 17.3 it suffices to count vectors in the kernel. By Theorem 17.1,
its dimension is n−r. Choose a basis. For each of its n−r vectors the coefficient can be any of the
q scalars, independently. Uniqueness of coordinates prevents double counting. If n=r the
empty coefficient list gives exactly one solution, as q⁰=1 predicts.
-/

theorem finiteFiberCount {K : Type} [Field K] [Fintype K] {n m : ℕ}
    (T : (Fin n → K) →ₗ[K] (Fin m → K)) (p : Fin n → K) :
    Nat.card {x // T x = T p} =
      Fintype.card K ^ (n - finrank K T.range) := by
  classical
  obtain ⟨e⟩ := nonemptyFiberKernel T p
  have h := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K),
    show n - finrank K T.range = finrank K T.ker by omega]

/-!
Example 17.4. A binary instrument has eight input bits and five output bits. Its linear
map has rank four. How many different inputs give one fixed attainable reading?

Calculation. Each free coordinate has two choices. Counting from the input side,
Theorem 17.5 gives 2^(8−4)=16 inputs. Five output bits can display 32 patterns,
but the rank limits which patterns occur. The multiplicity formula applies only to
readings known to occur.
-/

theorem binaryFiberCount {K : Type} [Field K] [Fintype K]
    (T : (Fin 8 → K) →ₗ[K] (Fin 5 → K)) (p : Fin 8 → K)
    (h : finrank K T.range = 4) (q : Fintype.card K = 2) :
    Nat.card {x // T x = T p} = 16 := by
  rw [finiteFiberCount T p, h, q]
  norm_num

/-!
Reading note. The expressions finrank K T.range and finrank K T.ker count the output and
invisible directions. Mathlib requires finite dimension of the domain for this identity.
The subtype \{x // T x = T p\} pairs each input with a proof of its reading. The equivalence
symbol ≃ records a bijection. Nat.card counts the elements in the finite case.
-/

/-!
Scope. Theorem 17.1 only requires a finite-dimensional source. Theorems 17.2–17.4
treat five outputs and eight inputs. Lemma 17.3 identifies each nonempty fiber with the
kernel even in infinite dimension. Theorem 17.5 counts its elements for arbitrary finite
coordinate dimensions over a finite field. Always check consistency first.
-/

/-!
## 18. Four subspaces and products

[Read chapter 18](books/LinearAlgebra.pdf#page=93)

Prerequisites. 7 · Products and transposes • 17 · Rank and nullity.

The four spaces of A are its column space im A, row space im Aᵀ, right nullspace ker A, and
left nullspace ker Aᵀ. Row reduction preserves the row space since each old row is a
combination of the new ones and conversely. In RREF the nonzero rows are independent by
their pivot columns. Those pivot columns are distinct coordinate columns spanning all
reduced columns. Invertible row operations preserve every column relation, so row and column
ranks both equal the pivot count. A rank factorization A=CR uses independent columns of A as
a basis matrix C and records the coordinates of every column in R.

For a real matrix A, Ax=0 means x is orthogonal to every row. Likewise Aᵀy=0 means y is
orthogonal to every column. Taking orthogonal complements in finite dimension pairs the
kernel with the row space and the left kernel with the column space. Chapters 32 and 35
explain the orthogonality and its use for residuals.

Example 18.1. On the plane let A and B be orthogonal projections onto the first and second
axes, respectively. Both have rank one, yet AB has rank zero. Each projection keeps one
coordinate and kills the other. Whatever survives B lies on the second axis, which A kills.
See Figure 18.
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
Theorem 18.1. For compatible finite matrices over K, rank(AB) ≤ min(rank A, rank B).

Proof. Let B map into Kⁿ and A act on Kⁿ. By definition rank(AB)=dim(im(AB)). This image is
contained in im A, giving rank(AB) ≤ rank A. It is also A(im B), generated by applying A to
a basis of im B. Thus rank(AB) ≤ rank B. The next question is how much dimension the
product can lose. The answer depends on which outputs of B land in the kernel of A.
-/

section
variable {K : Type} [Field K]
variable {m n p : Type} [Fintype n] [Fintype p]

theorem productRank (A : Matrix m n K) (B : Matrix n p K) :
    (A*B).rank ≤ min A.rank B.rank := by
  exact le_min (Matrix.rank_mul_le_left A B) (Matrix.rank_mul_le_right A B)

end

/-!
Lemma 18.1. The image of A after B is A applied to the image of B. It is contained in the
image of A.

Proof. If z=A(Bx), put y=Bx. Then y belongs to the image of B and z=Ay. Conversely if y is
in that image, choose x with y=Bx and substitute in z=Ay. For containment, the intermediate
value y itself witnesses that z belongs to the image of A.
-/

theorem rangeOfProduct {K U V W : Type} [Field K] [AddCommGroup U]
    [AddCommGroup V] [AddCommGroup W] [Module K U] [Module K V] [Module K W]
    (B : U →ₗ[K] V) (A : V →ₗ[K] W) :
    (A.comp B).range = B.range.map A ∧ (A.comp B).range ≤ A.range :=
  ⟨LinearMap.range_comp B A, LinearMap.range_comp_le_range B A⟩

/-!
Theorem 18.2. For linear maps B from U into V and A from V into W between finite-dimensional
spaces, rank A + rank B ≤ dim V + rank(AB). This is Sylvester’s rank inequality.

Proof. Restrict A to the image of B. Its image is the image of AB by the preceding lemma.
Its kernel is the intersection of the image of B with the kernel of A, viewed inside the
image of B. The inclusion of this intersection in ker A is injective. Rank–nullity on the
restriction bounds rank B by rank(AB)+dim ker A. Substitute dim ker A = dim V−rank A and
rearrange.
-/

theorem sylvesterRankBound {K U V W : Type} [Field K] [AddCommGroup U]
    [AddCommGroup V] [AddCommGroup W] [Module K U] [Module K V] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (B : U →ₗ[K] V) (A : V →ₗ[K] W) :
    finrank K A.range + finrank K B.range ≤
      finrank K V + finrank K (A.comp B).range := by
  let R := A.comp B.range.subtype
  have hr : R.range = (A.comp B).range := by
    simp [R, LinearMap.range_comp]
  let i : R.ker →ₗ[K] A.ker :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective i :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : A.ker => (z : V)) h))
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have e := R.finrank_range_add_finrank_ker
  rw [hr] at e
  have f := A.finrank_range_add_finrank_ker
  omega

/-!
Theorem 18.3. Suppose A has n rows and B has n columns. If B has rank n, then
rank(BA)=rank A.

Proof. By Theorem 18.1 the rank cannot increase. For the opposite inequality, apply
Theorem 18.2 with B acting last. It gives n+rank A≤n+rank(BA). Cancelling n proves
equality. Geometrically, B is injective by rank–nullity. Thus a relation among the columns
of BA holds exactly when the same coefficients give a relation among the columns of A.

Reading note. Check the side on which B acts. The argument needs full column rank for a
left multiplier. A full row rank matrix can still lose information when it has more
columns than rows. Projection of the plane onto the first coordinate kills the entire
second axis.
-/

theorem fullColumnRankPreserves {K : Type} [Field K] {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) K) (A : Matrix (Fin n) (Fin p) K)
    (h : B.rank = n) : (B*A).rank = A.rank := by
  have lower := Matrix.rank_mul_ge B A
  have upper := Matrix.rank_mul_le_right B A
  rw [Fintype.card_fin] at lower
  omega

/-!
### Problems
-/

/-!
Exercise 18.1. For real matrices A of size n by p, B of size m by n and L of size n by m,
suppose LB=I. Prove rank(BA)=rank A.

Hint. Apply the rank bound first to BA and then to L(BA).

Solution. The product bound gives rank(BA) ≤ rank A. On the other hand L(BA)=(LB)A=A, so the
same bound on L(BA) gives rank A ≤ rank(BA).
-/

theorem f18Left {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq J] (B : Matrix I J ℝ) (A : Matrix J L ℝ)
    (P : Matrix J I ℝ) (h : P * B = 1) : (B*A).rank = A.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right B A)
  simpa [← Matrix.mul_assoc, h] using Matrix.rank_mul_le_right P (B*A)

/-!
Exercise 18.2. How does transposition change the rank?

Hint. Compare rows of A with columns of Aᵀ.

Solution. The columns of the transpose are exactly the rows. Their span has the same
dimension as the column space by the pivot count.
-/

theorem f18DualRank {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) : A.transpose.rank = A.rank := by
  exact Matrix.rank_transpose A

/-!
Exercise 18.3. Explain why the outer product uvᵀ has rank at most one.

Hint. Find a single generator for the columns.

Solution. Column j equals vⱼu. Thus every column lies in the span of u, of dimension at most
one. This includes u=0.
-/

theorem f18Outer {I J : Type} [Fintype J] (u : I → ℝ) (v : J → ℝ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

/-!
Exercise 18.4. For ranks 4 and 3 and shared dimension 5, bound rank(AB) from both sides.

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
### Workshop 20 · Column spaces, row spaces and rank

Suppose a large table is generated by multiplying two much narrower tables. What can we
infer about its independent rows and columns without computing the product?

Definition. The column rank of a finite matrix is the dimension of the span of its columns.
Row rank uses its rows instead. A factorization A = CR through r intermediate coordinates
expresses each column of A using the r columns of C.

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
Lemma 18.2. For compatible matrices A,B over K, each with finitely many columns, prove
rank(AB) ≤ min(rank A, rank B).

Proof. Each output of AB is an output of A. Also, the image of AB is obtained by applying A
to the image of B. Applying A to a spanning family preserves spanning of that image and
cannot increase its size. Combine the two bounds.
-/

theorem productRankCeiling {I J L : Type} [Fintype J] [Fintype L]
    (A : Matrix I J K) (B : Matrix J L K) :
    (A*B).rank ≤ min A.rank B.rank := by
  exact Matrix.rank_mul_le A B

/-!
Theorem 18.4. The row and column ranks of any finite matrix over K are equal.

Proof. Take a basis of r columns from the matrix and write A = CR using their coordinate
coefficients. Each row of A then lies in the span of the r rows of R, so row rank is at most
column rank. Applying the same argument to the transpose reverses the inequality.

For an m by n matrix choose r independent columns spanning the column space. The resulting C
is m by r. Column j of R consists of the r coefficients needed to rebuild column j of A. Fix
row i in the product. The coefficients in that row of C are now the weights of a combination
of rows of R.
-/

theorem rowColumnRankEquality {I J : Type}
    [Fintype I] [Fintype J] (A : Matrix I J K) :
    finrank K (Submodule.span K (Set.range A.row)) =
      finrank K (Submodule.span K (Set.range A.col)) := by
  rw [← Matrix.rank_eq_finrank_span_row,
      ← Matrix.rank_eq_finrank_span_cols]

/-!
Example 18.2. A 5×8 matrix factors as a 5×2 matrix C times a 2×8 matrix R. Prove its rank is
at most two.

Calculation. Every column of CR combines the two columns of C. Their span has dimension at
most two. Thus the product rank is at most two even though its shape alone allows five.
-/

theorem narrowProductRank (C : Matrix (Fin 5) (Fin 2) K)
    (R : Matrix (Fin 2) (Fin 8) K) :
    (C*R).rank ≤ 2 := by
  exact (Matrix.rank_mul_le_left C R).trans C.rank_le_width

/-!
Exercise 18.5. For vectors u,v over K with v finitely indexed, show that the matrix with
entries uᵢvⱼ has rank at most one.

Hint. Inspect the form of every column.

Solution. Column j is vⱼ times u, so every column belongs to the span of one vector. That
space is a line if u is nonzero and the zero space otherwise. Both dimensions are at most
one.
-/

theorem outerProductRankBound {I J : Type}
    [Fintype J] (u : I → K) (v : J → K) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

/-!
Exercise 18.6. For compatible finite matrices over K with DB = I, prove that left
multiplication by B preserves the rank of A.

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

end

/-!
Reading note. Matrix.rank counts dimensions over the scalar field. A.row and A.col are
indexed families, and Set.range turns each family into the set whose span is measured.
-/

/-!
Scope. Example 18.1 shows that a product may have smaller rank than either factor. Theorem
18.3 prevents that loss relative to A under a full column rank hypothesis on the left
multiplier. Exercise 18.1 instead supplies an explicit left inverse.
-/

/-!
## 19. Quotients and exactness

[Read chapter 19](books/LinearAlgebra.pdf#page=98)

Prerequisites. 15 · Sums and direct decompositions • 16 · Linear maps and fibers.

For a subspace S of V, the coset x+S consists of x+s with s in S. The quotient V/S consists
of cosets, written \[x\]. If x+S=y+S then x belongs to y+S, giving x−y in S. Conversely, if
x−y lies in S, adding it or its negative preserves membership in S, so the cosets contain
each other. Define \[x\]+\[y\]=\[x+y\] and a\[x\]=\[ax\]. Changing representatives by s and
t in S changes the outputs by s+t and as, still in S. Hence the operations are well-defined
and inherit the vector laws. The projection x ↦ \[x\] is linear, onto and has kernel S.

Adding any vector from the subspace changes the representative while leaving its class
fixed. In a plane modulo the horizontal axis, the vertical coordinate alone distinguishes
classes.

Example 19.1. Modulo the horizontal axis, (7,2) and (−1,2) agree because (8,0) lies on that
axis. Subtracting the coordinates gives 7−(−1)=8 and 2−2=0. Only the vertical coordinate
survives in the quotient. See Figure 19.
-/

theorem f19Difference :
    ((7, 2) : ℝ × ℝ) - (-1, 2) = (8, 0) := by
  norm_num [Prod.ext_iff]

/-!
Theorem 19.1. Two vectors give the same class modulo S iff their difference lies in S.

Proof. The class of x is the coset x+S. If the classes coincide, x belongs to y+S, so x−y
belongs to S. Conversely, adding or subtracting an element of S preserves S. If x−y belongs
to S, this shows both inclusions between x+S and y+S.

Factorization. If f kills S then \[x\] ↦ f(x) is well-defined because equal classes have
difference in S. It is linear by the quotient operations and uniquely determined because
every class has a representative. For S=ker f this induced map is injective, since f(x)=f(y)
forces x−y in the kernel, and it is onto im f by definition. Thus V/ker f is isomorphic to
im f. A sequence is exact when at each intermediate space the incoming image equals the
outgoing kernel. The inclusion and projection give a short exact sequence 0 → S → V → V/S →
0, by injectivity, the computed kernel and surjectivity respectively.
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
Lemma 19.1. Replacing two vectors by representatives of the same two classes changes their
linear combination by an element of the subspace.

Proof. Write x−u and y−v for the two differences in S. The difference of the combinations is
a(x−u)+b(y−v), which belongs to S by closure. Take a=b=1 for addition and b=0 for scalar
multiplication. This proves both operations on the quotient are well defined.
-/

theorem representativesAgree {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) {x u y v : V} (h : x-u ∈ S) (k : y-v ∈ S) (a b : K) :
    (a • x+b • y) - (a • u+b • v) ∈ S := by
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact S.add_mem (S.smul_mem a h) (S.smul_mem b k)

/-!
### Problems
-/

/-!
Exercise 19.1. Identify real triples modulo the line spanned by (1,1,1) with pairs.

Hint. Subtract the last coordinate from each of the first two. Find the kernel of this map.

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
Exercise 19.2. Show that shifting a vector by an element of S preserves its class.

Hint. Take the difference of the representatives.

Solution. The difference (x+s)−x=s belongs to S. The coset test proves equality.
-/

theorem f19Shift {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (x s : E) (h : s ∈ S) :
    (Submodule.Quotient.mk (x+s) : E ⧸ S) = Submodule.Quotient.mk x := by
  rw [Submodule.Quotient.eq S, add_sub_cancel_left]
  exact h

/-!
Exercise 19.3. Show that the class of x is zero exactly for x in S.

Hint. Compare x to the representative 0.

Solution. The zero class is S itself. Equality holds precisely when x−0 belongs to S,
equivalently x belongs to S.
-/

theorem f19Zero {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (x : E) :
    (Submodule.Quotient.mk x : E ⧸ S) = 0 ↔ x ∈ S := by
  exact Submodule.Quotient.mk_eq_zero S

/-!
Exercise 19.4. Construct a linear isomorphism from the quotient by the kernel onto the image
of f.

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
### Workshop 21 · Quotients and induced maps

A device gives identical readings whenever two inputs differ by an invisible signal. How can
we describe its inputs using only information that affects the output?

Definition. The quotient V/S consists of cosets x+S. Write \[x\] for the class of x. Two
classes agree exactly when x−y belongs to S. The projection π sends x to \[x\].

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
Lemma 19.2. For a subspace S of V, equality of the classes of x,y is equivalent to x−y
belonging to S.

Proof. Membership of x in y+S is equivalent to x−y lying in S. Whenever it holds,
translating S by x−y leaves S unchanged, so the two cosets coincide. Equal cosets give the
membership immediately.
-/

theorem quotientClassTest (S : Submodule K V) (x y : V) :
    S.mkQ x = S.mkQ y ↔ x-y ∈ S := by
  exact Submodule.Quotient.eq S

/-!
Theorem 19.2. For any linear map f, there exists an isomorphism V/ker f → im f taking each
class \[x\] to f(x).

Proof. A difference in the kernel leaves f unchanged, so the rule is well defined. It is
linear on representatives. Equality of images implies the difference lies in the kernel,
proving injectivity on classes. Every element of the range has a representative, proving
surjectivity.

Injectivity becomes easier after dividing out the kernel. If two classes have the same
image, their representatives differ by a kernel vector. The equality that used to signal
lost information now says the classes already coincide.
-/

theorem quotientRangeModel (f : V →ₗ[K] W) :
    ∃ e : (V ⧸ LinearMap.ker f) ≃ₗ[K] LinearMap.range f,
      ∀ x, (e ((LinearMap.ker f).mkQ x) : W) = f x := by
  exact ⟨f.quotKerEquivRange, fun x => f.quotKerEquivRange_apply_mk x⟩

/-!
Example 19.2. Show that x and x+s give the same input class whenever s belongs to S.

Calculation. Subtract x from x+s. The difference is precisely s, hence lies in S. The class
test gives equality even if the two representatives are far apart.
-/

theorem quotientShift (S : Submodule K V) (x s : V) (h : s ∈ S) :
    S.mkQ (x+s) = S.mkQ x := by
  rw [quotientClassTest, add_sub_cancel_left]
  exact h

/-!
Exercise 19.5. Prove that dim(V/S) + dim S = dim V when V is finite-dimensional.

Hint. Extend a basis of S.

Solution. Extend a basis of S to one of V. Classes of the added vectors span the quotient. A
relation between these classes would put a combination of added vectors inside S, forcing
its coefficients to vanish by basis independence.
-/

theorem quotientDimension [FiniteDimensional K V] (S : Submodule K V) :
    finrank K (V ⧸ S) + finrank K S = finrank K V := by
  exact S.finrank_quotient_add_finrank

/-!
Exercise 19.6. If f vanishes on S, prove that exactly one linear map F from V/S satisfies F
∘ π = f.

Hint. Evaluate at an arbitrary class after choosing a representative.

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
Scope. Equality is taken in the quotient by a fixed subspace. The representatives can
differ.
-/

/-!
## 20. Duality and annihilators

[Read chapter 20](books/LinearAlgebra.pdf#page=102)

Prerequisites. 14 · Bases and coordinate maps • 16 · Linear maps and fibers • 19 · Quotients
and exactness.

The algebraic dual V∗ consists of all linear functionals V → K with pointwise operations.
Evaluation pairs φ and x by φ(x). For a finite basis bᵢ, the coordinate functionals εᵢ
extract the ith weight and satisfy εᵢ(bⱼ)=δᵢⱼ. Every φ equals Σᵢ φ(bᵢ)εᵢ by expanding its
input. Testing on each bⱼ forces those coefficients uniquely, so these functionals form the
dual basis. The annihilator of a subspace S consists of all φ vanishing on S. In finite
dimension, extending a basis of S to one of V shows that precisely the dual vectors for the
added basis positions span the annihilator.

The algebraic dual uses no angle or length. Write f∨ for pullback by f and reserve the
adjoint notation for Chapter 36. A functional vanishing on a basis vanishes everywhere by
linearity, including the zero functional whose value is zero on every input.

Example 20.1. For f(x,y) = x−y and φ(t) = 3t, the pullback is the row (3,−3). Evaluate the
composite on (x,y). Distributing 3 over the difference gives the coefficients of x and y in
order. See Figure 20.
-/

theorem f20Row (x y : ℝ) : 3*(x-y) = 3*x + (-3)*y := by
  ring

/-!
Theorem 20.1. Dualizing g after f gives the dual of f after the dual of g.

Proof. For V → W → U via f then g, pullback runs U∗ → W∗ → V∗. Define f∨(φ)(x)=φ(f(x)). Thus
for any ψ in U∗, evaluating either (g∘f)∨(ψ) or f∨(g∨(ψ)) at x gives ψ(g(f(x))). Equality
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
Theorem 20.2. In finite dimension, the evaluation map J from V to its algebraic double dual
is an isomorphism. It sends x to the functional J(x) that takes φ to φ(x). Its definition
uses no basis.

Proof. Evaluation is linear in φ, and J is linear in x. For x nonzero, extend x to a basis.
Its first coordinate functional takes value one at x, so J(x) cannot be zero. Thus J is
injective. A basis and its coordinate functionals have the same size, so applying the dual
dimension formula twice gives equal finite dimensions. This forces surjectivity. The
auxiliary choice of coordinates proves injectivity without changing J.
-/

theorem evaluationIsCanonical {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    ∃ J : V ≃ₗ[K] Module.Dual K (Module.Dual K V),
      ∀ x (φ : Module.Dual K V), J x φ = φ x := by
  exact ⟨Module.evalEquiv K V, fun _ _ => rfl⟩

/-!
### Problems
-/

/-!
Exercise 20.1. Find all real functionals on the plane annihilating the line spanned by
(2,1).

Hint. Write the rule as ax+by. Test it on the single generator (2,1).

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
Exercise 20.2. Evaluate the pullback of φ(t)=2t along f(x,y)=x+3y.

Hint. Substitute f(x,y) into φ.

Solution. The result is 2(x+3y)=2x+6y, with row (2,6).
-/

theorem f20Pull (x y : ℝ) : 2*(x+3*y) = 2*x + 6*y := by
  ring

/-!
Exercise 20.3. If S lies in T, which way do their annihilators nest?

Hint. A functional vanishing on T already vanishes on fewer inputs.

Solution. Every functional that kills all of T kills all of S. Hence the annihilator of T is
contained in that of S.
-/

theorem f20Reverse {E : Type} [AddCommGroup E] [Module ℝ E]
    (S T : Submodule ℝ E) (h : S ≤ T) :
    T.dualAnnihilator ≤ S.dualAnnihilator := by
  exact Submodule.dualAnnihilator_anti h

/-!
Exercise 20.4. Prove that the pullback along a surjective linear map is injective.

Hint. Write a target vector as an image.

Solution. Suppose φ and ψ have the same pullback. For any y choose x with f(x)=y. Then
φ(y)=φ(f(x))=ψ(f(x))=ψ(y). Pointwise equality gives φ=ψ.
-/

theorem f20Onto {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G)
    (h : Function.Surjective f) : Function.Injective f.dualMap := by
  exact LinearMap.dualMap_injective_of_surjective h

/-!
### Workshop 22 · Functionals and dual coordinates

A vector can be examined by many linear measurements. How can a small list of such
measurements reconstruct every coordinate, and how do the measurements themselves form a
space?

Definition. The algebraic dual V∗ consists of all linear maps V → K. For a finite basis B,
its dual basis consists of coordinate functionals bᵢ∗ satisfying bᵢ∗(bⱼ) = 1 when i = j and
zero otherwise.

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
Lemma 20.1. For a finite basis B, the ith dual functional applied to bⱼ equals one if j = i
and zero otherwise.

Proof. The coordinate expansion of bⱼ has a single nonzero coefficient at j, equal to one.
The ith coordinate functional reads this coefficient when the indices agree and zero when
they differ.
-/

theorem dualKronecker (B : Basis n K V) (i j : n) :
    B.dualBasis i (B j) = if j = i then 1 else 0 := by
  exact B.dualBasis_apply_self i j

/-!
Theorem 20.3. The dual of a finite-dimensional vector space has the same dimension as the
original space.

Proof. Evaluate a relation among the coordinate functionals on each basis vector. Lemma 20.1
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
Example 20.2. In the real basis (1,1),(2,−1), verify the coordinate formulas (x+2y)/3 and
(x−y)/3 on any combination with coefficients a,b.

Calculation. The combination is (a+2b,a−b). Insert these coordinates into the first formula
to obtain 3a/3 and into the second to obtain 3b/3. Thus both functionals recover the
original coefficients.
-/

theorem dualTiltedCoordinates (a b : ℝ) :
    (a+2*b+2*(a-b))/3 = a ∧ (a+2*b-(a-b))/3 = b := by
  constructor <;> ring

/-!
Exercise 20.5. Show that the ith coefficient of ℓ in the dual basis is ℓ(bᵢ).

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
Exercise 20.6. Given f from V to W and a functional ℓ on W, show that the pulled-back
functional takes x to ℓ(f(x)).

Hint. First evaluate the proposed pullback at a general input.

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
### Workshop 23 · Dual maps and annihilators

Which measurements become identically zero after a linear transformation? In finite
dimensions these lost measurements explain why the dual map preserves rank while reversing
the direction of the original map.

Definition. For S inside W, the annihilator S⁰ is the collection of functionals on W
vanishing on S. The dual map f∨ sends ℓ to ℓ ∘ f. A functional in its kernel vanishes on the
whole image of f.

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
Lemma 20.2. The kernel of the dual map f∨ is the annihilator of the range of f.

Proof. A functional ℓ belongs to ker f∨ exactly when ℓ(f(x)) = 0 for every x. Since the
values f(x) are precisely the range elements, this condition means ℓ belongs to the
annihilator of that range.
-/

theorem dualKernelAnnihilator (f : V →ₗ[K] W) :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator := by
  exact f.ker_dualMap_eq_dualAnnihilator_range

/-!
Theorem 20.4. For a linear map between finite-dimensional spaces, the ranks of f and f∨ are
equal.

Proof. Extend a basis of im f to a basis of W. A functional annihilating the image has zero
coefficients on the original list and arbitrary coefficients on the extra list. Lemma 20.2
and rank–nullity for f∨ now give the result.

For finite-dimensional V and W let r be the rank of f and m the dimension of W. Vanishing on
a basis of its image imposes r independent coordinate conditions. The kernel of f∨ thus has
dimension m−r, leaving rank r.
-/

theorem dualRankFinite [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) :
    finrank K (LinearMap.range f.dualMap) =
      finrank K (LinearMap.range f) := by
  exact f.finrank_range_dualMap_eq_finrank_range

/-!
Example 20.3. Which real coefficients a,b make the functional ax+by vanish on every vector
of the form (2t,−3t)?

Calculation. Evaluating at t = 1 gives the necessary equation 2a−3b = 0. Conversely the
value at any t factors as (2a−3b)t, so that single equation suffices.
-/

theorem dualLineTest (a b : ℝ) :
    (∀ t : ℝ, a*(2*t)+b*(-3*t) = 0) ↔ 2*a = 3*b := by
  constructor
  · intro h
    linarith [h 1]
  · intro h t
    linear_combination t*h

/-!
Exercise 20.7. Prove that im f∨ equals the annihilator of ker f.

Hint. Use that arbitrary functionals on a subspace extend to the ambient space.

Solution. Every pullback vanishes on ker f. Conversely let ℓ vanish there. The rule f(x) ↦
ℓ(x) is well defined because equal images differ in their inputs by a kernel vector. Extend
this functional from im f to W using a basis extension. Its pullback is ℓ.
-/

theorem dualImageAnnihilator (f : V →ₗ[K] W) :
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator := by
  exact f.range_dualMap_eq_dualAnnihilator_ker

/-!
Exercise 20.8. In finite bases B,C show that the matrix of f∨ in the corresponding dual
bases is the transpose of the matrix of f.

Hint. Compare transposed entries.

Solution. Entry (i,j) in the dual matrix is the ith dual coefficient of f∨(cⱼ∗), hence its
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
Scope. Algebraic duals reverse the order of composition. No inner product enters the
construction.
-/

/-!
## 21. Determinants and orientation

[Read chapter 21](books/LinearAlgebra.pdf#page=108)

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

For three columns, the positive products in the determinant are A₁₁A₂₂A₃₃, A₁₂A₂₃A₃₁ and
A₁₃A₂₁A₃₂. Subtract A₁₃A₂₂A₃₁, A₁₂A₂₁A₃₃ and A₁₁A₂₃A₃₂. Each product uses every row and
column once.

Example 21.1. Columns (3,1) and (1,2) enclose signed area 3·2−1·1 = 5 in the real plane. See
Figure 21.
-/

theorem s21Example : ((!![3,1;1,2] : Matrix (Fin 2) (Fin 2) ℝ).det) = 5 := by
  norm_num [Matrix.det_fin_two]

/-!
Theorem 21.1. For a 2×2 matrix A over K with rows (a,b),(c,d), det A = ad−bc.

Proof. Number rows and columns from 1 to n. An inversion of a permutation π is a pair i < j
with π(i) > π(j). Define ε(π) as −1 raised to the inversion count. Interchanging adjacent
positions changes just one comparison, and exchanging positions i < j takes 2(j−i)−1
adjacent swaps. Thus every swap reverses the sign. Define det A by summing ε(π) ∏ⱼ
A\_\{π(j),j\} over all permutations. Each product uses one entry of every column and every
row, so the sum is linear in each separately. For equal columns pair each permutation with
the one swapping their assigned rows. The products agree. Outside characteristic two the
signs are opposite, so the pair cancels. In characteristic two the signs agree, but a pair
of identical terms t sums to 2t=0. Equal rows work the same way. At I only the identity
permutation contributes, giving 1. In two dimensions the identity contributes ad and the
swap contributes −cb, proving the formula. Exchanging rows reverses the sign by reindexing.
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
### Problems
-/

/-!
Exercise 21.1. What happens to that area if you exchange the columns and then double the new
first column?

Hint. Track the sign change before applying linearity in the new first column.

Solution. The exchange flips 5 to −5. Scaling one column by 2 gives −10, with geometric area
10.
-/

theorem s21SwapScale : (2:ℝ) * 1 - 3 * 4 = -10 := by
  norm_num

/-!
Exercise 21.2. Find the signed area of (1,3) followed by (2,6).

Hint. Compare the two directions.

Solution. The second is twice the first, so the parallelogram collapses. Its signed area is
1·6−2·3 = 0.
-/

theorem s21Flat : (1:ℝ) * 6 - 2 * 3 = 0 := by
  norm_num

/-!
Exercise 21.3. Prove that a shear replacing (b,d) by (b+ta,d+tc) preserves signed area.

Hint. Expand the two products.

Solution. The change in area is atc−tac = 0. No division by a coordinate is needed.
-/

theorem s21Shear (a b c d t : ℝ) :
    a * (d+t*c) - (b+t*a) * c = a*d - b*c := by
  ring

/-!
Exercise 21.4. Prove row replacement preserves det in every size over K.

Hint. Use linearity in the changed row only.

Solution. For i ≠ j, replacing row i by row i plus c times row j changes the determinant by
c times the determinant with row j copied into row i. Alternation kills this extra term.
-/

theorem s21Replacement {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (i j : n) (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det := by
  exact Matrix.det_updateRow_add_smul_self A h c

/-!
### Workshop 24 · Permutation signs and orientation

Keeping the same vectors while changing their order may change an oriented volume. A
transposition explains the effect of every possible reordering.

Definition. A transposition exchanges two distinct slots. The sign of a finite permutation
is +1 for an even number of transpositions and −1 for an odd number. The list v ∘ σ has
entry v at index σ(i) in its ith slot.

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
Lemma 21.1. Interchanging two distinct slots of an alternating form negates its value.

Proof. Replace both slots by the sum of their original entries. The evaluation is zero by
repetition. Expand by linearity in each of the two slots. Remove the two repeated terms. The
other two terms are negatives of each other.
-/

theorem alternatingSwapSlots {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (h : i ≠ j) :
    F (v ∘ Equiv.swap i j) = -F v := by
  exact F.map_swap v h

/-!
Theorem 21.2. For a permutation σ of finitely many slots, evaluation on v ∘ σ equals the
sign of σ acting on F(v).

Proof. Decompose σ into transpositions by placing one entry at a time in its required
position. Each swap contributes one minus sign by Lemma 21.1. The product of these signs is
the permutation sign, giving the result for every ordering.

Hold every slot but two fixed and put the same sum of vectors into those two slots. The
expanded evaluation has four terms. The two repeated-vector terms vanish, leaving the sum of
the original and the swapped expression equal to zero.
-/

theorem alternatingPermutation {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : AlternatingMap K V K ι) (v : ι → V) (σ : Equiv.Perm ι) :
    F (v ∘ σ) = Equiv.Perm.sign σ • F v := by
  exact F.map_perm v σ

/-!
Example 21.2. For vectors (a,b) and (c,d), compare the signed area after reversing their
order with the original area ad−bc.

Calculation. The new signed area is cb−da. Reorder the scalar products and factor out a
minus sign. The result is exactly −(ad−bc).
-/

theorem orientedPlaneReverse (a b c d : K) : c*b-d*a = -(a*d-b*c) := by
  ring

/-!
Exercise 21.5. What happens after two swaps of distinct slots, even if the two pairs
overlap?

Hint. Track the reversal twice.

Solution. Apply the swap formula to the already permuted list. The second negation cancels
the first. The list may have changed, but the form has its original value.
-/

theorem twoSlotSwaps {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j r s : ι) (h : i ≠ j) (k : r ≠ s) :
    F ((v ∘ Equiv.swap i j) ∘ Equiv.swap r s) = F v := by
  rw [F.map_swap _ k, F.map_swap _ h, neg_neg]

/-!
Exercise 21.6. Show that adding c times the jth input to the ith, with i ≠ j, leaves the
alternating evaluation unchanged.

Hint. For the shear of one slot, distribute the sum and discard the repeated-vector
contribution.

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
### Workshop 25 · Determinants and row operations

A signed volume vanishes on dependent rows and equals one on the standard basis. If a matrix
changes every input to such a volume, what common scale factor appears?

Definition. The determinant of a square matrix is the alternating multilinear function of
its rows normalized to take value one at the identity. The empty determinant is one.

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
Lemma 21.2. If two distinct rows of a square matrix are equal, its determinant vanishes.

Proof. The rows are the inputs to the alternating determinant form. The two rows provide
equal inputs in distinct slots, so the defining zero property applies.
-/

theorem duplicateRows (A : Matrix n n K) (i j : n) (h : i ≠ j)
    (e : A i = A j) : A.det = 0 := by
  exact Matrix.det_zero_of_row_eq h e

/-!
Theorem 21.3. For square matrices A and B on the same finite index set, the determinant of
AB is the product of their determinants.

Proof. Fix B. Sending the rows of A to the determinant of AB defines another alternating
multilinear form, since each row is transformed by the same linear map. At the identity its
value is det B. Uniqueness up to that scalar gives the product formula.

An alternating form on d inputs in dimension d is determined by its value on the ordered
basis. Expand all inputs in the basis. Repetitions vanish, and each remaining ordering
contributes its sign times that one value.
-/

theorem detMultiplicative (A B : Matrix n n K) : (A*B).det = A.det*B.det := by
  exact Matrix.det_mul A B

/-!
Example 21.3. Compute the determinant of the real matrix with rows (2,5) and (3,4).

Calculation. In two dimensions the two permutations give the diagonal product and the
negative crossed product. Thus 2·4−5·3 = 8−15 = −7. The sign records reversal of
orientation.
-/

theorem orientedAreaNumber : (!![(2:ℝ),5;3,4]).det = -7 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 21.7. Add c times row j to a different row i. Show that the determinant is
unchanged.

Hint. For a row operation, expand the changed row.

Solution. Use linearity in row i. One term is the original determinant. The second is c
times a determinant with rows i and j equal, hence vanishes by Lemma 21.2.
-/

theorem rowAdditionDet (A : Matrix n n K) (i j : n) (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det := by
  exact Matrix.det_updateRow_add_smul_self A h c

/-!
Exercise 21.8. Find det(cA) for a square matrix of size d.

Hint. For global scaling, count how many slots contribute a scalar.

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
Scope. The two-by-two determinant formula holds over any field. Signed Euclidean area uses
real coordinates.
-/

/-!
## 22. Volume and invertibility

[Read chapter 22](books/LinearAlgebra.pdf#page=113)

Prerequisites. 8 · One-sided inverses • 21 · Determinants and orientation.

Think of the columns of a real square matrix as edges. Their unsigned volume is |det A|. In
a triangular matrix any permutation other than the identity selects at least one entry on
the forbidden side of the diagonal, because the sums of the row and column indices agree.
Thus its determinant is the product of its diagonal entries. Transposition preserves
determinant by replacing each permutation by its inverse, which has the same sign since
reversing a sequence of swaps preserves its length.

A scalar multiple of the entire array scales all n columns. This differs from scaling just
one column. A zero scalar collapses all positive-dimensional volume, whereas the empty
determinant remains one.

Example 22.1. A shear of determinant 1 followed by scaling both coordinates by 3 has
determinant 9. See Figure 22.
-/

theorem s22Example (t : ℝ) :
    ((3:ℝ) • (!![1,t;0,1] : Matrix (Fin 2) (Fin 2) ℝ)).det = 9 := by
  norm_num [Matrix.det_smul, Matrix.det_fin_two]

/-!
Theorem 22.1. For square matrices A,B of the same size, det(AB) = det A · det B.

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
Theorem 22.2. Scaling every entry of an n by n matrix A by c multiplies its determinant by
cⁿ.

Proof. Each column acquires a factor c. Pulling it out one column at a time gives n factors.
This argument also works at c=0. For the empty matrix there are no columns, so both
determinants and the empty product equal one. Rectangular matrices have no determinant to
which this rule could be applied.
-/

theorem scaleAllColumns {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (c : K) : (c • A).det = c ^ Fintype.card I * A.det :=
  Matrix.det_smul A c

/-!
### Problems
-/

/-!
Exercise 22.1. If a real square A satisfies A² = I, which determinants can it have?

Hint. Apply the determinant to the square, then factor the resulting scalar polynomial.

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
Exercise 22.2. Show that transposing a real square matrix preserves determinant.

Hint. Invert the permutation indexing each term.

Solution. The transposed product chooses columns π(i) in rows i. Rename j = π(i) to recover
the original product for π⁻¹, with the same sign.
-/

theorem s22Transpose {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Aᵀ.det = A.det := by
  exact Matrix.det_transpose A

/-!
Exercise 22.3. Compute det(cA) in dimension n.

Hint. Count scaled columns.

Solution. Taking c out of each column gives cⁿ det A. In dimension zero the empty product
equals one.
-/

theorem s22Dilation {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (c : K) :
    (c • A).det = c ^ Fintype.card n * A.det := by
  exact Matrix.det_smul A c

/-!
Exercise 22.4. Prove that a square matrix over a field is a unit exactly when its
determinant is nonzero.

Hint. Use invertibility to separate independent and dependent columns.

Solution. A unit has an inverse, so its determinant has a multiplicative inverse. If the
columns were dependent, expansion in a redundant column would give zero. Thus nonzero
determinant forces a basis and yields the inverse map.
-/

theorem s22UnitCriterion {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-!
### Workshop 26 · Invertibility and spectral products

An invertible transformation sends a basis to another basis. Determinants quantify this
through nonvanishing, while a spectral factorization computes the same number from scalar
data.

Definition. A square matrix over a field is invertible when it admits a two-sided inverse.
The determinant of an endomorphism is the determinant of its matrix in any one basis used on
both sides.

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
Lemma 22.1. Show that a square matrix and its transpose have the same determinant.

Proof. In the permutation expansion of the transpose, exchange the row and column labels in
each product. This replaces each permutation by its inverse. The sign of a permutation
equals the sign of its inverse, and inversion is a bijection. Thus the total sum is
unchanged.
-/

theorem transposeDeterminant (A : Matrix n n K) : Aᵀ.det = A.det := by
  exact Matrix.det_transpose A

/-!
Theorem 22.3. A square matrix over a field is invertible if and only if its determinant is
nonzero.

Proof. For an inverse B, multiplicativity gives det A times det B equal to one. Conversely,
if the columns were dependent, the rows of the transpose would be dependent, forcing a zero
determinant by Lemma 22.1 and alternation. The independent columns form a basis, giving
invertibility.

If the field is algebraically closed, a zero determinant means at least one characteristic
root is zero. Over a smaller field the polynomial might not split. The determinant still
detects singularity because the scalar zero belongs to every field.
-/

theorem detUnitTest (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-!
Example 22.2. Evaluate det(SAS⁻¹) for invertible S.

Calculation. Multiplicativity produces the three scalar determinants. Move the first and
last next to one another. Their product is det I = 1, leaving det A.
-/

theorem conjugateDet (S A : Matrix n n K) (h : IsUnit S) :
    (S*A*S⁻¹).det = A.det := by
  exact Matrix.det_conj h A

/-!
Exercise 22.5. Given a finite basis b, show that the determinant of the representing matrix
of T is the determinant of T.

Hint. Use the same basis on both sides for an operator.

Solution. Changing from b to any basis used to define the operator determinant conjugates
the representing matrix. The preceding calculation shows its determinant cannot change,
which proves the asserted equality.
-/

theorem basisIndependentDet (b : Basis n K V) (T : End K V) :
    (LinearMap.toMatrix b b T).det = LinearMap.det T := by
  exact LinearMap.det_toMatrix b T

/-!
Exercise 22.6. Let A be square of size n. Work over an algebraically closed field, where
every nonconstant polynomial factors into linear factors. Identify det A with the
product of all characteristic roots, counted with multiplicity.

Hint. Evaluate det(tI−A) at t=0 in two ways. Use Theorem 22.2 for the sign.

Solution. The determinant expansion has just one term of degree n, the product of the n
diagonal copies of t. Thus det(tI−A) is monic of degree n. List its roots a₁,…,aₙ with
repetitions. Evaluating the product of the factors t−aᵢ at zero gives (−1)ⁿ∏ᵢ aᵢ.
Evaluating the determinant there gives det(−A)=(−1)ⁿdet A. Cancel the common sign. The
empty product is one if n=0.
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
Scope. Multiplicativity includes singular matrices and requires compatible square factors of
the same size.
-/

/-!
## 23. Minors and the adjugate

[Read chapter 23](books/LinearAlgebra.pdf#page=117)

Prerequisites. 21 · Determinants and orientation • 22 · Volume and invertibility.

A minor is the determinant of a square array cut out by choosing rows and columns in order.
The largest size of a nonzero minor is the rank. Indeed, such a minor proves independence of
its columns. Conversely select r independent columns for rank r and then r independent rows
in the resulting array, using equality of row and column ranks. For square A, delete row i
and column j and multiply the resulting minor by (−1)^(i+j) to get cofactor Cᵢⱼ. The
adjugate transposes this cofactor matrix.

For rows (a,b),(c,d) the cofactor rows are (d,−c),(−b,a). Grouping determinant terms by the
selected column in a fixed row i gives the Laplace expansion ∑ⱼ AᵢⱼCᵢⱼ. Moving that row and
column to the front uses i+j−2 swaps, the source of the cofactor sign. Replacing the
expanding row by another row already present gives zero. This proves the diagonal and
off-diagonal entries of the adjugate identity at once.

Example 23.1. Rows (2,1),(3,2) give determinant 1. The adjugate with rows (2,−1),(−3,2) is
the inverse.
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
Theorem 23.1. For every square matrix A over K, A adj(A) = det(A) I.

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
Theorem 23.2. Cramer’s rule. If det A ≠ 0 over a field, Ax=b holds exactly when every xᵢ
equals the determinant of A with column i replaced by b, divided by det A.

Proof. Expand b=Ax as a sum of the columns weighted by x. In the replacement determinant all
terms except the ith have a repeated column. The remaining term is xᵢ det A. Conversely the
vector of replacement determinants is adj(A)b, whose image under A is (det A)b. Dividing by
the nonzero determinant gives a solution, unique by cancellation.
-/

theorem columnReplacementRule {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (b x : I → K) (ha : A.det ≠ 0) :
    A *ᵥ x = b ↔ ∀ i, x i = (A.updateCol i b).det / A.det := by
  have act : A *ᵥ (A.det⁻¹ • A.cramer b) = b := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ ha]
  rw [show (∀ i, x i = (A.updateCol i b).det / A.det) ↔
      x = A.det⁻¹ • A.cramer b from by
        simp [funext_iff, Pi.smul_apply, Matrix.cramer_apply, div_eq_mul_inv, mul_comm]]
  exact ⟨fun h => Matrix.mulVec_injective_of_det_ne_zero ha (h.trans act.symm),
    fun h => h.symm ▸ act⟩

/-!
Theorem 23.3. Two-row Cauchy–Binet formula. Let a,b be the rows of a real two-by-n matrix
and c,d the columns of an n-by-two matrix. The determinant of the product is half the sum,
over all ordered pairs i,j, of (aᵢbⱼ−aⱼbᵢ)(cᵢdⱼ−cⱼdᵢ).

Proof. Expand the two factors. Interchange i and j in the last two sums. This gives twice
the sum of aᵢbⱼcᵢdⱼ−aᵢbⱼcⱼdᵢ. Separate the independent indices to get twice the two-by-two
determinant. Diagonal pairs contribute zero. Each unordered pair has been counted twice,
which explains the factor one half.
-/

theorem twoRowMinors {I : Type} [Fintype I] (a b c d : I → ℝ) :
    (∑ i, a i*c i)*(∑ j, b j*d j) - (∑ i, a i*d i)*(∑ j, b j*c j) =
    (∑ i, ∑ j, (a i*b j-a j*b i)*(c i*d j-c j*d i))/2 := by
  let f := fun i j => a i*c i*(b j*d j)-a i*d i*(b j*c j)
  have he (i j : I) : (a i*b j-a j*b i)*(c i*d j-c j*d i) = f i j + f j i := by
    unfold f
    ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-!
### Problems
-/

/-!
Exercise 23.1. Can a singular 2×2 matrix have a nonzero adjugate?

Hint. Try a diagonal matrix with just one nonzero entry.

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
Exercise 23.2. Find the top right entry of the product of a two by two matrix and its
adjugate.

Hint. The adjugate has second column (−b,a).

Solution. The dot product with row (a,b) is −ab+ba = 0. For diag(1,0) the full adjugate is
diag(0,1), even though no inverse exists.
-/

theorem s23OffDiagonal (a b : ℝ) : a * (-b) + b * a = 0 := by
  ring

/-!
Exercise 23.3. Derive the numerator for x in ax+by=u, cx+dy=v.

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
Exercise 23.4. Establish the adjugate identity with the adjugate on the left over a field.

Hint. Expand along columns.

Solution. Entry (i,j) sums Cₖᵢ Aₖⱼ over k. This either expands the determinant along column
i or replaces that column by a duplicate of column j. The two outcomes are det A and zero
respectively.
-/

theorem s23LeftIdentity {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) : A.adjugate * A = A.det • 1 := by
  exact Matrix.adjugate_mul A

/-!
Scope. The adjugate identity remains valid when the determinant vanishes. Division would
then fail.
-/

/-!
## 24. Trace and cyclic symmetry

[Read chapter 24](books/LinearAlgebra.pdf#page=119)

Prerequisites. 7 · Products and transposes • 14 · Bases and coordinate maps.

Trace adds the diagonal entries of a square matrix. The trace pairing of compatible
rectangular arrays is (A,B) ↦ tr(AB). It detects every entry of A because pairing with the
matrix unit Eⱼᵢ, whose only 1 sits at (j,i), returns Aᵢⱼ. A commutator is AB−BA for equal
square sizes. A projection P satisfies P²=P, hence every x splits as Px+(x−Px) in its image
and kernel. Their intersection is zero because P fixes its image.

Cyclic rearrangement keeps the factors in their circular order. A trace of a commutator is
zero, so a commutator cannot be the identity in positive dimension over the reals. In
positive characteristic first check whether the dimension represents zero in the field.

Example 24.1. With column A = (1,2)ᵀ and row B = (3,4), AB has diagonal 3,8. The 1×1 product
BA equals 11.
-/

theorem s24Example :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1;2]
    let B : Matrix (Fin 1) (Fin 2) ℝ := !![3,4]
    (A*B).trace = 11 ∧ (B*A).trace = 11 := by
  dsimp only
  rw [Matrix.trace_mul_comm]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-!
Theorem 24.1. For A of size m×n and B of size n×m over K, tr(AB) = tr(BA).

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
A polynomial splits over K if it is a scalar times a product of linear factors over K. In
the characteristic polynomial det(tI−A), the leading coefficient is one. A root repeated
in r factors is counted r times.

Theorem 24.2. Over a field in which the characteristic polynomial splits, the trace
equals
the sum of its roots counted with their algebraic multiplicities.

Proof. For size n>0 compare the coefficient of degree n−1. In det(tI−A), a term using n−1
diagonal copies of t must also use the remaining diagonal position. The coefficient is −tr
A. In the product of the linear factors it is the negative sum of the roots, with one choice
per factor. In size zero both sums are empty.
-/

theorem traceCountsMultiplicity {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (h : A.charpoly.Splits) :
    A.trace = A.charpoly.roots.sum :=
  Matrix.trace_eq_sum_roots_charpoly_of_splits h

/-!
Example 24.2. Can a cyclic trace identity justify swapping just the middle two of four
factors? Take A with first diagonal entry one and other entries zero, B with only the upper
right entry one, C=Bᵀ and D=I.

Calculation. BC projects onto the first coordinate, so ABCD has trace one. CB projects onto
the second, killed by A, so ACBD has trace zero. Cycling moves an entire initial segment to
the end and preserves the circular order.
-/

theorem aSwapCanChangeTrace :
    let A := !![(1 : ℝ),0;0,0]
    let B := !![(0 : ℝ),1;0,0]
    let C := !![(0 : ℝ),0;1,0]
    (A*B*C*1).trace = 1 ∧ (A*C*B*1).trace = 0 := by
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two]

/-!
### Problems
-/

/-!
Exercise 24.1. Can real 3×3 matrices satisfy AB − BA = I?

Hint. Compare the trace of the two products with the trace of the identity.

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
Exercise 24.2. Find the trace of the diagonal matrix with entries dᵢ.

Hint. Inspect its diagonal.

Solution. Its ith diagonal entry is dᵢ. Summing yields ∑ᵢ dᵢ.
-/

theorem s24Diagonal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) : (Matrix.diagonal d).trace = ∑ i, d i := by
  exact Matrix.trace_diagonal d

/-!
Exercise 24.3. Show that tr(ABC)=tr(CAB) for real arrays of sizes m by n, n by p and p by m.

Hint. Treat AB as one factor.

Solution. Moving C to the front by rectangular cyclicity gives tr(C(AB)). Associativity
finishes the rotation.
-/

theorem s24Rotate {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p m ℝ) :
    (A*B*C).trace = (C*A*B).trace := by
  exact Matrix.trace_mul_cycle A B C

/-!
Exercise 24.4. Prove tr(QAP)=tr A for square real matrices with PQ=I.

Hint. Rotate P to the front.

Solution. The rotated product is (PQ)A = A. No calculation of Q is required.
-/

theorem s24Invariance {n : Type} [Fintype n] [DecidableEq n]
    (A P Q : Matrix n n ℝ) (h : P*Q = 1) :
    (Q*A*P).trace = A.trace := by
  rw [Matrix.trace_mul_cycle Q A P, h, one_mul]

/-!
### Workshop 27 · Trace and cyclic products

For rectangular A and B the products AB and BA can even have different sizes. Nevertheless a
particular scalar can be calculated from either one. What is being counted twice?

Definition. The trace of a square matrix is the sum of its diagonal entries. It is linear in
the matrix. A cyclic permutation of factors moves the last factor to the front without
reversing the order of the others.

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
Lemma 24.1. Find the trace of the diagonal matrix associated to a family d.

Proof. At each index i the diagonal entry is d(i) by construction. The trace is the sum over
exactly those positions, giving the sum of the family.
-/

theorem traceDiagonalData (d : n → K) : (diagonal d).trace = ∑ i, d i := by
  exact Matrix.trace_diagonal d

/-!
Theorem 24.3. For rectangular matrices A and B of mutually reversed sizes, the traces of AB
and BA are equal.

Proof. Expand the ith diagonal entry of AB as the sum over j of AᵢⱼBⱼᵢ. Interchange the two
finite summations and reverse each scalar product. Now the inner sum is the jth diagonal
entry of BA.

The terms correspond to an outward step from one index set to the other and a return step.
Changing where the round trip starts just exchanges the two indices. Both index sets must be
finite for the elementary argument here.
-/

theorem traceRectangularPair {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) :
    (A*B).trace = (B*A).trace := by
  exact Matrix.trace_mul_comm A B

/-!
Example 24.3. Compute the trace of the real matrix with rows (−3,17) and (5,8).

Calculation. Only −3 and 8 lie on the main diagonal. Adding them gives 5. The other entries
do not affect this computation.
-/

theorem traceTwoExample : (!![(-3:ℝ),17;5,8]).trace = 5 := by
  rw [Matrix.trace_fin_two]
  norm_num

/-!
Exercise 24.5. For A of size m by n, B of size n by p and C of size p by m, show tr(ABC) =
tr(CAB).

Hint. Group the first two factors in a triple.

Solution. View AB as one matrix and C as the other. The rectangular identity gives tr((AB)C)
= tr(C(AB)). Associativity rewrites the right product as (CA)B.
-/

theorem traceThreeFactors {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K)
    (C : Matrix p m K) : (A*B*C).trace = (C*A*B).trace := by
  exact Matrix.trace_mul_cycle A B C

/-!
Exercise 24.6. Prove that the trace of the column a times the row b is their coordinate dot
product, without conjugation.

Hint. For the outer product write out its diagonal before summing.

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
### Workshop 28 · Trace as an operator invariant

If the diagonal changes when the basis changes, why can its sum describe an operator
intrinsically? An invariant also supplies a fast obstruction to an operator equation.

Definition. The trace of an endomorphism in finite dimension is the trace of any
representing matrix with the same basis on input and output. A commutator is the difference
ST−TS.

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
Lemma 24.2. For a finite basis b, tr T equals the trace of the matrix of T in b.

Proof. Take any basis used to define trace. The matrix in b is conjugate to the original
matrix by a change-of-coordinates matrix. Cyclically move one change-of-coordinates factor
next to its inverse and cancel the two.
-/

theorem operatorMatrixTrace (b : Basis n K V) (T : End K V) :
    LinearMap.trace K V T = (LinearMap.toMatrix b b T).trace := by
  exact LinearMap.trace_eq_matrix_trace K b T

/-!
Theorem 24.4. On a finite-dimensional space, conjugating T by an invertible endomorphism S
leaves its trace unchanged.

Proof. Write all maps in one basis. Cyclic invariance sends tr(STS⁻¹) to tr(S⁻¹ST). The
first two factors cancel, giving tr T. The change-of-basis formula converts both matrix
traces back to operator traces.

For a complex matrix one can instead compute trace from its eigenvalues with algebraic
multiplicity. Triangularization makes this transparent. All diagonal entries of the
triangular model are roots and the product formula for its characteristic polynomial counts
them correctly.
-/

theorem operatorTraceConjugation [FiniteDimensional K V] (T : End K V) (S : (End K V)ˣ) :
    LinearMap.trace K V (↑S * T * ↑S⁻¹) = LinearMap.trace K V T := by
  exact LinearMap.trace_conj K T S

/-!
Example 24.4. Compute the trace of the identity on a finite-dimensional vector space.

Calculation. In a basis there is a one in every diagonal position and no other nonzero
entry. Adding one as many times as there are basis vectors gives the dimension viewed in K.
-/

theorem identityTraceValue [FiniteDimensional K V] :
    LinearMap.trace K V 1 = (finrank K V : K) := by
  exact LinearMap.trace_one K V

/-!
Exercise 24.7. For endomorphisms S,T on a finite-dimensional space, prove tr(ST−TS) = 0.

Hint. Use linearity and cyclic invariance for the commutator.

Solution. Linearity makes this trace the difference of the traces of the two products.
Cyclic invariance says those two numbers coincide, so their difference vanishes.
-/

theorem commutatorTraceZero [FiniteDimensional K V] (S T : End K V) :
    LinearMap.trace K V (S*T-T*S) = 0 := by
  rw [map_sub, LinearMap.trace_mul_comm K S T, sub_self]

/-!
Exercise 24.8. Over an algebraically closed field, show that the trace of a square matrix
equals the sum of its characteristic roots with multiplicity.

Hint. For the spectral expression, count repeated diagonal roots separately.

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
Scope. The two traces can have different matrix sizes. Both index sets must be finite.
-/

/-!
## 25. Eigenvectors and invariant lines

[Read chapter 25](books/LinearAlgebra.pdf#page=124)

Prerequisites. 16 · Linear maps and fibers • 17 · Rank and nullity.

For a linear map T from V to itself, a subspace W is invariant when T(W) lies in W. Then T
restricts to W and acts on V/W by sending the coset of x to that of Tx. Representatives
differing by w in W give images differing by Tw in W, so the latter rule is well defined. A
nonzero v satisfying Tv=av is an eigenvector with eigenvalue a. We exclude zero because
T0=a0 for every a. The eigenspace ker(T−aI) includes zero. The spectrum in finite dimensions
consists of the a for which this kernel is nonzero.

A real quarter-turn sends (x,y) to (−y,x). Applying it twice gives −I, so a real eigenvalue
would have square −1. Over ℂ the obstruction disappears. The polynomial workshops in this
chapter extend the arithmetic of Chapter 0. Division terminates because cancelling the
leading term strictly lowers a nonnegative degree until the remainder is zero or has smaller
degree than the divisor.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 25.1. The swap operator fixes (1,1) and negates (1,−1). These span its two real
eigenlines. See Figure 25.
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
Theorem 25.1. If v is an eigenvector of T with eigenvalue a, then T(cv) = a(cv) for every c
in K.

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
### Problems
-/

/-!
Exercise 25.1. Does a quarter-turn of the real plane have an eigenvector?

Hint. Square the quarter-turn and compare with the square of a hypothetical real eigenvalue.

Solution. Its square is −I. A real eigenvalue would satisfy a² = −1, which has no real
solution.
-/

theorem s25Rotation (x y a : ℝ) (h : -y = a*x) (k : x = a*y) :
    x = 0 ∧ y = 0 := by
  have z : (a^2 + 1)*y = 0 := by rw [k] at h; linarith
  have hy := (mul_eq_zero.mp z).resolve_left (by positivity)
  exact ⟨by rw [k, hy, mul_zero], hy⟩

/-!
Exercise 25.2. Solve the fixed-vector equation for a coordinate swap over the reals.

Hint. Compare first components.

Solution. The first components require y=x. Conversely x=y makes both components agree.
-/

theorem s25Fixed (x y : ℝ) : (y,x) = (x,y) ↔ x = y := by
  simp only [Prod.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨h.symm,h⟩⟩

/-!
Exercise 25.3. Prove the sum of two solutions of Tv=av satisfies the same equation.

Hint. Distribute both operations.

Solution. Linearity gives T(u+v)=Tu+Tv=au+av=a(u+v), even when the sum vanishes.
-/

theorem s25Closure {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (a : K) (u v : V)
    (h : T u = a • u) (k : T v = a • v) :
    T (u+v) = a • (u+v) := by
  rw [map_add, h, k, smul_add]

/-!
Exercise 25.4. Show that a nonzero vector cannot have two distinct eigenvalues.

Hint. Subtract the two scalar multiples.

Solution. The two multiples equal Tv, so (a−b)v=0. Over a field v ≠ 0 forces a−b=0.
-/

theorem s25Unique {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (a b : K) (v : V) (hv : v ≠ 0)
    (h : T v = a • v) (k : T v = b • v) : a = b := by
  have z : (a-b) • v = 0 := by rw [sub_smul, ← h, ← k, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right hv)

/-!
### Workshop 29 · Degree and evaluation

Why does multiplying two polynomials add their degrees, while the degree of a sum can drop
sharply? The answer lies in the highest surviving coefficient.

Definition. A polynomial is a finite sequence of coefficients, extended by zeros. Write
\[Xᵏ\]p for the coefficient of Xᵏ. Its degree is the largest index with nonzero coefficient,
with degree −∞ for zero. The natural degree sets this exceptional value to 0. Evaluation
substitutes a scalar for the indeterminate X.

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
Lemma 25.1. At each scalar a, evaluation carries a product of polynomials to the product of
their evaluations.

Proof. Expand p(a)q(a) as a double sum. Group terms with equal total exponent. The
coefficient of each power of a is the convolution defining the corresponding coefficient of
pq.
-/

theorem polyEvaluateProduct (p q : Polynomial K) (a : K) :
    (p*q).eval a = p.eval a * q.eval a := by
  exact Polynomial.eval_mul

/-!
Theorem 25.2. The natural degree of the product of two nonzero polynomials over a field
equals the sum of their degrees.

Proof. Above the sum of the degrees every convolution term has a zero factor. At the sum
itself only the product of the leading coefficients survives. This product is nonzero
because the coefficients belong to a field.

Write m and n for the two degrees. For a product term to reach exponent m+n, its exponents i
and j must satisfy i ≤ m, j ≤ n and i+j = m+n. Only i = m and j = n work.
-/

theorem polyHighestTerm (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).natDegree = p.natDegree + q.natDegree := by
  exact Polynomial.natDegree_mul hp hq

/-!
Example 25.2. Evaluate (X²+X)−X² at an arbitrary scalar a. What remains of the quadratic
terms?

Calculation. Substitution gives a²+a−a². The two copies of a² cancel, leaving a. Even sums
of high-degree polynomials can represent a simple function.
-/

theorem polyCancelTop (a : K) :
    ((Polynomial.X^2 + Polynomial.X - Polynomial.X^2) :
      Polynomial K).eval a = a := by
  simp

/-!
Exercise 25.5. Bound the natural degree of p+q by the larger of the two natural degrees.

Hint. For the sum inspect high coefficients.

Solution. Beyond the larger degree both coefficient lists are zero. Adding their entries at
those indices therefore gives zero as well. If the entire sum cancels its natural degree is
zero.
-/

theorem polyAdditionBound (p q : Polynomial K) :
    (p+q).natDegree ≤ max p.natDegree q.natDegree := by
  exact Polynomial.natDegree_add_le p q

/-!
Exercise 25.6. For every polynomial p and natural number k, compute the natural degree of
p^k.

Hint. For the power start from the constant polynomial 1 and multiply repeatedly.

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
### Workshop 30 · Division with remainder

An arbitrary polynomial can have thousands of coefficients. Dividing by a low-degree
polynomial gives a short remainder that still retains useful information about evaluations
at roots.

Definition. Given polynomials p and q with q nonzero, a quotient s and remainder r satisfy p
= qs+r and deg r < deg q. A monic divisor has leading coefficient 1.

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
Lemma 25.2. Dividing a polynomial p by a nonzero polynomial q gives a remainder of degree
strictly below that of q.

Proof. Cancel successive leading terms whenever the current degree is at least the degree of
q. Each cancellation strictly lowers the degree, so the procedure terminates at zero or at a
polynomial of smaller degree than q.
-/

theorem polyDivisionMeasure (p q : Polynomial K) (h : q ≠ 0) :
    (p % q).degree < q.degree := by
  exact Polynomial.degree_mod_lt p h

/-!
Theorem 25.3. For p and nonzero q over a field, there exist s and r with p = qs+r and deg r
< deg q.

Proof. Start with s = 0 and r = p. Each time a multiple tq is removed from r, add t to s.
The sum qs+r is unchanged, and Lemma 25.2 supplies the final degree bound.

Suppose the current dividend has leading term aX^m and the divisor begins with bX^n, where m
≥ n. Subtract (a/b)X^(m−n) times the divisor. Record the multiplier in the quotient and
return to the smaller dividend.
-/

theorem polyDivisionPair (p q : Polynomial K) (h : q ≠ 0) :
    ∃ s r : Polynomial K, p = q*s+r ∧ r.degree < q.degree := by
  exact ⟨p/q, p%q, (EuclideanDomain.div_add_mod p q).symm,
    polyDivisionMeasure p q h⟩

/-!
Example 25.3. Verify the division identity X³+1 = (X−1)(X²+X+1)+2 over any field.

Calculation. The leading cancellation leaves X²+1. Subtract X(X−1) to obtain X+1, then
subtract X−1 to leave 2. In characteristic two this last constant vanishes.
-/

theorem polyDivideCubic : (Polynomial.X : Polynomial K)^3+1 =
    (Polynomial.X-1)*(Polynomial.X^2+Polynomial.X+1)+2 := by
  ring

/-!
Exercise 25.7. If q is monic and p = r+qs with deg r < deg q, prove the computed monic
quotient and remainder equal s and r.

Hint. For uniqueness compare the difference of the remainders with a multiple of q.

Solution. Subtract the proposed decomposition from the computed one. A nonzero quotient
difference would make its product with q have degree at least deg q. The remainder
difference has smaller degree. Thus both differences vanish.
-/

theorem polyUniqueMonic (p q s r : Polynomial K) (hm : q.Monic)
    (h : r+q*s = p) (hr : r.degree < q.degree) :
    p.divByMonic q = s ∧ p.modByMonic q = r := by
  exact Polynomial.div_modByMonic_unique s r hm ⟨h, hr⟩

/-!
Exercise 25.8. Find the remainder on dividing p by the monic polynomial X−a.

Hint. For the linear divisor substitute a.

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
### Workshop 31 · Roots and multiplicities

When do sample values determine an entire polynomial? A bound on the number of roots
explains why sufficiently many exact measurements certify a polynomial identity.

Definition. A root a satisfies p(a) = 0. For nonzero p its multiplicity is the largest
exponent k for which (X−a)^k divides p. Counting with multiplicity repeats a root k times.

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
Lemma 25.3. For a scalar a, the factor X−a divides p exactly when a is a root of p.

Proof. Division by X−a gives constant remainder p(a). A zero remainder gives divisibility
directly. Conversely if p is a multiple of X−a, substitution of a gives zero.
-/

theorem polyLinearFactor (p : Polynomial K) (a : K) :
    Polynomial.X - Polynomial.C a ∣ p ↔ p.IsRoot a := by
  exact Polynomial.dvd_iff_isRoot

/-!
Theorem 25.4. A nonzero polynomial over a field has at most its degree many roots counted
with multiplicity.

Proof. Extract one linear factor per root occurrence. Factors belonging to different roots
are coprime, so the full product divides p. This product has degree equal to the number
extracted, and a divisor of a nonzero polynomial cannot have larger degree.

Removing one factor X−a lowers the degree by one. It leaves all factors X−b for b different
from a untouched because these linear factors are relatively prime. Thus the available
degree pays for every occurrence of every root.
-/

theorem polyRootBudget (p : Polynomial K) (hp : p ≠ 0) :
    (p.roots.card : WithBot ℕ) ≤ p.degree := by
  exact Polynomial.card_roots hp

/-!
Example 25.4. Over any field, determine all roots of (X−a)(X−b), allowing a = b.

Calculation. Evaluating at x gives (x−a)(x−b). A field has no zero divisors, so at least one
difference must vanish. Conversely either equality makes the product zero.
-/

theorem polyRootTwoFactors (x a b : K) :
    ((Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C b)).IsRoot x
      ↔ x = a ∨ x = b := by
  simp [Polynomial.IsRoot.def, sub_eq_zero]

/-!
Exercise 25.9. If pq is nonzero, show that the multiplicity at a in pq is the sum of the
multiplicities in p and q.

Hint. Count removable linear factors in both terms.

Solution. Remove all powers of X−a from each polynomial. The remaining factors take nonzero
values at a, so their product does too. Therefore precisely the sum of the removed exponents
can be extracted from pq.
-/

theorem polyOccurrenceSum (p q : Polynomial K) (a : K) (h : p*q ≠ 0) :
    (p*q).rootMultiplicity a =
      p.rootMultiplicity a + q.rootMultiplicity a := by
  exact Polynomial.rootMultiplicity_mul h

/-!
Exercise 25.10. Prove that two polynomials agreeing at infinitely many scalars are
identical.

Hint. Study the roots of the difference.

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
### Workshop 32 · Factorization over the complex numbers

What changes when the coefficient field grows from the reals to the complex numbers? A
quadratic with no real roots can split into linear factors.

Definition. A polynomial splits over a field if it is zero or is a constant times a product
of linear factors in that field. The fundamental theorem of algebra supplies a complex root
for every nonconstant complex polynomial.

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
Lemma 25.4. Every complex polynomial of positive degree has at least one complex root.

Proof. Let p have degree n>0 and leading coefficient a. For |z|≥1, the sum of the lower
terms has modulus at most C|z|ⁿ⁻¹, where C is the sum of the absolute values of their
coefficients. Hence |p(z)|≥|z|ⁿ⁻¹(|a||z|−C), which tends to infinity. By Appendix A the
continuous function |p| attains a minimum at some z₀.

Suppose p(z₀)≠0. After shifting and dividing, write p(z₀+h)/p(z₀)=1+chᵏ+hᵏ⁺¹q(h), where
k≥1 is the first nonconstant exponent, c≠0 and q is a polynomial. We will choose a
direction w so that the real part of cwᵏ is negative.

For odd k, try w=1 and w=−1 if c has nonzero real part. If c is purely imaginary, try i
and −i instead. For even k, halve the exponent until it is odd. Each time we double it
again, take a square root of the current direction. The power then stays unchanged. This
uses only complex square roots. For a number a+bi, put r=√(a²+b²) and u=√((r+a)/2). If
u>0, squaring u+ib/(2u) gives a+bi. If u=0, then b=0 and a≤0, so i√(−a) works.

Now set h=tw with t real. Expanding the squared modulus of the ratio gives 1+tᵏ(2
Re(cwᵏ)+tR(t)) for a real polynomial R. The expression in parentheses is negative at zero
and stays negative for sufficiently small positive t by continuity. The squared modulus
is then less than one, contradicting minimality. Thus p(z₀)=0.
-/

theorem polyComplexRoot (p : Polynomial ℂ) (h : 0 < p.degree) :
    ∃ z, p.IsRoot z := by
  exact Complex.exists_root h

/-!
Theorem 25.5. Every complex polynomial equals its leading coefficient times the product of
its monic linear root factors, with repetitions.

Proof. For positive degree find one root, divide out its monic linear factor and apply
induction to the quotient. The leading coefficient stays fixed. A constant is its own
leading coefficient and the empty product is one, also covering zero by convention.

Reading note. The Lean proof of Lemma 25.4 invokes the root existence theorem from
Mathlib. Its conclusion is the existence of a root. The minimum argument above explains
that conclusion using compactness and elementary algebra. Theorem 25.5 applies root
existence repeatedly.
-/

theorem polyComplexSplitting (p : Polynomial ℂ) :
    p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  exact (IsAlgClosed.splits p).eq_prod_roots

/-!
Example 25.5. Multiply the complex conjugate root factors X−(u+iv) and X−(u−iv) at an
arbitrary complex input z, with u,v real.

Calculation. Regroup the two factors as (z−u)−iv and (z−u)+iv. The difference of squares
gives (z−u)²−i²v², which equals (z−u)²+v² and has real coefficients.
-/

theorem polyPairConjugates (z : ℂ) (u v : ℝ) :
    (z-(u+Complex.I*v))*(z-(u-Complex.I*v)) = (z-u)^2+v^2 := by
  linear_combination -(v:ℂ)^2 * Complex.I_sq

/-!
Exercise 25.11. Show that the size of the complex root multiset, taken empty for zero,
equals the natural degree.

Hint. Take the degree of the product in Theorem 25.5 and treat the zero polynomial
separately.

Solution. For nonzero p take degrees in the factorization. The leading constant contributes
zero and each linear factor contributes one. The zero polynomial has natural degree zero and
an empty root multiset by convention.
-/

theorem polyComplexCount (p : Polynomial ℂ) : p.roots.card = p.natDegree := by
  exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

/-!
Exercise 25.12. Show that the polynomial X²+1 has no real root.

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

end

/-!
Reading note. The library result Complex.exists\_root handles the analytic existence step.
IsAlgClosed.splits packages the repeated algebraic extraction of factors over an
algebraically closed field.
-/

/-!
### Workshop 33 · Invariant directions and eigenvectors

An operator may mix most directions while acting by pure scaling on a few special lines. Can
several such directions hide a linear dependence?

Definition. A subspace U is invariant under T if T sends U into U. A nonzero v satisfying Tv
= λv is an eigenvector with eigenvalue λ. The entire solution space of this equation is the
eigenspace E(λ,T).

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
Lemma 25.5. The vectors of the eigenspace for λ are exactly the solutions of Tv = λv.

Proof. The eigenspace is defined by the kernel of T−λI. Expanding (T−λI)v gives Tv−λv, and
this difference is zero precisely when the two vectors agree.
-/

theorem eigMembership (T : End K V) (a : K) (v : V) :
    v ∈ T.eigenspace a ↔ T v = a • v := by
  exact Module.End.mem_eigenspace_iff

/-!
Theorem 25.6. Any family of eigenvectors of T indexed by pairwise distinct eigenvalues is
linearly independent.

Proof. If a finite nontrivial relation exists, choose one with the fewest nonzero
coefficients. It has at least two terms because eigenvectors are nonzero. Apply T−λI for one
participating eigenvalue. This produces a shorter nontrivial relation, a contradiction.

Applying T−λⱼI to a relation removes its jth term. Every surviving coefficient is multiplied
by λᵢ−λⱼ. Distinctness ensures these multipliers are nonzero, so this operation shortens a
nontrivial relation involving at least two vectors.
-/

theorem eigIndependent {ι : Type} (T : End K V) (a : ι → K)
    (ha : Function.Injective a) (v : ι → V)
    (hv : ∀ i, T.HasEigenvector (a i) (v i)) :
    LinearIndependent K v := by
  exact T.eigenvectors_linearIndependent' a ha v hv

/-!
Example 25.6. For the real shear (x,y) ↦ (x+3y,y), determine the entire eigenspace for
eigenvalue 1.

Calculation. The equation in the second coordinate holds automatically. In the first
coordinate subtract x from both sides to obtain 3y = 0. Thus the solution is exactly the
horizontal axis, including its zero vector.
-/

theorem eigShearDirection (x y : ℝ) : (x+3*y,y) = (x,y) ↔ y = 0 := by
  simp only [Prod.mk.injEq, and_true]
  constructor <;> intro h <;> linarith

/-!
Exercise 25.13. Show that the zero eigenspace of T equals its kernel, even when zero is not
an eigenvalue.

Hint. Rewrite the equation for membership in a kernel.

Solution. The equation for membership becomes Tv = 0v = 0, precisely the kernel condition.
If T is injective both subspaces consist solely of zero.
-/

theorem eigZeroKernel (T : End K V) : T.eigenspace 0 = LinearMap.ker T := by
  exact T.eigenspace_zero

/-!
Exercise 25.14. Given an eigenvector v for a, prove T^k v = a^k v for all natural numbers k.

Hint. Track scalar factors through iteration.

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
Scope. The original eigenvector is nonzero. Its scalar multiple satisfies the equation even
at scalar zero.
-/

/-!
## 26. Similarity and characteristic roots

[Read chapter 26](books/LinearAlgebra.pdf#page=134)

Prerequisites. 14 · Bases and coordinate maps • 22 · Volume and invertibility • 25 ·
Eigenvectors and invariant lines.

A change of basis replaces A by P⁻¹AP, called a conjugate or similar matrix. Its
characteristic polynomial is χ(t)=det(tI−A). At a scalar a this vanishes exactly when aI−A
is singular, equivalently when a is an eigenvalue. Its algebraic multiplicity counts factors
t−a in χ. Its geometric multiplicity is the dimension of ker(A−aI). A splitting field
contains all the roots and is generated over K by them. Changing basis preserves rank, trace
and eigenspace dimensions because P gives a bijection of the corresponding vectors and
Chapter 24 handles trace.

The symbol t in det(tI−A) is a formal indeterminate. Inverting it in the rational function
field is legitimate even over a finite field. Clearing powers of t recovers a polynomial
identity by injectivity of the inclusion. To construct a splitting field of a nonconstant polynomial, choose a nonconstant divisor
g of smallest positive degree. It is irreducible, since a proper nonconstant factor would
have smaller degree. Identify polynomials that differ by a multiple of g. Addition and
multiplication respect this relation. A nonzero class with representative f has no common
nonconstant factor with g. The Euclidean algorithm gives uf+vg=1, so the class of u
inverts the class of f. Constants embed because no nonzero constant is divisible by g. In
this larger field the class of t is a root of g. Divide out that linear factor and
repeat. Each step reduces the remaining degree by one.

Example 26.1. Swapping the two basis vectors sends diag(2,5) to diag(5,2). Both polynomials
are (t−2)(t−5).
-/

theorem s26Example (t : ℝ) :
    (!![t-2,0;0,t-5] : Matrix (Fin 2) (Fin 2) ℝ).det = (t-2)*(t-5) ∧
    (!![t-5,0;0,t-2] : Matrix (Fin 2) (Fin 2) ℝ).det = (t-2)*(t-5) := by
  simp [Matrix.det_fin_two, mul_comm]

/-!
Lemma 26.1. For square X,Y of equal size, XY and YX have equal characteristic polynomials,
even when both factors are singular.

Proof. Over the rational function field in t form the block matrix with rows (tI,X) and
(Y,I). Subtract X times the lower block row from the upper. The new upper row is
(tI−XY,0), giving determinant det(tI−XY). Start again and subtract (Y/t) times the upper
block row from the lower. The new lower row is (0,I−YX/t), giving determinant
tⁿdet(I−YX/t)=det(tI−YX).

Both operations are sequences of row additions. The determinant of a block triangular
matrix is the product of its diagonal block determinants, since each nonvanishing
permutation term must pair the rows adjacent to the zero block with columns in their own
block. The two polynomials therefore have equal coefficients, even over a finite field.
-/

theorem cyclicCharacteristic {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (X Y : Matrix I I K) : (X*Y).charpoly = (Y*X).charpoly :=
  Matrix.charpoly_mul_comm X Y

/-!
Theorem 26.1. For square A,P,Q over K with PQ = I, QAP and A have the same characteristic
polynomial.

Proof. Take X=QA and Y=P in Lemma 26.1. Then XY=QAP and YX=PQA=A. The lemma gives the
desired equality directly.

Why does this describe a change of basis? The identity PQ=I makes P surjective. By
rank–nullity it is injective too. Each column of QP−I is killed by P, hence vanishes.
Thus Q=P⁻¹.
-/

section
variable {K : Type} [Field K]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem similarCharpoly (A P Q : Matrix n n K) (h : P*Q = 1) :
    (Q*A*P).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h, one_mul]

end

/-!
### Problems
-/

/-!
Exercise 26.1. Does the characteristic polynomial determine the similarity class?

Hint. Compare the zero matrix with a nonzero upper triangular matrix whose diagonal
entries are both zero.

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
Exercise 26.2. Check that exchanging the entries 2 and 5 in a diagonal matrix leaves its
characteristic expression unchanged.

Hint. View the two linear factors as scalars.

Solution. Commutativity gives (t−2)(t−5)=(t−5)(t−2) for every t.
-/

theorem s26Swap (t : ℝ) : (t-2)*(t-5) = (t-5)*(t-2) := by
  ring

/-!
Exercise 26.3. Prove that a right inverse of a square matrix over a field is also a left
inverse.

Hint. Show the matrix has zero kernel.

Solution. PQ=I implies P maps onto the entire space. Its nullity is zero by equal
dimensions. Apply this to P(QP−I)=0 to deduce QP=I.
-/

theorem s26Reverse {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (P Q : Matrix n n K) (h : P*Q = 1) : Q*P = 1 := by
  exact mul_eq_one_comm.mp h

/-!
Exercise 26.4. Prove that XY and YX have equal characteristic polynomials for square
matrices over K, even for singular factors.

Hint. Use the two row reductions in the proof.

Solution. The two eliminations give det(I−zXY)=det(I−zYX). Reversing the coefficients with
the common size n gives det(tI−XY)=det(tI−YX). Neither X nor Y was inverted.
-/

theorem s26Products {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (X Y : Matrix n n K) : (X*Y).charpoly = (Y*X).charpoly := by
  exact Matrix.charpoly_mul_comm X Y

/-!
### Workshop 34 · Coordinates and conjugation

Changing basis changes the numerical description of an operator. Which transition matrix
belongs on each side, and how can we check the order without memorizing a formula?

Definition. Write P(C←B) for the matrix whose jth column consists of the coordinates of bⱼ
in basis C. It translates a B-coordinate column to a C-coordinate column. All bases here are
finite.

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
Lemma 26.2. For bases B,C of V, multiplying the B-coordinate column of x by P(C←B) gives its
C-coordinate column.

Proof. Expand x in B and take C-coordinates of each term. Linearity gives a sum of the
columns of P(C←B), weighted by the B-coordinates of x. This is matrix multiplication.
-/

theorem basisConversion {I : Type} [Fintype I] (B C : Basis I K V) (x : V) :
    C.toMatrix B *ᵥ (B.repr x) = C.repr x := by
  exact B.toMatrix_mulVec_repr C x

/-!
Theorem 26.2. For two bases B,C with a common finite index set, the C-matrix of T equals
P(C←B) times its B-matrix times P(B←C).

Proof. Apply the product to an arbitrary C-coordinate vector. The right factor converts it
to B, the middle factor computes the image in B, and the left factor returns the image in C.
Equality on all coordinate vectors proves equality of matrices.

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
Example 26.2. Find real coefficients a,b representing (7,1) as a(1,1)+b(2,−1).

Calculation. The coordinates require a+2b = 7 and a−b = 1. Subtracting gives 3b = 6, so b =
2 and a = 3. Substitution verifies both equations.
-/

theorem basisTiltedPlane
    (a b : ℝ) : (a+2*b = 7 ∧ a-b = 1) ↔ a = 3 ∧ b = 2 := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

/-!
Exercise 26.5. Show that changing from D to B and then to C agrees with changing directly
from D to C.

Hint. Trace the intermediate coordinate system in the first exercise.

Solution. The jth column of the first transition is the B-coordinate column of dⱼ. The next
transition rewrites that same vector in C. The resulting column agrees with the direct
transition for every j.
-/

theorem basisTransitionsCompose {I : Type} [Fintype I] (B C D : Basis I K V) :
    C.toMatrix B * B.toMatrix D = C.toMatrix D := by
  exact C.toMatrix_mul_toMatrix B D

/-!
Exercise 26.6. Prove that changing from C to B and back to C gives the identity matrix.

Hint. For the inverse identity, start and finish in the same basis.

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
### Workshop 35 · Why complex eigenvalues exist

A real rotation through a quarter turn has no real eigenline. What feature of the complex
field guarantees that a nonzero finite-dimensional complex space always has one for every
operator?

Definition. An annihilating polynomial p for T satisfies p(T) = 0. Powers of a
finite-dimensional operator lie in a finite-dimensional space of operators, so a nontrivial
linear relation among them provides a nonzero annihilating polynomial.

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
Lemma 26.3. Every operator on a finite-dimensional vector space over a field admits a monic
annihilating polynomial.

Proof. The powers I,T,T²,… belong to a finite-dimensional endomorphism space. A finite
linear dependence gives a nonzero polynomial evaluating to zero. Divide all coefficients by
its nonzero leading coefficient to make it monic.
-/

theorem opAnnihilatorExists [FiniteDimensional K V] (T : End K V) :
    IsIntegral K T := by
  exact LinearMap.isIntegral T

/-!
Theorem 26.3. Every operator on a nonzero finite-dimensional complex vector space has a
complex eigenvalue.

Proof. Choose a monic annihilator. Its degree is positive because the identity is nonzero.
Factor it over the complex numbers. The product of the resulting operators T−λI is zero, so
one factor has a nonzero kernel. A nonzero kernel vector is an eigenvector.

Over the complex numbers a nonzero annihilator factors into linear factors and a scalar. If
T−λI were injective for every root, their composition would also be injective. The zero
operator cannot be injective on a nonzero space.
-/

theorem opEigenvalueExists {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : End ℂ E) :
    ∃ a : ℂ, T.HasEigenvalue a := by
  exact T.exists_eigenvalue

/-!
Example 26.3. For any real a, show that the equation (−y,x) = a(x,y) forces x = y = 0.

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
Exercise 26.7. Prove that a finite-dimensional operator has only finitely many eigenvalues
over its field.

Hint. For finiteness bound the roots of one annihilator.

Solution. Take a monic annihilator over that field. Every eigenvalue is a root, while the
polynomial is nonzero and has only finitely many roots. No splitting assumption is needed.
-/

theorem opSpectrumFinite [FiniteDimensional K V] (T : End K V) :
    Set.Finite {μ | T.HasEigenvalue μ} := by
  exact T.finite_hasEigenvalue

/-!
Exercise 26.8. Prove that if a is an eigenvalue of T then a^k is an eigenvalue of T^k for
every natural k.

Hint. For the last problem look at what iteration does to an eigenvector.

Solution. Choose a nonzero vector v with Tv=av. At k=0, both T⁰v and a⁰v equal v. If
Tᵏv=aᵏv, applying T gives T(aᵏv)=aᵏTv=aᵏav. The same nonzero v therefore witnesses the
eigenvalue at every step.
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
Scope. Cyclic invariance of the characteristic polynomial and the one-sided inverse equation
suffice for square matrices.
-/

/-!
## 27. Diagonalization and powers

[Read chapter 27](books/LinearAlgebra.pdf#page=140)

Prerequisites. 25 · Eigenvectors and invariant lines • 26 · Similarity and characteristic
roots.

Arrange a basis of eigenvectors as columns of P. The equations for these columns say AP=PD
with D diagonal, equivalently A=PDP⁻¹. The converse follows by reading the columns of AP=PD.
Vectors with distinct eigenvalues are independent. If a shortest dependence existed,
applying T−aI for one of its eigenvalues a would delete precisely that term and leave a
shorter dependence. For the real swap use columns (1,1) and (1,−1). Their eigenvalues give
D=diag(1,−1).

For upper triangular rows (2,1,0),(0,2,1),(0,0,−1), the first coordinate line and the first
coordinate plane are invariant. The only eigenvectors for 2 lie on the first line. A
repeated diagonal entry need not give a second independent eigenvector.

Example 27.1. The real swap matrix fixes (1,1) and negates (1,−1). Squaring fixes each
vector. Since these two vectors form a basis, the square is I. The basis condition
matters. A nontrivial real shear has only the eigenvalue 1, but applying it twice doubles
the shear parameter.
-/

theorem s27Example :
    (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ)^2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-!
Theorem 27.1. If PQ = I for square matrices over K, then (QDP)² = QD²P for any D.

Proof. With PQ=I, expand (QDP)² as QD(PQ)DP = QD²P by associativity. The same cancellation
proves (QDP)ᵏ=QDᵏP by induction for k≥1. For k=0 use QP=I. No diagonal hypothesis enters the
cancellation. For diagonal D, each diagonal entry acquires its kth power and every off-diagonal entry
stays zero. Thus in a recurrence
x\_\{k+1\}=Axₖ each eigencomponent grows or decays in magnitude by |a|ᵏ, and a negative a
alternates signs. Two commuting diagonalizable maps share an eigenbasis. The first map’s
eigenspaces are stable under the second. For each eigenvalue b of the second map T take the
product of (T−cI)/(b−c) over its distinct eigenvalues c other than b, taking each only once.
The empty product is I. On a b-eigenvector every factor is one, while on any other
eigenvector one factor vanishes. These projectors sum to I on an eigenbasis. Chapter 30
develops the corresponding polynomial splitting. These polynomials preserve the stable
spaces, thereby splitting each into common eigenspaces. Combining their bases proves the
claim.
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
### Problems
-/

/-!
Exercise 27.1. A real operator scales a basis u,v by 2 and −1 respectively. Compute T³(3u +
v).

Hint. Cube the two scalars separately. Preserve the negative sign in the odd power.

Solution. The factors become 8 and −1. Linearity gives 24u − v.
-/

theorem s27ThirdPower {V : Type} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (u v : V)
    (h : T u = (2:ℝ) • u) (k : T v = (-1:ℝ) • v) :
    T (T (T ((3:ℝ) • u + v))) = (24:ℝ) • u - v := by
  simp only [map_add, map_smul, h, k, smul_smul]
  norm_num [sub_eq_add_neg]

/-!
Exercise 27.2. Compute two applications of the coordinate swap.

Hint. Exchange the ordered pair twice.

Solution. The first exchange yields (y,x), the second restores (x,y).
-/

theorem s27SwapTwice (x y : ℝ) :
    Prod.swap (Prod.swap (x,y)) = (x,y) := by
  rfl

/-!
Exercise 27.3. Show that commuting real operators preserve each other’s eigenspaces.

Hint. Interchange S and T once.

Solution. For Tx=ax, the relation T(Sx)=S(Tx)=S(ax)=aSx proves the claim. The output may be
zero.
-/

theorem s27Stable {V : Type} [AddCommGroup V] [Module ℝ V]
    (S T : V →ₗ[ℝ] V) (h : ∀ x, T (S x) = S (T x))
    (x : V) (a : ℝ) (k : T x = a • x) : T (S x) = a • S x := by
  rw [h, k, map_smul]

/-!
Exercise 27.4. Extend the cancellation to every natural exponent for inverse square
matrices.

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
### Workshop 36 · Upper triangular matrices and flags

An eigenbasis may be unavailable. A basis whose first j vectors span an invariant subspace
for each j still organizes an operator into a useful triangular shape.

Definition. An upper triangular matrix has entries Aᵢⱼ = 0 for i > j. Equivalently, column j
uses only the first j coordinate directions. A nested chain of subspaces is called a flag.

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
Lemma 27.1. The sum of two upper triangular matrices of the same size is upper triangular.

Proof. At any position strictly below the diagonal both entries vanish. Since matrix
addition is entrywise, the sum also vanishes there. No condition is imposed on the diagonal
entries.
-/

theorem triSumStable {I : Type} [LinearOrder I] (A B : Matrix I I K)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) :
    (A+B).BlockTriangular id := by
  exact hA.add hB

/-!
Theorem 27.2. The product of two upper triangular matrices on the same finite ordered index
set is upper triangular.

Proof. For i > j consider a summand AᵢₖBₖⱼ. Either k < i so the first factor vanishes, or k
≥ i > j so the second vanishes. Every term in the entry sum is therefore zero.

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
Example 27.2. Compose the upper triangular shears (x,y) ↦ (x+by,y) and then (x,y) ↦
(x+ay,y). Identify the resulting parameter.

Calculation. The intermediate second coordinate is still y, so the two horizontal increments
are by and ay. Adding them gives (a+b)y. The second coordinate remains unchanged throughout.
-/

theorem triShearsAdd (a b x y : K) :
    (x+b*y+a*y,y) = (x+(a+b)*y,y) := by
  congr 1
  ring

/-!
Exercise 27.5. If x lies outside S, prove that adjoining its line produces a strictly larger
subspace.

Hint. For strict growth locate x in the larger span.

Solution. The sum S + span\{x\} contains S. It also contains x since the second summand
does. Equality with S would therefore contradict the choice of x.
-/

theorem triSpanGrowth (S : Submodule K V) (x : V) (hx : x ∉ S) :
    S < S ⊔ Submodule.span K {x} := by
  refine lt_of_le_not_ge le_sup_left (fun h => hx ?_)
  exact (sup_le_iff.mp h).2 (Submodule.subset_span (Set.mem_singleton x))

/-!
Exercise 27.6. Suppose S is T-invariant and Tx−ax belongs to S. Show that S + span\{x\} is
invariant.

Hint. For invariance show where T sends each of the two generating subspaces.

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
### Workshop 37 · Constructing a triangular basis

Over an algebraically closed field, how can we continue when the known eigenvectors span
only a proper subspace? For finite-dimensional V, an eigenvector in a quotient supplies the
next direction.

Definition. A complete invariant flag starts at zero and grows to V by adjoining one vector
x at a time. At each step Tx equals a multiple of x plus a vector from the preceding span.
Those successive choices form a triangular basis.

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
Lemma 27.2. For T on a finite-dimensional space over an algebraically closed field and
proper invariant S, some x outside S satisfies Tx−ax ∈ S for some a.

Proof. The induced map on the nonzero quotient V/S has an eigenvector by the argument of
Workshop 35, valid over any algebraically closed field. Choose x representing its nonzero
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
Theorem 27.3. Every operator in finite dimension over an algebraically closed field admits a
complete invariant flag, equivalently a triangular basis.

Proof. Begin at zero. From any proper invariant span choose x by Lemma 27.2. The last two
exercises in Workshop 36 prove strict growth and invariance. Each step adds exactly one
independent vector. Finite dimension prevents endless growth, so eventually the span equals
V.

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
Example 27.3. For the real shear T(x,y) = (x+3y,y), compute T(0,1)−(0,1) in the standard
basis.

Calculation. The second basis vector goes to (3,1). Subtracting the vector itself gives
(3,0), a multiple of the first basis vector. This is precisely the error permitted in the
second step of the flag.
-/

theorem triSecondColumn : ((0+3*(1:ℝ), (1:ℝ)) - (0,1)) = (3,0) := by
  ext <;> norm_num

/-!
Exercise 27.7. Prove that the determinant of an upper triangular matrix is the product of
its diagonal entries.

Hint. For the determinant inspect the permissible permutations.

Solution. In the permutation expansion, a nonzero term must choose in each row i a column at
least i. A permutation with this property fixes the largest index and then each remaining
index in descending order. Only the identity term can contribute.
-/

theorem triDiagonalProduct [LinearOrder n] (A : Matrix n n K)
    (h : A.BlockTriangular id) : A.det = ∏ i, A i i := by
  exact Matrix.det_of_isUpperTriangular h

/-!
Exercise 27.8. For upper triangular A, factor the characteristic polynomial det(XI−A) using
its diagonal entries.

Hint. For the polynomial apply the same triangular calculation to the matrix XI−A.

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
### Workshop 38 · Diagonalization and eigenbases

A triangular matrix still mixes some coordinates. When does a basis make an operator act on
each coordinate independently, and why is this useful for computing high powers?

Definition. A diagonal matrix D has entries dᵢ on its diagonal and zero elsewhere. An
operator is diagonalizable if it has such a matrix in some basis. That basis must consist of
eigenvectors.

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
Lemma 27.3. Applying a diagonal matrix with diagonal d to a column x gives ith entry dᵢxᵢ.

Proof. The ith row contributes a sum of products with coordinates of x. All terms except
possibly the ith vanish, so the sum reduces to multiplication by dᵢ.
-/

theorem diagCoordinateAction (d x : n → K) (i : n) :
    (Matrix.diagonal d *ᵥ x) i = d i * x i := by
  exact Matrix.mulVec_diagonal d x i

/-!
Theorem 27.4. For a finite basis B, the matrix of T is diagonal with entries dⱼ exactly when
T(bⱼ) = dⱼbⱼ for each j.

Proof. Column j of the matrix is the coordinate list of T(bⱼ). In the proposed diagonal
matrix that list has dⱼ in position j and zero elsewhere. Uniqueness of coordinates proves
both directions, including a zero column.

If dⱼ is zero then column j is zero and bⱼ is a nonzero kernel vector. No special treatment
is required for this eigenvalue. The column still records T(bⱼ) exactly as the basis
expansion prescribes.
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
Example 27.4. Show that the real map T(x,y) = (2x+y,x+2y) scales equal coordinates by 3 and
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
Exercise 27.9. Compute the kth power of a diagonal matrix for every natural k.

Hint. For powers multiply diagonals repeatedly.

Solution. The answer is diagonal with entries dᵢ^k. For k = 0 the identity has all diagonal
entries equal to one. Multiplying by the original matrix once more multiplies each diagonal
entry by dᵢ and leaves all off-diagonal entries zero.
-/

theorem diagPowerRule (d : n → K) (k : ℕ) :
    (diagonal d)^k = diagonal (fun i => (d i)^k) := by
  exact Matrix.diagonal_pow d k

/-!
Exercise 27.10. If A commutes with diagonal D, show Aᵢⱼ = 0 whenever the ith and jth
diagonal values differ.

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

end

/-!
Reading note. The representation B.repr is an injective map to finitely supported
coordinates. Applying its injectivity turns an equality of vectors into equalities of scalar
coordinates.
-/

/-!
Scope. The square identity uses the inverse relation alone. Diagonal structure simplifies
computing the middle power.
-/

/-!
## 28. Cayley–Hamilton and polynomials

[Read chapter 28](books/LinearAlgebra.pdf#page=147)

Prerequisites. 23 · Minors and the adjugate • 26 · Similarity and characteristic roots.

Evaluate a scalar polynomial p(t)=∑ cⱼtʲ at A by ∑ cⱼAʲ, with A⁰=I. Since scalars commute
with A, the evaluation respects addition and multiplication. Polynomials evaluating to zero
therefore form an ideal, closed under addition and multiplication by any polynomial. The
minimal polynomial is the monic annihilator of least degree. Existence follows below.
Division with remainder shows every annihilator is a multiple of it, since a nonzero
remainder could be made monic and would give a shorter annihilator.

On a zero-dimensional space the identity is the zero map. The empty determinant is one,
whose evaluation there is the zero map. The monic constant polynomial one is then the
minimal polynomial.

Example 28.1. For rows (1,1),(1,0), the polynomial t²−t−1 implies A² = A + I. Higher powers
obey the Fibonacci recurrence.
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
Theorem 28.1. The characteristic polynomial χ of every square matrix A over K annihilates
A. In symbols, χ(A)=0.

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
Theorem 28.2. The minimal polynomial of a square matrix divides its characteristic
polynomial.

Proof. Divide the characteristic polynomial by the monic minimal polynomial. Evaluation at A
kills the dividend by Cayley–Hamilton and kills the divisor by definition. Thus it kills the
remainder. If that remainder were nonzero, scaling it to be monic would give an annihilator
of smaller degree. Minimality rules this out.
-/

theorem minimalDividesCharacteristic {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) : minpoly K A ∣ A.charpoly :=
  Matrix.minpoly_dvd_charpoly A

/-!
### Problems
-/

/-!
Exercise 28.1. If χ(t) = t²−5t+6 over the reals, express A⁻¹ using A.

Hint. Factor A out of the nonconstant terms of the annihilating equation.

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
Exercise 28.2. Verify the quadratic relation of the Fibonacci matrix F with rows
(1,1),(1,0).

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
Exercise 28.3. Deduce a recurrence for powers of any real square F with F²=F+I.

Hint. Multiply on the left by Fᵏ.

Solution. FᵏF² gives F^\{k+2\}, while Fᵏ(F+I)=F^\{k+1\}+Fᵏ.
-/

theorem s28Recurrence {n : Type} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (h : F^2 = F+1) (k : ℕ) :
    F^(k+2) = F^(k+1) + F^k := by
  rw [pow_add, h, mul_add, mul_one, pow_succ]

/-!
Exercise 28.4. If p=q m+r and m annihilates A, prove p(A)=r(A).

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
### Workshop 39 · Polynomials evaluated at operators

A recurrence can involve several powers of the same operator. How much work does it take to
understand their sum on an eigenvector?

Definition. For p(X) = ∑ cⱼX^j define p(T) = ∑ cⱼT^j, with T⁰ the identity. Scalars act as
multiples of the identity. Multiplication in the endomorphism algebra means composition.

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
Lemma 28.1. For any two scalar polynomials p and q, evaluating pq at T gives p(T)q(T).

Proof. Expand the product of the two operator sums. Scalar factors commute with T, and T^i
T^j equals T^(i+j). Grouping equal powers therefore produces the coefficient convolution for
pq.
-/

theorem opEvalProduct (T : End K V) (p q : Polynomial K) :
    Polynomial.aeval T (p*q) =
      Polynomial.aeval T p * Polynomial.aeval T q := by
  exact map_mul _ p q

/-!
Theorem 28.3. If v is an eigenvector of T with eigenvalue a, then p(T)v = p(a)v for every
scalar polynomial p.

Proof. For each j, applying T^j to v multiplies it by a^j. Multiply this equation by the
coefficient cⱼ and sum. Factoring out the common vector leaves exactly ∑ cⱼa^j as the
scalar.

Imagine evaluating the expression on a single eigenline. Every occurrence of T on that line
becomes ordinary multiplication by a. Sums and compositions of such actions remain scalar
operations on the same line.
-/

theorem opEvalEigenline (T : End K V) (p : Polynomial K)
    (a : K) (v : V) (hv : T.HasEigenvector a v) :
    (Polynomial.aeval T p) v = p.eval a • v := by
  exact Module.End.aeval_apply_of_hasEigenvector hv

/-!
Example 28.2. Compute the action of the polynomial X²−1 evaluated at T on an arbitrary
vector v.

Calculation. The square term means applying T twice and the constant term gives the
identity. Subtracting these two actions on v therefore gives T(Tv)−v.
-/

theorem opEvalShift (T : End K V) (v : V) :
    (Polynomial.aeval T (Polynomial.X^2-1 : Polynomial K)) v =
      T (T v) - v := by
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sq]
  rfl

/-!
Exercise 28.5. Show that p(T) and q(T) commute for arbitrary scalar polynomials p and q.

Hint. Use commutativity before evaluation.

Solution. Replace p(T)q(T) by (pq)(T). Ordinary polynomial multiplication commutes, so the
latter is (qp)(T). Evaluating the product again gives q(T)p(T).
-/

theorem opEvalCommute (T : End K V) (p q : Polynomial K) :
    Commute (Polynomial.aeval T p) (Polynomial.aeval T q) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, mul_comm p q]

/-!
Exercise 28.6. If p(T) = 0 and a is an eigenvalue of T, prove p(a) = 0.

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

end

/-!
Reading note. Polynomial.aeval T is an algebra homomorphism accepting polynomials. Its
target may be noncommutative. The theorem map\_mul works because the input polynomials are
evaluated at the same operator.
-/

/-!
### Workshop 40 · The minimal polynomial

Many polynomials can annihilate the same operator. Can a single polynomial describe all
annihilators and identify every eigenvalue at once?

Definition. For finite-dimensional V the minimal polynomial m of T is the monic annihilator
of least degree. If two monic candidates have that degree, their difference has smaller
degree and annihilates T, forcing the difference to vanish.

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
Lemma 28.2. The minimal polynomial of a finite-dimensional operator vanishes when evaluated
at that operator.

Proof. Existence of a monic annihilator follows from finite dimensionality. Choose one
minimizing the natural number degree. Membership in this collection gives the annihilation
identity for the chosen minimal polynomial.
-/

theorem opMinimalVanishes [FiniteDimensional K V] (T : End K V) :
    Polynomial.aeval T (minpoly K T) = 0 := by
  exact minpoly.aeval K T

/-!
Theorem 28.4. For a finite-dimensional operator T, a scalar a is an eigenvalue exactly when
it is a root of the minimal polynomial.

Proof. Every eigenvalue is a root by applying m(T) to an eigenvector. Conversely factor m =
(X−a)q. Minimality gives q(T) ≠ 0, so its image contains a nonzero vector. The equation
(T−aI)q(T) = 0 makes this vector an eigenvector.

Suppose m = (X−a)q. If q(T) vanished then normalizing q would produce a monic annihilator of
smaller degree. Choose w with q(T)w ≠ 0. Then (T−aI)q(T)w=m(T)w=0. Thus q(T)w is a nonzero
eigenvector for a.
-/

theorem opMinimalRoots [FiniteDimensional K V] (T : End K V) (a : K) :
    T.HasEigenvalue a ↔ (minpoly K T).IsRoot a := by
  exact Module.End.hasEigenvalue_iff_isRoot

/-!
Example 28.3. Compute the minimal polynomial of the identity on a nonzero vector space over
K.

Calculation. The polynomial X−1 annihilates the identity. A monic polynomial of smaller
degree would be the constant 1, whose evaluation is the nonzero identity. Thus X−1 is
minimal.
-/

theorem opMinimalIdentity [Nontrivial V] :
    minpoly K (1 : End K V) = Polynomial.X - 1 := by
  exact minpoly.one K (End K V)

/-!
Exercise 28.7. For finite-dimensional V prove that m divides p exactly when p(T) = 0, where
m is the minimal polynomial of T.

Hint. Divide by the least-degree monic annihilator.

Solution. Every multiple of m evaluates to zero. Conversely divide p by m. The remainder
also annihilates T, and any nonzero remainder could be normalized to contradict minimality.
Thus division is exact.
-/

theorem opMinimalDivides
    [FiniteDimensional K V] (T : End K V) (p : Polynomial K) :
    minpoly K T ∣ p ↔ Polynomial.aeval T p = 0 := by
  exact minpoly.dvd_iff

/-!
Exercise 28.8. Given a nonzero polynomial p annihilating a finite-dimensional operator T,
compare the degrees of m and p.

Hint. Compare the degrees of a divisor and a multiple.

Solution. By Exercise 28.7 p = mq for a polynomial q. Both factors are nonzero because p is
nonzero. Adding degrees yields deg p = deg m + deg q ≥ deg m.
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
Scope. Polynomial evaluation takes place in the matrix algebra over the coefficient field. A
scalar constant c in a matrix polynomial means cI. Keep matrix coefficients on the same side
in the adjugate proof. The constant term must be nonzero to solve for an inverse by this
method.
-/

/-!
## 29. Nilpotence and Jordan chains

[Read chapter 29](books/LinearAlgebra.pdf#page=152)

Prerequisites. 17 · Rank and nullity • 28 · Cayley–Hamilton and polynomials.

An operator N is nilpotent when Nʳ=0 for some positive integer r. Write Kₖ=ker Nᵏ, so K₀=0
and Kₖ lies in K\_\{k+1\}. A Jordan chain of length r is a list of vectors v₁,…,vᵣ with v₁
nonzero, Nv₁=0 and Nvⱼ=v\_\{j−1\} thereafter. For an operator T and scalar a, a nonzero
vector killed by some power of N=T−aI is called a generalized eigenvector. On a chain for N,
the matrix of T is a Jordan block, with diagonal a, ones directly above it and zeros
elsewhere.

For a first chain follow the arrows of Figure 29. Applying N moves a vector down one level.

Example 29.1. The shift e₂ ↦ e₁ ↦ 0 gives a length-two chain. Its kernel has dimension one,
while its square kills both basis vectors. See Figure 29.
-/

theorem s29Example (x y : ℝ) :
    let N := fun p : ℝ × ℝ => (p.2,(0:ℝ))
    (N (x,y) = (0,0) ↔ y=0) ∧ N (N (x,y)) = (0,0) := by
  simp

/-!
Theorem 29.1. If T(v) = u, T(u) = 0 and u ≠ 0, any relation au + bv = 0 forces a = b = 0.

Proof. Write N for T on this chain. Apply N to au+bv=0 when Nu=0 and Nv=u ≠ 0. This gives
bu=0, forcing b=0. Substitution gives au=0 and then a=0. For a longer chain apply N^\{j−1\}
to a relation whose last nonzero coefficient is in position j. Only that coefficient times
v₁ survives, a contradiction.

Constructing a chain basis. Suppose V is finite-dimensional and Nʳ=0, so Kᵣ=V. Choose
representatives of a basis of the top quotient Kᵣ/Kᵣ₋₁. If r=1, these vectors already
form a basis. For each k≥2 the map N sends Kₖ into Kₖ₋₁ and Kₖ₋₁ into Kₖ₋₂. The induced
map on successive quotients is injective because Nx in Kₖ₋₂ implies x in Kₖ₋₁.

On descending a layer, retain the actual images of the representatives already chosen.
Replacing them by arbitrary representatives of the same classes could break the chain
equations. Extend their independent classes to a basis of the lower quotient and lift
only the newly added classes. These lifts start shorter chains. Repeat down to K₁. At
each layer the chosen vectors extend a basis of the layer beneath it, so their union is a
basis of V. Thus nₖ=dim Kₖ−dim K\_\{k−1\}
counts blocks of length at least k, and nₖ−n\_\{k+1\} counts exact length k. When the
characteristic polynomial splits, the next chapter separates the eigenvalues, giving Jordan
form by this construction on each summand.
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
Theorem 29.2. If Nʳ=0, the finite geometric sum I+N+⋯+Nʳ⁻¹ is a two-sided inverse of I−N.

Proof. Expand the product. The positive copy of each intermediate power cancels the negative
copy from the preceding term, leaving I−Nʳ=I. On the other side the same cancellation works
since N commutes with every power of itself.
-/

theorem finiteInverseSeries {R : Type} [Ring R] (N : R) (r : ℕ) (h : N^r = 0) :
    (∑ i ∈ Finset.range r, N^i) * (1-N) = 1 ∧
    (1-N) * (∑ i ∈ Finset.range r, N^i) = 1 := by
  rw [geom_sum_mul_neg, mul_neg_geom_sum, h, sub_zero]
  exact ⟨rfl, rfl⟩

/-!
Lemma 29.1. Let N have rows (0,1,0), (0,0,1), (0,0,0) over the reals. Its kernel is given
by y=z=0, the kernel of its square by z=0, and its cube vanishes.

Proof. Apply the shift three times. The successive results are (y,z,0), (z,0,0) and
(0,0,0). Setting each coordinate to zero gives the stated tests. Thus the kernels have
dimensions 1,2,3. Reading the images of e₃ gives e₂, then e₁, then zero. Adding aI
produces a Jordan block at a, whose shifted operator is exactly N.
-/

theorem shiftFiltration (x y z : ℝ) :
    let N := fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2, (0 : ℝ))
    (N (x,y,z) = (0,0,0) ↔ y = 0 ∧ z = 0) ∧
    (N (N (x,y,z)) = (0,0,0) ↔ z = 0) ∧
    N (N (N (x,y,z))) = (0,0,0) := by
  simp

/-!
### Problems
-/

/-!
Exercise 29.1. A nilpotent operator on a six-dimensional space has successive kernel
dimensions 3,5,6. Find the block sizes.

Hint. Subtract successive kernel dimensions, starting at zero. The differences count chains
reaching each length.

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
Exercise 29.2. Show that no vector v with Nv=u ≠ 0 can vanish.

Hint. Use the image of zero.

Solution. If v=0, linearity forces u=N0=0, contradicting the assumption.
-/

theorem s29Top {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (u v : V) (h : N v = u) (k : u ≠ 0) : v ≠ 0 := by
  intro e
  apply k
  rw [← h, e, map_zero]

/-!
Exercise 29.3. Prove that a vector killed by Nᵏ is killed by N^\{k+1\}.

Hint. Apply one more copy of N on the left.

Solution. The next power sends x to N(Nᵏx)=N0=0. The case k=0 is included.
-/

theorem s29Nested {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (x : V) (k : ℕ) (h : (N^k) x = 0) :
    (N^(k+1)) x = 0 := by
  rw [pow_succ', mul_apply_eq_comp, h, map_zero]

/-!
Exercise 29.4. Prove independence for a chain u,v,w with Nu=0, Nv=u, Nw=v and u ≠ 0.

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
### Workshop 41 · Kernels that stop growing

Iterating a map can kill more vectors at each step. How many times can the kernel grow
before every vector that will ever vanish has already vanished?

Definition. Put D = T−λI and Gₖ = ker Dᵏ, starting at k = 0. The generalized eigenspace G is
the union of the Gₖ. A generalized eigenvector must be nonzero.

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
Lemma 29.2. Every vector in the kernel of Dᵏ is in the kernel of D to the next power.

Proof. Write the next power as D times Dᵏ. Its value at the given vector is D applied to
zero. A linear map sends zero to zero, proving the inclusion.
-/

theorem shiftedKernelStep (D : End K V) (k : ℕ) :
    LinearMap.ker (D^k) ≤ LinearMap.ker (D^(k+1)) := by
  intro v hv
  rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp,
    LinearMap.mem_ker.mp hv, map_zero]

/-!
Theorem 29.3. Let V have dimension d. For any λ and every integer k ≥ d, the order-k
generalized eigenspace equals the order-d one.

Proof. The increasing chain starts at dimension zero. A strict step increases dimension by
at least one, so either equality occurs earlier and persists or the chain has reached all of
V at step d. In both cases subsequent steps change nothing.

If two consecutive kernels agree, apply D to a vector in the next kernel. Its image belongs
to the common kernel, so the vector itself belongs to the preceding kernel. Repeating this
argument prevents a later restart.
-/

theorem shiftedStability [FiniteDimensional K V] (T : End K V) (a : K)
    (k : ℕ) (h : finrank K V ≤ k) :
    T.genEigenspace a k = T.genEigenspace a (finrank K V) := by
  exact T.genEigenspace_eq_genEigenspace_finrank_of_le a h

/-!
Example 29.2. Describe the vectors of G₁ using only T and λ.

Calculation. Subtracting λv from Tv gives zero exactly when Tv = λv. This is the ordinary
eigenspace test and includes the zero vector, whether or not λ is an eigenvalue.
-/

theorem firstLayer (T : End K V) (a : K) (v : V) :
    v ∈ T.genEigenspace a 1 ↔ T v = a • v := by
  exact Module.End.mem_genEigenspace_one

/-!
Exercise 29.5. Identify G₀ for every operator and scalar.

Hint. Use the zeroth power first.

Solution. A vector belongs to this layer when its image under the identity vanishes. The
only possible vector is zero, so this layer is the zero subspace.
-/

theorem zeroLayer (T : End K V) (a : K) : T.genEigenspace a 0 = ⊥ := by
  exact Module.End.genEigenspace_zero

/-!
Exercise 29.6. If T and S commute, prove that S sends each finite layer of T into itself.

Hint. First check S(T−λI)=(T−λI)S, then move S through all k factors.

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
### Workshop 42 · Nilpotence and finite inverses

A nilpotent operator can be large on a chosen input even though enough iterations eventually
annihilate every vector. The finite geometric identity detects the effect of this
termination.

Definition. N is nilpotent if Nᵏ = 0 for some natural k. The smallest positive such k is the
nilpotency index on a nonzero space. The same power must work for all inputs.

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
Lemma 29.3. A nilpotent operator over a field has no eigenvalue other than zero.

Proof. An eigenvector v for a scalar a satisfies Nᵏv = aᵏv. Choose a power killing N. Since
v is nonzero, aᵏ = 0. A field has no nonzero nilpotent scalars, hence a = 0.
-/

theorem nilEigenZero (N : End K V) (a : K) (h : IsNilpotent N)
    (e : N.HasEigenvalue a) : a = 0 := by
  exact (e.isNilpotent_of_isNilpotent h).eq_zero

/-!
Theorem 29.4. If N is nilpotent, then I−N is invertible.

Proof. Choose a positive k with Nᵏ = 0. Multiply the sum of the powers from zero through k−1
by I−N. Adjacent terms cancel, leaving I−Nᵏ = I. Multiplication in the opposite order gives
the same identity.

The cancellation happens in the algebra of operators. Although arbitrary operators may fail
to commute, powers of one operator always commute. The same geometric sum therefore supplies
both a left and a right inverse.
-/

theorem nilFiniteInverse (N : End K V) (h : IsNilpotent N) : IsUnit (1-N) := by
  exact h.isUnit_one_sub

/-!
Example 29.3. For N² = 0 compute (I−N)(I+N).

Calculation. Distribute both factors. The linear terms cancel, leaving I−N². Substitution of
the given square yields the identity, so the geometric sum stops after just two terms.
-/

theorem nilSquareInverse (N : End K V) (h : N^2 = 0) : (1-N)*(1+N) = 1 := by
  calc
    _ = 1-N^2 := by noncomm_ring
    _ = 1 := by rw [h, sub_zero]

/-!
Exercise 29.7. Prove that I+N is invertible whenever N is nilpotent.

Hint. For the positive sign, replace N by −N.

Solution. If Nᵏ = 0 then (−N)ᵏ = (−1)ᵏNᵏ = 0. Apply the previous argument to −N and simplify
the subtraction of a negative operator.
-/

theorem nilPlusUnit (N : End K V) (h : IsNilpotent N) : IsUnit (1+N) := by
  exact h.isUnit_one_add

/-!
Exercise 29.8. For a d-dimensional space, prove N is nilpotent exactly when its
characteristic polynomial is Xᵈ.

Hint. For the polynomial test, use the characteristic polynomial as an annihilating
polynomial.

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
### Workshop 43 · Jordan chains and repeated shears

The identity and a nontrivial shear have the same eigenvalues. The shear drifts farther on
every iteration over the reals. Which part of its matrix records the drift?

Definition. A length-two Jordan chain for λ consists of v,w with v ≠ 0, (T−λI)v = 0 and
(T−λI)w = v. In this ordered pair the associated block has a one just above the diagonal.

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
Lemma 29.4. Multiplying two unit upper triangular two-by-two shears with parameters s,t adds
their parameters.

Proof. In the upper right entry, the first row against the second column gives t+s. The two
diagonal entries remain one, the lower left remains zero, and commutativity of addition
gives the stated order.
-/

theorem shearProduct (s t : K) : !![1,s;0,1] * !![1,t;0,1] = !![1,s+t;0,1] := by
  rw [Matrix.mul_fin_two]
  simp [add_comm]

/-!
Theorem 29.5. The kth power of a shear with parameter t is a shear with parameter kt for all
natural k.

Proof. The identity has parameter zero, proving the initial case. At the next step multiply
the kth power by the original shear. Lemma 29.4 gives kt+t, equal to (k+1)t. Induction
completes the proof.

The chain vectors are independent. If av+bw = 0, applying T−λI gives bv = 0. Since v is
nonzero this forces b = 0, then a = 0. The ordered pair is therefore a basis of its span.
-/

theorem jordanShearPower (t : K) (k : ℕ) :
    (!![1,t;0,1])^k = !![1,(k:K)*t;0,1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, shearProduct, Nat.cast_succ, add_mul, one_mul]

/-!
Example 29.4. Compute the thirtieth power of the real shear with parameter −2.

Calculation. The diagonal remains fixed. Each step adds −2 in the upper right position, so
thirty steps give −60. No intermediate matrix powers need to be written down.
-/

theorem shearIteration : (!![1,(-2:ℝ);0,1])^30 = !![1,-60;0,1] := by
  rw [jordanShearPower]
  norm_num

/-!
Exercise 29.9. Show that following a shear of parameter −t by one of parameter t gives the
identity.

Hint. Use parameter −t for the inverse.

Solution. The two shear parameters sum to zero. A unit upper triangular matrix with upper
right entry zero is exactly the identity.
-/

theorem reverseShear (t : K) : !![1,t;0,1] * !![1,-t;0,1] = 1 := by
  rw [shearProduct, add_neg_cancel, Matrix.one_fin_two]

/-!
Exercise 29.10. Assume Dv = 0, Dw = v and v ≠ 0, where D is the shifted operator. Prove D²w
= 0 but Dw ≠ 0.

Hint. For a presumed eigenvector, compare the nonzero image under T−λI with the required
zero.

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
Scope. Both coefficients vanish for an arbitrary relation on the two vectors. Longer chains
require further steps. Differences of consecutive kernel dimensions count blocks of size at
least k. A second difference isolates exact sizes. The block count uses the dimension
increments once the chain decomposition is given.
-/

/-!
## 30. Primary decomposition and projectors

[Read chapter 30](books/LinearAlgebra.pdf#page=160)

Prerequisites. 15 · Sums and direct decompositions • 28 · Cayley–Hamilton and polynomials •
29 · Nilpotence and Jordan chains.

A direct sum U ⊕ W means every vector is uniquely u+w with u in U and w in W. A projector is
an idempotent map P, so P²=P. Since P(x−Px)=0 and P fixes everything in its image, V=im P ⊕
ker P. The complementary projector I−P satisfies P(I−P)=P−P²=0 and (I−P)²=(I−P)−P(I−P)=I−P.
Neither projector has to preserve angles.

The two summands in a primary decomposition are obtained by applying polynomials in a single
map. They therefore commute. Over a field where the annihilator does not split into linear
factors, keep the irreducible factors intact.

Example 30.1. With P = diag(1,0), I−P projects onto the complementary axis. Their sum
recovers every vector. See Figure 30.
-/

theorem s30Example (x y : ℝ) : (x, (0:ℝ)) + (0,y) = (x,y) := by
  simp

/-!
Theorem 30.1. For a square idempotent P over K, P(I−P) = 0 and (I−P)² = I−P.

Proof. Expand P(I−P)=P−P²=0. Expand (I−P)²=I−P−P+P² and replace P² by P. This leaves I−P. In
particular any vector x is the sum Px+(I−P)x of one vector in the image and one killed by P.

Polynomial projectors. Suppose f and g are coprime polynomials and f(T)g(T)=0. Repeated
polynomial division ends in a nonzero constant, because each remainder step preserves the
common divisors and the degrees decrease. Substituting these identities backwards and
dividing by the constant gives Bézout’s identity uf+vg=1. Evaluate it at T. Every x is
v(T)g(T)x+u(T)f(T)x. The first summand is killed by f(T) and the second by g(T), since
polynomials in T commute. A vector killed by both is zero by the same identity, proving the
sum direct. The two summand maps are polynomial projectors because each acts as identity on
its own kernel summand and zero on the other. Iterating over pairwise coprime powers of
irreducible factors of an annihilator gives primary components. For split χ the factors are
powers of t−a. On each component T−aI is nilpotent, completing the Jordan argument. If every
factor of the annihilator is linear and occurs only once, T is the sum of its eigenvalues
times their projectors.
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
Theorem 30.2. Suppose endomorphisms A and B have product zero in both orders. If U and V
commute with B and A respectively and UA+VB=I, the space is the direct sum of ker A and ker
B.

Proof. Write x=VBx+UAx. Applying A to the first summand gives VABx=0. Applying B to the
second gives UBAx=0. On a vector in both kernels the two summands vanish, so their
intersection is zero. For coprime polynomials f,g with f(T)g(T)=0, substitute A=f(T) and
B=g(T). The polynomial Bézout coefficients evaluated at T give U,V and satisfy the required
commutations. Workshop 46 iterates this argument over primary factors.
-/

theorem bezoutKernelDecomposition {K E : Type} [Field K]
    [AddCommGroup E] [Module K E] (A B U V : Module.End K E)
    (ab : A*B = 0) (ba : B*A = 0) (av : A*V = V*A) (bu : B*U = U*B)
    (identity : U*A+V*B = 1) : IsCompl A.ker B.ker := by
  have split (x : E) : U (A x) + V (B x) = x :=
    DFunLike.congr_fun identity x
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro x hx hy
    simpa [LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hy] using (split x).symm
  · apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨V (B x), ?_, U (A x), ?_, ?_⟩
    · have h : A*V*B = 0 := by rw [av, mul_assoc, ab, mul_zero]
      exact DFunLike.congr_fun h x
    · have h : B*U*A = 0 := by rw [bu, mul_assoc, ba, mul_zero]
      exact DFunLike.congr_fun h x
    · rw [add_comm, split]

/-!
### Problems
-/

/-!
Exercise 30.1. If A² = 3A over the reals, construct projectors onto the 3 and 0 eigenspaces,
allowing zero spaces.

Hint. Scale A so its square equals itself. Subtract that projection from the identity.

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
Exercise 30.2. Show that P fixes every vector in its image if P²=P.

Hint. Write the input as Px.

Solution. For y=Px one has Py=P(Px)=Px=y.
-/

theorem s30Fixed {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (P : V →ₗ[K] V) (h : ∀ x, P (P x) = P x) (y : V)
    (k : y ∈ LinearMap.range P) : P y = y := by
  obtain ⟨x, rfl⟩ := k
  exact h x

/-!
Exercise 30.3. Show that the kernels of f(T) and g(T) meet trivially for coprime f,g,
without assuming fg annihilates T.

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
Exercise 30.4. Find the sum of these two kernels for coprime f,g when fg need not annihilate
T.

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
### Workshop 44 · Commutation and invariant subspaces

Suppose S and T have the same effect in either order. If T has a useful eigenspace, can S
send a vector of that space somewhere else?

Definition. Operators S and T commute when ST = TS. This equality lets one pass S through an
equation involving T. The kernel, image and eigenspaces of T are natural places to test this
idea.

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
Lemma 30.1. If S and T commute, then T(Sx) = S(Tx) for every vector x.

Proof. Apply the operator equality ST = TS to x. By the definition of operator
multiplication this gives S(Tx) = T(Sx). Read the equality in the reverse direction.
-/

theorem commuteAtVector (S T : End K V) (h : Commute S T) (x : V) :
    T (S x) = S (T x) := by
  exact congrArg (fun F : End K V => F x) h.eq.symm

/-!
Theorem 30.3. If S and T commute then S preserves each eigenspace of T.

Proof. Take x with Tx = ax. Lemma 30.1 gives T(Sx) = S(Tx) = S(ax) = aSx. Thus Sx lies in
the same eigenspace, even if Sx is zero.

Commutation changes the order in which the operators act. On an eigenvector this brings T
next to the vector, where it can be replaced by scalar multiplication. Linearity then allows
that scalar to pass through S.
-/

theorem commutePreservesEigen (S T : End K V) (h : Commute S T) (a : K)
    (x : V) (hx : x ∈ T.eigenspace a) :
    S x ∈ T.eigenspace a := by
  rw [eigMembership] at hx ⊢
  rw [commuteAtVector S T h, hx, map_smul]

/-!
Example 30.2. Show that any two finite diagonal matrices over K of the same size commute.

Calculation. Their product is diagonal with ith entry aᵢbᵢ. In the reverse order each entry
becomes bᵢaᵢ. These are equal by commutativity of field multiplication, and both
off-diagonal parts vanish.
-/

theorem commuteTwoScalings
    (a b : n → K) : Commute (diagonal a) (diagonal b) := by
  unfold Commute SemiconjBy
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

/-!
Exercise 30.5. Prove that S preserves the image of T whenever S and T commute.

Hint. For the image start with an explicit preimage.

Solution. Write an image vector as y = Tx. Then Sy = S(Tx) = T(Sx). The last expression
provides Sx as a preimage, proving that Sy belongs to the image.
-/

theorem commutePreservesRange (S T : End K V) (h : Commute S T)
    (y : V) (hy : y ∈ LinearMap.range T) :
    S y ∈ LinearMap.range T := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨S x, commuteAtVector S T h x⟩

/-!
Exercise 30.6. Show that (ST)^k equals S^k T^k whenever S and T commute.

Hint. For powers move the factors past one another before collecting them.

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
### Workshop 45 · Finding a common eigenvector

Two operators can each have eigenvectors without sharing any. Under what conditions does one
operator preserve enough of the other’s structure to guarantee a common direction?

Definition. A common eigenvector is a nonzero v satisfying Sv = av and Tv = bv. The scalars
may be different. A common eigenbasis makes both operators diagonal in the same coordinates.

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
Lemma 30.2. Every nonzero invariant subspace of a finite-dimensional complex operator S
contains an eigenvector of S.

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
Theorem 30.4. Two commuting operators on a nonzero finite-dimensional complex vector space
have a common eigenvector.

Proof. Choose an eigenvalue b of T. Its eigenspace is nonzero, and commutation makes it
invariant under S. Apply Lemma 30.2 there. The resulting eigenvector of S also satisfies Tv
= bv and is nonzero.

The restriction of S to an eigenspace of T is an operator from that eigenspace to itself.
This is the precise point where commutation enters. Once an eigenvector of the restriction
is found, the other eigenvector equation holds by membership.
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
Example 30.3. If a nonzero v is a common eigenvector for S and T with scalars a and b, find
its eigenvalue for ST.

Calculation. Start with T because it acts first. Then S(Tv) = S(bv) = bSv = bav.
Commutativity of scalars gives ab as the eigenvalue, without requiring the operators
themselves to commute.
-/

theorem commonProductValue (S T : End K V) (v : V) (a b : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S*T).HasEigenvector (a*b) v := by
  refine ⟨(eigMembership _ _ _).mpr ?_, hs.2⟩
  rw [mul_apply_eq_comp, ht.apply_eq_smul, map_smul,
    hs.apply_eq_smul, smul_smul, mul_comm b a]

/-!
Exercise 30.7. With the same common eigenvector hypotheses, show that S+T has eigenvalue a+b
on v.

Hint. For the sum use linearity of scalar multiplication.

Solution. Evaluate the sum on v to obtain Sv+Tv = av+bv. Distributivity combines the two
scalar multiples into (a+b)v. The same vector remains nonzero by assumption.
-/

theorem commonSumValue (S T : End K V) (v : V) (a b : K)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S+T).HasEigenvector (a+b) v := by
  refine ⟨(eigMembership _ _ _).mpr ?_, hs.2⟩
  rw [LinearMap.add_apply, hs.apply_eq_smul, ht.apply_eq_smul, add_smul]

/-!
Exercise 30.8. If S and T act by scalars on every member of the same basis, show that S and
T commute.

Hint. For a common eigenbasis compare both composites on the basis vectors.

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
### Workshop 46 · Generalized eigenspace decomposition

An operator with too few eigenvectors may still split the whole space into invariant pieces.
Within each piece, subtracting its eigenvalue leaves a nilpotent operator.

Definition. Write G(a) for the union of the kernels of (T−aI)ᵏ. A direct sum means every
vector is a finite sum of vectors from these spaces, uniquely determined component by
component.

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
Lemma 30.3. The generalized eigenspaces of any operator over a field form an independent
family.

Proof. In a finite relation pick powers killing the individual components. To isolate the
a-component, apply the product of all the other powers. It kills the remaining components.
The product is coprime to the a-power, so the Bézout identity forces the a-component to
vanish too.
-/

theorem primaryPiecesIndependent (T : End K V) : iSupIndep T.maxGenEigenspace := by
  exact T.independent_maxGenEigenspace

/-!
Theorem 30.5. Over an algebraically closed field, a finite-dimensional V is the direct sum
of all the generalized eigenspaces of T.

Proof. If V is zero the empty sum suffices. Otherwise factor χ as a product of the powers
pₐ=(t−a)ᵐ, with m the multiplicity of each distinct root a. Put qₐ=χ/pₐ. At any root a
the value qₐ(a) is nonzero. Thus the qₐ have no common root and their greatest common
divisor is one, since the field is algebraically closed.

The Euclidean algorithm gives polynomials hₐ with ∑ₐ hₐqₐ=1. For more than two terms,
first express the gcd of the first pair and then combine that gcd with the next term,
substituting back each time. For x in V set xₐ=hₐ(T)qₐ(T)x. The identity gives x=∑ₐ xₐ.
Also pₐ(T)xₐ=hₐ(T)χ(T)x=0 by Theorem 28.1, so xₐ belongs to G(a). Lemma 30.3 gives
uniqueness.
-/

theorem primarySplitting [IsAlgClosed K] [FiniteDimensional K V] (T : End K V) :
    iSupIndep T.maxGenEigenspace ∧ (⨆ a, T.maxGenEigenspace a) = ⊤ := by
  exact ⟨primaryPiecesIndependent T, T.iSup_maxGenEigenspace_eq_top⟩

/-!
Example 30.4. Show that the ordinary eigenspace for a is contained in G(a).

Calculation. Every ordinary eigenvector is killed by one application of T−aI. The same is
true of zero. Since order one is among the finite orders, this proves containment.
-/

theorem ordinaryInside (T : End K V) (a : K) :
    T.eigenspace a ≤ T.maxGenEigenspace a := by
  exact Module.End.eigenspace_le_maxGenEigenspace

/-!
Exercise 30.9. Express G(a) as just one layer, assuming dim V = d is finite.

Hint. Compare every layer to the dth layer, using Lemma 29.2 before d and Theorem 29.3
after d.

Solution. Every finite layer with index at most d lies inside the dth by monotonicity. Later
ones equal that layer by stabilization. The union therefore equals the dth layer itself.
-/

theorem primaryAtDimension [FiniteDimensional K V] (T : End K V) (a : K) :
    T.maxGenEigenspace a = T.genEigenspace a (finrank K V) := by
  exact T.maxGenEigenspace_eq_genEigenspace_finrank a

/-!
Exercise 30.10. For D = T−aI on a d-dimensional space, show that the range and the kernel of
Dᵈ meet only in zero.

Hint. Write v=Dᵈw and apply Dᵈ again. Compare the kernels at exponents d and 2d.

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
### Workshop 47 · Counting eigenvalue multiplicities

An eigenvalue may appear more often in a polynomial than the dimension of its ordinary
eigenspace suggests. Which space accounts for the missing dimensions?

Definition. For finite-dimensional V the characteristic polynomial is χ(X) = det(XI−T). The
algebraic multiplicity of a is the exponent of X−a in χ. The geometric multiplicity is the
dimension of its ordinary eigenspace.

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
Lemma 30.4. For a finite-dimensional operator T, a scalar a is an eigenvalue exactly when
χ(a) = 0.

Proof. Evaluation gives det(aI−T). This vanishes exactly when the square map aI−T has a
nonzero kernel, which is precisely the existence of a nonzero vector v satisfying Tv = av.
-/

theorem rootSpectrumTest [FiniteDimensional K V] (T : End K V) (a : K) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a := by
  exact T.hasEigenvalue_iff_isRoot_charpoly a

/-!
Theorem 30.6. In finite dimension the algebraic multiplicity of a equals the dimension of
G(a).

Proof. Put D=T−aI and d=dim V. By Exercise 30.9 and Exercise 30.10, G(a)=ker Dᵈ
intersects im Dᵈ trivially. Their dimensions sum to d by Theorem 17.1, giving a direct
sum. Both spaces are D-invariant since D commutes with Dᵈ.

On G(a) the map D is nilpotent. Choose a basis adapted to the increasing kernels,
extending the basis at each layer. Since D sends every layer into the preceding one, the
matrix is strictly upper triangular. This block contributes X raised to dim G(a) to the
characteristic polynomial of D. On im Dᵈ the restriction is injective by the trivial
intersection, hence invertible, so its characteristic polynomial has nonzero constant
term. The two block polynomials multiply. Finally det(XI−D)=det((X+a)I−T), so the
multiplicity of zero for D equals the multiplicity of a for T.
-/

theorem primaryMultiplicity [FiniteDimensional K V] (T : End K V) (a : K) :
    finrank K (T.maxGenEigenspace a) = T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_maxGenEigenspace_eq T a

/-!
Example 30.5. What is the characteristic polynomial of the identity on a d-dimensional
space?

Calculation. In every basis XI−I is diagonal with each diagonal entry X−1. Multiplying its d
diagonal entries gives (X−1)ᵈ, including the empty product one when d = 0.
-/

theorem identityCharExample [FiniteDimensional K V] :
    (1 : End K V).charpoly = (Polynomial.X-1)^finrank K V := by
  exact LinearMap.charpoly_one

/-!
Exercise 30.11. Bound the dimension of any finite layer Gₖ by the algebraic multiplicity of
its scalar.

Hint. Place the kth layer inside G(a) before applying Theorem 30.6.

Solution. Every vector in the layer lies in G(a) by definition. Subspace inclusion bounds
its dimension by dim G(a). The multiplicity formula identifies this last number.
-/

theorem layerMultiplicityBound [FiniteDimensional K V] (T : End K V) (a : K) (k : ℕ) :
    finrank K (T.genEigenspace a k) ≤ T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_genEigenspace_le T a k

/-!
Exercise 30.12. Prove that geometric multiplicity is at most algebraic multiplicity.

Hint. Remember which layer represents the ordinary eigenspace.

Solution. The ordinary eigenspace is the layer of order one. Apply the preceding dimension
bound at that order. A nontrivial generalized chain can make the inclusion strict.
-/

theorem geometricBelowAlgebraic [FiniteDimensional K V] (T : End K V) (a : K) :
    finrank K (T.eigenspace a) ≤ T.charpoly.rootMultiplicity a := by
  exact LinearMap.finrank_eigenspace_le T a

end

/-!
Reading note. The term T.charpoly.rootMultiplicity a counts factors even when a is not a
root. The root condition in Lemma 30.4 is therefore logically separate from the dimension
formula.
-/

/-!
### Workshop 48 · Square roots of triangular blocks

A diagonal square root determines the two diagonal entries of a triangular candidate. What
must its remaining entry be, and when can those two root choices obstruct the construction?

Definition. A square root of A is a matrix B with B² = A. Here the block is two by two. Its
diagonal entries are u² and w², supplied with the chosen scalar roots u and w.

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
Lemma 30.5. Square the upper triangular matrix whose rows are (u,t) and (0,w).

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
Theorem 30.7. If u+w ≠ 0, the block with diagonal u²,w² and upper right entry b has a
triangular square root with upper right entry b/(u+w).

Proof. Use Lemma 30.5 with t = b/(u+w). Nonvanishing of u+w makes the product (u+w)t equal
to b. The diagonal terms are already correct and the lower left entry remains zero.

For a size-two Jordan block with nonzero complex diagonal λ, choose a scalar square root u
of λ twice. The sum 2u is then nonzero. The off-diagonal entry is forced by a linear
equation even though the original problem is quadratic.
-/

theorem triangularRoot (u w b : K) (h : u+w ≠ 0) :
    (!![u, b/(u+w); 0,w] : Matrix (Fin 2) (Fin 2) K)^2 =
    !![u^2, b; 0,w^2] := by
  rw [twoBlockSquare, mul_div_cancel₀ _ h]

/-!
Example 30.6. Find a real square root of the matrix with rows (4,9) and (0,1).

Calculation. Take u = 2 and w = 1. The sum is 3, so divide 9 by 3. The matrix with rows
(2,3) and (0,1) squares to the required matrix.
-/

theorem blockRootExample : (!![(2:ℝ),3;0,1])^2 = !![4,9;0,1] := by
  rw [twoBlockSquare]
  norm_num

/-!
Exercise 30.13. Show that every triangular candidate with diagonal u,−u has a diagonal
square, regardless of its upper right entry t.

Hint. In Lemma 30.5, set w=−u and inspect the coefficient of t.

Solution. The coefficient of t is u−u = 0. Both diagonal squares equal u². Thus the square
is diagonal with equal diagonal entries for every t.
-/

theorem oppositeRootsCancel (u t : K) : (!![u,t;0,-u])^2 = !![u^2,0;0,u^2] := by
  rw [twoBlockSquare]
  simp

/-!
Exercise 30.14. For u+w ≠ 0, prove that triangular matrices with these fixed diagonal
entries and equal squares have equal upper right entries.

Hint. Compare the off-diagonal entries before using cancellation.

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
direction. Lemma 30.5 isolates the only entry for which square root choices interact.
-/

/-!
Scope. The complement of an idempotent is idempotent and its product with the original
vanishes.
-/

/-!
## 31. Inner products and inequalities

[Read chapter 31](books/LinearAlgebra.pdf#page=170)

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

A norm is nonnegative, vanishes exactly at zero, is absolutely homogeneous and satisfies the
triangle inequality. Here it is the square root of the inner product of a vector with
itself. Cauchy–Schwarz will supply the triangle inequality. Appendix A fixes the associated
distance and limit conventions.

Example 31.1. For x = (1,2), y = (2,1), the dot product is 4 and the product of lengths is
5.
-/

theorem s31Example :
    ((1:ℝ)*2 + 2*1 = 4) ∧
    Real.sqrt (1^2+2^2) * Real.sqrt (2^2+1^2) = 5 := by
  norm_num

/-!
Theorem 31.1. In a real inner product space, |⟨x,y⟩| ≤ ‖x‖ ‖y‖.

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
### Problems
-/

/-!
Exercise 31.1. Find the maximum of 3x + 4y on x² + y² = 1.

Hint. Normalize the coefficient vector (3,4) to a unit vector.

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
Exercise 31.2. Check the squared Cauchy–Schwarz gap for vectors (1,2) and (2,1).

Hint. Use squared lengths to avoid radicals.

Solution. The gap is 5·5−4²=9. Its positivity agrees with the fact that the vectors point in
different directions.
-/

theorem s31Gap : (1^2+2^2:ℝ)*(2^2+1^2) - (1*2+2*1)^2 = 9 := by
  norm_num

/-!
Exercise 31.3. Derive the two-coordinate squared Cauchy–Schwarz bound for real numbers
a,b,c,d.

Hint. Look for the square of a determinant.

Solution. The difference (a²+b²)(c²+d²)−(ac+bd)² expands to (ad−bc)², which is nonnegative.
-/

theorem s31Planar (a b c d : ℝ) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  nlinarith [sq_nonneg (a*d-b*c)]

/-!
Exercise 31.4. Prove the reverse triangle inequality in any real inner product space.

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
### Workshop 49 · Inner products and perpendicular vectors

Knowing the lengths of two vectors does not determine the length of their sum. What extra
measurement tells us whether they reinforce or cancel each other?

Definition. On a real space, an inner product is a symmetric bilinear pairing with ⟨x,x⟩
positive for x ≠ 0. Put ‖x‖ = √⟨x,x⟩. Vectors are orthogonal when their inner product
vanishes.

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
Lemma 31.1. In a real inner product space, ⟨x,x⟩ vanishes exactly when x is zero.

Proof. Positive definiteness makes the self-pairing strictly positive for every nonzero
vector. Conversely bilinearity gives ⟨0,0⟩ = 0, proving that zero is the sole exception.
-/

theorem innerDefinite (x : H) : ⟪x, x⟫ = 0 ↔ x = 0 := by
  exact inner_self_eq_zero

/-!
Theorem 31.2. The squared length of x+y is ‖x‖²+2⟨x,y⟩+‖y‖² for real inner product spaces.

Proof. Pair x+y with itself and distribute in both arguments. The two diagonal terms give
the squared lengths. Symmetry identifies the two remaining terms, producing twice the inner
product.

Two cross terms appear when the inner product expands. Their equality uses real symmetry. In
a complex space they are conjugates, and their sum becomes twice the real part of one term.
-/

theorem expandNormSum (x y : H) :
    ‖x+y‖^2 = ‖x‖^2 + 2*⟪x, y⟫ + ‖y‖^2 := by
  exact norm_add_sq_real x y

/-!
Example 31.2. Orthogonal vectors of lengths three and four have a sum of length five.

Calculation. Their mixed term vanishes. The squared length of the sum is therefore 3²+4² =
25. A norm is nonnegative, so only the positive square root is possible.
-/

theorem orthogonalFive (x y : H) (h : ⟪x, y⟫ = 0)
    (hx : ‖x‖ = 3) (hy : ‖y‖ = 4) : ‖x+y‖ = 5 := by
  have e := expandNormSum x y
  rw [h, hx, hy] at e
  nlinarith [norm_nonneg (x+y)]

/-!
Exercise 31.5. Show that the squared diagonal lengths of a parallelogram sum to twice the
sum of the squares of two adjacent side lengths.

Hint. Expand both squared norms.

Solution. Represent the diagonals by x+y and x−y. Their expanded squares contain opposite
mixed terms, which cancel. The two copies of each squared side length remain.
-/

theorem parallelogramIdentity (x y : H) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Exercise 31.6. Recover the real inner product from the difference between the squared
lengths of x+y and x−y.

Hint. Subtract those same expansions instead of adding them.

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
### Workshop 50 · Cauchy–Schwarz and the triangle inequality

A direction measurement should never exceed the total length of a vector. How can we justify
that intuition using only the axioms of an inner product?

Definition. The Cauchy–Schwarz inequality bounds the absolute pairing by the product of the
lengths. For nonzero real vectors, dividing by that product gives a number in \[−1,1\], the
cosine of their angle.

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
Lemma 31.2. For real t, the square of ‖x−ty‖ is ‖x‖²−2t⟨x,y⟩+t²‖y‖².

Proof. Use the squared difference identity with ty as the second vector. Bilinearity gives
the factor t in the pairing, and squaring the norm of ty removes the sign of t.
-/

theorem distanceQuadratic (x y : H) (t : ℝ) :
    ‖x-t • y‖^2 = ‖x‖^2-2*t*⟪x, y⟫+t^2*‖y‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-!
Theorem 31.3. For any two vectors in a real inner product space, |⟨x,y⟩| ≤ ‖x‖ ‖y‖.

Proof. If y = 0 both sides vanish. Otherwise put t = ⟨x,y⟩/‖y‖² in the distance quadratic.
Nonnegativity gives ⟨x,y⟩² ≤ ‖x‖²‖y‖² after multiplication by ‖y‖². Take nonnegative roots.

The vector x−ty measures what remains after subtracting a multiple of y. Choosing t to make
that remainder perpendicular to y removes the cross term. A nonnegative squared remainder
becomes the desired inequality after clearing the denominator.
-/

theorem cauchyReal (x y : H) : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := by
  exact abs_real_inner_le_norm x y

/-!
Example 31.3. Measuring x against a unit vector e yields |⟨e,x⟩| ≤ ‖x‖.

Calculation. Cauchy–Schwarz supplies the bound ‖e‖ ‖x‖. The norm of a unit vector is exactly
one, so multiplication leaves the length of x unchanged.
-/

theorem unitMeasurement (e x : H) (he : ‖e‖ = 1) :
    |⟪e, x⟫| ≤ ‖x‖ := by
  simpa [he] using cauchyReal e x

/-!
Exercise 31.7. Derive ‖x+y‖ ≤ ‖x‖+‖y‖ for real inner product spaces.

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
Exercise 31.8. Show that the absolute difference of two lengths cannot exceed the length of
the difference.

Hint. Write x as the sum of y and a displacement.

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
Scope. This absolute-value inequality is stated for real inner products, without a dimension
bound.
-/

/-!
## 32. Orthogonality and distance

[Read chapter 32](books/LinearAlgebra.pdf#page=175)

Prerequisites. 31 · Inner products and inequalities.

The symbol x ⊥ y means ⟨x,y⟩=0. For a subspace S, the orthogonal complement S⊥ consists of
all vectors perpendicular to every vector in S. It is a subspace by linearity. In three
dimensions the complement of the xy-plane consists exactly of multiples of (0,0,1), as
testing the first two coordinate vectors shows. A list is orthonormal if each length is one
and distinct members are mutually perpendicular.

If the orthonormal family spans, the projection residual is zero. This is precisely the
equality case that converts the finite Bessel bound into the sum-of-squares identity for
coordinates.

Example 32.1. For (3,0) and (0,4), the squared length of the sum is 9 + 16 = 25. See Figure
32.
-/

theorem s32Example : ((3:ℝ)+0)^2 + (0+4)^2 = 25 := by
  norm_num

/-!
Theorem 32.1. Orthogonal x and y in a real inner product space satisfy ‖x+y‖² = ‖x‖² + ‖y‖².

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
Theorem 32.2. For any orthonormal family in a real inner product space, the sum of squared
coefficients over any finite selection of its vectors is at most the squared norm of the
input. This is Bessel’s inequality.

Proof. Let p be the sum of the selected vectors weighted by their coefficients against x.
Pairing x−p with any selected vector gives zero by orthonormality. Hence x−p is
perpendicular to p. Pythagoras gives ‖x‖²=‖p‖²+‖x−p‖². On expanding the first square, all
cross terms vanish and every diagonal coefficient is multiplied by one. Drop the nonnegative
residual square to obtain the bound.
-/

theorem besselSelection {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : I → E) (h : Orthonormal ℝ u) (x : E) (s : Finset I) :
    ∑ i ∈ s, ‖inner ℝ (u i) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  Orthonormal.sum_inner_products_le x h

/-!
Theorem 32.3. In a real inner product space the sum of the squares of the two diagonal
lengths of a parallelogram equals twice the sum of the squares of its two side lengths.

Proof. The diagonals are x+y and x−y. Expanding their squared norms using the inner product
gives the same two pure squares in each expression. One expansion adds 2⟨x,y⟩ and the other
subtracts it. Adding the expansions leaves precisely two copies of each pure square.
-/

theorem diagonalSumLaw {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
### Problems
-/

/-!
Exercise 32.1. If real vectors satisfy ‖x+y‖ = ‖x−y‖, must they be orthogonal?

Hint. Square both sides and subtract the two expansions.

Solution. Subtract the squared lengths. Their difference is 4⟨x,y⟩, so the inner product
vanishes.
-/

theorem s32EqualLengths {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (h : ‖x+y‖ = ‖x-y‖) : inner ℝ x y = 0 := by
  have e : ‖x+y‖^2 = ‖x-y‖^2 := by rw [h]
  rw [norm_add_sq_real, norm_sub_sq_real] at e
  linarith

/-!
Exercise 32.2. Compute the squared distance between (3,0) and (0,4).

Hint. Subtract the coordinates.

Solution. The difference (3,−4) has squared length 9+16=25.
-/

theorem s32Distance : (3:ℝ)^2 + (-4:ℝ)^2 = 25 := by
  norm_num

/-!
Exercise 32.3. Verify the parallelogram law over the reals.

Hint. Add the squared length expansions.

Solution. The cross terms cancel, leaving twice each original squared length.
-/

theorem s32Parallelogram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Exercise 32.4. Recover the real inner product from four times its value expressed as a
difference of squares.

Hint. Subtract rather than add the expansions.

Solution. The two pure squared lengths disappear. The two remaining terms have opposite
signs before subtraction, so their difference is 4⟨x,y⟩.
-/

theorem s32Polarization {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x+y‖^2 - ‖x-y‖^2 = 4 * inner ℝ x y := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-!
Scope. The squared-norm identity assumes real orthogonality and permits zero vectors.
-/

/-!
## 33. Projection and best approximation

[Read chapter 33](books/LinearAlgebra.pdf#page=178)

Prerequisites. 30 · Primary decomposition and projectors • 32 · Orthogonality and distance.

For a nonzero real direction u, a point tu on its line has perpendicular residual when
0=⟨u,x−tu⟩=⟨u,x⟩−t‖u‖². Thus the projection is p=(⟨x,u⟩/‖u‖²)u. Its matrix is uuᵀ/(uᵀu). For
a real subspace S with orthonormal basis as columns of Q, the projection matrix P=QQᵀ sums
the components along those columns. Then x=Px+(I−P)x splits into a component in S and a
normal component in S⊥.

The foot of a perpendicular is characterized by two conditions. It belongs to the target
space, and the difference from the original point is orthogonal to every target vector. A
perpendicular residual alone does not determine the foot without membership.

Example 33.1. The closest point on y = x to (4,0) is (2,2). The residual (2,−2) is
perpendicular to (1,1). See Figure 33.
-/

theorem s33Example (t : ℝ) :
    (4-t)^2+(0-t)^2 = 8+2*(t-2)^2 := by
  ring

/-!
Theorem 33.1. If the real residual x−p is perpendicular to q−p, then ‖x−p‖² ≤ ‖x−q‖².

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
### Problems
-/

/-!
Exercise 33.1. Find the closest point on the plane x + y + z = 0 to (3,1,2).

Hint. Subtract a multiple of the normal (1,1,1) and solve for the multiple using the plane
equation.

Solution. Subtract a multiple t of (1,1,1) to make the sum 0. Since 6−3t = 0, the answer is
(1,−1,0).
-/

theorem s33Plane (x y z : ℝ) (h : x+y+z=0) :
    (x-3)^2+(y-1)^2+(z-2)^2 = 12+(x-1)^2+(y+1)^2+z^2 := by
  linarith

/-!
Exercise 33.2. Check the perpendicularity of the residual at (2,2) for the diagonal line and
target (4,0).

Hint. Dot the residual with (1,1).

Solution. The dot product is 2−2=0, as required.
-/

theorem s33Residual : ((4:ℝ)-2)*1 + (0-2)*1 = 0 := by
  norm_num

/-!
Exercise 33.3. Show that no other diagonal point is as close to (4,0).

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
Exercise 33.4. Prove uniqueness for the nearest point using only the perpendicular residual
and an equally good competitor.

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
### Workshop 51 · Orthogonal complements and projections

To split a vector into a component along a subspace and a perpendicular remainder, which
conditions determine the two components uniquely?

Definition. For a real subspace S, the orthogonal complement Sᗮ consists of all vectors
perpendicular to every member of S. In finite dimensions the orthogonal projection P sends x
to its unique component in S along Sᗮ.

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
Lemma 33.1. The orthogonal projection of x onto a finite-dimensional real subspace S belongs
to S.

Proof. Choose an orthonormal basis of S. The projection is the sum of the corresponding
coordinate components of x. Each summand lies in S, so their sum does too.
-/

theorem projectionRange (S : Submodule ℝ H) [FiniteDimensional ℝ S] (x : H) :
    S.starProjection x ∈ S := by
  exact S.starProjection_apply_mem x

/-!
Theorem 33.2. For finite-dimensional S and every real vector x, exactly one p in S satisfies
x−p ∈ Sᗮ.

Proof. Project onto an orthonormal basis of S to obtain p. Its residual pairs to zero with
every basis vector and hence with S. For two candidates p,q, their difference lies in both S
and Sᗮ. Its squared length vanishes, proving uniqueness.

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
Example 33.2. A three-dimensional subspace S of a five-dimensional real inner product space
has orthogonal complement of dimension two.

Calculation. An orthonormal basis of S followed by one of Sᗮ gives a basis of the whole
space by orthogonal splitting. Thus their dimensions add to five. Subtracting three gives
two.
-/

theorem perpendicularDimension [FiniteDimensional ℝ H] (S : Submodule ℝ H)
    (h : finrank ℝ H = 5) (k : finrank ℝ S = 3) :
    finrank ℝ Sᗮ = 2 := by
  have e := S.finrank_add_finrank_orthogonal
  omega

/-!
Exercise 33.5. Prove that projecting twice onto the same finite-dimensional subspace has the
same effect as projecting once.

Hint. Project a vector already in S.

Solution. The first projection belongs to S. It already decomposes as itself plus the zero
vector in Sᗮ. By uniqueness the second projection must leave it unchanged.
-/

theorem projectTwice (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x : H) : S.starProjection (S.starProjection x) = S.starProjection x := by
  exact Submodule.starProjection_eq_self_iff.mpr (projectionRange S x)

/-!
Exercise 33.6. For a real unit vector e, express the orthogonal projection of x onto its
span.

Hint. Compute the component along a unit vector.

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
Scope. The comparison is with one competitor. To minimize over a set, check the hypothesis
for every competitor.
-/

/-!
## 34. Gram–Schmidt and QR

[Read chapter 34](books/LinearAlgebra.pdf#page=182)

Prerequisites. 13 · Independence and exchange • 33 · Projection and best approximation.

Given n independent real columns a₁,…,aₙ of length m, seek A=QR with Q having orthonormal
columns and R upper triangular with positive diagonal. This is thin QR, with Q of size m by
n and R of size n by n. A square Q with QᵀQ=I is called orthogonal. Full QR extends the
columns of Q to an orthonormal basis of the whole space and appends zero rows to R.

A zero residual in Gram–Schmidt detects a redundant column. For a full column rank
factorization A=QR with orthonormal columns, AᵀA=RᵀR gives the triangular factorization of
the Gram matrix discussed in Chapter 38.

Example 34.1. Subtracting the component of (3,4) along (1,0) leaves (0,4). Dividing by 4
gives the second unit vector. See Figure 34.
-/

theorem s34Example : ((3:ℝ),(4:ℝ)) - (3:ℝ) • ((1:ℝ),(0:ℝ)) = (0,4) := by
  norm_num [Prod.ext_iff]

/-!
Theorem 34.1. If u is a real unit vector, then v−⟨u,v⟩u is perpendicular to u.

Proof. Suppose q₁,…,q\_\{j−1\} are orthonormal and span the preceding columns. Set
rᵢⱼ=⟨qᵢ,aⱼ⟩ for i<j and w=aⱼ−∑\_\{i<j\}rᵢⱼqᵢ. Taking the inner product with qₖ leaves
⟨qₖ,aⱼ⟩−rₖⱼ=0. For a single unit u this is the identity ⟨u,v−⟨u,v⟩u⟩=⟨u,v⟩−⟨u,v⟩·1.
Independence forces w ≠ 0. Put rⱼⱼ=‖w‖ and qⱼ=w/rⱼⱼ. The expanded list is orthonormal and
spans the first j inputs, since aⱼ=∑\_\{i≤j\}rᵢⱼqᵢ. Starting with the empty list proves the
factorization column by column. A zero residual signals dependence, so stop or skip the
column and pivot to an independent one. Classical Gram–Schmidt takes all coefficients
against aⱼ. The modified procedure subtracts one projection at a time and measures against
the current residual. In exact arithmetic classical and modified Gram–Schmidt give the same
coefficients and residuals because previously removed directions are orthogonal to the
current one. In floating point the modified procedure can reduce the influence of previously
unremoved components, and a second pass may be needed.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem orthogonalStep (u v : H) (h : ‖u‖ = 1) :
    inner ℝ u (v - inner ℝ u v • u) = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      h, one_pow, mul_one, sub_self]

end

/-!
### Problems
-/

/-!
Exercise 34.1. Apply Gram–Schmidt to (1,1) followed by (1,0).

Hint. Normalize (1,1) before taking the first projection coefficient.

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
Exercise 34.2. Compute the squared length after removing the horizontal part of (3,4).

Hint. The first component becomes zero.

Solution. The residual is (0,4) and its squared length is 16.
-/

theorem s34Length : ((3:ℝ)-3)^2 + 4^2 = 16 := by
  norm_num

/-!
Exercise 34.3. Show that a projection coefficient against a unit vector is forced by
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
Exercise 34.4. For a thin real QR factorization with orthonormal columns prove AᵀA=RᵀR.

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
### Workshop 52 · Orthonormal lists and Gram–Schmidt

How can a skew coordinate system be straightened while keeping each successive span
unchanged? The key is to remove components in directions already chosen.

Definition. An orthonormal list consists of unit vectors perpendicular in pairs.
Gram–Schmidt subtracts the components along earlier unit vectors and divides the resulting
residual by its length.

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
Lemma 34.1. If ‖e‖ = 1, the vector x−⟨e,x⟩e is perpendicular to e.

Proof. Pair the residual with e and distribute across the subtraction. Bilinearity gives
⟨e,x⟩−⟨e,x⟩⟨e,e⟩. The final self-pairing equals ‖e‖² = 1, so the two terms cancel exactly.
-/

theorem unitResidual (e x : H) (h : ‖e‖ = 1) :
    ⟪e, x-⟪e, x⟫ • e⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [h]

/-!
Theorem 34.2. For an independent finite list of real vectors, normalized Gram–Schmidt yields
an orthonormal list with the same span.

Proof. Proceed by induction. Subtracting the earlier projections makes the new residual
perpendicular to the earlier unit vectors. Dependence would follow if it vanished. Normalize
it. The triangular subtraction and nonzero rescaling preserve each successive span,
including the final one.

At stage j the new residual differs from vⱼ by a combination of older directions.
Subtracting these terms preserves the span in both directions. The residual is perpendicular
to every old direction because each corresponding coefficient was chosen to cancel its
pairing.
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
Example 34.2. For a unit vector e perpendicular to z, removing the e component from 3e+z
leaves exactly z.

Calculation. The pairing of e with 3e+z is three times its squared norm plus zero, hence
three. Subtracting 3e from the original sum leaves z.
-/

theorem removeThreeCopies (e z : H) (h : ‖e‖ = 1) (k : ⟪e, z⟫ = 0) :
    (3:ℝ) • e+z-⟪e, (3:ℝ) • e+z⟫ • e = z := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [h, k]

/-!
Exercise 34.5. Prove that an orthonormal family in a real inner product space is linearly
independent.

Hint. Test a relation against each list member.

Solution. Take a finite linear relation and pair its sum with any indexed vector in the
relation. Every other coefficient disappears by orthogonality. Unit length forces the
selected coefficient to vanish.
-/

theorem orthonormalIndependent {ι : Type} (u : ι → H) (h : Orthonormal ℝ u) :
    LinearIndependent ℝ u := by
  exact h.linearIndependent

/-!
Exercise 34.6. Prove that the unnormalized Gram–Schmidt residuals through index j span
exactly the original prefix, even for dependent input.

Hint. Compare the original and residual vectors before normalization.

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
### Workshop 53 · Coordinates and linear functionals

A linear functional assigns one number to a vector. Can all of its values be recovered by
measuring against a single fixed vector?

Definition. In a finite-dimensional real inner product space every linear functional is
continuous. Its representing vector y satisfies F(x) = ⟨y,x⟩ for every x. This is the
finite-dimensional Riesz representation theorem.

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
Lemma 34.2. For a finite orthonormal basis b of a real inner product space, x equals the sum
of ⟨bᵢ,x⟩bᵢ.

Proof. Expand x in b and pair with bᵢ. Orthogonality eliminates all terms except the ith,
and the self-pairing equals one. This identifies every coefficient in the expansion.
-/

theorem orthogonalCoordinates {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (x : H) :
    ∑ i, ⟪b i, x⟫ • b i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

/-!
Theorem 34.3. On a finite-dimensional real inner product space, every linear functional F
has a unique vector y representing it by F(x) = ⟨y,x⟩.

Proof. Choose an orthonormal basis and sum F(bᵢ)bᵢ over it. Pairing this sum with x gives F
applied to the coordinate expansion of x. For uniqueness, the difference between two
representatives is orthogonal to itself and hence zero.

If e₁ through eₙ is an orthonormal basis, the values F(eᵢ) are the coordinates of the
desired vector. Inserting that vector into the inner product reconstructs F on each basis
vector and therefore on all finite linear combinations.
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
Example 34.3. The real functional on pairs given by 2x−3y is the dot product with (2,−3).

Calculation. The standard coordinate directions have functional values 2 and −3. Their
weighted sum is (2,−3). The dot product with (x,y) is 2x+(−3)y, exactly the proposed
functional.
-/

theorem planarFunctional (x y : ℝ) : 2*x-3*y =
    ⟪(WithLp.toLp 2 ![(2:ℝ), -3] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![x, y]⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

/-!
Exercise 34.7. Show that if ⟨u,x⟩ = ⟨v,x⟩ for every x in a real inner product space, then u
= v.

Hint. Test the difference of the representing vectors.

Solution. Subtract the two pairings and insert x = u−v. The resulting self-pairing of u−v
vanishes. Positive definiteness makes the difference zero, so the two vectors agree.
-/

theorem equalMeasurements (u v : H) (h : ∀ x : H, ⟪u, x⟫ = ⟪v, x⟫) :
    u = v := by
  exact ext_inner_right ℝ h

/-!
Exercise 34.8. Show that the sum of squared real coordinates in a finite orthonormal basis
equals the squared norm.

Hint. Expand x in orthonormal coordinates and pair with x.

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
### Workshop 54 · QR and Cholesky factorizations

An orthonormal basis adapted to a list of columns can simplify the entire matrix. Why do the
coefficients below the diagonal disappear?

Definition. For square real data, QR represents each column in an orthonormal basis Q with
upper triangular coefficient matrix R. Cholesky seeks a triangular factor R with A = RᵀR for
a positive definite A.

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
Lemma 34.3. For real columns v and an orthonormal basis b with the same finite indexing, the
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
Theorem 34.4. For r real vectors in dimension r, an orthonormal basis exists in which column
i has zero coefficients at all later indices j > i.

Proof. Run Gram–Schmidt in column order. Keep the nonzero normalized residuals at their
original indices. Fill discarded positions by completing these vectors to an orthonormal
basis. Each original column belongs to the span of retained residuals through its own index,
hence has no later component.

A zero residual means the column already lies in the preceding span. When completing the
orthogonal family, add missing directions perpendicular to all nonzero residuals. Every
column remains a combination of directions with indices no larger than its own.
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
Example 34.4. With orthonormal directions e,f, find the coefficients of the second column
2e+5f along these directions.

Calculation. Pairing with e gives 2⟨e,e⟩+5⟨e,f⟩ = 2. Pairing with f kills the first term
instead, leaving 5. Thus the second column of R is (2,5).
-/

theorem qrColumnExample (e f : H) (u : ‖e‖ = 1) (v : ‖f‖ = 1)
    (h : ⟪e, f⟫ = 0) :
    ⟪e, (2:ℝ) • e+(5:ℝ) • f⟫ = 2 ∧ ⟪f, (2:ℝ) • e+(5:ℝ) • f⟫ = 5 := by
  have k : ⟪f, e⟫ = 0 := (real_inner_comm _ _).trans h
  simp [inner_add_right, real_inner_smul_right, u, v, h, k]

/-!
Exercise 34.9. For real square matrices Q,R satisfying QᵀQ = I, prove (QR)ᵀ(QR) = RᵀR.

Hint. Substitute QR into the Gram product.

Solution. Transpose the product and reassociate the four factors so that Qᵀ and Q are
adjacent. Substitute the identity and simplify. No invertibility of R is needed.
-/

theorem qrGram {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (h : Qᵀ*Q = 1) : (Q*R)ᵀ*(Q*R) = Rᵀ*R := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
    h, Matrix.one_mul]

/-!
Exercise 34.10. Verify that the upper triangular matrix R with rows (2,1) and (0,3)
satisfies RᵀR = \[\[4,2\],\[2,10\]\].

Hint. Multiply the proposed triangular factor by its transpose in the specified order.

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
Scope. A single orthogonalization step uses a unit direction. Normalizing the result
requires a nonzero residual.
-/

/-!
## 35. Least squares and normal equations

[Read chapter 35](books/LinearAlgebra.pdf#page=189)

Prerequisites. 18 · Four subspaces and products • 33 · Projection and best approximation •
34 · Gram–Schmidt and QR.

When A has m rows and n columns with m>n, the system is overdetermined. Even with
inconsistent data b one can minimize ‖b−Ax‖². Project b onto im A by using an orthonormal
basis of the column space. Its projection equals Ax for some x, so a minimizer exists. The
residual r=b−Ax is perpendicular to every column exactly when Aᵀr=0, giving the normal
equations AᵀAx=Aᵀb. These equations suffice by the nearest-point theorem. Conversely a
minimizer must give the unique projected point.

AᵀA has the same kernel as A because xᵀAᵀAx=‖Ax‖². Full column rank makes the minimizer
unique. If the columns are dependent the fitted vector remains unique, while adding a kernel
vector leaves the fit unchanged.

Example 35.1. The matrix with rows (1,2),(2,4) has rank one. Its Gram matrix has rows
(5,10),(10,20), again rank one. See Figure 35.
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
Theorem 35.1. For every real matrix A, rank(AᵀA) = rank A.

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
Lemma 35.1. For two observations a,b and any constant fit t, its squared loss exceeds the
loss at m=(a+b)/2 by exactly 2(t−m)². Thus the mean is the unique optimal constant.

Proof. Write t−a=(t−m)+(m−a) and t−b=(t−m)+(m−b). In the sum of squares the mixed terms
cancel because (m−a)+(m−b)=0. The remaining extra loss is nonnegative, vanishing exactly
at t=m. This is the one-dimensional version of the projection argument below.
-/

theorem meanLossGap (a b t : ℝ) :
    let m := (a+b)/2
    (t-a)^2+(t-b)^2 - ((m-a)^2+(m-b)^2) = 2*(t-m)^2 ∧
      ((t-a)^2+(t-b)^2 ≤ (m-a)^2+(m-b)^2 ↔ t=m) := by
  dsimp only
  constructor
  · ring
  · constructor
    · intro h
      by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    · intro h
      rw [h]

/-!
### Problems
-/

/-!
Exercise 35.1. Find the least-squares constant fitting observations 1, 2 and 6.

Hint. Force the sum of the residuals from the fitted constant to be zero.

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
Exercise 35.2. Check the residual sum for the constant fit to 1, 2 and 6.

Hint. Subtract 3 from each observation.

Solution. The residual vector (−2,−1,3) pairs to zero with the all-ones design column.
-/

theorem s35ResidualSum : ((1:ℝ)-3) + (2-3) + (6-3) = 0 := by
  norm_num

/-!
Exercise 35.3. Fit a constant to 1 and 5 with weights 3 and 1. Find the minimizer and value.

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
Exercise 35.4. Show why changing coefficients along a kernel direction leaves the fitted
vector unchanged.

Hint. Use additivity of matrix multiplication by a vector.

Solution. If Av=0 then A(x+v)=Ax+Av=Ax. Therefore the residuals and every weighted loss are
identical.
-/

theorem s35SameFit {m n : Type} [Fintype n] (A : Matrix m n ℝ)
    (x v : n → ℝ) (h : A *ᵥ v = 0) : A *ᵥ (x+v) = A *ᵥ x := by
  rw [Matrix.mulVec_add, h, add_zero]

/-!
### Workshop 55 · Nearest points and least squares

Many inconsistent systems ask for the closest attainable output. Why can walking within the
output space never improve on the perpendicular projection?

Definition. For a linear map A, least squares minimizes ‖b−Ax‖. The pseudoinverse picks the
minimum-norm input among such minimizers. In finite dimensions the closest output is the
projection onto the range.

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
Lemma 35.2. For finite-dimensional real S, the projection residual x−Px is perpendicular to
any y in S.

Proof. The residual lies in Sᗮ. Its pairing with every member of S therefore vanishes by the
definition of the orthogonal complement and symmetry of the real inner product.
-/

theorem projectionResidualPair (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ⟪x-S.starProjection x, y⟫ = 0 := by
  exact Submodule.starProjection_inner_eq_zero x y hy

/-!
Theorem 35.2. For y in a finite-dimensional real subspace S, ‖x−y‖² equals ‖x−Px‖² plus
‖Px−y‖².

Proof. Write x−y as (x−Px)+(Px−y). The second vector lies in S by closure under subtraction.
The first is perpendicular to S, so the cross term in the norm expansion vanishes.

Split x−y at the projected point. The first piece leaves the subspace perpendicularly and
the second stays inside. Their squared lengths add. This also shows that equality of the two
fitting errors forces y to be the projection.
-/

theorem projectionErrorSplit (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ‖x-y‖^2 =
    ‖x-S.starProjection x‖^2 + ‖S.starProjection x-y‖^2 := by
  have h := projectionResidualPair S x _ (S.sub_mem (projectionRange S x) hy)
  simpa only [sub_add_sub_cancel, h, mul_zero, add_zero] using
    expandNormSum (x-S.starProjection x) (S.starProjection x-y)

/-!
Example 35.2. Fitting a single real number t to the observations 2 and 6 gives squared loss
8+2(t−4)².

Calculation. The residuals are 2−t and 6−t. Their squares sum to 2t²−16t+40. Completing the
square gives 8+2(t−4)², exposing a minimum at the sample mean four.
-/

theorem fitConstantPair (t : ℝ) : (2-t)^2 + (6-t)^2 = 8+2*(t-4)^2 := by
  ring

/-!
Exercise 35.5. For any y in finite-dimensional S, show ‖x−Px‖ ≤ ‖x−y‖.

Hint. Discard one squared norm.

Solution. The squared distance to y equals the squared projection error plus the nonnegative
term ‖Px−y‖². The inequality for the distances follows by nonnegativity of norms.
-/

theorem projectionNearest (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (x y : H) (hy : y ∈ S) : ‖x-S.starProjection x‖ ≤ ‖x-y‖ := by
  nlinarith [projectionErrorSplit S x y hy, sq_nonneg ‖S.starProjection x-y‖,
    norm_nonneg (x-y)]

/-!
Exercise 35.6. Among preimages (b,t) of b under the first-coordinate map, show squared
length is minimal exactly when t = 0.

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

end

/-!
Reading note. The explicit hypothesis hy puts the competitor inside S. In the proof
S.sub\_mem uses closure under subtraction to put the projected point minus the competitor
there as well.
-/

/-!
Scope. Theorem 35.1 uses real scalars. Over ℂ the corresponding matrix is AᴴA. Taking A to be
the column (1,i) gives AᵀA=0 but AᴴA=2. This is why the next chapter introduces the
adjoint.
-/

/-!
## 36. Adjoints and unitary maps

[Read chapter 36](books/LinearAlgebra.pdf#page=193)

Prerequisites. 20 · Duality and annihilators • 31 · Inner products and inequalities.

A linear functional f in a finite-dimensional complex inner product space has the form
f(x)=⟨u,x⟩. Indeed in an orthonormal basis eⱼ choose u with coordinates conj(f(eⱼ)) and
expand x. If two vectors represent f, pairing their difference with itself proves equality.
This is the finite Riesz correspondence. Applying it to x ↦ ⟨y,Ax⟩ defines the adjoint A∗ by
⟨A∗y,x⟩=⟨y,Ax⟩. In orthonormal coordinates it has matrix Aᴴ with entries conj(Aⱼᵢ), reducing
to Aᵀ over the reals. The dual map acts on functionals by composition and needs no inner
product.

If two proposed adjoints differ by D, then ⟨x,Dy⟩=0 for all x,y. Taking x=Dy gives Dy=0,
proving uniqueness. In a Hilbert space boundedness is the standard hypothesis ensuring an
everywhere-defined adjoint. Compare Chapter 58.

Example 36.1. For the row A = \[1 i\], Aᴴ is the column (1,−i)ᵀ and AAᴴ equals 2.
-/

theorem s36Example : (1:ℂ)*1 + Complex.I * (-Complex.I) = 2 := by
  rw [mul_neg, Complex.I_mul_I]
  norm_num

/-!
Theorem 36.1. For compatible complex matrices, (AB)ᴴ = BᴴAᴴ, where H denotes conjugate
transpose.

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
### Problems
-/

/-!
Exercise 36.1. Is diag(i,−1) unitary? Is it self-adjoint?

Hint. Conjugate each entry before comparing the adjoint with the original and the inverse.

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
Exercise 36.2. Check that conjugate transposition is an involution for rectangular complex
matrices.

Hint. Take two conjugates of the same scalar entry.

Solution. The two transpositions restore the index order, and conjugating the entry twice
restores its value.
-/

theorem s36Twice {m n : Type} (A : Matrix m n ℂ) : Aᴴᴴ = A := by
  exact Matrix.conjTranspose_conjTranspose A

/-!
Exercise 36.3. Show that AᴴA is self-adjoint for a rectangular complex matrix.

Hint. Reverse the order while taking the adjoint.

Solution. Taking the adjoint gives Aᴴ(Aᴴ)ᴴ=AᴴA because taking two adjoints restores A.
-/

theorem s36Gram {m n : Type} [Fintype m] (A : Matrix m n ℂ) :
    (Aᴴ*A)ᴴ = Aᴴ*A := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-!
Exercise 36.4. Prove that a product of complex unitary matrices has a left inverse equal to
its adjoint.

Hint. Cancel the inner pair first.

Solution. For UᴴU=VᴴV=I, one gets (UV)ᴴUV=Vᴴ(UᴴU)V=VᴴV=I.
-/

theorem s36Product {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (h : Uᴴ*U = 1) (k : Vᴴ*V = 1) :
    (U*V)ᴴ*(U*V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U, h, one_mul, k]

/-!
### Workshop 56 · Adjoints as transported measurements

A linear transformation acts on vectors, and a measuring device pairs its outputs with a
test vector. Can that measurement be performed before the transformation instead?

Definition. The adjoint A∗ of a map A between finite-dimensional inner product spaces
satisfies ⟨A∗y,x⟩ = ⟨y,Ax⟩. The examples below use real operators on one space, where an
orthonormal matrix representation turns the adjoint into a transpose.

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
Lemma 36.1. For a real operator A in finite dimensions, ⟨A∗y,x⟩ equals ⟨y,Ax⟩.

Proof. Fix y and consider the functional sending x to ⟨y,Ax⟩. Its unique representing vector
is A∗y by construction. Pairing that vector with x gives the equality.
-/

theorem adjointPair [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H)
    (x y : H) : ⟪LinearMap.adjoint A y, x⟫ = ⟪y, A x⟫ := by
  exact LinearMap.adjoint_inner_left A x y

/-!
Theorem 36.2. For real finite-dimensional operators A,B, the adjoint of AB is B∗A∗.

Proof. For arbitrary y,x, pair y with A(Bx). Moving A across gives ⟨A∗y,Bx⟩. Moving B across
gives ⟨B∗A∗y,x⟩. This identifies the adjoint of AB by uniqueness of the representing vector.

A measurement on the output of AB is first moved through A, then through B. That order is
forced by the evaluation rule for composition. Testing against every x identifies the
resulting vector uniquely by nondegeneracy.
-/

theorem adjointReverses [FiniteDimensional ℝ H] (A B : H →ₗ[ℝ] H) :
    LinearMap.adjoint (A.comp B) =
      (LinearMap.adjoint B).comp (LinearMap.adjoint A) := by
  exact LinearMap.adjoint_comp A B

/-!
Example 36.2. For the shear (x,y) ↦ (x+2y,y), moving the test pair (u,v) to the input gives
(u,2u+v).

Calculation. The measured output is u(x+2y)+vy. Collect the coefficients of x and y
separately. They are u and 2u+v, yielding the claimed input pairing for all four
coordinates.
-/

theorem shearMeasurement (x y u v : ℝ) :
    u*(x+2*y)+v*y = u*x+(2*u+v)*y := by
  ring

/-!
Exercise 36.5. Prove that taking the adjoint twice returns the original real
finite-dimensional operator.

Hint. Move both stars across a pairing.

Solution. The pairing of A∗∗x with y is the pairing of x with A∗y. By the defining identity
this equals the pairing of Ax with y. Every test vector gives agreement.
-/

theorem adjointTwice [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    LinearMap.adjoint (LinearMap.adjoint A) = A := by
  exact LinearMap.adjoint_adjoint A

/-!
Exercise 36.6. Determine the adjoint of the identity on a finite-dimensional real inner
product space.

Hint. Take the measurement of an unchanged input.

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
### Workshop 57 · Isometries and unitary maps

An isometry leaves every vector length unchanged. Can it alter the angle between two nonzero
vectors, or conceal a nontrivial kernel?

Definition. A linear isometry preserves every norm. A surjective linear isometry is
orthogonal over the reals and unitary over the complex numbers. Its inverse reverses the
transformation while also preserving lengths.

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
Lemma 36.2. A real linear isometry of a space into itself preserves all inner products.

Proof. Recover ⟨Ux,Uy⟩ by subtracting squared lengths of Ux+Uy and Ux−Uy, then dividing by
four. Linearity and norm preservation turn these into the corresponding quantities for x and
y.
-/

theorem isometryPair (U : H →ₗᵢ[ℝ] H) (x y : H) :
    ⟪U x, U y⟫ = ⟪x, y⟫ := by
  exact U.inner_map_map x y

/-!
Theorem 36.3. A bounded linear map U on a real Hilbert space preserves every length iff U∗U
= I.

Proof. Preserved lengths give preserved pairings by polarization. Moving the first operator
through the pairing gives ⟨x,U∗Uy⟩ = ⟨x,y⟩ for all x,y, forcing U∗U = I. Conversely this
identity gives equal squared lengths by taking y = x.

Preserving all lengths preserves the lengths of sums and differences. The real polarization
identity therefore recovers every pairing. Transport one copy of U through the pairing and
test against arbitrary vectors to recover the identity operator.
-/

theorem isometryAdjointTest [CompleteSpace H] (U : H →L[ℝ] H) :
    (∀ x, ‖U x‖ = ‖x‖) ↔ (ContinuousLinearMap.adjoint U).comp U = 1 := by
  exact ContinuousLinearMap.norm_map_iff_adjoint_comp_self U

/-!
Example 36.3. Verify norm preservation for the plane rotation (x,y) ↦ ((3x−4y)/5,(4x+3y)/5)
by comparing squared norms.

Calculation. Expand the squared coordinates. The mixed terms cancel, leaving (9+16)x²/25
plus (16+9)y²/25. This gives the original squared norm x²+y² for every pair.
-/

theorem planeRotationEnergy (x y : ℝ) :
    ((3*x-4*y)/5)^2 + ((4*x+3*y)/5)^2 = x^2+y^2 := by
  ring

/-!
Exercise 36.7. Prove that a real linear isometry preserves the distance between any two
inputs.

Hint. Apply the isometry to a difference.

Solution. The image difference Ux−Uy is U(x−y) by linearity. The norm of this vector equals
‖x−y‖ by the defining property of the isometry.
-/

theorem isometryDistance (U : H →ₗᵢ[ℝ] H) (x y : H) :
    ‖U x-U y‖ = ‖x-y‖ := by
  rw [← map_sub, U.norm_map]

/-!
Exercise 36.8. Prove that the adjoint of a surjective linear isometry U of a real Hilbert
space is its inverse.

Hint. Compare the defining adjoint equation with the inverse relation.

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
Scope. Conjugation is essential over complex scalars. The shared summation index is finite.
-/

/-!
## 37. The finite spectral theorem

[Read chapter 37](books/LinearAlgebra.pdf#page=198)

Prerequisites. 25 · Eigenvectors and invariant lines • 34 · Gram–Schmidt and QR • 36 ·
Adjoints and unitary maps.

A real symmetric map satisfies ⟨Tx,y⟩=⟨x,Ty⟩. Its complex counterpart is Hermitian. The
spectral theorem gives an orthonormal eigenbasis and therefore T=∑ aPₐ, with Pₐ the
orthogonal projection onto the a-eigenspace. The formula follows by testing on each basis
vector. An orthonormal eigenbasis is stronger than real eigenvalues alone. For instance the
upper triangular matrix with rows (1,1),(0,1) has only eigenvalue 1 and just one eigenline.

Appendix A gives the compactness and derivative arguments used to maximize the Rayleigh
quotient on a finite-dimensional unit sphere. Restricting to the orthogonal complement of a
unit eigenvector is legitimate because self-adjointness preserves that complement.

Example 37.1. Rows (2,1),(1,2) give orthogonal eigenvectors (1,1),(1,−1) with eigenvalues 3
and 1.
-/

theorem s37Example :
    (((2:ℝ)+1, (1:ℝ)+2) = (3,3)) ∧
    (((2:ℝ)-1, (1:ℝ)-2) = (1,-1)) ∧ (1:ℝ)*1 + 1*(-1) = 0 := by
  norm_num

/-!
Theorem 37.1. A symmetric endomorphism T of a finite-dimensional real inner product space
admits an orthonormal basis of eigenvectors.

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
### Problems
-/

/-!
Exercise 37.1. Diagonalize the real matrix with rows (0,2),(2,0) orthogonally.

Hint. Test the sum and the difference of the two coordinate vectors.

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
Exercise 37.2. For the symmetric matrix with rows (2,1),(1,2), compute the eigenvalue on
(1,−1).

Hint. Inspect both row products.

Solution. The products are 1 and −1, reproducing the vector. The eigenvalue is 1.
-/

theorem s37Difference :
    ((2:ℝ)*1 + 1*(-1), (1:ℝ)*1 + 2*(-1)) = (1,-1) := by
  norm_num

/-!
Exercise 37.3. Prove that the orthogonal complement of a real symmetric operator’s eigenline
is invariant.

Hint. Move T to the other inner-product slot.

Solution. If Tu=au and ⟨x,u⟩=0, then ⟨Tx,u⟩=⟨x,Tu⟩=a⟨x,u⟩=0.
-/

theorem s37Invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) (u x : H) (a : ℝ)
    (k : T u = a • u) (e : inner ℝ x u = 0) : inner ℝ (T x) u = 0 := by
  rw [h x u, k, real_inner_smul_right, e, mul_zero]

/-!
Exercise 37.4. Prove that eigenvectors for distinct eigenvalues of a real symmetric map are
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
### Workshop 58 · Self-adjoint and normal operators

A rotation is rarely its own transpose. Yet applying a rotation and then its transpose works
in either order. Which larger class of operators shares this behavior?

Definition. A real or complex operator T is self-adjoint when T∗ = T, and normal when T∗T =
TT∗. The norm characterization below works for bounded operators on a real Hilbert space,
including every finite-dimensional real case.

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
Lemma 37.1. Every self-adjoint bounded operator on a real Hilbert space is normal.

Proof. Replace T∗ by T in the products T∗T and TT∗. Both equal T², proving the equality
T∗T=TT∗ required for normality.
-/

theorem selfAdjointNormal [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsSelfAdjoint T) : IsStarNormal T := by
  exact h.isStarNormal

/-!
Theorem 37.2. A bounded operator on a real Hilbert space is normal exactly when T and T∗
give equal lengths on every vector.

Proof. The difference ‖Tx‖²−‖T∗x‖² equals q(x)=⟨x,Dx⟩ for the self-adjoint operator
D=T∗T−TT∗. If T is normal then D=0 and the lengths agree. Conversely, if the lengths
agree, q vanishes everywhere. Expanding q(x+y) and q(x−y), the two mixed terms agree by
self-adjointness over ℝ. Thus 4⟨x,Dy⟩=q(x+y)−q(x−y)=0. Taking x=Dy gives ‖Dy‖²=0 for each
y. Hence D=0 and T is normal.
-/

theorem normalNormTest [CompleteSpace H] (T : H →L[ℝ] H) :
    IsStarNormal T ↔ ∀ x, ‖T x‖ = ‖ContinuousLinearMap.adjoint T x‖ := by
  exact ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint

/-!
Example 37.2. For the shear (x,y) ↦ (x+2y,y), the squared lengths of the image and transpose
image of (1,0) differ.

Calculation. The shear fixes (1,0), giving squared length one. Its transpose sends (1,0) to
(1,2), giving five. This single input violates the norm condition for normality.
-/

theorem shearNormMismatch : (1+2*0 : ℝ)^2 + 0^2 ≠ 1^2 + (2*1+0)^2 := by
  norm_num

/-!
Exercise 37.5. If T is a normal bounded operator on a real Hilbert space, show T∗x = 0 iff
Tx = 0.

Hint. Compare the two image lengths with zero.

Solution. The two vectors have equal norms by the normality test. One is zero precisely when
its norm vanishes. The same condition therefore holds for the other.
-/

theorem normalKernels [CompleteSpace H] (T : H →L[ℝ] H)
    (h : IsStarNormal T) (x : H) :
    ContinuousLinearMap.adjoint T x = 0 ↔ T x = 0 := by
  exact ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff h x

/-!
Exercise 37.6. Prove that the orthogonal complement of the range of a bounded normal real
Hilbert space operator T equals its kernel.

Hint. Move T across the perpendicularity condition.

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
### Workshop 59 · The real spectral theorem

A symmetric matrix can mix coordinates in the standard basis. Can we rotate the coordinate
axes so that it merely scales each one?

Definition. A real operator T is symmetric when ⟨Tx,y⟩ = ⟨x,Ty⟩ for all x,y. In finite
dimensions the real spectral theorem provides an orthonormal basis of eigenvectors.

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
Lemma 37.2. If a real symmetric operator sends x to ax and y to by with a ≠ b, then x and y
are orthogonal.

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
Theorem 37.3. Every symmetric operator on a finite-dimensional real inner product space has
an orthonormal eigenbasis with real eigenvalues.

Proof. In positive dimension maximize ⟨Tx,x⟩ on the compact unit sphere. Varying the
maximizing vector in perpendicular directions shows it is an eigenvector. Symmetry preserves
its perpendicular complement. Induct on dimension there, then restore the first unit vector.
The zero space uses the empty basis.

At a maximizing unit vector u, test the Rayleigh quotient ⟨Tw,w⟩/‖w‖² at w = u+tv with v
perpendicular to u. Its derivative at zero is 2⟨Tu,v⟩. This must vanish, so Tu lies on the
line through u. The remaining perpendicular space is invariant.
-/

theorem realSpectralBasis [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ H)) ℝ H,
      ∃ d : Fin (finrank ℝ H) → ℝ, ∀ i, T (b i) = d i • b i := by
  refine ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, fun i => ?_⟩
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    h.apply_eigenvectorBasis rfl i

/-!
Example 37.3. For the real matrix with rows (3,1) and (1,3), the vector (1,−1) is an
eigenvector of eigenvalue two.

Calculation. Multiplication gives coordinates 3−1 = 2 and 1−3 = −2. The result is twice the
original vector. Its first coordinate is one, so the vector is nonzero.
-/

theorem symmetricPlaneMode : ((3*1+1*(-1), 1*1+3*(-1)) : ℝ × ℝ) =
    (2*1, 2*(-1)) ∧ ((1,-1) : ℝ × ℝ) ≠ 0 := by
  norm_num [Prod.ext_iff]

/-!
Exercise 37.7. Show that the perpendicular complement of any eigenspace of a symmetric real
operator is invariant.

Hint. Move T through a pairing.

Solution. Take x perpendicular to the eigenspace and y inside it. Then ⟨y,Tx⟩ = ⟨Ty,x⟩ =
λ⟨y,x⟩ = 0. Thus Tx is perpendicular to every vector in the eigenspace.
-/

theorem symmetricComplement (T : H →ₗ[ℝ] H) (h : T.IsSymmetric)
    (a : ℝ) (x : H) (hx : x ∈ (Module.End.eigenspace T a)ᗮ) :
    T x ∈ (Module.End.eigenspace T a)ᗮ := by
  exact h.invariant_orthogonalComplement_eigenspace a x hx

/-!
Exercise 37.8. In the finite-dimensional real symmetric case, prove that the orthogonal
complement of the sum of all eigenspaces is zero.

Hint. Apply the spectral conclusion to the span of all eigenspaces.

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
### Workshop 60 · Complex spectral decompositions

Complex eigenvalues can occur even for rotations. Which additional property forces the
eigenvalues back onto the real axis while preserving orthogonal diagonalization?

Definition. For a complex inner product, this text pairs vectors conjugate-linearly in the
first slot and linearly in the second. A complex operator is Hermitian when ⟨Tx,y⟩ = ⟨x,Ty⟩
for all x,y. We prove its spectral theorem and then study commuting Hermitian pairs.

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
Lemma 37.3. Every eigenvalue of a complex Hermitian operator has imaginary part zero.

Proof. Choose a nonzero eigenvector x. Moving T from one argument to the other gives
conjugate(λ)‖x‖² = λ‖x‖². The squared length is positive, so λ equals its conjugate and has
zero imaginary part.
-/

theorem hermitianEigenvalueReal {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (h : T.IsSymmetric)
    (z : ℂ) (hz : Module.End.HasEigenvalue T z) : z.im = 0 := by
  exact Complex.conj_eq_iff_im.mp (h.conj_eigenvalue_eq_self hz)

/-!
Theorem 37.4. A Hermitian operator on a finite-dimensional complex inner product space has
an orthonormal eigenbasis with real eigenvalues.

Proof. In positive dimension the characteristic polynomial has a complex root. Normalize an
eigenvector for it. Its eigenvalue is real by Lemma 37.3. The perpendicular complement is
invariant by self-adjointness, so induction gives the remaining orthonormal eigenvectors,
ending with the empty basis.

For a normal complex matrix T, put A=(T+T∗)/2 and B=(T−T∗)/(2i). Taking adjoints fixes A
and B. Expanding gives AB−BA=(T∗T−TT∗)/(2i)=0. Thus Exercise 37.10 applies. On a joint
eigenvector with real eigenvalues a,b, the matrix T=A+iB acts by a+ib.
-/

theorem complexHermitianBasis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      ∃ d : Fin (finrank ℂ E) → ℝ, ∀ i, T (b i) = (d i : ℂ) • b i := by
  exact ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl,
    h.apply_eigenvectorBasis rfl⟩

/-!
Example 37.4. The scalar i commutes with its conjugate, although that conjugate differs from
i.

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
Exercise 37.9. Show that a real scalar multiplying a complex vector in the first slot can
move outside the pairing unchanged.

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
Exercise 37.10. For two commuting Hermitian operators on a finite-dimensional complex space,
prove that their joint eigenspaces span the space.

Hint. Restrict one operator to each eigenspace of the other.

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
Scope. Symmetry and finite real dimension supply an entire orthonormal eigenbasis, including
repeated eigenvalues.
-/

/-!
## 38. Quadratic forms and positivity

[Read chapter 38](books/LinearAlgebra.pdf#page=204)

Prerequisites. 35 · Least squares and normal equations • 37 · The finite spectral theorem.

For symmetric real A write Q(x)=xᵀAx. Its complex counterpart for Hermitian A is the
real-valued expression Q(x)=xᴴAx. Indeed conjugating it gives xᴴAᴴx=xᴴAx. Positive semidefinite means Q(x)≥0 for every x. Positive definite requires
strict positivity on nonzero vectors, and negative definite requires strict negativity
there. The change x=Py for invertible P replaces A by PᴴAP, called congruence. Spectral
coordinates diagonalize Q. The number of positive entries is the largest dimension of a
subspace on which Q is positive definite, since any larger subspace meets the nonpositive
coordinate space by the dimension formula. Applying the same argument to −Q and subtracting
from the total dimension determines both remaining counts. This proves Sylvester’s law of
inertia.

For a real symmetric matrix with block rows (a,bᵀ),(b,C) and a>0, completing the square
gives Q(t,y)=a(t+bᵀy/a)²+yᵀSy with S=C−bbᵀ/a. Positive definiteness forces a>0 by testing
(1,0) and forces S positive definite by taking t=−bᵀy/a with y≠0. Conversely these two
conditions make Q positive away from zero.

For each leading square block, subtract suitable multiples of its first row from the
remaining rows. Expansion down the first column gives a times the corresponding leading
minor of S. Induction therefore proves that positive definiteness is equivalent to
positivity of all leading principal minors. Theorem 38.2 formalizes the two-dimensional
case.

Example 38.1. For A = \[1 2\], the Gram form on real vectors is (x+2y)². It vanishes on
(−2,1).
-/

theorem s38Example (x y : ℝ) :
    x*(x+2*y)+y*(2*x+4*y) = (x+2*y)^2 ∧ ((-2:ℝ)+2*1)^2=0 := by
  constructor
  · ring
  · norm_num

/-!
Theorem 38.1. For every complex matrix A the Gram matrix AᴴA is positive semidefinite.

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
Theorem 38.2. For the real symmetric matrix with rows (a,b) and (b,c), the quadratic form is
positive on every nonzero vector exactly when its two leading principal minors a and ac−b²
are positive.

Proof. At (1,0) positivity gives a>0. At (−b,a) it gives a(ac−b²)>0. Divide by a. Conversely
multiply the form by a and complete a square to get (ax+by)²+(ac−b²)y². If y is nonzero the
second term is positive. If y=0 and x is nonzero the first is positive. Divide by a again.
The strict condition excludes a zero direction. For semidefiniteness in size two require all
principal minors a,c,ac−b² to be nonnegative. When a=0 this forces b=0, reducing the test to
c.
-/

theorem twoLeadingMinors (a b c : ℝ) :
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a*x^2 + 2*b*x*y + c*y^2) ↔
      0 < a ∧ 0 < a*c - b^2 := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (.inl one_ne_zero)
    refine ⟨ha, pos_of_mul_pos_right ?_ ha.le⟩
    convert h (-b) a (.inr ha.ne') using 1
    ring
  · rintro ⟨ha, hd⟩ x y h
    apply pos_of_mul_pos_right _ ha.le
    rw [show a * (a*x^2+2*b*x*y+c*y^2) =
      (a*x+b*y)^2+(a*c-b^2)*y^2 by ring]
    by_cases hy : y = 0
    · have hx := h.resolve_right (not_not.mpr hy)
      simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

/-!
### Problems
-/

/-!
Exercise 38.1. Classify 2x² + 4xy + 5y² over the reals.

Hint. Extract a positive multiple of (x+y)² and inspect what remains.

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
Exercise 38.2. Give a nonzero vector on which the form (x+2y)² vanishes.

Hint. Choose y=1 and solve for x.

Solution. Taking x=−2 gives zero, so the form fails strict positivity.
-/

theorem s38Null : ((-2:ℝ)+2*1)^2 = 0 := by
  norm_num

/-!
Exercise 38.3. Show that a positive diagonal alone does not ensure positivity. Test the form
x²+4xy+y² at (1,−1).

Hint. Remember that the cross term changes sign.

Solution. The matrix has diagonal entries 1 and 1, but the value at (1,−1) is 1−4+1=−2.
-/

theorem s38Indefinite : (1:ℝ)^2 + 4*1*(-1) + (-1)^2 < 0 := by
  norm_num

/-!
Exercise 38.4. Find a division-free square-completion identity for ax²+2bxy+cy².

Hint. Multiply the form by a before completing the first square.

Solution. Expanding (ax+by)² gives the required first two terms. The remaining coefficient
is ac−b², so aQ=(ax+by)²+(ac−b²)y².
-/

theorem s38Complete (a b c x y : ℝ) :
    a*(a*x^2+2*b*x*y+c*y^2) = (a*x+b*y)^2+(a*c-b^2)*y^2 := by
  ring

/-!
### Workshop 61 · Positive operators and squared lengths

A matrix assembled from squared errors should never produce a negative quadratic value.
Which operator construction guarantees this before any entries are computed?

Definition. A real operator P is positive if it is symmetric and ⟨x,Px⟩ ≥ 0 for every x.
Positive definite means the inequality is strict for every nonzero x.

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
Lemma 38.1. For every real operator A in finite dimensions and vector x, ⟨x,A∗Ax⟩ equals
‖Ax‖².

Proof. Apply the adjoint relation with the output test vector Ax. Moving A∗ to the other
side leaves ⟨Ax,Ax⟩, which is the squared norm by definition.
-/

theorem gramEnergy [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (x : H) :
    ⟪x, LinearMap.adjoint A (A x)⟫ = ‖A x‖^2 := by
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-!
Theorem 38.3. For every linear operator A on a finite-dimensional real inner product space,
the Gram operator A∗A is positive.

Proof. The adjoint of A∗A is A∗A by reversal and involution, proving symmetry. Its quadratic
form equals ‖Ax‖² by the previous identity. This is nonnegative for every input, as
required.

Symmetry alone does not determine the sign of a quadratic form. The key step is moving
exactly one copy of A through the pairing. The resulting two arguments are identical, so
their inner product cannot be negative.
-/

theorem gramPositive [FiniteDimensional ℝ H] (A : H →ₗ[ℝ] H) :
    ((LinearMap.adjoint A).comp A).IsPositive := by
  exact LinearMap.isPositive_adjoint_comp_self A

/-!
Example 38.2. For real coordinates x,y the quadratic form 2x²−2xy+y² is nonnegative.

Calculation. Write the form as x²+(x−y)² by completing the square. It is the energy of the
output (x,x−y), so both summands are nonnegative.
-/

theorem positiveEnergyPlane (x y : ℝ) :
    0 ≤ 2*x^2-2*x*y+y^2 := by
  nlinarith [sq_nonneg x, sq_nonneg (x-y)]

/-!
Exercise 38.5. Show that the sum of two positive real operators remains positive.

Hint. Add the quadratic forms.

Solution. Symmetry is preserved by addition because the inner product distributes over sums.
The quadratic form of the sum is the sum of two nonnegative real numbers at each vector.
-/

theorem positiveSum (A B : H →ₗ[ℝ] H)
    (a : A.IsPositive) (b : B.IsPositive) : (A+B).IsPositive := by
  exact a.add b

/-!
Exercise 38.6. For a finite-dimensional real operator A, prove A∗Ax = 0 iff Ax = 0.

Hint. Apply the energy identity at a vector in the Gram kernel.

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
### Workshop 62 · Square roots of positive operators

For the scalar 9 we can choose a nonnegative square root. Does scaling each eigendirection
separately produce a square root of an operator?

Definition. A square root of P is an operator R with R² = P. For a finite-dimensional
positive real operator, use its orthonormal eigenbasis and take the nonnegative square root
of each eigenvalue.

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
Lemma 38.2. Every entry of the spectral list of a positive finite-dimensional real operator
P is nonnegative.

Proof. Pair Peᵢ with the corresponding unit eigenvector eᵢ. The result is its eigenvalue
times ‖eᵢ‖², hence exactly the eigenvalue. Positivity says that this number cannot be
negative.
-/

theorem positiveSpectrum [FiniteDimensional ℝ H]
    (P : H →ₗ[ℝ] H) (h : P.IsPositive) (i : Fin (finrank ℝ H)) :
    0 ≤ h.isSymmetric.eigenvalues rfl i := by
  exact h.nonneg_eigenvalues rfl i

/-!
Theorem 38.4. Every positive operator on a finite-dimensional real inner product space
admits a linear square root.

Proof. Let eᵢ be an orthonormal eigenbasis for P with eigenvalues dᵢ ≥ 0. Define R on this
basis by Reᵢ = √dᵢ eᵢ and extend linearly. Then R²eᵢ = dᵢeᵢ = Peᵢ. Equality on the basis
proves R² = P.

The constructed root is itself positive. Its diagonal in the orthonormal basis is real,
making R self-adjoint, and ⟨x,Rx⟩=∑ᵢ √dᵢ ⟨eᵢ,x⟩²≥0. The Lean conclusion records the
existence of a linear square root. Positivity distinguishes this choice from alternatives
such as −I for the identity.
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
Example 38.3. For the real map scaling coordinates by 9 and 4, verify that scaling by 3 and
2 gives a square root.

Calculation. Apply the candidate scaling twice. The first coordinate acquires the factor 3·3
= 9 and the second acquires the factor 2·2 = 4. Thus the original scaling is recovered.
-/

theorem diagonalRootExample (x y : ℝ) :
    (3*(3*x), 2*(2*y)) = (9*x, 4*y) := by
  ext <;> ring

/-!
Exercise 38.7. If a,b ≥ 0 give equal squared scales, prove a = b.

Hint. Use that both candidate scalars are nonnegative.

Solution. The equality implies (a−b)(a+b) = 0. If the first factor vanishes the result
follows. If the second vanishes, both nonnegative numbers must be zero, again giving
equality.
-/

theorem nonnegativeScaleUnique (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 = b^2) : a = b := by
  exact (sq_eq_sq₀ ha hb).mp h

/-!
Exercise 38.8. Show that any linear square root R of a real operator P commutes with P.

Hint. Rewrite the composite using associativity.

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
Scope. Gram positivity allows a nontrivial kernel. Strict positivity needs injectivity of
the factor.
-/

/-!
## 39. Singular values and low rank

[Read chapter 39](books/LinearAlgebra.pdf#page=209)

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

For a real symmetric operator T and x≠0 its Rayleigh quotient is ⟨x,Tx⟩/‖x‖². In an
orthonormal eigenbasis this is a weighted average of eigenvalues, with weights equal to
the squared coordinates divided by ‖x‖². For eigenvalues in decreasing order, the
Courant–Fischer formula gives
its jth eigenvalue as the maximum over j-dimensional subspaces of the minimum Rayleigh
quotient there. The first j orthonormal eigenvectors achieve the bound. Every j-dimensional
subspace intersects the span from the jth eigenvector onward in a nonzero vector by
dimension counting, so it cannot do better. Applied to AᵀA, this compares singular values.
The spectral norm is the largest stretch of a unit vector. The expansion ‖Ax‖²=∑ᵢ
σᵢ²⟨vᵢ,x⟩² gives this bound as the largest singular value, attained on v₁ when m,n>0. The
squared Frobenius norm is the sum of all squared entries. Summing by columns gives
tr(AᵀA), which is ∑ᵢ σᵢ² by Theorem 24.2. Both norms are zero when a dimension is zero.

Example 39.1. For diag(5,−2), take v = e₂, u = −e₂, σ = 2. The corresponding Gram eigenvalue
is 4. See Figure 39.
-/

theorem s39Example :
    ((5:ℝ)*0, (-2:ℝ)*1) = (0,2*(-1)) ∧
    ((5:ℝ)*0, (-2:ℝ)*(-1)) = (0,2*1) ∧ (2:ℝ)^2 = 4 := by
  norm_num

/-!
Theorem 39.1. If real A,v,u,σ satisfy Av = σu and Aᵀu = σv, then (AᵀA)v = σ²v, even for σ =
0.

Proof. Applying Aᵀ to Av=σu gives AᵀAv=σAᵀu=σ²v. No division by σ is needed.
To call σ² an eigenvalue via this calculation we must additionally have v≠0.

Best approximation. Let p=min(m,n) and 0≤k<p. Keep the first k terms of the expansion ∑ᵢ
σᵢuᵢvᵢᵀ, calling the result C. Its image lies in the span of k vectors, so its rank is at
most k. In singular coordinates the error A−C retains exactly the discarded terms. Its
spectral norm is σ at index k+1, and its squared Frobenius norm is the sum of σᵢ² over
i>k.

Why can no matrix B of rank at most k do better? Fix 1≤j≤p−k. Restrict B to the span of
the first k+j right singular vectors of A. The restriction has rank at most k, so its
kernel has dimension at least j. Orthogonality to the first j−1 right singular vectors of
A−B imposes at most j−1 additional independent conditions. Choose a unit vector x in this
kernel satisfying them.

Since Bx=0, we get ‖(A−B)x‖=‖Ax‖. The latter is at least the singular value of A at index
k+j by the choice of span. The former is at most the jth singular value of A−B by the
orthogonality conditions. Taking j=1 proves the spectral bound. Squaring and summing over
j proves the Frobenius bound. For k≥p choose C=A. This proves the Eckart–Young–Mirsky
result for these two norms.

Reading note. Theorem 39.1 checks the singular vector equation. Theorem 39.3 treats the
planar example and Theorem 39.6 gives a more general two-dimensional bound.
Theorem 39.8 proves the dimension argument for arbitrary finite dimension. We
identify the two stretch bounds with ordered singular values in the English proof above.
-/

section
variable {m n : Type} [Fintype m] [Fintype n]

theorem singularTriplet (A : Matrix m n ℝ) (v : n → ℝ) (u : m → ℝ) (s : ℝ)
    (h : A *ᵥ v = s • u) (k : Aᵀ *ᵥ u = s • v) :
    (Aᵀ * A) *ᵥ v = s^2 • v := by
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, k, smul_smul, pow_two]

end

/-!
Theorem 39.2. For real m by n matrices A and S, a square m by m matrix U and an
orthogonal n by n matrix V, the identity AV=US implies A=USVᵀ. This applies in particular
to S=Σ in singular coordinates.

Proof. Multiplying AV=US on the right by Vᵀ gives A(VVᵀ)=USVᵀ. Orthogonality gives VVᵀ=I,
so A=USVᵀ. The calculation does not assume S diagonal.

To obtain singular
coordinates, take the right singular basis of Workshop 63. Divide each nonzero image by its
length. Complete this orthonormal list in the target. For a finite m by n matrix with n>m,
there are at most m nonzero images. Every remaining right vector has zero image, so the
extra columns in Σ are zero. Workshop 64 supplies the sum formula and Workshop 65 explains
truncation.
-/

theorem singularCoordinateReconstruction {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n] (A S : Matrix m n ℝ) (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (h : A*V = U*S) (hv : V*Vᵀ = 1) : A = U*S*Vᵀ := by
  rw [← h, Matrix.mul_assoc, hv, Matrix.mul_one]

/-!
### Problems
-/

/-!
Exercise 39.1. Find a best rank-one approximation to diag(5,−2) in spectral norm.

Hint. Compare the two singular values, remembering the sign in the diagonal reconstruction.

Solution. Keep diag(5,0). Its error on a unit vector (x,y) is 2|y|≤2, with equality at
(0,1). A competitor of rank at most one has a unit kernel vector by Lemma 39.1. On that
input the squared error is 25x²+4y²=4+21x²≥4. The competitor’s maximum error is therefore
at least 2. The calculation below proves the lower bound on a supplied vector. Theorem
39.3 combines both estimates with existence of that vector.
-/

theorem s39LowerBound (a b c d x y : ℝ) (h : x^2+y^2=1)
    (p : a*x+b*y=0) (q : c*x+d*y=0) :
    4 ≤ (5*x-(a*x+b*y))^2 + (-2*y-(c*x+d*y))^2 := by
  rw [p, q]
  nlinarith [sq_nonneg x]

/-!
Exercise 39.2. Check the squared stretch of diag(5,−2) on e₂.

Hint. Apply the matrix first.

Solution. The image is (0,−2), whose squared norm is 4.
-/

theorem s39Stretch : (5*0:ℝ)^2 + (-2*1:ℝ)^2 = 4 := by
  norm_num

/-!
Exercise 39.3. Bound the squared error of retaining diag(5,0) on any unit vector.

Hint. Only the second component survives in the error.

Solution. For x²+y²=1 the squared error is 4y²=4−4x² ≤ 4. Exercise 39.2 gives equality.
-/

theorem s39Truncation (x y : ℝ) (h : x^2+y^2=1) :
    (5*x-5*x)^2 + (-2*y)^2 ≤ 4 := by
  nlinarith [sq_nonneg x]

/-!
Exercise 39.4. Prove the left singular-vector equation for AAᵀ from the two coupled
relations.

Hint. Apply A to Aᵀu=σv.

Solution. Linearity gives A(Aᵀu)=A(σv)=σAv=σ²u. The proof never divides by σ.
-/

theorem s39Left {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (v : n → ℝ) (u : m → ℝ) (s : ℝ) (h : A *ᵥ v = s • u)
    (k : Aᵀ *ᵥ u = s • v) : (A * Aᵀ) *ᵥ u = s^2 • u := by
  rw [← Matrix.mulVec_mulVec, k, Matrix.mulVec_smul, h, smul_smul, pow_two]

/-!
Lemma 39.1. Every real two by two matrix B of rank at most one kills a vector (x,y) with
x²+y²=1.

Proof. Rank–nullity gives dim(ker B)≥1. Choose a nonzero kernel vector v. Its squared
length is positive because one coordinate is nonzero and both squares are nonnegative.
Divide each coordinate by the positive square root of that sum. The two squared
coordinates now add to one. Each row product remains zero because both entries were
divided by the same scalar.
-/

theorem planeUnitKernel (B : Matrix (Fin 2) (Fin 2) ℝ) (h : B.rank ≤ 1) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      B 0 0*x + B 0 1*y = 0 ∧ B 1 0*x + B 1 1*y = 0 := by
  have hk : B.mulVecLin.ker ≠ ⊥ := by
    intro e
    have k := B.mulVecLin.finrank_range_add_finrank_ker
    rw [e, finrank_bot, add_zero, finrank_pi, Fintype.card_fin] at k
    unfold Matrix.rank at h
    omega
  obtain ⟨v, hv, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have pos : 0 < (v 0)^2 + (v 1)^2 := by
    by_contra! hle
    apply nz
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  let d := Real.sqrt ((v 0)^2 + (v 1)^2)
  have sd : d^2 = (v 0)^2 + (v 1)^2 := Real.sq_sqrt pos.le
  refine ⟨v 0 / d, v 1 / d, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, sd, div_self pos.ne']
  · have row (i : Fin 2) : B i 0 * v 0 + B i 1 * v 1 = 0 := by
      have e := congrFun (LinearMap.mem_ker.mp hv) i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    simp only [← mul_div_assoc, ← add_div, row, zero_div, and_self]

/-!
Theorem 39.3. For diag(5,−2) the matrix diag(5,0) has rank one and squared error at most
four on every unit vector. Every real two by two competitor of rank at most one has
squared error at least four on some unit vector.

Proof. The candidate has a single nonzero diagonal entry, hence rank one. Exercise 39.3
bounds its squared error on the unit circle. For a competitor B choose the unit vector
from Lemma 39.1. The lower bound calculation of Exercise 39.1 applies to that vector.
These two inequalities establish the minimum possible spectral error of two. The witness
for the lower bound may depend on B.
-/

theorem bestRankOneDiagonal (B : Matrix (Fin 2) (Fin 2) ℝ) (h : B.rank ≤ 1) :
    (!![5, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 ∧
    (∀ x y : ℝ, x^2 + y^2 = 1 → (5*x-5*x)^2 + (-2*y)^2 ≤ 4) ∧
    (∃ x y : ℝ, x^2 + y^2 = 1 ∧
      4 ≤ (5*x-(B 0 0*x+B 0 1*y))^2 + (-2*y-(B 1 0*x+B 1 1*y))^2) := by
  refine ⟨?_, s39Truncation, ?_⟩
  · have eq : (!![5, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (fun j => if j = (0 : Fin 2) then (5 : ℝ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [eq, Matrix.rank_diagonal]
    norm_num
  · obtain ⟨x, y, u, p, q⟩ := planeUnitKernel B h
    exact ⟨x, y, u, s39LowerBound _ _ _ _ _ _ u p q⟩

/-!
### Workshop 63 · Singular directions and their lengths

A rectangular map cannot generally be diagonalized as an endomorphism. Is there still a
choice of perpendicular input directions whose images remain perpendicular?

Definition. For a real linear map A between finite-dimensional inner product spaces, choose
an orthonormal eigenbasis b of A∗A. The singular values are the nonnegative square roots of
its eigenvalues, equivalently the lengths ‖Abᵢ‖.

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
Lemma 39.2. For a finite-dimensional real map A, if A∗Ay = dy, then ⟨Ax,Ay⟩ = d⟨x,y⟩ for
every x.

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
Theorem 39.4. For any linear map between finite-dimensional real inner product spaces, some
orthonormal input basis has pairwise perpendicular images.

Proof. The Gram operator A∗A is positive, hence symmetric. Apply the real spectral theorem
to choose an orthonormal eigenbasis b. For distinct indices the preceding lemma gives
⟨Abᵢ,Abⱼ⟩ = dⱼ⟨bᵢ,bⱼ⟩ = 0, even when an image vanishes.

The adjoint converts a comparison of two output vectors into an input pairing. Since the
second input is a Gram eigenvector, only a scalar remains. Off-diagonal pairings vanish, and
diagonal pairings reveal the squared output lengths.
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
Example 39.2. Verify the two scalar equalities √((−5)²) = 5 and √(2²) = 2 over the reals.

Calculation. Squaring gives 25 and 4. The square root selects the nonnegative numbers 5 and
2. For the real diagonal map with entries −5 and 2, these are the lengths of its
perpendicular coordinate images and hence its singular values.
-/

theorem signedDiagonalLengths :
    Real.sqrt ((-5 : ℝ)^2) = 5 ∧ Real.sqrt (2^2) = 2 := by
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  norm_num

/-!
Exercise 39.5. For a finite-dimensional real operator A and unit input x with A∗Ax = dx,
prove ‖Ax‖² = d.

Hint. Pair with the input eigenvector.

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
Exercise 39.6. Show that the singular scale of a unit Gram eigenvector is zero iff its
eigenvalue is zero.

Hint. Test the squared length of its image against zero.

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
### Workshop 64 · Singular value decomposition

Once perpendicular input directions have perpendicular images, the map splits into
independent stretches. How can we reconstruct every output while avoiding division by zero?

Definition. Use a right orthonormal basis b with perpendicular images. Put σᵢ = ‖Abᵢ‖ and uᵢ
= Abᵢ/σᵢ for σᵢ positive. In the compact SVD omit zero terms, or represent their directions
by zero for summation.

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
Lemma 39.3. Every real vector y equals its length times its normalized direction, using
direction zero at the zero vector.

Proof. If y vanishes, both sides vanish. Otherwise its norm is nonzero, so multiplying by
the norm cancels its reciprocal and leaves the original vector unchanged.
-/

theorem restoreDirection (y : H) : ‖y‖ • (‖y‖⁻¹ • y) = y := by
  by_cases h : y = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-!
Theorem 39.5. Every linear map A between finite-dimensional real inner product spaces admits
an orthonormal basis b of the domain with pairwise perpendicular images. For every x,
Ax=∑ᵢ σᵢ⟨bᵢ,x⟩uᵢ, where σᵢ=‖Abᵢ‖ and uᵢ is Abᵢ/σᵢ when σᵢ>0 and zero otherwise.

Proof. Choose b by the singular input basis theorem. Apply A to the coordinate expansion of
x, using linearity across the finite sum. For each image use the preceding restoration
identity, then collect the scalar coefficient and length. Orthogonality follows from the
basis choice.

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
Example 39.3. Write the planar output (4x,0) as a single singular contribution using the
first coordinate direction.

Calculation. The two input directions have images (4,0) and (0,0). Only the first survives.
Its scale is four, its input coefficient x, and its unit output direction (1,0).
-/

theorem rankOneOutput (x : ℝ) : (4*x, (0:ℝ)) = (4*x) • ((1:ℝ), (0:ℝ)) := by
  simp

/-!
Exercise 39.7. For a nonzero real vector y, prove that its normalized direction has length
one.

Hint. Take the norm after rescaling.

Solution. The norm of a scalar multiple is the absolute scalar times the norm. Since ‖y‖ is
positive, its reciprocal is positive as well, and the product equals one.
-/

theorem activeDirectionUnit (y : H) (h : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-!
Exercise 39.8. Prove that normalizing two perpendicular nonzero real vectors preserves
perpendicularity. The zero convention also works if a vector vanishes.

Hint. Pull each scalar outside the pairing and use perpendicularity.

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
### Workshop 65 · Operator norm and truncation

Suppose a plane map stretches two perpendicular directions by different amounts. If one
direction must be discarded, how much worst-case error is unavoidable?

Definition. For a bounded linear map A, the operator norm is the smallest nonnegative C such
that ‖Ax‖ ≤ C‖x‖ for every x. In the plane model A = diag(a,b), assume a ≥ b ≥ 0. A
competing plane map of rank at most one has a nonzero kernel.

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
Lemma 39.4. A bounded linear operator A on a real inner product space satisfies ‖Ax‖ ≤ ‖A‖
‖x‖ for each vector x.

Proof. If x vanishes, both sides vanish. Otherwise normalize x to length one. Its image has
norm at most the supremum over the unit ball. Rescaling gives the inequality.
-/

theorem operatorNormEnvelope (A : H →L[ℝ] H) (x : H) :
    ‖A x‖ ≤ ‖A‖ * ‖x‖ := by
  exact A.le_opNorm x

/-!
Theorem 39.6. If a ≥ b ≥ 0 and a planar matrix B kills a unit vector (x,y), its squared
error against diag(a,b) there is at least b².

Proof. The competitor contributes zero at this vector. Subtract b²(x²+y²) from the squared
output length. The remaining quantity is (a²−b²)x², nonnegative because a ≥ b ≥ 0. Use x²+y²
= 1 to conclude.

For rank at most one, rank–nullity supplies a nonzero null vector. Normalize it and evaluate
the error there. The second exercise proves the matching upper bound by retaining the first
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
Example 39.4. For diag(7,2), keeping only the first stretch gives squared error four on the
second unit vector.

Calculation. The full map sends (0,1) to (0,2). The retained first stretch sends it to
(0,0). Squaring the difference coordinates and adding gives four, so the error length is
two.
-/

theorem discardedAxisExample : (7*0-7*0 : ℝ)^2 + (2*1-0)^2 = 4 := by
  norm_num

/-!
Exercise 39.9. Show that on the unit circle the squared output of diag(a,b) is at most a²
when a ≥ b ≥ 0.

Hint. Compare each squared stretch with a².

Solution. Replace b²y² by its upper bound a²y². Adding the first coordinate square gives
a²(x²+y²) = a². Equality occurs on the first coordinate axis.
-/

theorem planarStretchUpper (a b x y : ℝ) (h : b ≤ a) (k : 0 ≤ b)
    (u : x^2+y^2 = 1) : (a*x)^2 + (b*y)^2 ≤ a^2 := by
  have e : 0 ≤ a^2-b^2 := by nlinarith
  nlinarith [mul_nonneg e (sq_nonneg y), congrArg (a^2 * ·) u]

/-!
Exercise 39.10. For any real a,b, show that discarding the second output of diag(a,b) costs
at most b² in squared error on unit inputs.

Hint. Observe that the discarded coordinate has magnitude at most one.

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
### Workshop 66 · Polar factors and volume change

A planar map can stretch, rotate and reverse orientation. Which features affect the size of
the image of a unit square, and which only change its position or orientation?

Definition. A polar factorization has the form A = UP with P positive and U orthogonal in
the real square case. For a square SVD the volume factor is the absolute determinant, equal
to the product of nonnegative singular scales.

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
Lemma 39.5. For any square real matrix Q with QᵀQ = I, its determinant has absolute value
one.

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
Theorem 39.7. If A = Q diag(s) R with square real orthogonal Q,R and nonnegative scales,
then |det A| equals their product.

Proof. Multiply the three determinants. Each orthogonal determinant has absolute value one
by Lemma 39.5. The middle determinant is the product of the diagonal entries. It is
nonnegative, so taking the absolute value leaves that product unchanged.

If one scale vanishes the product is zero. Geometrically a full-dimensional box then
collapses into a proper subspace. If all scales are positive the sign of the determinant
depends only on the two orthogonal factors.
-/

theorem singularVolumeProduct {r : ℕ} (Q R : Matrix (Fin r) (Fin r) ℝ)
    (s : Fin r → ℝ) (h : Qᵀ*Q = 1) (k : Rᵀ*R = 1)
    (p : ∀ i, 0 ≤ s i) : |(Q * Matrix.diagonal s * R).det| = ∏ i, s i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
    abs_mul, orthogonalVolume Q h, orthogonalVolume R k, one_mul, mul_one]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => p i)

/-!
Example 39.5. For a planar diagonal map with signed scales −3 and 5, find the absolute
determinant.

Calculation. The determinant of a diagonal matrix is the product of its diagonal entries.
The result is −15. The negative sign records orientation reversal, while the area factor is
15.
-/

theorem planeAreaFactor :
    |(!![-3,0;0,5] : Matrix (Fin 2) (Fin 2) ℝ).det| = 15 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 39.11. Factor the map (x,y) ↦ (−3x,5y) as nonnegative coordinate scaling followed
by reflection of the first coordinate.

Hint. Separate the reflection from the stretch.

Solution. First stretch by three and five to get (3x,5y). Reflection sends (u,v) to (−u,v),
producing (−3x,5y). The scaling has positive diagonal entries and the reflection preserves
squared lengths.
-/

theorem planePolarFactors (x y : ℝ) :
    (fun p : ℝ × ℝ => (-p.1, p.2)) (3*x,5*y) = (-3*x,5*y) := by
  simp

/-!
Exercise 39.12. Under the square orthogonal factor hypotheses, prove that a zero diagonal
scale forces the determinant to vanish.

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

end

/-!
Reading note. Matrix.diagonal s builds the diagonal matrix of a finite family. The proof
combines multiplicativity of det, the scalar absolute product rule, and the formula for a
diagonal determinant.
-/

/-!
### Why a low-rank competitor must lose a direction

The plane calculation began with a vector killed by the competitor. Where does that
vector come from when the input has many coordinates and we also need to impose several
orthogonality conditions?

Theorem 39.8. Let A and B be linear maps from a finite-dimensional real normed space E
to a finite-dimensional real normed space F. Let C map E linearly into a finite-dimensional
real space G. Suppose ‖Ax‖ ≥ s‖x‖ on a subspace S, while ‖Ax−Bx‖ ≤ t‖x‖ whenever Cx=0.
If rank B + dim G < dim S, then s ≤ t.

Proof. On S send x to the pair (Bx,Cx) in im B × G. The target dimension is smaller
than the source dimension. If this map were injective, an independent basis of S would
give too many independent vectors in the target. Thus there are distinct u,v in S with
both readings equal. Their difference x belongs to S, is nonzero and satisfies Bx=Cx=0.
Now s‖x‖ ≤ ‖Ax‖ = ‖Ax−Bx‖ ≤ t‖x‖. Cancel the strictly positive norm.

For a rank k competitor and index j, choose the first k+j right singular directions of A
for S. Let C record the first j−1 coordinates in a right singular basis of A−B. The
dimension inequality becomes k+j−1 < k+j. In these coordinates the two stretch estimates
follow by comparing each squared singular value in the sum for the squared norm. For j=1
there are no coordinates to record. The space G can then be the zero space.
-/

theorem rankErrorBarrier {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (A B : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (S : Submodule ℝ E) (s t : ℝ)
    (dim : finrank ℝ B.range + finrank ℝ G < finrank ℝ S)
    (lower : ∀ x ∈ S, s * ‖x‖ ≤ ‖A x‖)
    (upper : ∀ x, C x = 0 → ‖A x - B x‖ ≤ t * ‖x‖) : s ≤ t := by
  let T : S →ₗ[ℝ] B.range × G :=
    (B.rangeRestrict.comp S.subtype).prod (C.comp S.subtype)
  have bad : ∃ u v : S, T u = T v ∧ u ≠ v := by
    by_contra! h
    have hi : Function.Injective T := by
      intro u v huv
      exact h u v huv
    have bound := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod] at bound
    exact (not_lt_of_ge bound) dim
  obtain ⟨u,v,h,hn⟩ := bad
  have hb : B (u : E) = B (v : E) := congrArg (fun z : B.range × G => (z.1 : F)) h
  have hc : C (u : E) = C (v : E) := congrArg Prod.snd h
  have ne : (u : E) - (v : E) ≠ 0 :=
    sub_ne_zero.mpr (fun e => hn (Subtype.ext e))
  have hi := upper ((u : E) - (v : E)) (by rw [map_sub, hc, sub_self])
  rw [map_sub B, hb, sub_self, sub_zero] at hi
  exact le_of_mul_le_mul_right ((lower _ (S.sub_mem u.property v.property)).trans hi)
    (norm_pos_iff.mpr ne)

/-!
Scope. A zero singular value requires no division in Theorem 39.1. In Theorem 39.8 the
two stretch estimates are explicit hypotheses. Identifying them from a singular basis and
summing the resulting bounds for the Frobenius norm are separate steps in the prose.
-/

/-!
## 40. Pseudoinverses and inverse problems

[Read chapter 40](books/LinearAlgebra.pdf#page=220)

Prerequisites. 30 · Primary decomposition and projectors • 35 · Least squares and normal
equations • 39 · Singular values and low rank.

The Moore–Penrose inverse of a real m by n matrix A is the n by m matrix G satisfying AGA=A,
GAG=G, (AG)ᵀ=AG and (GA)ᵀ=GA. With A=UΣVᵀ put G=A⁺=VΣ⁺Uᵀ, where Σ⁺ transposes the
rectangular shape, reciprocates positive diagonal entries and leaves zeros unchanged. On
each singular coordinate the products AG and GA then have diagonal entries one for active
directions and zero elsewhere. This verifies all four identities.

Think of the two projections as answers to different questions. For data b, AGb is the
closest output the system can produce. For an input x, GAx is the shortest input producing
Ax. If A is rectangular, AG and GA can even have different sizes.

Why impose four equations? For the row A=(1,1), every column G=(t,1−t)ᵀ has AG=1, so
AGA=A and GAG=G. But GA has rows (t,t) and (1−t,1−t). Symmetry forces t=1−t and selects
t=1/2. This is also the shortest column because t²+(1−t)²=2(t−1/2)²+1/2.

Example 40.1. For A = \[1 1\], take G = (1/2,1/2)ᵀ. Then AG = 1 while GA projects onto the
diagonal line. See Figure 40.
-/

theorem s40Example (x y : ℝ) :
    (1/2:ℝ)+1/2=1 ∧ ((1/2:ℝ)*(x+y),(1/2:ℝ)*(x+y)) =
    ((x+y)/2,(x+y)/2) := by
  constructor
  · norm_num
  · simp only [Prod.mk.injEq]
    constructor <;> ring

/-!
Theorem 40.1. If a rectangular A and a compatible G satisfy AGA = A, then AG is idempotent.

Proof. Associativity gives (AG)²=(AGA)G=AG. This part works over any field. For real
matrices satisfying all four equations, AG takes values in im A and fixes each Ax by
AGA=A. Consequently it projects onto im A. Symmetry makes the projection orthogonal, since
⟨b−AGb,Ax⟩=⟨b,Ax−AGAx⟩=0.

Likewise GA is symmetric and idempotent. Its kernel is ker A, since GAx=0 implies
Ax=AGAx=0, and Ax=0 immediately gives GAx=0. Therefore GA projects orthogonally onto (ker
A)⊥. As GAG=G, the vector Gb lies in this complement. Every least-squares solution fits
the same nearest output AGb and hence equals Gb+z with z in ker A. Its squared length is
‖Gb‖²+‖z‖², minimized uniquely when z=0.

Reading note. Small positive singular values produce large reciprocals. Truncated
inversion discards directions below a threshold. Tikhonov regularization minimizes
‖Ax−b‖²+λ‖x‖² for λ>0. In each singular coordinate it replaces 1/σ by σ/(σ²+λ), as the
square completion in Exercise 40.4 shows.
-/

section
variable {K : Type} [Field K]
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

theorem innerInverse (A : Matrix m n K) (G : Matrix n m K) (h : A*G*A = A) :
    (A*G)^2 = A*G := by
  rw [pow_two, ← Matrix.mul_assoc, h]

end

/-!
Lemma 40.1. Suppose the rectangular diagonal arrays S and R satisfy SRS=S and RSR=R and both
SR and RS are symmetric. For orthogonal U,V, the matrices A=USVᵀ and G=VRUᵀ satisfy all four
Penrose equations.

Proof. The inner factors cancel to give AG=U(SR)Uᵀ and GA=V(RS)Vᵀ. Transpose these products
to see both are symmetric. Multiplying once more gives AGA=U(SRS)Vᵀ=A and GAG=V(RSR)Uᵀ=G.
For the singular value construction, each nonzero coordinate σ pairs with 1/σ, giving one in
the diagonal products. A zero coordinate pairs with zero. Thus both diagonal products are
symmetric and act as the identity on the active coordinates. This proves the required
hypotheses for S=Σ and R=Σ⁺.
-/

theorem penroseTransport {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m m ℝ) (V : Matrix n n ℝ) (S : Matrix m n ℝ) (R : Matrix n m ℝ)
    (hu : Uᵀ*U = 1) (hv : Vᵀ*V = 1) (hs : S*R*S = S) (hr : R*S*R = R)
    (h₁ : (S*R)ᵀ = S*R) (h₂ : (R*S)ᵀ = R*S) :
    let A := U*S*Vᵀ
    let G := V*R*Uᵀ
    A*G*A = A ∧ G*A*G = G ∧ (A*G)ᵀ = A*G ∧ (G*A)ᵀ = G*A := by
  have e : U*S*Vᵀ*(V*R*Uᵀ) = U*(S*R)*Uᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U*S) Vᵀ, hv, Matrix.mul_one]
  have f : V*R*Uᵀ*(U*S*Vᵀ) = V*(R*S)*Vᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (V*R) Uᵀ, hu, Matrix.mul_one]
  dsimp only
  rw [e, f]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Uᵀ U, hu, Matrix.mul_one, Matrix.mul_assoc U S R,
      Matrix.mul_assoc U (S*R) S, hs]
  · simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vᵀ V, hv, Matrix.mul_one, Matrix.mul_assoc V R S,
      Matrix.mul_assoc V (R*S) R, hr]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h₁, ← Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h₂, ← Matrix.mul_assoc]

/-!
Theorem 40.2. A real rectangular matrix has at most one Moore–Penrose inverse.

Proof. Suppose G and H satisfy all four equations for A. Write P=AG and Q=AH. We have
PQ=Q by AGA=A and QP=P by AHA=A. Transposing PQ=Q gives QP=Q since both matrices are
symmetric. Thus P=Q. On the input space put R=GA and S=HA. Now RS=R and SR=S. Taking
transposes again gives R=S. Consequently G=GAG=HAG=HAH=H. This argument also covers A=0
and needs no inverse for A.
-/

theorem penroseUnique {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (G H : Matrix n m ℝ)
    (a : A*G*A=A) (b : G*A*G=G) (c : (A*G)ᵀ=A*G) (d : (G*A)ᵀ=G*A)
    (e : A*H*A=A) (f : H*A*H=H) (g : (A*H)ᵀ=A*H) (h : (H*A)ᵀ=H*A) :
    G = H := by
  have u : A*G = A*H := by
    have t : A*G*(A*H) = A*H := by rw [← Matrix.mul_assoc, a]
    have w := congrArg Matrix.transpose t
    rw [Matrix.transpose_mul, g, c, ← Matrix.mul_assoc, e] at w
    exact w
  have v : G*A = H*A := by
    have t : H*A*(G*A) = H*A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A G A, a]
    have w := congrArg Matrix.transpose t
    rw [Matrix.transpose_mul, d, h, Matrix.mul_assoc,
      ← Matrix.mul_assoc A H A, e] at w
    exact w
  calc
    G = G*A*G := b.symm
    _ = H*A*H := by rw [v, Matrix.mul_assoc, u, ← Matrix.mul_assoc]
    _ = H := f

/-!
### Problems
-/

/-!
Exercise 40.1. Find the minimum-length real vector solving x + y = 6.

Hint. The minimizing point is perpendicular to (1,−1). Combine that condition with the given
line.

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
Exercise 40.2. Prove that GA is idempotent under the single assumption AGA=A.

Hint. Locate AGA inside the square.

Solution. Associativity gives (GA)²=G(AGA)=GA.
-/

theorem s40OtherSide {K m n : Type} [Field K] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) (G : Matrix n m K)
    (h : A*G*A = A) : (G*A)^2 = G*A := by
  rw [pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc A G A, h]

/-!
Exercise 40.3. Show algebraically that G=H if GAG=G, HAH=H and both associated projector
pairs agree.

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
Exercise 40.4. Prove the one-coordinate Tikhonov minimum when (s²+λ)t=sb and λ>0.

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
Scope. Theorem 40.1 assumes just AGA=A over a field. Lemma 40.1 transports all four real
equations from the coordinate arrays to A and G. Theorem 40.2 proves uniqueness from
all four equations. Exercise 40.3 isolates the final step. The construction of the
reciprocal diagonal array and the minimum-norm interpretation appear in the prose.
-/

/-!
## 41. Torsion in integer modules

[Read chapter 41](books/LinearAlgebra.pdf#page=223)

Part 5 · Algebraic structures. Changing the scalar system changes the proof. In a ring,
cancellation can fail. A pairing takes two inputs, and a tensor product collects its
separate linearity relations. Use kernels and images from Part 2 to recognize the
constraints imposed by symmetry.

Prerequisites. 11 · Spaces and subspaces • 19 · Quotients and exactness.

A commutative ring has addition and multiplication as in a field, but a nonzero element can
lack an inverse. A module uses the same vector axioms with ring scalars. A free module has a
basis. An ideal in a commutative ring is an additive subgroup closed under multiplication by
every ring element. The annihilator of x is the ideal of scalars a with ax=0. Indeed
(a−b)x=ax−bx and (ra)x=r(ax). Over the integers x is torsion if this ideal contains a
nonzero integer. In the quotient by 12ℤ, two integers represent the same element when their
difference is a multiple of 12.

In an integer module the torsion elements form a subgroup. Indeed, zero is killed by 1.
Negation preserves a killing multiplier. If two elements have nonzero integer multipliers,
their product is nonzero and kills the sum by the theorem below. The same proof over a
domain uses precisely the absence of zero divisors.

Structure over a principal ideal domain. In a domain the product of nonzero elements stays
nonzero. A domain R is a PID when every ideal has the form (d)=Rd. Every finitely generated
R-module M over a PID splits as a direct sum of a free part Rʳ and cyclic quotients R/(dᵢ),
for nonzero nonunits d₁ dividing d₂ dividing … dividing dₛ. To see the connection with
Chapter 42, send the standard basis of Rⁿ onto generators of M. Its kernel is finitely
generated. Indeed project onto the first coordinate, lift one generator of the resulting
ideal, and subtract multiples of that lift to reduce to n−1 coordinates. Induction starts at
n=0.

Use these kernel generators as columns of the relation matrix. Smith reduction changes the
generators and relations by invertible operations. A nonzero diagonal entry d imposes the
single relation de=0, a unit removes that generator altogether, and an unconstrained row
gives a free generator. This proves the decomposition once the Smith reduction is available.

Example 41.1. In the integers modulo 12, three copies of 4 and four copies of 3 both give
zero. Their sum is 7, and the product multiplier 3·4 gives 84, also zero modulo 12.
-/

theorem case41 :
    (3*4 : ZMod 12) = 0 ∧ (4*3 : ZMod 12) = 0 ∧
    ((3*4)*(4+3) : ZMod 12) = 0 := by
  decide

/-!
Theorem 41.1. In a module over a commutative ring, if ax = 0 and by = 0 then ab annihilates
x + y.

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
### Problems
-/

/-!
Exercise 41.1. Modulo 12 find the smallest positive multiplier killing 4+2. Is the product
3·6 of the individual orders minimal?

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
### Practice lab 1 · What survives multiplication?

Compare a finite group of residues, a free pair of integer coordinates and their direct sum.
Throughout the lab a multiplier acts on every coordinate at once.
-/

/-!
Example 41.2. The class of 8 in ℤ/12 has additive order three. The first two positive
multiples are 8 and 4, and the next is zero.
-/

theorem residueEightCycle :
    (8 : ZMod 12) ≠ 0 ∧ (2*8 : ZMod 12) = 4 ∧
    (2*8 : ZMod 12) ≠ 0 ∧ (3*8 : ZMod 12) = 0 := by
  decide

/-!
Exercise 41.2. Determine all natural multipliers n killing 8 modulo 12.

Hint. Cancel the common factor 4 in the divisibility test.

Solution. We need 12 to divide 8n, or equivalently 3 to divide 2n. Since 2 is a unit modulo
3 this means exactly that 3 divides n.
-/

theorem eightAnnihilator (n : ℕ) : (8*n) % 12 = 0 ↔ n % 3 = 0 := by
  omega

/-!
Exercise 41.3. Show that the only torsion element of ℤ² is zero.

Hint. Test each coordinate against a common nonzero integer.

Solution. If kx=ky=0 and k is nonzero, the zero-product law gives x=0 and y=0. The zero
vector is killed by 1.
-/

theorem freePairTorsion (x y : ℤ) :
    (∃ k : ℤ, k ≠ 0 ∧ k*x = 0 ∧ k*y = 0) ↔ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨k, hk, hx, hy⟩
    exact ⟨(mul_eq_zero.mp hx).resolve_left hk,
      (mul_eq_zero.mp hy).resolve_left hk⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, one_ne_zero, mul_zero _, mul_zero _⟩

/-!
Exercise 41.4. Characterize the torsion elements of ℤ ⊕ ℤ/12.

Hint. Which coordinate obstructs annihilation by 12?

Solution. A nonzero multiplier killing the pair forces the integer coordinate to vanish.
Conversely 12 kills every residue, so it kills every pair with zero integer coordinate.
-/

theorem mixedPairTorsion (a : ℤ) (b : ZMod 12) :
    (∃ k : ℤ, k ≠ 0 ∧ k*a = 0 ∧ (k : ZMod 12)*b = 0) ↔ a = 0 := by
  constructor
  · rintro ⟨k, hk, h, _⟩
    exact (mul_eq_zero.mp h).resolve_left hk
  · rintro rfl
    refine ⟨12, by decide, mul_zero _, ?_⟩
    rw [show ((12 : ℤ) : ZMod 12) = 0 by decide, zero_mul]

/-!
Scope. In a commutative ring a product annihilator can vanish or fail to have minimal order.
-/

/-!
## 42. Integer row operations and Smith factors

[Read chapter 42](books/LinearAlgebra.pdf#page=225)

Prerequisites. 22 · Volume and invertibility • 41 · Torsion in integer modules.

A principal ideal domain is an integral domain whose ideals each have one generator. Over ℤ
the generator of the ideal of entries is their greatest common divisor. In Smith reduction,
swap rows and columns, change signs and add integer multiples to reduce the pivot by
Euclidean division. If it fails to divide a remaining entry, bring that entry into its row
and reduce again. Positive pivots decrease, so this process terminates. The diagonal factors
divide their successors. A square integer change of basis is unimodular when its determinant
is ±1.

For a full-rank two-by-two integer matrix the first positive Smith factor must equal the gcd
of the entries. Each reversible integral operation preserves that gcd by divisibility in
both directions. The second positive factor is then forced by the absolute determinant. In
the following reduction we see both existence for this example and why its answer is unique.

Smith normal form. Over any PID every rectangular matrix is equivalent by invertible row and
column changes to a diagonal matrix with nonzero entries d₁,…,dᵣ followed by zeros and each
dᵢ dividing the next. The entries are unique up to units. Here is why the reduction still
works without Euclidean division.

Move a nonzero entry a to the corner. A second entry b in its column can be cleared by
choosing g generating (a,b), writing g=ua+vb and using the change with rows (u,v) and
(−b/g,a/g). Its determinant is 1. Apply the transposed operation in the pivot row. If a
divides b, simple subtraction suffices. Whenever division fails, (a) enlarges strictly to
(g). If the cleared pivot fails to divide a trailing entry, add its row to the pivot row and
repeat. These enlargements must stop because the union of an ascending chain of ideals is an
ideal whose single generator already occurs in some member. Recurse on the remaining block,
all of whose entries are now multiples of the pivot.

For uniqueness consider the ideal generated by all k-rowed minors. Multilinearity expands
any minor after a basis change into a combination of the old minors. Applying the inverse
proves equality of ideals. On a divisibility diagonal their generator is d₁⋯dₖ for k≤r and
zero thereafter. Taking successive quotients recovers the factors up to units.

Example 42.1. Take the diagonal matrix with entries 3 and 4 over the integers. Swapping the
rows turns the determinant 3·4 into −4·3. For each integer d, divisibility by d is unchanged
because multiplication by −1 is reversible.
-/

theorem case42 (d : ℤ) :
    (3 : ℤ)*4-0*0 = 12 ∧ (0 : ℤ)*0-4*3 = -12 ∧
    (d ∣ -12 ↔ d ∣ 12) := by
  norm_num

/-!
Theorem 42.1. Over a commutative ring, if square P and Q have unit determinants, then d
divides det(PAQ) iff d divides det A.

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
### Problems
-/

/-!
Exercise 42.1. Reduce diag(6,10) to Smith form. Check the entries obtained with left
multiplier having rows (1,1),(5,6) and right multiplier having rows (2,−5),(−1,3).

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
### Practice lab 2 · Reduce an integer presentation

Start with A having rows (4,6) and (2,8). Left multiplication combines rows and right
multiplication combines columns. Keep track of reversibility at every step.
-/

/-!
Example 42.2. Swap the two rows. The new first pivot is 2 and the determinant changes from
20 to −20.
-/

theorem smithPivotSwap :
    (4*8-6*2 : ℤ) = 20 ∧ (2*6-8*4 : ℤ) = -20 := by
  norm_num

/-!
Exercise 42.2. After swapping rows subtract twice row one from row two, then negate row two.
Find one matrix P implementing all three operations.

Hint. The final second row is twice the original second row minus the original first row.

Solution. Take P with rows (0,1) and (−1,2). Its determinant is 1. Multiplication gives rows
(2,8) and (0,10).
-/

theorem smithRowReduction :
    !![(0 : ℤ),1; -1,2] * !![4,6;2,8] = !![2,8;0,10] ∧
    (!![(0 : ℤ),1; -1,2]).det = 1 := by
  rw [Matrix.mul_fin_two, Matrix.det_fin_two]
  norm_num

/-!
Exercise 42.3. Choose a column operation to obtain the Smith diagonal.

Hint. The upper right entry is four times the first pivot.

Solution. Subtract four copies of column one from column two. The operation has inverse
obtained by adding them back. The diagonal is (2,10) and 2 divides 10.
-/

theorem smithColumnReduction :
    !![(2 : ℤ),8;0,10] * !![1,-4;0,1] = !![2,0;0,10] ∧
    !![(1 : ℤ),-4;0,1] * !![1,4;0,1] = !![1,0;0,1] ∧
    (2 : ℤ) ∣ 10 := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  norm_num

/-!
Exercise 42.4. Which integer pairs belong to the image of this diagonal map?

Hint. Solve for the two input coordinates independently.

Solution. An image has coordinates 2x and 10y. Thus the first must be divisible by 2 and the
second by 10. The two quotients supply a preimage whenever those tests pass.
-/

theorem smithImageTest (u v : ℤ) :
    (∃ x y : ℤ, u = 2*x ∧ v = 10*y) ↔ 2 ∣ u ∧ 10 ∣ v := by
  constructor
  · rintro ⟨x, y, h, k⟩
    exact ⟨⟨x, h⟩, ⟨y, k⟩⟩
  · rintro ⟨⟨x, h⟩, ⟨y, k⟩⟩
    exact ⟨x, y, h, k⟩

/-!
Scope. This compares divisibility of determinants under unimodular changes, a single
invariant of Smith reduction.
-/

/-!
## 43. Cyclic vectors and companion matrices

[Read chapter 43](books/LinearAlgebra.pdf#page=228)

Prerequisites. 28 · Cayley–Hamilton and polynomials • 30 · Primary decomposition and
projectors • 42 · Integer row operations and Smith factors.

Make a vector space into a module over K\[t\] by letting t act as T. The vectors p(T)v form
the cyclic subspace generated by v. A first relation among v,Tv,… writes the last power in
terms of earlier ones. In that ordered basis T shifts every column except the last, whose
coefficients encode the relation. This is a companion matrix. A polynomial that kills a
single vector need not kill the whole space.

Suppose v,Tv are independent and T²v = av+bTv. Applying T rewrites every higher iterate in
their span, so this plane is invariant. The first column in the cyclic basis is (0,1) and
the last is (a,b). The relation extends from v to Tv by commuting T with its powers. The
resulting block describes only the cyclic plane unless v generates the whole space.

Rational canonical form. In finite dimension a vector-space basis also generates the
K\[t\]-module. Polynomial division makes K\[t\] a PID, and Cayley–Hamilton gives a nonzero
polynomial killing the whole module. Thus the decomposition in Chapter 41 has no free part.
Make each invariant factor monic. Each cyclic quotient K\[t\]/(p) of degree d has basis
1,t,…,tᵈ⁻¹ by unique remainder on division by p. Multiplication by t in these bases gives
the direct sum of companion blocks. In positive dimension the last invariant factor is the
minimal polynomial, since killing every summand means being divisible by each factor.

To see uniqueness use the presentation matrix tI−A, where A represents T in any basis. Its
columns express the relations replacing t times a generator by the appropriate column of A.
They generate every relation, since successive replacement reduces every polynomial vector
to a constant one and a constant relation must vanish by independence. Changing basis
conjugates tI−A by invertible constant matrices. Smith uniqueness therefore fixes all monic
invariant factors and their companion blocks.

Example 43.1. Let J(x,y) = (−y,x) on the real plane. A second turn sends the point to
(−x,−y), while four turns restore the input. Thus J²+I and J⁴−I vanish on every vector.
-/

theorem case43 (v : ℝ × ℝ) :
    let J := fun p : ℝ × ℝ => (-p.2,p.1)
    J (J v) = -v ∧ J (J (J (J v))) = v := by
  simp [Prod.ext_iff]

/-!
Theorem 43.1. If p(T) = 0 for an endomorphism T over K, then every polynomial multiple pq
also annihilates T.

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
### Problems
-/

/-!
Exercise 43.1. For the real quarter-turn J(x,y) = (−y,x), show that aJ+bI = 0 forces a = b =
0. Why does this settle the polynomial remainder test?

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
### Practice lab 3 · A shift with feedback

Use p(t)=t²−3t+2. Reduce products by t²=3t−2 and write the coefficients in increasing order
of degree. This gives a concrete two-dimensional module.
-/

/-!
Example 43.2. Multiplication by t sends the polynomial 4+t to −2+7t after reduction. The
constant term −2 comes from the quadratic term.
-/

theorem companionReading :
    ((-2*1, 4+3*1) : ℝ × ℝ) = (-2,7) := by norm_num

/-!
Exercise 43.2. Build the companion matrix C in the basis 1,t and check its action on an
arbitrary pair.

Hint. The columns record t and t² reduced modulo p.

Solution. The two columns are (0,1) and (−2,3). Thus C sends (x,y) to (−2y,x+3y), the
coefficients of tx+yt².
-/

theorem companionAction {K : Type} [Field K] (x y : K) :
    !![(0 : K),-2;1,3] *ᵥ ![x,y] = ![-2*y,x+3*y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-!
Exercise 43.3. Verify that C²−3C+2I vanishes on the whole plane.

Hint. Apply the coordinate rule twice.

Solution. The second iterate has coordinates −2x−6y and 3x+7y. These are precisely three
times the first iterate minus twice the input.
-/

theorem companionRelation {K : Type} [Field K] (x y : K) :
    -2*(x+3*y) = 3*(-2*y)-2*x ∧
    -2*y+3*(x+3*y) = 3*(x+3*y)-2*y := by
  constructor <;> ring

/-!
Exercise 43.4. Why does no nonzero linear polynomial a+bt kill the generator 1?

Hint. Read the result of applying aI+bC to the first coordinate vector.

Solution. The generator and its first shift are the two basis vectors. Their combination has
coordinates (a,b), so both coefficients would vanish. This proves minimality of the
quadratic relation.
-/

theorem companionMinimal {K : Type} [Field K] (a b : K) :
    (a • ((1,0) : K × K) + b • ((0,1) : K × K) = 0) ↔
      a = 0 ∧ b = 0 := by
  simp [Prod.ext_iff]

/-!
Scope. Closure under polynomial multiplication holds for every annihilator, independent of
minimality.
-/

/-!
## 44. Bilinear forms, congruence and polarization

[Read chapter 44](books/LinearAlgebra.pdf#page=230)

Prerequisites. 20 · Duality and annihilators • 38 · Quadratic forms and positivity.

A bilinear form is linear in each argument separately. It is symmetric if swapping arguments
changes nothing. A matrix M represents it by xᵀMy. Replacing coordinates by P changes the
matrix to PᵀMP, a congruence. Its radical consists of vectors pairing to zero with every
vector. The quadratic form is the diagonal value. Recovering a symmetric pairing from
diagonal values by polarization requires that 2 be invertible.

For an ordered basis b, set Mᵢⱼ=B(bᵢ,bⱼ). Bilinearity expands B(x,y) into the sum of
xᵢMᵢⱼyⱼ. If the columns of P are the new basis vectors in old coordinates, substituting Px
and Py gives PᵀMP. For real symmetric matrices orthogonal diagonalization followed by
rescaling nonzero diagonal entries gives only 1, −1 and 0. The count of positive entries is
the maximal dimension of a positive subspace. Indeed a larger subspace would meet the
nonpositive coordinate space by Grassmann’s formula. Negation gives the negative count, and
nullity gives the zero count. These counts are basis independent, which is Sylvester’s law
of inertia.

Example 44.1. For the Euclidean dot product take x = (1,2) and y = (2,1). The squared
lengths of x+y, x and y are 18, 5 and 5. Their difference 18−5−5 is 8, twice the dot product
4.
-/

theorem case44 :
    ((1+2)^2 + (2+1)^2 : ℝ) - (1^2+2^2) - (2^2+1^2) =
      2*(1*2+2*1) ∧ (2*(1*2+2*1) : ℝ) = 8 := by
  norm_num

/-!
Theorem 44.1. For symmetric bilinear B, put Q(x) = B(x,x). Then Q(x+y) − Q(x) − Q(y) =
2B(x,y) over any field.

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
### Problems
-/

/-!
Exercise 44.1. Over the field of two elements, show that the pairing B((x,y),(u,v)) = xv+yu
has zero quadratic function although B is nonzero.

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
### Practice lab 4 · Changing the coordinates of a form

Begin with a real quadratic form in two variables. Then compare a symmetric pairing in the
binary field, where the diagonal cannot be recovered by dividing by two.
-/

/-!
Example 44.2. The form 2xy has matrix with rows (0,1) and (1,0). The vector (1,1) is
positive and (1,−1) is negative.
-/

theorem hyperbolicSigns : (2*(1 : ℝ)*1 > 0) ∧ (2*(1 : ℝ)*(-1) < 0) := by
  norm_num

/-!
Exercise 44.2. Put x=u+v and y=u−v. What is the diagonal expression for 2xy?

Hint. Use the difference of two squares.

Solution. Expansion gives 2u²−2v². The new coordinate columns have determinant −2, hence
form a basis over the reals.
-/

theorem diagonalHyperbolic (u v : ℝ) :
    2*(u+v)*(u-v) = 2*u^2 - 2*v^2 ∧
    ((1 : ℝ)*(-1)-1*1) ≠ 0 := by
  exact ⟨by ring, by norm_num⟩

/-!
Exercise 44.3. Can a positive subspace for 2xy contain both (1,1) and (1,2)?

Hint. Subtract the first vector from the second.

Solution. Both vectors give positive values, but their difference (0,1) is nonzero and has
value zero. Closure under subtraction rules out a positive subspace containing them
together.
-/

theorem hyperbolicObstruction (S : Submodule ℝ (ℝ × ℝ))
    (h : ∀ v ∈ S, v ≠ 0 → 0 < 2*v.1*v.2)
    (u : ((1,1) : ℝ × ℝ) ∈ S) (v : ((1,2) : ℝ × ℝ) ∈ S) : False := by
  have k := h _ (S.sub_mem v u) (by norm_num [Prod.ext_iff])
  norm_num at k

/-!
Exercise 44.4. Give a symmetric bilinear form over the binary field that is not alternating.

Hint. Use one dimension.

Solution. Multiplication B(x,y)=xy is bilinear by distributivity and symmetric by
commutativity. Yet B(1,1)=1, so a repeated argument need not give zero.
-/

theorem binarySymmetry (x y : ZMod 2) :
    x*y = y*x ∧ (1 : ZMod 2)*1 ≠ 0 := by
  exact ⟨mul_comm _ _, by decide⟩

/-!
### Workshop 67 · Bilinear forms and symmetry

A bilinear form accepts two vectors and returns a scalar. Its diagonal values can lose
information. What part of the original form is still visible when both inputs are the same?

Definition. A bilinear form B on V is linear in each input with the other fixed. It is
symmetric if B(x,y) = B(y,x) and alternating if B(x,x) = 0 for every x. Write q(x) = B(x,x).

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
Lemma 44.1. For every bilinear form B, show that B(ax,by) = ab B(x,y).

Proof. Holding the second input fixed, pull out a by linearity in the first input. Now hold
the first vector fixed and pull out b. Associativity combines the scalar factors.
-/

theorem bilinearScale (B : V →ₗ[K] V →ₗ[K] K) (x y : V) (a b : K) :
    B (a • x) (b • y) = a*b*B x y := by
  simp [map_smul, mul_assoc, mul_left_comm]

/-!
Theorem 44.2. For q(x) = B(x,x), the difference q(x+y)−q(x)−q(y) equals B(x,y)+B(y,x).

Proof. Expand B(x+y,x+y) in the first variable. Expand each resulting functional in the
second variable. Of the four terms, subtracting the two pure diagonal evaluations leaves
exactly the two mixed evaluations.

The right side only records the symmetric sum of the two cross terms. When B is symmetric
and two is invertible, divide the sum by two to recover B(x,y). An alternating form
contributes nothing at all to the diagonal.
-/

theorem bilinearCrossTerms (B : V →ₗ[K] V →ₗ[K] K) (x y : V) :
    B (x+y) (x+y) - B x x - B y y = B x y + B y x := by
  simp only [map_add, LinearMap.add_apply]
  ring

/-!
Example 44.3. On K², show that the expression x₁y₂−x₂y₁ vanishes when y = x.

Calculation. Substitute the two coordinates of x in both positions. The products are x₁x₂
and x₂x₁. Commutativity of field multiplication makes them equal, so subtraction gives zero.
-/

theorem planeAlternates (x : Fin 2 → K) : x 0*x 1-x 1*x 0 = 0 := by
  ring

/-!
Exercise 44.5. Prove that every alternating bilinear form satisfies B(x,y) = −B(y,x).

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
Exercise 44.6. If q comes from B, prove that q(ax) = a²q(x).

Hint. For the other exercise, use linearity once in each variable.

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
### Workshop 68 · Quadratic forms and polarization

A measurement of the form Q(x) can conceal interactions between coordinates. Taking three
measurements makes the mixed term observable without examining a matrix.

Definition. A quadratic form Q scales by the square of a scalar, and its polar form P(x,y) =
Q(x+y)−Q(x)−Q(y) is bilinear. For real or complex inputs, half of P is the symmetric form
associated to Q.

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
Lemma 44.2. For a quadratic form Q, its polar form is additive in its first input.

Proof. By definition a quadratic form has a bilinear polar form. Fix the second input z. The
resulting functional is linear, so its value on x+y is the sum of its values at x and at y.
-/

theorem polarAddition (Q : QuadraticForm K V) (x y z : V) :
    QuadraticMap.polar Q (x+y) z =
    QuadraticMap.polar Q x z + QuadraticMap.polar Q y z := by
  exact Q.polar_add_left x y z

/-!
Theorem 44.3. Let B be symmetric and Q(x) = B(x,x). Then 2B(x,y) equals the polar form of Q
at x,y.

Proof. The cross-term identity gives the two mixed values. Symmetry identifies B(y,x) with
B(x,y), and their sum becomes twice B(x,y). This argument does not divide by two.

The cross term of x²+4xy+3y² has coefficient four, whereas its symmetric matrix has
off-diagonal entries two. Multiplying the row, matrix and column counts both off-diagonal
positions. This explains the factor two in polarization.
-/

theorem symmetricPolarization (B : V →ₗ[K] V →ₗ[K] K)
    (h : ∀ u v, B u v = B v u) (x y : V) :
    2*B x y = B (x+y) (x+y)-B x x-B y y := by
  rw [bilinearCrossTerms, h y x, two_mul]

/-!
Example 44.4. Rewrite the real quadratic x²+4xy+3y² as a difference of two squares.

Calculation. Complete the square using the first two terms. The square of x+2y supplies 4y²,
one y² more than needed. Subtract that surplus to obtain (x+2y)²−y².
-/

theorem squareCompletion (x y : ℝ) : x^2+4*x*y+3*y^2 = (x+2*y)^2-y^2 := by
  ring

/-!
Exercise 44.7. Prove Q(−x) = Q(x) for every quadratic form.

Hint. For the sign change use degree-two homogeneity.

Solution. View −x as the scalar multiple (−1)x. Homogeneity supplies a factor (−1)(−1),
which is one. The value is therefore unchanged.
-/

theorem quadraticSign (Q : QuadraticForm K V) (x : V) : Q (-x) = Q x := by
  simp

/-!
Exercise 44.8. Show that reversing the order of the inputs of the polar form has no effect.

Hint. For the final equality expand the two polar evaluations and compare the argument
order.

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
Scope. The identity includes characteristic two, where division by two is unavailable.
-/

/-!
## 45. Symplectic bases in the plane

[Read chapter 45](books/LinearAlgebra.pdf#page=235)

Prerequisites. 44 · Bilinear forms, congruence and polarization.

An alternating pairing ω obeys ω(x,x)=0. It is nondegenerate when only zero pairs to zero
with every vector. Such a pairing is symplectic. In a symplectic plane ω((x,y),(u,v))=xv−yu.
A transformation preserving it is symplectic. A line is isotropic since every two of its
vectors are proportional. In the plane it is already maximal among isotropic subspaces.

A symplectic basis in the plane is a pair e,f with ω(e,f)=1. Its determinant is one, so it
spans. The symplectic orthogonal of a subspace consists of vectors pairing to zero with
every member of that subspace. A subspace equal to its symplectic orthogonal is Lagrangian.
For the line generated by e in this basis, pairing ae+bf with e gives −b, so that line is
Lagrangian. The line generated by f is a complementary Lagrangian.

The Darboux construction works in every finite dimension. Given a nonzero vector e,
nondegeneracy supplies f with nonzero pairing. Rescale f so ω(e,f)=1. Subtract
ω(x,f)e−ω(x,e)f from x. Direct pairing with e and f leaves zero in both cases. This splits
off their plane, whose intersection with its symplectic orthogonal is zero. The restriction
to that complement is nondegenerate since a vector in its radical would pair to zero with
the entire space. Repeating removes two dimensions at a time until the zero space remains.
The dimension is even, and the resulting pairs form a Darboux basis.

Example 45.1. Use the shear S(x,y) = (x+2y,y), so t = 2. The unit square has fixed bottom
edge, while the top moves two units right, from (0,1),(1,1) to (2,1),(3,1). Its new side
vectors (1,0) and (2,1) still have signed area one. See Figure 45.
-/

theorem case45 (x : ℝ) :
    let S := fun p : ℝ × ℝ => (p.1+2*p.2,p.2)
    S (x,0) = (x,0) ∧ S (x,1) = (x+2,1) ∧
    S (0,1) = (2,1) ∧ S (1,1) = (3,1) ∧ (1*1-0*2 : ℝ) = 1 := by
  norm_num

/-!
Theorem 45.1. For any t in K the shear (x,y) ↦ (x + ty,y) preserves the standard alternating
form on K².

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
Theorem 45.2. A real two-by-two matrix preserves the alternating area of every ordered
pair precisely when its determinant is one.

Proof. Write the rows as (a,b) and (c,d). Apply the matrix to (x,y) and (u,v). In the new
alternating area the xu and yv terms cancel, leaving (ad−bc)(xv−yu). Determinant one is
sufficient. Conversely use the two coordinate vectors, whose original area is one. Their
transformed area is the determinant itself. This explains the shear in Figure 45.
-/

theorem planeAreaCriterion (a b c d : ℝ) :
    (∀ x y u v : ℝ, (a*x+b*y)*(c*u+d*v)-(c*x+d*y)*(a*u+b*v) = x*v-y*u) ↔
      a*d-b*c=1 := by
  constructor
  · intro h
    simpa [mul_comm c b] using h 1 0 0 1
  · intro h x y u v
    calc
      _ = (a*d-b*c)*(x*v-y*u) := by ring
      _ = _ := by rw [h, one_mul]

/-!
### Problems
-/

/-!
Exercise 45.1. For which a,b is (x,y) ↦ (ax,by) symplectic on K²?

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
### Practice lab 5 · Find a Lagrangian complement

Work in K² with e=(2,1). Find a second vector f for which ω(e,f)=1, then recover the
coordinates of a general vector in this basis.
-/

/-!
Example 45.2. Over ℝ with f=(1,1), the determinant is 2·1−1·1=1. The ordinary dot product is
3, so this symplectic basis is not Euclidean orthogonal.
-/

theorem symplecticFrame :
    (2*1-1*1 : ℝ) = 1 ∧ (2*1+1*1 : ℝ) = 3 := by norm_num

/-!
Exercise 45.2. Parameterize all vectors f=(u,v) with ω(e,f)=1.

Hint. Use v as the free variable.

Solution. The equation is 2v−u=1. Hence f=(2v−1,v) and every v in K works. Changing v adds a
multiple of e.
-/

theorem symplecticPartners {K : Type} [Field K] (u v : K) : 2*v-u = 1 ↔ u = 2*v-1 := by
  constructor <;> intro h <;> linear_combination -h

/-!
Exercise 45.3. Find the symplectic orthogonal of the line spanned by e.

Hint. Test the generator.

Solution. The equation 2y−x=0 gives (x,y)=y(2,1). Conversely each such multiple pairs to
zero with e, so the line is its own symplectic orthogonal.
-/

theorem lagrangianLine {K : Type} [Field K] (x y : K) :
    2*y-x = 0 ↔ ∃ a : K, x = 2*a ∧ y = a := by
  constructor
  · intro h
    exact ⟨y, by linear_combination -h, rfl⟩
  · rintro ⟨a, rfl, rfl⟩
    ring

/-!
Exercise 45.4. Decompose (x,y) into the lines through (2,1) and (1,1). Prove uniqueness.

Hint. Subtract the coordinate equations.

Solution. Writing (x,y)=(2a+b,a+b) forces a=x−y, then b=2y−x. Substituting these expressions
recovers both coordinates.
-/

theorem lagrangianCoordinates {K : Type} [Field K] (x y a b : K) :
    (x = 2*a+b ∧ y = a+b) ↔ (a = x-y ∧ b = 2*y-x) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor
  · linear_combination k - h
  · linear_combination h - 2*k
  · linear_combination -2*h - k
  · linear_combination -h - k

/-!
Scope. A simultaneous shear of two vectors preserves their alternating pairing for every
field parameter.
-/

/-!
## 46. Tensor products, dimension and contraction

[Read chapter 46](books/LinearAlgebra.pdf#page=238)

Prerequisites. 14 · Bases and coordinate maps • 20 · Duality and annihilators.

A tensor product turns bilinear measurements into linear ones. Start with formal linear
combinations of pairs. Take the quotient by the span of every relation expressing additivity
and scalar compatibility in either position. Write x ⊗ y for the class of a pair. Such pure
tensors span the quotient, although their sums need not be pure. Evaluating a linear
functional against one slot is called contraction.

In a pair of finite bases, bᵢ ⊗ cⱼ form a basis, so dim(V ⊗ W)=dim V · dim W. The spanning
argument expands both factors. For independence apply the products of the coordinate
functionals, which read off one coefficient at a time. More generally, contracting the first
slot against a functional f sends v ⊗ w to f(v)w. Bilinearity ensures that the result is
independent of the chosen expansion.

Example 46.1. Let L be the linear lift of the real dot product. Pairing e₁ = (1,0) with e₂ =
(0,1) gives L(e₁ ⊗ e₂) = 0. Pairing e₁ with itself gives L(e₁ ⊗ e₁) = 1.
-/

theorem case46 (L : (ℝ × ℝ) ⊗[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x y : ℝ × ℝ, L (x ⊗ₜ[ℝ] y) = x.1*y.1 + x.2*y.2) :
    L ((1,0) ⊗ₜ[ℝ] (0,1)) = 0 ∧ L ((1,0) ⊗ₜ[ℝ] (1,0)) = 1 := by
  rw [h, h]
  norm_num

/-!
Theorem 46.1. Every bilinear map B from V × W to U over K has exactly one linear extension
on V ⊗ W taking x ⊗ y to B(x,y).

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
### Problems
-/

/-!
Exercise 46.1. Let L be the linear functional on the tensor square of the real plane induced
by the dot product. Compute L((1,1) ⊗ (2,−1)).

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
### Practice lab 6 · Read a tensor by contraction

Think of a sum of pure tensors as a table of coefficients. Each coordinate functional on the
first factor extracts one row. We will also use a second functional to read an individual
cell.
-/

/-!
Example 46.2. For u ⊗ x + v ⊗ y, if f(u)=2 and f(v)=−1 then the contraction is 2x−y. This
uses the linearity of the contraction on sums.
-/

theorem contractTwoTerms {K : Type} [Field K] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] K)
    (C : V ⊗[K] W →ₗ[K] W) (h : ∀ a b, C (a ⊗ₜ[K] b) = f a • b)
    (u v : V) (x y : W) (hu : f u = 2) (hv : f v = -1) :
    C (u ⊗ₜ[K] x + v ⊗ₜ[K] y) = (2 : K) • x - y := by
  rw [map_add, h, h, hu, hv, neg_one_smul, sub_eq_add_neg]

/-!
Exercise 46.2. Over K, identify scalar-valued bilinear forms on V × W with linear
functionals on V ⊗ W by a linear equivalence.

Hint. Lift a pairing. Reverse the construction by evaluation on pure tensors.

Solution. Evaluation recovers the original pairing on each (v,w). Conversely lifting the
pairing associated to a functional recovers it on every pure tensor and hence on the whole
space. Both operations preserve sums and scalar multiples by evaluation.
-/

theorem bilinearTensorDual {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    Nonempty ((V →ₗ[K] W →ₗ[K] K) ≃ₗ[K] (V ⊗[K] W →ₗ[K] K)) := by
  exact ⟨TensorProduct.lift.equiv (RingHom.id K) V W K⟩

/-!
Exercise 46.3. Suppose a real pairing B reads 3 on (u,x) and −2 on (v,y). What does its lift
read on u ⊗ x − v ⊗ y?

Hint. Move the subtraction through the lift first.

Solution. Linearity gives B(u,x)−B(v,y)=3−(−2)=5. No factorization of the difference into a
pure tensor is needed.
-/

theorem tensorSignedMeasurement {V W : Type}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v : V) (x y : W)
    (h : B u x = 3) (k : B v y = -2) :
    TensorProduct.lift B (u ⊗ₜ[ℝ] x - v ⊗ₜ[ℝ] y) = 5 := by
  rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, h, k]
  norm_num

/-!
Exercise 46.4. If a linear scalar measurement of a tensor is nonzero, can the tensor vanish?
Use this to test a pure tensor on which B reads a nonzero value.

Hint. Every linear map sends zero to zero.

Solution. If the pure tensor were zero, its image under the lift would vanish. The defining
equation of the lift would then give B(u,x)=0, a contradiction.
-/

theorem pairingDetectsTensor {K : Type} [Field K] {V W : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (B : V →ₗ[K] W →ₗ[K] K) (u : V) (x : W) (h : B u x ≠ 0) :
    u ⊗ₜ[K] x ≠ 0 := by
  intro hz
  apply h
  rw [← TensorProduct.lift.tmul (f' := B), hz, map_zero]

/-!
### Workshop 69 · The universal property of tensors

A bilinear operation in two variables becomes linear after changing its domain. The tensor
product is designed to make this conversion unambiguous for every target space.

Definition. The tensor product V ⊗ W is generated by pure tensors x ⊗ y, subject to
linearity in each input and the identification (ax) ⊗ y = x ⊗ (ay). Equal tensors can have
different sum representations.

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
Lemma 46.1. For vectors x,y and scalar a, show that a can be moved from the first input of a
pure tensor to the second.

Proof. Linearity in the first variable makes (ax) ⊗ y equal to a times x ⊗ y. Linearity in
the second gives x ⊗ (ay) equal to that same scalar multiple.
-/

theorem tensorBalance (x : V) (y : W) (a : K) :
    (a • x) ⊗ₜ[K] y = x ⊗ₜ[K] (a • y) := by
  exact TensorProduct.smul_tmul a x y

/-!
Theorem 46.2. Every bilinear map B from V and W to U factors uniquely as a linear map on V ⊗
W taking x ⊗ y to B(x,y).

Proof. Assign the proposed values on generators and extend linearly to formal sums.
Bilinearity respects each defining relation, so the assignment descends to the tensor
product. Any two linear maps agreeing on all generators agree on every sum, giving
uniqueness.

One construction starts with a free vector space on formal pairs. Impose the bilinear rules
by quotienting by the span of their differences. A bilinear map vanishes on those
differences after linear extension, so its value is well defined on each quotient class.
-/

theorem bilinearLiftUnique (B : V →ₗ[K] W →ₗ[K] U) :
    ∃! L : V ⊗[K] W →ₗ[K] U, ∀ x y, L (x ⊗ₜ[K] y) = B x y := by
  refine ⟨TensorProduct.lift B, fun x y => ?_, fun L h => ?_⟩
  · exact TensorProduct.lift.tmul x y
  · exact TensorProduct.ext' fun x y => (h x y).trans
      (TensorProduct.lift.tmul x y).symm

/-!
Example 46.3. Expand (u+v) ⊗ (x+y) into four pure tensors.

Calculation. Separate the first sum to get u ⊗ (x+y) plus v ⊗ (x+y). In each of these two
terms split the second sum. This yields exactly the four pairings.
-/

theorem tensorExpansion (u v : V) (x y : W) :
    (u+v) ⊗ₜ[K] (x+y) = (u ⊗ₜ[K] x + u ⊗ₜ[K] y) +
      (v ⊗ₜ[K] x + v ⊗ₜ[K] y) := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]

/-!
Exercise 46.5. Show that the canonical exchange of factors sends x ⊗ y to y ⊗ x.

Hint. Follow each pure tensor through the defining rule for a map.

Solution. The reversed pairing is bilinear, so it induces a linear map in the required
direction. Swapping again gives the identity on the generators. Hence this is precisely the
canonical equivalence of the two tensor products.
-/

theorem tensorSwap (x : V) (y : W) :
    TensorProduct.comm K V W (x ⊗ₜ[K] y) = y ⊗ₜ[K] x := by
  exact TensorProduct.comm_tmul K V W x y

/-!
Exercise 46.6. For endomorphisms S and T on the two factors, evaluate the induced map S ⊗ T
at x ⊗ y.

Hint. To prove equality, check the maps on a generating set.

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
### Workshop 70 · Tensor bases and geometry

Why does a product of vector spaces add dimensions while a tensor product multiplies them? A
coordinate in the tensor product records a pair of basis labels.

Definition. Given bases b and c, the tensor basis is indexed by pairs (i,j) with vector bᵢ ⊗
cⱼ. For real inner product spaces the canonical pairing of pure tensors multiplies the
pairings in the two factors.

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
Lemma 46.2. Evaluate the tensor basis associated with b and c at the pair (i,j).

Proof. Its construction pairs the two labeled basis vectors by the tensor map. The lifted
products of coordinate functionals read one at the chosen pair and zero on every other pair,
identifying this vector as bᵢ ⊗ cⱼ.
-/

theorem pairedBasisElement {ι κ : Type} (b : Basis ι K V) (c : Basis κ K W)
    (i : ι) (j : κ) : b.tensorProduct c (i,j) = b i ⊗ₜ[K] c j := by
  exact Basis.tensorProduct_apply b c i j

/-!
Theorem 46.3. For finite-dimensional spaces over the same field, the dimension of their
tensor product is the product of their dimensions.

Proof. Choose a basis of each space. Bilinearity expands every pure tensor in the paired
family. This suffices for spanning, and the lifted coordinate products establish
independence. The size of the Cartesian product of the two finite index sets is the product
of their sizes.

Let b∗ᵢ and c∗ⱼ denote coordinate functionals. The product b∗ᵢ(x)c∗ⱼ(y) is bilinear. Its
lift reads one chosen coefficient of a tensor expansion. Applying it to a vanishing sum
forces that coefficient to vanish, one pair at a time.
-/

theorem pairedDimension [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V ⊗[K] W) = finrank K V * finrank K W := by
  exact Module.finrank_tensorProduct

/-!
Example 46.4. If V has dimension two and W has dimension three, find the dimension of V ⊗ W.

Calculation. A two-element basis paired with a three-element basis gives two rows of three
labels each. By the dimension formula these six labels account for the entire tensor
product.
-/

theorem tensorTwoByThree [FiniteDimensional K V] [FiniteDimensional K W]
    (hv : finrank K V = 2) (hw : finrank K W = 3) :
    finrank K (V ⊗[K] W) = 6 := by
  rw [pairedDimension, hv, hw]

/-!
Exercise 46.7. For four vectors of the same real inner product space, evaluate the inner
product of x ⊗ y and u ⊗ v.

Hint. Expand the inner product of two pure tensors using the two factor pairings.

Solution. First pair x with u and y with v. Multiplying the two numbers gives a pairing
bilinear in each tensor’s two generating inputs. It extends in each argument by the
universal property. This is the defining product inner product.
-/

theorem tensorRealPairing (x y u v : H) :
    ⟪x ⊗ₜ[ℝ] y, u ⊗ₜ[ℝ] v⟫ = ⟪x,u⟫ * ⟪y,v⟫ := by
  exact TensorProduct.inner_tmul ℝ x u y v

/-!
Exercise 46.8. Find the norm of x ⊗ y in the tensor square of a real inner product space.

Hint. Put the same pure tensor in both slots and use the squared norm identity.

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
Scope. The tensor product supplies both existence and uniqueness of a linear lift of a
bilinear map.
-/

/-!
## 47. Exterior powers and signed volume

[Read chapter 47](books/LinearAlgebra.pdf#page=243)

Prerequisites. 21 · Determinants and orientation • 46 · Tensor products, dimension and
contraction.

An alternating map is multilinear and vanishes when two arguments agree. The exterior power
is the quotient of the tensor power by the span of tensors with repeated arguments. The
class of a pure tensor is a wedge. A map T acts on every factor and respects the
repeated-vector relations. In dimension two the coefficient of e₁ ∧ e₂ measures signed area.

Take the tensor algebra, whose product concatenates tensors, and quotient by the two-sided
ideal generated by all v ⊗ v. Its degree-k part is the kth exterior power. Expanding (u+v) ∧
(u+v)=0 gives u ∧ v=−v ∧ u. Thus repeated slots vanish even if separated. A k-linear
alternating map first lifts to the tensor power and kills the relations, hence descends to a
unique linear map on the exterior power. Uniqueness follows since simple wedges span.

For a basis of size n, the wedges with strictly increasing indices span by reordering and
discarding repeats. For each k-subset of indices, the determinant of those k coordinate rows
is an alternating measurement. It reads 1 on the corresponding ordered wedge and 0 on all
others, proving independence. Thus dim ΛᵏV is the binomial coefficient n choose k. In top
degree there is a single basis wedge. Expanding its image gives exactly the signed
permutation sum for det T, so ΛⁿT acts by this scalar.

Example 47.1. The area form takes (2,0),(0,3) to 2·3−0·0 = 6. Reversing the arguments gives
0·0−3·2 = −6. This is the sign change for one exchange.
-/

theorem case47 :
    (2*3-0*0 : ℝ) = 6 ∧ (0*0-3*2 : ℝ) = -6 := by norm_num

/-!
Theorem 47.1. Interchanging two distinct slots of an alternating multilinear map over K
negates the value.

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
### Problems
-/

/-!
Exercise 47.1. Over the reals compute (e₁ + e₂) ∧ (e₁ − e₂).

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
### Practice lab 7 · Measure volume without a metric

Fix the orientation e₁ ∧ e₂ ∧ e₃. Expanding a wedge of three columns kills repeated basis
vectors. Each surviving permutation contributes its sign times the product of its entries,
precisely the determinant. Use this coefficient as the signed volume.
-/

/-!
Example 47.2. For the columns (1,0,0), (1,2,0), (0,1,3) only the diagonal term survives and
gives volume 6.
-/

theorem wedgeVolume :
    (!![(1 : ℝ),1,0; 0,2,1; 0,0,3]).det = 6 := by
  norm_num [Matrix.det_fin_three]

/-!
Exercise 47.2. Swap the first and last columns. Compute the new orientation and unsigned
volume.

Hint. One transposition reverses the sign.

Solution. Expansion down the last column gives the two-by-two determinant 1·0−2·3=−6. The
sign reverses and the absolute value remains 6.
-/

theorem reverseWedgeVolume :
    let A := !![(0 : ℝ),1,1; 1,2,0; 3,0,0]
    A.det = -6 ∧ |A.det| = 6 := by
  norm_num [Matrix.det_fin_three]

/-!
Exercise 47.3. For the oriented area pairing on the plane, show that adding any multiple of
v to u leaves u ∧ v unchanged.

Hint. Expand the two products containing the new multiple.

Solution. For u=(a,b), v=(c,d) the change is tcd−tdc=0. This is the coordinate version of v
∧ v=0.
-/

theorem wedgeShear {F : Type} [Field F] (a b c d t : F) :
    (a+t*c)*d-(b+t*d)*c = a*d-b*c := by ring

/-!
Exercise 47.4. For a bilinear map over K B with B(w,w)=0, prove the antisymmetry used in the
quotient construction.

Hint. Evaluate B(u+v,u+v) in two ways.

Solution. The diagonal terms vanish, leaving B(u,v)+B(v,u)=0. Move the second term to the
other side.
-/

theorem wedgeAntisymmetry {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (h : ∀ w, B w w = 0) (u v : V) :
    B u v = -B v u := by
  have e := h (u+v)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_right e

/-!
### Workshop 71 · Alternating forms detect dependence

A repeated vector makes an alternating expression vanish. Multilinearity then turns this
obvious obstruction into a test that applies to any linearly dependent input list.

Definition. An alternating form F on a finite family of slots is linear in each slot
separately and is zero whenever two different slots contain equal vectors. The notation v\[i
← x\] replaces slot i by x.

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
Lemma 47.1. If vᵢ = vⱼ for i ≠ j, every alternating form evaluates to zero on v.

Proof. The distinct indices specify two different arguments of the form. Their values
coincide, so the defining vanishing condition for an alternating map applies directly.
-/

theorem repeatedSlotZero {ι : Type} (F : AlternatingMap K V K ι) (v : ι → V)
    (i j : ι) (h : v i = v j) (e : i ≠ j) : F v = 0 := by
  exact F.map_eq_zero_of_eq v h e

/-!
Theorem 47.2. An alternating scalar form on finitely many slots vanishes on a linearly
dependent family.

Proof. Express one vector as a linear combination of the others using a nonzero coefficient
in a relation. Linearity expands the form into a sum of evaluations with repeated vectors.
All summands vanish by Lemma 47.1. An empty combination also contributes zero.

In a dependence choose one coefficient different from zero. Divide by it to solve for that
vector. After expanding, the other slots have not changed. Hence each surviving expression
has a vector appearing twice, which is exactly the defining obstruction.
-/

theorem dependentSlots {ι : Type} [Fintype ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (h : ¬ LinearIndependent K v) : F v = 0 := by
  exact F.map_linearDependent v h

/-!
Example 47.3. Replace the ith vector by the jth, with i ≠ j. Find the new value of F.

Calculation. The update puts vⱼ into the ith slot while leaving slot j untouched. Two
distinct slots are now equal. The evaluation is therefore zero independently of the original
value.
-/

theorem copiedSlot {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i j : ι) (h : i ≠ j) :
    F (Function.update v i (v j)) = 0 := by
  exact F.map_update_self v h

/-!
Exercise 47.5. Prove that replacing one slot by zero makes the whole form zero.

Hint. Set just one input to zero.

Solution. Hold all other inputs fixed. In the remaining variable the form is a linear
functional. Its value at the zero vector is zero by additivity and cancellation.
-/

theorem vanishingSlot {ι : Type} [DecidableEq ι] (F : AlternatingMap K V K ι)
    (v : ι → V) (i : ι) : F (Function.update v i 0) = 0 := by
  exact F.map_update_zero v i

/-!
Exercise 47.6. If a finite input list gives a nonzero alternating evaluation, prove that the
vectors are independent.

Hint. To show independence, argue by contradiction using the main theorem.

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
Scope. The two slots must be distinct. In characteristic two the sign change has no visible
effect.
-/

/-!
## 48. Homogeneous coordinates and a Grassmannian chart

[Read chapter 48](books/LinearAlgebra.pdf#page=247)

Prerequisites. 47 · Exterior powers and signed volume.

Projective space P(V) is the quotient of V without zero by v ∼ w when w=av for some nonzero
scalar a. The classes correspond to lines through zero, each with its origin removed. The
Grassmannian Gr(k,V) is the set of k-dimensional linear subspaces of V. In particular
Gr(1,V)=P(V) under this correspondence. Describe a two-plane by the rows of a full-rank
two-row matrix. Changing its row basis multiplies all two-column minors by the same nonzero
determinant. These minors, taken up to scale, are its Plücker coordinates.

On the chart where p₁₂ is nonzero the first two columns form an invertible block. Multiply
on the left by its inverse. The unique resulting rows are (1,0,a,b) and (0,1,c,d). The six
minors in lexicographic order are 1,c,d,−a,−b,ad−bc. Hence the four middle entries are free
and the remaining entry is forced. Other charts use a different invertible pair of columns.

Example 48.1. For four columns a = (1,0), b = (0,1), c = (1,1), d = (1,2), the six minors
are 1,1,2,−1,−1,1 in the order ab, ac, ad, bc, bd, cd. The three signed products are 1, 1,
−2 and cancel.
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
Theorem 48.1. For columns a,b,c,d in K², write \[ab\] for their two-column minor. Then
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
### Problems
-/

/-!
Exercise 48.1. Can p₁₂ = p₃₄ = 1 with all other minors zero come from a two-plane in K⁴?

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
### Practice lab 8 · Normalize a plane by a nonzero minor

Consider a real projective point of six coordinates proposed as the minors of two rows. A
common rescaling changes the area units. The represented plane is determined by ratios.
-/

/-!
Example 48.2. The tuple (2,6,8,−2,−4,−4) normalizes to (1,3,4,−1,−2,−2). Its last entry
agrees with 1·4−2·3.
-/

theorem chartNormalization :
    (6/2 : ℝ) = 3 ∧ (8/2 : ℝ) = 4 ∧ (-2/2 : ℝ) = -1 ∧
    (-4/2 : ℝ) = -2 ∧ (1*4-2*3 : ℝ) = -2 := by norm_num

/-!
Exercise 48.2. Show that a common nonzero multiple of the coordinates leaves a normalized
entry unchanged.

Hint. Cancel the multiplier in numerator and denominator.

Solution. For nonzero pivot p and scale s, multiplication of both sides by sp gives sx on
each side. Thus the ratio is independent of the representative.
-/

theorem chartScale {K : Type} [Field K] (x p s : K) (hp : p ≠ 0) (hs : s ≠ 0) :
    (s*x)/(s*p) = x/p := by field_simp

/-!
Exercise 48.3. Find a membership test for the plane with rows (1,0,1,2) and (0,1,3,4).

Hint. Read the coefficients from the first two components.

Solution. A row combination has the form (x,y,x+3y,2x+4y). These last two equations suffice
since the first two coordinates determine the combination.
-/

theorem chartMembership {K : Type} [Field K] (x y z w : K) :
    (∃ a b : K, x = a ∧ y = b ∧ z = a+3*b ∧ w = 2*a+4*b) ↔
      z = x+3*y ∧ w = 2*x+4*y := by
  constructor
  · rintro ⟨a,b,rfl,rfl,h,k⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨x,y,rfl,rfl,h,k⟩

/-!
Exercise 48.4. If p₁₂=1 and the four middle minors are c,d,−a,−b, recover p₃₄ from the
Plücker relation.

Hint. Keep the signs on the fourth and fifth minors.

Solution. The equation is p₃₄+c b−d a=0, forcing p₃₄=ad−bc. This is the determinant of the
last two columns, so the normalized chart realizes every such tuple.
-/

theorem chartLastMinor {K : Type} [Field K] (a b c d z : K) :
    1*z-c*(-b)+d*(-a) = 0 ↔ z = a*d-b*c := by
  constructor <;> intro h <;> linear_combination h

/-!
Scope. This relation is a necessary test on six minors of four plane vectors.
-/

/-!
## 49. Cyclic representations and intertwiners

[Read chapter 49](books/LinearAlgebra.pdf#page=249)

Prerequisites. 16 · Linear maps and fibers • 20 · Duality and annihilators • 25 ·
Eigenvectors and invariant lines.

A group has an associative product, an identity and an inverse for each element. A
representation assigns invertible maps A(g) with A(gh)=A(g)A(h) and A(1)=I. A
subrepresentation is a subspace stable under all these maps. An irreducible representation
is nonzero and has no proper nonzero subrepresentation. An intertwiner satisfies FA(g)=B(g)F
for each g.

Maschke’s argument. For a finite group acting on a real vector space, one can produce an
invariant complement to an invariant subspace by averaging a projection onto it. Each
conjugated projection still maps into that subspace and fixes it pointwise. Averaging
preserves both properties and permuting the summands shows that the average commutes with
the action. Its kernel is then the required invariant complement. Division by the group
order is essential.

Example 49.1. The sum functional F(x,y) = x+y is unchanged by swapping the two coordinates.
It intertwines the swap with the identity on the real line. Its kernel is the line of pairs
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
Theorem 49.1. If F intertwines two indexed families of linear operators A and B, then ker F
is invariant under every A(g).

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
Theorem 49.2. Schur’s lemma. A nonzero intertwiner between irreducible representations over
a field K is bijective.

Proof. The kernel is invariant by the intertwining identity. It cannot be the whole domain,
so irreducibility forces it to be zero. Every image vector Tx is carried to T(A(g)x), again
an image vector. Since the image is nonzero, irreducibility forces it to be the entire
target. Thus T is bijective.
-/

theorem workshop49 {K : Type} [Field K] {E F : Type} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {G : Type}
    (A : G → Module.End K E) (B : G → Module.End K F)
    (T : E →ₗ[K] F) (hn : T ≠ 0) (h : ∀ g x, T (A g x) = B g (T x))
    (irE : ∀ S : Submodule K E, (∀ g x, x ∈ S → A g x ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (irF : ∀ S : Submodule K F, (∀ g x, x ∈ S → B g x ∈ S) →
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
### Problems
-/

/-!
Exercise 49.1. Prove image invariance for an intertwiner F without any hypothesis of
irreducibility.

Hint. Write a vector in the image as F(x) and find an explicit preimage for B(g)F(x).

Solution. The relation B(g)F(x)=F(A(g)x) exhibits A(g)x as the desired preimage. Thus each
target operator maps the image into itself.
-/

theorem intertwinerImage {K V W G : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : G → Module.End K V) (B : G → Module.End K W)
    (F : V →ₗ[K] W) (h : ∀ g x, F (A g x) = B g (F x))
    (g : G) (y : W) (hy : y ∈ LinearMap.range F) :
    B g y ∈ LinearMap.range F := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨A g x, h g x⟩

/-!
### Practice lab 9 · How a three-cycle splits the space

Let the generator of the cyclic group C₃ send (x,y,z) to (z,x,y). Over ℝ the orbit average
fixes exactly the constant triples. The character of a representation at a group element is
the trace of its matrix.
-/

/-!
Example 49.2. The three-cycle permutes basis vectors without fixed points. Its permutation
matrix has trace 0, while the identity has trace 3.
-/

theorem cycleCharacter :
    (!![(0 : ℝ),0,1;1,0,0;0,1,0]).trace = 0 ∧
    (!![(1 : ℝ),0,0;0,1,0;0,0,1]).trace = 3 := by
  norm_num [Matrix.trace, Fin.sum_univ_succ]

/-!
Exercise 49.2. Verify the defining relation for C₃ and characterize the fixed triples.

Hint. Follow the coordinates for three moves.

Solution. Two applications give (y,z,x), and a third restores (x,y,z). Equality with the
first move means z=x, x=y and y=z, precisely the constant triples.
-/

theorem cycleFixed {K : Type} [Field K] (x y z : K) :
    let g := fun t : K × K × K => (t.2.2,t.1,t.2.1)
    g (g (g (x,y,z))) = (x,y,z) ∧
    (g (x,y,z) = (x,y,z) ↔ x = y ∧ y = z) := by
  refine ⟨rfl, ?_⟩
  simp only [Prod.mk.injEq]
  constructor
  · exact fun h => h.2
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

/-!
Exercise 49.3. Compute the average and prove the remainder belongs to the invariant plane
x+y+z=0.

Hint. Each coordinate of the average sees each original entry once.

Solution. Each average coordinate is m=(x+y+z)/3. Subtracting m leaves sum zero. Cycling
entries preserves that sum and thus the plane.
-/

theorem cycleAverage (x y z : ℝ) :
    let m := (x+y+z)/3
    (z+x+y)/3 = m ∧ (y+z+x)/3 = m ∧
    (x-m)+(y-m)+(z-m) = 0 ∧ z+x+y = x+y+z := by
  dsimp
  constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

/-!
Exercise 49.4. Why is the decomposition into a fixed vector and a zero-sum vector unique?

Hint. Find the intersection.

Solution. A vector in both is (a,a,a) with 3a=0, hence a=0 over ℝ. The difference of any two
proposed fixed parts lies in this intersection.
-/

theorem cycleDirectSum (a : ℝ) (h : a+a+a = 0) : a = 0 := by linarith

/-!
Scope. Invariance of the kernel only needs an intertwining identity for each operator in the
family.
-/

/-!
## 50. Commutators and the Lie algebra sl₂

[Read chapter 50](books/LinearAlgebra.pdf#page=251)

Prerequisites. 7 · Products and transposes • 24 · Trace and cyclic symmetry • 49 · Cyclic
representations and intertwiners.

Invertible square matrices form a group under multiplication. Near its identity a
differentiable curve has a first-order term I+tA. Multiplying two such curves in opposite
orders exposes AB−BA at second order when the curves are I+tA and I+tB. This bracket is
bilinear, alternating and satisfies the Jacobi identity. These three properties define a Lie
algebra.

Write sl₂ for the real trace-zero two-by-two matrices. The standard generators E,F have a
single 1 in the upper and lower off-diagonal positions respectively. Put H=diag(1,−1). Every
element is a unique linear combination of H,E,F because its diagonal entries are opposites.
Conjugation by an invertible matrix preserves trace by cyclicity and preserves the bracket
by cancellation of the inner inverse pair. This action is called the adjoint action.

In the real case a matrix Lie group is a subgroup of GL(n,ℝ) that is a smooth embedded
submanifold. Locally it has smooth coordinates in which it is a coordinate plane. Its
tangent space at I consists of derivatives γ′(0) of smooth curves in the group with γ(0)=I.
For the determinant-one group, differentiating the determinant at I gives trace, as only the
diagonal terms contribute at first order. The calculations here use the resulting matrix
bracket directly.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 50.1. For the real matrix units E₁₂ and E₂₁, the first product is the projection
onto the first axis and the reverse product projects onto the second. Their commutator is
diag(1,−1).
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
Theorem 50.1. The bracket \[A,B\] = AB − BA of square matrices over K satisfies
\[A,\[B,C\]\] + \[B,\[C,A\]\] + \[C,\[A,B\]\] = 0.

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
### Problems
-/

/-!
Exercise 50.1. Show that trace-zero real square matrices are closed under the commutator
bracket.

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
### Practice lab 10 · Three brackets and a conjugation

The worked example above gives the commutator of E and F. The remaining relations describe
how the diagonal element acts on both off-diagonal directions.
-/

/-!
Example 50.2. For rows (a,b),(c,−a), the coefficients of H,E,F are a,b,c. The fourth entry
is forced by the condition a+d=0.
-/

theorem tracelessDiagonal (a d : ℝ) : a+d = 0 ↔ d = -a := by
  constructor <;> intro h <;> linarith

/-!
Exercise 50.2. Evaluate the bracket of H and E.

Hint. Left multiplication scales rows. Right multiplication scales columns.

Solution. HE=E and EH=−E, so their difference is 2E.
-/

theorem raiseBracket {K : Type} [Field K] :
    let H := !![(1 : K),0;0,-1]
    let E := !![(0 : K),1;0,0]
    H*E-E*H = (2 : K) • E := by
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Exercise 50.3. Determine the bracket of H and F.

Hint. Track the lower left entry.

Solution. HF=−F and FH=F. The result is −2F, with the opposite weight from E.
-/

theorem lowerBracket {K : Type} [Field K] :
    let H := !![(1 : K),0;0,-1]
    let F := !![(0 : K),0;1,0]
    H*F-F*H = (-2 : K) • F := by
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Exercise 50.4. Prove bracket preservation for conjugation by P with inverse Q, in any square
size.

Hint. Group each middle product as QP.

Solution. Expand both products of conjugates. The inner QP cancels in each term, leaving
PABQ−PBAQ. Distribute to recover P(AB−BA)Q.
-/

theorem adjointBracket {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
    (P Q A B : Matrix I I K) (h : Q*P = 1) :
    P*A*Q*(P*B*Q)-P*B*Q*(P*A*Q) = P*(A*B-B*A)*Q := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (P*A) Q P, Matrix.mul_assoc (P*B) Q P, h]
  simp

/-!
Scope. The Jacobi identity uses associativity of matrix multiplication. Pairwise commutation
is unnecessary.
-/

/-!
## 51. Induced norms and duality

[Read chapter 51](books/LinearAlgebra.pdf#page=253)

Part 6 · Matrix and operator analysis. The absolute value on scalars is replaced by a norm
on vectors. A norm vanishes only at zero, scales by the absolute value of a scalar, and
obeys the triangle inequality. A bounded linear operator increases every length by at most a
fixed finite factor.

Prerequisites. 31 · Inner products and inequalities • 39 · Singular values and low rank.

The induced norm is the smallest nonnegative C bounding ‖Ax‖ by C‖x‖ for every x.
Equivalently on a nonzero space take the supremum of the ratios over nonzero inputs. The
dual norm uses the same rule for a functional. Testing a particular vector gives a lower
bound. To prove equality one also needs a uniform upper bound.

For a real matrix the induced 1-norm is the largest absolute column sum. Expand Ax in
columns, use the triangle inequality and then test a coordinate vector corresponding to a
largest column. The induced infinity norm is the largest absolute row sum. Bound each output
coordinate separately and choose the signs of the entries of a maximizing row as the test
vector. In contrast, the Schatten p-norm takes the vector p-norm of the singular values. For
p=2 it gives the Frobenius norm.

For a bounded functional f the dual norm is sup |f(x)| over ‖x‖≤1. For example, on a real
coordinate space with sum norm, coefficients aᵢ give dual norm max |aᵢ|. The triangle
inequality gives the upper bound and a coordinate vector attains it.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 51.1. The diagonal maps A = diag(3,1) and B = diag(2,1) stretch the first axis by 3
and 2. On any (x,y), their squared outputs are bounded by 9 and 4 times x²+y². The product
has bound 36, attained on (1,0), so the three operator norms are 3, 2 and 6.
-/

theorem case51 (x y : ℝ) :
    (3*x)^2+y^2 ≤ 9*(x^2+y^2) ∧ (2*x)^2+y^2 ≤ 4*(x^2+y^2) ∧
    (3*(2*x))^2+y^2 ≤ 36*(x^2+y^2) ∧
    ((3*(2*1))^2+0^2 : ℝ) = 36 := by
  refine ⟨?_,?_,?_,by norm_num⟩ <;> nlinarith [sq_nonneg y]

/-!
Theorem 51.1. For bounded linear operators A,B on a real inner product space, the operator
norm of A after B is at most ‖A‖‖B‖.

Proof. For every x, ‖A(Bx)‖ ≤ ‖A‖‖Bx‖ ≤ ‖A‖‖B‖‖x‖. The nonnegative factor ‖A‖‖B‖ is an
admissible bound in the definition of the operator norm.
-/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem compositionBound (A B : H →L[ℝ] H) : ‖A.comp B‖ ≤ ‖A‖ * ‖B‖ := by
  exact A.opNorm_comp_le B

end

/-!
Theorem 51.2. A linear map between real normed spaces is continuous exactly when it has a
uniform bound ‖Tx‖≤C‖x‖ with C nonnegative.

Proof. If T is continuous at zero, choose δ>0 so that ‖u‖<δ implies ‖Tu‖<1. For x nonzero,
apply this to δx/(2‖x‖) and rescale to get C=2/δ. Zero satisfies the same estimate.
Conversely applying a uniform bound to x−y makes T Lipschitz, hence continuous.
-/

theorem continuousExactlyBounded {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →ₗ[ℝ] W) :
    Continuous T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  constructor
  · intro h
    let L : V →L[ℝ] W := ⟨T, h⟩
    exact ⟨‖L‖, norm_nonneg _, L.le_opNorm⟩
  · rintro ⟨C, _, h⟩
    exact (T.mkContinuous C h).continuous

/-!
### Problems
-/

/-!
Exercise 51.1. Use the two coordinate projections on the real plane. Give sharp squared-norm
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
### Practice lab 11 · Compare three ways to measure a vector

On the real plane use the sum, Euclidean and maximum norms. Distinguish the length of a
vector from the norm of the linear functional that measures it.
-/

/-!
Example 51.2. For v=(3,−4) the lengths are 7, 5 and 4 respectively. Each computation uses
the magnitudes 3 and 4.
-/

theorem threeVectorLengths :
    |(3 : ℝ)|+|-4| = 7 ∧ Real.sqrt (3^2+(-4)^2) = 5 ∧
    max |(3 : ℝ)| |-4| = 4 := by
  have h : Real.sqrt (3^2+(-4)^2) = 5 := by
    rw [show (3^2+(-4)^2 : ℝ) = 5^2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact ⟨by norm_num, h, by norm_num⟩

/-!
Exercise 51.2. Bound the squared sum norm of (x,y) between one and two times its squared
Euclidean norm.

Hint. For the upper bound use the square of the difference of the magnitudes.

Solution. The lower gap is 2|x||y|. The upper gap is (|x|−|y|)². Both are nonnegative, with
equality on a coordinate axis and on the equal-magnitude diagonals respectively.
-/

theorem compareSumLength (x y : ℝ) :
    x^2+y^2 ≤ (|x|+|y|)^2 ∧ (|x|+|y|)^2 ≤ 2*(x^2+y^2) := by
  constructor
  · nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  · nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x|-|y|)]

/-!
Exercise 51.3. Find the dual norm of (x,y) ↦ 2x−3y when the input uses the sum norm.

Hint. Concentrate the entire unit budget in one coordinate.

Solution. We have |2x−3y| ≤ 2|x|+3|y| ≤ 3(|x|+|y|). The vector (0,−1) attains 3, so the
sharp bound is 3.
-/

theorem dualToSum (x y : ℝ) :
    |2*x-3*y| ≤ 3*(|x|+|y|) ∧ |2*(0 : ℝ)-3*(-1)| = 3 := by
  refine ⟨?_, by norm_num⟩
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self y,
    neg_le_abs y, abs_nonneg x]

/-!
Exercise 51.4. Measure the same functional on the maximum-norm unit ball.

Hint. The coordinates can now attain their extreme values independently.

Solution. Use |x|≤1 and |y|≤1 separately to get |2x−3y|≤5. Take (1,−1) for equality.
-/

theorem dualToMaximum (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |2*x-3*y| ≤ 5 ∧ |2*(1 : ℝ)-3*(-1)| = 5 := by
  rw [abs_le] at hx hy
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩

/-!
Scope. The operator norm controls composition of bounded linear maps on a real inner product
space.
-/

/-!
## 52. Positive cones and order

[Read chapter 52](books/LinearAlgebra.pdf#page=256)

Prerequisites. 38 · Quadratic forms and positivity • 44 · Bilinear forms, congruence and
polarization.

A real symmetric matrix D is positive semidefinite if xᵀDx ≥ 0 for every x, and positive
definite if the inequality is strict for every nonzero x. Positive semidefinite matrices
form a cone, closed under sums and nonnegative scaling. The Loewner order A ⪯ B means that
B−A lies in this cone. Compression tests only vectors of the form Cx.

A congruence by a tall matrix with independent columns tests the original quadratic form
only on the span of those columns. On that span no nonzero input is lost. For full
equivalence one needs every original direction to be represented. For an invertible square C
this follows by substituting x=C⁻¹y.

Example 52.1. For A = I and B = diag(3,2), the difference B−A is diag(2,1). The compression
by the column (1,−1)ᵀ is the scalar 2·1²+1·(−1)² = 3.
-/

theorem case52 :
    ((3-1)*1^2 + (2-1)*(-1)^2 : ℝ) = 3 := by norm_num

/-!
Theorem 52.1. For square real matrices A,B with B − A positive semidefinite, CᵀBC − CᵀAC is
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
### Problems
-/

/-!
Exercise 52.1. Let C have two identical columns (a,b). Show that CᵀIC cannot be positive
definite by testing (1,−1).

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
### Practice lab 12 · What does compression hide?

Consider A=diag(1,2) and B with rows (2,1) and (1,3). One test vector will reveal why their
difference is positive semidefinite but has a nonzero null vector.
-/

/-!
Example 52.2. The gap B−A has all entries equal to one. Its value at (x,y) is (x+y)², so A ⪯
B. At (1,−1) equality occurs.
-/

theorem loewnerPair (x y : ℝ) :
    0 ≤ (2*x^2+2*x*y+3*y^2)-(x^2+2*y^2) ∧
    (2+2*(-1)+3 : ℝ) = 1+2 := by
  exact ⟨by nlinarith [sq_nonneg (x+y)], by norm_num⟩

/-!
Exercise 52.2. Compress the gap to the line spanned by (1,1). Does the compressed form
become positive definite?

Hint. Substitute (t,t).

Solution. The gap is 4t². It is positive whenever t is nonzero, so the compressed form is
positive definite.
-/

theorem positiveCompression (t : ℝ) (ht : t ≠ 0) : 0 < (t+t)^2 := by
  nlinarith [sq_pos_of_ne_zero ht]

/-!
Exercise 52.3. Compress the same gap to the line spanned by (1,−1). What remains?

Hint. This line lies in the kernel of the difference.

Solution. The point (t,−t) has zero coordinate sum. Its compressed gap vanishes identically,
even though the uncompressed matrices differ.
-/

theorem nullCompression (t : ℝ) : (t + -t)^2 = 0 := by ring

/-!
Exercise 52.4. Can one infer positivity of a matrix from its compression to just the first
axis?

Hint. Try an indefinite diagonal matrix.

Solution. For diag(1,−1) the first axis gives t², always nonnegative. The omitted vector
(0,1) gives −1. A single compression can miss a negative direction.
-/

theorem hiddenNegativeDirection (t : ℝ) :
    0 ≤ t^2-0^2 ∧ ((0 : ℝ)^2-1^2) < 0 := by
  exact ⟨by simpa using sq_nonneg t, by norm_num⟩

/-!
Scope. Congruence preserves semidefinite order even for singular rectangular compression
maps.
-/

/-!
## 53. Rayleigh bounds and Gershgorin disks

[Read chapter 53](books/LinearAlgebra.pdf#page=258)

Prerequisites. 37 · The finite spectral theorem • 51 · Induced norms and duality.

The spectrum is the set of scalars λ for which A−λI is not invertible. For finite complex
matrices its largest modulus is the spectral radius. The Rayleigh quotient of x ≠ 0 is
⟨x,Ax⟩/‖x‖². On an eigenvector this gives the eigenvalue. For symmetric matrices an
orthonormal eigenbasis turns this quotient into a weighted average, with weights
proportional to squared coordinates.

For a real symmetric operator the numerical range is the set of values of its quadratic form
on the unit sphere. The weighted-average expression confines it between the extreme
eigenvalues, both attained on eigenvectors. Conversely a unit vector formed from the two
extreme orthogonal eigenvectors with coefficients √t and √(1−t) realizes the corresponding
mix. The row-sum workshop gives a different enclosure, applicable also to nonsymmetric
complex matrices.

The Courant–Fischer principle in Chapter 39 refines this observation to interior
eigenvalues. In decreasing order, λₖ is the maximum over k-dimensional subspaces of the
minimum Rayleigh quotient on each unit sphere. Every such subspace meets the span of
eigenvectors numbered k through n nontrivially, bounding the minimum above by λₖ. Taking the
first k eigenvectors gives equality.

Example 53.1. For diag(−4,2) the first coordinate vector has eigenvalue −4. The squared
length 16x²+4y² never exceeds 16(x²+y²), with equality at (1,0). Thus the Euclidean operator
norm is exactly 4. See Figure 53.
-/

theorem case53 (x y : ℝ) :
    (-4*x)^2 + (2*y)^2 ≤ 16*(x^2+y^2) ∧
    ((-4*1)^2+(2*0)^2 : ℝ) = 16 := by
  exact ⟨by nlinarith [sq_nonneg y], by norm_num⟩

/-!
Theorem 53.1. If x is a unit vector in a real inner product space and a bounded linear
operator A satisfies Ax = λx, then |λ| ≤ ‖A‖.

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
### Problems
-/

/-!
Exercise 53.1. Find the only possible eigenvalue of (x,y) ↦ (5y,0). What does the image of
the second unit vector tell you?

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
### Practice lab 13 · Localize before solving

Use the symmetric matrix with rows (3,1) and (1,3). Study its Rayleigh quotient on unit
vectors before you compute the eigenvectors.
-/

/-!
Example 53.2. The row centers are 3 and the radii are 1. The real section of either disk is
the interval from 2 to 4.
-/

theorem rowDiskSection (x : ℝ) : |x-3| ≤ 1 ↔ 2 ≤ x ∧ x ≤ 4 := by
  rw [abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 53.2. Expand the unit Rayleigh quotient and bound it using two squares.

Hint. Write the gaps from the endpoints as squares of x+y and x−y.

Solution. The quotient is 3+2xy. Subtracting 2 gives (x+y)². Subtracting the quotient from 4
gives (x−y)². Hence it lies in the row interval.
-/

theorem rayleighRowBounds (x y : ℝ) (h : x^2+y^2=1) :
    2 ≤ 3*x^2+2*x*y+3*y^2 ∧ 3*x^2+2*x*y+3*y^2 ≤ 4 := by
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]

/-!
Exercise 53.3. Identify the directions giving the upper endpoint.

Hint. When is the upper gap zero?

Solution. The upper gap is (x−y)², so equality holds precisely when x=y. On this line the
matrix sends each vector to four times itself.
-/

theorem rayleighTopLine (x y : ℝ) (h : x^2+y^2=1) :
    3*x^2+2*x*y+3*y^2 = 4 ↔ x = y := by
  constructor
  · intro k
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : (x-y)^2 = 0))
  · rintro rfl
    nlinarith

/-!
Exercise 53.4. Prove directly that the two endpoints exhaust the roots of the characteristic
polynomial.

Hint. Use the difference of squares.

Solution. The determinant of λI−A is (λ−3)²−1=(λ−2)(λ−4). Each factor supplies one root and
their product has no other roots.
-/

theorem rowDiskEndpoints (z : ℂ) :
    (z-3)^2-1 = 0 ↔ z = 2 ∨ z = 4 := by
  rw [show (z-3)^2-1 = (z-2)*(z-4) by ring, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-!
### Workshop 72 · Locating eigenvalues by row sums

Computing an exact eigenvalue can be difficult. Can we enclose every eigenvalue in regions
found by scanning the entries, even if the matrix fails to diagonalize?

Definition. The ith Gershgorin disk of a complex matrix has center Aᵢᵢ and radius rᵢ equal
to the sum of absolute values of its off-diagonal row entries. Strict row diagonal dominance
means rᵢ < |Aᵢᵢ| for all i.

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
Lemma 53.1. If a complex coordinate u is nonzero and |(z−c)u| ≤ r|u|, then |z−c| ≤ r.

Proof. Multiplicativity of the absolute value rewrites the left side as |z−c||u|. The common
positive factor |u| can be divided out without reversing the inequality.
-/

theorem gershCancel (z c u : ℂ) (r : ℝ) (hu : u ≠ 0)
    (h : ‖(z-c)*u‖ ≤ r*‖u‖) : ‖z-c‖ ≤ r := by
  rw [norm_mul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)

/-!
Theorem 53.2. Every eigenvalue of a finite square complex matrix belongs to one of its
closed Gershgorin disks.

Proof. Take a nonzero eigenvector and choose a largest coordinate in absolute value. In that
row move the diagonal term across the equation. The triangle inequality bounds |(λ−Aᵢᵢ)vᵢ|
by rᵢ|vᵢ|. Apply Lemma 53.1 to obtain the desired disk.

Select i so |vᵢ| is maximal. This number is positive since v is nonzero. After moving the
diagonal term to the left in row i, each term on the right is bounded by |Aᵢⱼ| times the
same number |vᵢ|.
-/

theorem gershDisks (A : Matrix n n ℂ) (z : ℂ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) z) :
    ∃ i, z ∈ Metric.closedBall (A i i)
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  exact eigenvalue_mem_ball h

/-!
Example 53.3. For a real candidate x satisfying |x−2| ≤ 1 or |x−8| ≤ 2, compute the two
possible closed intervals.

Calculation. The first inequality is equivalent to −1 ≤ x−2 ≤ 1. Adding 2 gives the interval
\[1,3\]. Adding 8 to the bounds in the second inequality gives \[6,10\].
-/

theorem gershRealIntervals (x : ℝ) : (|x-2| ≤ 1 ∨ |x-8| ≤ 2) ↔
    (1 ≤ x ∧ x ≤ 3) ∨ (6 ≤ x ∧ x ≤ 10) := by
  rw [abs_le, abs_le]
  apply or_congr <;> constructor <;> rintro ⟨h,k⟩ <;>
    constructor <;> linarith

/-!
Exercise 53.5. Prove that a strictly row diagonally dominant complex matrix has nonzero
determinant.

Hint. For strict row dominance rule out zero from every disk.

Solution. Strict dominance places zero outside every disk. Hence zero cannot be an
eigenvalue. A singular square matrix would have a nonzero kernel vector and therefore
eigenvalue zero. The determinant criterion for singularity now gives the claim.
-/

theorem gershRowInvertible (A : Matrix n n ℂ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) :
    A.det ≠ 0 := by
  exact det_ne_zero_of_sum_row_lt_diag h

/-!
Exercise 53.6. Prove that strict column diagonal dominance also forces the determinant of a
complex matrix to be nonzero.

Hint. For column dominance apply the row criterion to the transpose.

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
Scope. The norm bound applies to each real eigenvalue witnessed by a unit vector.
-/

/-!
## 54. Majorization in two coordinates

[Read chapter 54](books/LinearAlgebra.pdf#page=262)

Prerequisites. 52 · Positive cones and order • 53 · Rayleigh bounds and Gershgorin disks.

Sort two vectors in decreasing order. The first majorizes the second when every initial sum
is at least as large and the total sums agree. A two-coordinate mix has a matrix with
nonnegative entries and all row and column sums one. Its outputs lie between the original
extremes. The algebraic formula also makes sense beyond the mixing interval, where those
weights may have opposite signs.

A doubly stochastic matrix is nonnegative, with each row sum and column sum equal to one. In
size two its first entry t forces the other entries to be 1−t,1−t,t. For a real diagonal
matrix diag(a,b), change basis by an orthogonal matrix whose first column is (√t,√(1−t)).
The new diagonal entries are exactly the two complementary mixtures. Thus in dimension two
the possible diagonals are precisely the pairs majorized by (a,b), the two-coordinate
Schur–Horn statement.

Example 54.1. Equal mixing of 5 and 1 gives 3 and 3. The sum remains 6, while the sum of
squares drops from 26 to 18.
-/

theorem case54 :
    ((5+1)/2 : ℝ) = 3 ∧ (3+3 : ℝ) = 5+1 ∧
    (5^2+1^2 : ℝ) = 26 ∧ (3^2+3^2 : ℝ) = 18 ∧ (18 : ℝ) < 26 := by
  norm_num

/-!
Theorem 54.1. For reals a,b and 0 ≤ t ≤ 1 put u = ta + (1−t)b and v = (1−t)a + tb. Then u² +
v² ≤ a² + b².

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
### Problems
-/

/-!
Exercise 54.1. For distinct real numbers a,b, when does the sum of squares stay constant
under the complementary mixing weights t and 1−t?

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
### Practice lab 14 · Mix with a doubly stochastic matrix

Take an initial vector (8,2). Examine which outputs can be obtained by an averaging with
nonnegative weights of the coordinates. Here a swap counts as a permissible mixing
operation.
-/

/-!
Example 54.2. With weight 3/4 the outputs are 13/2 and 7/2. Their sum stays 10, and the
larger entry has dropped from 8 to 13/2.
-/

theorem stochasticMix :
    (3/4*8+1/4*2 : ℝ) = 13/2 ∧
    (1/4*8+3/4*2 : ℝ) = 7/2 ∧ (13/2+7/2 : ℝ) = 10 := by norm_num

/-!
Exercise 54.2. Recover a two-by-two doubly stochastic matrix from the top left entry t.

Hint. Use the first row and first column, then the second row.

Solution. The first row sum forces the top right entry 1−t. The first column fixes the lower
left entry at 1−t. The second row sum then sets the remaining entry to t.
-/

theorem stochasticShape (t b c d : ℝ)
    (r : t+b = 1) (s : c+d = 1) (u : t+c = 1) :
    b = 1-t ∧ c = 1-t ∧ d = t := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-!
Exercise 54.3. Prove that the output (u,v) is majorized by (8,2) for every admissible t.

Hint. For two coordinates, bound each entry above by 8 and check the total.

Solution. Both 2+6t and 8−6t are at most 8, since 0≤t≤1. Their sum is 10, so the largest
output does not exceed the largest input.
-/

theorem twoEntryMajorization (t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) :
    2+6*t ≤ 8 ∧ 8-6*t ≤ 8 ∧ (2+6*t)+(8-6*t)=10 := by
  exact ⟨by linarith, by linarith, by ring⟩

/-!
Exercise 54.4. Recover a mixing weight for any pair u,v with u+v=10 and each entry at most
8.

Hint. Use the second bound to show u≥2.

Solution. Take t=(u−2)/6. Both bounds ensure 0≤t≤1. The first component is now u, and
conservation of the total gives the second.
-/

theorem realizeMajorizedPair (u v : ℝ) (hu : u ≤ 8) (hv : v ≤ 8)
    (hs : u+v = 10) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 2+6*t=u ∧ 8-6*t=v := by
  refine ⟨(u-2)/6, ?_, ?_, ?_, ?_⟩ <;> linarith

/-!
Scope. Two real coordinates mix with complementary nonnegative weights. Their squared sum
can decrease.
-/

/-!
## 55. Residuals and eigenvalue sensitivity

[Read chapter 55](books/LinearAlgebra.pdf#page=264)

Prerequisites. 51 · Induced norms and duality • 53 · Rayleigh bounds and Gershgorin disks.

For an approximate eigenpair (λ,x) the residual is Bx−λx. Rescaling x rescales this
quantity, so fix ‖x‖=1 when comparing pairs. An operator perturbation E changes the action
on x by Ex. A small residual certifies a small defect in the equation. When two eigenvalues
nearly coincide, many directions can have small defects.

For a symmetric A and unit x, expand x in orthonormal eigenvectors with coefficients cᵢ.
Then the squared residual at λ is the sum of cᵢ²(λᵢ−λ)². Since the weights total one, some
eigenvalue lies within the residual norm of λ. This argument depends on orthonormal
eigenvectors. A defective matrix has too few independent eigenvectors for the argument.

Two perturbation estimates. For real symmetric matrices A and E, Weyl’s bound gives
|λₖ(A+E)−λₖ(A)|≤‖E‖₂ for eigenvalues in the same decreasing order. Indeed every unit
Rayleigh quotient changes by at most ‖E‖₂ by Cauchy–Schwarz. The minimum on any subspace and
then the maximum in Courant–Fischer preserve both inequalities.

For a complex diagonalization A=VDV⁻¹, the Bauer–Fike bound places each eigenvalue μ of A+E
within ‖V‖₂‖V⁻¹‖₂‖E‖₂ of some diagonal entry of D. Write its eigenvector as Vy. Then
(μI−D)y=V⁻¹EVy. The left side has length at least the nearest diagonal distance times ‖y‖,
while the right side is bounded by the stated product times ‖y‖. Cancel ‖y‖>0. The cost of a
poorly conditioned eigenbasis is now explicit.

Example 55.1. Add 0.02 to the bottom-left entry of diag(1,3). At e₁ with eigenvalue estimate
one, the residual is (0,0.02). The perturbation sends (x,y) to (0,0.02x), so its norm bound
0.02 is attained at that same e₁.
-/

theorem case55 (x y : ℝ) :
    (0.02*x)^2 ≤ 0.02^2*(x^2+y^2) ∧
    ((1-1)^2+(0.02*1)^2 : ℝ) = 0.02^2 := by
  exact ⟨by nlinarith [sq_nonneg y], by norm_num⟩

/-!
Theorem 55.1. Suppose Ax = λx with ‖x‖ = 1 for bounded linear operators A,B on a real inner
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
### Problems
-/

/-!
Exercise 55.1. For the unit diagonal vector (x,x) with x² = 1/2 and B = diag(1,1+ε), compute
the squared residual at 1 and the squared distance to the horizontal axis.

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
### Practice lab 15 · Perturb a defective eigenvalue

Let J have rows (0,1),(0,0). Change just its lower left entry from zero to δ. A quantity of
order δ in the data can move the eigenvalues on the much larger scale √δ.
-/

/-!
Example 55.2. The defect of J is visible in the eigenvalue-zero equation. J(x,y)=(y,0)
vanishes exactly on the first coordinate line.
-/

theorem jordanKernel (y : ℝ) :
    ((y,0) : ℝ × ℝ) = 0 ↔ y=0 := by simp [Prod.ext_iff]

/-!
Exercise 55.2. For the perturbed matrix show that (1,λ) is an eigenvector at λ precisely
when λ²=δ.

Hint. The first component of the eigenvalue equation is automatic.

Solution. Multiplication gives (λ,δ), whereas rescaling gives (λ,λ²). Equality is equivalent
to the claimed relation. The first entry of the proposed vector guarantees it is nonzero.
-/

theorem sensitiveEigenpair (z d : ℝ) :
    ((z,d) : ℝ × ℝ) = z • ((1,z) : ℝ × ℝ) ↔ z^2=d := by
  simp [Prod.ext_iff, pow_two, eq_comm]

/-!
Exercise 55.3. Take δ=10⁻⁶. Find all real roots and compare the positive shift with δ.

Hint. Factor the difference of squares.

Solution. The roots are ±1/1000. Their magnitude is one thousand times the size of the
changed entry.
-/

theorem sensitiveRoots (z : ℝ) :
    (z^2=1/1000000 ↔ z=1/1000 ∨ z= -1/1000) ∧
    ((1 : ℝ)/1000)/(1/1000000)=1000 := by
  refine ⟨?_, by norm_num⟩
  rw [← sub_eq_zero, show z^2-1/1000000 =
    (z-1/1000)*(z- -1/1000) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-!
Exercise 55.4. For the unperturbed J and trial vector (1,λ), compare the absolute residual
with the distance to the only eigenvalue. Use 0<λ<1.

Hint. The first residual entry vanishes.

Solution. The residual is (0,−λ²), of length λ². This is smaller than λ, the distance to
zero. Normalizing the vector can only make the residual smaller still.
-/

theorem jordanDefectGap (z : ℝ) (hz : 0 < z) (hu : z < 1) :
    z-z*1=0 ∧ 0-z*z = -(z^2) ∧ z^2 < z := by
  exact ⟨by ring, by ring, by nlinarith⟩

/-!
Scope. A unit eigenvector of the original operator gives a residual bound for the perturbed
operator.
-/

/-!
## 56. Resolvents and pseudospectral tests

[Read chapter 56](books/LinearAlgebra.pdf#page=266)

Prerequisites. 8 · One-sided inverses • 55 · Residuals and eigenvalue sensitivity.

For complex z with zI−T invertible, its inverse R(z) is the resolvent. The ε-pseudospectrum
consists of the spectrum together with points where ‖R(z)‖ exceeds 1/ε, for ε positive. A
triangular shear can amplify the inverse even far from its eigenvalues. In deriving inverse
identities, keep each inverse on the side where its defining cancellation is valid.

The resolvent set is the complement of the spectrum. For a real diagonal matrix with an
orthonormal eigenbasis and a real parameter z in that set, the inverse scales each
eigenvector by 1/(z−λᵢ). Thus its Euclidean norm is the reciprocal of the nearest spectral
distance, as one sees by testing the closest eigenvector. The shear in the practice lab
behaves differently.

To expand (I−zA)⁻¹ near zero take B=zA in the Neumann series below. The condition |z|‖A‖<1
suffices. For finite complex matrices the exact radius is 1/ρ(A), where ρ is spectral
radius, with infinite radius for ρ=0. Indeed if |z|ρ(A)<1, the powers of each Jordan block
have entries bounded by sums of a polynomial in the exponent times a decaying geometric
sequence, or eventually vanish for a zero eigenvalue. This follows by binomial expansion
since the strictly upper part is nilpotent. A fixed change of basis preserves convergence.
If |z|ρ(A)≥1, apply the terms to a maximal-modulus eigenvector. The results fail to tend to
zero.

Example 56.1. For scalar operators A = 2 and B = 5, use R = 1/2 and S = 1/5. Their
difference is 3/10, the same result as multiplying the gap 5−2 by both inverses. See Figure
56.
-/

theorem case56 :
    (1/2 : ℝ)-1/5 = 3/10 ∧ (1/2 : ℝ)*(5-2)*(1/5) = 3/10 := by
  norm_num

/-!
Theorem 56.1. For square matrices over K, if RA = I and BS = I then R − S = R(B−A)S.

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
Theorem 56.2. Neumann series. In a complete normed ring with identity, if ‖B‖<1 then the
series of Bᵏ starting at k=0 converges to a two-sided inverse of I−B.

Proof. For k positive the terms have norm at most ‖B‖ᵏ, so the scalar geometric series
controls all tails. Multiplying the partial sum through degree m on either side by I−B gives
I−Bᵐ⁺¹. Continuity of multiplication and decay of the last power prove both inverse
identities.
-/

theorem neumannSeries {R : Type} [NormedRing R] [CompleteSpace R]
    (B : R) (h : ‖B‖ < 1) :
    Summable (fun k : ℕ => B ^ k) ∧
    (1-B) * (∑' k : ℕ, B^k) = 1 ∧
    (∑' k : ℕ, B^k) * (1-B) = 1 :=
  ⟨summable_geometric_of_norm_lt_one h, mul_neg_geom_series B h,
    geom_series_mul_neg B h⟩

/-!
### Problems
-/

/-!
Exercise 56.1. For real square matrices set R = (zI−T)⁻¹ and S = (wI−T)⁻¹ wherever defined.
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
### Practice lab 16 · A resolvent with a double pole

Let N be the matrix with a single 1 in the top right position. For a nonzero real z, solve
(zI−N)(u,v)=(a,b). The second variable is determined first. Set the tolerance to 1/100.
-/

/-!
Example 56.2. At z=1/5 the unit input (0,1) yields (25,5). Its length already exceeds 1/|z|.
-/

theorem resolventAmplification :
    (1/5*25-5 : ℝ)=0 ∧ (1/5*5 : ℝ)=1 ∧
    (25^2+5^2 : ℝ) > 5^2 := by norm_num

/-!
Exercise 56.2. Compute the solution of the triangular system for arbitrary a and b.

Hint. Solve zv=b before isolating u.

Solution. We obtain v=b/z and u=a/z+b/z². Substitution cancels the extra b/z from the first
row. The nonzero diagonal makes both divisions unique.
-/

theorem triangularResolvent (a b z : ℝ) (hz : z ≠ 0) :
    z*(a/z+b/z^2)-b/z = a ∧ z*(b/z) = b := by
  constructor
  · field_simp
    ring
  · field_simp

/-!
Exercise 56.3. Certify membership of z=1/20 in the 1/100-pseudospectrum using the second
coordinate vector.

Hint. A single unit input suffices for a lower bound.

Solution. The output is (400,20), of squared length greater than 100². Hence the inverse
norm exceeds the threshold, although z is five times the tolerance away from zero.
-/

theorem pseudospectralWitness :
    (1/20*400-20 : ℝ)=0 ∧ (1/20*20 : ℝ)=1 ∧
    (400^2+20^2 : ℝ)>100^2 := by norm_num

/-!
Exercise 56.4. Show that the Neumann expansion of (I−X)⁻¹ terminates after I+X whenever
X²=0.

Hint. Check both product orders.

Solution. Both products reduce to I−X²=I. All powers above degree one vanish, so the finite
inverse needs no convergence estimate. Apply this to X=N/z.
-/

theorem nilpotentNeumann {R : Type} [Ring R] (X : R) (h : X^2 = 0) :
    (1-X)*(1+X)=1 ∧ (1+X)*(1-X)=1 := by
  constructor
  · rw [show (1-X)*(1+X) = 1-X^2 by noncomm_ring, h, sub_zero]
  · rw [show (1+X)*(1-X) = 1-X^2 by noncomm_ring, h, sub_zero]

/-!
Scope. The two specified inverse equations suffice for the difference identity, without
spectral estimates.
-/

/-!
## 57. Operator polynomials and a terminating exponential

[Read chapter 57](books/LinearAlgebra.pdf#page=269)

Prerequisites. 43 · Cyclic vectors and companion matrices • 56 · Resolvents and
pseudospectral tests.

Write p(T) as a finite sum of scalar multiples of powers, with T⁰=I. To evaluate
efficiently, start with the leading coefficient times I and repeatedly multiply by T and add
the next coefficient times I. This is Horner evaluation. It needs no convergence assumption.
Infinite series would also require control of the tails.

The exponential of tA is the sum of (tA)ᵏ/k! starting at k=0. When A²=0 only the first two
terms survive, giving I+tA. Likewise the series for log(I+tA) reduces to tA. These
identities are finite because of nilpotence. They do not require a choice of logarithm for
arbitrary invertible matrices.

Example 57.1. Two polynomial expressions in T, namely I+T and T²−I, give T³+T²−T−I in either
order. To see the cancellation, distribute and group equal powers of T.
-/

theorem case57 {R : Type} [Ring R] (T : R) :
    (1+T)*(T^2-1) = T^3+T^2-T-1 ∧
    (T^2-1)*(1+T) = T^3+T^2-T-1 := by
  constructor <;> noncomm_ring

/-!
Theorem 57.1. Any two polynomial functions of the same endomorphism T over K commute.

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
Theorem 57.2. In a complete real normed algebra with identity, the exponential series for A
converges for every A.

Proof. The terms from index one onward have norms bounded by ‖A‖ᵏ/k!. The ratio of
successive majorants is ‖A‖/(k+1) for nonzero A, eventually at most one half. This bounds
the tails by a convergent geometric series. For A=0 the series terminates. Completeness
gives convergence in the algebra.
-/

theorem operatorExponentialSeries {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (A : R) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (A^k)) :=
  NormedSpace.expSeries_summable' (𝕂 := ℝ) A

/-!
### Problems
-/

/-!
Exercise 57.1. Show that diag(1,0) cannot be a real polynomial in the two-dimensional
identity matrix, even though it commutes with that identity.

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
### Practice lab 17 · The exponential of a nilpotent matrix

Use N with rows (0,1),(0,0). Derive the map E(t)=exp(tN) and determine how successive time
steps combine.
-/

/-!
Example 57.2. N sends (x,y) to (y,0), so the second application always gives zero. The first
power is nonzero, witnessed by the second basis vector.
-/

theorem shearNilpotent :
    let N := !![(0 : ℝ),1;0,0]
    N*N = !![0,0;0,0] ∧ N 0 1 ≠ 0 := by
  dsimp
  rw [Matrix.mul_fin_two]
  norm_num

/-!
Exercise 57.2. Prove that the terms of degree k≥2 all vanish for this exponential.

Hint. Factor the power as a product with N².

Solution. Writing k=m+2 gives Nᵏ=NᵐN²=0. Multiplication by any coefficient, including tᵏ/k!,
keeps it zero. Thus E(t)=I+tN.
-/

theorem vanishingExponentialTail {R : Type} [Ring R] (N : R) (h : N^2=0)
    (m : ℕ) : N^(m+2) = 0 := by
  rw [pow_add, h, mul_zero]

/-!
Exercise 57.3. Compute E(s)E(t) in coordinates and identify the resulting time parameter.

Hint. Each step adds a multiple of the unchanged second coordinate.

Solution. E(t) is the shear with top row (1,t). Multiplying the shears leaves both diagonal
entries equal to one and gives top right entry s+t. The result is E(s+t).
-/

theorem shearTimeSteps (s t : ℝ) :
    !![(1 : ℝ),s;0,1] * !![1,t;0,1] = !![1,s+t;0,1] := by
  rw [Matrix.mul_fin_two]
  simp [add_comm]

/-!
Exercise 57.4. Find all fixed vectors of E(t) when t is nonzero.

Hint. Subtract the first coordinates before cancelling t.

Solution. The condition is x+ty=x, so ty=0. Since t≠0, we obtain y=0. Every vector on the
first axis is indeed fixed.
-/

theorem shearFixedLine (x y t : ℝ) (ht : t ≠ 0) :
    (x+t*y,y) = (x,y) ↔ y=0 := by
  simp [ht]

/-!
Scope. Polynomial functions of one endomorphism commute, even in a noncommutative
endomorphism algebra.
-/

/-!
## 58. Hilbert spaces, adjoints and representation

[Read chapter 58](books/LinearAlgebra.pdf#page=271)

Prerequisites. 33 · Projection and best approximation • 36 · Adjoints and unitary maps • 51
· Induced norms and duality.

A metric assigns a nonnegative distance to every pair of points. It is symmetric, vanishes
precisely on equal points and obeys the triangle inequality. Continuity at x means that for
every ε>0 there is a δ>0 such that d(x,y)<δ forces d(f(x),f(y))<ε. A norm gives the metric
d(x,y)=‖x−y‖. The space ℓ² consists of scalar sequences with finite sum of squared absolute
values.

A sequence is Cauchy when distances between sufficiently late terms become arbitrarily
small. A Hilbert space is an inner product space where each Cauchy sequence converges in the
space. The adjoint satisfies ⟨T∗x,y⟩=⟨x,Ty⟩ over the reals. In orthonormal coordinates it is
the transpose. The notation T∗T denotes composition.

In a real Hilbert space, a Hilbert basis is an orthonormal family whose finite linear
combinations are dense. For a countable family the partial sums with coefficients ⟨eᵢ,x⟩ are
orthogonal projections. They converge to x since they are at least as accurate as any finite
approximation using those coordinates. In ℓ² the norm squared is the sum of the squares of
all coordinates. Truncation leaves a tail whose squared norm tends to zero, so the
coordinate vectors are a Hilbert basis.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 58.1. If T(x,y) = (2x,3y), then T∗T = diag(4,9). The inner product of T∗Tv with v is
4x²+9y², exactly the squared length of Tv. At v = (1,1) the two values are 13.
-/

theorem case58 (x y : ℝ) :
    (4*x)*x+(9*y)*y = (2*x)^2+(3*y)^2 ∧
    ((2*1)^2+(3*1)^2 : ℝ) = 13 := by
  exact ⟨by ring, by norm_num⟩

/-!
Theorem 58.1. For every bounded linear operator T on a real Hilbert space, the inner product
of T∗Tx with x equals ‖Tx‖².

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
### Problems
-/

/-!
Exercise 58.1. Prove that T∗T and T have the same kernel.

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
### Practice lab 18 · Coordinate measurements in ℓ²

An infinite sequence can define a measurement through its inner product. First determine
when the sequence belongs to the space, then identify the direction that gives the largest
reading. All coordinates here start at n=0.
-/

/-!
Example 58.2. The sequence xₙ=(1/2)ⁿ has squared norm 4/3. Its squared coordinates form a
geometric series with ratio 1/4.
-/

theorem geometricSequenceEnergy :
    HasSum (fun n : ℕ => (((1 : ℝ)/2)^n)^2) (4/3) := by
  have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/4 by norm_num)
    (show (1 : ℝ)/4 < 1 by norm_num)
  convert h using 1
  · funext n
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · norm_num

/-!
Exercise 58.2. Let u,v be orthogonal unit vectors. What does the measurement represented by
3u−4v read on each of them?

Hint. Expand the inner product in the first slot.

Solution. The mixed products vanish and both self-products equal one. The readings are 3 and
−4. In ℓ² take u and v to be the first two coordinate vectors.
-/

theorem twoCoordinateReading {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (h : ⟪u,v⟫=0) :
    ⟪(3 : ℝ) • u - (4 : ℝ) • v,u⟫ = 3 ∧
    ⟪(3 : ℝ) • u - (4 : ℝ) • v,v⟫ = -4 := by
  have k : ⟪v,u⟫ = 0 := by rw [real_inner_comm, h]
  norm_num [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu,hv,h,k]

/-!
Exercise 58.3. For a nonzero representing vector w, find a unit input attaining the bound
‖w‖ for x ↦ ⟨w,x⟩.

Hint. Normalize w itself.

Solution. By Cauchy–Schwarz no unit vector can give a larger magnitude. The choice x=w/‖w‖
has norm one and gives ‖w‖²/‖w‖=‖w‖.
-/

theorem attainHilbertNorm {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) (hw : w ≠ 0) :
    ∃ x : E, ‖x‖ = 1 ∧ ⟪w,x⟫ = ‖w‖ := by
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul]

/-!
Exercise 58.4. Prove the real Riesz representation theorem for a continuous linear
functional f on a Hilbert space.

Hint. For f nonzero project an input with value one onto the kernel.

Solution. If f=0 take w=0. Otherwise scale a vector to f(x)=1. The kernel is closed by
continuity. Subtract the orthogonal projection of x onto it to obtain u with f(u)=1. For
every y, the vector y−f(y)u lies in the kernel, so ⟨u,y⟩=f(y)‖u‖². Set w=u/‖u‖². Two
representatives differ by a vector orthogonal to itself and hence agree.
-/

theorem hilbertRepresentative {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E →L[ℝ] ℝ) :
    ∃! w : E, ∀ y, ⟪w,y⟫ = f y := by
  let T := InnerProductSpace.toDual ℝ E
  obtain ⟨w, hw⟩ := T.surjective f
  refine ⟨w, fun y => ?_, fun v hv => ?_⟩
  · change T w y = f y
    rw [hw]
  · apply T.injective
    rw [hw]
    ext y
    exact hv y

/-!
Scope. Completeness provides the bounded adjoint on the real Hilbert space.
-/

/-!
## 59. Compactness and the unit ball

[Read chapter 59](books/LinearAlgebra.pdf#page=273)

Prerequisites. 58 · Hilbert spaces, adjoints and representation.

In a metric space a set is compact exactly when every sequence in it has a subsequence
converging to a point of the set. Relative compactness asks that its closure be compact. An
operator is compact if the unit ball has relatively compact image. In a finite-dimensional
real inner product space the closed unit ball is compact by the closed and bounded
criterion. In larger spaces one must check this step separately.

A compact operator sends bounded sequences to sequences with convergent subsequences, as one
sees by first scaling into the closed unit ball. An operator with finite-dimensional range
is compact when bounded, since the closure of the bounded image is compact in that range.
The identity behaves differently when infinitely many orthogonal unit directions are
available.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 59.1. The projection (x,y) ↦ (x,0) sends the Euclidean closed unit disk onto a
closed line segment. Indeed x²+y² ≤ 1 implies |x| ≤ 1, and each eligible x occurs by setting
y = 0.
-/

theorem case59 (x : ℝ) : (∃ y : ℝ, x^2+y^2 ≤ 1) ↔ |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · rintro ⟨y,h⟩
    constructor <;> nlinarith [sq_nonneg y]
  · rintro ⟨h,k⟩
    exact ⟨0, by nlinarith⟩

/-!
Theorem 59.1. A linear endomorphism of a finite-dimensional real inner product space sends
the closed unit ball to a compact set.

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
### Problems
-/

/-!
Exercise 59.1. Distinct unit coordinate vectors in the real square-summable sequence space
have distance √2. Show that no subsequence is Cauchy.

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
### Practice lab 19 · Separated directions in infinite dimension

Take an orthonormal sequence e₀,e₁,…, such as the coordinate vectors of ℓ². We will use the
no-Cauchy-subsequence argument from the preceding problem to decide compactness of the
closed unit ball.
-/

/-!
Example 59.2. Every eₙ lies in this ball. Its distance from zero is exactly one, so it lies
on the boundary.
-/

theorem basisInClosedBall {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : ℕ → E) (h : Orthonormal ℝ e) (n : ℕ) :
    e n ∈ Metric.closedBall (0 : E) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, h.norm_eq_one]

/-!
Exercise 59.2. Compute the distance between two different members of the sequence.

Hint. Expand the squared distance with the real inner product.

Solution. The two squared norms contribute one each and the mixed term is zero. Taking the
nonnegative square root gives √2.
-/

theorem orthonormalSeparation {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : ℕ → E) (h : Orthonormal ℝ e)
    (i j : ℕ) (hne : i ≠ j) : dist (e i) (e j) = Real.sqrt 2 := by
  have hh : ‖e i-e j‖^2 = 2 := by
    rw [norm_sub_sq_real, h.norm_eq_one, h.norm_eq_one, h.inner_eq_zero hne]
    norm_num
  rw [dist_eq_norm, ← hh, Real.sqrt_sq (norm_nonneg _)]

/-!
Exercise 59.3. Use this sequence to disprove compactness of the closed unit ball.

Hint. Compactness would provide a convergent subsequence.

Solution. All members lie in the ball. Any convergent subsequence would be Cauchy, but two
distinct terms are always distance √2 apart. This contradicts the preceding separation test.
-/

theorem orthonormalBallObstruction {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : ℕ → E) (h : Orthonormal ℝ e) :
    ¬ IsCompact (Metric.closedBall (0 : E) 1) := by
  intro hc
  obtain ⟨a, _, f, hf, ha⟩ := hc.tendsto_subseq (basisInClosedBall e h)
  exact workshop59 e (orthonormalSeparation e h) f hf ha.cauchySeq

/-!
Exercise 59.4. Why does the identity in this example fail the compact-operator test?

Hint. Compute the closure of its image of the closed unit ball.

Solution. The image is the ball itself. Since it is closed, taking its closure changes
nothing, so relative compactness fails as well.
-/

theorem identityNotCompactOnSequence {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : ℕ → E) (h : Orthonormal ℝ e) :
    ¬ IsCompact (closure (id '' Metric.closedBall (0 : E) 1)) := by
  rw [Set.image_id, Metric.isClosed_closedBall.closure_eq]
  exact orthonormalBallObstruction e h

/-!
Scope. Continuity of a linear map on a finite-dimensional real space gives compactness of
the image of its closed unit ball. An orthonormal sequence rules out compactness in infinite
dimension.
-/

/-!
## 60. Trace and Hilbert–Schmidt energy

[Read chapter 60](books/LinearAlgebra.pdf#page=275)

Prerequisites. 24 · Trace and cyclic symmetry • 39 · Singular values and low rank • 59 ·
Compactness and the unit ball.

The Frobenius inner product sums entrywise products. Its squared norm adds squared column
lengths. This same sum is the trace of the Gram matrix. In an infinite orthonormal basis the
corresponding sum of squared image norms need not be finite. Finiteness is the
Hilbert–Schmidt condition. The finite calculation below involves no rearrangement of an
infinite series.

For a compact diagonal operator with nonnegative decreasing diagonal sₙ tending to zero,
these diagonal values are its singular values. The finite truncation error in operator norm
is the largest omitted entry. The trace-class condition asks that the sum of singular values
be finite. The Hilbert–Schmidt condition instead sums their squares. A summable nonnegative
sequence is eventually at most one, so the second condition follows from the first.

For 1≤p<∞, the Schatten class Sₚ consists of compact Hilbert-space operators whose singular
values have finite sum of pth powers. The pth root of this sum gives the Schatten norm. In
particular S₁ is trace class and S₂ is Hilbert–Schmidt. The diagonal sequence 1/n for n≥1
lies in S₂ but outside S₁, by comparison of the two series with the integrals of 1/x² and
1/x on the positive half-line starting at 1.

Example 60.1. For rows (1,2,0) and (−1,0,3), the squared column lengths are 2, 4 and 9.
Adding gives Gram trace 15.
-/

theorem case60 :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1,2,0;-1,0,3]
    (Aᵀ*A).trace = 15 := by
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-!
Theorem 60.1. For a finite real rectangular matrix A, tr(AᵀA) equals the sum of the squares
of all entries.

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
### Problems
-/

/-!
Exercise 60.1. For real Q with QᵀQ = I prove equality of the squared Frobenius norms of QA
and A.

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
### Practice lab 20 · Sum the singular values of a diagonal map

Use the diagonal map on ℓ² with weights sₙ=(1/2)ⁿ for n≥0. Compare trace, squared
Hilbert–Schmidt norm and the effect of replacing every weight by one.
-/

/-!
Example 60.2. Keeping the first three diagonal entries gives trace 1+1/2+1/4=7/4 but energy
1+1/4+1/16=21/16.
-/

theorem truncatedTraceEnergy :
    (1+1/2+1/4 : ℝ) = 7/4 ∧ (1+1/4+1/16 : ℝ) = 21/16 := by
  norm_num

/-!
Exercise 60.2. Determine whether the map is trace class and evaluate its trace.

Hint. The ratio of successive weights is 1/2.

Solution. The partial sums are 2(1−(1/2)ⁿ) for n terms. Their limit is 2. Positivity
identifies this sum with both the trace and the trace norm.
-/

theorem diagonalTraceSeries : HasSum (fun n : ℕ => ((1 : ℝ)/2)^n) 2 := by
  convert hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1 : ℝ)/2 < 1 by norm_num) using 1
  norm_num

/-!
Exercise 60.3. How much squared Hilbert–Schmidt energy is discarded after keeping three
weights?

Hint. The tail starts at index 3, with squared weight 1/64.

Solution. Its ratio is 1/4. The sum is (1/64)/(1−1/4)=1/48. Adding this to 21/16 recovers
4/3.
-/

theorem diagonalEnergyTail :
    HasSum (fun n : ℕ => ((1 : ℝ)/4)^(n+3)) (1/48) := by
  have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/4 by norm_num)
    (show (1 : ℝ)/4 < 1 by norm_num)
  convert h.mul_right (((1 : ℝ)/4)^3) using 1
  · funext n
    rw [pow_add]
  · norm_num

/-!
Exercise 60.4. Prove that the identity on ℓ² has infinite energy by ruling out every real
upper bound on the partial sums.

Hint. Consider the first n unit vectors.

Solution. Each contributes one to the squared norm sum. Given any proposed bound M choose an
integer n larger than M. The first n terms already sum to n.
-/

theorem identityEnergyUnbounded (M : ℝ) :
    ∃ n : ℕ, M < ∑ _i ∈ Finset.range n, (1 : ℝ) := by
  obtain ⟨n,h⟩ := exists_nat_gt M
  exact ⟨n, by simpa using h⟩

/-!
Scope. Both finite sums give the square of the real Frobenius norm.
-/

/-!
## 61. Conditioning and sensitivity

[Read chapter 61](books/LinearAlgebra.pdf#page=277)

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

With b=Ax≠0 and δb=Aδx, the full estimate is ‖δx‖/‖x‖ ≤ κ(A) ‖δb‖/‖b‖. Indeed ‖δx‖ ≤
‖A⁻¹‖‖δb‖. Multiply this by ‖b‖ ≤ ‖A‖‖x‖ and divide by the positive product ‖x‖‖b‖. If b=0
this measure of relative data error is undefined.

In the Euclidean norm the singular value decomposition in Chapter 39 gives κ₂(A)=σₘₐₓ/σₘᵢₙ
for an invertible matrix of positive size. Orthogonal factors preserve lengths. Thus the
largest stretch of A is the largest diagonal value in the decomposition, while the inverse
has reciprocal diagonal values and largest stretch 1/σₘᵢₙ. The corresponding singular
vectors attain both bounds.

Example 61.1. The map A = diag(1,0.01) takes a solution change (0,1) to a data change
(0,0.01). Its inverse is diag(1,100), whose squared output is at most 10,000 times the
squared input. The change along the second axis attains this bound.
-/

theorem case61 (x y : ℝ) :
    x^2+(100*y)^2 ≤ 10000*(x^2+y^2) ∧ (100*0.01 : ℝ) = 1 ∧
    ((100*0.01)^2 : ℝ) = 10000*0.01^2 := by
  exact ⟨by nlinarith [sq_nonneg x], by norm_num, by norm_num⟩

/-!
Theorem 61.1. Let A act linearly on a real inner product space with bounded linear left
inverse B. Then ‖x−y‖ ≤ ‖B‖ ‖Ax−Ay‖.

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
### Problems
-/

/-!
Exercise 61.1. Bound the squared lengths under diag(3,1/5) and its inverse. Deduce the
Euclidean condition number.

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
### Practice lab 21 · Reach a condition number of ten thousand

Use A=diag(1,1/10000) with Euclidean lengths. An error along one axis and an original input
along the other can attain the upper bound.
-/

/-!
Example 61.2. For x=(1,0) both x and b have norm one. A change of 1/10000 in the second
right-side entry changes the solution to (1,1).
-/

theorem tinyDataChange :
    ((1 : ℝ)*1, (1:ℝ)/10000*1) = (1,1/10000) ∧
    ((1,1) : ℝ × ℝ) - (1,0) = (0,1) := by
  norm_num [Prod.ext_iff]

/-!
Exercise 61.2. Bound the squared lengths under A and A⁻¹ and identify the sharp condition
number.

Hint. Test e₁ in the forward bound and e₂ in the inverse bound.

Solution. The forward squared length is x²+y²/10⁸, bounded by x²+y² with equality on e₁. The
inverse gives x²+10⁸y², at most 10⁸(x²+y²) with equality on e₂. Hence κ=1·10000.
-/

theorem sharpDiagonalCondition (x y : ℝ) :
    x^2+(y/10000)^2 ≤ x^2+y^2 ∧
    x^2+(10000*y)^2 ≤ 10000^2*(x^2+y^2) ∧
    ((1 : ℝ)^2+(0/10000)^2 = 1) ∧
    ((0 : ℝ)^2+(10000*1)^2 = 10000^2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg x]

/-!
Exercise 61.3. For the unit first-axis input, compare relative solution and data errors if
the second datum changes by 10⁻⁶.

Hint. The reference lengths are both one.

Solution. The relative data error is 10⁻⁶. The second component of the solution changes by
10⁴·10⁻⁶=1/100, so the amplification is exactly 10000.
-/

theorem diagonalRelativeChange :
    (10000*(1/1000000) : ℝ) = 1/100 ∧
    ((1/100)/(1/1000000) : ℝ) = 10000 := by norm_num

/-!
Exercise 61.4. Prove the general relative estimate above when B is a bounded left inverse of
A.

Hint. Use B(Aδx)=δx. Then multiply two nonnegative norm inequalities.

Solution. From Ax≠0 we get x≠0. After clearing both denominators, the desired bound is
‖δx‖‖Ax‖ ≤ ‖A‖‖B‖‖Aδx‖‖x‖. Apply the operator norm bound to B at Aδx and to A at x.
-/

theorem relativeLeftInverseBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (h : ∀ z, B (A z) = z)
    (x d : E) (hb : A x ≠ 0) :
    ‖d‖ / ‖x‖ ≤ ‖A‖*‖B‖ * (‖A d‖ / ‖A x‖) := by
  have hx : x ≠ 0 := fun e => hb (by rw [e, map_zero])
  have hd := B.le_opNorm (A d)
  rw [h] at hd
  rw [← mul_div_assoc, div_le_div_iff₀ (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hb)]
  calc
    _ ≤ (‖B‖*‖A d‖)*(‖A‖*‖x‖) :=
      mul_le_mul hd (A.le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-!
Scope. This is an absolute sensitivity bound assuming a bounded left inverse.
-/

/-!
## 62. Residuals and backward error

[Read chapter 62](books/LinearAlgebra.pdf#page=279)

Prerequisites. 61 · Conditioning and sensitivity.

A forward error compares a computed answer with the exact one. A backward error asks how
much the input must change to make the answer exact. With A fixed and only b adjustable, the
residual b−Ax is the negative of that adjustment. In rounded arithmetic the computed
residual can itself lose accuracy when two nearby numbers are subtracted.

For input b≠0 and fixed A the relative backward error is the smallest ‖d‖/‖b‖ such that
Ax=b+d. There is only one possible d, so the error is ‖b−Ax‖/‖b‖. A backward-stable
algorithm returns the exact answer for inputs perturbed by at most a modest multiple of the
rounding unit in the chosen error model. Conditioning then controls how much that nearby
problem can change the answer.

Example 62.1. In 3x = 1 use x = 0.33. The residual is 1−3·0.33 = 0.01. The right-hand side
must decrease by this amount, giving 0.99 for an exact match.
-/

theorem case62 :
    (1-3*0.33 : ℝ) = 0.01 ∧ (3*0.33 : ℝ) = 1-0.01 ∧
    (1-0.01 : ℝ) = 0.99 := by norm_num

/-!
Theorem 62.1. For a linear map A and candidate x, Ax = b + d iff d = −(b−Ax).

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
Theorem 62.2. Suppose a scalar linear system ax=b has a known solution x and we propose
y. If |a|≥m>0, the error |y−x| is at most |ay−b|/m.

Proof. Substitute b=ax and factor the residual as a(y−x). Its absolute value is |a| times
the forward error, hence at least m times that error. Divide by the positive lower bound.
If a is tiny, a small residual can coexist with a large error. The lower bound is the
information needed to tell the two apart.
-/

theorem scalarForwardError (a b m x y : ℝ) (hx : a*x=b)
    (hm : 0 < m) (ha : m ≤ |a|) : |y-x| ≤ |a*y-b|/m := by
  rw [le_div_iff₀ hm, ← hx, ← mul_sub, abs_mul, mul_comm |y-x|]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-!
### Problems
-/

/-!
Exercise 62.1. Can residual 0.001 accompany absolute error 1?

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
### Practice lab 22 · Subtract nearly equal inputs

Use the subtraction problem a−b for the exact decimals a=1.0004 and b=1.0000. Suppose the
machine stores each number rounded to the nearest thousandth and then subtracts the stored
numbers exactly. We separate input storage from the subtraction itself.
-/

/-!
Example 62.2. Both stored numbers are 1, giving computed difference zero. The exact
difference is 1/2500.
-/

theorem roundedSubtraction :
    (1.0004-1.0000 : ℝ)=1/2500 ∧ (1-1 : ℝ)=0 := by norm_num

/-!
Exercise 62.2. If only a can change, determine the unique perturbation giving the computed
answer.

Hint. Solve (a+d)−b=0.

Solution. The modified first input must equal the second. Hence d=b−a=−1/2500, smaller in
magnitude than half a storage step.
-/

theorem oneInputCorrection (d : ℝ) :
    (1.0004+d-1=0 ↔ d= -1/2500) ∧ |(-1 : ℝ)/2500| < 1/2000 := by
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

/-!
Exercise 62.3. Compare the relative error in the first input with the relative forward error
in the difference.

Hint. Divide the common absolute error by two different reference magnitudes.

Solution. The input error is (1/2500)/1.0004=1/2501. The output error is
(1/2500)/(1/2500)=1. Cancellation makes the relative output error much larger.
-/

theorem cancellationMagnification :
    ((1/2500)/1.0004 : ℝ)=1/2501 ∧ ((1/2500)/(1/2500) : ℝ)=1 := by norm_num

/-!
Exercise 62.4. Now perturb both inputs. Minimize the larger of the two absolute corrections
subject to zero difference.

Hint. Their corrections must differ by 1/2500. Split the gap evenly.

Solution. If each correction has magnitude at most M, their difference has magnitude at most
2M, giving M≥1/5000. The corrections −1/5000 and 1/5000 attain this lower bound.
-/

theorem bestPairedCorrection (M : ℝ) :
    (∃ d e : ℝ, |d| ≤ M ∧ |e| ≤ M ∧ 1.0004+d-(1+e)=0) ↔
      1/5000 ≤ M := by
  constructor
  · rintro ⟨d,e,hd,he,h⟩
    rw [abs_le] at hd he
    linarith
  · intro hm
    refine ⟨-1/5000,1/5000,?_,?_,by norm_num⟩ <;>
      rw [abs_le] <;> constructor <;> linarith

/-!
Scope. The perturbation affects only the right-hand side and is exactly the negative
residual.
-/

/-!
## 63. Householder reflections and Givens rotations

[Read chapter 63](books/LinearAlgebra.pdf#page=281)

Prerequisites. 9 · Triangular systems and LU • 33 · Projection and best approximation • 34 ·
Gram–Schmidt and QR.

A real orthogonal matrix Q satisfies QᵀQ=I and preserves squared lengths. For a unit normal
u, P=uuᵀ projects onto its line. The Householder reflector H=I−2P negates the normal
component and fixes the perpendicular complement. Idempotence of P ensures that a second
application of H undoes the first. The additional symmetry of P ensures length preservation.

For a column (a,b) with r=√(a²+b²)>0, a Givens rotation has rows (a/r,b/r) and (−b/r,a/r).
The rows are orthonormal, and multiplication sends the column to (r,0). Repeating such steps
below successive pivots yields an upper triangular R. The transpose of the product of
rotations is Q in A=QR. Each orthogonal step preserves the Euclidean size of an existing
error. New errors due to rounding require a separate analysis.

For an arbitrary nonzero normal u the formula is H=I−2uuᵀ/(uᵀu). To zero the entries below
the first in a nonzero column x, put r=‖x‖₂ and take s=1 if x₁≥0 and s=−1 otherwise. Choose
u=x+sr e₁. Its first entry has magnitude |x₁|+r, avoiding subtraction of nearly equal
numbers. Since uᵀu=2(r²+sr x₁)=2uᵀx, one gets Hx=x−u=−sr e₁. A zero column needs no
reflection.

Example 63.1. With P the horizontal projection, I−2P reflects across the vertical axis.
Subtracting twice (3,0) from (3,4) gives (−3,4). The next projection is (−3,0), so a second
reflection returns (3,4). See Figure 63.
-/

theorem case63 :
    let P := fun p : ℝ × ℝ => (p.1,(0 : ℝ))
    let R := fun p : ℝ × ℝ => p - (2 : ℝ) • P p
    R (3,4) = (-3,4) ∧ R (-3,4) = (3,4) := by
  norm_num [Prod.ext_iff]

/-!
Theorem 63.1. For a linear projection P on a real inner product space with P² = P, applying
I−2P twice gives the identity.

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
### Problems
-/

/-!
Exercise 63.1. Which unit normal gives a reflector taking (0,2) to (2,0)?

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
### Practice lab 23 · Triangularize two columns

Take A with rows (3,1) and (4,3). One rotation removes the 4. We can then compare the Gram
matrix with the triangular product, using only exact fractions.
-/

/-!
Example 63.2. For this first column r=5, so use c=3/5 and s=4/5. Their squared sum is one
and (3c+4s,−3s+4c)=(5,0).
-/

theorem rotationForThreeFour :
    ((3/5 : ℝ)^2+(4/5)^2=1) ∧ (3*(3/5)+4*(4/5) : ℝ)=5 ∧
    (-3*(4/5)+4*(3/5) : ℝ)=0 := by norm_num

/-!
Exercise 63.2. Show that any such rotation preserves squared length.

Hint. Keep the mixed terms until they cancel.

Solution. Expanding the squares of cx+sy and −sx+cy gives (c²+s²)(x²+y²). The unit condition
on (c,s) gives the result.
-/

theorem givensPreservesLength (c s x y : ℝ) (h : c^2+s^2=1) :
    (c*x+s*y)^2+(-s*x+c*y)^2 = x^2+y^2 := by
  calc
    _ = (c^2+s^2)*(x^2+y^2) := by ring
    _ = _ := by rw [h, one_mul]

/-!
Exercise 63.3. Apply the same rotation to both columns and find R. Compare the result with a
Householder step using the stable sign choice.

Hint. The second column is (1,3).

Solution. Its rotated entries are 3/5+12/5=3 and −4/5+9/5=1. Thus the rows of R are (5,3)
and (0,1). For comparison, choose u=(3,4)+5e₁=(8,4) in the Householder formula. Since
uᵀu=80, the reflector has rows (−3/5,−4/5) and (−4/5,3/5). It eliminates the same entry and
gives the opposite sign on the first row of the triangular factor.
-/

theorem givensTriangularFactor :
    let A := !![(3 : ℝ),1;4,3]
    let H := !![(1 : ℝ)-2*8*8/80,-2*8*4/80;-2*4*8/80,1-2*4*4/80]
    !![(3/5 : ℝ),4/5;-4/5,3/5] * A = !![5,3;0,1] ∧
    H * A = !![-5,-3;0,1] := by
  dsimp
  constructor <;> rw [Matrix.mul_fin_two] <;> norm_num

/-!
Exercise 63.4. Check that R is also the upper Cholesky factor of AᵀA.

Hint. Compare pairwise column inner products.

Solution. The original and rotated column Gram matrices both have diagonal 25,10 and
off-diagonal 15. Since R is upper triangular with positive diagonal this is the Cholesky
factorization RᵀR.
-/

theorem gramAfterRotation :
    let A := !![(3 : ℝ),1;4,3]
    let R := !![(5 : ℝ),3;0,1]
    Aᵀ*A = Rᵀ*R ∧ 0 < R 0 0 ∧ 0 < R 1 1 := by
  dsimp
  refine ⟨?_, by norm_num, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-!
Scope. Idempotence gives an involution. An orthogonal reflection additionally requires a
self-adjoint projection.
-/

/-!
## 64. Power iteration and a QR step

[Read chapter 64](books/LinearAlgebra.pdf#page=284)

Prerequisites. 26 · Similarity and characteristic roots • 34 · Gram–Schmidt and QR • 63 ·
Householder reflections and Givens rotations.

In a QR step write A=QR with Q orthogonal and R upper triangular. The next matrix RQ equals
QᵀAQ. Subtracting a scalar shift before this step and restoring it afterwards gives a
related iteration. The identity below explains why eigenvalues survive a step. An iteration
can preserve eigenvalues without making progress toward triangular form.

In power iteration one repeatedly applies a matrix and rescales the result without changing
its direction. For a two-by-two diagonal matrix with distinct eigenvalue magnitudes, the
component along the larger one dominates provided it was present at the start. Replacing A
by A−sI preserves eigenvectors and shifts every eigenvalue by −s. The shift can change which
absolute value is largest.

For a shifted step choose s and factor A−sI=QR. Then RQ+sI=QᵀAQ. A practical implementation
first reduces to upper Hessenberg form, with zeros below the first subdiagonal, by
orthogonal similarities. On symmetric matrices this gives tridiagonal form. A common shift
there is the eigenvalue of the trailing two-by-two block nearest its last diagonal entry,
called the Wilkinson shift. Small subdiagonal entries allow the problem to split into
smaller blocks. These choices concern convergence and computational cost.

Example 64.1. Let Q exchange the two coordinates and let R = diag(2,8). The two products
have zero diagonals, with off-diagonal entries 8,2 or 2,8 respectively. Both determinants of
tI minus the product equal t²−16.
-/

theorem case64 (t : ℝ) :
    (!![t,-8;-2,t] : Matrix (Fin 2) (Fin 2) ℝ).det = t^2-16 ∧
    (!![t,-2;-8,t] : Matrix (Fin 2) (Fin 2) ℝ).det = t^2-16 := by
  constructor <;> simp [Matrix.det_fin_two] <;> ring

/-!
Theorem 64.1. For square Q,R over K, QR and RQ have the same characteristic polynomial.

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
### Problems
-/

/-!
Exercise 64.1. Let Q and R be real square matrices of equal size, with Q invertible. Give a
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
### Practice lab 24 · Convergence and a missing component

Apply power iteration to diag(3,1), starting at (1,1). At each step divide by the first
coordinate as long as it is nonzero. We track the slope to measure directional error.
-/

/-!
Example 64.2. The first raw product is (3,1), giving normalized vector (1,1/3). The second
normalized vector is (1,1/9).
-/

theorem firstPowerSteps :
    ((3 : ℝ)/3, (1 : ℝ)/3) = (1,1/3) ∧ ((1/3)/3 : ℝ)=1/9 := by
  norm_num

/-!
Exercise 64.2. Show that after n steps the slope is (1/3)ⁿ.

Hint. Every rescaled multiplication divides the slope by three.

Solution. Initially the slope is one. Multiplying (1,s) by the matrix gives (3,s), so the
new slope is s/3. Induction therefore gives the stated power.
-/

theorem powerSlope (s : ℕ → ℝ) (h0 : s 0 = 1)
    (step : ∀ n, s (n+1) = s n / 3) (n : ℕ) :
    s n = (1/3)^n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [step, ih, pow_succ]; ring

/-!
Exercise 64.3. For a nonzero vector (x,y) compute the gap between 3 and its Rayleigh
quotient.

Hint. Use the common denominator x²+y².

Solution. The numerator of the gap is 3(x²+y²)−(3x²+y²)=2y². For a normalized vector (1,s),
this gives error 2s²/(1+s²), quadratic in the slope near zero.
-/

theorem powerRayleighGap (x y : ℝ) (h : x^2+y^2 ≠ 0) :
    3-(3*x^2+y^2)/(x^2+y^2) = 2*y^2/(x^2+y^2) := by
  field_simp
  ring

/-!
Exercise 64.4. What goes wrong with initial vector (0,1)? Can a shift make the other
eigenvalue dominant?

Hint. Check the invariant axis and compare distances from 3.

Solution. The first coordinate stays zero and division by it fails. The starting vector is
fixed by A. The shift s=3 gives diagonal entries 0 and −2, so the second axis becomes
dominant in magnitude.
-/

theorem missingPowerComponent :
    ((3*(0 : ℝ), (1 : ℝ)*1) = (0,1)) ∧
    |(3 : ℝ)-3| < |(1 : ℝ)-3| := by norm_num

/-!
Scope. The cyclic exchange of square factors preserves the characteristic polynomial even
for singular factors.
-/

/-!
## 65. Sparse elimination and fill

[Read chapter 65](books/LinearAlgebra.pdf#page=286)

Prerequisites. 10 · Block systems and complements.

Represent a symmetric sparsity pattern by a graph with one vertex per variable. Connect
distinct vertices for each potentially nonzero off-diagonal entry. Eliminating a vertex
updates pairs of its remaining neighbors. An entry created at a previously zero position is
fill. The order of pivots therefore affects storage even for exactly equivalent systems.

In a symbolic elimination step all remaining neighbors of the pivot are joined to each
other. Numeric cancellation can remove a predicted entry. Given an elimination order, the
parent of an eliminated vertex is its earliest remaining neighbor in the filled graph. When
there is no such neighbor the vertex is a root. These parent links form the elimination
forest, a tree for the connected path below.

Example 65.1. In a three-vertex path, the two endpoints have no direct coupling. Eliminating
the middle vertex with diagonal 2 and edge entries −1 updates the zero corner to −1/2. This
creates a connection between the endpoints. See Figure 65.
-/

theorem case65 :
    (0-(-1)/2*(-1) : ℝ) = -1/2 ∧ (-1/2 : ℝ) ≠ 0 := by norm_num

/-!
Theorem 65.1. If a,b,c in K are nonzero, a zero entry updated by elimination with pivot a
and couplings c,b becomes 0−(c/a)b ≠ 0.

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
### Problems
-/

/-!
Exercise 65.1. For the three-vertex path, how does a zero coupling at an endpoint prevent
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
### Practice lab 25 · Two elimination orders on a path

Use the symmetric matrix with diagonal 2 and adjacent off-diagonal entries −1 on the path
1–2–3. The two endpoints have no direct coupling initially.
-/

/-!
Example 65.2. Eliminating vertex 2 first updates the endpoint coupling to 0−(−1)(−1)/2=−1/2.
This is a genuine fill entry.
-/

theorem pathMiddleFill :
    (0-(-1)*(-1)/2 : ℝ)= -1/2 ∧ (-1/2 : ℝ) ≠ 0 := by norm_num

/-!
Exercise 65.2. Find the entire two-by-two matrix remaining after this middle pivot.

Hint. Apply the same correction to each diagonal entry.

Solution. Subtract 1/2 from each of the four entries of the original endpoint block. The
diagonal is 3/2 and the off-diagonal is −1/2. Its determinant is 9/4−1/4=2.
-/

theorem pathEndpointBlock :
    (2-(-1)*(-1)/2 : ℝ) = 3/2 ∧
    (!![(3/2 : ℝ),-1/2;-1/2,3/2]).det = 2 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 65.3. Use the order 1,2,3 instead. Find the pivots and explain the absence of fill.

Hint. At every step the eliminated endpoint has only one remaining neighbor.

Solution. The first pivot is 2. Only the diagonal at 2 changes, becoming 3/2. The coupling
to 3 stays −1. The last pivot is 2−1/(3/2)=4/3. No pair of distinct surviving neighbors ever
needs a new edge.
-/

theorem pathEndpointOrder :
    (2-1/2 : ℝ)=3/2 ∧ (-1-(-1)*0/2 : ℝ)= -1 ∧
    (2-1/(3/2) : ℝ)=4/3 := by norm_num

/-!
Exercise 65.4. Check the determinant from both orders. How does the parent chain change?

Hint. Multiply the first pivot by the remaining determinant for the middle-first order.

Solution. Both determinants equal 4. In order 1,2,3 the chain is 1→2→3. In order 2,1,3 the
new edge between endpoints gives 2→1→3.
-/

theorem pathPivotProducts :
    (2*2 : ℝ)=4 ∧ (2*(3/2)*(4/3) : ℝ)=4 ∧
    (!![(2 : ℝ),-1,0;-1,2,-1;0,-1,2]).det = 4 := by
  norm_num [Matrix.det_fin_three]

/-!
Scope. This single fill entry starts at zero and has nonzero couplings and pivot.
-/

/-!
## 66. Krylov spaces and Arnoldi breakdown

[Read chapter 66](books/LinearAlgebra.pdf#page=288)

Prerequisites. 12 · Generating sets and span • 28 · Cayley–Hamilton and polynomials.

The order-k Krylov space is the span of v,Av,…,A to the power k−1 applied to v. Replacing A
by A−sI produces powers that are combinations of the old powers of no higher degree.
Reversing the shift gives the reverse containment. The one-step membership test below is the
first instance. Dependence ends the growth of the space.

Arnoldi starts with a normalized nonzero vector. Multiply the latest basis vector by A and
subtract its projections onto every basis vector built so far. A nonzero remainder is
normalized to produce the next basis vector. A zero remainder in exact arithmetic is called
breakdown. Every earlier image already lies in the span, so the span is then invariant. For
a real symmetric operator only the last two projection coefficients can be nonzero, because
⟨qᵢ,Aqⱼ⟩=⟨Aqᵢ,qⱼ⟩ and Aqᵢ lies in the span through qᵢ₊₁. This gives the Lanczos recurrence.

In finite dimension let mᵥ be the monic polynomial of least degree d with mᵥ(A)v=0 for v
nonzero. Existence follows from dependence of sufficiently many powers. Two monic choices
would differ by an annihilator of smaller degree, hence coincide. By minimality the first d
vectors are independent, and the relation puts Aᵈv in their span. The stabilization theorem
below gives dimension min(k,d) for every order k.

Example 66.1. Take v = (1,0) and Av = (0,1). The shift Av−3v gives (−3,1). To span (x,y)
with the shifted pair, take y copies of (−3,1) and x+3y copies of (1,0). The horizontal
adjustments cancel.
-/

theorem case66 (x y : ℝ) :
    ((0:ℝ)-3*1, (1:ℝ)-3*0) = (-3,1) ∧
    ((x+3*y)*1 + y*(-3), (x+3*y)*0 + y*1) = (x,y) := by
  constructor
  · norm_num
  · apply Prod.ext <;> dsimp <;> ring

/-!
Theorem 66.1. Let S be a linear subspace containing v. For linear A and scalar s, Av−sv lies
in S iff Av lies in S.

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
Theorem 66.2. Let S be the span of v through Aᵈ⁻¹v, where d is positive. If Aᵈv belongs to S
then every power of A applied to v belongs to S.

Proof. The image of each listed generator lies in S, the last by hypothesis. Linearity sends
every combination into S. Begin with v in S and apply this invariance inductively.
-/

theorem krylovStabilizes {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (v : V) {d : ℕ} (hd : 0 < d)
    (S : Submodule K V)
    (hs : S = Submodule.span K {x | ∃ i : ℕ, i < d ∧ x = (A^i) v})
    (h : (A^d) v ∈ S) (m : ℕ) : (A^m) v ∈ S := by
  have early (i : ℕ) (hi : i < d) : (A^i) v ∈ S := by
    rw [hs]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have stab : S ≤ S.comap A := by
    conv => lhs; rw [hs]
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    change A ((A^i) v) ∈ S
    rw [← mul_apply_eq_comp, ← pow_succ']
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with he | hl
    · change i + 1 = d at he
      rw [he]
      exact h
    · exact early _ hl
  induction m with
  | zero => exact early 0 hd
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact stab ih

/-!
### Problems
-/

/-!
Exercise 66.1. If v ≠ 0 and Av = 5v, how large is the Krylov space generated by v?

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
### Practice lab 26 · Build a Krylov plane

Use A=diag(2,1) and v=(1,1). Compute the first two Krylov spaces exactly and test whether a
third independent direction can appear.
-/

/-!
Example 66.2. The first two columns are (1,1) and (2,1). Their determinant is −1, so the
second Krylov space is the full plane.
-/

theorem krylovDeterminant :
    (!![(1 : ℝ),2;1,1]).det = -1 := by norm_num [Matrix.det_fin_two]

/-!
Exercise 66.2. Represent an arbitrary vector (x,y) as a combination of v and Av.

Hint. Subtract the second coordinate equation from the first.

Solution. Writing av+bAv=(a+2b,a+b) forces b=x−y and a=2y−x. Substitution proves the
representation and uniqueness.
-/

theorem krylovCoordinates (a b x y : ℝ) :
    (a+2*b=x ∧ a+b=y) ↔ (a=2*y-x ∧ b=x-y) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 66.3. Project Av off v without normalizing v. Is the residual zero?

Hint. Use the ratio ⟨v,Av⟩/⟨v,v⟩.

Solution. The projection coefficient is 3/2. Subtracting gives (1/2,−1/2), whose sum of
entries is zero and squared length is 1/2. Thus the first Arnoldi step succeeds.
-/

theorem firstArnoldiRemainder :
    let c := ((2+1)/(1+1) : ℝ)
    c=3/2 ∧ (2-c)+(1-c)=0 ∧ (2-c)^2+(1-c)^2=1/2 := by norm_num

/-!
Exercise 66.4. Determine the first relation among v, Av and A²v. What happens at the next
Arnoldi step?

Hint. Use the coordinates of (4,1) from the first problem in this lab.

Solution. A²v=(4,1)=3Av−2v. Applying A to any combination of v and Av therefore stays in
their span. The next orthogonal remainder must vanish.
-/

theorem krylovClosure :
    ((4,1) : ℝ × ℝ) =
      (3 : ℝ) • ((2,1) : ℝ × ℝ) - (2 : ℝ) • ((1,1) : ℝ × ℝ) := by
  norm_num [Prod.ext_iff]

/-!
Scope. The inclusion of the starting vector in the subspace permits removal of a scalar
shift.
-/

/-!
## 67. Two steps of conjugate gradients

[Read chapter 67](books/LinearAlgebra.pdf#page=291)

Prerequisites. 32 · Orthogonality and distance • 38 · Quadratic forms and positivity • 66 ·
Krylov spaces and Arnoldi breakdown.

For symmetric positive definite A, the energy at x is xᵀAx/2−bᵀx. Along x+tp its change is
−t⟨p,r⟩+t²⟨p,Ap⟩/2, where r=b−Ax. Completing the square gives the minimizing step when p is
nonzero. Conjugate directions have zero pairing through A. The single line search below
needs only a nonzero denominator.

For real symmetric positive definite A, start with r=b−Ax and p=r. Stop whenever r=0.
Otherwise take α=⟨r,r⟩/⟨p,Ap⟩, replace x by x+αp and set r′=r−αAp. If r′ is nonzero, form
β=⟨r′,r′⟩/⟨r,r⟩, replace p by r′+βp and continue with r′. The numerator for α agrees with
⟨p,r⟩ since the new residual is perpendicular to the preceding search direction. This
follows inductively from the theorem below, starting with p=r. Positive definiteness makes
the denominator positive for nonzero directions.

Why conjugacy persists. Write rⱼ and pⱼ for the residual and direction before step j.
Suppose the directions through pⱼ are mutually A-orthogonal and rⱼ is perpendicular to
earlier directions. Thus pⱼᵀrⱼ=‖rⱼ‖². The line search kills the component of rⱼ₊₁ along pⱼ
and conjugacy keeps all earlier components zero. Every old residual is a combination of old
directions, so rⱼ₊₁ is also orthogonal to the old residuals. Now Apᵢ=(rᵢ−rᵢ₊₁)/αᵢ. Pairing
this with rⱼ₊₁ gives zero for i<j and −‖rⱼ₊₁‖²/αⱼ for i=j. Adding βⱼpⱼ cancels exactly the
latter pairing. This proves the induction, starting with p₀=r₀.

Error estimate in exact arithmetic. The first k nonzero directions belong to the order-k
Krylov space generated by r₀, by the updates. Conjugacy makes them independent, so they span
it. The residual after k steps is perpendicular to this space. Equivalently the error
eₖ=xₖ−A⁻¹b is A-orthogonal to it. Pythagoras shows that this iterate has the least error in
the energy norm ‖v‖ₐ=√(vᵀAv) among all updates from this space. In particular compare with
q(A)e₀ for any polynomial q of degree at most k with q(0)=1, since r₀=−Ae₀.

Let a and b denote the smallest and largest eigenvalues here. If a=b the first step solves
the system. Otherwise set κ=b/a and h=(√κ−1)/(√κ+1). The bound is ‖eₖ‖ₐ≤2hᵏ‖e₀‖ₐ. To see it,
put u(t)=(b+a−2t)/(b−a) and q(t)=Tₖ(u(t))/Tₖ(u(0)). The Chebyshev polynomials start with 1,x
and obey Tⱼ₊₁=2xTⱼ−Tⱼ₋₁. Substitution verifies Tₖ(cos θ)=cos(kθ) and
Tₖ((z+1/z)/2)=(zᵏ+z⁻ᵏ)/2 by induction. Since u maps the spectral interval onto the interval
from 1 to −1 and u(0)=(h+1/h)/2, we have |q|≤2hᵏ there. Expand in an orthonormal eigenbasis
and apply this bound to each component.

Example 67.1. With A = diag(2,1) and p = r = (1,1), the numerator is 2 and the denominator
is 3. At α = 2/3 the new residual is (−1/3,1/3). Its dot product with p is zero. See Figure
67.
-/

theorem case67 :
    let a : ℝ := (1*1+1*1)/(1*2+1*1)
    a = 2/3 ∧ (1-a*2,1-a*1) = (-1/3,1/3) ∧
    1*(1-a*2)+1*(1-a*1) = 0 := by norm_num

/-!
Theorem 67.1. For a linear operator A on a real inner product space, put α = ⟨p,r⟩ divided
by ⟨p,Ap⟩ with nonzero denominator. Then r−αAp is orthogonal to p.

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
### Problems
-/

/-!
Exercise 67.1. In a real inner product space take A = 4I and p = r ≠ 0. Compute the
line-search step α and the new residual r−αAp.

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
### Practice lab 27 · Solve a positive definite diagonal system

Take A=diag(2,1), b=(1,1) and x₀=(0,0). We have r₀=p₀=(1,1). The first computation above
gave α₀=2/3 and r₁=(−1/3,1/3). Now finish the iteration.
-/

/-!
Example 67.2. At x₁=(2/3,2/3), direct subtraction gives b−Ax₁=(−1/3,1/3). The squared
residual length has fallen from 2 to 2/9.
-/

theorem firstCgResidual :
    (1-2*(2/3) : ℝ)= -1/3 ∧ (1-2/3 : ℝ)=1/3 ∧
    ((-1/3)^2+(1/3)^2 : ℝ)=2/9 := by norm_num

/-!
Exercise 67.2. Compute β₀ and the direction p₁.

Hint. Divide the new squared residual by the old one.

Solution. The ratio is (2/9)/2=1/9. Adding one ninth of (1,1) to the new residual gives
p₁=(−2/9,4/9).
-/

theorem secondCgDirection :
    let b := ((2/9)/2 : ℝ)
    b=1/9 ∧ -1/3+b= -2/9 ∧ 1/3+b=4/9 := by norm_num

/-!
Exercise 67.3. Verify conjugacy of p₀ and p₁. What is the next step size?

Hint. Compute Ap₁ before taking either pairing.

Solution. We have Ap₁=(−4/9,4/9), perpendicular to p₀. Thus the two directions are
A-conjugate. The denominator p₁ᵀAp₁ is 8/27, giving α₁=(2/9)/(8/27)=3/4.
-/

theorem secondCgStep :
    let u := (-2/9 : ℝ)
    let v := (4/9 : ℝ)
    2*u+v=0 ∧ u*(2*u)+v*v=8/27 ∧
    (2/9)/(u*(2*u)+v*v)=3/4 := by norm_num

/-!
Exercise 67.4. Find x₂, verify the stopping test and prove uniqueness of the solution.

Hint. Add α₁p₁ to x₁ before multiplying by A.

Solution. The update gives (1/2,1). Both residual entries vanish, so the algorithm stops.
The equations 2x=1 and y=1 force exactly these coordinates.
-/

theorem cgTermination (x y : ℝ) :
    let u := (2/3+(3/4)*(-2/9) : ℝ)
    let v := (2/3+(3/4)*(4/9) : ℝ)
    u=1/2 ∧ v=1 ∧ 1-2*u=0 ∧ 1-v=0 ∧
    ((2*x=1 ∧ y=1) ↔ (x=u ∧ y=v)) := by
  dsimp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Scope. Lean checks the line search and both steps in the example. The energy-norm estimate
above explains the general convergence argument for symmetric positive definite systems in
exact arithmetic.
-/

/-!
## 68. GMRES and the residual geometry of Krylov spaces

[Read chapter 68](books/LinearAlgebra.pdf#page=294)

Prerequisites. 33 · Projection and best approximation • 35 · Least squares and normal
equations • 66 · Krylov spaces and Arnoldi breakdown.

Let x vary in an affine search space x₀+S. The residual b−Ax varies by vectors in A(S). A
minimum occurs when the residual is perpendicular to every available change. To see
necessity, minimize its squared length along each line. Sufficiency follows from the
squared-length identity below. GMRES uses a Krylov space for S.

Start with r₀=b−Ax₀ and span the first k vectors r₀,Ar₀,…,Aᵏ⁻¹r₀. GMRES chooses the
correction in this span that minimizes the Euclidean residual. Orthogonalizing the list
gives basis columns Q. Expressing AQ in an extended orthonormal basis gives a small matrix
H. Because orthonormal coordinates preserve length, the problem becomes minimizing
‖‖r₀‖e₁−Hy‖ over the coefficients y. If the span stops growing, work in the basis actually
obtained.

A restart after m steps retains the current approximation and builds a new space from its
residual. It saves storage but discards earlier directions. For symmetric real A,
orthogonalization couples only neighbors in the basis. Indeed ⟨Aqⱼ,qᵢ⟩=⟨qⱼ,Aqᵢ⟩ vanishes for
i+1<j. MINRES uses this short recurrence to minimize the residual, including for indefinite
symmetric systems.

To build Q by Arnoldi iteration, stop immediately if r₀=0. Otherwise set β=‖r₀‖ and q₁=r₀/β.
At step j, start with w=Aqⱼ. For i=1,…,j store hᵢⱼ=qᵢᴴw and subtract hᵢⱼqᵢ from w. Store ‖w‖
below the diagonal and normalize w to get the next column, stopping the expansion if w
vanishes. Solve the resulting least-squares problem, for example by QR, and return x₀+Qy
using the columns already acted on by A.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 68.1. For r = (0,2) and d = (3,0) the dot product vanishes. The change adds nine to
the original squared length four, producing thirteen. See Figure 68.
-/

theorem case68 :
    (0*3+2*0 : ℝ) = 0 ∧ (0^2+2^2 : ℝ) = 4 ∧
    ((0+3)^2+(2+0)^2 : ℝ) = 13 := by norm_num

/-!
Theorem 68.1. For orthogonal r,d in a real inner product space, ‖r‖² ≤ ‖r+d‖².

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
Theorem 68.2. Suppose a real residual search has squared cost F(t)=u−2vt+wt² with w>0. Its
unique minimizer is t=v/w.

Proof. Subtract F(v/w). The constant u drops out. Completing the square leaves w(t−v/w)²,
which is nonnegative and vanishes only at v/w. In a one-direction residual step, w is the
squared length of the image of the search direction. A zero image gives no movement at
all, so the strict hypothesis matters.
-/

theorem uniqueResidualStep (u v w t : ℝ) (hw : 0 < w) :
    let F := fun s : ℝ => u-2*v*s+w*s^2
    F (v/w) ≤ F t ∧ (F t = F (v/w) ↔ t = v/w) := by
  intro F
  have h : F t - F (v/w) = w*(t-v/w)^2 := by
    dsimp [F]
    field_simp
    ring
  constructor
  · rw [← sub_nonneg, h]
    exact mul_nonneg hw.le (sq_nonneg _)
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hw.ne', sq_eq_zero_iff, sub_eq_zero]

/-!
### Problems
-/

/-!
Exercise 68.1. Minimize the norm of (1,3)−t(1,1) over real t.

Hint. Take the dot product with the direction (1,1) and solve the resulting scalar equation.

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
### Practice lab 28 · A restart that loses a direction

Set A=diag(1,2), b=(1,1) and x₀=0. One step searches along b. Compare restarting after that
step with retaining both Krylov vectors.
-/

/-!
Exercise 68.2. Find the first GMRES coefficient c in x₁=cb and the minimum squared residual.

Hint. The residual is (1−c,1−2c). Complete a square.

Solution. The sum of squares is 1/5+5(c−3/5)². Its minimum is 1/5, attained only at c=3/5.
-/

theorem gmresLine (c : ℝ) :
    (1-c)^2+(1-2*c)^2 = 1/5+5*(c-3/5)^2 ∧
    1/5 ≤ (1-c)^2+(1-2*c)^2 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (c-3/5)]

/-!
Exercise 68.3. Can the first step after a restart give zero residual?

Hint. Use the new residual (2/5,−1/5) as the sole search direction.

Solution. A step of length s leaves coordinates (2−2s)/5 and (−1+2s)/5. The first would
require s=1 and the second s=1/2. These requirements conflict.
-/

theorem restartMisses (s : ℝ) :
    ¬ ((2-2*s)/5 = 0 ∧ (-1+2*s)/5 = 0) := by
  rintro ⟨h,k⟩
  linarith

/-!
Exercise 68.4. Without restarting, find coefficients u,v for the exact solution ub+vAb.

Hint. Write the two equations after applying A.

Solution. We need u+v=1 and 2(u+2v)=1. Subtract the first from half the second to get
v=−1/2, then u=3/2. Substitution gives zero residual.
-/

theorem gmresFull (u v : ℝ) :
    (u+v=1 ∧ 2*(u+2*v)=1) ↔ (u=3/2 ∧ v= -1/2) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Scope. Orthogonality to each allowed displacement supplies a residual comparison in a real
inner product space.
-/

/-!
## 69. Jacobi scaling and preconditioned systems

[Read chapter 69](books/LinearAlgebra.pdf#page=297)

Prerequisites. 17 · Rank and nullity • 65 · Sparse elimination and fill • 67 · Two steps of
conjugate gradients.

Left preconditioning replaces Ax=b by BAx=Bb. A useful B makes the transformed system easier
to solve and is cheap to apply. Right preconditioning substitutes x=By instead, requiring
that the desired solution be reachable. For a matrix with nonzero diagonal, Jacobi scaling
divides each equation by its own diagonal entry.

A preconditioner M is an invertible approximation to A whose systems are easier to solve.
Set B=M⁻¹, applying it by a solve whenever possible. The Jacobi choice M=diag(A) puts ones
on the diagonal of BA. It cannot remove a linear dependence between rows. A zero diagonal
entry prevents this particular construction even if A is invertible.

Incomplete LU (ILU) retains selected entries during elimination and drops others to keep the
triangular factors sparse. With nonsingular factors, applying B means a forward solve
followed by a backward solve. Dropping entries can create zero pivots. A different approach
corrects errors on several grids, as in Chapter 96.

Example 69.1. For A = diag(1,100), scale the second equation by 0.01. Applied to a general
vector (x,y), the resulting coefficient map sends (x,y) to (x,0.01·100y) = (x,y). The
right-hand side must be scaled in the same row.
-/

theorem case69 (x y : ℝ) : (x,0.01*(100*y)) = (x,y) := by
  exact Prod.ext rfl (by dsimp; ring)

/-!
Theorem 69.1. For linear A and injective linear B, BAx = Bb iff Ax = b.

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
### Problems
-/

/-!
Exercise 69.1. Exhibit a vector that solves the horizontal projection of the equation v = 0
without solving the original equation.

Hint. Pick a nonzero vector on the vertical axis.

Solution. The vector (0,1) has first coordinate zero yet is itself nonzero. Projection
erases its second coordinate.
-/

theorem workshop69 :
    ∃ v : ℝ × ℝ, v.1 = 0 ∧ v ≠ 0 := by
  exact ⟨(0,1), rfl, by simp⟩

/-!
### Practice lab 29 · Balancing a pair of rows

Take A with rows (4,2) and (1,8) and right side (8,17). Use the diagonal of A as the
preconditioner.
-/

/-!
Exercise 69.2. What is the transformed augmented matrix?

Hint. Scale each complete row, including its target.

Solution. Division by 4 and 8 gives rows (1,1/2,2) and (1/8,1,17/8). Both divisors are
nonzero, so either system recovers the other.
-/

theorem jacobiRows (x y : ℝ) :
    ((4*x+2*y)/4, (x+8*y)/8) = (x+y/2, x/8+y) ∧
    ((8/4,17/8) : ℝ × ℝ) = (2,17/8) := by
  constructor <;> apply Prod.ext <;> dsimp <;> ring

/-!
Exercise 69.3. Solve the scaled system.

Hint. Eliminate the term x/8 in the second row.

Solution. Subtract one eighth of row one. The reduced equation is 15y/16=15/8, so y=2 and
x=1. These values satisfy both scaled rows.
-/

theorem jacobiSolution (x y : ℝ) :
    (x+y/2=2 ∧ x/8+y=17/8) ↔ (x=1 ∧ y=2) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 69.4. If the residual after scaling is (1,−1), what residual did the original
system have?

Hint. Apply M to the transformed residual.

Solution. Multiply by the original diagonal. The residual is (4,−8), whose squared Euclidean
norm is 80 rather than the transformed value 2. State which norm is being monitored.
-/

theorem unscaleResidual (x y : ℝ) (hx : x/4=1) (hy : y/8= -1) :
    x=4 ∧ y= -8 ∧ x^2+y^2=80 := by
  have a : x=4 := by linarith
  have b : y= -8 := by linarith
  rw [a,b]
  norm_num

/-!
Scope. An injective left transformation preserves both directions of the solution test.
Dropping injectivity may create spurious transformed solutions.
-/

/-!
## 70. Error propagation in iterative refinement

[Read chapter 70](books/LinearAlgebra.pdf#page=299)

Prerequisites. 62 · Residuals and backward error • 69 · Jacobi scaling and preconditioned
systems.

An initial approximation y has error x−y. Recompute the residual and use a cheaper
approximate inverse B to estimate a correction. With the same B at every step the exact
error propagates by I−BA. If its norm is below one, the errors shrink geometrically.
Rounding in the residual or update adds a new term to this recurrence.

For an induced operator norm put q=‖I−BA‖. The sufficient contraction condition is q<1. Then
‖eₖ₊₁‖≤q‖eₖ‖ and induction gives ‖eₖ‖≤qᵏ‖e₀‖. If each computed step instead adds an error of
norm at most η, the triangle inequality adds η to each bound. Summing the geometric series
gives a possible limiting error as large as η/(1−q).

Example 70.1. For A = 2I and B = 0.4I the error update e−BAe is e−0.8e = 0.2e. Two exact
steps therefore leave 0.04 times the original error.
-/

theorem case70 (e : ℝ) :
    e-0.4*(2*e) = 0.2*e ∧ 0.2*(0.2*e) = 0.04*e := by
  constructor <;> ring

/-!
Theorem 70.1. For linear A,B with Ax = b, the error after updating y to y+B(b−Ay) is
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
### Problems
-/

/-!
Exercise 70.1. For A = 2I and B = βI, which real scalars β make the refinement shrink every
nonzero error?

Hint. Apply the multiplier to a single nonzero coordinate and compare absolute values.

Solution. The error factor is 1−2β. Its absolute value is below one exactly when −1 < 1−2β <
1, which simplifies to 0 < β < 1.
-/

theorem workshop70 (b : ℝ) : |1-2*b| < 1 ↔ 0 < b ∧ b < 1 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
### Practice lab 30 · Refining a two-component solution

Solve 2x=(6,−2) from y=(2,0) with approximate inverse B=0.4I. Use exact arithmetic first,
then study rounding in one coordinate.
-/

/-!
Exercise 70.2. Compute the residual and one corrected approximation.

Hint. Subtract twice y from the right side before applying B.

Solution. The residual is (2,−2). Adding (0.8,−0.8) gives y₁=(2.8,−0.8). Relative to (3,−1),
the error has shrunk from (1,−1) to (0.2,−0.2).
-/

theorem refinePair :
    ((6-2*2,-2-2*0) : ℝ × ℝ) = (2,-2) ∧
    ((2+0.4*2,0+0.4*(-2)) : ℝ × ℝ) = (2.8,-0.8) := by
  norm_num

/-!
Exercise 70.3. If an initial scalar error is e, how much remains after three exact
corrections?

Hint. Apply the error operator three times.

Solution. The multiplier at each step is 1−0.4·2=1/5. Its cube gives e/125.
-/

theorem threeCorrections (e : ℝ) :
    (1-0.4*2)^3 * e = e/125 := by ring

/-!
Exercise 70.4. An additive bias of 0.008 enters each new scalar error. Which error remains
unchanged?

Hint. Equate the old error to one fifth of itself plus the bias.

Solution. Solve 4e/5=0.008 to obtain 0.01. Substitution gives 0.002+0.008=0.01, explaining
why a contraction alone need not remove bias.
-/

theorem refinementBias (e : ℝ) :
    e=e/5+0.008 ↔ e=0.01 := by
  constructor <;> intro h <;> linarith

/-!
Scope. This is the exact error after a correction.
-/

/-!
## 71. Graph Laplacians, cuts and resistance on a path

[Read chapter 71](books/LinearAlgebra.pdf#page=301)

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

For a vertex subset, its indicator takes values one inside and zero outside. Only edges
crossing the cut contribute energy, each by its weight. Zero energy forces equality across
every positive-weight edge, hence a constant value on each connected component. For at least
two vertices the second smallest Laplacian eigenvalue is called algebraic connectivity. It
is positive exactly when these edges connect the graph, since the zero eigenspace then has
dimension one.

Think of positive weights as conductances and x as potentials. On a connected graph solve
Lx=eᵢ−eⱼ to inject one unit of current at i and remove it at j. The potential drop xᵢ−xⱼ is
the effective resistance. Adding a constant changes neither the equation nor the drop.

Example 71.1. Consider the path of three vertices with values (1,3,2) and unit edge weights.
The edge differences are −2 and 1, so the total energy is (1−3)²+(3−2)² = 4+1 = 5. See
Figure 71.
-/

theorem case71 :
    ((1-3)^2 : ℝ) = 4 ∧ ((3-2)^2 : ℝ) = 1 ∧
    ((1-3)^2+(3-2)^2 : ℝ) = 5 := by norm_num

/-!
Theorem 71.1. For an edge of real weight w ≥ 0, the Laplacian contribution xw(x−y)+yw(y−x)
is nonnegative.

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
Theorem 71.2. For a finite simple graph, the multiplicity of zero in its real Laplacian
equals the number of connected components.

Proof. Vertex functions constant on each component are killed by the Laplacian. Conversely a
kernel vector has zero energy, so every edge joins equal values. Propagation along paths
gives the stated constancy. The component indicators span by taking these constant values as
coefficients, and evaluating on a vertex of each component proves independence. Symmetry
gives diagonalizability, so the kernel dimension also counts algebraic multiplicity.
-/

theorem laplacianMultiplicity {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] :
    finrank ℝ (G.lapMatrix ℝ).toLin'.ker = Fintype.card G.ConnectedComponent :=
  G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm

/-!
### Problems
-/

/-!
Exercise 71.1. Prove the zero-energy criterion for a path of three vertices with positive
real edge weights a and b.

Hint. Use nonnegativity to show that both weighted squares vanish separately.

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
### Practice lab 31 · Three vertices in series

On the unit path 1–2–3, L sends (a,b,c) to (a−b,2b−a−c,c−b). We can read the geometry from
these three differences.
-/

/-!
Exercise 71.2. Compute the energy of the cut separating vertex 2 from the endpoints.

Hint. Use the indicator (0,1,0).

Solution. Both edges cross. The two squared differences are one each, agreeing with the
central component 2 of L(0,1,0).
-/

theorem pathCut :
    ((0:ℝ)-1)^2+(1-0)^2=2 ∧ (2*1-0-0:ℝ)=2 := by norm_num

/-!
Exercise 71.3. Find the two nonconstant modes by applying L to (1,0,−1) and (1,−2,1). What
is the algebraic connectivity?

Hint. Compare each output to its input.

Solution. The outputs are (1,0,−1) and (3,−6,3), giving eigenvalues 1 and 3. Alongside the
constant mode at zero, distinct eigenvalues supply three independent vectors. The second
eigenvalue is 1.
-/

theorem pathModes :
    let L := fun a b c : ℝ => (a-b,2*b-a-c,c-b)
    L 1 1 1=(0,0,0) ∧ L 1 0 (-1)=(1,0,-1) ∧
    L 1 (-2) 1=(3,-6,3) := by norm_num

/-!
Exercise 71.4. Solve Lx=(1,0,−1) with vertex 3 grounded. Find the end-to-end resistance.

Hint. Start with c=0 and use the third row.

Solution. The last row fixes b=1 and the first fixes a=2. The middle row gives 2−2−0=0. The
drop is 2−0=2.
-/

theorem pathResistance (a b c : ℝ) :
    (a-b=1 ∧ 2*b-a-c=0 ∧ c-b= -1 ∧ c=0) ↔
      (a=2 ∧ b=1 ∧ c=0) := by
  constructor
  · rintro ⟨h,k,l,m⟩
    exact ⟨by linarith, by linarith, m⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-!
Scope. One nonnegative edge weight contributes nonnegative energy.
-/

/-!
## 72. Stationarity, periodicity and mixing on two states

[Read chapter 72](books/LinearAlgebra.pdf#page=304)

Prerequisites. 6 · Matrices as actions • 26 · Similarity and characteristic roots • 71 ·
Graph Laplacians, cuts and resistance on a path.

A row-stochastic matrix has nonnegative entries and row sums one. Its entry in row i and
column j gives the probability of moving from i to j. A row distribution evolves by right
multiplication. A stationary distribution stays fixed. A chain may have a stationary law
while starting elsewhere produces a periodic orbit. The all-ones vector tests the row sums
alone.

Mixing to a stationary law means convergence to that law from every initial distribution.
For two states a row (p,1−p) is described by one number. Its total variation distance from
(q,1−q) is half the sum of absolute coordinate differences, namely |p−q|. A stationary law
alone says nothing about whether that distance decays.

Every finite chain on a nonempty state set has a stationary law. Average the first N
iterates of any probability row, starting with the row itself. Applying P changes this
average by the difference of two probability rows divided by N, which tends to zero. The
probability simplex is closed and bounded, so some subsequence converges. Continuity of
multiplication makes its limit stationary.

Example 72.1. A fair two-state reset has every entry 1/2. Each row sums to one. Every
product entry of its square is 1/4+1/4 = 1/2, so a second reset leaves the distribution
unchanged. See Figure 72.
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
Theorem 72.1. If real square matrices P and Q both fix the all-ones vector, their product
fixes it too.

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
Theorem 72.2. For a two-state chain with rows (1−a,a) and (b,1−b), suppose a+b>0. The
stationary first coordinate is q=b/(a+b). Starting at p₀, its signed error after k
transitions is (1−a−b)ᵏ(p₀−q).

Proof. One transition sends p to b+(1−a−b)p. Subtract the fixed-point equation for q and
iterate. The multiplier is the second eigenvalue, since one eigenvalue is one and their sum
is the trace. Taking absolute values gives geometric mixing whenever a+b<2. Equality forces
a=b=1 and gives the periodic swap.
-/

theorem twoStateMixing (a b : ℝ) (h : 0 < a+b) (p : ℕ → ℝ)
    (step : ∀ k, p (k+1) = b + (1-a-b)*p k) (k : ℕ) :
    p k - b/(a+b) = (1-a-b)^k * (p 0 - b/(a+b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [step, pow_succ, mul_comm ((1-a-b)^k), mul_assoc, ← ih]
    have hn := ne_of_gt h
    field_simp
    ring

/-!
Theorem 72.3. For a,b in the unit interval with a+b>0, the unique stationary first
coordinate is b/(a+b). It belongs to the unit interval, including when either transition
probability is zero.

Proof. Set the next coordinate b+(1−a−b)p equal to p. Collect terms to get (a+b)p=b.
Division is legitimate by hypothesis. Since 0≤b≤a+b, the quotient is a probability. If
both entries vanish the transition matrix is the identity and every distribution stays
fixed.
-/

theorem twoStateStationary (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
    (b+(1-a-b)*p=p ↔ p=b/(a+b)) ∧ 0 ≤ b/(a+b) ∧ b/(a+b) ≤ 1 := by
  refine ⟨?_, div_nonneg hb h.le, ?_⟩
  · rw [eq_div_iff h.ne']
    constructor <;> intro k <;> linarith
  · rw [div_le_iff₀ h]
    linarith

/-!
Lemma 72.1. If a and b are transition probabilities, 0<a+b<2 implies that the absolute
value of 1−a−b is strictly less than one.

Proof. Subtract a+b from one. Positivity gives the upper bound 1, and the upper bound 2
gives the lower bound −1. By Theorem 72.2 every step then shrinks any nonzero error in
magnitude. At a=b=0 every distribution is fixed. At a=b=1 a nonstationary distribution
alternates forever.
-/

theorem mixingMultiplier (a b : ℝ) (h : 0 < a+b) (k : a+b < 2) :
    |1-a-b| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

/-!
### Problems
-/

/-!
Exercise 72.1. Show that the stochastic swap matrix alternates between two distinct powers
at even and odd exponents.

Hint. Square the swap matrix, then use P²ᵏ=(P²)ᵏ.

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
### Practice lab 32 · A chain that will not settle

Let P exchange two states and start with probability p on state one. Each step changes p to
1−p. Compare this with the chain that stays put with probability 3/4 and swaps otherwise.
-/

/-!
Exercise 72.2. Determine every stationary distribution of P.

Hint. Equate the first coordinates before and after the swap.

Solution. The fixed point equation gives 2p=1. The unique stationary row is (1/2,1/2).
-/

theorem swapStationary (p : ℝ) :
    1-p=p ↔ p=1/2 := by constructor <;> intro h <;> linarith

/-!
Exercise 72.3. Show directly why the orbit from state one fails to converge.

Hint. Even and odd steps have different constant first coordinates. Can they both be within
1/3 of the same limit?

Solution. The even and odd probabilities are 1 and 0. A limit p would eventually require
|1−p|<1/3 and |0−p|<1/3. These intervals are disjoint, and arbitrarily late times have each
parity.
-/

theorem swapSeparation (p : ℝ) :
    ¬ (|1-p|<1/3 ∧ |0-p|<1/3) := by
  simp only [abs_lt]
  rintro ⟨⟨h,k⟩,⟨l,m⟩⟩
  linarith

/-!
Exercise 72.4. Show that the chain with holding probability 3/4 halves its signed deviation
from stationarity at each step.

Hint. Weight staying in state one by p and entering it by 1−p.

Solution. The next first coordinate is 3p/4+(1−p)/4. Subtracting 1/2 leaves (p−1/2)/2. After
k steps the deviation is divided by 2ᵏ, so the distance tends to zero.
-/

theorem lazySwap (p : ℝ) :
    3*p/4+(1-p)/4-1/2=(p-1/2)/2 := by ring

/-!
Scope. Preserving row sums does not imply mixing. The two-state results identify the
fixed point and signed error explicitly. The swap gives a periodic orbit. The
finite-state averaging argument is given in prose.
-/

/-!
## 73. Fourier transforms, convolution and butterflies

[Read chapter 73](books/LinearAlgebra.pdf#page=307)

Prerequisites. 7 · Products and transposes • 36 · Adjoints and unitary maps.

A discrete Fourier transform pairs data with complex waves. For length n the entry at
frequency k sums xⱼ exp(−2πijk/n) over j from 0 to n−1. At length two these weights reduce
to 1 and −1. Normalization by the square root of the length changes energy scaling. The
unnormalized transform used here keeps the arithmetic visible.

For n>0 put ω=exp(−2πi/n). Distinct columns j,l of the Fourier matrix have inner product
equal to the sum of powers of r=ω^(l−j) from exponent zero through n−1. Multiplication by
1−r gives 1−rⁿ=0, and 1−r≠0. A column paired with itself gives n. Thus the adjoint followed
in matrix product order by the transform gives nI, proving Parseval’s formula ∑|Xₖ|²=n∑|xⱼ|²
in this convention.

For even n, split the input into even and odd positions and transform each list at length
n/2. Calling their outputs Eₖ and Oₖ, the full outputs at k and k+n/2 are Eₖ+ωᵏOₖ and
Eₖ−ωᵏOₖ. This follows by separating the two sums and using ω^(n/2)=−1. Recursion at powers
of two gives the radix-two fast Fourier transform.

The matrix F has entries Fₖⱼ=ω^(kj), so F/√n is unitary. Define the circular convolution of
x and y by cⱼ=∑ₗ xₗ yⱼ₋ₗ, reading indices modulo n. Substitute this sum into the transform
of c. For fixed l, setting m=j−l permutes the indices. The weight becomes ω^(kl)ω^(km)
because ωⁿ=1. The two sums separate, proving (Fc)ₖ=(Fx)ₖ(Fy)ₖ for the unnormalized
transform.

Example 73.1. The input (3,1) gives sum 4 and difference 2. Input energy 3²+1² = 10 doubles
to 4²+2² = 20 before normalization. See Figure 73.
-/

theorem case73 :
    ((3:ℝ)+1,(3:ℝ)-1) = (4,2) ∧ (3^2+1^2 : ℝ) = 10 ∧
    (4^2+2^2 : ℝ) = 20 := by norm_num

/-!
Theorem 73.1. For real inputs x,y, the two-point Fourier transform (x+y,x−y) doubles squared
norm.

Proof. Expand both squares. The cross terms cancel, leaving twice each original square.
Dividing both outputs by √2 therefore preserves length.
-/

section


theorem butterflyEnergy (x y : ℝ) : (x+y)^2 + (x-y)^2 = 2*(x^2+y^2) := by
  ring

end

/-!
Theorem 73.2. Convolution theorem. Let χ be a complex weight on a finite additive group
satisfying χ(i+j)=χ(i)χ(j). The χ-weighted sum of a circular convolution equals the product
of the two χ-weighted sums.

Proof. Expand the convolution and interchange the finite sums. In the inner sum translate j
to i+k, a permutation of the group. Then j−i=k and the weight splits. Factor the part
depending only on i to obtain the product. For Fourier frequency r, use χ(j)=ω^(rj).
-/

theorem fourierConvolution {G : Type} [AddCommGroup G] [Fintype G]
    (x y w : G → ℂ) (hw : ∀ i j, w (i+j) = w i * w j) :
    (∑ j, (∑ i, x i * y (j-i)) * w j) =
    (∑ i, x i * w i) * (∑ k, y k * w k) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => x i * y (j-i) * w j),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [hw]
  ring

/-!
### Problems
-/

/-!
Exercise 73.1. Recover the real inputs x,y from the unnormalized Fourier outputs x+y = 7 and
x−y = −3.

Hint. Add the equations to isolate x. Subtract them to isolate y.

Solution. Adding the equations gives 2x = 4. Subtracting the second from the first gives 2y
= 10. The solution (2,5) also checks directly.
-/

theorem workshop73 (x y : ℝ) : x+y = 7 ∧ x-y = -3 ↔ x = 2 ∧ y = 5 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
### Practice lab 33 · A four-point transform without a table

Index the real input (a,b,c,d) from zero. The fourth root ω=−i generates weights 1,−i,−1,i
at frequency one. Represent a complex coefficient by its real and imaginary parts.
-/

/-!
Exercise 73.2. Transform (1,2,3,4) by splitting into even and odd positions.

Hint. Transform (1,3) and (2,4) separately, then combine the sums and differences.

Solution. The two pairs give (4,−2) and (6,−2). The sum and difference of 4 and 6 give X₀=10
and X₂=−2. The remaining outputs are −2±2i, with the positive imaginary part at frequency
one.
-/

theorem fourierFourSample :
    let a : ℝ := 1
    let b : ℝ := 2
    let c : ℝ := 3
    let d : ℝ := 4
    (a+c+(b+d), (a-c,d-b), a+c-(b+d), (a-c,b-d)) =
      (10,(-2,2),-2,(-2,-2)) := by norm_num

/-!
Exercise 73.3. Recover the input from X₀=p, X₂=q and X₁=u+iv.

Hint. Separate a+c, b+d, a−c and d−b.

Solution. The sums are (p+q)/2 and (p−q)/2. The differences are u and v. Hence a,c equal
(p+q±2u)/4 respectively, while b,d equal (p−q∓2v)/4 respectively.
-/

theorem fourierFourRecover (a b c d p q u v : ℝ)
    (hp : a+b+c+d=p) (hq : a-b+c-d=q) (hu : a-c=u) (hv : d-b=v) :
    a=(p+q+2*u)/4 ∧ b=(p-q-2*v)/4 ∧
    c=(p+q-2*u)/4 ∧ d=(p-q+2*v)/4 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-!
Exercise 73.4. Verify Parseval for an arbitrary real input of length four.

Hint. The conjugate pair contributes twice the same squared modulus.

Solution. The two real frequencies contribute 2(a+c)²+2(b+d)². Adding 2(a−c)²+2(d−b)²
cancels the mixed products. The result is four times input energy.
-/

theorem fourierFourEnergy (a b c d : ℝ) :
    (a+b+c+d)^2+(a-b+c-d)^2+2*((a-c)^2+(d-b)^2) =
      4*(a^2+b^2+c^2+d^2) := by ring

/-!
Scope. The factor of two comes from the unnormalized real two-point transform.
-/

/-!
## 74. Euler stability on an eigenline

[Read chapter 74](books/LinearAlgebra.pdf#page=310)

Prerequisites. 26 · Similarity and characteristic roots • 61 · Conditioning and sensitivity.

For x′=Ax, forward Euler replaces the derivative by the forward difference over a nonzero
time step h. Solving this equation gives the update x+hAx. On an eigenline its effect is
multiplication by a scalar. Repeating the step raises that scalar to successive powers, so
the modulus determines growth or decay.

For a constant matrix the exact evolution is represented by exp(tA), the series
I+tA+t²A²/2!+⋯. Its terms in norm are bounded by those of the scalar exponential at |t|‖A‖.
Differentiating the power series on bounded intervals gives X′=AX with X(0)=I. Such an
invertible solution matrix is a fundamental matrix. Here exp(−tA) is its inverse, since
differentiating their product gives zero and the product starts at I.

On an eigenvector this series becomes exp(tμ)v. The sign of a real μ determines whether
trajectories on that line move toward zero, remain fixed or move away for increasing time. A
phase portrait records trajectories in state coordinates. For a diagonal system draw each
axis first, then combine the two scalar motions.

Implicit Euler instead solves (I−hA)y=x. For a complex mode put z=hμ. Explicit Euler is
stable in the closed disk |1+z|≤1, while implicit Euler gives the factor 1/(1−z). If Re z≤0
then |1−z|²=(1−Re z)²+(Im z)²≥1. Thus the entire left half-plane is stable for implicit
Euler, the property called A-stability.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 74.1. For μ = −4 and h = 1/4 the Euler multiplier is 1+(1/4)(−4) = 0, so the
numerical solution loses that mode after one step. The exact multiplier exp(−1) is still
positive. See Figure 74.
-/

theorem case74 :
    (1+(1/4)*(-4) : ℝ) = 0 ∧ 0 < Real.exp ((1/4)*(-4)) := by
  exact ⟨by norm_num, Real.exp_pos _⟩

/-!
Theorem 74.1. For a linear map A on a real inner product space with Av = μv, one explicit
Euler step of size h from v gives (1+hμ)v.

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
Theorem 74.2. Implicit Euler is A-stable. At every z=x+iy in the closed left half-plane the
squared modulus of its denominator is at least one.

Proof. The squared modulus is 1−2x+x²+y². The last three terms are nonnegative when x≤0.
Thus the reciprocal exists and has modulus at most one.
-/

theorem implicitEulerRegion (x y : ℝ) (hx : x ≤ 0) : 1 ≤ (1-x)^2+y^2 := by
  nlinarith [sq_nonneg x, sq_nonneg y]

/-!
### Problems
-/

/-!
Exercise 74.1. For μ = −4, which real step sizes make a nonzero mode strictly decrease in
norm?

Hint. Write the strict absolute-value inequality as simultaneous upper and lower bounds.

Solution. Require |1−4h| < 1. The two inequalities give 0 < h < 1/2. At the upper endpoint
the mode only changes sign.
-/

theorem workshop74 (h : ℝ) : |1-4*h| < 1 ↔ 0 < h ∧ h < 1/2 := by
  rw [abs_lt]
  constructor <;> rintro ⟨e,k⟩ <;> constructor <;> linarith

/-!
### Practice lab 34 · Reading an Euler stability boundary

Track x′=−4x with x(0)=1. A forward Euler step of size h multiplies the current state by
1−4h. A backward step instead solves y=x−4hy for the next value y.
-/

/-!
Exercise 74.2. At h=3/8 compute three successive forward values. How can decay coexist with
changing signs?

Hint. Evaluate the common multiplier before computing powers.

Solution. The multiplier is −1/2. Its first three powers give −1/2, 1/4 and −1/8. Each step
reverses the sign and halves the magnitude.
-/

theorem eulerAlternation :
    let m : ℝ := 1-4*(3/8)
    (m,m^2,m^3)=(-1/2,1/4,-1/8) := by norm_num

/-!
Exercise 74.3. At h=1/2 and h=3/4 compare the forward values after two steps.

Hint. A multiplier of modulus one preserves magnitude.

Solution. At the boundary the multiplier is −1 so the state returns to 1. At the larger step
it is −2, giving 4 after two steps even though the continuous mode decays.
-/

theorem eulerBoundary :
    (1-4*(1/2):ℝ)^2=1 ∧ (1-4*(3/4):ℝ)^2=4 := by norm_num

/-!
Exercise 74.4. Prove that the backward step has a multiplier strictly between zero and one
for every h>0.

Hint. Collect the two terms containing y on the same side.

Solution. The equation is (1+4h)y=x. The coefficient exceeds one, so its reciprocal lies
strictly between zero and one. In particular every positive state stays positive.
-/

theorem implicitMultiplier (h x y : ℝ) (hh : 0<h) (e : y=x-4*h*y) :
    y=x/(1+4*h) ∧ 0 < 1/(1+4*h) ∧ 1/(1+4*h) < 1 := by
  have hp : 0 < 1+4*h := by linarith
  refine ⟨(eq_div_iff hp.ne').mpr ?_, by positivity, (div_lt_iff₀ hp).mpr ?_⟩
  · linarith
  · linarith

/-!
Scope. The update is exact on one eigenline. A stability test on one line alone gives no
uniform bound on transient growth for a general matrix.
-/

/-!
## 75. Reachability, observability and the Kalman rank test

[Read chapter 75](books/LinearAlgebra.pdf#page=313)

Prerequisites. 20 · Duality and annihilators • 74 · Euler stability on an eigenline.

A discrete linear control system updates a state x to Ax+Bu from input u. Its output is Cx.
Starting at zero, two inputs reach exactly the sums ABu+Bv. A functional vanishing on all
such states detects an unreachable direction when it is nonzero. Observability instead
concerns recovering the initial state from recorded outputs.

The reachability matrix with column blocks B,AB sends the stacked inputs (v,u) to the final
two-step state. Full row rank means every target is reachable. With inputs set to zero the
observability matrix with row blocks C,CA sends the initial state to two consecutive
outputs. Full column rank means those outputs determine the state. State feedback u=Kx
changes the state matrix to A+BK, making the input a function of what the system is doing.

The Kalman rank test extends this calculation to n state coordinates. Use the n blocks
B,AB,…,Aⁿ⁻¹B for controllability, and stack C,CA,…,CAⁿ⁻¹ for observability. Each test asks
for rank n. Indeed, unrolling the recurrence from zero produces exactly the column span of
the first array. Unobservable differences are exactly the kernel of the second array.
Cayley–Hamilton expresses all later powers as combinations of the first n, so neither space
changes with further steps.

Example 75.1. Let A swap coordinates and Br = (r,0). From zero, inputs u then v give state
(u,0) and then (v,u). If the row (a,b) annihilates every final state, use inputs (0,1) and
(1,0) to get a = b = 0.
-/

theorem case75 (a b : ℝ) :
    (∀ u v : ℝ, a*v + b*u = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 1, by simpa using h 1 0⟩
  · rintro ⟨rfl,rfl⟩ u v
    simp

/-!
Theorem 75.1. For linear A,B and functional f, f annihilates all two-step states ABu+Bv from
zero iff f vanishes on both im B and im AB.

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
### Problems
-/

/-!
Exercise 75.1. The state update swaps two coordinates and the sensor reads the first
coordinate. Recover the initial state from outputs 3 and 7 with no input.

Hint. Write the two readings as Cx and CAx with C the first-coordinate projection.

Solution. Initially the sensor reads x = 3. After the swap the first coordinate equals the
old second coordinate, so y = 7. The initial state is (3,7).
-/

theorem workshop75 (v : ℝ × ℝ) :
    v.1 = 3 ∧ (Prod.swap v).1 = 7 ↔ v = (3,7) := by
  rw [Prod.ext_iff]
  rfl

/-!
### Practice lab 35 · Reaching a target in two moves

Let A(x,y)=(x,2x+y), Bu=(u,0) and C(x,y)=y. At the first move the input acts directly only
on the first coordinate.
-/

/-!
Exercise 75.2. Form the reachability matrix and calculate its rank.

Hint. Compute B1 and A(B1) in that order.

Solution. The columns (1,0) and (1,2) give determinant 2. A nonzero determinant makes the
two columns independent, so the rank is two.
-/

theorem controlRank :
    (!![1,1;0,2] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  have h : (!![1,1;0,2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    norm_num [Matrix.det_fin_two]
  simpa using Matrix.rank_of_det_ne_zero h

/-!
Exercise 75.3. Starting at zero, choose inputs u then v to reach (5,−4).

Hint. In the final state the second coordinate depends only on u.

Solution. The first state is (u,0), then (u+v,2u). Hence u=−2 and v=7. Substitution recovers
(5,−4).
-/

theorem controlTarget (u v : ℝ) :
    (u+v=5 ∧ 2*u= -4) ↔ (u= -2 ∧ v=7) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 75.4. Recover the initial state when consecutive outputs with zero input are p and
q.

Hint. The observability rows are (0,1) and (2,1).

Solution. We have y=p and 2x+y=q. Subtracting the readings gives x=(q−p)/2, proving
uniqueness.
-/

theorem sensorRecovery (x y p q : ℝ) :
    (y=p ∧ 2*x+y=q) ↔ (x=(q-p)/2 ∧ y=p) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Scope. The two-step reachable states start at zero and allow the two inputs to vary
independently.
-/

/-!
## 76. Explicit heat steps with boundary data

[Read chapter 76](books/LinearAlgebra.pdf#page=315)

Prerequisites. 65 · Sparse elimination and fill • 71 · Graph Laplacians, cuts and resistance
on a path • 74 · Euler stability on an eigenline.

On a uniform spatial grid, differences of neighboring slopes approximate a second
derivative. With step ratio r equal to diffusivity times the time step divided by squared
grid spacing, the explicit heat update adds r times x−2y+z to y. Nonnegative weights prevent
the new value exceeding the previous maximum. Boundary values have to be supplied
separately.

Dirichlet data prescribe endpoint temperatures. Use the current prescribed values in the
stencil and set the endpoints at the next time directly from the data. A source at rate f
adds Δt·f to the interior update. For a positive source the old maximum need not bound the
new temperature. Replacing the old bound M by M+Δt·f gives a bound for that node. With fixed
endpoints and no source, a steady profile has equal adjacent slopes.

Stack the m interior temperatures in u. For fixed endpoints L,R the new vector is
Tu+rLe₁+rReₘ+Δt·f. The tridiagonal matrix T has diagonal 1−2r and both neighboring diagonals
r. When m=1 both endpoint contributions reach the single interior node.

Example 76.1. For adjacent temperatures (1,5,3) take r = 1/4. The weights are 1/4, 1/2 and
1/4. The new value 1/4+5/2+3/4 = 3.5 lies below the old maximum 5. See Figure 76.
-/

theorem case76 :
    ((1/4)*1 + (1-2*(1/4))*5 + (1/4)*3 : ℝ) = 3.5 ∧
    (3.5:ℝ) < 5 := by norm_num

/-!
Theorem 76.1. If real x,y,z ≤ M and 0 ≤ r ≤ 1/2, the heat update rx+(1−2r)y+rz is at most M.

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
Theorem 76.2. The update rx+(1−2r)y+rz never exceeds a common upper bound on the three
inputs, for every real triple, exactly when 0≤r≤1/2.

Proof. Theorem 76.1 proves sufficiency. To test necessity take the upper bound zero. The
triple (−1,0,0) gives −r≤0. The triple (0,−1,0) gives 2r−1≤0. Thus the endpoints are
sharp, including the case r=1/2 in which the old center has weight zero.
-/

theorem heatStepSharp (r : ℝ) :
    (∀ x y z M : ℝ, x ≤ M → y ≤ M → z ≤ M →
      r*x + (1-2*r)*y + r*z ≤ M) ↔ 0 ≤ r ∧ r ≤ 1/2 := by
  constructor
  · intro h
    have u := h (-1) 0 0 0 (by norm_num) le_rfl le_rfl
    have v := h 0 (-1) 0 0 le_rfl (by norm_num) le_rfl
    constructor <;> linarith
  · rintro ⟨hr,hu⟩ x y z M hx hy hz
    exact heatMaximum x y z M r hx hy hz hr hu

/-!
### Problems
-/

/-!
Exercise 76.1. Show why the upper bound by the largest of three input temperatures can fail
in the heat update at r = 3/4.

Hint. Choose a cold center and make both neighbors attain the old maximum.

Solution. Take temperatures (1,0,1). The neighbors each contribute 3/4 and the center
contributes zero. The result 3/2 exceeds the old maximum 1.
-/

theorem workshop76 :
    (3/4 : ℝ)*1 + (1-2*(3/4))*0 + (3/4)*1 = 3/2 ∧ (1 : ℝ) < 3/2 := by
  norm_num

/-!
### Practice lab 36 · A three-node heat experiment

Fix the endpoints at 2 and 10. Only the center temperature y changes. Set r=1/4 and keep the
endpoints fixed after every step.
-/

/-!
Exercise 76.2. Compute two updates from y=2 without a source.

Hint. Write the center update as y/2+3.

Solution. The endpoints together contribute 3. The first update is 1+3=4 and the second is
2+3=5. The boundary entries remain 2 and 10.
-/

theorem heatPair :
    let step := fun y : ℝ => 2/4+y/2+10/4
    step 2=4 ∧ step (step 2)=5 := by norm_num

/-!
Exercise 76.3. Find the steady temperature and the decay factor of a deviation from it.

Hint. Equate y with y/2+3, then subtract the steady value from the recurrence.

Solution. The fixed point is 6, the midpoint of the two boundary values. The difference
after a step is y/2−3=(y−6)/2, so the deviation halves.
-/

theorem heatEquilibrium (y : ℝ) :
    (y=y/2+3 ↔ y=6) ∧ y/2+3-6=(y-6)/2 := by
  constructor
  · constructor <;> intro h <;> linarith
  · ring

/-!
Exercise 76.4. Now let the source add 3 each step. Find the new equilibrium and compare it
with both boundary values.

Hint. Add the source after the weighted average.

Solution. The equation becomes y=y/2+6, giving y=12. This exceeds the hotter endpoint by 2.
Internal heating changes the maximum principle.
-/

theorem heatForced (y : ℝ) :
    (y=y/2+3+3 ↔ y=12) ∧ (10:ℝ)<12 := by
  constructor
  · constructor <;> intro h <;> linarith
  · norm_num

/-!
Scope. The three nonnegative weights sum to one in the stated time-step range.
-/

/-!
## 77. Covariance, principal directions and ridge regression

[Read chapter 77](books/LinearAlgebra.pdf#page=318)

Prerequisites. 35 · Least squares and normal equations • 39 · Singular values and low rank.

Center observations by subtracting their mean. The resulting columns sum to zero. A
covariance matrix is the Gram matrix of centered columns divided by the chosen sample
normalizer. A first principal direction is a unit vector maximizing variance after
projection. Centering itself solves a least-squares problem, as the two-point computation
shows.

For n>1 observations arranged as rows of a centered matrix X, use sample covariance
XᵀX/(n−1). Projecting onto a unit vector u gives sample variance uᵀXᵀXu/(n−1). In an
orthonormal eigenbasis this is a weighted average of eigenvalues with weights the squared
coordinates of u. Its maximum is the largest eigenvalue.

Ridge regression minimizes ‖Xw−y‖²+λ‖w‖² for λ>0. Expanding along w+th shows that the linear
term in t vanishes for every h precisely when (XᵀX+λI)w=Xᵀy. The remaining quadratic
coefficient is ‖Xh‖²+λ‖h‖², strictly positive for h≠0. Thus a stationary point is the unique
minimizer.

In a singular value decomposition X=UΣVᵀ the columns of V give principal directions because
XᵀX=VΣᵀΣVᵀ. A repeated singular value permits rotations inside the corresponding subspace.
Zero singular directions give zero variance.

Example 77.1. For the observations 1 and 5, use the mean 3. The deviations −2 and 2 give
squared loss 8. Moving the center to 4 changes the deviations to −3 and 1, raising the loss
to 10. See Figure 77.
-/

theorem case77 :
    ((1+5)/2 : ℝ) = 3 ∧ ((1-3)^2+(5-3)^2 : ℝ) = 8 ∧
    ((1-4)^2+(5-4)^2 : ℝ) = 10 := by norm_num

/-!
Theorem 77.1. For real observations x,y and any center c, the squared loss equals (x−y)²
divided by 2 plus twice the squared distance from c to their mean.

Proof. Expand both expressions and collect coefficients of c. The common quadratic is
2c²−2(x+y)c+x²+y². The center penalty vanishes only at the mean.
-/

section


theorem centerPair (x y c : ℝ) : (x-c)^2 + (y-c)^2 =
    (x-y)^2 / 2 + 2*(c-(x+y)/2)^2 := by
  ring

end

/-!
Theorem 77.2. For centered real data X, a singular pair Xv=σu and Xᵀu=σv gives XᵀXv=σ²v.

Proof. Pass the first relation through the transpose, then pull the scalar outside and apply
the second relation. Dividing by the sample denominator gives the covariance eigenvalue
σ²/(n−1) for a unit right singular vector v.
-/

theorem pcaSingularPair {I J : Type} [Fintype I] [Fintype J] (X : Matrix I J ℝ)
    (v : J → ℝ) (u : I → ℝ) (s : ℝ) (h : X *ᵥ v = s • u)
    (k : Xᵀ *ᵥ u = s • v) : (Xᵀ * X) *ᵥ v = s^2 • v := by
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, k, smul_smul, pow_two]

/-!
### Problems
-/

/-!
Exercise 77.1. For centered samples ±(2,1) and a unit direction (x,y), maximize the squared
projection (2x+y)² and identify the first principal line.

Hint. Look for a square that completes (2x+y)² to five times x²+y².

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
### Practice lab 37 · Two observations and one principal line

Take observations (1,2) and (5,4). Keep the divisor n−1 for covariance. For the last task
predict the centered second coordinate from the centered first coordinate.
-/

/-!
Exercise 77.2. Find the mean and the sample covariance entries.

Hint. Subtract the mean (3,3), then sum outer products.

Solution. The deviations are (−2,−1) and (2,1). Each outer product has rows (4,2) and (2,1).
Their sum gives covariance rows (8,4) and (4,2), since n−1=1.
-/

theorem sampleCovariance :
    (((1+5)/2,(2+4)/2) : ℝ × ℝ)=(3,3) ∧
    (((-2)^2+2^2,(-2)*(-1)+2*1,(-1)^2+1^2) : ℝ × ℝ × ℝ)=(8,4,2) := by
  norm_num

/-!
Exercise 77.3. Check the actions on (2,1) and (1,−2). Which direction explains all the
variance?

Hint. One of the candidate directions is perpendicular to both centered observations.

Solution. The outputs are (20,10) and (0,0). Thus the first line has eigenvalue 10 and the
second zero. Normalizing (2,1) gives a first principal direction accounting for all
variance.
-/

theorem principalPair :
    let C := fun a b : ℝ => (8*a+4*b,4*a+2*b)
    C 2 1=(20,10) ∧ C 1 (-2)=(0,0) := by norm_num

/-!
Exercise 77.4. With no intercept and penalty 2w², find the ridge slope and the minimum
objective.

Hint. Both squared prediction errors equal (2w−1)².

Solution. The full objective is 10w²−8w+2=10(w−2/5)²+2/5. Its minimum 2/5 occurs only at
w=2/5. The penalty shrinks the unpenalized slope 1/2.
-/

theorem ridgeSlope (w : ℝ) :
    2*(2*w-1)^2+2*w^2 ≥ 2/5 ∧
    (2*(2*w-1)^2+2*w^2=2/5 ↔ w=2/5) := by
  constructor
  · nlinarith [sq_nonneg (w-2/5)]
  · constructor
    · intro h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (w-2/5)^2=0))
    · intro h
      rw [h]
      norm_num

/-!
Scope. The identity compares the two-sample loss with its value at the mean, for every real
center.
-/

/-!
## 78. Dual bounds in linear and semidefinite optimization

[Read chapter 78](books/LinearAlgebra.pdf#page=321)

Prerequisites. 24 · Trace and cyclic symmetry • 38 · Quadratic forms and positivity.

A convex set contains the segment between any two members. A semidefinite program optimizes
a linear objective subject to affine restrictions and a positive semidefinite constraint. To
certify a lower bound, express the excess above it as a trace of a positive semidefinite
matrix. Such a trace is nonnegative because each diagonal entry is a quadratic form on a
coordinate vector.

For a maximization problem the dual seeks the smallest certified upper bound. In the
semidefinite form maximize tr(CX) with X positive semidefinite and tr(AᵢX)=bᵢ, using real
symmetric data. Choose weights yᵢ so S=∑yᵢAᵢ−C is positive semidefinite. The objective gap
∑yᵢbᵢ−tr(CX) equals tr(SX). Factor X=RRᵀ using its orthonormal eigenbasis and square roots
of its nonnegative eigenvalues. Cyclicity makes the gap tr(RᵀSR)≥0.

The dual minimizes ∑yᵢbᵢ subject to that constraint on S. If a feasible pair has tr(SX)=0,
the objectives agree and both are optimal. This zero-gap condition is complementary
slackness. Linear inequalities give a scalar version in which every nonnegative multiplier
times the corresponding slack must vanish.

Example 78.1. For C = diag(2,5) and t = 2, the difference C−tI is diag(0,3). With row B =
(3,1), the energy is 2·3²+5·1² = 23. The lower bound is twice the squared length, or 20, and
the gap equals the contribution 3·1².
-/

theorem case78 :
    (2*3^2+5*1^2 : ℝ) = 23 ∧ (2*(3^2+1^2) : ℝ) = 20 ∧
    (23-20 : ℝ) = 3*1^2 ∧ (20:ℝ) ≤ 23 := by norm_num

/-!
Theorem 78.1. For real square C with C−tI positive semidefinite and real B of compatible
size, tr(BCBᵀ) ≥ t tr(BBᵀ).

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
Theorem 78.2. Weak duality. If M is the dual weighted sum of the constraint matrices, M−C is
positive semidefinite and X=RRᵀ is primal feasible, then tr(CX)≤tr(MX). The right side
equals the dual objective.

Proof. Cycle the difference of the traces to tr(Rᵀ(M−C)R). This matrix is positive
semidefinite by congruence, so its trace is nonnegative. Substituting tr(AᵢX)=bᵢ evaluates
the upper bound.
-/

theorem weakDualTrace {I : Type} [Fintype I] (M C R : Matrix I I ℝ)
    (h : (M-C).PosSemidef) :
    (C * (R * Rᵀ)).trace ≤ (M * (R * Rᵀ)).trace := by
  have g := (h.conjTranspose_mul_mul_same R).trace_nonneg
  rw [Matrix.trace_mul_comm] at g
  rw [Matrix.trace_mul_comm C, Matrix.trace_mul_comm M]
  simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg,
    Matrix.mul_assoc] using g

/-!
### Problems
-/

/-!
Exercise 78.1. For C = diag(2,5), which unit rows B = (x,y) attain the lower bound BCBᵀ = 2?

Hint. Use the unit constraint to eliminate x². Identify when the remaining square vanishes.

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
### Practice lab 38 · A diagonal semidefinite certificate

Maximize 3x+2y subject to the diagonal matrix with entries 4−x−y, 2−x, x, y being positive
semidefinite. This means x+y≤4, x≤2 and x,y≥0. Pairing this matrix with a diagonal matrix of
nonnegative weights gives a nonnegative trace. Use weights (2,1,0,0) to identify a bound.
-/

/-!
Exercise 78.2. Construct a dual bound using both upper constraints.

Hint. Match the coefficient of y first, then the coefficient of x.

Solution. Twice the first inequality plus the second gives 3x+2y≤10. The weights 2 and 1
provide the certificate.
-/

theorem dualWeights (x y : ℝ) (h : x+y≤4) (k : x≤2) : 3*x+2*y≤10 := by
  linarith

/-!
Exercise 78.3. Exhibit a feasible point attaining the bound.

Hint. Both weights are positive. Try making both constraints tight.

Solution. The equations x=2 and x+y=4 give (2,2), which is nonnegative. Its value is 6+4=10,
so the upper bound is sharp.
-/

theorem primalWitness :
    ∃ x y : ℝ, 0≤x ∧ 0≤y ∧ x+y≤4 ∧ x≤2 ∧ 3*x+2*y=10 := by
  exact ⟨2,2,by norm_num⟩

/-!
Exercise 78.4. Show that every optimizer has those same coordinates.

Hint. Express the gap as a sum of the two slacks with their dual weights.

Solution. The identity 10−3x−2y=2(4−x−y)+(2−x) forces both nonnegative terms to vanish at
equality. Thus x=2 and y=2.
-/

theorem activeConstraints (x y : ℝ) (h : x+y≤4) (k : x≤2)
    (e : 3*x+2*y=10) : x=2 ∧ y=2 := by
  constructor <;> linarith

/-!
Scope. A positive semidefinite difference yields a trace lower bound under rectangular
congruence.
-/

/-!
## 79. Qubit density matrices and the partial trace

[Read chapter 79](books/LinearAlgebra.pdf#page=324)

Prerequisites. 24 · Trace and cyclic symmetry • 36 · Adjoints and unitary maps • 38 ·
Quadratic forms and positivity.

A density matrix is positive semidefinite with trace one over the complex numbers. Its
diagonal in an orthonormal measurement basis gives the probabilities of the basis outcomes.
A unitary change ρ ↦ UρUᴴ transports states and preserves the trace. Purity is the trace of
the square and can distinguish states with the same trace.

A quantum channel is a linear map on matrices that preserves trace and is completely
positive. Complete positivity requires positivity even after extending the map by the
identity on an arbitrary auxiliary system. One construction sends ρ to ∑KⱼρKⱼᴴ with
∑KⱼᴴKⱼ=I. Cyclicity of trace proves trace preservation. Each summand is a congruence, and
replacing Kⱼ by I⊗Kⱼ gives the same positivity argument on the larger system.

For a pair of qubits index the computational basis by 00,01,10,11. To retain only the first
qubit, sum entries with equal second index. The entry at (i,k) of the reduced state is
ρᵢ₀,ₖ₀+ρᵢ₁,ₖ₁. This partial trace is itself a channel. Its two K matrices select coordinates
(00,10) and (01,11), respectively, and their two coordinate projectors sum to I.

A Hermitian trace-one qubit matrix has rows (1+z,x−iy) and (x+iy,1−z), all divided by two,
for real x,y,z. Its determinant is (1−x²−y²−z²)/4. Since the eigenvalues are real and sum to
one, nonnegative determinant is equivalent to positivity in the semidefinite sense. The
allowed triples form the Bloch ball. Its sphere consists of rank-one states, including
(1,0,0), whose matrix has every entry 1/2.

Example 79.1. The state diag(0.7,0.3) has nonnegative entries summing to one on the
diagonal. Swapping the two levels conjugates it to diag(0.3,0.7). The trace stays one while
the two outcome probabilities exchange places. See Figure 79.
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
Theorem 79.1. For a complex matrix U with UᴴU = I and compatible square ρ, tr(UρUᴴ) = tr(ρ).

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
Theorem 79.2. For real Bloch coordinates (x,y,z), the determinant of the trace-one matrix
above is nonnegative exactly inside or on the unit ball.

Proof. The product of the diagonal entries gives (1−z²)/4, while the product of the
conjugate off-diagonal entries is (x²+y²)/4. Multiply their difference by four and
rearrange.
-/

theorem blochPositivity (x y z : ℝ) :
    0 ≤ ((1+z)/2)*((1-z)/2) - (x^2+y^2)/4 ↔
      x^2+y^2+z^2 ≤ 1 := by
  constructor <;> intro h <;> linarith

/-!
### Problems
-/

/-!
Exercise 79.1. For diag(2,−1), compute the trace and the quadratic form on the second
coordinate vector. Can it be a density matrix?

Hint. Test the form on a basis vector supported at a negative diagonal entry.

Solution. The trace is 2−1 = 1 but the form at (0,1) is 2·0²−1² = −1. A density matrix must
be positive semidefinite.
-/

theorem workshop79 :
    (2 : ℝ) + (-1) = 1 ∧ (2 : ℝ)*0^2 - 1^2 < 0 := by norm_num

/-!
### Practice lab 39 · One qubit of a Bell pair

The vector (1,0,0,1)/√2 defines a pure state by its outer product with its conjugate
transpose. The resulting 4×4 matrix has value 1/2 at its four corners and zero elsewhere.
-/

/-!
Exercise 79.2. Compute the partial trace over the second qubit. What happened to the nonzero
off-diagonal entries?

Hint. For the reduced upper-right entry use positions (00,10) and (01,11).

Solution. The diagonal sums are 1/2+0 and 0+1/2. Both off-diagonal sums vanish. The corners
(00,11) and (11,00) have unequal second indices and are omitted. The reduced matrix is I/2.
-/

theorem bellMarginal :
    let R : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1/2,0,0,1/2; 0,0,0,0; 0,0,0,0; 1/2,0,0,1/2]
    (R 0 0+R 1 1, R 0 2+R 1 3, R 2 0+R 3 1, R 2 2+R 3 3) =
      (1/2,0,0,1/2) := by norm_num

/-!
Exercise 79.3. Compare the global and reduced purities by summing squared entries.

Hint. For a real symmetric matrix R, tr(R²)=∑ᵢⱼ Rᵢⱼ².

Solution. Four terms of size 1/4 give global purity 1. Two such terms give reduced purity
1/2. Access to just one qubit can therefore turn a pure state into a mixed one.
-/

theorem bellPurities :
    4*((1:ℝ)/2)^2=1 ∧ 2*((1:ℝ)/2)^2=1/2 := by norm_num

/-!
Exercise 79.4. Dephasing removes both off-diagonal entries of a real symmetric qubit state
with rows (a,b) and (b,1−a). Find the loss of purity. When is it zero?

Hint. Only the two removed entries can affect the sum of squares.

Solution. The trace remains a+(1−a)=1. Subtraction leaves 2b². This is nonnegative, and
vanishes exactly for b=0, when the state is already diagonal.
-/

theorem qubitDephasing (a b : ℝ) :
    a+(1-a)=1 ∧ (a^2+2*b^2+(1-a)^2)-(a^2+(1-a)^2)=2*b^2 ∧
    0 ≤ 2*b^2 ∧ (2*b^2=0 ↔ b=0) := by
  refine ⟨by ring, by ring, by positivity, ?_⟩
  simp

/-!
Scope. A complex isometry preserves trace even when the matrix being transformed fails
positivity.
-/

/-!
## 80. Reverse differentiation of layers and scalar losses

[Read chapter 80](books/LinearAlgebra.pdf#page=327)

Prerequisites. 20 · Duality and annihilators • 36 · Adjoints and unitary maps • 77 ·
Covariance, principal directions and ridge regression.

A linear layer sends x to Ax. If a change h produces output change Ah, an output sensitivity
g assigns it the scalar gᵀAh. This equals (Aᵀg)ᵀh, identifying the sensitivity on the input.
A composition sends perturbations forward in one order and sensitivities backward in the
reverse order. No inverse matrix is needed.

For trainable W and y=Wx a perturbation E of the weights produces Ex. The linear part of the
change in loss is gᵀEx=∑ᵢⱼ gᵢxⱼEᵢⱼ. With the entrywise inner product the weight gradient is
the outer product gxᵀ. A bias has gradient g. When a variable feeds several branches, the
sums of their first-order loss changes give the sum of their returning gradients.

A low-rank adapter adds UVx to a frozen Wx. Save Vx during the forward pass. The returning
sensitivity for that intermediate vector is Uᵀg, so the two trainable gradients are g(Vx)ᵀ
and (Uᵀg)xᵀ. In attention, the same transpose rule applies to the value matrix while holding
attention weights fixed. Differentiating those weights requires a separate derivative of the
normalization.

For z=Wx+b and a differentiable entrywise activation yᵢ=φ(zᵢ), take the scalar loss
L=‖y−t‖²/2. The differential is ∑ᵢ(yᵢ−tᵢ)φ′(zᵢ) dzᵢ. Thus the returning gradient at z has
entries gᵢ=(yᵢ−tᵢ)φ′(zᵢ), and the input gradient is Wᵀg. For φ(z)=z² and z=3 with target 5,
the returning scalar is (9−5)·6=24.

Example 80.1. Suppose B swaps the input coordinates and A is the row (2,3). An output
sensitivity of 4 becomes (8,12) under Aᵀ, then (12,8) under Bᵀ. Its action on (x,y) is
12x+8y = 4(2y+3x). See Figure 80.
-/

theorem case80 (x y : ℝ) :
    ((2:ℝ)*4,(3:ℝ)*4) = (8,12) ∧
    Prod.swap ((8,12) : ℝ × ℝ) = (12,8) ∧
    12*x+8*y = 4*(2*y+3*x) := by
  exact ⟨by norm_num, rfl, by ring⟩

/-!
Theorem 80.1. For real matrices A,B and output sensitivity g of compatible sizes, (AB)ᵀg =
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
### Problems
-/

/-!
Exercise 80.1. A maps 16 features to 4 outputs and B maps 128 inputs to 16 features. Give
both reverse shapes.

Hint. The transpose of a matrix with m outputs and n inputs sends an m-vector to an
n-vector.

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
### Practice lab 40 · Backpropagating through a rectangular layer

Take W with rows (1,−2,0) and (3,1,4). The input is (2,1,−1). The sensitivity arriving from
the loss is g=(2,−1). For the reverse pass consider variations in the input and in W
separately.
-/

/-!
Exercise 80.2. Compute both the forward output and the returning input sensitivity.

Hint. Use rows for the forward pass and columns for the reverse pass.

Solution. The forward dot products give 2−2=0 and 6+1−4=3. Taking twice the first row minus
the second gives Wᵀg=(−1,−5,−4).
-/

theorem layerForwardReverse :
    let W : Matrix (Fin 2) (Fin 3) ℝ := !![1,-2,0;3,1,4]
    W *ᵥ ![2,1,-1] = ![0,3] ∧ Wᵀ *ᵥ ![2,-1] = ![-1,-5,-4] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_succ]

/-!
Exercise 80.3. Check the reverse result for every input perturbation (u,v,w).

Hint. Evaluate the scalar gᵀW(u,v,w) directly.

Solution. Twice the first change minus the second is 2(u−2v)−(3u+v+4w)=−u−5v−4w. Its
coefficients recover all three entries of the input gradient.
-/

theorem layerDirectional (u v w : ℝ) :
    2*(u-2*v)-(3*u+v+4*w) = -u-5*v-4*w := by ring

/-!
Exercise 80.4. If the weight perturbation has rows (a,b,c) and (d,e,f), determine the six
gradient entries.

Hint. Keep the input fixed and expand gᵀEx.

Solution. The first row contributes 2(2a+b−c), the second −(2d+e−f). The coefficient rows
(4,2,−2) and (−2,−1,1) make up gxᵀ.
-/

theorem layerWeights (a b c d e f : ℝ) :
    2*(2*a+b-c)-(2*d+e-f) = 4*a+2*b-2*c-2*d-e+f := by ring

/-!
Scope. Two real linear layers propagate a sensitivity by successive transposes in reverse
order.
-/

/-!
## 81. Finite fields and decoding a parity code

[Read chapter 81](books/LinearAlgebra.pdf#page=330)

Part 9 · Discrete and exact methods. Exact computation depends on the permitted scalars. A
field permits division by nonzero pivots. A ring may instead require a divisibility
argument. We also replace matrix entries by the dimensions of images and use those
dimensions to distinguish systems of maps.

Prerequisites. 14 · Bases and coordinate maps • 17 · Rank and nullity.

A finite field has finitely many elements. In the binary field, 1+1=0. A linear block code
of length n is a subspace of the coordinate space of length n. Each row of a generator
matrix is a word, and their combinations give all words. A parity check is a row vanishing
on the code. Hamming distance counts the positions where two words differ.

For prime p the residue classes modulo p form a field. Given a monic irreducible polynomial
f of degree r≥1 over that field, take polynomials modulo f. Each residue has a unique
remainder of degree below r, hence pʳ choices. For a nonzero remainder g the Euclidean
algorithm gives ug+vf=1, so the class of u inverts g. For instance X²+X+1 has no binary
root. Being quadratic it is irreducible, and the quotient gives four elements 0,1,α,1+α with
α²=α+1.

There is also a direct existence argument using splitting fields. Start with X^(pʳ)−X.
Adjoin a root of any nonlinear irreducible factor by the preceding quotient construction.
Repeating until the polynomial splits takes finitely many steps because each step adds a
linear factor. Its derivative is −1, so the pʳ roots are distinct. Raising to the power p
respects sums in characteristic p by the binomial theorem and respects products. Iterating r
times shows that the roots form a field, since sums, differences, products and inverses of
nonzero fixed elements remain fixed.

Example 81.1. Encode a pair of bits (u,v) as (u,v,u+v) over the binary field. The first two
bits recover the input and the three bits sum to zero. The words are 000, 011, 101 and 110.
-/

theorem case81 (u v : ZMod 2) :
    u+v+(u+v) = 0 ∧
    ((u,v,u+v) = (0,0,0) ∨ (u,v,u+v) = (0,1,1) ∨
     (u,v,u+v) = (1,0,1) ∨ (u,v,u+v) = (1,1,0)) := by
  revert u v
  decide

/-!
Theorem 81.1. A finite vector space over a field with q elements has qᵏ elements when its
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
Theorem 81.2. In a nonzero linear code the minimum Hamming distance equals the minimum
weight of a nonzero codeword.

Proof. Weight counts nonzero coordinates. Distance counts positions where two words differ
and hence equals the weight of their difference. All differences of distinct codewords lie
in the code and are nonzero. Every nonzero word occurs as its own difference with zero. Thus
both minima range over exactly the same weights.
-/

theorem codeDistanceWeights {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (C : Submodule K V) (w : V → ℕ) (d : ℕ) :
    (∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ w (x-y) = d) ↔
      ∃ z ∈ C, z ≠ 0 ∧ w z = d := by
  constructor
  · rintro ⟨x,hx,y,hy,h,e⟩
    exact ⟨x-y,C.sub_mem hx hy,sub_ne_zero.mpr h,e⟩
  · rintro ⟨z,hz,h,e⟩
    exact ⟨z,hz,0,C.zero_mem,h,by simpa using e⟩

/-!
### Problems
-/

/-!
Exercise 81.1. For a ternary word of length five with coordinate sum zero, prove uniqueness
of the final symbol and count the choices for the first four.

Hint. Fix the first four symbols. The fifth must cancel their sum in the ternary field.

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
### Practice lab 41 · Decoding with one check bit

Write a binary codeword as (u,v,u+v), with all operations modulo two. An erasure tells us
which position is missing. A bit flip changes a symbol without identifying its position.
-/

/-!
Exercise 81.2. If the second bit is erased, recover it from the first bit u and parity bit
w. Prove uniqueness.

Hint. Use u+u=0.

Solution. From u+v=w add u to both sides to get v=u+w. Conversely u+(u+w)=w. Thus the
missing bit has exactly one possible value.
-/

theorem binaryErasure (u v w : ZMod 2) :
    u+v=w ↔ v=u+w := by
  revert u v w
  decide

/-!
Exercise 81.3. Verify that adding one to any single bit always changes the parity check from
zero to one.

Hint. The check adds all three coordinates.

Solution. A valid word sums to zero. A change in one position adds precisely one to the
total, regardless of which position changed.
-/

theorem binarySyndrome (u v : ZMod 2) :
    (u+1)+v+(u+v)=1 ∧ u+(v+1)+(u+v)=1 ∧ u+v+(u+v+1)=1 := by
  revert u v
  decide

/-!
Exercise 81.4. The received word is 100. Could a single unknown bit flip have produced it
from different codewords?

Hint. Try changing the first bit back, then the second.

Solution. The codewords 000 and 110 are distinct and both valid. Changing bit one of 000 or
bit two of 110 gives 100. The syndrome detects corruption but cannot locate it uniquely.
-/

theorem binaryAmbiguity :
    let encode := fun u v : ZMod 2 => (u,v,u+v)
    encode 0 0 ≠ encode 1 1 ∧
    (0+1,0,0+0) = ((1,0,0) : ZMod 2 × ZMod 2 × ZMod 2) ∧
    (1,1+1,1+1) = ((1,0,0) : ZMod 2 × ZMod 2 × ZMod 2) := by
  decide

/-!
Scope. The cardinality formula needs a finite field and a finite vector space over it.
-/

/-!
## 82. Matroid exchange, circuits and representability

[Read chapter 82](books/LinearAlgebra.pdf#page=333)

Prerequisites. 13 · Independence and exchange • 15 · Sums and direct decompositions.

A representable matroid assigns vectors to a finite set of labels and records which
subfamilies are independent. A circuit is a minimal dependent family. The rank of a set of
labels is the dimension of their span. Its closure adds all labels whose vectors already lie
there. Different labels may stand for proportional vectors, so intersecting sets can lose
information about intersecting spans.

Abstractly a matroid on a finite ground set specifies independent subsets. The empty set is
independent, every subset of an independent set is independent, and if I,J are independent
with |I|<|J| then some element of J outside I can be added to I while retaining
independence. Maximal independent sets are bases. In a graph, sets of edges containing no
cycle give the independent sets.

The Vámos matroid gives a boundary of vector representation. Group eight labels into four
pairs A,B,C,D. Declare every set of size at most three independent. The bases are the
four-element sets except AB, AC, AD, BC, BD, where juxtaposition denotes union. Any two
excluded sets meet in at most two labels. Thus an independent triple has at most one
forbidden extension. If a larger independent set supplies only one possible new element it
already contains that triple, so the extension works. This checks exchange, since smaller
sets extend automatically.

Suppose vectors represented these rules. Write A,B,C,D also for the resulting planes. A and
B span dimension three, so their intersection is a line. Each of C and D intersects A and B
in lines. The two lines in C must coincide, since otherwise C lies in A+B, contradicting
rank four for ABC. The same holds for D. Thus C and D both contain the line A∩B,
contradicting rank four for CD. No choice of field can remove this obstruction.

For vector columns, the empty family has no nontrivial relation. A relation in a subset
extends by zero to the full family, proving heredity. If every element of J lay in the span
of I, independence would give |J|≤dim span I=|I|. Thus when J is larger, some column of J
lies outside that span and extends I independently. These are the three independence axioms.

Example 82.1. In the real plane take S = \{e₁\} and T = \{2e₁\}. The vectors are different,
so the sets do not intersect. Each line contains the other generator since e₁ = (1/2)(2e₁).
The union has rank one and the empty intersection has rank zero, giving 1+0 < 1+1.
-/

theorem case82 :
    let u : ℝ × ℝ := (1,0)
    let v : ℝ × ℝ := (2,0)
    u ≠ v ∧ v = (2 : ℝ) • u ∧ u = (1/2 : ℝ) • v ∧
    (1+0 : ℕ) < 1+1 := by
  norm_num [Prod.ext_iff]

/-!
Theorem 82.1. For sets S,T in a finite-dimensional vector space, let r(S) be the dimension
of its span. Then r(S∪T) + r(S∩T) ≤ r(S) + r(T).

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
### Problems
-/

/-!
Exercise 82.1. For the independent coordinate vectors indexed by 1,2,3 compare the ranks of
the subsets indexed by S = \{1,2\} and T = \{2,3\}, their union and intersection.

Hint. Count the coordinate vectors in the union and the intersection. Compare their total
with the two individual counts.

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
### Practice lab 42 · Circuits in a triangle

Orient a triangle cyclically. The incidence column of an edge records −1 at its tail and 1
at its head. Delete the last row, giving columns a=(−1,1), b=(0,−1) and c=(1,0). The omitted
entry is determined by the other two.
-/

/-!
Exercise 82.2. Show that traversing the three edges gives a dependence.

Hint. At each vertex compare the incoming and outgoing contributions.

Solution. Each retained coordinate has one contribution of each sign. Hence a+b+c=0 with all
three coefficients equal to 1.
-/

theorem triangleCycle :
    ((-1,1) : ℝ × ℝ)+(0,-1)+(1,0)=0 := by
  norm_num [Prod.ext_iff]

/-!
Exercise 82.3. Check all two-edge bases and deduce that the full set is a circuit.

Hint. Use determinants for the ordered pairs (a,b), (b,c) and (c,a).

Solution. Each cyclic pair has determinant one. Thus all three pairs are bases of the plane.
Every proper subset is independent and the dependence found above is minimal.
-/

theorem triangleBases :
    (!![-1,0;1,-1] : Matrix (Fin 2) (Fin 2) ℝ).det=1 ∧
    (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℝ).det=1 ∧
    (!![1,-1;0,1] : Matrix (Fin 2) (Fin 2) ℝ).det=1 := by
  norm_num [Matrix.det_fin_two]

/-!
Exercise 82.4. Express c in the basis (a,b) and prove the coefficients unique.

Hint. Compare both coordinates of ua+vb=c.

Solution. The first coordinate forces −u=1 and the second gives u−v=0. Thus u=v=−1. This is
precisely the circuit relation solved for the remaining edge.
-/

theorem triangleCoordinates (u v : ℝ) :
    (-u=1 ∧ u-v=0) ↔ (u= -1 ∧ v= -1) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Scope. The rank of a set means the dimension of its span.
-/

/-!
## 83. Bareiss elimination and exact division

[Read chapter 83](books/LinearAlgebra.pdf#page=335)

Prerequisites. 9 · Triangular systems and LU • 23 · Minors and the adjugate • 42 · Integer
row operations and Smith factors.

In an integral domain nonzero factors can be cancelled. Fraction-free elimination forms
cross products before dividing by the previous pivot. A minor identity explains the exact
division in a three-row calculation. If that pivot vanishes, reorder before using the
division. The polynomial identity itself still holds.

Begin with the previous pivot d=1. At column k choose a nonzero pivot p in position (k,k),
swapping rows if necessary and recording the determinant sign. If no such pivot exists in
the active column, the square determinant is zero. For each i,j>k replace the trailing entry
aᵢⱼ by (p aᵢⱼ−aᵢₖaₖⱼ)/d using the values before this step. Clear the entries below p and
then set d=p. Stop when one trailing entry remains. It gives the determinant after
accounting for the swap signs.

Why are the divisions exact for integer input? After k eliminations an active entry equals
the minor bordered around the first k pivot rows and columns by its own row and column.
Initially this just says that a one-entry minor is the entry itself. For the induction, take
the common preceding pivot block of determinant d and work over the fraction field.
Eliminating that block leaves a two-by-two Schur complement. Each of its entries is the
corresponding one-row bordered minor divided by d, by block triangular factorization. The
two-row bordered minor is d times the determinant of that complement, exactly the update
above. The new entry is therefore again an integer minor. The displayed theorem checks the
first nontrivial division directly.

More generally, let P be a leading block with nonzero determinant d in a square matrix A
over an integral domain. Suppose r≥1 rows and columns remain, and collect the one-row,
one-column bordered determinants into M. Sylvester’s identity is det M=d^(r−1) det A. Indeed
the Schur complement S over the fraction field satisfies M=dS and det A=d det S. Taking
determinants gives the claim back in the original domain. The case r=2 supplies every exact
Bareiss division.

Example 83.1. Start with rows (2,1,1),(3,2,4),(1,0,2). The four minors sharing the
upper-left pivot give rows (1,5),(−1,3). Their determinant is 1·3−5·(−1) = 8. Dividing by
the pivot 2 gives the original determinant 4.
-/

theorem case83 :
    (2*2-1*3 : ℤ) = 1 ∧ (2*4-1*3 : ℤ) = 5 ∧
    (2*0-1*1 : ℤ) = -1 ∧ (2*2-1*1 : ℤ) = 3 ∧
    (1*3-5*(-1) : ℤ) = 2*4 ∧
    (!![2,1,1;3,2,4;1,0,2] : Matrix (Fin 3) (Fin 3) ℤ).det = 4 := by
  norm_num [Matrix.det_fin_three]

/-!
Theorem 83.1. Take a 3×3 matrix over a commutative ring with rows (a,b,c),(d,e,f),(g,h,i).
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
### Problems
-/

/-!
Exercise 83.1. Compute the determinant with rows (2,1,0),(1,3,1),(0,1,2) by condensation.

Hint. Keep the factor from the first pivot. The final two-by-two determinant must be divided
by it.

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
### Practice lab 43 · Elimination with a nonunit previous pivot

Work over the integers with rows (3,1,2), (2,2,1) and (1,0,4). Keep the previous pivot
separate from the current multiplier.
-/

/-!
Exercise 83.2. Carry out the first condensation.

Hint. For each trailing position use three times that entry minus its column and row cross
product.

Solution. The new entries are 6−2=4, 3−4=−1, 0−1=−1 and 12−2=10. At this step the
denominator is one.
-/

theorem bareissFirst :
    ((3*2-2*1,3*1-2*2,3*0-1*1,3*4-1*2) : ℤ × ℤ × ℤ × ℤ) =
      (4,-1,-1,10) := by norm_num

/-!
Exercise 83.3. Verify exact divisibility and compute the final entry.

Hint. The new pivot is 4 but the denominator is 3.

Solution. The numerator is 4·10−(−1)(−1)=39. Since 39=3·13, division has zero remainder and
yields 13.
-/

theorem bareissLast :
    let m : ℤ := 4*10-(-1)*(-1)
    m%3=0 ∧ m/3=13 := by decide

/-!
Exercise 83.4. Check the answer independently by expansion along the first row.

Hint. Use signs plus, minus, plus.

Solution. The three cofactors give 3·8−1·7+2·(−2)=13. Without the previous-pivot division
the result would have been three times too large.
-/

theorem bareissCrossCheck :
    (!![3,1,2;2,2,1;1,0,4] : Matrix (Fin 3) (Fin 3) ℤ).det=13 := by
  norm_num [Matrix.det_fin_three]

/-!
Scope. The expanded three-by-three identity holds over any commutative ring, including at a
zero pivot.
-/

/-!
## 84. Exactness, chain complexes and homology

[Read chapter 84](books/LinearAlgebra.pdf#page=337)

Prerequisites. 17 · Rank and nullity • 19 · Quotients and exactness.

A chain complex consists of consecutive boundary maps whose composites vanish. At a given
space the cycles are the kernel of the outgoing map and the boundaries form the incoming
image. Homology is the quotient of cycles by boundaries. Its dimension measures what the
image misses. Exactness means the quotient is zero.

For abelian groups the same definitions use subgroups. To test exactness of an incoming map
d followed by e, show e(d(x))=0 for all x. Then start with an arbitrary y killed by e and
construct x with d(x)=y. The second step proves that every cycle is a boundary. At an
endpoint adjacent to zero this criterion becomes injectivity or surjectivity.

Example 84.1. With f(t) = (t,0,0) and g(x,y,z) = z, every image of f is killed by g. A cycle
has z = 0 and decomposes as (x,0,0)+(0,y,0). Modulo the image of f only y remains, giving a
one-dimensional homology space. See Figure 84.
-/

theorem case84 (x y z : ℝ) :
    z = 0 ↔ ∃ a b : ℝ, (x,y,z) = (a,0,0) + (0,b,0) := by
  constructor
  · intro h
    exact ⟨x,y,by simp [h]⟩
  · rintro ⟨a,b,h⟩
    simpa using congrArg (fun p => p.2.2) h

/-!
Theorem 84.1. If f maps U to V and g maps V to W linearly, V is finite-dimensional and gf =
0, then rank f + rank g ≤ dim V.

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
Theorem 84.2. Let f and g be consecutive maps through a finite-dimensional V with gf=0. For
boundaries B=im f inside ker g, homology has dimension dim V−rank f−rank g.

Proof. The quotient dimension formula gives dim H+dim B=dim ker g. Add rank g and use
rank–nullity at V. Writing the formula additively also avoids truncated subtraction.
-/

theorem homologyDimension {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (g : V →ₗ[K] W)
    (B : Submodule K (LinearMap.ker g)) :
    finrank K ((LinearMap.ker g) ⧸ B) + finrank K B +
      finrank K (LinearMap.range g) = finrank K V := by
  rw [B.finrank_quotient_add_finrank, add_comm, g.finrank_range_add_finrank_ker]

/-!
### Problems
-/

/-!
Exercise 84.1. On a nine-dimensional real vector space let endomorphisms f and g have ranks
four and five and zero composite gf. Is the complex exact at the middle term?

Hint. Use rank–nullity to compute the dimension of the kernel of g. Compare it with the
known subspace im f.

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
### Practice lab 44 · An exact sequence of abelian groups

Consider 0 → ℤ → ℤ → ℤ/2ℤ → 0. The first nontrivial arrow doubles an integer. The second
sends an integer to its residue modulo two, represented by the remainder 0 or 1.
-/

/-!
Exercise 84.2. Prove exactness at the first copy of ℤ.

Hint. Only zero comes from the zero group.

Solution. The equation 2x=0 forces x=0 in the integers. Conversely doubling zero gives zero.
Thus the kernel equals the incoming image.
-/

theorem doubleKernel (x : ℤ) : 2*x=0 ↔ x=0 := by omega

/-!
Exercise 84.3. Show that the image of doubling is exactly the kernel of the residue map.

Hint. Divide an arbitrary integer n by 2 with remainder, allowing negative n.

Solution. If n=2k the remainder vanishes. Conversely zero remainder gives n=2(n/2),
constructing the required preimage.
-/

theorem parityExact (n : ℤ) : (∃ k : ℤ, 2*k=n) ↔ n%2=0 := by
  constructor
  · rintro ⟨k,rfl⟩
    omega
  · intro h
    exact ⟨n/2, by omega⟩

/-!
Exercise 84.4. Check exactness at the last nonzero group.

Hint. Use the canonical representative of a residue.

Solution. Every residue is killed by the zero map. Each representative r with 0≤r<2 is the
image of r itself, since taking its remainder leaves it unchanged. The quotient of cycles by
boundaries is trivial here as well.
-/

theorem paritySurjective (r : ℤ) (h : 0≤r) (k : r<2) :
    ∃ n : ℤ, n%2=r := by
  exact ⟨r, by omega⟩

/-!
Scope. A vanishing composite gives a rank bound.
-/

/-!
## 85. Harmonic representatives in finite chain complexes

[Read chapter 85](books/LinearAlgebra.pdf#page=339)

Prerequisites. 58 · Hilbert spaces, adjoints and representation • 71 · Graph Laplacians,
cuts and resistance on a path • 84 · Exactness, chain complexes and homology.

With consecutive maps B and A, the two operators A∗A and BB∗ measure outgoing and incoming
components. Their sum is the Hodge Laplacian. A vector it kills is harmonic. For AB=0 in
finite dimension, the incoming image lies inside the cycles. Its orthogonal complement
within those cycles gives a unique representative of each homology class, by orthogonal
projection.

Write H for the middle space. In finite dimension the hypothesis AB=0 implies im B⊆ker A.
Split H orthogonally into ker A and its perpendicular complement im A∗. Indeed a vector is
perpendicular to im A∗ precisely when A kills it, by the adjoint identity. Within ker A
split off im B by orthogonal projection. Its remaining part consists of cycles killed by B∗.
We obtain the mutually orthogonal pieces im B, ker A∩ker B∗ and im A∗.

Every cycle differs from its harmonic part by a boundary, and a harmonic boundary must be
zero because it is perpendicular to itself. This proves existence and uniqueness of a
harmonic representative. In contrast the kernel test below works for arbitrary bounded maps
with the indicated domains, even without AB=0.

Example 85.1. Let A(x,y,z) = z and B(t) = (t,0,0). The adjoints respectively insert a last
coordinate and select the first. Thus A∗A+BB∗ sends (x,y,z) to (x,0,z), and only the second
coordinate is free in the kernel. See Figure 85.
-/

theorem case85 (x y z : ℝ) :
    (((0,0,z) : ℝ × ℝ × ℝ) + (x,0,0) = 0 ↔
      ∃ t : ℝ, (x,y,z) = (0,t,0)) := by
  simp [Prod.ext_iff]

/-!
Theorem 85.1. For bounded linear maps B from E to H and A from H to F between real Hilbert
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
Theorem 85.2. Finite-dimensional Hodge decomposition. For boundaries B contained in cycles
Z, the entire space is the orthogonal sum of B, the harmonic subspace Z∩Bᗮ and Zᗮ.

Proof. The last summand is orthogonal to the first two because both lie in Z. The middle
summand is orthogonal to B by definition. Projecting each cycle onto B leaves a cycle in Bᗮ.
Thus the first two summands span Z, and adjoining Zᗮ completes the space.
-/

theorem hodgeDecomposition {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B Z : Submodule ℝ E) (h : B ≤ Z) :
    B ⊔ (Z ⊓ Bᗮ) ⊔ Zᗮ = ⊤ := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ h,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection, top_inf_eq,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection]

/-!
### Problems
-/

/-!
Exercise 85.1. Take both maps to be the identity on the real line. Compute the Laplacian and
its kernel, then test whether the composite vanishes.

Hint. On a one-dimensional space both adjoints are the identity. Add the two contributions
before testing the kernel.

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
### Practice lab 45 · A weighted chain on three coordinates

Set B(t)=(2t,0,0) and A(x,y,z)=3z in ordinary Euclidean coordinates. The weights change the
Laplacian but leave the boundary and cycle spaces unchanged.
-/

/-!
Exercise 85.2. Compute AB, the adjoints and the Laplacian.

Hint. Read the two transposes, then form A∗A and BB∗ one at a time.

Solution. The output of A on B(t) is zero. Transposition gives A∗s=(0,0,3s) and
B∗(x,y,z)=2x. The Laplacian is (4x,0,9z).
-/

theorem weightedLaplacian (x y z t : ℝ) :
    let A := fun p : ℝ × ℝ × ℝ => 3*p.2.2
    let B := fun a : ℝ => (2*a,(0:ℝ),(0:ℝ))
    let adjA := fun a : ℝ => ((0:ℝ),(0:ℝ),3*a)
    let adjB := fun p : ℝ × ℝ × ℝ => 2*p.1
    A (B t)=0 ∧ adjA (A (x,y,z))+B (adjB (x,y,z))=(4*x,0,9*z) := by
  norm_num [Prod.ext_iff]
  constructor <;> ring

/-!
Exercise 85.3. Which vectors are harmonic?

Hint. Use the first and third entries of the Laplacian.

Solution. Both multipliers 4 and 9 are nonzero. The kernel consists of (0,y,0), a line with
arbitrary middle coordinate.
-/

theorem weightedHarmonic (x z : ℝ) :
    (4*x=0 ∧ 9*z=0) ↔ (x=0 ∧ z=0) := by simp

/-!
Exercise 85.4. Given a cycle (x,y,0), construct its harmonic representative and prove it
unique within the class.

Hint. A boundary can change only the first coordinate.

Solution. Subtract B(x/2) to get (0,y,0). A harmonic candidate (0,u,0) differs from the
cycle by a boundary exactly when u=y. The middle coordinate is the invariant of the class.
-/

theorem cycleRepresentative (x y u : ℝ) :
    (∃ t : ℝ, ((x,y,0) : ℝ × ℝ × ℝ)-(0,u,0)=(2*t,0,0)) ↔ u=y := by
  constructor
  · rintro ⟨t,h⟩
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    change y-u=0 at e
    linarith
  · rintro rfl
    refine ⟨x/2, ?_⟩
    simp [Prod.ext_iff]
    ring

/-!
Scope. The kernel test uses adjoints and squared norms. The decomposition uses B
contained in Z and finite dimension. Lean verifies the spanning identity. Orthogonality
then gives uniqueness by the norm identity of Theorem 32.1.
-/

/-!
## 86. Quivers and interval decompositions of finite chains

[Read chapter 86](books/LinearAlgebra.pdf#page=342)

Prerequisites. 18 · Four subspaces and products • 49 · Cyclic representations and
intertwiners.

A quiver is a directed graph. A representation places a vector space at each vertex and a
linear map on each arrow. An isomorphism changes bases at vertices and makes every arrow
diagram commute. A persistence module along a finite ordered list uses forward arrows
between successive positions. Ranks of the composite maps detect features surviving several
positions.

An interval representation puts a copy of the field at successive vertices in an interval,
zero elsewhere and identity maps between adjacent nonzero spaces. For the two-vertex quiver
A₂ with one arrow f, there are three basic intervals. The first is supported at the source,
the second at the target, and the third links both.

In finite dimension choose a basis for ker f and extend it to a source basis. The additional
vectors map to a basis of im f. Extend those images to a target basis. The kernel vectors
give source-only intervals, the additional source vectors give linked intervals, and the
remaining target vectors give target-only intervals. Therefore an arrow of rank r from
dimension m to dimension n has multiplicities m−r, n−r and r. These numbers recover both
dimensions and the rank, so they classify this one-arrow problem.

For a finite chain of forward arrows between finite-dimensional spaces, choose a vector at
the first nonzero space i and follow it to its last nonzero image j. These vectors span an
interval. Choose a functional taking value one on the image at j, pull it back along the
arrows to i and use zero functionals elsewhere. Its kernels form a complementary chain,
since each arrow preserves the kernel and each chosen vector pairs to one. Induction on the
total dimension gives a decomposition into intervals. Their multiset is called the barcode.
This extends the chain constructions in Chapter 43.

Example 86.1. One arrow between rational planes may be the zero map, the first-coordinate
projection or the identity. Their images are respectively the zero subspace, a line and the
entire plane. The ranks 0, 1 and 2 distinguish the three representations. See Figure 86.
-/

theorem case86 :
    (0 : Matrix (Fin 2) (Fin 2) ℚ).rank = 0 ∧
    (Matrix.diagonal ![(1:ℚ),0]).rank = 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
  rw [Matrix.rank_zero, Matrix.rank_diagonal, Matrix.rank_one, Fintype.card_fin]
  decide

/-!
Theorem 86.1. Two rectangular matrices of the same size have equal rank if each factors
through the other.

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
Theorem 86.2. For i≤j, write r(i,j) for the rank of the composite from vertex i through
vertex j in an interval decomposition. The multiplicity of the interval beginning at i and
ending at j is r(i,j)−r(i−1,j)−r(i,j+1)+r(i−1,j+1).

Proof. Only intervals covering i through j contribute to r(i,j). Sort them by whether they
start earlier and whether they end later. The three unwanted classes cancel by inclusion and
exclusion. Ranks extending past a boundary are zero. Since ranks are invariant under basis
changes, these counts also prove uniqueness of the barcode.
-/

theorem barcodeMultiplicity (exactCount early late both : ℕ) :
    (exactCount + early + late + both) + both -
      ((early + both) + (late + both)) = exactCount := by omega

/-!
### Problems
-/

/-!
Exercise 86.1. For P(x,y) = (x,0) and Q(x,y) = (0,y), compare the composites PP and QP. Why
do the individual ranks fail to distinguish these two chains?

Hint. Compose the two coordinate projections in the indicated orders and compare the
surviving directions.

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
### Practice lab 46 · One arrow, two possible ranks

Both vertices carry rational planes. Consider f(x,y)=(x+y,0) and g(x,y)=(x+y,y). The first
output alone does not distinguish these arrows.
-/

/-!
Exercise 86.2. Find the kernel of f and exhibit a source vector that maps to the first
coordinate vector.

Hint. Solve x+y=0. Then set y=0 to reach the target line.

Solution. The kernel consists of (x,−x). The image consists of horizontal vectors since
f(1,0)=(1,0) and the second output always vanishes. The rank is one.
-/

theorem oneArrowKernel (x y : ℚ) :
    (x+y=0 ↔ y= -x) ∧ ((1+0,0) : ℚ × ℚ)=(1,0) := by
  constructor
  · constructor <;> intro h <;> linarith
  · norm_num

/-!
Exercise 86.3. Recover the input to g from any output (u,v). What is the rank?

Hint. Use the unchanged second coordinate.

Solution. The equations determine y=v and x=u−v. Every output is possible and the input is
unique, giving rank two.
-/

theorem oneArrowInverse (x y u v : ℚ) :
    (x+y=u ∧ y=v) ↔ (x=u-v ∧ y=v) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 86.4. Verify the two ranks directly and list the interval multiplicities. Can basis
changes identify the representations?

Hint. Express the first matrix as an outer product. The second matrix is triangular.

Solution. The first arrow is the column (1,0) times the row (1,1), of rank one. Its interval
counts are (1,1,1). The second has determinant one and counts (0,0,2). Different ranks rule
out isomorphism.
-/

theorem oneArrowRanks :
    (!![1,1;0,0] : Matrix (Fin 2) (Fin 2) ℚ).rank=1 ∧
    (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℚ).rank=2 := by
  have he : (!![1,1;0,0] : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.diagonal ![1,0] * !![1,1;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
  have hi : (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
    norm_num [Matrix.det_fin_two]
  constructor
  · rw [he, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hi,
        Matrix.rank_diagonal]
    decide
  · simpa using Matrix.rank_of_det_ne_zero hi

/-!
Scope. The two factorizations imply opposite rank inequalities, with no invertibility
assumption.
-/

/-!
## 87. Product, coproduct and linear pairing

[Read chapter 87](books/LinearAlgebra.pdf#page=345)

Prerequisites. 15 · Sums and direct decompositions • 19 · Quotients and exactness • 46 ·
Tensor products, dimension and contraction.

A product is specified by its two projections and a rule for pairing any maps with common
domain. Its universal property asks for existence and uniqueness of the pairing. In vector
spaces the finite product also admits coordinate injections. A map out of it is the sum of
its restrictions to the two injected factors, which is the coproduct property.

A commuting diagram means that parallel paths with the same endpoints compose to the same
map. For a product with projections π₁,π₂ the two paths from V via the pairing h satisfy
π₁∘h=f and π₂∘h=g. Reverse the arrows for a coproduct with injections ι₁,ι₂. A map k out of
the sum must satisfy k∘ι₁=f and k∘ι₂=g for maps with a common target.

The tensor–Hom adjunction is the natural correspondence between linear maps V⊗W→U and linear
maps V→Hom(W,U). Send h to the map taking v to the linear rule w↦h(v⊗w). Conversely evaluate
such a rule at w to get a bilinear map, then use the tensor product property to obtain h.
These operations are inverse because pure tensors span. Substitution before or after
evaluation gives the same values on pure tensors, which explains naturality.

Two coproducts of the same spaces have a unique isomorphism respecting the injections. Use
the injections of each as the target maps for the other. The composites agree with the
corresponding identity on both injections, so uniqueness makes them identities. Reversing
the arrows proves the analogous claim for products.

Example 87.1. Suppose the first coordinate of H(x) is 2x and the second is −x for every real
x. Equality of both projections forces H(x) = (2x,−x). These values also define a linear map
by the separate coordinate rules.
-/

theorem case87 (H : ℝ → ℝ × ℝ) (h : ∀ x, (H x).1 = 2*x)
    (k : ∀ x, (H x).2 = -x) :
    H = fun x => (2*x,-x) := by
  funext x
  exact Prod.ext (h x) (k x)

/-!
Theorem 87.1. Given linear maps f from V to W and g from V to U, there is exactly one linear
map from V to W × U with first projection f and second projection g.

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
### Problems
-/

/-!
Exercise 87.1. Find the kernel of the paired map when f(x,y,z) = x+y and g(x,y,z) = y+z.

Hint. Set both outputs equal to zero and choose the middle input as the parameter.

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
### Practice lab 47 · Building a map out of a direct sum

Let f and g be linear maps from V and W into U. Use injections v↦(v,0) and w↦(0,w). We seek
a linear map k from V⊕W into U, represented here on the product V×W.
-/

/-!
Exercise 87.2. With f(x)=2x and g(y)=−3y, compute the value forced at (4,5).

Hint. Split the input into (4,0)+(0,5).

Solution. Linearity forces 2·4−3·5=−7. Each summand is determined by one of the prescribed
restrictions.
-/

theorem sumEvaluation (k : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (f : ∀ x, k (x,0)=2*x) (g : ∀ y, k (0,y)= -3*y) :
    k (4,5)= -7 := by
  have e : ((4,5) : ℝ × ℝ)=(4,0)+(0,5) := by simp
  rw [e, map_add, f, g]
  norm_num

/-!
Exercise 87.3. Prove existence for arbitrary f and g over a field.

Hint. Add their values on the two components.

Solution. Set k(v,w)=f(v)+g(w). Additivity follows by regrouping and homogeneity by
distribution. Each injection sets one component to zero, so its unwanted contribution
vanishes.
-/

theorem sumMediator {K V W U : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (f : V →ₗ[K] U) (g : W →ₗ[K] U) :
    ∃ k : V × W →ₗ[K] U, k.comp (LinearMap.inl K V W)=f ∧
      k.comp (LinearMap.inr K V W)=g := by
  exact ⟨f.coprod g, f.coprod_inl g, f.coprod_inr g⟩

/-!
Exercise 87.4. Prove uniqueness of the mediator using the two commuting equations.

Hint. The identity map is obtained by adding the two injections applied to the two
projections.

Solution. Compose k with that expression for the identity. Distributing k over the sum
replaces the two restrictions by f and g, so k agrees everywhere with the map just
constructed.
-/

theorem sumMediatorUnique {K V W U : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (f : V →ₗ[K] U) (g : W →ₗ[K] U)
    (k : V × W →ₗ[K] U) (h : k.comp (LinearMap.inl K V W)=f)
    (j : k.comp (LinearMap.inr K V W)=g) : k=f.coprod g := by
  rw [← h, ← j, ← LinearMap.comp_coprod, LinearMap.coprod_inl_inr]
  rfl

/-!
Scope. Both coordinate projections are prescribed.
-/

/-!
## 88. Regular pencils and the point at infinity

[Read chapter 88](books/LinearAlgebra.pdf#page=347)

Prerequisites. 22 · Volume and invertibility • 43 · Cyclic vectors and companion matrices •
86 · Quivers and interval decompositions of finite chains.

A linear pencil is a family A−tB. A square pencil is regular when its determinant is not the
zero polynomial. A finite generalized eigenvalue is a scalar where a nonzero vector lies in
the kernel. Strict equivalence multiplies both matrices on the left and right by fixed
invertible factors. Their determinant factors cannot create or remove a root.

Use homogeneous coordinates (α,β), identified up to common nonzero scaling, and consider
βA−αB. When β≠0 the finite parameter is t=α/β. The point (1,0) is infinity. In the
complementary chart α=1 the reversed pencil sA−B tests infinity at s=0. For a regular pencil
this gives an eigenvalue at infinity exactly when B is singular. Its algebraic multiplicity
is the order of the zero in the reversed determinant.

Strict equivalence changes input and output coordinates independently. A singular pencil can
have a kernel depending on the parameter even though no fixed nonzero vector lies in every
kernel. Such defects motivate the singular blocks in Kronecker theory. The determinant test
here concerns regular square pencils.

In Kronecker canonical form the regular blocks describe finite and infinite eigenvalues. The
right singular blocks have k rows and k+1 columns with −t on the diagonal and ones
immediately above. Multiplication by the column (1,t,…,tᵏ) gives zero. Their transposes
encode left polynomial kernels. This calculation illustrates the meaning of the blocks
without proving the full classification.

Example 88.1. For A = diag(2,3) and B = diag(1,0), the pencil determinant is 3(2−t). A row
swap gives −3(2−t). Either expression vanishes exactly at t = 2.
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
Theorem 88.1. For square matrices over K, det(PAQ − tPBQ) = det P · det(A − tB) · det Q.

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
### Problems
-/

/-!
Exercise 88.1. In the real pencil A−tB, what happens to the determinant at every parameter
if a singular square matrix P multiplies the pencil on the left?

Hint. Factor the determinant of the product and inspect the factor that is independent of t.

Solution. By multiplicativity the new determinant is det(P) det(A−tB). Its first factor
vanishes, so the transformed determinant cannot distinguish any isolated singular parameter.
-/

theorem workshop88 {I : Type} [Fintype I] [DecidableEq I]
    (P A B : Matrix I I ℝ) (hp : P.det = 0) (t : ℝ) :
    (P*(A-t • B)).det = 0 := by
  rw [Matrix.det_mul, hp, zero_mul]

/-!
### Practice lab 48 · A regular pencil with a missing degree

Use a real matrix A with rows (3,1),(0,2) and B=diag(1,0). Track the two coordinate charts,
including the scale β that disappears when we write t alone.
-/

/-!
Exercise 88.2. Find the determinant of βA−αB and prove the pencil regular.

Hint. This matrix stays upper triangular. Find a single value at which the determinant is
nonzero.

Solution. The determinant is 2β(3β−α). At (0,1) it equals 6, so the determinant polynomial
cannot vanish identically.
-/

theorem homogeneousPencil (a b : ℝ) :
    (!![3*b-a,b;0,2*b] : Matrix (Fin 2) (Fin 2) ℝ).det =
      2*b*(3*b-a) ∧ (2*1*(3*1-0):ℝ) ≠ 0 := by
  constructor
  · simp [Matrix.det_fin_two, mul_comm]
  · norm_num

/-!
Exercise 88.3. In the finite chart determine the singular parameter and its entire kernel.

Hint. The second equation reads 2y=0.

Solution. The determinant at β=1 vanishes only at t=3. There the first equation reduces to
y=0 and the second agrees. Every multiple of (1,0) is killed.
-/

theorem finitePencilRoot (t x y : ℝ) :
    (2*(3-t)=0 ↔ t=3) ∧ ((3-3)*x+y=0 ∧ 2*y=0 ↔ y=0) := by
  constructor
  · constructor <;> intro h <;> linarith
  · simp

/-!
Exercise 88.4. Check the reversed determinant at zero. Is the infinite eigenvalue simple?

Hint. Divide out the visible factor s without substituting zero first.

Solution. The reversed determinant is s(6s−2). The remaining factor evaluates to −2 at zero,
so the root there has order exactly one. This accounts for the missing degree.
-/

theorem reversedPencil (s : ℝ) :
    2*s*(3*s-1)=s*(6*s-2) ∧ (6*0-2:ℝ)≠0 := by
  exact ⟨by ring, by norm_num⟩

/-!
Scope. The determinant identity allows singular multipliers.
-/

/-!
## 89. Tropical matrix products and path costs

[Read chapter 89](books/LinearAlgebra.pdf#page=349)

Prerequisites. 6 · Matrices as actions • 71 · Graph Laplacians, cuts and resistance on a
path.

In min-plus arithmetic, the sum of alternatives means their minimum and concatenation adds
costs. A matrix product minimizes Aᵢₖ+Bₖⱼ over the intermediate vertex k. Associativity
amounts to taking the same minimum over all intermediate choices. Each path must use one
edge per layer. Negative costs in these finite layers cause no difficulty.

The min-plus semiring adjoins +∞ to the real numbers. Its additive operation is minimum, its
multiplicative operation ordinary addition. The additive identity is +∞, which also absorbs
multiplication. The multiplicative identity is 0. Translation preserves minima, giving
distributivity. The identity matrix therefore has zeros on the diagonal and +∞ elsewhere.
The entry +∞ encodes an unavailable edge.

For any finite compatible sizes, the (i,l) entry of both parenthesizations is the minimum
over j,k of Aᵢⱼ+Bⱼₖ+Cₖₗ. Taking the two minima in either order ranges over the same walks.
An empty minimum is +∞. This proves general associativity even with missing edges.

Example 89.1. Start at costs (1,4), use the two rows (2,6) and (0,1), and finish at costs
(3,1). The four paths cost 6, 8, 7 and 6. Two different paths attain the minimum six.
-/

theorem case89 :
    1+2+3 = 6 ∧ 1+6+1 = 8 ∧ 4+0+3 = 7 ∧ 4+1+1 = 6 ∧
    min (min (1+2+3) (1+6+1)) (min (4+0+3) (4+1+1)) = 6 := by
  decide

/-!
Theorem 89.1. With two choices at each of two intermediate layers, minimizing total real
path cost from the start forward or from the finish backward gives the same answer.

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
### Problems
-/

/-!
Exercise 89.1. Start at costs (1,4), pass through costs with rows (2,6),(0,1), and finish at
costs (3,0). Minimize the total in both orders.

Hint. Form the two intermediate minimum costs before adding the last edge of each path.

Solution. First minimize arrival costs at the last two states to get (3,5). The final
minimum is min(6,5) = 5. Working backward gives remaining costs (5,1), then min(6,5) = 5
again.
-/

theorem workshop89 :
    min (min (1+2) (4+0) + 3) (min (1+6) (4+1) + 0) = 5 ∧
    min (1 + min (2+3) (6+0)) (4 + min (0+3) (1+0)) = 5 := by
  decide

/-!
### Practice lab 49 · Multiplying two layers of travel times

Use costs A with rows (0,4),(2,1) followed by costs B with rows (3,5),(1,0). The row labels
indicate departure points and the column labels arrival points.
-/

/-!
Exercise 89.2. Find the first row of the min-plus product and identify the preferred
transfer in each case.

Hint. Compare both transfer costs separately for each destination.

Solution. The minimum of 3 and 5 is 3 via the first transfer. The minimum of 5 and 4 is 4
via the second transfer. The first row is (3,4).
-/

theorem tropicalFirst :
    (min (0+3) (4+1), min (0+5) (4+0)) = ((3,4) : ℤ × ℤ) := by
  decide

/-!
Exercise 89.3. Complete the product and test whether reversing the layers preserves its
upper-left entry.

Hint. Compute the two entries of the second row, then the upper-left entry of BA.

Solution. The second row is (min(5,2),min(7,1))=(2,1). For BA the first entry is min(3,7)=3,
which agrees. Agreement of this one entry does not imply equality of the matrices.
-/

theorem tropicalSecond :
    (min (2+3) (1+1),min (2+5) (1+0))=((2,1) : ℤ × ℤ) ∧
    min (3+0) (5+2)=(3:ℤ) := by decide

/-!
Exercise 89.4. Determine whether the layers commute. What happens to the first-row second
destination under reversal?

Hint. Reverse which matrix supplies the first edge.

Solution. For BA this entry is min(3+4,5+1)=6. For AB it was 4. Thus the product changes
when the order is reversed.
-/

theorem tropicalOrder :
    min (3+4) (5+1)=(6:ℤ) ∧ min (3+4) (5+1)≠min (0+5) (4+(0:ℤ)) := by
  decide

/-!
Scope. The two min-plus evaluation orders range over the same four path costs.
-/

/-!
## 90. Strassen block multiplication and operation counts

[Read chapter 90](books/LinearAlgebra.pdf#page=351)

Prerequisites. 7 · Products and transposes • 46 · Tensor products, dimension and
contraction.

A bilinear algorithm first forms linear combinations separately in each input. It then
multiplies pairs of combinations and recombines their products linearly. Strassen uses seven
such multiplications at size two. If the entries are blocks the products need not commute,
so each left-input factor must stay on the left. Addition and data movement have separate
costs.

Forming the seven products below requires ten block sums or differences, and assembling
their four outputs requires eight more. At dimension n=2ᵏ, recursion to scalar blocks
therefore uses 7ᵏ multiplications. Additions obey S(n)=7S(n/2)+18(n/2)² with S(1)=0. The
recurrence follows by counting the entries of each block at the current level.

Tensor rank counts exact decompositions into products of linear forms. Border rank permits
limits of such decompositions over a topological field such as the complex numbers. An
approximation with a small parameter can involve nearly cancelling terms, so a border-rank
bound by itself is neither an exact fixed-parameter algorithm nor a guarantee of numerical
accuracy.

At level j the additions cost (18/4)n²(7/4)ʲ. Summing this geometric sequence through level
k−1 gives 6(7ᵏ−4ᵏ), so the total cost is O(n^(log₂7)). Zero padding to the next power of two
changes the size by a factor below two. In floating-point arithmetic the subtractions in
Strassen’s reconstruction can magnify relative error when large terms nearly cancel.

Example 90.1. Take rows (1,2),(3,4) and (5,6),(7,8). The seven products in order are 65, 35,
−2, 8, 24, 22 and −30. They recombine to rows (19,22),(43,50), the same entries as direct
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
Theorem 90.1. For 2×2 matrices with rows (a,b),(c,d) and (e,f),(g,h) over any ring, the four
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
### Problems
-/

/-!
Exercise 90.1. For 8×8 inputs count scalar multiplications under three levels of the
seven-product recursion and compare with classical multiplication.

Hint. Count the leaves of a tree with seven children per internal node and depth three.

Solution. Each level replaces one multiplication by seven of half the dimension. Three
levels give 7³ = 343 scalar products against 8³ = 512 classically. The count excludes
additions.
-/

theorem workshop90 : 7^3 = 343 ∧ 8^3 = 512 ∧ 343 < 512 := by decide

/-!
### Practice lab 50 · A block product with four different outputs

Let J represent the identity matrix of a fixed positive size. In units of J, take block rows
(2,1),(−1,3) on the left and (1,4),(2,0) on the right. Every product of scalar multiples of
J is again such a multiple, so compute just the integer coefficients.
-/

/-!
Exercise 90.2. Calculate all seven Strassen products in the order p,q,r,s,t,u,v of the
theorem.

Hint. The bottom-right block on the right is zero. Its sum with the top-left block still
contributes to p.

Solution. The products are 5·1, 2·1, 2·4, 3·1, 3·0, (−3)·5 and (−2)·2. This gives
(5,2,8,3,0,−15,−4).
-/

theorem strassenBlocks :
    ((2+3)*(1+0),(-1+3)*1,2*(4-0),3*(2-1),(2+1)*0,
      (-1-2)*(1+4),(1-3)*(2+0)) =
      ((5,2,8,3,0,-15,-4) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := by decide

/-!
Exercise 90.3. Recombine those products into block rows and verify by direct multiplication.

Hint. Keep the signs of u and v in the two diagonal entries.

Solution. The combinations give 5+3−0−4=4, 8+0=8, 2+3=5 and 5−2+8−15=−4. Direct row-column
multiplication gives the same rows (4,8),(5,−4).
-/

theorem strassenAssemble :
    ((5+3-0+(-4),8+0,2+3,5-2+8+(-15)) : ℤ × ℤ × ℤ × ℤ) =
      (4,8,5,-4) ∧
    (!![2,1;-1,3] : Matrix (Fin 2) (Fin 2) ℤ) * !![1,4;2,0] =
      !![4,8;5,-4] := by
  constructor
  · decide
  · rw [Matrix.mul_fin_two]
    norm_num

/-!
Exercise 90.4. For arbitrary dense 4×4 inputs, how many scalar products and additions are
required at two recursive levels? Ignore data movement.

Hint. At the first level each block addition uses four scalar additions.

Solution. There are 7²=49 products. The top level takes 18·4=72 additions and the seven
children use 7·18=126, giving 198. Classical multiplication uses 64 products and 16·3=48
additions. Saving products alone need not save time.
-/

theorem strassenCost :
    7^2=49 ∧ 18*4+7*18=198 ∧ 4^3=64 ∧ 16*3=48 := by decide

/-!
Scope. The four reconstructed entries are exact ring identities.
-/

/-!
## 91. Finite and infinite eigenvectors under changes of coordinates

[Read chapter 91](books/LinearAlgebra.pdf#page=353)

Part 10 · Scientific computing. Large equations often have a small hidden variable. A
boundary value can determine the interiors of several regions, and a low-dimensional update
can change a large inverse. Check dimensions, invertibility and which side a map acts on
before reducing an equation.

Prerequisites. 26 · Similarity and characteristic roots • 43 · Cyclic vectors and companion
matrices • 64 · Power iteration and a QR step • 88 · Regular pencils and the point at
infinity.

A generalized eigenvector of a pair here means a nonzero vector v satisfying Av=μBv. Left
multiplication changes the residual. Right multiplication changes how a candidate vector is
represented. Injectivity on the left prevents losing a nonzero residual. On the right one
must separately check that the transported vector is nonzero.

For a regular square pencil, a finite eigenvalue μ is a scalar admitting such a nonzero v.
An invertible B converts this to an ordinary eigenvalue problem for B⁻¹A. With singular B
use βAv=αBv instead. The coordinate pair (α,β)=(1,0) describes infinity, where any nonzero v
in ker B is an eigenvector. The assumption of regularity excludes common nonzero null
vectors of A and B. Such a vector would make every member singular.

Example 91.1. For A = diag(4,9) and B = diag(2,3), the determinant of A−μB factors as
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
Theorem 91.1. For linear A,B,R and injective linear L, LARx = μLBRx iff A(Rx) = μB(Rx).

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
### Problems
-/

/-!
Exercise 91.1. For A = I and B = diag(1,0), exhibit a nonzero vector in the kernel of B. Why
does the reduction to B⁻¹A fail?

Hint. Test each coordinate axis against B. Invertibility requires that no nonzero vector
vanish.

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
### Practice lab 51 · Moving the infinite eigenline

Let A(x,y)=(x+2y,3y), B(x,y)=(x,0). The determinant of A−μB is 3(1−μ), so the pencil is
regular. Change variables by R(u,v)=(u+v,v).
-/

/-!
Exercise 91.2. Find the only finite eigenvalue and characterize its nonzero eigenvectors.

Hint. Use the second row to force y to vanish. Explain why x cannot vanish as well.

Solution. The second equation gives y=0. Nonzero input then gives x≠0, and x=μx forces μ=1.
Conversely every nonzero vector (x,0) works at 1.
-/

theorem pencilFiniteLine (x y m : ℝ) (hne : (x,y) ≠ (0,0)) :
    (x+2*y=m*x ∧ 3*y=0) ↔ (m=1 ∧ y=0) := by
  constructor
  · rintro ⟨h,k⟩
    have hy : y=0 := by linarith
    have hx : x≠0 := by
      intro hx
      exact hne (Prod.ext hx hy)
    exact ⟨mul_right_cancel₀ hx (by linarith),hy⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-!
Exercise 91.3. Characterize all infinite eigenvectors after the coordinate change.

Hint. The homogeneous eigen-equation at infinity is BR(u,v)=0.

Solution. We need u+v=0. The transformed vector is then (0,v), which is nonzero exactly when
v≠0. Thus the new line is spanned by (−1,1).
-/

theorem pencilInfiniteLine (u v : ℝ) :
    (u+v=0 ∧ (u+v,v)≠(0,0)) ↔ (u= -v ∧ v≠0) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith, fun e => k (Prod.ext h e)⟩
  · rintro ⟨rfl,h⟩
    simp [h]

/-!
Exercise 91.4. What goes wrong if the left factor discards the second row? Test μ=3 with
v=(1,1).

Hint. Compare both components of Av−3Bv before and after projection.

Solution. The residual is (0,3), which is nonzero. Its first component vanishes, so the
projected equation gives a spurious eigenvector. The lost row was essential.
-/

theorem pencilFalseMode :
    let r : ℝ × ℝ := (1+2*1-3*1,3*1-3*0)
    r.1=0 ∧ r≠0 := by norm_num

/-!
Scope. Cancellation uses injectivity on the left.
-/

/-!
## 92. Sylvester equations and Lyapunov stability

[Read chapter 92](books/LinearAlgebra.pdf#page=355)

Prerequisites. 25 · Eigenvectors and invariant lines • 56 · Resolvents and pseudospectral
tests • 75 · Reachability, observability and the Kalman rank test.

A Sylvester equation AX−XB=C is linear in an unknown matrix X. For diagonal A and B the
entry equation is (aᵢ−bⱼ)xᵢⱼ=cᵢⱼ. Equal entries make that equation either inconsistent or
free. Evaluating at an eigenvector on the right generalizes this column calculation. A
continuous Lyapunov equation has the related form AX+XAᵀ=C.

For complex square A and B with disjoint spectra there is exactly one X for every C. To see
the separation mechanism, choose bases making each matrix upper triangular. Such bases exist
by choosing an eigenvector, passing to the quotient by its line and lifting a triangular
basis inductively. Transform X and C using the corresponding two bases.

Work from the last row upward and from left to right within each row. At position (i,j), AX
uses entries of X lower in column j, while XB uses entries to the left in row i, together
with the unknown xᵢⱼ itself. All other terms are already known. The remaining coefficient is
aᵢᵢ−bⱼⱼ, nonzero by separation, so this procedure determines a unique entry. Conversely a
shared eigenvalue supplies a right eigenvector of A and a left eigenvector of B. Their
nonzero outer product solves the homogeneous equation, defeating uniqueness.

Lyapunov stability criterion. A complex matrix A has all eigenvalues strictly in the left
half-plane exactly when AᴴP+PA=−Q has a positive definite solution P for every positive
definite Q. Under spectral stability, integrate exp(tAᴴ)Q exp(tA) from zero to infinity. In
Jordan coordinates each exponential entry is a polynomial times a decaying exponential, so
the integral converges. Every nonzero vector gives positive energy at time zero and hence
positive integral. Integrating the derivative of the integrand gives the equation. Spectral
separation for Aᴴ and −A gives uniqueness. Conversely testing an eigenvector v yields 2
Re(μ) vᴴPv=−vᴴQv<0, so Re(μ)<0.

Example 92.1. With A = diag(3,5), Bv = 2v and Cv = (2,6), set Xv = (x,y). The shifted
equation reads (3x−2x,5y−2y) = (2,6). Hence x = 2 and y = 2.
-/

theorem case92 (x y : ℝ) :
    3*x-2*x = 2 ∧ 5*y-2*y = 6 ↔ x = 2 ∧ y = 2 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Theorem 92.1. Suppose AX−XB = C for linear maps and Bv = μv. Then A(Xv)−μXv = Cv.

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
Theorem 92.2. For upper triangular A and B of arbitrary finite sizes with disjoint diagonal
entries, each scalar pivot equation in the Sylvester solve has a unique solution.

Proof. After the already determined entries are moved to the right, the coefficient is a−b
for the corresponding diagonal entries. It is nonzero, so division gives the unique value.
This step is the only division needed at that position.
-/

theorem sylvesterPivot (a b c : ℂ) (h : a ≠ b) :
    ∃! x : ℂ, a*x-x*b=c := by
  have hn := sub_ne_zero.mpr h
  refine ⟨c/(a-b), ?_, ?_⟩
  · field_simp
  · intro y hy
    apply (eq_div_iff hn).mpr
    linear_combination hy

/-!
Theorem 92.3. Let x be a real scalar state with update x ↦ ax and let its energy be px²
with p>0. Energy decreases strictly at every nonzero state if and only if a²<1.

Proof. Evaluate strict decrease at one to obtain pa²<p. Cancel p. In the converse
direction the energy drop factors as p(1−a²)x², whose three factors are positive. At a=−1
the state changes sign while the energy stays fixed. This example explains why strictness
matters in a discrete Lyapunov test.
-/

theorem scalarLyapunov (p a : ℝ) (hp : 0 < p) :
    (∀ x : ℝ, x ≠ 0 → p*(a*x)^2 < p*x^2) ↔ a^2 < 1 := by
  constructor
  · intro h
    have u := h 1 one_ne_zero
    norm_num at u
    nlinarith
  · intro h x hx
    have q := mul_pos (mul_pos hp (sub_pos.mpr h)) (sq_pos_of_ne_zero hx)
    linarith

/-!
### Problems
-/

/-!
Exercise 92.1. For A = diag(1,3) and B = \[1\], which columns C give a solution?

Hint. A zero diagonal difference constrains the corresponding entry of the forcing column.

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
### Practice lab 52 · A Sylvester solve by rows

Set A=diag(4,7), B=diag(1,2), and C with rows (6,−2) and (3,15). Seek rows (u,v),(w,z) for
the real matrix X satisfying AX−XB=C.
-/

/-!
Exercise 92.2. Determine the four coefficients multiplying the unknown entries.

Hint. In entry (i,j), subtract diagonal coefficient j on the right from coefficient i on the left.

Solution. Subtracting the column scale from the row scale gives rows (3,2) and (6,5). All
four entries are nonzero.
-/

theorem sylvesterEntries (u v w z : ℝ) :
    let X := !![u,v;w,z]
    (!![4,0;0,7] * X - X * !![1,0;0,2]) = !![3*u,2*v;6*w,5*z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;> ring

/-!
Exercise 92.3. Solve all four equations and prove uniqueness.

Hint. Divide each entry of C by its corresponding coefficient.

Solution. The first row becomes (2,−1). The second row is (1/2,3). Each coefficient is
nonzero, so substitution verifies the only possible solution.
-/

theorem sylvesterSolve (u v w z : ℝ) :
    (3*u=6 ∧ 2*v= -2 ∧ 6*w=3 ∧ 5*z=15) ↔
      (u=2 ∧ v= -1 ∧ w=1/2 ∧ z=3) := by
  constructor <;> rintro ⟨h,k,l,m⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-!
Exercise 92.4. Replace the second entry of B by 7. Which lower-right forcing entries allow a
solution? Is that unknown determined?

Hint. The new lower-right coefficient is 7−7.

Solution. The equation reads 0z=c. For c≠0 the system is inconsistent. For c=0 any z works.
The other three coefficients 3, −3 and 6 remain nonzero.
-/

theorem sylvesterResonance (z c : ℝ) :
    7*z-z*7=c ↔ c=0 := by constructor <;> intro h <;> linarith

/-!
Scope. The map equation and a single mode of the right operator give a necessary shifted
equation.
-/

/-!
## 93. Toeplitz matrices and displacement rank

[Read chapter 93](books/LinearAlgebra.pdf#page=358)

Prerequisites. 18 · Four subspaces and products • 73 · Fourier transforms, convolution and
butterflies • 92 · Sylvester equations and Lyapunov stability.

Toeplitz entries are constant along each diagonal. Shifting both indices by one leaves the
overlapping region unchanged, so a suitable difference of shifted arrays is supported on the
boundary. More generally the displacement of X for A and B is AX−XB. Its rank measures how
many independent columns are needed to describe this defect.

For a square Toeplitz matrix T let S shift a column down one place, inserting zero at the
top. The displacement ST−TS has entries Tᵢ₋₁,ⱼ−Tᵢ,ⱼ₊₁ wherever both shifted indices exist.
These come from the same diagonal. Consequently only the first row and final column can
survive. All columns except the last are multiples of the first coordinate vector. Adding
the last column gives a spanning family of size at most two.

Example 93.1. When AX = XB and BY = YC, move A through X and then move B through Y. This
gives A(XY) = (XY)C, so the product has zero displacement.
-/

theorem case93 {R : Type} [Semigroup R] (A B C X Y : R)
    (h : A*X = X*B) (k : B*Y = Y*C) :
    A*(X*Y) = (X*Y)*C := by
  rw [← mul_assoc, h, mul_assoc, k, ← mul_assoc]

/-!
Theorem 93.1. For compatible linear maps, AXY−XYC = (AX−XB)Y + X(BY−YC).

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
Theorem 93.2. A Toeplitz displacement ST−TS for the down shift has rank at most two. More
generally the same bound holds for any matrix supported on one row and one column.

Proof. The diagonal cancellation above gives the support condition. Extract the exceptional
row, then the exceptional column with their common entry set to zero. This writes the matrix
as a product with just two intermediate coordinates, so its image has dimension at most two.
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

/-!
### Problems
-/

/-!
Exercise 93.1. For square real matrices with rank D at most two and rank E at most three,
bound the rank of the product displacement DY+XE.

Hint. Use one rank bound for each product before bounding the rank of the sum.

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
### Practice lab 53 · Counting a Toeplitz boundary defect

Take the rational upper triangular Toeplitz matrix T with diagonal 2 and superdiagonal 1 in
size three. Its rows are (2,1,0),(0,2,1),(0,0,2). Let S be the down-shift.
-/

/-!
Exercise 93.2. Calculate ST−TS, retaining the zero rows and columns created by the shift.

Hint. Form ST by shifting rows down and TS by shifting columns left.

Solution. The 2S terms cancel. The upper shift followed by S gives diagonal (0,1,1), and the
reverse composition has diagonal (1,1,0). Their difference is diag(−1,0,1).
-/

theorem toeplitzDefect :
    let T : Matrix (Fin 3) (Fin 3) ℚ := !![2,1,0;0,2,1;0,0,2]
    let S : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,0;1,0,0;0,1,0]
    S*T-T*S=Matrix.diagonal ![-1,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]

/-!
Exercise 93.3. Determine the displacement rank and compare it with the rank of T.

Hint. Count the nonzero diagonal entries of the defect, then compute the triangular
determinant.

Solution. The defect has independent first and third columns and a zero middle column, so
its rank is two. The determinant of T equals 2³=8 and its rank is three.
-/

theorem toeplitzRanks :
    (Matrix.diagonal ![(-1:ℚ),0,1]).rank=2 ∧
    (!![2,1,0;0,2,1;0,0,2] : Matrix (Fin 3) (Fin 3) ℚ).rank=3 := by
  constructor
  · rw [Matrix.rank_diagonal]
    decide
  · have h : (!![2,1,0;0,2,1;0,0,2] : Matrix (Fin 3) (Fin 3) ℚ).det ≠ 0 := by
      norm_num [Matrix.det_fin_three]
    simpa using Matrix.rank_of_det_ne_zero h

/-!
Exercise 93.4. Does adding any scalar multiple of the identity change a displacement with
identical left and right shifts?

Hint. Expand the two products before subtracting.

Solution. The extra terms are cS on each side. They cancel for any shift and any square T.
Consequently matrices of different ranks can have identical displacements.
-/

theorem shiftScalar {I : Type} [Fintype I] [DecidableEq I]
    (S T : Matrix I I ℚ) (c : ℚ) :
    S*(T+c • 1)-(T+c • 1)*S=S*T-T*S := by
  simp [mul_add, add_mul]

/-!
Scope. This pointwise expansion separates two displacements and needs no inverse.
-/

/-!
## 94. Low-rank inverse updates and Woodbury’s formula

[Read chapter 94](books/LinearAlgebra.pdf#page=360)

Prerequisites. 8 · One-sided inverses • 10 · Block systems and complements • 18 · Four
subspaces and products.

A product FG through a small intermediate space changes the identity by low rank. The
smaller solve involves I+GF. To solve (I+FG)y=x, introduce the auxiliary variable z=Gy. Then
y=x−Fz and (I+GF)z=Gx. This derivation explains the order of every factor and the need for
the smaller inverse.

For an invertible base map A, factor the perturbed operator as A(I+A⁻¹UCD). Here D extracts
a small number of coordinates, C mixes them and U sends them back to the original space. A
direct solve seeks only those small coordinates after applying A⁻¹. The general formula
below verifies both sides of the inverse. A one-sided calculation first isolates the
underlying cancellation.

For the Sherman–Morrison formula take the small space to be the scalar field, C=1, U(t)=tu
and D(x)=vᵀx. If d=1+vᵀA⁻¹u is nonzero, the inverse of A+uvᵀ sends b to A⁻¹b−(vᵀA⁻¹b/d)A⁻¹u.
If d=0, then u≠0 and multiplying A⁻¹u by the updated matrix gives du=0. This explains the
denominator test.

Example 94.1. For real scalars F = 2 and G = 3, the inner inverse is T = 1/7. The updated
factor is 1−2·(1/7)·3 = 1/7. Multiplication by the outer factor 1+2·3 returns one.
-/

theorem case94 :
    (1-2*(1/7)*3 : ℝ) = 1/7 ∧
    ((1+2*3)*(1-2*(1/7)*3) : ℝ) = 1 := by norm_num

/-!
Theorem 94.1. If a linear T is a right inverse of I+GF, then I−FTG is a right inverse of
I+FG for linear F,G.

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
Theorem 94.2. Woodbury’s formula. Let A and C be invertible linear maps on spaces V and W
respectively. Let U map W to V and D map V to W, both linearly. If S=C⁻¹+DA⁻¹U has inverse
T, then A+UCD has inverse Y=A⁻¹−A⁻¹UTDA⁻¹.

Proof. Given x in V, write a=A⁻¹x and w=TDa. Then C⁻¹w+DA⁻¹Uw=Da. It follows that
D(Yx)=D(a−A⁻¹Uw)=C⁻¹w. Consequently (A+UCD)Yx=x−Uw+Uw=x.

For the other direction put b=(A+UCD)x. Then A⁻¹b=x+A⁻¹UCDx. Applying D gives
DA⁻¹b=Dx+DA⁻¹UCDx=S(CDx). Now TDA⁻¹b=CDx, so the correction in Yb cancels the extra term
A⁻¹UCDx. The second verification avoids any appeal to a finite-dimensional one-sided inverse
criterion.
-/

theorem woodburyInverse {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V ≃ₗ[K] V) (C : W ≃ₗ[K] W) (U : W →ₗ[K] V) (D : V →ₗ[K] W)
    (T : W →ₗ[K] W)
    (hr : ∀ z, C.symm (T z) + D (A.symm (U (T z))) = z)
    (hl : ∀ z, T (C.symm z + D (A.symm (U z))) = z) (x : V) :
    let Y := fun v => A.symm v - A.symm (U (T (D (A.symm v))))
    let M := fun v => A v + U (C (D v))
    M (Y x) = x ∧ Y (M x) = x := by
  intro Y M
  constructor
  · have h : D (Y x) = C.symm (T (D (A.symm x))) := by
      unfold Y
      rw [map_sub]
      exact (eq_sub_iff_add_eq.mpr (hr (D (A.symm x)))).symm
    unfold M
    rw [h, C.apply_symm_apply]
    unfold Y
    rw [map_sub, A.apply_symm_apply, A.apply_symm_apply, sub_add_cancel]
  · have h : T (D (A.symm (M x))) = C (D x) := by
      unfold M
      rw [map_add, A.symm_apply_apply, map_add D]
      simpa only [C.symm_apply_apply] using hl (C (D x))
    unfold Y
    rw [h]
    unfold M
    rw [map_add, A.symm_apply_apply, add_sub_cancel_right]

/-!
### Problems
-/

/-!
Exercise 94.1. On the real plane let F send a to (a,0), and G send (x,y) to 2x. Find the
updated inverse.

Hint. Compute the small action on a scalar before applying the correction in the plane.

Solution. GF multiplies by 2, so T divides by 3. Subtracting FTG(x,y) = (2x/3,0) gives
(x/3,y).
-/

theorem workshop94 (x y : ℝ) :
    (x - 2*x/3,y) = (x/3,y) ∧
    (x/3 + 2*(x/3),y) = (x,y) := by
  constructor <;> apply Prod.ext <;> dsimp <;> ring

/-!
### Practice lab 54 · A rank-one update off the diagonal

Start from A=diag(2,3). Add the outer product uvᵀ with u=(1,1) and v=(2,0), obtaining rows
(4,0) and (2,3). For this one-dimensional update C=1.
-/

/-!
Exercise 94.2. Compute the small denominator 1+vᵀA⁻¹u.

Hint. Scale the two components of u by the reciprocals of the diagonal entries.

Solution. The vector A⁻¹u is (1/2,1/3). Its dot product with v is 1. Adding 1 gives 2, which
can be inverted.
-/

theorem rankOneDenominator :
    (1+2*(1/2)+0*(1/3):ℝ)=2 ∧ (2:ℝ)≠0 := by norm_num

/-!
Exercise 94.3. Use the update to solve the new system for an arbitrary right side (p,q).

Hint. The correction is A⁻¹u times vᵀA⁻¹(p,q) divided by 2.

Solution. Subtract (p/4,p/6) from (p/2,q/3). This gives (p/4,q/3−p/6). The new rows yield
4x=p and 2x+3y=q, which also show uniqueness.
-/

theorem rankOneSolve (p q x y : ℝ) :
    (4*x=p ∧ 2*x+3*y=q) ↔ (x=p/4 ∧ y=q/3-p/6) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 94.4. Reverse the sign of the update. Find a nonzero null vector and relate it to
the small solve.

Hint. Try A⁻¹u or any nonzero multiple of it.

Solution. The denominator becomes 1−1=0. The new rows are (0,0) and (−2,3), killing
(3,2)=6A⁻¹u. The singular small problem now signals a genuinely singular update.
-/

theorem rankOneSingular :
    (1-2*(1/2)-0*(1/3):ℝ)=0 ∧
    ∃ x y : ℝ, (x,y)≠(0,0) ∧ 0*x+0*y=0 ∧ -2*x+3*y=0 := by
  refine ⟨by norm_num, 3, 2, ?_⟩
  norm_num

/-!
Scope. The identity transfers a right inverse across the product in a normalized update.
Match the size of the small inverse to GF.
-/

/-!
## 95. Elimination across a shared interface

[Read chapter 95](books/LinearAlgebra.pdf#page=363)

Prerequisites. 10 · Block systems and complements • 65 · Sparse elimination and fill • 76 ·
Explicit heat steps with boundary data.

Split the unknowns into interior variables and shared interface values. For fixed interface
data the interior equations can often be solved independently. Substitute those solutions
into the remaining equations. Their coefficient is the Schur complement. Once the interface
is known, the same interior solves reconstruct the full state.

In block form the equations are Ax+By=f and Cx+Dy=g. If A is invertible, write T=A⁻¹. Moving
CTf to the right gives (D−CTB)y=g−CTf. When A is block diagonal, each block of T can be
applied locally. The interface equations still couple the local problems. To reconstruct a
solution one must substitute the same interface value in every local equation.

Example 95.1. In 2x+y = 5 and x+3y = 5, use the first equation to set x = (5−y)/2.
Substitution gives 5/2+(5/2)y = 5. The interface variable is y = 1 and recovery gives x = 2.
-/

theorem case95 (x y : ℝ) :
    2*x+y = 5 ∧ x+3*y = 5 ↔ x = 2 ∧ y = 1 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Theorem 95.1. For linear C,D,T,B, recovering x = T(f−By) gives Cx+Dy = CTf + (Dy−CTBy).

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
### Problems
-/

/-!
Exercise 95.1. Two interiors satisfy 2x+y = 0 and 4z+y = 0. Reduce x+z+3y = 9 to the
interface y.

Hint. Solve both local equations for their interior variable first. Keep both minus signs
when substituting into the interface equation.

Solution. Insert x = −y/2 and z = −y/4. The interface coefficient is 3−1/2−1/4 = 9/4, giving
y = 4.
-/

theorem workshop95 (x y z : ℝ) :
    2*x+y = 0 ∧ 4*z+y = 0 ∧ x+z+3*y = 9 ↔
      x = -2 ∧ y = 4 ∧ z = -1 := by
  constructor <;> rintro ⟨a,b,c⟩ <;> repeat' first | constructor | linarith

/-!
### Practice lab 55 · Two rooms and one boundary

Let x and z be the two interior readings and y the shared boundary value. Use 2x+y=8, 3z−y=3
and x+2z+4y=15. Solve the two local problems separately, exchange the boundary data once and
verify the assembled result.
-/

/-!
Exercise 95.2. Express both interior readings in terms of y. Prove that the two formulas
also imply the local equations.

Hint. Move y to the other side in each equation. Its sign differs in the two rooms.

Solution. The first interior gives x=(8−y)/2. The second gives z=(3+y)/3. Multiplication by
the respective nonzero denominators reverses both steps.
-/

theorem roomRecovery (x y z : ℝ) :
    (2*x+y=8 ∧ 3*z-y=3) ↔ (x=(8-y)/2 ∧ z=(3+y)/3) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
Exercise 95.3. Find the interface coefficient and solve the reduced equation.

Hint. Separate the constant part of each local formula from its response to y.

Solution. The constant contribution is 4+2=6. The coefficient is −1/2+2/3+4=25/6. Thus
(25/6)y=9 and y=54/25.
-/

theorem roomInterface (y : ℝ) :
    (8-y)/2+2*((3+y)/3)+4*y=15 ↔ y=54/25 := by
  constructor <;> intro h <;> linarith

/-!
Exercise 95.4. Recover x and z. Prove uniqueness for the full three-equation system.

Hint. Use the interface value before rounding either interior reading.

Solution. Substitution gives x=73/25 and z=43/25. The reduced equation forces y uniquely and
then each local equation fixes its own unknown. Conversely the three left sides are 200/25,
75/25 and 375/25.
-/

theorem roomAssembly (x y z : ℝ) :
    (2*x+y=8 ∧ 3*z-y=3 ∧ x+2*z+4*y=15) ↔
      (x=73/25 ∧ y=54/25 ∧ z=43/25) := by
  constructor <;> rintro ⟨h,k,l⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

/-!
Scope. Substitution eliminates the interior unknown. The formula assumes the recovery map
has already been supplied.
-/

/-!
## 96. A two-grid error operator

[Read chapter 96](books/LinearAlgebra.pdf#page=365)

Prerequisites. 69 · Jacobi scaling and preconditioned systems • 76 · Explicit heat steps
with boundary data • 95 · Elimination across a shared interface.

A prolongation P lifts coarse coordinates, and a restriction R collects fine residuals. The
coarse matrix is RAP. An exact coarse solve can eliminate errors representable by P. Other
errors may survive, so a two-level scheme also uses a local smoothing step. Repeating the
construction on smaller grids gives a multilevel method.

Write S₁ and S₂ for the error maps of pre-smoothing and post-smoothing. With a linear coarse
solver T, one cycle has error map S₂(I−PTRA)S₁, read from right to left. A smoother aims to
damp variation within each neighborhood. The coarse solve uses the restricted residual to
correct the remaining large-scale component. Success depends on the interaction of both
operations.

With RAP invertible, put T=(RAP)⁻¹. Taking the same smoother S on both sides gives
S(I−P(RAP)⁻¹RA)S. This middle step is iterative refinement as in Chapter 70, with PTRA
acting on the current error. Its approximate inverse PTR acts on the residual. For an error
invisible to RA the middle step alone changes nothing.

Example 96.1. Use the identity for A and T. Let P duplicate a scalar and R average a pair.
Then R(Pz) = (z+z)/2 = z, so the coarse correction removes (3,3) exactly.
-/

theorem case96 (z : ℝ) :
    (z+z)/2 = z ∧ ((3:ℝ)-(3+3)/2,(3:ℝ)-(3+3)/2) = (0,0) := by
  exact ⟨by ring, by norm_num⟩

/-!
Theorem 96.1. If T is a left inverse of the coarse operator RAP, the error map e ↦ e−PTRAe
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
### Problems
-/

/-!
Exercise 96.1. With A and T equal to identities, let R average the entries and let P
duplicate a scalar. Compute the coarse correction on (1,−1).

Hint. Work out the restricted residual before trying to prolong it. Does adding the two
entries leave any coarse information?

Solution. The average of 1 and −1 is zero. Prolonging zero gives the zero vector, so
subtracting the correction leaves the oscillating error (1,−1).
-/

theorem workshop96 :
    let r := ((1:ℝ)+(-1))/2
    r = 0 ∧ (1-r,-1-r) = (1,-1) := by norm_num

/-!
### Practice lab 56 · Separate the mean from the contrast

Take A=I on pairs and use Pz=(z,z), R(x,y)=(x+y)/2. The coarse solve is the identity. To
design a smoother, think of a pair as the sum of a constant pair and a pair with mean zero.
-/

/-!
Exercise 96.2. Decompose any pair into a constant component and an oscillating component.

Hint. Compute half the sum m and half the difference d.

Solution. Adding gives (m+d,m−d)=(x,y). Applying R to the oscillating part (d,−d) gives
zero. The coarse correction leaves precisely this part.
-/

theorem pairComponents (x y : ℝ) :
    let m := (x+y)/2
    let d := (x-y)/2
    (m+d,m-d)=(x,y) ∧ (d + -d)/2=0 := by
  dsimp
  constructor
  · ext <;> ring
  · ring

/-!
Exercise 96.3. Apply the smoother S(x,y)=((3x+y)/4,(x+3y)/4). What happens to mean and
contrast?

Hint. Test the sum and the difference of the new entries.

Solution. The new sum is x+y. The new difference is (x−y)/2. Hence S preserves the mean and
halves the contrast.
-/

theorem pairDamping (x y : ℝ) :
    let a := (3*x+y)/4
    let b := (x+3*y)/4
    a+b=x+y ∧ a-b=(x-y)/2 := by
  dsimp
  constructor <;> ring

/-!
Exercise 96.4. Start with (8,0). Apply S, subtract the lifted mean, then apply S again. What
error survives?

Hint. The average after the first step is still four.

Solution. The smoothed pair is (6,2). Subtracting (4,4) gives (2,−2). The second smoothing
gives (1,−1). The constant mode is gone and the original contrast of four has fallen to one.
-/

theorem twoGridPair :
    let S := fun p : ℝ × ℝ => ((3*p.1+p.2)/4,(p.1+3*p.2)/4)
    let p := S (8,0)
    let m := (p.1+p.2)/2
    p=(6,2) ∧ m=4 ∧ S (p.1-m,p.2-m)=(1,-1) := by
  norm_num [Prod.ext_iff]

/-!
Scope. A left inverse on the coarse space removes every error in the prolongation range.
-/

/-!
## 97. Tikhonov regularization and penalty weights

[Read chapter 97](books/LinearAlgebra.pdf#page=367)

Prerequisites. 40 · Pseudoinverses and inverse problems • 61 · Conditioning and sensitivity
• 77 · Covariance, principal directions and ridge regression.

An inverse problem asks for an input from measurements. Small measurement error can lead to
large changes in the recovered input. A regularized fit minimizes a data loss F plus a
weight times a penalty G. In Tikhonov regularization these can be squared norms of a
residual and of the unknown. The comparison below needs only the two stated optimality
inequalities.

For finite real data and α>0, the objective ‖Az−b‖²+α‖z‖² has a unique minimizer. Indeed,
AᵀA+αI has positive quadratic form on every nonzero vector, so it is invertible. Solve
(AᵀA+αI)z₀=Aᵀb. At z₀+h the linear terms cancel, leaving the value at z₀ plus ‖Ah‖²+α‖h‖².
This gives existence, strict convexity and uniqueness. At α=0 a nonzero kernel can destroy
uniqueness.

In the singular coordinates of Chapter 40, each positive singular value σ contributes the
filter σ/(σ²+α) multiplying the corresponding left data coefficient. This follows by solving
the scalar normal equation (σ²+α)z=σb. As σ approaches zero, a fixed positive α drives the
filter to zero. The unregularized reciprocal diverges instead.

Example 97.1. Set F(z) = (z−2)² and G(z) = z². At weight zero the minimum occurs at 2. At
weight one the objective becomes 2(z−1)²+2, minimized at 1. The penalty therefore drops from
4 to 1.
-/

theorem case97 (z : ℝ) :
    0 ≤ (z-2)^2 ∧ (z-2)^2+z^2 = 2*(z-1)^2+2 ∧
    2 ≤ (z-2)^2+z^2 ∧ (2^2 : ℝ) = 4 ∧ (1^2 : ℝ) = 1 := by
  exact ⟨sq_nonneg _, by ring, by nlinarith [sq_nonneg (z-1)],
    by norm_num, by norm_num⟩

/-!
Theorem 97.1. For real α < β, suppose x beats or ties y for loss F+αG and y beats or ties x
for F+βG. Then G(y) ≤ G(x).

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
### Problems
-/

/-!
Exercise 97.1. For F(z) = (z−2)² and G(z) = z², minimize F+3G and compute the unpenalized
loss there.

Hint. Write the objective as 4z²−4z+4. Choose a square with the same quadratic and linear
terms. Compute the data loss separately.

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
### Practice lab 57 · Choosing a penalty from a bias budget

For observed value 2 and a nonnegative weight a, minimize J(z)=(z−2)²+az². Treat the choice
of a as a second inverse problem. How large can it be before the recovered value differs
from 2 by more than one half?
-/

/-!
Exercise 97.2. Prove the exact formula for the excess cost above a candidate c satisfying
(1+a)c=2.

Hint. Expand J(c+h) and isolate the coefficient of h.

Solution. The linear coefficient is 2((1+a)c−2)=0. Thus the excess is (1+a)h². When a≥0 this
is positive unless h=0, proving that c is the unique minimizer.
-/

theorem ridgeExcess (a c h : ℝ) (hc : (1+a)*c=2) :
    (c+h-2)^2+a*(c+h)^2-((c-2)^2+a*c^2) = (1+a)*h^2 := by
  linear_combination 2*h*hc

/-!
Exercise 97.3. With a=1/3, compute the unique minimizer and its objective value.

Hint. Look for a square centered at the stationary point.

Solution. The equation (4/3)c=2 gives c=3/2. Completing the square gives 1+(4/3)(z−3/2)².
Hence the minimum is 1 and equality forces z=3/2.
-/

theorem ridgeThird (z : ℝ) :
    (z-2)^2+z^2/3 = 1+4/3*(z-3/2)^2 ∧
    ((z-2)^2+z^2/3=1 ↔ z=3/2) := by
  constructor
  · ring
  · constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num

/-!
Exercise 97.4. Determine the admissible weights for which the minimizer is at least 3/2.

Hint. Use c=2/(1+a). The denominator is positive.

Solution. Since 0<c≤2, the budget asks for c≥3/2. Multiply by 1+a to get 3+3a≤4. The allowed
interval is 0≤a≤1/3.
-/

theorem ridgeBudget (a : ℝ) (ha : 0 ≤ a) :
    3/2 ≤ 2/(1+a) ↔ a ≤ 1/3 := by
  rw [le_div_iff₀ (by linarith : 0 < 1+a)]
  constructor <;> intro h <;> linarith

/-!
Scope. Two comparison inequalities suffice for monotonicity. Global minimizers automatically
give those comparisons.
-/

/-!
## 98. Rank-one completion and missing pivots

[Read chapter 98](books/LinearAlgebra.pdf#page=369)

Prerequisites. 18 · Four subspaces and products • 39 · Singular values and low rank • 78 ·
Dual bounds in linear and semidefinite optimization.

A mask specifies the entries that have been observed. Filling the others while imposing a
rank bound is matrix completion. For a two-row, two-column array, rank one means the rows
span a line. With a nonzero first entry the first row spans that line. This supplies a
testable constraint involving all four entries and a division whose denominator can be
checked.

Consider the possibilities for a missing lower right entry. A nonzero pivot gives a single
candidate. A zero pivot and two nonzero cross entries make the determinant nonzero for every
completion. A zero pivot with exactly one nonzero cross entry leaves a nonzero matrix of
determinant zero whatever the missing entry. If all observed entries vanish, the missing
entry itself must be nonzero for rank exactly one.

A convex relaxation fixes observed entries of X and minimizes its nuclear norm, the sum of
its singular values. In the language of Chapter 78 this is a semidefinite program. Minimize
(tr U+tr V)/2 subject to positivity of the block matrix with rows (U,X) and (Xᵀ,V). For
fixed X any feasible block matrix factors as a Gram matrix, so X=ABᵀ and the objective is
(‖A‖²\_F+‖B‖²\_F)/2. With a thin SVD X=PΣQᵀ, this bounds tr(PᵀXQ) by Cauchy–Schwarz and
orthogonal projection. Equality is attained by A=P√Σ and B=Q√Σ. The argument proves the
reformulation. Recovery of a particular unknown matrix needs additional hypotheses.

Example 98.1. The matrix with rows (2,6) and (5,d) has determinant 2d−30. A zero determinant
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
Theorem 98.1. For a matrix with rows (a,b) and (c,d) over a field, rank one and a ≠ 0 imply
ad = bc and d = bc/a.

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
### Problems
-/

/-!
Exercise 98.1. For rows (0,0) and (3,t), describe the image for every real t. Is the missing
entry unique under a rank-one constraint?

Hint. Act on an arbitrary pair and then solve for an input that gives any requested vertical
output.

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
### Practice lab 58 · Failure of identifiability

The observed entries are a=0, b=2 and c=0. The output of the matrix on (u,v) is (2v,dv).
Follow its image as d varies and test which additional measurement would identify d.
-/

/-!
Exercise 98.2. Show that for every d the set of outputs is exactly the line of multiples of
(2,d).

Hint. For the reverse inclusion choose u=0 and solve for v.

Solution. Every output has multiplier v. Conversely, an arbitrary multiple with multiplier t
is the output on (0,t). The line is nonzero because its generator has first entry 2.
-/

theorem completionImage (d x y : ℝ) :
    (∃ p : ℝ × ℝ, x=2*p.2 ∧ y=d*p.2) ↔
    (∃ t : ℝ, x=2*t ∧ y=d*t) := by
  constructor
  · rintro ⟨p,h,k⟩
    exact ⟨p.2,h,k⟩
  · rintro ⟨t,h,k⟩
    exact ⟨(0,t),h,k⟩

/-!
Exercise 98.3. Compare the completions d=0 and d=3 on both coordinate vectors.

Hint. The first column is fixed at zero.

Solution. Both give zero on the first input. The second input gives (2,0) or (2,3). One
measurement on the second axis distinguishes the two rank-one completions.
-/

theorem completionProbe :
    let T := fun (d : ℝ) (v : ℝ × ℝ) => (2*v.2,d*v.2)
    T 0 (1,0) = T 3 (1,0) ∧ T 0 (0,1) ≠ T 3 (0,1) := by
  norm_num [Prod.ext_iff]

/-!
Exercise 98.4. Change the third observation to c=1. Can any d give rank one?

Hint. The missing entry is multiplied by zero in the determinant.

Solution. The determinant equals 0·d−2·1=−2 for every d. The completed matrix always has
rank two.
-/

theorem completionObstruction (d : ℝ) :
    (!![0,2;1,d] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  have h : (!![0,2;1,d] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    norm_num [Matrix.det_fin_two]
  simpa using Matrix.rank_of_det_ne_zero h

/-!
Scope. The first implication uses the minor equation. The second derives it from matrix rank
one and rules out division by zero.
-/

/-!
## 99. Linearizing quadratic eigenvalue problems

[Read chapter 99](books/LinearAlgebra.pdf#page=371)

Prerequisites. 28 · Cayley–Hamilton and polynomials • 64 · Power iteration and a QR step •
91 · Finite and infinite eigenvectors under changes of coordinates.

For the quadratic pencil D+μC+μ²M a mode consists of a scalar μ and a nonzero vector x
annihilated by that pencil. Set y=μx to trade the quadratic term for an extra variable. The
resulting two equations are linear in the enlarged state for fixed μ, with coefficients
affine in μ.

Stack the unknowns as the column (x,y) with y=μx. The left block matrix has rows (0,I) and
(−D,−C). The right block matrix has rows (I,0) and (0,M). The first matrix times the column
equals μ times the second matrix times the same column. A nonzero column forces x≠0 by the
first row. If M is invertible the ordinary companion matrix has rows (0,I) and
(−M⁻¹D,−M⁻¹C).

More generally let the square matrix polynomial be ∑ⱼ Aⱼ μʲ, with j from zero to d and d≥1.
Use d blocks x₀,…,x\_\{d−1\}. The first d−1 equations x\_\{j+1\}=μxⱼ force xⱼ=μʲx₀. The last
equation is −∑\_\{j<d\} Aⱼ xⱼ=μA\_d x\_\{d−1\}. Substitution gives exactly the polynomial
equation at x₀. Conversely its solution supplies every block. This describes finite
eigenvalues even if the leading matrix is singular.

Example 99.1. In the scalar oscillator D = 4, C = 0 and M = 1, any nonzero mode requires
μ²+4 = 0. Over the complex numbers the polynomial factors as (μ−2i)(μ+2i). The two possible
values are 2i and −2i.
-/

theorem case99 (t : ℂ) :
    t^2+4 = 0 ↔ t = 2*Complex.I ∨ t = -(2*Complex.I) := by
  have h : t^2+4 = (t-2*Complex.I)*(t+2*Complex.I) := by
    rw [mul_comm (t-2*Complex.I), ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-!
Theorem 99.1. Given y = μx, the companion equation −Dx−Cy = μMy is equivalent to Dx+μCx+μ²Mx
= 0 for linear maps D,C,M.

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
### Problems
-/

/-!
Exercise 99.1. With D = 2, C = 3 and M = 1, find both modes and their companion vectors for
x = 1.

Hint. Look for two factors of the scalar quadratic. For each root μ, use the first companion
equation to determine the second coordinate.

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
### Practice lab 59 · Two modes and their lifted states

Set M=I, C=0 and D=diag(−1,−4). The real quadratic problem is (μ²−1)x₁=0 and (μ²−4)x₂=0. A
mode direction and its growth rate must both be specified.
-/

/-!
Exercise 99.2. Find the real rates admitting a nonzero vector along the second coordinate
axis.

Hint. Cancel its nonzero second coordinate before factoring.

Solution. Cancellation gives μ²−4=0. Factoring as (μ−2)(μ+2) yields exactly 2 and −2.
-/

theorem oscillatorSecond (u z : ℝ) (hz : z ≠ 0) :
    (u^2-4)*z=0 ↔ u=2 ∨ u= -2 := by
  have h : u^2-4=(u-2)*(u-(-2)) := by ring
  simp only [h, mul_eq_zero, hz, sub_eq_zero, or_false]

/-!
Exercise 99.3. Can a single mode have both coordinates nonzero?

Hint. Compare the two required values of μ².

Solution. A nonzero first coordinate forces μ²=1 and a nonzero second forces μ²=4. These
cannot hold together. Thus every mode lies on one of the two axes.
-/

theorem oscillatorAxes (u x y : ℝ) (h : (u^2-1)*x=0) (k : (u^2-4)*y=0) :
    x=0 ∨ y=0 := by
  by_cases hx : x=0
  · exact Or.inl hx
  right
  have h1 := (mul_eq_zero.mp h).resolve_right hx
  exact (mul_eq_zero.mp k).resolve_left (by linarith)

/-!
Exercise 99.4. Verify the lifted states for rates 1 and −2 with first blocks e₁ and e₂
respectively.

Hint. Act on (x₁,x₂,y₁,y₂) by sending it to (y₁,y₂,x₁,4x₂).

Solution. The states are (1,0,1,0) and (0,1,0,−2). The first maps to itself. The second maps
to (0,−2,0,4), which is −2 times the second state.
-/

theorem oscillatorLifts :
    let A := fun x y u v : ℝ => (u,v,x,4*y)
    A 1 0 1 0 = (1,0,1,0) ∧ A 0 1 0 (-2) = (0,-2,0,4) := by
  norm_num

/-!
Scope. Substitution gives the companion equivalence. An eigenmode requires a nonzero first
component vector.
-/

/-!
## 100. Model reduction on invariant subspaces

[Read chapter 100](books/LinearAlgebra.pdf#page=373)

Prerequisites. 49 · Cyclic representations and intertwiners • 66 · Krylov spaces and Arnoldi
breakdown • 75 · Reachability, observability and the Kalman rank test.

A lifting map P represents a large state by fewer coordinates. A reduced update B is exact
on the represented states if AP=PB. Otherwise the defect AP−PB introduces a fresh error at
each step. The proof for powers explains why exactness for one update is sufficient,
including at the zeroth step.

For an injective P, exact invariance means the image of AP lies in the range of P. Each APz
then has unique reduced coordinates Bz. Taking differences shows this assignment is linear.
For a chosen approximate B let D=AP−PB. If x advances by A and z by B then the error x−Pz
advances to A(x−Pz)+Dz. Even a small defect can be amplified when repeated.

For real trial and test bases P,W with WᵀP=I, the Petrov–Galerkin condition Wᵀ(AP−PB)=0
determines B=WᵀAP. With an orthonormal P and W=P this is ordinary Galerkin projection. For
compatible operator norms the one-step error satisfies ‖e′‖≤‖A‖‖e‖+‖D‖‖z‖ by the triangle
inequality. If ‖A‖≤a<1 and ‖Dz‖≤b at every step, substitution and the finite geometric sum
give ‖eₖ‖≤aᵏ‖e₀‖+b(1−aᵏ)/(1−a).

Example 100.1. Take A = diag(2,3), Pz = (z,0), and Bz = 2z. Then A(Pz) = (2z,0) = P(Bz).
After k steps the lifted state is (2ᵏz,0), agreeing with every full update on this axis.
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
Theorem 100.1. If the full and reduced linear operators A,B satisfy AP = PB for a lifting
map P, then AᵏP = PBᵏ for every natural k.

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
### Problems
-/

/-!
Exercise 100.1. For A = diag(2,3) and Pz = (z,z), can any scalar B satisfy AP = PB?

Hint. Apply both sides to z=1. Compare the two entries of each resulting vector.

Solution. At z = 1 the full update gives (2,3). Every lifted reduced state has equal
coordinates, so even this first update fails.
-/

theorem workshop100 : ¬ ∃ b : ℝ, ((2,3) : ℝ × ℝ) = (b,b) := by
  rintro ⟨b,h⟩
  have e := Prod.ext_iff.mp h
  norm_num at e
  linarith

/-!
### Practice lab 60 · One small tilt, many time steps

Keep A=diag(2,3) and Bz=2z. Tilt the lifting line to Pz=(z,εz). Use the second coordinate to
measure the defect of this approximation.
-/

/-!
Exercise 100.2. Compute the one-step defect and identify the tilt giving exactness on every
input.

Hint. Subtract the second components 3εz and 2εz. Test z=1.

Solution. The defect is (0,εz), so ε=0 works for every z. Conversely, exactness at z=1
forces ε=0.
-/

theorem tiltExact (e : ℝ) :
    (∀ z : ℝ, 3*(e*z)=e*(2*z)) ↔ e=0 := by
  constructor
  · intro h
    linarith [h 1]
  · rintro rfl z
    ring

/-!
Exercise 100.3. For ε=1/100 and z=1, compare full and reduced second components after four
updates.

Hint. The full dynamics multiplies the second component by three each step.

Solution. The full value is 81/100. The lifted value is 16/100. Their discrepancy is
65/100=13/20 even though the one-step discrepancy was only 1/100.
-/

theorem tiltFourth :
    (3^4/100 : ℝ)=81/100 ∧ (2^4/100 : ℝ)=16/100 ∧
      (3^4/100-2^4/100 : ℝ)=13/20 := by
  norm_num

/-!
Exercise 100.4. Derive a recurrence for the second-coordinate error starting at (1,ε).

Hint. At step k the exact and lifted second coordinates are 3ᵏε and 2ᵏε.

Solution. Subtract after one more update. The new difference equals three times the old
difference plus the defect ε2ᵏ from the current reduced state. This separates amplification
from fresh error.
-/

theorem tiltRecurrence (e : ℝ) (k : ℕ) :
    (3^(k+1)-2^(k+1))*e = 3*((3^k-2^k)*e)+e*2^k := by
  rw [pow_succ, pow_succ]
  ring

/-!
Scope. Exact intertwining propagates to all natural powers, including the zeroth power.
-/

/-!
## 101. Moments of a finite random spectrum

[Read chapter 101](books/LinearAlgebra.pdf#page=375)

Part 11 · Randomness, tensors and operators. A random variable assigns a number to each
outcome. Two finite experiments are independent if each joint outcome has probability equal
to the product of its marginal probabilities. Variance is the mean squared deviation from
the mean. Start by checking a matrix identity at each outcome before averaging.

Prerequisites. 24 · Trace and cyclic symmetry • 37 · The finite spectral theorem • 60 ·
Trace and Hilbert–Schmidt energy.

A random matrix assigns a matrix to each outcome. For a finite experiment the expectation of
a quantity is its probability-weighted average. The empirical spectral distribution of a
symmetric matrix puts mass 1/n at each eigenvalue with multiplicity. Its second moment is
the mean of their squares, so diagonalization reduces this statistic to a trace for each
outcome.

For a symmetric matrix, expanding the kth trace sums products along all closed walks of
length k on the index set. For independent centered entries above and on the diagonal in a
finite experiment, a walk using an unordered edge exactly once has zero expectation. The
factor on that edge has mean zero and is independent of the remaining product. This is the
first cancellation in the moment method. For large Wigner matrices, a comparison density is
the semicircle √(4−s²)/(2π) for |s|≤2, zero elsewhere. Matching only its second moment
cannot establish a limiting law.

Outlook. Wigner’s semicircle law in a sign model says the following. Choose independent fair
signs on and above the diagonal, reflect across it and divide all entries by √n. The
empirical measure placing mass 1/n at each eigenvalue with multiplicity converges weakly in
probability to the semicircle measure above. Equivalently, test against each bounded
continuous function and take convergence in probability of its averages. See Appendix B for
probability conventions. This limit law is quoted as context.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 101.1. Take the real symmetric matrix with rows (0,2) and (2,0). Squaring gives
diagonal entries 4 and 4, with zero off the diagonal. Thus tr(A²) = 8, agreeing with the sum
of all squared entries.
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
Theorem 101.1. For a real symmetric matrix A, tr(A²) equals the sum of all squared entries.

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
### Problems
-/

/-!
Exercise 101.1. Let A be real symmetric of positive size n with each entry of square 1/n.
Compute tr(A²)/n.

Hint. Count all entries, including the symmetric copies below the diagonal, before dividing
by the size of the matrix.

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
### Practice lab 61 · A two-dimensional Wigner model

Choose a,b,c independently from −1 and 1, each sign equally likely. Put W=U/√2 for the
symmetric matrix U with rows (a,b) and (b,c). The same b occurs on both sides of the
diagonal. The kth empirical moment is tr(Wᵏ)/2.
-/

/-!
Exercise 101.2. Compute the second moment in every outcome, before taking an expectation.

Hint. The two diagonal entries of U² are a²+b² and b²+c².

Solution. Both are 2. Passing from U² to W² divides each by 2. The normalized trace is
therefore (1+1)/2=1 for all eight outcomes.
-/

theorem wignerSecond (a b c : ℝ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) :
    ((a^2+b^2)/2+(b^2+c^2)/2)/2 = 1 := by
  rw [ha,hb,hc]
  norm_num

/-!
Exercise 101.3. Determine the off-diagonal entry of W². When does W² equal I?

Hint. The two off-diagonal entries agree. Factor out b.

Solution. The upper entry is (ab+bc)/2=b(a+c)/2. Since b is a sign, it vanishes precisely
when a=−c. Both diagonal entries are already one.
-/

theorem wignerCancellation (a b c : ℝ) (hb : b ≠ 0) :
    (a*b+b*c)/2=0 ↔ a= -c := by
  rw [show (a*b+b*c)/2 = b*((a+c)/2) by ring, mul_eq_zero]
  simp only [hb, false_or]
  constructor <;> intro h <;> linarith

/-!
Exercise 101.4. Find the empirical fourth moment in the two cases a=−c and a=c. Compute its
expectation.

Hint. Square W², whose diagonal entries are one. The off-diagonal entry is zero or ab.

Solution. The normalized trace of the square of this matrix is one plus the square of its
off-diagonal entry. Thus the fourth moment is 1 or 2. Exactly half the outcomes satisfy each
case. The expected fourth moment is 3/2.
-/

theorem wignerFourth (a b : ℝ) (ha : a^2=1) (hb : b^2=1) :
    1+((a*b+b*(-a))/2)^2=1 ∧ 1+((a*b+b*a)/2)^2=2 ∧
    ((1+2)/2 : ℝ)=3/2 := by
  constructor
  · ring
  constructor
  · rw [show (a*b+b*a)/2 = a*b by ring, mul_pow, ha, hb]
    norm_num
  · norm_num

/-!
Scope. The symmetric trace identity is deterministic. A limiting spectral distribution
requires probabilistic hypotheses.
-/

/-!
## 102. Centering and sample covariance

[Read chapter 102](books/LinearAlgebra.pdf#page=377)

Prerequisites. 35 · Least squares and normal equations • 77 · Covariance, principal
directions and ridge regression • 101 · Moments of a finite random spectrum.

Place observations in rows and subtract the mean of each feature column. The centered
columns lie in the hyperplane perpendicular to the all-ones vector. A Gram matrix records
their pairwise dot products. The sample covariance divides this matrix by m−1 for m greater
than one. Such scaling preserves the kernel. With more features than observations this
kernel must be large.

More explicitly, with row observations rᵢ, set the mean m̄ to their sum divided by their
number m. Form the array X with rows rᵢ−m̄. The sample covariance C=XᵀX/(m−1) has entries
given by sums of products of centered coordinates divided by m−1. For a test direction v,
vᵀCv=‖Xv‖²/(m−1), so a kernel direction means every original observation had the same
projection on v.

Why m−1? Take m>1 independent observations with a common distribution, mean μ and finite
covariance Σ. Write Yᵢ for the centered column rᵢᵀ−μ. The centered scatter is ∑YᵢYᵢᵀ−mȲȲᵀ.
Its first term has expectation mΣ. In the second term, cross products of distinct
observations have expectation zero by independence, leaving m·mΣ/m²=Σ. Thus division by m−1
gives an unbiased estimator.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 102.1. A data matrix with three observations of ten features maps ten coordinates
into three. Its Gram matrix has ten rows and ten columns but the same rank as the data, at
most three even before centering.
-/

theorem case102 (X : Matrix (Fin 3) (Fin 10) ℝ) :
    (Xᵀ*X).rank ≤ 3 := by
  rw [Matrix.rank_transpose_mul_self]
  exact Matrix.rank_le_height X

/-!
Theorem 102.1. If a real data matrix X has m rows, the rank of XᵀX is at most m.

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
Theorem 102.2. Split real data into two nonempty groups of sizes m,n, means a,b and
within-group sums of squared deviations U,V. Around their pooled mean c the combined sum
is U+V+mn(a−b)²/(m+n).

Proof. In the first group expand each deviation as (x−a)+(a−c). The cross terms sum to
zero because a is the mean. This gives U+m(a−c)² and similarly V+n(b−c)². Substitute
c=(ma+nb)/(m+n). The differences become n(a−b)/(m+n) and m(b−a)/(m+n). Squaring and
collecting gives the formula. The Lean identity checks this pooling step for any positive
real weights.
-/

theorem pooledScatter (m n a b U V : ℝ) (hm : 0 < m) (hn : 0 < n) :
    let c := (m*a+n*b)/(m+n)
    U+m*(a-c)^2+(V+n*(b-c)^2) = U+V+m*n*(a-b)^2/(m+n) := by
  dsimp only
  have h : m+n ≠ 0 := (add_pos hm hn).ne'
  field_simp
  ring

/-!
Theorem 102.3. If a real matrix X has m≥1 rows and each column sums to zero, then
rank(XᵀX)≤m−1.

Proof. Multiply Xᵀ by the vector of m ones. Its jth output is the sum of column j of X,
hence zero. Since m≥1, the vector of ones is nonzero. The kernel of Xᵀ has dimension at
least one, so Theorem 17.1 gives rank(Xᵀ)≤m−1. Transposition preserves rank by Theorem 18.4
and the Gram matrix has the same rank as X by Theorem 35.1. This proves the claim without
assuming that the observations are independent.
-/

theorem centeredGramRank {m n : Type} [Fintype m] [Fintype n] [Nonempty m]
    (X : Matrix m n ℝ) (hc : ∀ j, ∑ i, X i j = 0) :
    (Xᵀ * X).rank < Fintype.card m := by
  have h : (1 : m → ℝ) ∈ Xᵀ.mulVecLin.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j
    simpa [Matrix.mulVec, dotProduct] using hc j
  have pos : 0 < finrank ℝ Xᵀ.mulVecLin.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1,h⟩, fun hz => one_ne_zero (congrArg Subtype.val hz)⟩
  rw [Matrix.rank_transpose_mul_self, ← Matrix.rank_transpose X]
  have dims := Xᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at dims
  change finrank ℝ Xᵀ.mulVecLin.range < _
  omega

/-!
Lemma 102.1. Let X be any real 50 by 200 matrix of rank at most 49. Then the kernel of
XᵀX has dimension at least 151.

Proof. Theorem 35.1 gives rank(XᵀX)=rank X≤49. The Gram matrix acts on a space of
dimension 200. Its kernel therefore has dimension 200−rank(XᵀX)≥151 by Theorem 17.1.
The argument applies even when the loss of rank has another cause, such as a repeated row.
-/

theorem gramNullityOfRankBound (X : Matrix (Fin 50) (Fin 200) ℝ) (h : X.rank ≤ 49) :
    151 ≤ finrank ℝ (LinearMap.ker (Xᵀ * X).mulVecLin) := by
  have e := (Xᵀ * X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at e
  have r : finrank ℝ (LinearMap.range (Xᵀ * X).mulVecLin) ≤ 49 :=
    (Matrix.rank_transpose_mul_self X).le.trans h
  omega

/-!
### Problems
-/

/-!
Exercise 102.1. A centered 50 by 200 data matrix X has rank at most 49 because every column
is perpendicular to the all-ones vector. Deduce a lower bound for the nullity of XᵀX.

Hint. First transfer the rank constraint from X to its Gram matrix. Then use the number of
columns as the domain dimension.

Solution. Centering is precisely the column sum condition in Theorem 102.3. With 50 rows,
the rank of the Gram matrix is at most 49. Rank–nullity in dimension 200 gives nullity at
least 200−49=151.
-/

theorem workshop102 (X : Matrix (Fin 50) (Fin 200) ℝ)
    (hc : ∀ j, ∑ i, X i j = 0) :
    151 ≤ finrank ℝ (LinearMap.ker (Xᵀ * X).mulVecLin) := by
  have e := (Xᵀ * X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at e
  have r : finrank ℝ (LinearMap.range (Xᵀ * X).mulVecLin) < 50 := by
    have k := centeredGramRank X hc
    rw [Fintype.card_fin] at k
    exact k
  omega

/-!
### Practice lab 62 · Three measurements in two coordinates

Use the row observations (1,2), (2,1) and (3,3). Separate the effects of translation and
spread. Keep the divisor m−1 throughout.
-/

/-!
Exercise 102.2. Find the two means and verify that each centered column sums to zero.

Hint. Compute a separate average for each feature.

Solution. The mean is (2,2). The three centered rows are (−1,0), (0,−1), (1,1). The positive
entry in each column cancels its negative entry.
-/

theorem centeredTriple :
    let a := ((1:ℝ)+2+3)/3
    let b := ((2:ℝ)+1+3)/3
    (a,b)=(2,2) ∧ (1-a)+(2-a)+(3-a)=0 ∧ (2-b)+(1-b)+(3-b)=0 := by
  norm_num

/-!
Exercise 102.3. Compute all four covariance entries. Are the observations uncorrelated in
these coordinates?

Hint. The third centered row is the only one with two nonzero entries.

Solution. Each column has squared norm two and their dot product is one. Dividing by two
gives covariance rows (1,1/2) and (1/2,1). The sample covariance between features is
positive.
-/

theorem tripleCovariance :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![-1,0;0,-1;1,1]
    (1/2 : ℝ) • (Xᵀ * X) = !![1,1/2;1/2,1] := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Matrix.mul_apply, Fin.sum_univ_succ]

/-!
Exercise 102.4. Compare the variances along the unit directions parallel to (1,1) and
(1,−1).

Hint. For either direction compute the covariance quadratic form on the unnormalized vector
and divide by two.

Solution. The quadratic form is x²+xy+y². It gives 3 and 1 on the two vectors. After
normalization the variances are 3/2 and 1/2. Their sum recovers the trace.
-/

theorem tripleVariances :
    let V := fun x y : ℝ => x^2+x*y+y^2
    V 1 1/2=3/2 ∧ V 1 (-1)/2=1/2 ∧ V 1 1/2 + V 1 (-1)/2=2 := by
  norm_num

/-!
Scope. The row count bounds Gram rank. Centering can lower this upper bound further.
-/

/-!
## 103. Variance of signed matrix sums

[Read chapter 103](books/LinearAlgebra.pdf#page=380)

Prerequisites. 38 · Quadratic forms and positivity • 52 · Positive cones and order • 101 ·
Moments of a finite random spectrum.

Independent signs take every joint sign pattern with equal probability. In the square of a
signed sum, averaging cancels terms with a single occurrence of a given sign. The remaining
matrix is a second moment. Bounding the probability of large deviations requires further
estimates. One must keep AB and BA distinct throughout the expansion.

For a centered symmetric random matrix Z use E(Z²) as the matrix variance. In any unit
direction v, the squared response ‖Zv‖² equals vᵀZ²v. On an event where ‖Zv‖≥t>0 the squared
response contributes at least t². Thus the event probability times t² is bounded by
vᵀE(Z²)v. This elementary bound concerns one fixed vector. Matrix Chernoff estimates for
sums of independent positive matrices and Bernstein estimates for centered bounded summands
seek exponentially small tails for extreme eigenvalues. The finite calculation below uses
neither estimate.

Outlook. For independent mean-zero real symmetric d by d matrices Xᵢ with spectral norm at
most L>0 almost surely, set v=‖∑ᵢ E(Xᵢ²)‖₂. Tropp’s matrix Bernstein inequality bounds the
probability that ‖∑ᵢ Xᵢ‖₂≥t by 2d exp(−t²/(2(v+Lt/3))) for t>0. Applying the one-sided
estimate to both signs accounts for the factor two. We quote the tail inequality here to
distinguish its simultaneous control from a variance calculation.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 103.1. Give two real square matrices independent uniform signs. Averaging the
squares of all four possible signed sums cancels both cross products. The result is A²+B²,
with no need to commute A and B.
-/

theorem case103 {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) :
    (A+B)^2 + (A-B)^2 + (-A+B)^2 + (-A-B)^2 =
      4*(A^2+B^2) := by
  noncomm_ring

/-!
Theorem 103.1. For real square matrices A,B, (A+B)² + (A−B)² = 2(A²+B²) without a
commutation assumption.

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
### Problems
-/

/-!
Exercise 103.1. For A = diag(3,0) and B = diag(0,4), compute the variance proxy norm
‖A²+B²‖₂.

Hint. Square the two diagonal matrices separately. The spectral norm of a diagonal matrix is
the largest absolute diagonal entry.

Solution. The sum is diag(9,16). Its largest singular value is 16. The variance scale after
taking a square root is 4.
-/

theorem workshop103 (x y : ℝ) :
    (9*x)^2 + (16*y)^2 ≤ 16^2*(x^2+y^2) ∧
    ((9*0)^2 + (16*1)^2 : ℝ) = 16^2 ∧ Real.sqrt 16 = 4 := by
  refine ⟨by nlinarith [sq_nonneg x], by norm_num, ?_⟩
  rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num

/-!
### Practice lab 63 · Signs on two noncommuting matrices

Take A with rows (1,0),(0,−1) and B with rows (0,1),(1,0). For independent equiprobable
signs s and t let Z=sA+tB. Each sign has mean zero, so Z is centered.
-/

/-!
Exercise 103.2. Compute AB and BA. Why can their sum vanish while neither factor vanishes?

Hint. A acting on the left changes a row sign. Acting on the right it changes a column sign.

Solution. AB has rows (0,1),(−1,0). BA has the opposite entries. Their sum vanishes by
anticommutation.
-/

theorem signedAnticommuting :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
    A*B = !![0,1;-1,0] ∧ B*A = !![0,-1;1,0] := by
  norm_num [Matrix.mul_fin_two]

/-!
Exercise 103.3. Compute Z² and hence the matrix variance without enumerating the four
outcomes.

Hint. Expand the two diagonal entries and the two off-diagonal entries separately.

Solution. The mixed terms cancel, and both diagonal entries are s²+t²=2. Thus Z² is always
2I and so is its average.
-/

theorem signedSquare (s t : ℝ) (hs : s^2=1) (ht : t^2=1) :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![s,t;t,-s]
    Z*Z = !![2,0;0,2] := by
  intro Z
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith

/-!
Exercise 103.4. For a unit input (x,y), compute the squared output length. Can it reach
four?

Hint. The output is (sx+ty,tx−sy).

Solution. Expanding the squares cancels the xy terms. The remaining value is
(s²+t²)(x²+y²)=2, strictly below four. A threshold of two on the length is never reached.
-/

theorem signedResponse (s t x y : ℝ) (hs : s^2=1) (ht : t^2=1)
    (hu : x^2+y^2=1) : (s*x+t*y)^2+(t*x-s*y)^2=2 := by
  calc
    _ = (s^2+t^2)*(x^2+y^2) := by ring
    _ = 2 := by rw [hs,ht,hu]; norm_num

/-!
Scope. Opposite signs cancel both mixed products before taking norms or expectations.
-/

/-!
## 104. Distance tests for finite sketches

[Read chapter 104](books/LinearAlgebra.pdf#page=382)

Prerequisites. 17 · Rank and nullity • 31 · Inner products and inequalities • 103 · Variance
of signed matrix sums.

A sketch is a linear map used to replace a large object by fewer measurements. A subspace
embedding bounds lengths above and below on a specified subspace. The lower bound prevents
distinct inputs there from colliding. Outside that subspace a kernel can remain. A random
choice describes how the map is drawn. The test below concerns a fixed realization.

The finite-set question behind the Johnson–Lindenstrauss lemma is whether one map preserves
all pairwise squared distances within factors 1−ε and 1+ε. This asks for control of finitely
many differences. With four points there are six pairs. If each pair fails with probability
at most δ/6, the total failure probability is at most δ by adding the six upper bounds. The
union bound needs no independence. A dimension guarantee for a particular random
construction would also need a bound for one pair.

Outlook. The Johnson–Lindenstrauss lemma guarantees that for n≥2 points in real Euclidean
space and 0<ε<1 there exists a linear map into dimension at most C ε⁻² log n preserving all
these squared distances to the stated relative accuracy, for a universal C. We quote this
result for finite sets. A kernel vector outside the set of pairwise differences need never
be tested. The injectivity result below imposes a stronger, global lower bound.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 104.1. Scale the plane by diag(1/2,2). The squared output is x²/4+4y². Subtracting a
quarter of the squared input leaves 15y²/4, which is nonnegative. Hence the lower norm
factor is 1/2, sharp on the first axis.
-/

theorem case104 (x y : ℝ) :
    (x/2)^2+(2*y)^2 - (x^2+y^2)/4 = 15*y^2/4 ∧
    (x^2+y^2)/4 ≤ (x/2)^2+(2*y)^2 := by
  exact ⟨by ring, by nlinarith [sq_nonneg y]⟩

/-!
Theorem 104.1. A linear endomorphism S of a real inner product space satisfying c‖x‖ ≤ ‖Sx‖
for all x with c > 0 is injective.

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
### Problems
-/

/-!
Exercise 104.1. Can a real linear map from eight coordinates to four satisfy a uniform
positive lower norm bound?

Hint. Test a vector in the kernel. Compare the resulting injectivity condition with the two
dimensions.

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
### Practice lab 64 · A square in three dimensions

Embed the four points (x,y,1), with x and y independently chosen from 0 and 1, in the plane
by deleting one coordinate. First choose the best coordinate to delete. Then choose a
coordinate uniformly at random.
-/

/-!
Exercise 104.2. Verify that dropping the third coordinate preserves all six distances at
once.

Hint. Subtract two points before taking the squared norm.

Solution. The last coordinate of the difference is always zero. Its square contributes
nothing. The argument works for every pair in the entire horizontal plane at height one.
-/

theorem horizontalDistances (x y u v : ℝ) :
    (x-u)^2+(y-v)^2+(1-1)^2=(x-u)^2+(y-v)^2 := by
  ring

/-!
Exercise 104.3. Find an edge that collapses if x is dropped and one that collapses if y is
dropped.

Hint. Use (0,0,1) as the common initial vertex.

Solution. The vertex (1,0,1) loses its only differing coordinate when x is deleted. The
vertex (0,1,1) does the same when y is deleted. Each original edge has length one and each
resulting distance is zero.
-/

theorem collapsedSquareEdges :
    let dx := fun _x y z : ℝ => (y,z)
    let dy := fun x _y z : ℝ => (x,z)
    dx 0 0 1=dx 1 0 1 ∧ dy 0 0 1=dy 0 1 1 ∧
      ((1:ℝ)-0)^2+(0-0)^2+(1-1)^2=1 := by
  norm_num

/-!
Exercise 104.4. For 0≤ε<1 find the probability of satisfying the lower bound on every edge.
What is the chance that at least one of two independent draws works?

Hint. A collapsed unit edge would require 1−ε≤0.

Solution. Only dropping the third coordinate works. The probability is 1/3. Both independent
trials fail with probability (2/3)², leaving success probability 5/9.
-/

theorem randomDeletion (e : ℝ) (he : e < 1) :
    ¬ (1-e ≤ 0) ∧ (1-(1-1/3)^2 : ℝ)=5/9 := by
  constructor
  · linarith
  · norm_num

/-!
Scope. A uniform positive lower bound implies injectivity. Random construction of such a map
is a separate question.
-/

/-!
## 105. Randomized range finding

[Read chapter 105](books/LinearAlgebra.pdf#page=384)

Prerequisites. 33 · Projection and best approximation • 39 · Singular values and low rank •
104 · Distance tests for finite sketches.

A range finder probes A with columns of Ω. An orthonormal basis Q of the resulting column
space gives the projector QQᵀ. The residual operator measures the output discarded by the
projector. A test using the construction probes alone is guaranteed to vanish, so reserve a
fresh column to check a different direction.

For target rank k, draw k+p test columns, using p extra columns for oversampling. Form Y=AΩ
and orthonormalize its independent columns to get Q. Compress to QᵀA and lift a reduced
output by Q. A power iteration replaces Y by A(AᵀY) before extracting a basis, with
orthonormalization between products for numerical stability. In singular coordinates each
such step multiplies a left singular component by σ². A direction absent from the sample
stays absent.

Outlook. For real m by n input, draw Ω with independent standard normal entries and obtain Q
by a thin QR factorization of Y, retaining a basis for its range. For k≥2, p≥2 and
k+p≤min(m,n), the expected Frobenius norm of (I−QQᵀ)A is at most √(1+k/(p−1)) times the
square root of the sum of squared singular values beyond k. This is the average Frobenius
error bound of Halko, Martinsson and Tropp, quoted for the initial sketch. It controls a
mean over sketches, while a fresh probe examines one computed basis.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 105.1. With A = diag(9,1), Ω = e₁ and P the first-axis projection, the sketch is
(9,0). Its projection is unchanged. The residual operator sends (x,y) to (0,y), so it has
norm one despite vanishing on Ω.
-/

theorem case105 (x y : ℝ) :
    ((9*x,y) - (9*x,0) : ℝ × ℝ) = (0,y) ∧
    y^2 ≤ x^2+y^2 ∧ ((1:ℝ)^2 = 0^2+1^2) := by
  exact ⟨by simp, le_add_of_nonneg_left (sq_nonneg _),
    by norm_num⟩

/-!
Theorem 105.1. If a square real matrix P fixes the sketch Y = AΩ, then (A−PA)Ω = 0.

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
### Problems
-/

/-!
Exercise 105.1. For A = diag(9,1) and P = diag(1,0), compare the residual A−PA on the
construction vector e₁ and a fresh probe e₂.

Hint. For each coordinate input, compute A first. Which output lies in the range of P?

Solution. The first column is fixed by P, giving residual zero. The second column is killed
by P, giving residual e₂. Testing only the construction column conceals the second error.
-/

theorem workshop105 :
    let A := fun v : ℝ × ℝ => (9*v.1,v.2)
    let P := fun v : ℝ × ℝ => (v.1,(0 : ℝ))
    A (1,0) - P (A (1,0)) = 0 ∧ A (0,1) - P (A (0,1)) = (0,1) := by
  norm_num [Prod.ext_iff]

/-!
### Practice lab 65 · A four-row range from one sample

Let A send (u,v) to (u,v,u,v). Its columns are orthogonal with squared length two. Draw a
single probe (1,s) with s equal to 1 or −1. Suppose the sampled line is used as the entire
estimated range.
-/

/-!
Exercise 105.2. Show that the sample and the image of (1,−s) are nonzero and perpendicular.

Hint. The two vectors are y=(1,s,1,s) and z=(1,−s,1,−s).

Solution. Their squared lengths are four, and their dot product is 2−2s²=0. Thus the
one-dimensional estimate misses an independent range direction entirely.
-/

theorem rangeProbePair (s : ℝ) (hs : s^2=1) :
    1+s^2+1+s^2=4 ∧ 1+(-s)^2+1+(-s)^2=4 ∧
      1+s*(-s)+1+s*(-s)=0 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-!
Exercise 105.3. Can power iteration reveal the missing direction from y alone?

Hint. Compute Aᵀ on a vector by adding the first and third entries and the second and
fourth.

Solution. The restricted coordinates are (2,2s). Applying A yields 2y. Further iterations
keep the same line because both nonzero singular values coincide.
-/

theorem rangePower (s : ℝ) :
    let A := fun u v : ℝ => (u,v,u,v)
    A (1+1) (s+s) = (2,2*s,2,2*s) := by
  dsimp
  rw [two_mul]
  norm_num

/-!
Exercise 105.4. Add the opposite probe and recover the full range. Find the coefficients of
y and z giving A(u,v).

Hint. Add and subtract the two probe outputs.

Solution. Take a=(u+sv)/2 and b=(u−sv)/2. Their sum is u and s(a−b)=s²v=v. This reconstructs
both pairs of coordinates for every target in the range.
-/

theorem rangeReconstruction (s u v : ℝ) (hs : s^2=1) :
    let a := (u+s*v)/2
    let b := (u-s*v)/2
    a+b=u ∧ s*(a-b)=v := by
  dsimp
  constructor
  · ring
  · linear_combination v*hs

/-!
Scope. The residual vanishes on the construction sketch. Fresh probes can still detect
error.
-/

/-!
## 106. Tensor networks and index contraction

[Read chapter 106](books/LinearAlgebra.pdf#page=386)

Prerequisites. 46 · Tensor products, dimension and contraction • 60 · Trace and
Hilbert–Schmidt energy.

The Kronecker product indexes each row and column by a pair. Its entry at ((i,k),(j,l)) is
AᵢⱼBₖₗ. Contracting a shared index means summing products over its range. A tensor network
collects several arrays linked by contracted indices. The dimension of a shared index is its
bond dimension. Taking the trace closes both index pairs.

Column vectorization stacks columns from left to right, with the row index varying fastest.
If X has m rows, its entry (i,j) has position i+mj using zero-based indices. For compatible
A,X,B the identity vec(AXBᵀ)=(B⊗A)vec(X) follows entry by entry. At output (i,j), both sides
sum Aᵢₖ Xₖₗ Bⱼₗ over k,l. Changing to row stacking exchanges the Kronecker factors.

Contraction order affects the work. For a by b and b by c matrices U,V and a c-vector x,
direct evaluation of (UV)x takes abc+ac scalar multiplications. Computing U(Vx) takes bc+ab.
With a=b=c=100, the second count is 20,000 instead of 1,010,000. Reusing UV for many vectors
changes the comparison.

Example 106.1. For A = diag(1,2) and B = diag(3,4), group the diagonal entries of the
Kronecker product by the index of A. The first pair is (3,4) and the next is (6,8). Their
sum 21 equals (1+2)(3+4). See Figure 106.
-/

theorem case106 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![3,0;0,4]
    (A ⊗ₖ B).trace = 21 ∧ ((1+2)*(3+4) : ℝ) = 21 := by
  intro A B
  rw [Matrix.trace_kronecker]
  norm_num [A,B, Matrix.trace, Fin.sum_univ_two]

/-!
Theorem 106.1. For square matrices over K, tr(A ⊗ B) = tr(A) tr(B).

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
Lemma 106.1. The mixed product rule gives (A⊗B)(C⊗D)=(AC)⊗(BD) over any commutative semiring
with compatible dimensions.

Proof. Fix the outer row and column pairs. The inner sum runs over (j,l). Its terms
AᵢⱼBₖₗCⱼᵣDₗₛ split into a product of the j-sum of AᵢⱼCⱼᵣ and the l-sum of BₖₗDₗₛ by
commutativity and distributivity.
-/

theorem networkMixedProduct {R i j k l m n : Type} [CommSemiring R]
    [Fintype j] [Fintype m] (A : Matrix i j R) (B : Matrix l m R)
    (C : Matrix j k R) (D : Matrix m n R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A*C) ⊗ₖ (B*D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

/-!
### Problems
-/

/-!
Exercise 106.1. What trace does a product of three 2×2 identity matrices under ⊗ have?

Hint. The trace of each identity equals its dimension. Group the first two factors before
adjoining the third.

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
### Practice lab 66 · Close a bond between two cores

Consider two cores with rows U=( (1,2), (0,1) ) and V=( (3,1), (−1,2) ). The common
dimension is two. Contracting along that bond leaves a two-by-two array C.
-/

/-!
Exercise 106.2. Compute C by summing the products along each bond index.

Hint. For entry (1,1) use the first row of U and the first column of V.

Solution. The first row contains 3−2 and 1+4. The second row copies the second row of V.
Thus C has rows (1,5),(−1,2).
-/

theorem twoCoreProduct :
    (!![1,2;0,1] : Matrix (Fin 2) (Fin 2) ℝ) * !![3,1;-1,2] =
    !![1,5;-1,2] := by
  norm_num [Matrix.mul_fin_two]

/-!
Exercise 106.3. Contract V with an input (x,y) first, then apply U. Verify that this
produces C(x,y).

Hint. The intermediate pair is (3x+y,−x+2y).

Solution. The second coordinate remains −x+2y. The first is 3x+y+2(−x+2y)=x+5y. This gives
the same answer without forming C.
-/

theorem contractRightFirst (x y : ℝ) :
    ((3*x+y)+2*(-x+2*y), -x+2*y)=(x+5*y, -x+2*y) := by
  exact Prod.ext (by dsimp; ring) rfl

/-!
Exercise 106.4. Vectorize C by columns and locate its upper-right entry. How would the
location change under row stacking?

Hint. Index from zero and use two rows and two columns.

Solution. The column vector is (1,−1,5,2). Position 0+2·1=2 contains 5. Row stacking gives
(1,5,−1,2), placing 5 at position 1.
-/

theorem coreOrdering :
    (![1,-1,5,2] : Fin 4 → ℝ) 2=5 ∧
    (![1,5,-1,2] : Fin 4 → ℝ) 1=5 := by
  constructor <;> rfl

/-!
Scope. The trace factors for the Kronecker product of two finite square matrices.
-/

/-!
## 107. Tensor rank and a two-term degeneration

[Read chapter 107](books/LinearAlgebra.pdf#page=389)

Prerequisites. 48 · Homogeneous coordinates and a Grassmannian chart • 106 · Tensor networks
and index contraction.

A pure tensor is a product of one vector in each slot. Tensor rank counts the least number
of pure terms in a sum. Border rank permits a limit of such sums. Over the reals in finite
coordinates, convergence means convergence of every entry. The cubic identity below tracks
one entry of a varying pure tensor. It separates first-order terms from higher-order errors.

For a two-by-two-by-two tensor, fix the first index at 0 and 1 to obtain matrix slices A and
B. One pure term gives slices aM and bM, where (a,b) is its first factor and the other
factors give an outer product M. Every such M has determinant zero. A sum of two pure terms
must therefore have the simultaneous representation A=aM+cN and B=bM+dN by two singular
matrices. This necessary condition will detect a change of rank at a limit.

Reading note. Appendix A supplies the conventions for limits, norms and continuous functions
used here.

Example 107.1. Perturb each of three scalar factors 1 to 1+t. For t ≠ 0, subtract the
original product and divide by t. Expansion gives 3+3t+t². The constant 3 is the sum of the
three single-factor changes, so the quotient tends to 3. See Figure 107.
-/

theorem case107 (t : ℝ) (h : t ≠ 0) :
    ((1+t)^3-1)/t = 3+3*t+t^2 := by
  apply (div_eq_iff h).mpr
  ring

/-!
Theorem 107.1. For real a,b,c,x,y,z,t the product (a+tx)(b+ty)(c+tz) equals abc plus t times
the one-variation terms, t² times the two-variation terms and t³xyz.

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
### Problems
-/

/-!
Exercise 107.1. Expand the difference quotient of the single tensor coordinate
(a+tx)(b+ty)(c+tz) for t nonzero. Which term remains as t tends to zero?

Hint. Classify the terms by how many factors contribute an increment. Subtraction removes
the term with no increment.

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
### Practice lab 67 · Two pure terms approach a tensor of rank three

Let e=(1,0), f=(0,1), and write u⊗³ for u⊗u⊗u. For real t≠0 consider T(t)=((e+tf)⊗³−e⊗³)/t.
It is the difference of two pure terms after scalar rescaling. Keep the two slices in view
as t approaches zero.
-/

/-!
Exercise 107.2. Determine both slices and show that the rank is exactly two for t≠0.

Hint. An entry containing k occurrences of the index 1 has numerator tᵏ for k>0. Inspect the
determinant of the first slice.

Solution. The entry with no ones is zero. Entries with one, two or three ones are 1, t and
t². Thus the slices are ( (0,1), (1,t) ) and ( (1,t), (t,t²) ). The first has determinant
−1. A pure tensor has only singular slices, so the two displayed terms are necessary.
-/

theorem degenerationEntries (t : ℝ) (ht : t ≠ 0) :
    (1-1)/t=0 ∧ t/t=1 ∧ t^2/t=t ∧ t^3/t=t^2 ∧
    (!![0,1;1,t] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  refine ⟨by simp, div_self ht, ?_, ?_, by norm_num [Matrix.det_fin_two]⟩
  · field_simp
  · field_simp

/-!
Exercise 107.3. Identify the limiting tensor W, give a three-term decomposition and bound
its border rank.

Hint. Group entries by their number of ones. Only two powers of t vary with t.

Solution. The entries t and t² both tend to zero. The three surviving ones give
W=f⊗e⊗e+e⊗f⊗e+e⊗e⊗f. Its border rank is at most two by construction. A limit of pure tensors
would have singular first slice by continuity of the determinant. The first slice still has
determinant −1, so the border rank is exactly two.
-/

theorem degenerationLimit :
    Filter.Tendsto (fun t : ℝ => (t,t^2)) (nhds 0) (nhds (0,0)) ∧
    (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  constructor
  · have h : Continuous (fun t : ℝ => (t,t^2)) := by fun_prop
    simpa using h.tendsto 0
  · norm_num [Matrix.det_fin_two]

/-!
Exercise 107.4. Rule out a two-term decomposition of W. What are its rank and border rank?

Hint. Use the slice criterion. In dA−cB the term with N cancels, leaving a multiple of M.
Compare determinants.

Solution. The slices are A=( (0,1), (1,0) ) and B=( (1,0), (0,0) ). If A=aM+cN and B=bM+dN
with M,N singular, then dA−cB=(ad−bc)M has determinant zero. Its entries also give
determinant −d². Thus d=0. Exchanging the terms forces b=0, making B zero, a contradiction.
The rank is three even though the border rank is two.
-/

theorem degenerationObstruction (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (a b c d : ℝ) (hm : M.det=0) (hn : N.det=0)
    (ha : a • M + c • N = !![0,1;1,0])
    (hb : b • M + d • N = !![1,0;0,0]) : False := by
  have vanish (U V : Matrix (Fin 2) (Fin 2) ℝ) (x y z w : ℝ)
      (hu : U.det=0) (h : x • U + z • V = !![0,1;1,0])
      (k : y • U + w • V = !![1,0;0,0]) : w=0 := by
    have e : (w • (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ)
        - z • !![1,0;0,0]).det = 0 := by
      rw [← h, ← k, show w • (x • U + z • V) - z • (y • U + w • V) =
        (w*x-z*y) • U by module, Matrix.det_smul, hu, mul_zero]
    simp [Matrix.det_fin_two] at e
    simpa using e
  have hd := vanish M N a b c d hm ha hb
  have hb' := vanish N M c d a b hn (by rw [add_comm, ha]) (by rw [add_comm, hb])
  have e := congrArg (fun A => A 0 0) hb
  simp [hd,hb'] at e

/-!
Scope. The scalar cubic expansion represents one coordinate of a tensor perturbation.
-/

/-!
## 108. Tangent directions in a rank-one model

[Read chapter 108](books/LinearAlgebra.pdf#page=391)

Prerequisites. 39 · Singular values and low rank • 48 · Homogeneous coordinates and a
Grassmannian chart • 78 · Dual bounds in linear and semidefinite optimization.

The factors in UVᵀ can change even when their product stays fixed. An invertible change in
the internal coordinates can be undone in the other factor. To find the first variation,
replace the factors by U+tX and V+tY. The coefficient of t is the tangent velocity. The
remaining product of the increments measures the second-order error.

Fixed-rank geometry distinguishes the represented matrix from a choice of factors. A Stiefel
frame Q has QᵀQ=I. Changing the orthonormal basis of its column space moves the frame but
preserves the corresponding Grassmann point, the subspace itself. An infinitesimal motion H
obeys QᵀH+HᵀQ=0 by differentiation. With the Euclidean metric on matrices, projecting a loss
gradient onto the allowed tangent directions gives the constrained gradient. A retraction
returns a small tangent step to the constraint with the same first derivative.

At a rank-r matrix permute rows and columns to put an invertible r by r minor A first.
Nearby matrices with block rows (A,B),(C,D) retain rank r exactly when D=CA⁻¹B, by block
elimination. Thus A,B,C give local coordinates with r²+r(n−r)+(m−r)r=r(m+n−r) scalar
entries. Their differentials are free and determine the differential of D. This is the
tangent dimension at every point of the fixed-rank set.

Example 108.1. Scale one real factor by 1+t and the other by 1−t. The product becomes (1−t²)
times its old value. In each entry the linear changes cancel, leaving only the second-order
term. See Figure 108.
-/

theorem case108 (u v t : ℝ) :
    ((1+t)*u)*((1-t)*v) = (1-t^2)*(u*v) ∧
    ((1+t)*u)*((1-t)*v) - u*v = -(t^2)*(u*v) := by
  constructor <;> ring

/-!
Theorem 108.1. For real rectangular matrices U,V and perturbations X,Y of matching sizes,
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
### Problems
-/

/-!
Exercise 108.1. Show that X = UR and Y = −VRᵀ produce zero first variation for any
compatible square R.

Hint. Write the two first-order terms in the same factor order. Transposing the product in Y
reverses its order.

Solution. Substitute to obtain URVᵀ − U(RVᵀ). The two terms cancel by associativity. This is
a direction changing factor coordinates.
-/

theorem workshop108 {I J R : Type} [Fintype R]
    (U : Matrix I R ℝ) (V : Matrix J R ℝ) (D : Matrix R R ℝ) :
    (U*D)*Vᵀ + U*(-(V*Dᵀ))ᵀ = 0 := by
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]

/-!
### Practice lab 68 · A chart at a coordinate projector

Consider the real rank-one matrix E with rows (1,0),(0,0). Near E the upper-left entry is
nonzero, so the remaining three visible coordinates determine the lower-right entry through
the rank-one completion formula. The tangent velocities are derivatives at zero of rank-one
curves through E.
-/

/-!
Exercise 108.2. For velocity H with rows (a,b),(c,d), find the term of first degree in
det(E+tH). Which entry must vanish for a tangent velocity?

Hint. Expand the two-by-two determinant. Any curve with this velocity has the same linear
term.

Solution. The determinant is td+t²(ad−bc). For a rank-one curve it must vanish identically,
forcing d=0 on differentiation at zero.
-/

theorem rankOneLinearTerm (a b c d t : ℝ) :
    (!![1+t*a,t*b;t*c,t*d] : Matrix (Fin 2) (Fin 2) ℝ).det =
      t*d+t^2*(a*d-b*c) := by
  simp [Matrix.det_fin_two]
  ring

/-!
Exercise 108.3. Realize every velocity with d=0 by a rank-one curve. Is that condition
sufficient?

Hint. Multiply the column (1+ta,tc) by the row (1,tb).

Solution. The product has rows (1+ta,tb+t²ab),(tc,t²bc). Its linear term is exactly H with
d=0. The factors stay nonzero near t=0, so its rank is one there. This constructs a local
retraction by evaluation at t=1 for small H.
-/

theorem rankOneCurve (a b c t : ℝ) :
    Matrix.vecMulVec ![1+t*a,t*c] ![1,t*b] =
      !![1+t*a,t*b+t^2*a*b;t*c,t^2*b*c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec] <;> ring

/-!
Exercise 108.4. Project a gradient with rows (2,−1),(4,7) onto the tangent space using the
Frobenius norm.

Hint. The constraint fixes just the lower-right entry. Minimize the sum of the four squared
errors.

Solution. The squared error is 49 plus the squared discrepancies of the other three entries.
It reaches 49 at the tangent matrix with rows (2,−1),(4,0). The discarded component is
normal to every tangent vector.
-/

theorem rankOneProjection (x y z : ℝ) :
    let D := fun a b c : ℝ => (2-a)^2+(-1-b)^2+(4-c)^2+7^2
    D 2 (-1) 4 = 49 ∧ 49 ≤ D x y z := by
  dsimp
  constructor
  · norm_num
  · nlinarith [sq_nonneg (2-x),sq_nonneg (-1-y),sq_nonneg (4-z)]

/-!
Scope. The exact change includes the quadratic cross term as well as both first-order terms.
-/

/-!
## 109. Kraus maps and the dephasing channel

[Read chapter 109](books/LinearAlgebra.pdf#page=393)

Prerequisites. 36 · Adjoints and unitary maps • 79 · Qubit density matrices and the partial
trace • 106 · Tensor networks and index contraction.

A positive map preserves positive semidefinite matrices. Complete positivity asks for this
even when the map acts entrywise on matrices of blocks of any size. A Kraus sum adds terms
KᵢρKᵢᴴ. Each term preserves positivity by congruence, including after adjoining identity
factors. Preserving trace is a separate condition on the sum of KᵢᴴKᵢ.

For a map Φ the Choi matrix has block (i,j) equal to Φ(Eᵢⱼ), where Eᵢⱼ is the matrix unit. A
Kraus representation gives a direct positivity test. Stack the columns of each K into a
vector. The sum of the outer products of these vectors with their conjugate transposes has
precisely the Choi blocks. Alternatively stack the outputs Kᵢx in separate environment
slots. The squared length of that vector is xᴴ(∑KᵢᴴKᵢ)x. Under the Kraus normalization this
defines an isometry, the finite dilation underlying the Stinespring construction.

Example 109.1. On two coordinates use the complementary projections P = diag(1,0) and Q =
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
Theorem 109.1. If a finite complex family Kᵢ satisfies ∑ KᵢᴴKᵢ = I, then ∑ Kᵢ ρ Kᵢᴴ has
trace tr(ρ) for every compatible square ρ.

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
Lemma 109.1. Every finite complex Kraus sum is completely positive, without a trace
condition.

Proof. For an arbitrary auxiliary size r, applying Φ to each block of X is equivalent to
summing congruences Lᵢ X Lᵢᴴ with Lᵢ=Iᵣ⊗Kᵢ. Indeed, the identity factor keeps the block
indices fixed. For every vector v the quadratic form of a summand is the quadratic form of X
at Lᵢᴴv. Chapter 52 gives positivity by congruence, and adding nonnegative values preserves
it.
-/

theorem krausCompletePositivity {r m n p : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [Fintype p]
    (F : p → Matrix m n ℂ) (X : Matrix (r × n) (r × n) ℂ)
    (hx : X.PosSemidef) :
    (∑ i, ((1 : Matrix r r ℂ) ⊗ₖ F i) * X *
       ((1 : Matrix r r ℂ) ⊗ₖ F i)ᴴ).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact hx.mul_mul_conjTranspose_same _

/-!
### Problems
-/

/-!
Exercise 109.1. Compare the purity tr(ρ²) of the real matrix with all entries 1/2 and the
diagonal matrix obtained by deleting its off-diagonal entries.

Hint. Square each matrix before taking its trace. The off-diagonal entries affect the
diagonal of the square.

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
### Practice lab 69 · A channel that discards coherence

Let Φ retain the diagonal entries of a two-by-two complex matrix and set all others to zero.
Order the pair of indices by 00, 01, 10, 11. Use the unnormalized Choi convention so the
trace of the Choi matrix is the input dimension.
-/

/-!
Exercise 109.2. Calculate every Choi block from the four matrix units.

Hint. For i=j the input Eᵢⱼ already lies on the diagonal. For i≠j it has zero diagonal.

Solution. The diagonal blocks are E₀₀ and E₁₁. The remaining blocks vanish. An entry with
row (i,k) and column (j,l) survives precisely when i=k=j=l, hence the matrix is
diag(1,0,0,1).
-/

theorem dephasingChoi (i j k l : Fin 2) :
    (if k=l then (if i=k ∧ j=l then (1:ℂ) else 0) else 0) =
    (if i=k ∧ k=j ∧ j=l then 1 else 0) := by
  by_cases h : k=l
  · subst l
    by_cases hj : j=k
    · subst j
      simp
    · simp [hj]
  · simp [h]
    aesop

/-!
Exercise 109.3. Give a positive decomposition of this Choi matrix and compute its quadratic
form.

Hint. Only the endpoint coordinates survive. Use matrix units at those two positions.

Solution. The matrix is the sum of projectors onto the basis vectors 00 and 11. Its form on
a complex vector z is |z₀₀|²+|z₁₁|², a nonnegative real number. Each projector is also a
product of two one-coordinate projectors.
-/

theorem dephasingForm (x y : ℂ) :
    (star x*x+star y*y).re = (x.re^2+x.im^2)+(y.re^2+y.im^2) ∧
    0 ≤ (star x*x+star y*y).re := by
  simp [Complex.mul_re, pow_two]
  nlinarith [sq_nonneg x.re,sq_nonneg x.im,sq_nonneg y.re,sq_nonneg y.im]

/-!
Exercise 109.4. Construct an isometric dilation and verify the loss of off-diagonal entries
by tracing out the environment.

Hint. Map (x,y) to x|00⟩+y|11⟩. The two environment coordinates are orthogonal.

Solution. The squared length remains |x|²+|y|². The environment rows are (x,0) and (0,y).
Their inner product vanishes. Summing over the environment index leaves diagonal entries x
times its conjugate and y times its conjugate, with both cross entries zero.
-/

theorem dephasingDilation (x y : ℂ) :
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![x,0;0,y]
    ‖x‖^2+‖(0:ℂ)‖^2+‖(0:ℂ)‖^2+‖y‖^2 = ‖x‖^2+‖y‖^2 ∧
    B * Bᴴ = !![x*star x,0;0,y*star y] := by
  intro B
  constructor
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]

/-!
Scope. The Kraus normalization gives trace preservation for every compatible input matrix.
-/

/-!
## 110. Commutants of diagonal operators

[Read chapter 110](books/LinearAlgebra.pdf#page=395)

Prerequisites. 49 · Cyclic representations and intertwiners • 50 · Commutators and the Lie
algebra sl₂ • 58 · Hilbert spaces, adjoints and representation.

An algebra is a vector space with a bilinear multiplication. The commutant of A consists of
matrices X satisfying XA=AX. Closure under addition and scalar multiplication follows by
distributing. Closure under products uses associativity. For a diagonal A, each entry
equation compares the two diagonal values at its row and column.

The double commutant consists of matrices commuting with every member of the commutant. For
diagonal D with distinct eigenvalues, the commutant consists of diagonal matrices. Commuting
with all diagonal matrices forces a matrix to be diagonal again, since D itself is among
them. Deleting the off-diagonal entries defines an expectation onto this algebra. It fixes
diagonal inputs, preserves the identity, preserves positivity and commutes with diagonal
multiplication on either side. In finite dimension a unital complex matrix algebra closed
under adjoints is a concrete example of both a C∗-algebra and a von Neumann algebra.

Outlook. The finite-dimensional double commutant theorem states that every unital complex
matrix algebra closed under adjoints equals its double commutant. The diagonal case above
can be checked directly. The general representation theorem is quoted for context.

Example 110.1. For A = diag(1,1,2), matrices with a free two-by-two upper block and a scalar
last block commute with A. Left and right multiplication both preserve the upper block and
double the last scalar.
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
Theorem 110.1. If complex square matrices X and Y commute with A, then XY also commutes with
A.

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
### Problems
-/

/-!
Exercise 110.1. Determine the commutant of diag(1,2) over the complex numbers.

Hint. Compare row scaling with column scaling on the same matrix entry, first on the
diagonal and then off it.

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
### Practice lab 70 · What changes when eigenvalues coincide?

Compare D=diag(1,2) with the identity matrix on two coordinates. In applications a repeated
eigenvalue often represents a whole block in which the choice of basis is free.
-/

/-!
Exercise 110.2. Prove the double-commutant description for D over the complex numbers.

Hint. Any matrix commuting with all diagonal matrices commutes with D in particular. For the
converse multiply diagonal entries.

Solution. The distinct diagonal values force both off-diagonal entries to vanish.
Conversely, diagonal products commute entry by entry. Thus commuting with D already suffices
to commute with its entire commutant.
-/

theorem diagonalDouble (a b c d : ℂ) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;c,d]
    (∀ x y : ℂ, X * !![x,0;0,y] = !![x,0;0,y] * X) ↔ b=0 ∧ c=0 := by
  intro X
  constructor
  · intro h
    exact (workshop110 a b c d).mp (h 1 2)
  · rintro ⟨rfl,rfl⟩ x y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-!
Exercise 110.3. Obtain the diagonal expectation as the average of X and JXJ for
J=diag(1,−1).

Hint. Conjugation by J flips the two off-diagonal signs.

Solution. Averaging cancels b and c while a and d survive. Thus the map is also an average
of two unitary conjugations and preserves positivity.
-/

theorem diagonalExpectation (a b c d : ℂ) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;c,d]
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
    (1/2 : ℂ) • (X + J*X*J) = !![a,0;0,d] := by
  intro X J
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X,J] <;> ring

/-!
Exercise 110.4. Exhibit a noncommuting pair in the commutant of the identity.

Hint. Use opposite off-diagonal matrix units.

Solution. Every matrix commutes with the identity. Multiplying E₀₁ and E₁₀ in one order
gives E₀₀ and in reverse order gives E₁₁. Their first diagonal entries differ. A repeated
eigenvalue can therefore allow a noncommutative block.
-/

theorem repeatedBlock :
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;1,0]
    U*1=1*U ∧ V*1=1*V ∧ U*V ≠ V*U := by
  intro U V
  refine ⟨by simp, by simp, ?_⟩
  intro h
  have t := congrArg (fun M => M 0 0) h
  simp [U,V,Matrix.mul_apply,Fin.sum_univ_two] at t

/-!
Scope. Products remain in the commutant of a fixed complex matrix, even if the two factors
do not commute.
-/

/-!
## 111. Variance in stochastic trace estimation

[Read chapter 111](books/LinearAlgebra.pdf#page=397)

Part 12 · Research introductions. Begin an investigation with a claim that could fail.
Specify the dimensions, permitted inputs and error being measured. First solve a case small
enough to check by hand. Next vary one parameter while holding the others fixed. A
counterexample rejects a universal claim. A successful instance establishes only that
instance.

Prerequisites. 24 · Trace and cyclic symmetry • 60 · Trace and Hilbert–Schmidt energy • 105
· Randomized range finding.

A Rademacher variable is equally likely to be 1 or −1. For a vector of independent such
entries, zᵢ²=1 and distinct coordinates have mean product zero. In the sum for zᵀAz the
expected off-diagonal contributions vanish. This gives a trace estimator using matrix-vector
products. Its variance is the mean squared deviation from the expected value.

Hutchinson’s estimator averages zᵀAz over m independent random sign vectors. For real
symmetric A a single reading minus its target is 2∑ᵢ<ⱼ Aᵢⱼzᵢzⱼ. After squaring, distinct
unordered pairs contribute zero in expectation because some sign occurs just once. Each
equal pair contributes its squared coefficient. Independence across probes thus gives
variance (4/m)∑ᵢ<ⱼ Aᵢⱼ², bounded by 2‖A‖²\_F/m where the squared Frobenius norm is the sum
of all squared entries.

In particular E(zᵀAz)=tr A for any real square A. Diagonal terms use zᵢ²=1 and distinct
signs have zero product mean. For symmetric A, counting each unordered pair twice rewrites
the one-probe variance as 2∑\_\{i≠j\} Aᵢⱼ². A diagonal matrix has zero probe variance even
when its entries are large.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 111.1. For the symmetric matrix with rows (1,4),(4,2), the probes (1,1) and (1,−1)
give 1+4+4+2 = 11 and 1−4−4+2 = −5. Their mean is 3, exactly the trace, although each
individual reading misses by eight.
-/

theorem case111 :
    (1+4+4+2 : ℝ) = 11 ∧ (1-4-4+2 : ℝ) = -5 ∧
    ((11+(-5))/2 : ℝ) = 1+2 := by norm_num

/-!
Theorem 111.1. For a real matrix with rows (a,b),(c,d), averaging the quadratic forms on
(1,1) and (1,−1) gives a+d.

Proof. The two values are a+b+c+d and a−b−c+d. Their average cancels the off-diagonal terms
exactly. This is the complete sign average in dimension two, since negating a probe changes
nothing.
-/

section


theorem probePair (a b c d : ℝ) : ((a+b+c+d)+(a-b-c+d))/2 = a+d := by
  ring

end

/-!
Theorem 111.2. For a real matrix with rows (a,b) and (c,d), a probe with independent fair
signs has variance (b+c)², even when the matrix is nonsymmetric.

Proof. The mean is a+d by Theorem 111.1. Equal signs give a deviation b+c and opposite
signs give its negative. Each case has probability one half. Both squares equal (b+c)².
In particular skew off-diagonal entries cancel completely. Independence is used to assign
the probabilities before taking the average.
-/

theorem signProbeVariance (a b c d : ℝ) :
    ((a+b+c+d-(a+d))^2 + (a-b-c+d-(a+d))^2)/2 = (b+c)^2 := by
  ring

/-!
### Problems
-/

/-!
Exercise 111.1. Find the variance when choosing uniformly between probe values 11 and −5.

Hint. Compute the arithmetic mean. Subtract it from each possible reading before squaring.

Solution. Their mean is three. Subtracting it gives deviations 8 and −8. Each square is 64,
so averaging gives variance 64.
-/

theorem workshop111 :
    ((11-3)^2 + (-5-3)^2 : ℝ) / 2 = 64 := by norm_num

/-!
### Practice lab 71 · How many probes buy one digit?

Use a real symmetric matrix with rows (a,b),(b,d). The product of two independent signs is
itself an equiprobable sign. Separate the diagonal contribution, which is exactly the trace,
from the random part.
-/

/-!
Exercise 111.2. Express the reading from signs u,v as the trace plus a single noise term.

Hint. Use u²=v²=1 before averaging.

Solution. Expanding yields au²+2buv+dv². The diagonal terms reduce to a+d for every outcome.
The noise is therefore 2buv.
-/

theorem traceNoise (a b d u v : ℝ) (hu : u^2=1) (hv : v^2=1) :
    u*(a*u+b*v)+v*(b*u+d*v) = a+d+2*b*u*v := by
  linear_combination a*hu+d*hv

/-!
Exercise 111.3. Determine the variance of one probe and of the mean of two independent
probes.

Hint. The centered pair average takes the values 2b,0,0,−2b with equal multiplicity.

Solution. The squared noise of one probe is 4b². Among the four pair outcomes only two have
nonzero squared noise. Their contribution divided by four is 2b². Reusing the same probe
would preserve the larger variance.
-/

theorem probeAverages (b : ℝ) :
    ((2*b)^2+(-2*b)^2)/2=4*b^2 ∧
    ((2*b)^2+0^2+0^2+(-2*b)^2)/4=2*b^2 := by
  constructor <;> ring

/-!
Exercise 111.4. For b=4, how many independent probes ensure a root mean square error at most
1/10?

Hint. Square the error target before solving for the sample count.

Solution. Unbiasedness makes the mean square error equal to the variance 64/m. Requiring
64/m≤1/100 gives m≥6400. A factor ten in root mean square accuracy costs a factor one
hundred in samples.
-/

theorem probeBudget (m : ℕ) (hm : 0 < m) :
    (64 : ℝ)/m ≤ 1/100 ↔ 6400 ≤ m := by
  rw [div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))]
  have h : (6400 : ℝ) ≤ m ↔ 6400 ≤ m := by norm_cast
  rw [← h]
  constructor <;> intro k <;> linarith

/-!
Scope. Averaging both sign patterns yields the exact trace in dimension two.
-/

/-!
## 112. Filtering and restarting a Krylov block

[Read chapter 112](books/LinearAlgebra.pdf#page=400)

Prerequisites. 66 · Krylov spaces and Arnoldi breakdown • 105 · Randomized range finding.

Starting from a block of columns, a block Krylov space contains their images under
successive powers of T up to a chosen degree. A polynomial filter multiplies each
eigencomponent by the polynomial evaluated at its eigenvalue. Putting a root at an unwanted
eigenvalue removes its component. The cost of an inaccurate root is visible even in a
two-dimensional block.

For a starting block B with several columns, concatenate B, AB, …, AᵏB and orthonormalize
the independent columns to form Q. Solve the smaller eigenproblem for QᵀAQ in the real
symmetric case. Lift a reduced eigenvector y to v=Qy and test the residual Av−λv. One
adaptive rule stops when every requested unit vector has residual norm below tolerance. At a
memory limit, restart from selected lifted vectors and retain independent columns. A small
residual alone does not identify which eigenvalue was found.

A filter for a whole unwanted interval comes from T₀(x)=1, T₁(x)=x and
T\_\{j+1\}(x)=2xTⱼ(x)−T\_\{j−1\}(x). The cosine addition rule gives Tⱼ(cos θ)=cos(jθ) by
induction. Hence |Tⱼ|≤1 on \[−1,1\]. For a>1 write a=cosh u with u>0. The same recurrence
gives Tⱼ(a)=cosh(ju). Dividing by Tⱼ(a) fixes the desired mode a and suppresses every mode
in \[−1,1\] to magnitude at most 1/cosh(ju).

Example 112.1. Take A = diag(7,2) and start from (1,1). Applying A gives (7,2). Subtracting
twice the start gives (5,0), thereby canceling the unwanted second mode exactly.
-/

theorem case112 :
    ((7:ℝ)-2*1,(2:ℝ)-2*1) = (5,0) := by norm_num

/-!
Theorem 112.1. If T is linear over K and Tu = au, Tv = bv, then T(u+v)−b(u+v) = (a−b)u.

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
### Problems
-/

/-!
Exercise 112.1. For diag(7,2) and starting vector (1,1), use filter t−2.1. What absolute
ratio of unwanted to wanted components remains?

Hint. Apply the filter separately to the two diagonal entries. The sign of the smaller
output will disappear in the absolute ratio.

Solution. Subtract 2.1 from each eigenvalue. The filtered vector is (4.9,−0.1), and the
absolute ratio is 0.1/4.9 = 1/49.
-/

theorem workshop112 :
    (7:ℝ)-2.1 = 4.9 ∧ (2:ℝ)-2.1 = -0.1 ∧
    |((2:ℝ)-2.1)/(7-2.1)| = 1/49 := by norm_num

/-!
### Practice lab 72 · A filter, a restart and an error test

Set A=diag(7,2). Start from the two columns (1,1) and (1,−1). Apply the same linear filter
p(s)=s−2 to both columns and inspect the resulting block before normalization.
-/

/-!
Exercise 112.2. How many independent columns survive? Can a restart retain both as
independent vectors?

Hint. Subtract twice the original block from its image under A.

Solution. Both columns become (5,0). Their common nonzero vector spans a line. Keep one
normalized direction. Discarding the redundant column prevents division by zero in
orthonormalization.
-/

theorem filteredColumns :
    let T := fun x y : ℝ => (7*x-2*x,2*y-2*y)
    T 1 1=(5,0) ∧ T 1 (-1)=(5,0) ∧ T 1 1 ≠ (0,0) := by
  norm_num [Prod.ext_iff]

/-!
Exercise 112.3. Model a restart with direction (1,h). Compute its residual for the target 7
and an unnormalized squared tolerance test.

Hint. Subtract 7(1,h) from A(1,h).

Solution. The residual is (0,−5h). Its squared length is 25h². Hence the squared threshold
1/100 is met exactly when h²≤1/2500.
-/

theorem restartLeakage (h : ℝ) :
    ((7:ℝ)-7,2*h-7*h)=(0,-5*h) ∧
    ((2*h-7*h)^2 ≤ 1/100 ↔ h^2 ≤ 1/2500) := by
  constructor
  · exact Prod.ext (by norm_num) (by dsimp; ring)
  · constructor <;> intro k <;> linarith

/-!
Exercise 112.4. Use the Rayleigh quotient of (1,h) to evaluate the effect of this
contamination on the eigenvalue.

Hint. Divide 7+2h² by 1+h². Compare the result with 7.

Solution. The deficit is 5h²/(1+h²). It is nonnegative and at most 5h², so the eigenvalue
error here is quadratic in the contaminating amplitude despite a linear residual.
-/

theorem restartRayleigh (h : ℝ) :
    7-(7+2*h^2)/(1+h^2)=5*h^2/(1+h^2) ∧
    0 ≤ 5*h^2/(1+h^2) ∧ 5*h^2/(1+h^2) ≤ 5*h^2 := by
  have hp : 0 < 1+h^2 := by positivity
  refine ⟨?_, by positivity, ?_⟩
  · field_simp
    ring
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg (h^2)]

/-!
Scope. The filter identity assumes exact eigen-equations. Estimated unwanted eigenvalues can
leave leakage.
-/

/-!
## 113. Mixed-precision refinement and error bounds

[Read chapter 113](books/LinearAlgebra.pdf#page=402)

Prerequisites. 61 · Conditioning and sensitivity • 70 · Error propagation in iterative
refinement.

Low precision in an approximate solve can leave a fraction q of the preceding error. A
separately rounded residual can add a bounded amount δ. When 0 ≤ q < 1 and δ ≥ 0, the scalar
recurrence has fixed point L. Iterating the displacement bound multiplies the initial
displacement by q at each step. This controls an upper bound and does not force the actual
error to equal L.

To see the separate roles of the two precisions, imagine adding B(b−Ax) to the current
iterate and incurring a net additive rounding error η. For the exact solution x★, the new
error is (I−BA)(x★−x)−η. An operator norm bound q on I−BA captures the imperfect solve. A
norm bound δ on η includes the effect of B on residual rounding and the update rounding.
Higher residual precision can reduce δ while leaving q unchanged.

Algorithm. Factor A once in low precision, keep the current x in working precision and
compute r=b−Ax in higher precision. Stop on the chosen residual test or iteration cap and
report which occurred. Otherwise convert r for the low-precision triangular solves, obtain a
correction d and update x by adding d in working precision. Return to the high-precision
residual. Check for stagnation when the stored x no longer changes.

Example 113.1. With q = 1/2, δ = 0.001 and e = 0.010, the upper bound qe+δ for the next
error is 0.006. The fixed point L of this bounding rule is 0.002 because L = L/2+0.001.
-/

theorem case113 :
    ((1/2)*0.010+0.001 : ℝ) = 0.006 ∧
    (0.001/(1-1/2) : ℝ) = 0.002 ∧
    (0.002 : ℝ) = 0.002/2+0.001 := by norm_num

/-!
Theorem 113.1. For real q < 1 and errors satisfying e′ ≤ qe + δ, displacement from L =
δ/(1−q) obeys e′−L ≤ q(e−L).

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
### Problems
-/

/-!
Exercise 113.1. For q = 0.8, how small must δ be to guarantee L ≤ 10⁻⁶?

Hint. Insert q into the denominator of L. Check its sign before multiplying through.

Solution. Multiply through by 1−q = 0.2. The condition is δ ≤ 2·10⁻⁷. The bound is the fixed
point of the bounding recurrence.
-/

theorem workshop113 (d : ℝ) :
    d / (1-0.8) ≤ 1/1000000 ↔ d ≤ 2/10000000 := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-0.8)]
  norm_num

/-!
### Practice lab 73 · Budgeting a refinement step

Take q=0.8 and δ=10⁻⁷. Use the worst-case update u ↦ 0.8u+10⁻⁷. Start at the upper bound
u₀=10⁻⁶ and keep all arithmetic exact.
-/

/-!
Exercise 113.2. Find the fixed point and prove it is unique.

Hint. Set the new upper bound equal to the old one.

Solution. Solving (1−0.8)L=10⁻⁷ gives L=5·10⁻⁷. The coefficient is nonzero, so there is only
one solution.
-/

theorem refinementLevel (L : ℝ) :
    (4/5)*L+1/10000000=L ↔ L=5/10000000 := by
  constructor <;> intro h <;> linarith

/-!
Exercise 113.3. Compute the next three worst-case bounds. Is the third below 3/4 of the
initial bound?

Hint. Work in units of 10⁻⁷. The recurrence becomes u ↦ 4u/5+1.

Solution. Starting at ten units gives 9, then 8.2, then 7.56. Since 7.56 is greater than
7.5, this certificate does not guarantee the requested improvement after three steps.
-/

theorem refinementThree :
    let T := fun u : ℚ => 4*u/5+1
    T 10=9 ∧ T (T 10)=41/5 ∧ T (T (T 10))=189/25 ∧
    3/4*10 < T (T (T 10)) := by
  norm_num

/-!
Exercise 113.4. Prove an upper bound after any number of inexact steps starting from at most
ten units.

Hint. Subtract five units from both sides of the recurrence. Preserve the inequality by
multiplying by the positive contraction factor.

Solution. At each step the excess above five is at most four fifths of the preceding excess.
It starts at most five, so after k steps the bound in these units is 5+5(4/5)ᵏ.
-/

theorem refinementEnvelope (u : ℕ → ℝ) (h0 : u 0 ≤ 10)
    (step : ∀ k, u (k+1) ≤ 4*u k/5+1) (k : ℕ) :
    u k ≤ 5+5*(4/5)^k := by
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    rw [pow_succ]
    linarith [step k]

/-!
Scope. This is a one-step bound. Iterating inequalities in the same direction requires a
nonnegative multiplier.
-/

/-!
## 114. Edge sampling and bridge failures

[Read chapter 114](books/LinearAlgebra.pdf#page=404)

Prerequisites. 52 · Positive cones and order • 71 · Graph Laplacians, cuts and resistance on
a path • 103 · Variance of signed matrix sums.

An energy sparsifier uses fewer edges while keeping every quadratic form near its original
value. A single random edge estimate is simpler. Keep the edge with probability p and divide
its weight by p if retained. An unbiased estimate has the original energy as its mean. A
single realization can still discard an important direction.

For a graph Laplacian L the energy is the sum of wᵢⱼ(xᵢ−xⱼ)² over undirected edges.
Preserving every energy within relative error ε asks for the two matrix inequalities (1−ε)L
⪯ L′ ⪯ (1+ε)L. Checking a few individual vectors cannot certify them. On the orthogonal
complement of the kernel, conjugating by the inverse square root of L reduces the comparison
to eigenvalue bounds around one, provided the sampled Laplacian kills the original kernel.
General random sampling needs a simultaneous concentration argument. For one bridge we can
inspect all outcomes exactly.

Outlook. On a connected graph with positive edge weights, let bₑ be the difference of the
endpoint basis vectors. Effective resistance is Rₑ=bₑᵀL⁺bₑ, using the pseudoinverse of
Chapter 40. Spielman and Srivastava’s sparsification theorem allows O(n log n/ε²)
independent draws with replacement for 0<ε<1. Use probabilities pₑ proportional to wₑRₑ and
give each of s draws weight wₑ/(spₑ), adding repeated copies. With sufficiently many draws
the two inequalities hold simultaneously with probability at least one half. This quoted
guarantee concerns all directions.

Reading note. Appendix B explains the finite probability model, averaging and independence.

Example 114.1. With weight 3, drop 2 and retention probability 1/4, the original edge energy
is 12. On retention use energy 12/(1/4) = 48. On deletion use zero. Their weighted mean is
12. See Figure 114.
-/

theorem case114 :
    (3*2^2 : ℝ) = 12 ∧ (12/(1/4) : ℝ) = 48 ∧
    ((1/4)*48+(3/4)*0 : ℝ) = 12 := by norm_num

/-!
Theorem 114.1. For a real edge of weight w with drop d kept with probability p in (0,1\],
the mean of the reweighted energy is wd².

Proof. A kept edge contributes wd²/p and an omitted edge contributes zero. Multiply each by
its probability and add. Cancelling the nonzero p proves the identity.
-/

section


theorem edgeReweight (w d p : ℝ) (hp : 0 < p) (_hu : p ≤ 1) :
    p*(w*d^2/p) + (1-p)*0 = w*d^2 := by
  rw [mul_zero, add_zero, mul_div_cancel₀ _ hp.ne']

end

/-!
### Problems
-/

/-!
Exercise 114.1. An edge of energy 12 is kept with probability 1/4 and reweighted to 48.
Verify its mean, and show that losing it violates a relative tolerance of one half.

Hint. List both energies with their probabilities. The relative test must hold on the
deletion outcome as well as on retention.

Solution. The mean is 48/4 plus the zero contribution of a lost edge, hence 12. Losing the
edge has probability 3/4 and gives zero, strictly below the required lower bound six. Thus
unbiasedness alone cannot guarantee simultaneous preservation.
-/

theorem workshop114 :
    (1:ℝ)/4*48 + (1-1/4)*0 = 12 ∧ (1:ℝ)-1/4 = 3/4 ∧
    (0:ℝ) < (1-1/2)*12 := by norm_num

/-!
### Practice lab 74 · A path breaks at one edge

Consider the unit-weight path 1–2–3–4. Retain the outer two edges. Independently of the
input, toss a fair coin to decide whether to keep the middle edge at weight two or drop it.
Inspect the signal (a,a,b,b) across the cut.
-/

/-!
Exercise 114.2. Compute the original energy and both possible sampled energies.

Hint. Only the middle edge has unequal endpoint values.

Solution. The original energy is (a−b)². Deletion gives zero and retention gives 2(a−b)².
Their mean agrees with the original for every a and b.
-/

theorem bridgeEnergies (a b : ℝ) :
    (a-a)^2+(a-b)^2+(b-b)^2=(a-b)^2 ∧
    (0+2*(a-b)^2)/2=(a-b)^2 := by
  constructor <;> ring

/-!
Exercise 114.3. Prove that deletion destroys the lower spectral inequality whenever a≠b and
ε<1.

Hint. A nonzero jump has strictly positive square.

Solution. With the bridge gone there is no path between the two constant regions. The
sampled energy is zero but (1−ε)(a−b)² is positive. One such signal disproves the
simultaneous guarantee.
-/

theorem bridgeLower (a b e : ℝ) (h : a ≠ b) (he : e < 1) :
    0 < (1-e)*(a-b)^2 := by
  exact mul_pos (sub_pos.mpr he) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-!
Exercise 114.4. Characterize which replacement bridge weights preserve all energies for
0≤ε<1.

Hint. Write the original energy as u+v with u the outer-edge energy and v the bridge energy.
Test u=0,v=1 first.

Solution. Necessity gives 1−ε≤w≤1+ε on a pure cut. Conversely, multiplying this interval by
v≥0 and using εu≥0 bounds u+wv on every input. Neither coin outcome qualifies when ε<1.
-/

theorem bridgeWindow (w e : ℝ) (he : 0 ≤ e) :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (1-e)*(u+v) ≤ u+w*v ∧ u+w*v ≤ (1+e)*(u+v)) ↔
      1-e ≤ w ∧ w ≤ 1+e := by
  constructor
  · intro h
    simpa using h 0 1 le_rfl zero_le_one
  · rintro ⟨l,r⟩ u v hu hv
    constructor <;> nlinarith [mul_nonneg he hu, mul_le_mul_of_nonneg_right l hv,
      mul_le_mul_of_nonneg_right r hv]

/-!
Scope. The two-outcome mean concerns one reweighted edge. Simultaneous spectral control
requires additional estimates.
-/

/-!
## 115. Gauge changes and tensor conditioning

[Read chapter 115](books/LinearAlgebra.pdf#page=407)

Prerequisites. 51 · Induced norms and duality • 106 · Tensor networks and index contraction
• 108 · Tangent directions in a rank-one model.

A gauge inserts a change of basis and its inverse along a shared tensor index. The
contracted array stays fixed. Intermediate entries, however, may grow large. If one inverse
is perturbed, the adjacent factor can amplify the error. A useful diagnostic compares the
norm of the represented array with the product of the factor norms.

The Frobenius norm of one core squares and sums its entries. If a gauge scales one column up
by a factor s, the adjacent core pays the reciprocal factor on the corresponding row. This
leaves each contracted product fixed while changing the sizes of intermediate values. The
location of an error relative to these rescaled directions matters even when the magnitude
of the error is fixed.

A left canonical gauge is obtained by unfolding a core into a matrix with the right bond as
column index. For full column rank take a thin QR factorization and pass R into the next
core. This replaces the first matrix by Q with orthonormal columns and preserves the product
by associativity. Repeating from the left moves the remaining scaling into the final core.

Example 115.1. With both exterior factors equal to I take G = diag(100,0.01) and H =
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
Theorem 115.1. For compatible real matrices with a square internal pair G,H satisfying GH =
I, (UG)(HV) = UV.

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
### Problems
-/

/-!
Exercise 115.1. For bounded endomorphisms on one real normed space with GH = I, bound the
change after replacing H by H+E in UGHV.

Hint. Distribute multiplication over H+E and cancel the known product. Apply the composition
bound once per remaining join.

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
### Practice lab 75 · Which perturbation is amplified?

Use G=diag(100,0.01) and H=diag(0.01,100). Perturb only H. A one-entry error of magnitude η
costs |η| in Frobenius norm whether placed at the top or bottom of a column.
-/

/-!
Exercise 115.2. Compare changes in the first diagonal entry and in the second diagonal entry
of GH.

Hint. Left multiplication scales rows independently.

Solution. A top-row error becomes 100η. A bottom-row error becomes η/100. The original
diagonal product is one in either case. Subtract it before comparing.
-/

theorem gaugeDirections (e : ℝ) :
    100*(1/100+e)-1=100*e ∧ (1/100)*(100+e)-1=e/100 := by
  constructor <;> ring

/-!
Exercise 115.3. Give a sharp bound on squared output error for a two-entry perturbation
column (u,v).

Hint. Compare the output squared length with 100² times the input squared length.

Solution. The output squared norm is 10000u²+v²/10000. Subtracting it from 10000(u²+v²)
leaves a nonnegative multiple of v². A perturbation confined to the first coordinate attains
equality.
-/

theorem gaugeColumnBound (u v : ℝ) :
    (100*u)^2+(v/100)^2 ≤ 10000*(u^2+v^2) ∧
    (100*u)^2+((0:ℝ)/100)^2=10000*u^2 := by
  constructor
  · nlinarith [sq_nonneg v]
  · ring

/-!
Exercise 115.4. Compare both placements when η=10⁻⁶ and the permitted output error is 10⁻⁵.

Hint. Retain the same absolute input perturbation in both experiments.

Solution. The first error is 10⁻⁴ and exceeds the tolerance. The second is 10⁻⁸ and meets
it. The ratio of their magnitudes is 10,000.
-/

theorem gaugeTolerance :
    let e := (1:ℚ)/1000000
    100*e > 1/100000 ∧ e/100 < 1/100000 ∧ (100*e)/(e/100)=10000 := by
  norm_num

/-!
Scope. The internal factors cancel in exact arithmetic. Their individual norms may still be
large.
-/

/-!
## 116. Algebraic and numerical rank of adapters

[Read chapter 116](books/LinearAlgebra.pdf#page=409)

Prerequisites. 18 · Four subspaces and products • 80 · Reverse differentiation of layers and
scalar losses • 108 · Tangent directions in a rank-one model.

An adapter changes a weight matrix by BA with inner dimension r. Each output lies in the
column space of B. The inner dimension therefore limits the number of independent update
directions. This upper bound alone cannot tell how many singular values remain large. Adding
updates can introduce new directions or cancel old ones.

For an m by n layer the two factors store mr+rn parameters. This counts entries even when
different factors describe the same map. Algebraic rank counts all nonzero singular values.
A numerical rank at threshold τ counts only singular values strictly above τ. For
diag(1,10⁻⁶) these counts are two and one respectively when τ=10⁻⁴. Reporting a threshold is
essential to reproduce the second count.

Another effective dimension for A≠0 is its stable rank ‖A‖²\_F/‖A‖²₂. This ratio sums the
squared singular values divided by the largest squared singular value. At least one summand
is one and none exceeds one, so stable rank lies between one and algebraic rank. For the
displayed diagonal pair it equals 1+10⁻¹² and requires no threshold.

Example 116.1. For a 4096 by 4096 weight, factors of shapes 4096 by 8 and 8 by 4096 use
65,536 entries. Every output lies in the span of the eight columns of the left factor, so
the update has rank at most eight. See Figure 116.
-/

theorem case116 {I : Type} (B : Matrix I (Fin 8) ℝ)
    (A : Matrix (Fin 8) I ℝ) [Fintype I] :
    4096*8+8*4096 = 65536 ∧ (B*A).rank ≤ 8 := by
  refine ⟨by decide, ?_⟩
  exact (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_card_width B)

/-!
Theorem 116.1. If a real update factors as BA with B of width r, its rank is at most r.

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
Theorem 116.2. Suppose a matrix has two singular values s≥t≥0 with s>0. Then its stable
rank lies between one and two. It equals one exactly when t=0 and equals two exactly when
t=s.

Proof. Subtract one from the ratio (s²+t²)/s² to get t²/s². Its numerator ranges from
zero to s². The lower endpoint requires t=0. At the upper endpoint (s−t)(s+t)=0 and s+t
is positive, so t=s. The two endpoints describe a single active direction and two equally
strong directions.
-/

theorem twoModeStableRank (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (h : t ≤ s) :
    let r := (s^2+t^2)/s^2
    1 ≤ r ∧ r ≤ 2 ∧ (r=1 ↔ t=0) ∧ (r=2 ↔ t=s) := by
  dsimp only
  have hp := pow_pos hs 2
  rw [le_div_iff₀ hp, div_le_iff₀ hp, div_eq_iff hp.ne', div_eq_iff hp.ne']
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · constructor <;> intro e <;> nlinarith
  · constructor
    · intro e
      by_contra hn
      have u := lt_of_le_of_ne h hn
      nlinarith [mul_pos (sub_pos.mpr u) (add_pos_of_pos_of_nonneg hs ht)]
    · intro e
      rw [e]
      ring

/-!
### Problems
-/

/-!
Exercise 116.1. Over the rationals, can two rank-one adapters have sum of rank two?

Hint. Try two coordinate projections with complementary ranges. Their ranks can be counted
on the diagonal.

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
### Practice lab 76 · Overlapping updates

Start with the adapter sending (x,y) to (x,0). A second adapter sends (x,y) to (y,0). A
third possible update sends (x,y) to (−x,0). Compare the ranks attainable by combining two
updates.
-/

/-!
Exercise 116.2. Do the first two updates span two output directions? Describe the range of
their sum.

Hint. The two input functionals differ but both output factors point along the same axis.

Solution. The total output is (x+y,0). It lies on the horizontal line and every point (a,0)
arises by taking x=a and y=0. The rank remains one.
-/

theorem adapterOverlap (a b : ℝ) :
    (∃ x y : ℝ, (x, (0:ℝ))+(y,0)=(a,b)) ↔ b=0 := by
  constructor
  · rintro ⟨x,y,h⟩
    simpa using (congrArg Prod.snd h).symm
  · rintro rfl
    exact ⟨a,0,by simp⟩

/-!
Exercise 116.3. Replace the second update with the third. How large is the combined change
on a unit vector?

Hint. Compute the sum on an arbitrary input before imposing a norm.

Solution. The first coordinates cancel for every input and both second coordinates vanish.
The induced norm of the update and its rank are both zero.
-/

theorem adapterCancellation (x : ℝ) :
    (x,(0:ℝ))+(-x,0)=(0,0) := by
  simp

/-!
Exercise 116.4. A second update now sends (x,y) to (y,εy). For which ε does the sum become
invertible?

Hint. Use the columns (1,0) and (1,ε) of the combined map.

Solution. Its determinant is ε. At zero the columns agree. Any nonzero ε restores rank two,
even though a small value leaves the output directions nearly aligned.
-/

theorem adapterTilt (e : ℝ) :
    (!![1,1;0,e] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ↔ e ≠ 0 := by
  simp [Matrix.det_fin_two]

/-!
Scope. The intermediate width bounds algebraic rank and says nothing about prediction
quality.
-/

/-!
## 117. Merging attention blocks on a common scale

[Read chapter 117](books/LinearAlgebra.pdf#page=412)

Prerequisites. 73 · Fourier transforms, convolution and butterflies • 80 · Reverse
differentiation of layers and scalar losses.

Softmax assigns weights proportional to exp(sᵢ). For a block, subtract its largest score m
before exponentiating. Store the sum of the scaled weights and their weighted value sum. To
merge two blocks take the larger maximum M and multiply both sums from each block by
exp(m−M). The common factor cancels when dividing. This keeps only running sums and a
maximum.

Let L=∑ᵢ exp(sᵢ−m) and N=∑ᵢ exp(sᵢ−m)vᵢ for a nonempty block. Factoring exp(m) out of the
original denominator gives log(∑ᵢ exp(sᵢ))=m+log L. On changing the reference maximum to M,
both L and N must be multiplied by exp(m−M). The identity exp(m−M)exp(sᵢ−m)=exp(sᵢ−M) shows
why the new statistics are additive across blocks. In exact arithmetic any grouping has the
same final output.

Algorithm. For each query, initialize the running triple (m,L,N) from the first nonempty
score block. For a new triple (b,D,U), set M=max(m,b), α=exp(m−M), β=exp(b−M). Replace the
triple by (M,αL+βD,αN+βU) and discard the scores. Return N/L after the last block. In the
two-level memory model of Dao and coauthors, tiled FlashAttention transfers O(n²d²/M) words
for sequence length n, head dimension d and fast memory of M words in the regime d²≤M≤nd.
This quoted transfer bound counts memory traffic. The letter M here denotes capacity,
independent of the score maximum.

Reading note. Keep the scale, the mass and the numerator together. If the scale changes,
rescale both sums before combining them. See Appendix A for the exponential law.

Example 117.1. Blocks of masses 3 and 1 have means 2 and 10. The common-scale numerator is
3·2+1·10 = 16 and the total mass is 4. The merged mean is 4. Averaging the two means without
the masses would give 6. See Figure 117.
-/

theorem case117 :
    ((3*2+1*10)/(3+1) : ℝ) = 4 ∧ ((2+10)/2 : ℝ) = 6 := by norm_num

/-!
Theorem 117.1. For positive real weights a,b and real values x,y, the merged mean equals x +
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
Theorem 117.2. A score s stored relative to m and then rescaled to M has weight exp(s−M).
Rescaling first to any intermediate reference b gives the same answer.

Proof. Multiplying exponentials adds the exponents. The terms m and −m cancel in the
direct conversion. On the two-step path b and −b cancel too. Multiplying both sides by the
value attached to the score proves the same identity for its numerator contribution. This
is the reason an implementation can discard a block after merging it.
-/

theorem softmaxChangeOfScale (s m b M : ℝ) :
    Real.exp (m-M) * Real.exp (s-m) = Real.exp (s-M) ∧
    Real.exp (b-M) * (Real.exp (m-b) * Real.exp (s-m)) = Real.exp (s-M) := by
  constructor
  · rw [← Real.exp_add, show m-M+(s-m) = s-M by ring]
  · rw [← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring

/-!
Theorem 117.3. On a common scale, merging three blocks of positive masses a,b,c and means
x,y,z yields the same weighted mean in either order.

Proof. If the first two blocks are merged first, their intermediate mean is divided by
a+b. Multiplication by their combined mass cancels that denominator. The numerator
becomes ax+by+cz. Merging the last two first instead cancels b+c and gives the same
numerator. The total mass is a+b+c in both orders. The proof assumes exact arithmetic.
Chapter 119 examines the effect of rounding.
-/

theorem threeBlockMerge (a b c x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a+b)*((a*x+b*y)/(a+b))+c*z)/((a+b)+c) =
      (a*x+(b+c)*((b*y+c*z)/(b+c)))/(a+(b+c)) := by
  rw [mul_div_cancel₀ _ (add_pos ha hb).ne', mul_div_cancel₀ _ (add_pos hb hc).ne',
    add_assoc (a*x) (b*y) (c*z), add_assoc a b c]

/-!
Lemma 117.1. For a finite block S, define N(S,m) as the sum of exp(sᵢ−m)vᵢ over its
indices. For any two real reference levels m,M, multiplying N(S,m) by exp(m−M) gives
N(S,M). Setting every value vᵢ to one gives the same rule for the mass L(S,m).

Proof. Distribute the multiplier over the finite sum. In term i the two exponentials give
exp((m−M)+(sᵢ−m))=exp(sᵢ−M). The coefficient vᵢ is unchanged. An empty block also satisfies
the identity since its sum is zero.
-/

theorem shiftWeightedSum {I : Type} (S : Finset I) (s v : I → ℝ)
    (m M : ℝ) :
    Real.exp (m-M) * (∑ i ∈ S, Real.exp (s i-m) * v i) =
      ∑ i ∈ S, Real.exp (s i-M) * v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← Real.exp_add, show m-M+(s i-m) = s i-M by ring]

/-!
Theorem 117.4. Let S and T be disjoint finite blocks with nonempty union. Compute their
statistics at any local levels a and b. Rescale each pair to the same level M and add the
two numerators and the two masses. The merged mass is positive and the merged quotient
equals direct softmax on the union of the two blocks.

Proof. Apply Lemma 117.1 to each block. Disjointness counts each index once, so the two
sums are exactly N(S∪T,M) and L(S∪T,M). The denominator is positive because every exponential
is positive and at least one index occurs. Apply the lemma to the union, now starting at
level zero. The numerator and denominator both gain the nonzero factor exp(−M). Cancelling
it leaves the direct quotient. The proof permits M=max(a,b), the choice that keeps both
rescaling factors at most one.
-/

theorem mergeSoftmax {I : Type} [DecidableEq I] (S T : Finset I)
    (h : Disjoint S T) (hne : (S ∪ T).Nonempty) (s v : I → ℝ)
    (a b M : ℝ) :
    let N := fun (U : Finset I) (m : ℝ) => ∑ i ∈ U, Real.exp (s i-m) * v i
    let L := fun (U : Finset I) (m : ℝ) => ∑ i ∈ U, Real.exp (s i-m)
    let L' := Real.exp (a-M) * L S a + Real.exp (b-M) * L T b
    0 < L' ∧ (Real.exp (a-M) * N S a + Real.exp (b-M) * N T b) / L' =
      N (S ∪ T) 0 / L (S ∪ T) 0 := by
  intro N L L'
  have mass (U : Finset I) (m : ℝ) :
      Real.exp (m-M) * L U m = L U M := by
    simpa [L] using shiftWeightedSum U s (fun _ => 1) m M
  have den : L' = L (S ∪ T) M := by
    unfold L'
    rw [mass, mass]
    exact (Finset.sum_union h).symm
  have num : Real.exp (a-M) * N S a + Real.exp (b-M) * N T b =
      N (S ∪ T) M := by
    unfold N
    rw [shiftWeightedSum, shiftWeightedSum, Finset.sum_union h]
  rw [den, num]
  refine ⟨Finset.sum_pos (fun i _ => Real.exp_pos _) hne, ?_⟩
  have changeN : Real.exp (0-M) * N (S ∪ T) 0 = N (S ∪ T) M :=
    shiftWeightedSum _ _ _ _ _
  rw [← mass (S ∪ T) 0, ← changeN, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-!
### Problems
-/

/-!
Exercise 117.1. Two blocks store local masses 2 and 1 with score maxima 0 and log 2. What
masses share the larger scale?

Hint. Subtract the shared maximum from each local maximum before exponentiating. Apply that
factor to the corresponding mass.

Solution. Multiply the first by exp(−log 2) = 1/2 and leave the second unchanged. The
common-scale masses are 1 and 1, so the means now carry equal weight.
-/

theorem workshop117 :
    2 * Real.exp (0 - Real.log 2) = 1 ∧
    1 * Real.exp (Real.log 2 - Real.log 2) = 1 := by
  rw [zero_sub, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-!
### Practice lab 77 · A two-block softmax check

The first block has scores 0,0 and scalar values 2,6. The second has a single score log 2
and value 10. The common maximum is log 2. Compare a streaming implementation against direct
evaluation.
-/

/-!
Exercise 117.2. Compute the local mass and value numerator in each block. Rescale the first
numerator to the common maximum.

Hint. The scores within each block equal its own maximum.

Solution. The local pairs (L,N) are (2,8) and (1,10). The first block scales by exp(−log
2)=1/2, reducing its numerator to 4. The second pair is unchanged.
-/

theorem streamedNumerator :
    (2+6 : ℝ)*Real.exp (-Real.log 2)=4 ∧
    (10 : ℝ)*Real.exp (Real.log 2-Real.log 2)=10 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

/-!
Exercise 117.3. Find the merged output. What would adding the two local pairs without
rescaling give?

Hint. Pair each scaled numerator with its corresponding scaled denominator.

Solution. The correct result is (4+10)/(1+1)=7. The unscaled sums give (8+10)/(2+1)=6.
Direct weights 1,1,2 give (2+6+20)/4=7, identifying the faulty implementation.
-/

theorem streamComparison :
    ((4+10)/(1+1) : ℝ)=7 ∧ ((8+10)/(2+1) : ℝ)=6 ∧
    ((2+6+2*10)/(1+1+2) : ℝ)=7 := by
  norm_num

/-!
Exercise 117.4. Verify the log normalizer both from the merged statistics and from the
original scores.

Hint. The merged mass in scaled units is two. Restore the maximum after taking the
logarithm.

Solution. The log normalizer is log 2+log 2=log 4. Direct evaluation gives
log(exp(0)+exp(0)+exp(log 2))=log 4. The block maximum contributes once, regardless of block
length.
-/

theorem streamNormalizer :
    Real.log 2+Real.log 2 =
      Real.log (Real.exp 0+Real.exp 0+Real.exp (Real.log 2)) := by
  rw [Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_zero,
    ← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (2:ℝ)≠0)]
  norm_num

/-!
Scope. The algebra of rescaling and merging applies separately to each component in exact
arithmetic. The quoted traffic estimate concerns a particular memory model. It is
independent of the identities proved here.
-/

/-!
## 118. Quantization and accumulation error

[Read chapter 118](books/LinearAlgebra.pdf#page=416)

Prerequisites. 51 · Induced norms and duality • 61 · Conditioning and sensitivity • 80 ·
Reverse differentiation of layers and scalar losses.

Quantization represents an entry approximately by a scale times an integer offset from a
chosen zero point. Write the reconstructed matrices as A+E and B+F. The errors include
clipping and rounding in the inputs. Multiplying the reconstructed values exactly isolates
the contribution of the input errors. A rounded accumulator would introduce another error.

For the spectral norm, submultiplicativity and the triangle inequality bound the input
contribution by ‖A‖‖F‖+‖E‖‖B‖+‖E‖‖F‖. Write R for the stored result minus the exact product
of reconstructed inputs. The total error bound needs an additional ‖R‖. If each partial sum
incurs an additive error with magnitude at most η, summing k updates with exact products
gives an entrywise accumulation error at most kη. This follows by adding the individual
error terms before applying the triangle inequality.

With grid spacing s>0, write an in-range value as s(k+t), where 0≤t≤1 and both surrounding
levels are available. Nearest rounding selects the closer endpoint, breaking ties toward the
even integer code, with absolute error at most s/2. Stochastic rounding selects the upper
endpoint with probability t. Its mean is s(k+t) and its error variance is s²t(1−t) by
summing the two squared errors. Saturation outside the grid can introduce bias in either
model.

Example 118.1. For a = 2, b = 3, e = 0.1 and f = −0.2, the terms af, eb and ef are −0.4, 0.3
and −0.02. Adding gives −0.12. Directly multiplying the perturbed factors gives 5.88 instead
of 6. See Figure 118.
-/

theorem case118 :
    (2*(-0.2) : ℝ) = -0.4 ∧ (0.1*3 : ℝ) = 0.3 ∧
    (0.1*(-0.2) : ℝ) = -0.02 ∧
    ((2+0.1)*(3-0.2) : ℝ) = 5.88 ∧
    ((2+0.1)*(3-0.2)-2*3 : ℝ) = -0.12 := by norm_num

/-!
Theorem 118.1. For real matrices A,B with matching perturbations E,F, (A+E)(B+F)−AB = AF +
EB + EF.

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
Theorem 118.2. Suppose two bounded linear maps B and A act in succession between real
normed spaces. Let Y and X be their respective input perturbations and let R be an additive
error map in the result. The operator norm of the total error is at most
‖A‖‖Y‖+‖X‖‖B‖+‖X‖‖Y‖+‖R‖.

Proof. Apply the perturbed composite to a vector, add the error R and subtract the original
output. Distributivity leaves AY+XB+XY+R. Apply the triangle inequality three times, then
bound each composition by the product of the two operator norms. A stored matrix of entry
errors defines such a map R even when the algorithm producing the errors is nonlinear.
-/

theorem errorBudget {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (A X : F →L[ℝ] G) (B Y : E →L[ℝ] F) (R : E →L[ℝ] G) :
    ‖(A+X).comp (B+Y) + R - A.comp B‖ ≤
      ‖A‖*‖Y‖ + ‖X‖*‖B‖ + ‖X‖*‖Y‖ + ‖R‖ := by
  have e : (A+X).comp (B+Y) + R - A.comp B =
      A.comp Y + X.comp B + X.comp Y + R := by
    ext x
    simp only [_root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, map_add]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  gcongr
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans
    (add_le_add (A.opNorm_comp_le Y) (X.opNorm_comp_le B))) (X.opNorm_comp_le Y)

/-!
Theorem 118.3. Start with y₀=0. At update i set yᵢ₊₁=yᵢ+xᵢ+δᵢ with |δᵢ|≤η. After k
updates the absolute difference between yₖ and the sum of the k exact inputs is at most kη.

Proof. At zero steps the accumulator and the empty sum both vanish. Suppose the error
after k steps is at most kη. Subtract the new exact sum from the updated accumulator. The
new input cancels, leaving the old error plus δₖ. Their absolute sum is bounded by
kη+η=(k+1)η. Induction completes the proof. Consecutive positive errors of size η attain
the bound, so cancellation cannot be assumed.
-/

theorem accumulatedError (x y δ : ℕ → ℝ) (k : ℕ) (η : ℝ)
    (h0 : y 0 = 0)
    (step : ∀ i < k, y (i+1) = y i + x i + δ i)
    (budget : ∀ i < k, |δ i| ≤ η) :
    |y k - ∑ i ∈ Finset.range k, x i| ≤ k * η := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have prev := ih (fun i hi => step i (by omega))
      (fun i hi => budget i (by omega))
    rw [step k (by omega), Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    rw [show y k + x k + δ k - ((∑ i ∈ Finset.range k, x i) + x k) =
      (y k - ∑ i ∈ Finset.range k, x i) + δ k by ring]
    exact (abs_add_le _ _).trans (add_le_add prev (budget k (by omega)))

/-!
Lemma 118.1. Consider the two neighboring grid values sk and s(k+1), with upper weight
t and lower weight 1−t. Their weighted mean is s(k+t), and their weighted squared deviation
from that mean is s²t(1−t).

Proof. The two multiples of sk add to sk and the upper point contributes an extra st.
Subtracting the mean gives deviations −st and s(1−t). Squaring and weighting gives
s²t(1−t) times t+(1−t), as claimed. For 0≤t≤1 these are the mean and variance of the
stochastic rounding rule. At either endpoint there is no variance.
-/

theorem roundingMoments (s k t : ℝ) :
    (1-t)*(s*k) + t*(s*(k+1)) = s*(k+t) ∧
    (1-t)*(s*k-s*(k+t))^2 + t*(s*(k+1)-s*(k+t))^2 = s^2*t*(1-t) := by
  constructor <;> ring

/-!
### Problems
-/

/-!
Exercise 118.1. For bounded endomorphisms of a real normed space, suppose both original
operator norms are at most 1 and both perturbation norms at most 0.01. Bound the product
error.

Hint. There are three error products. The one containing two perturbations contributes at a
different scale.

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
### Practice lab 78 · A symmetric integer grid

Use scale 1/2 and integer codes from −3 to 3 with zero point zero. Round to the closest code
after dividing by the scale, clipping to the code range. Take A with rows (1.1,−0.4) and
(0.6,1.4). There are no ties.
-/

/-!
Exercise 118.2. Give the four codes and the reconstructed matrix Q. Check the maximum
entrywise error.

Hint. Double the entries before rounding and halve the integer codes afterwards.

Solution. The scaled entries are 2.2, −0.8, 1.2 and 2.8. The codes are 2, −1, 1 and 3. Thus
Q has rows (1,−0.5) and (0.5,1.5). Every error has magnitude 0.1, strictly below half a grid
step.
-/

theorem symmetricGrid :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1.1,-0.4;0.6,1.4]
    let Q := (1/2:ℚ) • (!![2,-1;1,3] : Matrix (Fin 2) (Fin 2) ℚ)
    ∀ i j, |Q i j - A i j|=1/10 := by
  intro A Q i j
  fin_cases i <;> fin_cases j <;> norm_num [A,Q]

/-!
Exercise 118.3. Compare A and Q on the input (1,−1). Which output component reveals the
error?

Hint. An equal perturbation of both row entries cancels on this input.

Solution. The exact output is (1.5,−0.8). The reconstructed output is (1.5,−1). The first
component agrees while the second has error −0.2.
-/

theorem symmetricGridAction :
    let dot := fun u v : ℚ => u-v
    (dot 1.1 (-0.4),dot 0.6 1.4)=(1.5,-0.8) ∧
    (dot 1 (-0.5),dot 0.5 1.5)=(1.5,-1) := by
  norm_num

/-!
Exercise 118.4. If the second component incurs two additive accumulation errors of magnitude
at most 0.01 each, give a guaranteed bound on its total absolute error.

Hint. Separate the input error −0.2 from both accumulation errors.

Solution. By the triangle inequality the magnitude is at most 0.2+0.01+0.01=0.22. Both
rounding errors could have the same sign as the input error in this model.
-/

theorem gridAccumulation (a b : ℝ) (ha : |a| ≤ 0.01) (hb : |b| ≤ 0.01) :
    |-0.2+a+b| ≤ 0.22 := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

/-!
Scope. Exact expansion includes the product of perturbations. Additional rounding during
accumulation needs a separate model.
-/

/-!
## 119. Tiled evaluation and rounding order

[Read chapter 119](books/LinearAlgebra.pdf#page=420)

Prerequisites. 7 · Products and transposes • 90 · Strassen block multiplication and
operation counts • 118 · Quantization and accumulation error.

Tiling partitions a product into rectangular blocks. Each output block sums products over
the shared block index. Fusion evaluates a later operation before an intermediate array has
to be written out. The algebra below permits reassociation in exact arithmetic. A memory
cost comparison must also specify which blocks fit in fast storage and how often they are
reused.

For a normal-range operation use a relative model fl(s)=s(1+θ), |θ|≤u, assuming no overflow
or underflow. Along a path with k such factors, expanding their product and bounding every
nonconstant term gives a coefficient error at most (1+u)ᵏ−1. For a sum of products with
paths of length at most k, multiply this bound by the sum of absolute product magnitudes.
Cancellation can make the final result far smaller than that scale. A fused multiply-add
rounds the exact product plus the addend once.

Traffic model. For n by n matrices, computing each scalar output independently reads 2n³
words from slow memory and writes n². Suppose b divides n and fast memory holds three b by b
tiles. For each output tile, keep its running sum while streaming n/b tile pairs. Across
(n/b)² output tiles the input traffic is 2n³/b words. One final write per entry adds n². A
fused elementwise output operation can save an additional read and write of the entire
result. These counts ignore cache sharing between output tiles.

Example 119.1. Choose A = 2I, B = 3I, C = −I and D = I. Combining the products first gives
(6−1)X = 5X. The two separate branches give 6X and −X, whose sum agrees in exact arithmetic.
See Figure 119.
-/

theorem case119 {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) :
    ((2:ℝ)*3+(-1)*1) • x = (5:ℝ) • x ∧
    (2:ℝ) • ((3:ℝ) • x) + (-1:ℝ) • ((1:ℝ) • x) = (5:ℝ) • x := by
  constructor <;> module

/-!
Theorem 119.1. Over a field, (AB + CD)X = A(BX) + C(DX) for square matrices of the same
size.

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
Theorem 119.2. Write n=qb with q tiles per side and tile width b. Counting q² output
tiles, q pairs per tile and 2b² input words per pair gives R=2q³b² reads. Then bR=2n³. If
a separate output pass reads and writes n² entries, fusion saves 2n² transfers.

Proof. Multiply the three factors to obtain R. Multiplying by b supplies the third factor
of b, so the result is 2(qb)³. The separate pass adds n² reads and n² writes to the tiled
kernel’s reads and single output write. Subtracting the fused cost leaves twice the output
area. This counts transfers in the stated model, with no claim about wall-clock speed.
-/

theorem tileReadCount (q b : ℕ) :
    let n := q*b
    let reads := q^2*q*(2*b^2)
    b*reads = 2*n^3 ∧
    reads+n^2+n^2+n^2 = (reads+n^2)+2*n^2 := by
  intro n reads
  dsimp [n,reads]
  constructor <;> ring

/-!
### Problems
-/

/-!
Exercise 119.1. Check the rounding interval for −999·1.01 to three significant decimal
digits and compare (1000−999)·1.01 with 1000·1.01 plus the rounded product.

Hint. Locate the neighboring multiples of ten around the exact negative product. Compare
distances from the two midpoints surrounding −1010.

Solution. The product −1008.99 lies strictly between −1015 and −1005, so rounding to the
nearest ten gives −1010. The first expression gives 1.01 and the second gives 1010−1010 = 0.
-/

theorem workshop119 :
    (1000-999 : ℚ)*1.01 = 1.01 ∧
    (-1015:ℚ) < (-999)*1.01 ∧ (-999:ℚ)*1.01 < -1005 ∧
    (1000:ℚ)*1.01 - 1010 = 0 := by norm_num

/-!
### Practice lab 79 · Rounding order and block traffic

Work in base ten with three significant digits, rounding to nearest after each operation.
Compute 1000·1.01−999·1.01. Near 1000 the neighboring representable numbers above 1000 are
spaced by ten. Near one the spacing is 0.01. All input values are exact in this model. For
the final cost comparison, return to the tile traffic model above.
-/

/-!
Exercise 119.2. Bound the relative error in the rounded second product and compare it with
the final relative error after separate products.

Hint. The exact second product is 1008.99. The stored value is 1010.

Solution. The product error 1.01 is less than 0.2 percent of 1008.99. Equal rounded products
subtract to zero. Relative to the exact difference 1.01 the final relative error is one.
-/

theorem cancellationRelative :
    ((1010-999*1.01)/(999*1.01) : ℚ)<2/1000 ∧
    ((1.01-(1010-1010))/1.01 : ℚ)=1 := by
  norm_num

/-!
Exercise 119.3. Which product should be evaluated exactly inside a fused multiply-add if the
other product is rounded first?

Hint. Compare the two possible rounded addends.

Solution. The standalone product 1000·1.01 is exactly 1010. Fuse −999·1.01 with that addend
to obtain the representable 1.01. Reversing the roles gives 1000·1.01−1010=0 because the
second product was rounded too early.
-/

theorem fusionOrder :
    ((-999)*1.01+1010 : ℚ)=1.01 ∧ ((1000:ℚ)*1.01-1010)=0 := by
  norm_num

/-!
Exercise 119.4. Compare input and output traffic for n=1024, tile width 32 and a fused
elementwise postprocessing step. How many transfers does fusion save relative to a separate
pass?

Hint. Each output tile consumes 32 pairs of tiles. Count words and treat one read or one
write as one transfer.

Solution. Scalar evaluation reads 2,147,483,648 input words. Tiling reads 67,108,864, a
factor of 32 less, and the fused kernel writes 1,048,576 output words. A separate
postprocessing pass would add one read and one write per output, saving 2,097,152 transfers
by fusion.
-/

theorem tileWordCounts :
    2 * (1024:ℕ)^3 = 2147483648 ∧
    32^2 * 32 * 2 * (32:ℕ)^2 = 67108864 ∧
    67108864 + (1024:ℕ)^2 = 68157440 ∧
    2 * (1024:ℕ)^2 = 2097152 := by
  norm_num

/-!
Scope. Field arithmetic justifies reassociation. A rounded computation can follow a
different reduction path.
-/

/-!
## 120. Rational witnesses for residual certificates

[Read chapter 120](books/LinearAlgebra.pdf#page=423)

Prerequisites. 51 · Induced norms and duality • 61 · Conditioning and sensitivity • 113 ·
Mixed-precision refinement and error bounds.

An a posteriori bound uses information computed after an approximation is available. Given
Ax★=b and candidate x, write x★−x as B(b−Ax)+(I−BA)(x★−x). Bound the norm of the first term
by r and the operator norm of the defect by q. A certificate needs rigorous upper bounds.
Rational data or outward-rounded intervals can supply them.

Use one fixed vector norm and a compatible operator norm, so ‖Dv‖≤‖D‖‖v‖ for every v. Taking
norms of the error identity gives e≤r+qe with e=‖x★−x‖. For q<1 the gap 1−q is positive. A
certificate with claimed bound E can be checked without division by verifying r≤(1−q)E. If
existence of x★ is in question, consider a vector v with Av=0. Then v=(I−BA)v and ‖v‖≤q‖v‖,
forcing v=0. For a square finite-dimensional problem this injectivity implies bijectivity.

Interval arithmetic encloses uncertainty. Add intervals by adding corresponding endpoints.
For multiplication, take the minimum and maximum of all four endpoint products, since for
either variable fixed the product is affine in the other. Round lower bounds down and upper
bounds up after each operation. Divide only by intervals excluding zero using the reciprocal
interval. See the verification notes for the trust boundary. An exact implication in Lean
still requires valid input enclosures from the numerical computation.

Example 120.1. Suppose e ≤ d ≤ 0.003+0.25e. Combining the inequalities and subtracting one
quarter of e gives 0.75e ≤ 0.003. Division by 0.75 yields the certified upper bound e ≤
0.004. See Figure 120.
-/

theorem case120 (e d : ℝ) (h : e ≤ d) (k : d ≤ 0.003+0.25*e) :
    e ≤ 0.004 := by
  linarith

/-!
Theorem 120.1. For real d,r,e,q with q < 1, if d ≤ r + qe and e ≤ d, then e ≤ r/(1−q).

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
Theorem 120.2. For a real sequence of error estimates, assume eₖ₊₁≤r+qeₖ, and 0≤q<1. Then at every
step k the error is bounded by L+qᵏ(e₀−L), where L=r/(1−q).

Proof. The choice of L solves L=r+qL. Subtract that equality from the recurrence. At step
zero the bound is exact. Multiply the previous bound on eₖ−L by q, preserving order
because q is nonnegative. One more application of the recurrence gives the next power of
q. Thus a persistent residual changes the limiting bound even when q is very small.
-/

theorem iteratedCertificate (e : ℕ → ℝ) (r q : ℝ) (hq : 0 ≤ q) (hu : q < 1)
    (step : ∀ k, e (k+1) ≤ r+q*e k) (k : ℕ) :
    e k ≤ r/(1-q)+q^k*(e 0-r/(1-q)) := by
  have fixed : r+q*(r/(1-q)) = r/(1-q) := by
    have h := div_mul_cancel₀ r (sub_ne_zero.mpr hu.ne')
    linarith
  induction k with
  | zero => rw [pow_zero, one_mul]; linarith
  | succ k ih =>
    rw [pow_succ]
    linarith [step k, mul_le_mul_of_nonneg_left ih hq]

/-!
Theorem 120.3. Suppose A and B are bounded endomorphisms of a finite-dimensional real
normed space. If ‖I−BA‖<1, then A is bijective. Consequently each right-hand side has a
unique exact solution to which the residual estimate applies.

Proof. Suppose Ax=Ay. Set v=x−y and D=I−BA. Then Av=0, so Dv=v. If v were nonzero,
‖v‖=‖Dv‖≤‖D‖‖v‖<‖v‖ would be impossible. Hence x=y. Since A acts on a single
finite-dimensional space, Exercise 17.4 now gives surjectivity. This step explains why a
small left defect provides existence here. For a rectangular system an injective map can
still miss a right-hand side.
-/

theorem defectBijective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : E →L[ℝ] E)
    (hq : ‖ContinuousLinearMap.id ℝ E - B.comp A‖ < 1) :
    Function.Bijective A := by
  let D := ContinuousLinearMap.id ℝ E - B.comp A
  have hinj : Function.Injective A := by
    intro x y heq
    have fix : D (x-y) = x-y := by
      simp only [D, _root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, map_sub, heq]
      abel
    by_contra hne
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have k := D.le_opNorm (x-y)
    rw [fix] at k
    exact (not_lt.mpr k) (mul_lt_of_lt_one_left pos hq)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := A.toLinearMap)).mp hinj⟩

/-!
### Problems
-/

/-!
Exercise 120.1. For bounded endomorphisms A and B on one real normed space with Ay = b,
prove the residual certificate for ‖y−x‖ when ‖I−BA‖ < 1.

Hint. Add and subtract B(Ay−Ax) inside y−x. One resulting term uses b−Ax and the other
contains the defect operator.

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
### Practice lab 80 · Audit a rational certificate

For the real scalar equation 3y=1 take the approximation x=33/100 and the correction B=1/4.
Use absolute value as the vector norm. All witness values can be checked with rational
arithmetic, so there is no rounding assumption.
-/

/-!
Exercise 120.2. Compute r and q exactly, and verify that E=1/300 passes the division-free
test.

Hint. The corrected residual is B(1−3x). The defect is 1−3B.

Solution. The residual before correction is 1/100. Thus r=1/400 and q=1/4. The gap is 3/4,
and (3/4)(1/300)=1/400. The certificate passes with equality.
-/

theorem rationalWitness :
    let r := |(1/4:ℚ)*(1-3*(33/100))|
    let q := |(1:ℚ)-3*(1/4)|
    r=1/400 ∧ q=1/4 ∧ q<1 ∧ r=(1-q)*(1/300) := by
  norm_num

/-!
Exercise 120.3. Prove the bound for any real y satisfying the equation. Can the proposed
bound be tightened?

Hint. Solve the scalar equation to compare the actual error with the certificate.

Solution. The equation forces y=1/3. Subtracting 33/100 gives 1/300. The bound is attained,
so any strictly smaller upper bound fails.
-/

theorem witnessSharp (y : ℝ) (h : 3*y=1) :
    |y-33/100|=1/300 := by
  rw [show y=1/3 by linarith]
  norm_num

/-!
Exercise 120.4. Show why the test must reject q≥1 even when r=0. Produce arbitrarily large
errors consistent with the scalar inequality.

Hint. Take any proposed nonnegative error cap and increase it by one.

Solution. For any cap C≥0 put e=C+1. Since q≥1 and e>0, the inequality e≤0+qe holds although
e>C. At q=1 the choice B=0 produces a zero corrected residual for every candidate, so the
defect check is essential.
-/

theorem witnessFailure (q C : ℝ) (hq : 1 ≤ q) (hc : 0 ≤ C) :
    ∃ e : ℝ, 0 ≤ e ∧ C < e ∧ e ≤ 0+q*e := by
  refine ⟨C+1,by linarith,by linarith,?_⟩
  nlinarith

/-!
Scope. The one-step certificate requires q<1. The repeated estimate also needs q≥0 to
keep the direction of the inequalities. The residual estimate assumes that a solution
exists. Theorem 120.3 establishes existence and uniqueness in the finite-dimensional
square case for the operator norm.
-/

/-!
[Proof index and verification](books/LinearAlgebra.pdf#page=650)
-/

end MathBooks.LinearAlgebra
end
