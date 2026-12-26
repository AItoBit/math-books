import Std

namespace MathBooks.LinearAlgebra

/-!
# Linear Algebra

Year 1 · Semester 1 · 150 pages · [Open book](books/LinearAlgebra.pdf#page=1)

 * [Contents · 2](books/LinearAlgebra.pdf#page=2)
 * [Study routes · 3](books/LinearAlgebra.pdf#page=3)
 * [Lean guide · 4](books/LinearAlgebra.pdf#page=4)
-/

/-!
## 1. Equations and matrices

[Read pages 5–15](books/LinearAlgebra.pdf#page=5)

 * [01 · Scalars and proof · 6](books/LinearAlgebra.pdf#page=6)
 * [02 · Vectors and combinations · 7](books/LinearAlgebra.pdf#page=7)
 * [03 · Lines, planes and affine coordinates · 8](books/LinearAlgebra.pdf#page=8)
 * [04 · Elimination as an equivalence · 9](books/LinearAlgebra.pdf#page=9)
 * [05 · Pivots and free parameters · 10](books/LinearAlgebra.pdf#page=10)
 * [06 · Matrices as actions · 11](books/LinearAlgebra.pdf#page=11)
 * [07 · Products and transposes · 12](books/LinearAlgebra.pdf#page=12)
 * [08 · One-sided inverses · 13](books/LinearAlgebra.pdf#page=13)
 * [09 · Triangular systems and LU · 14](books/LinearAlgebra.pdf#page=14)
 * [10 · Block systems and complements · 15](books/LinearAlgebra.pdf#page=15)

In the exercise on page 6, three times an unknown is one in the field of five elements.
Try multiplying the equation by two. The coefficient becomes six, which acts as one
modulo five. The equivalence below checks both the proposed solution and its uniqueness
by testing the five possible residues.
-/

theorem inverseOfThree (x : Fin 5) : 3 * x = 1 ↔ x = 2 := by
  revert x
  decide

/-!
## 2. Vector spaces and linear maps

[Read pages 16–26](books/LinearAlgebra.pdf#page=16)

 * [11 · Spaces and subspaces · 17](books/LinearAlgebra.pdf#page=17)
 * [12 · Generating sets and span · 18](books/LinearAlgebra.pdf#page=18)
 * [13 · Independence and exchange · 19](books/LinearAlgebra.pdf#page=19)
 * [14 · Bases and coordinate maps · 20](books/LinearAlgebra.pdf#page=20)
 * [15 · Sums and direct decompositions · 21](books/LinearAlgebra.pdf#page=21)
 * [16 · Linear maps and fibers · 22](books/LinearAlgebra.pdf#page=22)
 * [17 · Rank and nullity · 23](books/LinearAlgebra.pdf#page=23)
 * [18 · Four subspaces and products · 24](books/LinearAlgebra.pdf#page=24)
 * [19 · Quotients and exactness · 25](books/LinearAlgebra.pdf#page=25)
 * [20 · Duality and annihilators · 26](books/LinearAlgebra.pdf#page=26)

The plane on page 17 contains the two directions $`(1,-1,0)` and $`(0,1,-1)`.
Can these two vectors reach every point of the plane? The outer coordinates force the
coefficients to be $`x` and $`-z`. The middle coordinate then follows from the plane equation.
This gives a constructive test for membership over the rationals.
-/

theorem planeCoordinates (x y z : Rat) :
    x + y + z = 0 ↔ ∃ a b : Rat, (x, y, z) = (a, -a + b, -b) := by
  constructor
  · intro h
    exact ⟨x, -z, by simp only [Prod.mk.injEq]; grind⟩
  · rintro ⟨a, b, h⟩
    simp only [Prod.mk.injEq] at h
    grind

/-!
## 3. Determinants and spectra

[Read pages 27–37](books/LinearAlgebra.pdf#page=27)

 * [21 · Determinants and orientation · 28](books/LinearAlgebra.pdf#page=28)
 * [22 · Volume and invertibility · 29](books/LinearAlgebra.pdf#page=29)
 * [23 · Minors and the adjugate · 30](books/LinearAlgebra.pdf#page=30)
 * [24 · Trace and cyclic symmetry · 31](books/LinearAlgebra.pdf#page=31)
 * [25 · Eigenvectors and invariant lines · 32](books/LinearAlgebra.pdf#page=32)
 * [26 · Similarity and characteristic roots · 33](books/LinearAlgebra.pdf#page=33)
 * [27 · Diagonalization and powers · 34](books/LinearAlgebra.pdf#page=34)
 * [28 · Cayley–Hamilton and polynomials · 35](books/LinearAlgebra.pdf#page=35)
 * [29 · Nilpotence and Jordan chains · 36](books/LinearAlgebra.pdf#page=36)
 * [30 · Primary decomposition and projectors · 37](books/LinearAlgebra.pdf#page=37)

The columns on page 28 give signed area five. In the exercise, swap them and double
the new first column. The sign records the change in orientation, while the factor two
records the change in size. Expand both areas before substituting the numerical data.
-/

def area (u v : Rat × Rat) : Rat := u.1 * v.2 - v.1 * u.2

theorem swapAndDouble (u v : Rat × Rat) :
    area (2 * v.1, 2 * v.2) u = -2 * area u v := by
  simp only [area]
  grind

theorem transformedArea : area (2, 4) (3, 1) = -10 := by
  simp only [area]
  grind

/-!
## 4. Geometry and approximation

[Read pages 38–48](books/LinearAlgebra.pdf#page=38)

 * [31 · Inner products and inequalities · 39](books/LinearAlgebra.pdf#page=39)
 * [32 · Orthogonality and distance · 40](books/LinearAlgebra.pdf#page=40)
 * [33 · Projection and best approximation · 41](books/LinearAlgebra.pdf#page=41)
 * [34 · Gram–Schmidt and QR · 42](books/LinearAlgebra.pdf#page=42)
 * [35 · Least squares and normal equations · 43](books/LinearAlgebra.pdf#page=43)
 * [36 · Adjoints and unitary maps · 44](books/LinearAlgebra.pdf#page=44)
 * [37 · The finite spectral theorem · 45](books/LinearAlgebra.pdf#page=45)
 * [38 · Quadratic forms and positivity · 46](books/LinearAlgebra.pdf#page=46)
 * [39 · Singular values and low rank · 47](books/LinearAlgebra.pdf#page=47)
 * [40 · Pseudoinverses and inverse problems · 48](books/LinearAlgebra.pdf#page=48)

The inner product example on page 39 leaves a gap between the squared bound and
the squared dot product. For the vectors $`(1,2)` and $`(2,1)` the gap is nine.
The following identity explains why it is a square for every pair of rational vectors.
Collinear vectors have zero signed area, so they give equality.
-/

theorem cauchyGap (u v : Rat × Rat) :
    (u.1^2 + u.2^2) * (v.1^2 + v.2^2) - (u.1*v.1 + u.2*v.2)^2 = (area u v)^2 := by
  unfold area
  grind

/-!
## 5. Algebraic structures

[Read pages 49–59](books/LinearAlgebra.pdf#page=49)

 * [41 · Modules and torsion · 50](books/LinearAlgebra.pdf#page=50)
 * [42 · Smith normal form · 51](books/LinearAlgebra.pdf#page=51)
 * [43 · Cyclic modules and rational form · 52](books/LinearAlgebra.pdf#page=52)
 * [44 · Bilinear and quadratic forms · 53](books/LinearAlgebra.pdf#page=53)
 * [45 · Symplectic vector spaces · 54](books/LinearAlgebra.pdf#page=54)
 * [46 · Multilinear maps and tensors · 55](books/LinearAlgebra.pdf#page=55)
 * [47 · Alternating maps and exterior powers · 56](books/LinearAlgebra.pdf#page=56)
 * [48 · Projective spaces and Grassmannians · 57](books/LinearAlgebra.pdf#page=57)
 * [49 · Representations and intertwiners · 58](books/LinearAlgebra.pdf#page=58)
 * [50 · Matrix groups and Lie algebras · 59](books/LinearAlgebra.pdf#page=59)

The exercise on page 50 adds the residues four and two modulo twelve.
Their sum is six. A multiplier kills this sum precisely when it is even.
In particular, two works already, even though multiplying the two individual
orders gives eighteen. Division with remainder captures the whole set of multipliers.
-/

theorem killsSum (k : Nat) : k * (4 + 2) % 12 = 0 ↔ k % 2 = 0 := by
  omega

/-!
## 6. Matrix and operator analysis

[Read pages 60–70](books/LinearAlgebra.pdf#page=60)

 * [51 · Induced norms and duality · 61](books/LinearAlgebra.pdf#page=61)
 * [52 · Positive cones and order · 62](books/LinearAlgebra.pdf#page=62)
 * [53 · Spectral bounds and localization · 63](books/LinearAlgebra.pdf#page=63)
 * [54 · Majorization and mixing · 64](books/LinearAlgebra.pdf#page=64)
 * [55 · Perturbations and residuals · 65](books/LinearAlgebra.pdf#page=65)
 * [56 · Resolvents and pseudospectra · 66](books/LinearAlgebra.pdf#page=66)
 * [57 · Matrix functions and approximation · 67](books/LinearAlgebra.pdf#page=67)
 * [58 · Hilbert spaces and adjoints · 68](books/LinearAlgebra.pdf#page=68)
 * [59 · Compactness and Fredholm theory · 69](books/LinearAlgebra.pdf#page=69)
 * [60 · Trace ideals and energy · 70](books/LinearAlgebra.pdf#page=70)

Can two projections each preserve a nonzero vector while their product vanishes?
Use the coordinate axes suggested on page 61. The vertical projection sends every
point to a vector in the kernel of the horizontal projection. Reversing the order
exchanges the roles of the axes.
-/

def horizontal (v : Rat × Rat) : Rat × Rat := (v.1, 0)
def vertical (v : Rat × Rat) : Rat × Rat := (0, v.2)

theorem disjointProjections (v : Rat × Rat) :
    horizontal (1, 0) = (1, 0) ∧ vertical (0, 1) = (0, 1) ∧
    horizontal (vertical v) = (0, 0) ∧ vertical (horizontal v) = (0, 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-!
## 7. Numerical linear algebra

[Read pages 71–81](books/LinearAlgebra.pdf#page=71)

 * [61 · Conditioning and sensitivity · 72](books/LinearAlgebra.pdf#page=72)
 * [62 · Residuals and backward error · 73](books/LinearAlgebra.pdf#page=73)
 * [63 · Orthogonal transformations · 74](books/LinearAlgebra.pdf#page=74)
 * [64 · Computing eigenvalues · 75](books/LinearAlgebra.pdf#page=75)
 * [65 · Sparse direct solvers · 76](books/LinearAlgebra.pdf#page=76)
 * [66 · Krylov spaces and shifts · 77](books/LinearAlgebra.pdf#page=77)
 * [67 · Conjugate gradients · 78](books/LinearAlgebra.pdf#page=78)
 * [68 · Minimum residual methods · 79](books/LinearAlgebra.pdf#page=79)
 * [69 · Preconditioning · 80](books/LinearAlgebra.pdf#page=80)
 * [70 · Iterative refinement · 81](books/LinearAlgebra.pdf#page=81)

On page 72 the data along the second axis shrink by a factor of one hundred.
A difference of one hundredth between the two data readings corresponds to
a difference of one between the recovered coordinates.
Write the two measurement equations separately before subtracting them.
-/

theorem amplifiedChange (x y u v : Rat) (hx : x = 100 * u) (hy : y = 100 * v) :
    x - y = 100 * (u - v) := by
  rw [hx, hy]
  grind

theorem unitShift (x y u v : Rat) (hx : x = 100 * u) (hy : y = 100 * v)
    (h : 100 * (u - v) = 1) : x - y = 1 :=
  (amplifiedChange x y u v hx hy).trans h

/-!
## 8. Models and applications

[Read pages 82–92](books/LinearAlgebra.pdf#page=82)

 * [71 · Spectral graph theory · 83](books/LinearAlgebra.pdf#page=83)
 * [72 · Markov chains and mixing · 84](books/LinearAlgebra.pdf#page=84)
 * [73 · Fourier methods and convolution · 85](books/LinearAlgebra.pdf#page=85)
 * [74 · Linear dynamics and time stepping · 86](books/LinearAlgebra.pdf#page=86)
 * [75 · Control and observability · 87](books/LinearAlgebra.pdf#page=87)
 * [76 · Discretizing differential equations · 88](books/LinearAlgebra.pdf#page=88)
 * [77 · Regression and principal components · 89](books/LinearAlgebra.pdf#page=89)
 * [78 · Convex and semidefinite programs · 90](books/LinearAlgebra.pdf#page=90)
 * [79 · Quantum states and channels · 91](books/LinearAlgebra.pdf#page=91)
 * [80 · Learning and reverse differentiation · 92](books/LinearAlgebra.pdf#page=92)

For the three vertices on page 83, write the Laplacian at the middle vertex as
$`2y-x-z`. Pair each vertex value with its Laplacian and collect by edge.
This calculation also explains why adding a constant to all vertex values
leaves the energy unchanged.
-/

theorem pathEnergy (x y z : Rat) :
    x * (x - y) + y * (2*y - x - z) + z * (z - y) = (x - y)^2 + (y - z)^2 := by
  grind

theorem pathExample : (1 - 3 : Rat)^2 + (3 - 2)^2 = 5 := by grind

/-!
## 9. Discrete and exact methods

[Read pages 93–103](books/LinearAlgebra.pdf#page=93)

 * [81 · Finite fields and linear codes · 94](books/LinearAlgebra.pdf#page=94)
 * [82 · Representable matroids · 95](books/LinearAlgebra.pdf#page=95)
 * [83 · Fraction-free exact elimination · 96](books/LinearAlgebra.pdf#page=96)
 * [84 · Chain complexes and homology · 97](books/LinearAlgebra.pdf#page=97)
 * [85 · Hodge Laplacians · 98](books/LinearAlgebra.pdf#page=98)
 * [86 · Quivers and persistence modules · 99](books/LinearAlgebra.pdf#page=99)
 * [87 · Universal properties in vector spaces · 100](books/LinearAlgebra.pdf#page=100)
 * [88 · Matrix pencils and polynomial systems · 101](books/LinearAlgebra.pdf#page=101)
 * [89 · Tropical matrix products · 102](books/LinearAlgebra.pdf#page=102)
 * [90 · Bilinear complexity of multiplication · 103](books/LinearAlgebra.pdf#page=103)

In the binary example on page 94 the first two bits are free. The last bit says
whether they differ. Thus the four possible input pairs give four distinct
words. To check uniqueness, ask whether the parity condition can hold for
any other choice of the third bit.
-/

theorem thirdBit (u v w : Bool) : ((u ^^ v) ^^ w) = false ↔ w = (u ^^ v) := by
  cases u <;> cases v <;> cases w <;> decide

/-!
## 10. Scientific computing

[Read pages 104–114](books/LinearAlgebra.pdf#page=104)

 * [91 · Transporting generalized eigenvectors · 105](books/LinearAlgebra.pdf#page=105)
 * [92 · Sylvester and Lyapunov equations · 106](books/LinearAlgebra.pdf#page=106)
 * [93 · Toeplitz matrices and displacement rank · 107](books/LinearAlgebra.pdf#page=107)
 * [94 · Low-rank inverse updates · 108](books/LinearAlgebra.pdf#page=108)
 * [95 · Domain decomposition and interfaces · 109](books/LinearAlgebra.pdf#page=109)
 * [96 · Multigrid and coarse corrections · 110](books/LinearAlgebra.pdf#page=110)
 * [97 · Inverse problems and regularization · 111](books/LinearAlgebra.pdf#page=111)
 * [98 · Matrix completion and factor models · 112](books/LinearAlgebra.pdf#page=112)
 * [99 · Polynomial eigenvalue problems · 113](books/LinearAlgebra.pdf#page=113)
 * [100 · Projection and model reduction · 114](books/LinearAlgebra.pdf#page=114)

The change of coordinates on page 105 inserts a common left factor into a
generalized eigenvalue equation. Once the scalar has been moved inside that
factor, injectivity is exactly the cancellation step. We isolate the two
assumptions so the calculation also works for an abstract rule for scaling.
-/

theorem transportEquation {V : Type} (L scale : V → V) (x y : V)
    (cancel : Function.Injective L) (commute : ∀ v, scale (L v) = L (scale v)) :
    L x = scale (L y) ↔ x = scale y := by
  rw [commute]
  exact ⟨fun h => cancel h, fun h => congrArg L h⟩

/-!
## 11. Randomness, tensors and operators

[Read pages 115–125](books/LinearAlgebra.pdf#page=115)

 * [101 · Random spectra and moments · 116](books/LinearAlgebra.pdf#page=116)
 * [102 · Covariance in high dimensions · 117](books/LinearAlgebra.pdf#page=117)
 * [103 · Matrix concentration · 118](books/LinearAlgebra.pdf#page=118)
 * [104 · Random embeddings and sketches · 119](books/LinearAlgebra.pdf#page=119)
 * [105 · Randomized range finding · 120](books/LinearAlgebra.pdf#page=120)
 * [106 · Tensor networks and contractions · 121](books/LinearAlgebra.pdf#page=121)
 * [107 · Tensor rank and degeneration · 122](books/LinearAlgebra.pdf#page=122)
 * [108 · Geometry of low-rank models · 123](books/LinearAlgebra.pdf#page=123)
 * [109 · Completely positive maps · 124](books/LinearAlgebra.pdf#page=124)
 * [110 · Operator algebras and symmetry · 125](books/LinearAlgebra.pdf#page=125)

Take the symmetric matrix on page 116 and allow arbitrary diagonal entries.
The off-diagonal entry contributes once to each diagonal entry of the square.
This accounts for the factor two in the trace and gives eight in the example
where both diagonal entries vanish and the common off-diagonal entry is two.
-/

theorem traceOfSquare (a b d : Rat) :
    (a*a + b*b) + (b*b + d*d) = a^2 + 2*b^2 + d^2 := by
  grind

/-!
## 12. Research projects

[Read pages 126–136](books/LinearAlgebra.pdf#page=126)

 * [111 · Stochastic trace estimation · 127](books/LinearAlgebra.pdf#page=127)
 * [112 · Block Krylov approximation · 128](books/LinearAlgebra.pdf#page=128)
 * [113 · Mixed-precision convergence · 129](books/LinearAlgebra.pdf#page=129)
 * [114 · Spectral graph sparsification · 130](books/LinearAlgebra.pdf#page=130)
 * [115 · Tensor network conditioning · 131](books/LinearAlgebra.pdf#page=131)
 * [116 · Adapters and effective rank · 132](books/LinearAlgebra.pdf#page=132)
 * [117 · Streaming attention · 133](books/LinearAlgebra.pdf#page=133)
 * [118 · Quantized matrix products · 134](books/LinearAlgebra.pdf#page=134)
 * [119 · GPU tiling and kernel fusion · 135](books/LinearAlgebra.pdf#page=135)
 * [120 · Certified numerical linear algebra · 136](books/LinearAlgebra.pdf#page=136)

The sign probes on page 127 give eleven and negative five for a matrix of trace
three. Subtract the trace from each probe before squaring. In general the two
deviations are opposites, so the two squared errors coincide. Each is the
square of the sum of the off-diagonal entries.
-/

theorem probeErrors (a b c d : Rat) :
    ((a+b+c+d) - (a+d))^2 = (b+c)^2 ∧ ((a-b-c+d) - (a+d))^2 = (b+c)^2 := by
  constructor <;> grind

theorem observedVariance : (11 - 3 : Rat)^2 = 64 ∧ (-5 - 3 : Rat)^2 = 64 := by
  constructor <;> grind

/-!
## Further reading and reference

 * [Choosing a method · 137](books/LinearAlgebra.pdf#page=137)
 * [Verification and reproducibility · 138](books/LinearAlgebra.pdf#page=138)
 * [Reading and sources I · 139](books/LinearAlgebra.pdf#page=139)
 * [Reading and sources II · 140](books/LinearAlgebra.pdf#page=140)
 * [Subject index Abs – Cau · 141](books/LinearAlgebra.pdf#page=141)
 * [Subject index Cay – Def · 142](books/LinearAlgebra.pdf#page=142)
 * [Subject index Del – Fie · 143](books/LinearAlgebra.pdf#page=143)
 * [Subject index Fie – Imp · 144](books/LinearAlgebra.pdf#page=144)
 * [Subject index Imp – Loc · 145](books/LinearAlgebra.pdf#page=145)
 * [Subject index Loe – Ord · 146](books/LinearAlgebra.pdf#page=146)
 * [Subject index Ort – Qua · 147](books/LinearAlgebra.pdf#page=147)
 * [Subject index Quo – Sad · 148](books/LinearAlgebra.pdf#page=148)
 * [Subject index Sam – Sub · 149](books/LinearAlgebra.pdf#page=149)
 * [Subject index Sub – Zer · 150](books/LinearAlgebra.pdf#page=150)
-/

end MathBooks.LinearAlgebra
