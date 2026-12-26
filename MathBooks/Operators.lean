import Std

namespace MathBooks.Operators

/-!
# Linear Algebra — From Vector Spaces to Tensors

Year 1 · Semester 2 · 247 pages · [Open book](books/Operators.pdf#page=1)

 * [Contents · 2](books/Operators.pdf#page=2)
 * [A study plan · 3](books/Operators.pdf#page=3)
 * [Language and notation · 4](books/Operators.pdf#page=4)
 * [Choosing a proof · 5](books/Operators.pdf#page=5)
 * [A worked coordinate proof · 6](books/Operators.pdf#page=6)
 * [Reading the Lean code · 7](books/Operators.pdf#page=7)
 * [The ambient spaces in Lean · 8](books/Operators.pdf#page=8)
-/

/-!
## 1. Vector spaces

[Read pages 9–28](books/Operators.pdf#page=9)

 * [01 Scalars and complex arithmetic · 10](books/Operators.pdf#page=10)
 * [01 Examples and exercises · 11](books/Operators.pdf#page=11)
 * [01 Formal proofs · 12](books/Operators.pdf#page=12)
 * [02 Coordinates as functions · 13](books/Operators.pdf#page=13)
 * [02 Examples and exercises · 14](books/Operators.pdf#page=14)
 * [02 Formal proofs · 15](books/Operators.pdf#page=15)
 * [03 The additive structure of a vector space · 16](books/Operators.pdf#page=16)
 * [03 Examples and exercises · 17](books/Operators.pdf#page=17)
 * [03 Formal proofs · 18](books/Operators.pdf#page=18)
 * [04 Scalar multiplication and cancellation · 19](books/Operators.pdf#page=19)
 * [04 Examples and exercises · 20](books/Operators.pdf#page=20)
 * [04 Formal proofs · 21](books/Operators.pdf#page=21)
 * [05 Recognizing subspaces · 22](books/Operators.pdf#page=22)
 * [05 Examples and exercises · 23](books/Operators.pdf#page=23)
 * [05 Formal proofs · 24](books/Operators.pdf#page=24)
 * [06 Sums and uniqueness of components · 25](books/Operators.pdf#page=25)
 * [06 Examples and exercises · 26](books/Operators.pdf#page=26)
 * [06 Formal proofs · 27](books/Operators.pdf#page=27)
 * [Chapter 1 Revision paper · 28](books/Operators.pdf#page=28)

In Exercise 01.4 on page 11, represent a complex number by its two coordinates.
Multiplication by the imaginary unit takes $`(x,y)` to $`(-y,x)`. Track the signs
for two steps, then apply the same pair of steps to the result. Rational coordinates
are enough to see the quarter turn and its inverse.
-/

abbrev Plane := Rat × Rat

def turn (v : Plane) : Plane := (-v.2, v.1)

theorem fourTurns (v : Plane) : turn (turn (turn (turn v))) = v := by
  cases v
  simp only [turn, Prod.mk.injEq]
  grind

/-!
## 2. Bases and dimension

[Read pages 29–48](books/Operators.pdf#page=29)

 * [07 Span and redundant generators · 30](books/Operators.pdf#page=30)
 * [07 Examples and exercises · 31](books/Operators.pdf#page=31)
 * [07 Formal proofs · 32](books/Operators.pdf#page=32)
 * [08 Independent families and zero relations · 33](books/Operators.pdf#page=33)
 * [08 Examples and exercises · 34](books/Operators.pdf#page=34)
 * [08 Formal proofs · 35](books/Operators.pdf#page=35)
 * [09 Bases and the uniqueness of coordinates · 36](books/Operators.pdf#page=36)
 * [09 Examples and exercises · 37](books/Operators.pdf#page=37)
 * [09 Formal proofs · 38](books/Operators.pdf#page=38)
 * [10 Exchange and basis extension · 39](books/Operators.pdf#page=39)
 * [10 Examples and exercises · 40](books/Operators.pdf#page=40)
 * [10 Formal proofs · 41](books/Operators.pdf#page=41)
 * [11 Dimension and the exchange bound · 42](books/Operators.pdf#page=42)
 * [11 Examples and exercises · 43](books/Operators.pdf#page=43)
 * [11 Formal proofs · 44](books/Operators.pdf#page=44)
 * [12 Counting dimensions in a sum · 45](books/Operators.pdf#page=45)
 * [12 Examples and exercises · 46](books/Operators.pdf#page=46)
 * [12 Formal proofs · 47](books/Operators.pdf#page=47)
 * [Chapter 2 Revision paper · 48](books/Operators.pdf#page=48)

In Example 07.3 on page 31, the generators are $`(1,1)` and $`(0,1)`.
Only the first generator can change the first coordinate. After choosing its
coefficient, the second coefficient must supply whatever height is missing.
This also gives uniqueness. For $`(4,7)` the coefficients are four and three.
-/

theorem inBasis (x y a b : Rat) :
    (a, a + b) = (x, y) ↔ a = x ∧ b = y - x := by
  simp only [Prod.mk.injEq]
  grind

/-!
## 3. Linear transformations

[Read pages 49–86](books/Operators.pdf#page=49)

 * [13 Linear maps from prescribed values · 50](books/Operators.pdf#page=50)
 * [13 Examples and exercises · 51](books/Operators.pdf#page=51)
 * [13 Formal proofs · 52](books/Operators.pdf#page=52)
 * [14 Algebra of linear maps · 53](books/Operators.pdf#page=53)
 * [14 Examples and exercises · 54](books/Operators.pdf#page=54)
 * [14 Formal proofs · 55](books/Operators.pdf#page=55)
 * [15 Kernels, ranges and solution sets · 56](books/Operators.pdf#page=56)
 * [15 Examples and exercises · 57](books/Operators.pdf#page=57)
 * [15 Formal proofs · 58](books/Operators.pdf#page=58)
 * [16 Rank and nullity · 59](books/Operators.pdf#page=59)
 * [16 Examples and exercises · 60](books/Operators.pdf#page=60)
 * [16 Formal proofs · 61](books/Operators.pdf#page=61)
 * [17 Matrix entries and composition · 62](books/Operators.pdf#page=62)
 * [17 Examples and exercises · 63](books/Operators.pdf#page=63)
 * [17 Formal proofs · 64](books/Operators.pdf#page=64)
 * [18 Column spaces, row spaces and rank · 65](books/Operators.pdf#page=65)
 * [18 Examples and exercises · 66](books/Operators.pdf#page=66)
 * [18 Formal proofs · 67](books/Operators.pdf#page=67)
 * [19 When a linear map can be reversed · 68](books/Operators.pdf#page=68)
 * [19 Examples and exercises · 69](books/Operators.pdf#page=69)
 * [19 Formal proofs · 70](books/Operators.pdf#page=70)
 * [20 Coordinates and conjugation · 71](books/Operators.pdf#page=71)
 * [20 Examples and exercises · 72](books/Operators.pdf#page=72)
 * [20 Formal proofs · 73](books/Operators.pdf#page=73)
 * [21 Products and paired measurements · 74](books/Operators.pdf#page=74)
 * [21 Examples and exercises · 75](books/Operators.pdf#page=75)
 * [21 Formal proofs · 76](books/Operators.pdf#page=76)
 * [22 Quotients and induced maps · 77](books/Operators.pdf#page=77)
 * [22 Examples and exercises · 78](books/Operators.pdf#page=78)
 * [22 Formal proofs · 79](books/Operators.pdf#page=79)
 * [23 Functionals and dual coordinates · 80](books/Operators.pdf#page=80)
 * [23 Examples and exercises · 81](books/Operators.pdf#page=81)
 * [23 Formal proofs · 82](books/Operators.pdf#page=82)
 * [24 Dual maps and annihilators · 83](books/Operators.pdf#page=83)
 * [24 Examples and exercises · 84](books/Operators.pdf#page=84)
 * [24 Formal proofs · 85](books/Operators.pdf#page=85)
 * [Chapter 3 Revision paper · 86](books/Operators.pdf#page=86)

The functional on page 51 takes the values four and negative one on the standard
basis. Example 13.3 asks for its value at $`(2,-3)`. We record precisely the two
rules used by the calculation. First split the vector into its coordinate
directions. Then move both scalars outside the functional.
-/

theorem recoverValue (T : Plane → Rat)
    (add : ∀ u v : Plane, T (u.1 + v.1, u.2 + v.2) = T u + T v)
    (scale : ∀ (c : Rat) (v : Plane), T (c * v.1, c * v.2) = c * T v)
    (e : T (1, 0) = 4) (f : T (0, 1) = -1) :
    T (2, -3) = 11 := by
  have split : ((2, -3) : Plane) = (2 * 1 + -3 * 0, 2 * 0 + -3 * 1) := by
    simp only [Prod.mk.injEq]
    grind
  rw [split, add (2 * 1, 2 * 0) (-3 * 0, -3 * 1), scale 2 (1, 0), scale (-3) (0, 1), e, f]
  grind

/-!
## 4. Polynomials

[Read pages 87–100](books/Operators.pdf#page=87)

 * [25 Degree and evaluation · 88](books/Operators.pdf#page=88)
 * [25 Examples and exercises · 89](books/Operators.pdf#page=89)
 * [25 Formal proofs · 90](books/Operators.pdf#page=90)
 * [26 Division with remainder · 91](books/Operators.pdf#page=91)
 * [26 Examples and exercises · 92](books/Operators.pdf#page=92)
 * [26 Formal proofs · 93](books/Operators.pdf#page=93)
 * [27 Roots and multiplicities · 94](books/Operators.pdf#page=94)
 * [27 Examples and exercises · 95](books/Operators.pdf#page=95)
 * [27 Formal proofs · 96](books/Operators.pdf#page=96)
 * [28 Factorization over the complex numbers · 97](books/Operators.pdf#page=97)
 * [28 Examples and exercises · 98](books/Operators.pdf#page=98)
 * [28 Formal proofs · 99](books/Operators.pdf#page=99)
 * [Chapter 4 Revision paper · 100](books/Operators.pdf#page=100)

Exercise 25.4 on page 89 bounds the degree of a sum. Describe a polynomial by
a function returning each coefficient and a cutoff above which all coefficients
are zero. Beyond the larger cutoff both terms vanish. The top coefficients
may cancel as in Example 25.3, so we obtain an upper bound.
-/

def degreeBound (p : Nat → Rat) (n : Nat) : Prop := ∀ i, n < i → p i = 0

theorem sumBound (p q : Nat → Rat) (m n : Nat)
    (hp : degreeBound p m) (hq : degreeBound q n) :
    degreeBound (fun i => p i + q i) (max m n) := by
  intro i hi
  change p i + q i = 0
  rw [hp i (by omega), hq i (by omega)]
  grind

/-!
## 5. Eigenvalues and invariant subspaces

[Read pages 101–132](books/Operators.pdf#page=101)

 * [29 Invariant directions and eigenvectors · 102](books/Operators.pdf#page=102)
 * [29 Examples and exercises · 103](books/Operators.pdf#page=103)
 * [29 Formal proofs · 104](books/Operators.pdf#page=104)
 * [30 Polynomials evaluated at operators · 105](books/Operators.pdf#page=105)
 * [30 Examples and exercises · 106](books/Operators.pdf#page=106)
 * [30 Formal proofs · 107](books/Operators.pdf#page=107)
 * [31 Why complex eigenvalues exist · 108](books/Operators.pdf#page=108)
 * [31 Examples and exercises · 109](books/Operators.pdf#page=109)
 * [31 Formal proofs · 110](books/Operators.pdf#page=110)
 * [32 The minimal polynomial · 111](books/Operators.pdf#page=111)
 * [32 Examples and exercises · 112](books/Operators.pdf#page=112)
 * [32 Formal proofs · 113](books/Operators.pdf#page=113)
 * [33 Upper triangular matrices and flags · 114](books/Operators.pdf#page=114)
 * [33 Examples and exercises · 115](books/Operators.pdf#page=115)
 * [33 Formal proofs · 116](books/Operators.pdf#page=116)
 * [34 Constructing a triangular basis · 117](books/Operators.pdf#page=117)
 * [34 Examples and exercises · 118](books/Operators.pdf#page=118)
 * [34 Formal proofs · 119](books/Operators.pdf#page=119)
 * [35 Diagonalization and eigenbases · 120](books/Operators.pdf#page=120)
 * [35 Examples and exercises · 121](books/Operators.pdf#page=121)
 * [35 Formal proofs · 122](books/Operators.pdf#page=122)
 * [36 Locating eigenvalues by row sums · 123](books/Operators.pdf#page=123)
 * [36 Examples and exercises · 124](books/Operators.pdf#page=124)
 * [36 Formal proofs · 125](books/Operators.pdf#page=125)
 * [37 Commutation and invariant subspaces · 126](books/Operators.pdf#page=126)
 * [37 Examples and exercises · 127](books/Operators.pdf#page=127)
 * [37 Formal proofs · 128](books/Operators.pdf#page=128)
 * [38 Finding a common eigenvector · 129](books/Operators.pdf#page=129)
 * [38 Examples and exercises · 130](books/Operators.pdf#page=130)
 * [38 Formal proofs · 131](books/Operators.pdf#page=131)
 * [Chapter 5 Revision paper · 132](books/Operators.pdf#page=132)

The shear from Example 29.3 on page 103 leaves the vertical coordinate alone.
A fixed vector therefore has just one equation left to satisfy. Subtraction
removes the original horizontal coordinate and forces the height to vanish.
The resulting line includes the zero vector, which belongs to the eigenspace
even though it is excluded from the definition of an eigenvector.
-/

def shear (c : Rat) (v : Plane) : Plane := (v.1 + c * v.2, v.2)

theorem fixedShear (x y : Rat) : shear 3 (x, y) = (x, y) ↔ y = 0 := by
  simp only [shear, Prod.mk.injEq]
  grind

/-!
## 6. Inner products and approximation

[Read pages 133–152](books/Operators.pdf#page=133)

 * [39 Inner products and perpendicular vectors · 134](books/Operators.pdf#page=134)
 * [39 Examples and exercises · 135](books/Operators.pdf#page=135)
 * [39 Formal proofs · 136](books/Operators.pdf#page=136)
 * [40 Cauchy–Schwarz and the triangle inequality · 137](books/Operators.pdf#page=137)
 * [40 Examples and exercises · 138](books/Operators.pdf#page=138)
 * [40 Formal proofs · 139](books/Operators.pdf#page=139)
 * [41 Orthonormal lists and Gram–Schmidt · 140](books/Operators.pdf#page=140)
 * [41 Examples and exercises · 141](books/Operators.pdf#page=141)
 * [41 Formal proofs · 142](books/Operators.pdf#page=142)
 * [42 Coordinates and linear functionals · 143](books/Operators.pdf#page=143)
 * [42 Examples and exercises · 144](books/Operators.pdf#page=144)
 * [42 Formal proofs · 145](books/Operators.pdf#page=145)
 * [43 Orthogonal complements and projections · 146](books/Operators.pdf#page=146)
 * [43 Examples and exercises · 147](books/Operators.pdf#page=147)
 * [43 Formal proofs · 148](books/Operators.pdf#page=148)
 * [44 Nearest points and least squares · 149](books/Operators.pdf#page=149)
 * [44 Examples and exercises · 150](books/Operators.pdf#page=150)
 * [44 Formal proofs · 151](books/Operators.pdf#page=151)
 * [Chapter 6 Revision paper · 152](books/Operators.pdf#page=152)

Exercises 39.4 and 39.5 on page 135 start with the same two diagonals. Add their
squared lengths and the mixed terms cancel. Subtract their squared lengths and
only the mixed terms survive. These two operations give the parallelogram law
and a way to reconstruct a dot product from length measurements.
-/

def squareLength (v : Plane) : Rat := v.1^2 + v.2^2

theorem diagonals (x y u v : Rat) :
    squareLength (x+u, y+v) + squareLength (x-u, y-v) =
      2 * (squareLength (x, y) + squareLength (u, v)) ∧
    squareLength (x+u, y+v) - squareLength (x-u, y-v) = 4 * (x*u + y*v) := by
  simp only [squareLength]
  constructor <;> grind

/-!
## 7. Operators and orthogonality

[Read pages 153–190](books/Operators.pdf#page=153)

 * [45 Adjoints as transported measurements · 154](books/Operators.pdf#page=154)
 * [45 Examples and exercises · 155](books/Operators.pdf#page=155)
 * [45 Formal proofs · 156](books/Operators.pdf#page=156)
 * [46 Self-adjoint and normal operators · 157](books/Operators.pdf#page=157)
 * [46 Examples and exercises · 158](books/Operators.pdf#page=158)
 * [46 Formal proofs · 159](books/Operators.pdf#page=159)
 * [47 The real spectral theorem · 160](books/Operators.pdf#page=160)
 * [47 Examples and exercises · 161](books/Operators.pdf#page=161)
 * [47 Formal proofs · 162](books/Operators.pdf#page=162)
 * [48 Complex spectral decompositions · 163](books/Operators.pdf#page=163)
 * [48 Examples and exercises · 164](books/Operators.pdf#page=164)
 * [48 Formal proofs · 165](books/Operators.pdf#page=165)
 * [49 Positive operators and squared lengths · 166](books/Operators.pdf#page=166)
 * [49 Examples and exercises · 167](books/Operators.pdf#page=167)
 * [49 Formal proofs · 168](books/Operators.pdf#page=168)
 * [50 Square roots of positive operators · 169](books/Operators.pdf#page=169)
 * [50 Examples and exercises · 170](books/Operators.pdf#page=170)
 * [50 Formal proofs · 171](books/Operators.pdf#page=171)
 * [51 Isometries and unitary maps · 172](books/Operators.pdf#page=172)
 * [51 Examples and exercises · 173](books/Operators.pdf#page=173)
 * [51 Formal proofs · 174](books/Operators.pdf#page=174)
 * [52 QR and Cholesky factorizations · 175](books/Operators.pdf#page=175)
 * [52 Examples and exercises · 176](books/Operators.pdf#page=176)
 * [52 Formal proofs · 177](books/Operators.pdf#page=177)
 * [53 Singular directions and their lengths · 178](books/Operators.pdf#page=178)
 * [53 Examples and exercises · 179](books/Operators.pdf#page=179)
 * [53 Formal proofs · 180](books/Operators.pdf#page=180)
 * [54 Singular value decomposition · 181](books/Operators.pdf#page=181)
 * [54 Examples and exercises · 182](books/Operators.pdf#page=182)
 * [54 Formal proofs · 183](books/Operators.pdf#page=183)
 * [55 Operator norm and truncation · 184](books/Operators.pdf#page=184)
 * [55 Examples and exercises · 185](books/Operators.pdf#page=185)
 * [55 Formal proofs · 186](books/Operators.pdf#page=186)
 * [56 Polar factors and volume change · 187](books/Operators.pdf#page=187)
 * [56 Examples and exercises · 188](books/Operators.pdf#page=188)
 * [56 Formal proofs · 189](books/Operators.pdf#page=189)
 * [Chapter 7 Revision paper · 190](books/Operators.pdf#page=190)

Example 45.3 on page 155 changes the test vector so that it can measure the
original input. Apply a shear with coefficient $`c`, and group the output
measurement by the two input coordinates. Their coefficients are exactly
the components of the transformed test vector. Put $`c=2` for the given shear.
-/

def measure (test v : Plane) : Rat := test.1 * v.1 + test.2 * v.2

theorem adjointShear (c u v : Rat) (x : Plane) :
    measure (u, v) (shear c x) = measure (u, c*u + v) x := by
  simp only [measure, shear]
  grind

/-!
## 8. Generalized eigenvectors and trace

[Read pages 191–216](books/Operators.pdf#page=191)

 * [57 Kernels that stop growing · 192](books/Operators.pdf#page=192)
 * [57 Examples and exercises · 193](books/Operators.pdf#page=193)
 * [57 Formal proofs · 194](books/Operators.pdf#page=194)
 * [58 Nilpotence and finite inverses · 195](books/Operators.pdf#page=195)
 * [58 Examples and exercises · 196](books/Operators.pdf#page=196)
 * [58 Formal proofs · 197](books/Operators.pdf#page=197)
 * [59 Generalized eigenspace decomposition · 198](books/Operators.pdf#page=198)
 * [59 Examples and exercises · 199](books/Operators.pdf#page=199)
 * [59 Formal proofs · 200](books/Operators.pdf#page=200)
 * [60 Counting eigenvalue multiplicities · 201](books/Operators.pdf#page=201)
 * [60 Examples and exercises · 202](books/Operators.pdf#page=202)
 * [60 Formal proofs · 203](books/Operators.pdf#page=203)
 * [61 Square roots of triangular blocks · 204](books/Operators.pdf#page=204)
 * [61 Examples and exercises · 205](books/Operators.pdf#page=205)
 * [61 Formal proofs · 206](books/Operators.pdf#page=206)
 * [62 Jordan chains and repeated shears · 207](books/Operators.pdf#page=207)
 * [62 Examples and exercises · 208](books/Operators.pdf#page=208)
 * [62 Formal proofs · 209](books/Operators.pdf#page=209)
 * [63 Trace and cyclic products · 210](books/Operators.pdf#page=210)
 * [63 Examples and exercises · 211](books/Operators.pdf#page=211)
 * [63 Formal proofs · 212](books/Operators.pdf#page=212)
 * [64 Trace as an operator invariant · 213](books/Operators.pdf#page=213)
 * [64 Examples and exercises · 214](books/Operators.pdf#page=214)
 * [64 Formal proofs · 215](books/Operators.pdf#page=215)
 * [Chapter 8 Revision paper · 216](books/Operators.pdf#page=216)

Exercise 57.5 on page 193 asks why an operator preserves every kernel layer when
it commutes with the shifted map. Let $`D` denote that shifted map and $`z` the
zero vector. Slide the second operator past one copy of $`D` at a time.
The last step uses only the fact that the second operator fixes zero.
-/

def repeatMap {V : Type} (D : V → V) (x : V) : Nat → V
  | 0 => x
  | n+1 => D (repeatMap D x n)

theorem stableLayer {V : Type} (D S : V → V) (z x : V) (k : Nat)
    (commute : ∀ v, D (S v) = S (D v)) (hz : S z = z)
    (hx : repeatMap D x k = z) : repeatMap D (S x) k = z := by
  have transport (n : Nat) : repeatMap D (S x) n = S (repeatMap D x n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [repeatMap, ih, commute, repeatMap]
  rw [transport, hx, hz]

/-!
## 9. Multilinear algebra and determinants

[Read pages 217–242](books/Operators.pdf#page=217)

 * [65 Bilinear forms and symmetry · 218](books/Operators.pdf#page=218)
 * [65 Examples and exercises · 219](books/Operators.pdf#page=219)
 * [65 Formal proofs · 220](books/Operators.pdf#page=220)
 * [66 Quadratic forms and polarization · 221](books/Operators.pdf#page=221)
 * [66 Examples and exercises · 222](books/Operators.pdf#page=222)
 * [66 Formal proofs · 223](books/Operators.pdf#page=223)
 * [67 Alternating forms detect dependence · 224](books/Operators.pdf#page=224)
 * [67 Examples and exercises · 225](books/Operators.pdf#page=225)
 * [67 Formal proofs · 226](books/Operators.pdf#page=226)
 * [68 Permutation signs and orientation · 227](books/Operators.pdf#page=227)
 * [68 Examples and exercises · 228](books/Operators.pdf#page=228)
 * [68 Formal proofs · 229](books/Operators.pdf#page=229)
 * [69 Determinants and row operations · 230](books/Operators.pdf#page=230)
 * [69 Examples and exercises · 231](books/Operators.pdf#page=231)
 * [69 Formal proofs · 232](books/Operators.pdf#page=232)
 * [70 Invertibility and spectral products · 233](books/Operators.pdf#page=233)
 * [70 Examples and exercises · 234](books/Operators.pdf#page=234)
 * [70 Formal proofs · 235](books/Operators.pdf#page=235)
 * [71 The universal property of tensors · 236](books/Operators.pdf#page=236)
 * [71 Examples and exercises · 237](books/Operators.pdf#page=237)
 * [71 Formal proofs · 238](books/Operators.pdf#page=238)
 * [72 Tensor bases and geometry · 239](books/Operators.pdf#page=239)
 * [72 Examples and exercises · 240](books/Operators.pdf#page=240)
 * [72 Formal proofs · 241](books/Operators.pdf#page=241)
 * [Chapter 9 Revision paper · 242](books/Operators.pdf#page=242)

Exercise 65.4 on page 219 starts from a bilinear form that vanishes on the
diagonal. Evaluate it at the sum of two vectors in both slots. Additivity
produces four terms. The diagonal terms vanish separately, leaving two
mixed terms whose sum is zero. This argument needs only additivity in
each slot, so we can use an arbitrary addition operation for the vectors.
-/

theorem skewOfAlternating {V : Type} (add : V → V → V) (B : V → V → Rat)
    (left : ∀ u v w, B (add u v) w = B u w + B v w)
    (right : ∀ u v w, B u (add v w) = B u v + B u w)
    (diagonal : ∀ u, B u u = 0) (x y : V) : B x y = -B y x := by
  have h := diagonal (add x y)
  rw [left, right, right, diagonal x, diagonal y] at h
  grind

/-!
## Further reading and reference

 * [Subject index 1 · 243](books/Operators.pdf#page=243)
 * [Subject index 2 · 244](books/Operators.pdf#page=244)
 * [Subject index 3 · 245](books/Operators.pdf#page=245)
 * [Reading alongside Axler · 246](books/Operators.pdf#page=246)
 * [Verification record · 247](books/Operators.pdf#page=247)
-/

end MathBooks.Operators
