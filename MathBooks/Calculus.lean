import Std

namespace MathBooks.Calculus

/-!
# Calculus II

These proofs use exact rational coordinates. In chapters on differentiation and integration,
we isolate the algebraic step and identify which analytic fact the chapter supplies.

Year 1 · Semester 2 · 216 pages · [Open book](books/Calculus.pdf#page=1)

 * [How to use this book · 2](books/Calculus.pdf#page=2)
 * [Contents · 3](books/Calculus.pdf#page=3)
 * [Reading Lean and Mathlib · 4](books/Calculus.pdf#page=4)
-/

/-!
## 1. Vector spaces and projection

[Read pages 5–19](books/Calculus.pdf#page=5) · [Practice](MathBooks/CalculusPractice/?chapter=1)

 * [1.01 A scalar cannot erase a nonzero vector · 6](books/Calculus.pdf#page=6)
 * [1.02 Matching two function values · 7](books/Calculus.pdf#page=7)
 * [1.03 Odd functions · 8](books/Calculus.pdf#page=8)
 * [1.04 The line through a vector · 9](books/Calculus.pdf#page=9)
 * [1.05 A test for independence using two inputs · 10](books/Calculus.pdf#page=10)
 * [1.06 The dimension bound · 11](books/Calculus.pdf#page=11)
 * [1.07 Reconstruction from coordinates · 12](books/Calculus.pdf#page=12)
 * [1.08 A union of two planes · 13](books/Calculus.pdf#page=13)
 * [1.09 Pythagoras in an inner product space · 14](books/Calculus.pdf#page=14)
 * [1.10 Parseval's identity · 15](books/Calculus.pdf#page=15)
 * [1.11 The parallelogram law · 16](books/Calculus.pdf#page=16)
 * [1.12 One step of Gram-Schmidt · 17](books/Calculus.pdf#page=17)
 * [1.13 Best approximation on a line · 18](books/Calculus.pdf#page=18)
 * [1.14 The nearest point on the diagonal · 19](books/Calculus.pdf#page=19)

Example 1.05 asks how to distinguish the functions $`1+t` and $`1-t`. A linear relation
must vanish at every input. Evaluate it at the two roots, in turn. At each root the
other function has value two, so each coefficient is forced to vanish.
-/

theorem independentAffinePair (a b : Rat)
    (relation : ∀ t : Rat, a * (1 + t) + b * (1 - t) = 0) : a = 0 ∧ b = 0 := by
  have right := relation 1
  have left := relation (-1)
  grind

/-!
## 2. Linear maps and matrices

[Read pages 20–34](books/Calculus.pdf#page=20) · [Practice](MathBooks/CalculusPractice/?chapter=2)

 * [2.01 A two-term linear combination · 21](books/Calculus.pdf#page=21)
 * [2.02 Equal images and the kernel · 22](books/Calculus.pdf#page=22)
 * [2.03 Rank and nullity · 23](books/Calculus.pdf#page=23)
 * [2.04 A missing dimension · 24](books/Calculus.pdf#page=24)
 * [2.05 Squaring the coordinates · 25](books/Calculus.pdf#page=25)
 * [2.06 A fixed second coordinate · 26](books/Calculus.pdf#page=26)
 * [2.07 A left inverse forces injectivity · 27](books/Calculus.pdf#page=27)
 * [2.08 Injective endomorphisms are onto · 28](books/Calculus.pdf#page=28)
 * [2.09 A coordinate disappears · 29](books/Calculus.pdf#page=29)
 * [2.10 Undoing cumulative sums · 30](books/Calculus.pdf#page=30)
 * [2.11 Iterating a map given on two vectors · 31](books/Calculus.pdf#page=31)
 * [2.12 Multiplication composes actions · 32](books/Calculus.pdf#page=32)
 * [2.13 All solutions from one solution · 33](books/Calculus.pdf#page=33)
 * [2.14 A system with one free parameter · 34](books/Calculus.pdf#page=34)

In Theorem 2.07, think of $`S` as a decoder for $`T`. If two inputs produce
the same output, decoding that output must return both inputs. This proof works for
any two types. The only property that matters is recovery on the image of $`T`.
-/

theorem recoverInputs {V W : Type} (T : V → W) (S : W → V)
    (recover : ∀ v, S (T v) = v) (x y : V) (equal : T x = T y) : x = y := by
  calc
    x = S (T x) := (recover x).symm
    _ = S (T y) := congrArg S equal
    _ = y := recover y

/-!
## 3. Determinants and systems

[Read pages 35–50](books/Calculus.pdf#page=35) · [Practice](MathBooks/CalculusPractice/?chapter=3)

 * [3.01 A repeated row kills the determinant · 36](books/Calculus.pdf#page=36)
 * [3.02 Row replacement · 37](books/Calculus.pdf#page=37)
 * [3.03 A three-point Vandermonde determinant · 38](books/Calculus.pdf#page=38)
 * [3.04 The product law · 39](books/Calculus.pdf#page=39)
 * [3.05 The reciprocal determinant · 40](books/Calculus.pdf#page=40)
 * [3.06 Upper block triangular matrices · 41](books/Calculus.pdf#page=41)
 * [3.07 Does the determinant distribute over sums? · 42](books/Calculus.pdf#page=42)
 * [3.08 Squaring a sum · 43](books/Calculus.pdf#page=43)
 * [3.09 A noncommuting pair · 44](books/Calculus.pdf#page=44)
 * [3.10 Omitting mixed terms · 45](books/Calculus.pdf#page=45)
 * [3.11 Three diagonal blocks · 46](books/Calculus.pdf#page=46)
 * [3.12 Transposition preserves the determinant · 47](books/Calculus.pdf#page=47)
 * [3.13 The adjugate identity · 48](books/Calculus.pdf#page=48)
 * [3.14 The numerator vector · 49](books/Calculus.pdf#page=49)
 * [3.15 Cramer's rule with uniqueness · 50](books/Calculus.pdf#page=50)

Theorem 3.02 lets us shear the second row by a multiple of the first.
For a two by two matrix, both products in the determinant acquire the term
$`kab`. The opposite signs cancel it, even when the original rows are dependent.
-/

def det₂ (a b c d : Rat) : Rat := a * d - b * c

theorem shearPreservesArea (a b c d k : Rat) :
    det₂ a b (c + k * a) (d + k * b) = det₂ a b c d := by
  unfold det₂
  grind

/-!
## 4. Eigenvectors and similarity

[Read pages 51–65](books/Calculus.pdf#page=51) · [Practice](MathBooks/CalculusPractice/?chapter=4)

 * [4.01 A nonzero direction determines its eigenvalue · 52](books/Calculus.pdf#page=52)
 * [4.02 A coordinate swap · 53](books/Calculus.pdf#page=53)
 * [4.03 Distinct eigenvalues give independence · 54](books/Calculus.pdf#page=54)
 * [4.04 Rescaling the operator · 55](books/Calculus.pdf#page=55)
 * [4.05 A shared eigenvector · 56](books/Calculus.pdf#page=56)
 * [4.06 Powers preserve an eigenvector · 57](books/Calculus.pdf#page=57)
 * [4.07 Recovering a signed square root · 58](books/Calculus.pdf#page=58)
 * [4.08 The eigenvalue test · 59](books/Calculus.pdf#page=59)
 * [4.09 Degree and leading coefficient · 60](books/Calculus.pdf#page=60)
 * [4.10 Trace and determinant in dimension two · 61](books/Calculus.pdf#page=61)
 * [4.11 The next coefficient · 62](books/Calculus.pdf#page=62)
 * [4.12 Cyclic invariance of trace · 63](books/Calculus.pdf#page=63)
 * [4.13 Similarity preserves the characteristic polynomial · 64](books/Calculus.pdf#page=64)
 * [4.14 The polynomial of a diagonalizable matrix · 65](books/Calculus.pdf#page=65)

Example 4.02 swaps the two coordinates. Doing this twice recovers the original point.
If the first coordinate vanished, the eigenvector equations would force the second
to vanish too. Thus $`(\lambda-1)(\lambda+1)x=0` leaves exactly the two diagonals.
-/

theorem swapDirections (x y a : Rat) (nonzero : x ≠ 0 ∨ y ≠ 0)
    (first : y = a * x) (second : x = a * y) :
    (a = 1 ∧ y = x) ∨ (a = -1 ∧ y = -x) := by
  have hx : x ≠ 0 := by grind
  have factor : (a - 1) * (a + 1) * x = 0 := by grind
  grind

/-!
## 5. Symmetry and quadratic forms

[Read pages 66–78](books/Calculus.pdf#page=66) · [Practice](MathBooks/CalculusPractice/?chapter=5)

 * [5.01 Reading an eigenvalue from one vector · 67](books/Calculus.pdf#page=67)
 * [5.02 A scalar multiple of the identity · 68](books/Calculus.pdf#page=68)
 * [5.03 Real combinations of Hermitian maps · 69](books/Calculus.pdf#page=69)
 * [5.04 Why the order matters · 70](books/Calculus.pdf#page=70)
 * [5.05 Reality of the quadratic value · 71](books/Calculus.pdf#page=71)
 * [5.06 Real spectrum of a Hermitian map · 72](books/Calculus.pdf#page=72)
 * [5.07 Orthogonality for distinct eigenvalues · 73](books/Calculus.pdf#page=73)
 * [5.08 Diagonalization in an orthonormal basis · 74](books/Calculus.pdf#page=74)
 * [5.09 A rotation specified by two coefficients · 75](books/Calculus.pdf#page=75)
 * [5.10 Removing a mixed term · 76](books/Calculus.pdf#page=76)
 * [5.11 Sharp bounds on a circle · 77](books/Calculus.pdf#page=77)
 * [5.12 Real eigenvalues of an isometry · 78](books/Calculus.pdf#page=78)

The two directions just found give the principal axes in Example 5.10.
Work with the unnormalized coordinates $`x+y` and $`x-y`. Squaring these doubles
the scale, so the identity below has a factor of two on the left. The weights on
the right tell us which axis gives the larger value at a fixed distance.
-/

theorem diagonalizeForm (x y : Rat) :
    2 * (3 * x^2 + 4 * x * y + 3 * y^2) = 5 * (x + y)^2 + (x - y)^2 := by
  grind

/-!
## 6. Linear differential equations

[Read pages 79–91](books/Calculus.pdf#page=79) · [Practice](MathBooks/CalculusPractice/?chapter=6)

 * [6.01 A building block for constant coefficients · 80](books/Calculus.pdf#page=80)
 * [6.02 The integrating factor identity · 81](books/Calculus.pdf#page=81)
 * [6.03 An invariant on the whole line · 82](books/Calculus.pdf#page=82)
 * [6.04 Classifying proportional growth · 83](books/Calculus.pdf#page=83)
 * [6.05 Doubling twice · 84](books/Calculus.pdf#page=84)
 * [6.06 Subtracting two forced solutions · 85](books/Calculus.pdf#page=85)
 * [6.07 A forced initial value problem · 86](books/Calculus.pdf#page=86)
 * [6.08 A resonant forcing term · 87](books/Calculus.pdf#page=87)
 * [6.09 The characteristic equation · 88](books/Calculus.pdf#page=88)
 * [6.10 Independence of two modes · 89](books/Calculus.pdf#page=89)
 * [6.11 A product substitution · 90](books/Calculus.pdf#page=90)
 * [6.12 A Legendre polynomial of degree two · 91](books/Calculus.pdf#page=91)

In Theorem 6.02, write $`m` for the integrating factor. The chain rule gives
$`m'=-am`. Apply the product rule to $`ym` and substitute the two differential
equations at one instant. Lean checks the cancellation of the homogeneous term.
-/

theorem integratingFactor (y m dy dm a b : Rat) (ode : dy = a * y + b)
    (factor : dm = -a * m) : dy * m + y * dm = b * m := by
  rw [ode, factor]
  grind

/-!
## 7. Linear systems and fixed points

[Read pages 92–104](books/Calculus.pdf#page=92) · [Practice](MathBooks/CalculusPractice/?chapter=7)

 * [7.01 Changing a time parameter · 93](books/Calculus.pdf#page=93)
 * [7.02 A constant matrix curve · 94](books/Calculus.pdf#page=94)
 * [7.03 The entrywise sum norm · 95](books/Calculus.pdf#page=95)
 * [7.04 Superposition of vector solutions · 96](books/Calculus.pdf#page=96)
 * [7.05 A shear as a solution curve · 97](books/Calculus.pdf#page=97)
 * [7.06 The Cayley–Hamilton identity · 98](books/Calculus.pdf#page=98)
 * [7.07 A flow generated by a square-zero map · 99](books/Calculus.pdf#page=99)
 * [7.08 Composition of square-zero flows · 100](books/Calculus.pdf#page=100)
 * [7.09 An exponential input · 101](books/Calculus.pdf#page=101)
 * [7.10 Geometric decay of successive steps · 102](books/Calculus.pdf#page=102)
 * [7.11 A contraction has at most one fixed point · 103](books/Calculus.pdf#page=103)
 * [7.12 Existence by successive approximation · 104](books/Calculus.pdf#page=104)

Exercise 7.08 becomes a shear when the square-zero operator sends
$`(x,y)` to $`(y,0)`. The second coordinate stays fixed, so the two horizontal
displacements add. Taking the second time to be the negative of the first gives
the inverse without any matrix division.
-/

def shear (t : Rat) (v : Rat × Rat) : Rat × Rat := (v.1 + t * v.2, v.2)

theorem shearFlow (s t : Rat) (v : Rat × Rat) :
    shear t (shear s v) = shear (s + t) v := by
  unfold shear
  apply Prod.ext
  · dsimp
    grind
  · rfl

theorem reverseShear (t : Rat) (v : Rat × Rat) : shear (-t) (shear t v) = v := by
  rw [shearFlow]
  apply Prod.ext
  · dsimp [shear]
    grind
  · rfl

/-!
## 8. Differentiation in several variables

[Read pages 105–117](books/Calculus.pdf#page=105) · [Practice](MathBooks/CalculusPractice/?chapter=8)

 * [8.01 Unions of open sets · 106](books/Calculus.pdf#page=106)
 * [8.02 Finite intersections · 107](books/Calculus.pdf#page=107)
 * [8.03 A continuous quartic field · 108](books/Calculus.pdf#page=108)
 * [8.04 A derivative along a line · 109](books/Calculus.pdf#page=109)
 * [8.05 The gradient of a quadratic field · 110](books/Calculus.pdf#page=110)
 * [8.06 A quadratic remainder · 111](books/Calculus.pdf#page=111)
 * [8.07 The total derivative of multiplication · 112](books/Calculus.pdf#page=112)
 * [8.08 From a total derivative to all directions · 113](books/Calculus.pdf#page=113)
 * [8.09 A curve of constant product · 114](books/Calculus.pdf#page=114)
 * [8.10 The tangent condition on a level set · 115](books/Calculus.pdf#page=115)
 * [8.11 Differentiability gives continuity · 116](books/Calculus.pdf#page=116)
 * [8.12 The chain rule for vector fields · 117](books/Calculus.pdf#page=117)

Lemma 8.06 separates the linear response $`yh+xk` from the error in multiplying
perturbed inputs. The error is exactly $`hk`. To control its size from either side,
use the two nonnegative squares $`(h-k)^2` and $`(h+k)^2`.
-/

theorem squareBound (r : Rat) : 0 ≤ r^2 := by
  rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with h | h
  · have := Rat.mul_nonneg h h
    grind
  · have hn : 0 ≤ -r := by grind
    have := Rat.mul_nonneg hn hn
    grind

theorem productRemainder (x y h k : Rat) :
    let error := (x + h) * (y + k) - x * y - (y * h + x * k)
    ( -(h^2 + k^2) ≤ 2 * error ∧ 2 * error ≤ h^2 + k^2) := by
  have minus := squareBound (h - k)
  have plus := squareBound (h + k)
  dsimp
  have lo : 2 * (h * k) + (h^2 + k^2) = (h + k)^2 := by grind
  have hi : h^2 + k^2 - 2 * (h * k) = (h - k)^2 := by grind
  have rest : (x + h) * (y + k) - x * y - (y * h + x * k) = h * k := by grind
  rw [rest]
  grind

/-!
## 9. Waves, constraints and extrema

[Read pages 118–130](books/Calculus.pdf#page=118) · [Practice](MathBooks/CalculusPractice/?chapter=9)

 * [9.01 A profile along an affine coordinate · 119](books/Calculus.pdf#page=119)
 * [9.02 Transport by a fixed velocity · 120](books/Calculus.pdf#page=120)
 * [9.03 A product as invariant · 121](books/Calculus.pdf#page=121)
 * [9.04 A traveling wave · 122](books/Calculus.pdf#page=122)
 * [9.05 A circle viewed locally as a graph · 123](books/Calculus.pdf#page=123)
 * [9.06 A saddle in every small square · 124](books/Calculus.pdf#page=124)
 * [9.07 The determinant in a quadratic test · 125](books/Calculus.pdf#page=125)
 * [9.08 An unconstrained minimum · 126](books/Calculus.pdf#page=126)
 * [9.09 A maximum without a lower bound · 127](books/Calculus.pdf#page=127)
 * [9.10 Distances on a tilted ellipse · 128](books/Calculus.pdf#page=128)
 * [9.11 Attainment on compact sets · 129](books/Calculus.pdf#page=129)
 * [9.12 Uniform control from compactness · 130](books/Calculus.pdf#page=130)

Theorem 9.02 models a profile moving at speed $`c`. Follow a point for time
$`h`, adding $`ch` to its position. The phase remains unchanged, so the same
value travels along this line even for a profile with sharp corners.
-/

theorem followProfile {α : Type} (g : Rat → α) (x t c h : Rat) :
    g ((x + c * h) - c * (t + h)) = g (x - c * t) := by
  apply congrArg g
  grind

/-!
## 10. Line integrals and potentials

[Read pages 131–143](books/Calculus.pdf#page=131) · [Practice](MathBooks/CalculusPractice/?chapter=10)

 * [10.01 Reversing a traversal · 132](books/Calculus.pdf#page=132)
 * [10.02 Work on two consecutive arcs · 133](books/Calculus.pdf#page=133)
 * [10.03 Three monomials of work · 134](books/Calculus.pdf#page=134)
 * [10.04 A segment in a conservative field · 135](books/Calculus.pdf#page=135)
 * [10.05 Work along a straight path · 136](books/Calculus.pdf#page=136)
 * [10.06 The same endpoints on a curved path · 137](books/Calculus.pdf#page=137)
 * [10.07 A constant force along a curve · 138](books/Calculus.pdf#page=138)
 * [10.08 The endpoint formula for exact differentials · 139](books/Calculus.pdf#page=139)
 * [10.09 Zero circulation of an exact differential · 140](books/Calculus.pdf#page=140)
 * [10.10 Circulation around a puncture · 141](books/Calculus.pdf#page=141)
 * [10.11 A radial potential · 142](books/Calculus.pdf#page=142)
 * [10.12 A mixed polynomial potential · 143](books/Calculus.pdf#page=143)

The endpoint formula in Theorem 10.08 turns the work on an arc into a potential
difference. Subdivide a path at as many points as desired. Each intermediate
potential appears with both signs. The induction below also handles a path with
no steps, whose work is zero.
-/

def pathWork {α : Type} (P : α → Rat) (start : α) : List α → Rat
  | [] => 0
  | b :: rest => (P b - P start) + pathWork P b rest

theorem endpointWork {α : Type} (P : α → Rat) (a : α) (points : List α) :
    pathWork P a points = P (points.getLastD a) - P a := by
  induction points generalizing a with
  | nil => simp [pathWork]; grind
  | cons b rest ih =>
    rw [pathWork, ih]
    have last : (b :: rest).getLastD a = rest.getLastD b := by cases rest <;> rfl
    rw [last]
    grind

/-!
## 11. Multiple integrals and area

[Read pages 144–156](books/Calculus.pdf#page=144) · [Practice](MathBooks/CalculusPractice/?chapter=11)

 * [11.01 A rectangle with constant density · 145](books/Calculus.pdf#page=145)
 * [11.02 Separation of variables · 146](books/Calculus.pdf#page=146)
 * [11.03 All monomial moments on a square · 147](books/Calculus.pdf#page=147)
 * [11.04 A symmetric polynomial on the square · 148](books/Calculus.pdf#page=148)
 * [11.05 A shifted sine · 149](books/Calculus.pdf#page=149)
 * [11.06 A moving upper boundary · 150](books/Calculus.pdf#page=150)
 * [11.07 A first moment of the triangle · 151](books/Calculus.pdf#page=151)
 * [11.08 Green's formula in two slicing orders · 152](books/Calculus.pdf#page=152)
 * [11.09 The polar area factor · 153](books/Calculus.pdf#page=153)
 * [11.10 Rescaling both coordinates · 154](books/Calculus.pdf#page=154)
 * [11.11 Disk area in polar coordinates · 155](books/Calculus.pdf#page=155)
 * [11.12 A nested solid · 156](books/Calculus.pdf#page=156)

In Lemma 11.09 the two polar derivative columns are $`(c,s)` and $`(-rs,rc)`.
The only trigonometric information needed for their signed area is the unit circle
equation. At radius zero the second column collapses, exactly as the formula predicts.
-/

theorem polarJacobian (r c s : Rat) (unit : c^2 + s^2 = 1) :
    det₂ c (-r * s) s (r * c) = r := by
  calc
    _ = r * (c^2 + s^2) := by unfold det₂; grind
    _ = r := by rw [unit]; simp

/-!
## 12. Surface area, flux and orientation

[Read pages 157–169](books/Calculus.pdf#page=157) · [Practice](MathBooks/CalculusPractice/?chapter=12)

 * [12.01 A normal from two tangent vectors · 158](books/Calculus.pdf#page=158)
 * [12.02 The Gram determinant for area · 159](books/Calculus.pdf#page=159)
 * [12.03 A parabolic patch · 160](books/Calculus.pdf#page=160)
 * [12.04 A cylinder along the first axis · 161](books/Calculus.pdf#page=161)
 * [12.05 Graph area and orientation · 162](books/Calculus.pdf#page=162)
 * [12.06 A sloping roof · 163](books/Calculus.pdf#page=163)
 * [12.07 Changing tangent coordinates · 164](books/Calculus.pdf#page=164)
 * [12.08 Flux through a triangle by projection · 165](books/Calculus.pdf#page=165)
 * [12.09 The triangle in oblique parameters · 166](books/Calculus.pdf#page=166)
 * [12.10 Stokes on a horizontal disk · 167](books/Calculus.pdf#page=167)
 * [12.11 Curl of a rigid rotation · 168](books/Calculus.pdf#page=168)
 * [12.12 Vertical flux in a box · 169](books/Calculus.pdf#page=169)

Theorem 12.02 gives two ways to compute squared area. On the left each minor is
a signed area seen from a coordinate axis. On the right the squared dot product
removes the contribution parallel to the first tangent. The polynomial identity
also covers a degenerate patch.
-/

theorem gramArea (a b c x y z : Rat) :
    (b*z - c*y)^2 + (c*x - a*z)^2 + (a*y - b*x)^2 =
      (a^2 + b^2 + c^2) * (x^2 + y^2 + z^2) - (a*x + b*y + c*z)^2 := by
  grind

/-!
## 13. Events and probability

[Read pages 170–184](books/Calculus.pdf#page=170) · [Practice](MathBooks/CalculusPractice/?chapter=13)

 * [13.01 Take the overlap out first · 171](books/Calculus.pdf#page=171)
 * [13.02 A probability model and its empty event · 172](books/Calculus.pdf#page=172)
 * [13.03 The mass of a difference · 173](books/Calculus.pdf#page=173)
 * [13.04 Inclusion and exclusion · 174](books/Calculus.pdf#page=174)
 * [13.05 Order of events and order of probabilities · 175](books/Calculus.pdf#page=175)
 * [13.06 Bracket a union · 176](books/Calculus.pdf#page=176)
 * [13.07 Six probabilities from three · 177](books/Calculus.pdf#page=177)
 * [13.08 A survey with a large overlap · 178](books/Calculus.pdf#page=178)
 * [13.09 The two orders of conditioning · 179](books/Calculus.pdf#page=179)
 * [13.10 Updating a prior · 180](books/Calculus.pdf#page=180)
 * [13.11 Independence survives complementation · 181](books/Calculus.pdf#page=181)
 * [13.12 A first success at a finite time · 182](books/Calculus.pdf#page=182)
 * [13.13 A countable experiment with two endings · 183](books/Calculus.pdf#page=183)
 * [13.14 Stopping on the third toss · 184](books/Calculus.pdf#page=184)

For Theorem 13.04, count one outcome at a time. An outcome present in both
events contributes twice to the two separate counts and once to their union.
Adding back the intersection balances the equation before any masses are assigned.
-/

def countIf (b : Bool) : Nat := if b then 1 else 0

theorem countOverlap (a b : Bool) :
    countIf (a || b) + countIf (a && b) = countIf a + countIf b := by
  cases a <;> cases b <;> decide

/-!
## 14. Distributions and variability

[Read pages 185–197](books/Calculus.pdf#page=185) · [Practice](MathBooks/CalculusPractice/?chapter=14)

 * [14.01 Which endpoint belongs to the interval? · 186](books/Calculus.pdf#page=186)
 * [14.02 Shape of a distribution function · 187](books/Calculus.pdf#page=187)
 * [14.03 An increasing change of scale · 188](books/Calculus.pdf#page=188)
 * [14.04 A uniform waiting time · 189](books/Calculus.pdf#page=189)
 * [14.05 A density that rises linearly · 190](books/Calculus.pdf#page=190)
 * [14.06 A fair die · 191](books/Calculus.pdf#page=191)
 * [14.07 Linearity of a finite weighted sum · 192](books/Calculus.pdf#page=192)
 * [14.08 A second formula for variance · 193](books/Calculus.pdf#page=193)
 * [14.09 Rescale the observations · 194](books/Calculus.pdf#page=194)
 * [14.10 The best constant predictor · 195](books/Calculus.pdf#page=195)
 * [14.11 Pay for a large deviation · 196](books/Calculus.pdf#page=196)
 * [14.12 Chebyshev for a countable law · 197](books/Calculus.pdf#page=197)

Take two equally likely observations in Theorem 14.10. Their mean $`m` satisfies
$`2m=x+y`. Changing the prediction to $`a` increases the sum of squared errors
by $`2(a-m)^2`. Equality therefore identifies the mean uniquely.
-/

def loss (x y a : Rat) : Rat := (x - a)^2 + (y - a)^2

theorem bestPrediction (x y a m : Rat) (mean : 2 * m = x + y) :
    loss x y m ≤ loss x y a ∧ (loss x y m = loss x y a ↔ a = m) := by
  have diff : loss x y a - loss x y m = 2 * (a - m)^2 := by
    unfold loss
    grind
  have nonneg := squareBound (a - m)
  have only : (a - m)^2 = 0 → a = m := by grind
  grind

/-!
## 15. Interpolation and quadrature

[Read pages 198–213](books/Calculus.pdf#page=198) · [Practice](MathBooks/CalculusPractice/?chapter=15)

 * [15.01 A line through two data points · 199](books/Calculus.pdf#page=199)
 * [15.02 Why the interpolating line is unique · 200](books/Calculus.pdf#page=200)
 * [15.03 Three samples force a quadratic · 201](books/Calculus.pdf#page=201)
 * [15.04 A quadratic hidden in four samples · 202](books/Calculus.pdf#page=202)
 * [15.05 Invisible changes at all nodes · 203](books/Calculus.pdf#page=203)
 * [15.06 Exact interpolation error for a square · 204](books/Calculus.pdf#page=204)
 * [15.07 A sharp bound between the nodes · 205](books/Calculus.pdf#page=205)
 * [15.08 Second differences detect curvature · 206](books/Calculus.pdf#page=206)
 * [15.09 All differences of an exponential · 207](books/Calculus.pdf#page=207)
 * [15.10 The best monic quadratic on a symmetric interval · 208](books/Calculus.pdf#page=208)
 * [15.11 Integrating a general cubic · 209](books/Calculus.pdf#page=209)
 * [15.12 Trapezoid error for a parabola · 210](books/Calculus.pdf#page=210)
 * [15.13 Simpson integrates every cubic exactly · 211](books/Calculus.pdf#page=211)
 * [15.14 One degree beyond exactness · 212](books/Calculus.pdf#page=212)
 * [15.15 A two-node rule with cubic exactness · 213](books/Calculus.pdf#page=213)

Lemma 15.08 subtracts two consecutive increments of a quadratic. A constant
contributes nothing to either increment. A linear term contributes the same
amount to both. The remaining quantity measures curvature independently of
the starting point, with a square dependence on the step size.
-/

def quadratic (a b c t : Rat) : Rat := a * t^2 + b * t + c

theorem secondDifference (a b c x h : Rat) :
    quadratic a b c (x + 2*h) - 2 * quadratic a b c (x + h) + quadratic a b c x =
      2 * a * h^2 := by
  unfold quadratic
  grind

/-!
## Further reading and reference

 * [Apostol exercises, chapters 1 to 8 · 214](books/Calculus.pdf#page=214)
 * [Apostol exercises, chapters 9 to 15 · 215](books/Calculus.pdf#page=215)
 * [What was verified · 216](books/Calculus.pdf#page=216)
-/

end MathBooks.Calculus
