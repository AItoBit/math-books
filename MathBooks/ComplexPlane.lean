import Std
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option doc.verso.suggestions false

namespace MathBooks.ComplexPlane

/-!
# The Complex Plane

[Open book](books/ComplexPlane.pdf#page=1) · [Reading routes](books/ComplexPlane.pdf#page=2)

Why can we integrate `2z` around any polygon and get zero on returning
home, while `1/z` has a nonzero integral around the unit circle? We start with pairs of rational
numbers and end with integrals on the full complex plane.

Reading routes. For geometry follow 1–3, 9–10, 15–16 and 19. For
convergence read 1, 9 and 12–15 before 20. For integration follow
1–7, 15–18 and 20–24. Lesson 8 connects rotations to Fourier analysis.

Prerequisites. Bring algebra and induction. From lesson 15 we also use
real limits, trigonometry, the real exponential and single-variable
calculus. Read the English proof before opening its Lean counterpart.
-/

/-!
## 1. Conjugation and length

[Page 3](books/ComplexPlane.pdf#page=3)

Scope. All identities hold for arbitrary Gaussian rational inputs. We
compare squared lengths, which stay rational even when lengths do not.

Start on a horizontal number line and add a perpendicular imaginary
axis. The point `(x,y)` stands for `x + iy`, where `i² = −1`. In lessons
1–14 the two coordinates are rational numbers. Such points are called
Gaussian rationals. Lean calls a rational `Rat` and reads the coordinates
of a pair `z` as `z.1` and `z.2`. Addition and subtraction act separately
on each coordinate.

The product follows by distributing two binomials and using `i² = −1`.
Conjugation negates the imaginary coordinate. The squared length `N(z)`
is the sum of the coordinate squares.
-/

abbrev C := Rat × Rat

def plus (z w : C) : C := (z.1 + w.1, z.2 + w.2)
def minus (z w : C) : C := (z.1 - w.1, z.2 - w.2)
def times (z w : C) : C :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def conj (z : C) : C := (z.1, -z.2)
def normSq (z : C) : Rat := z.1 * z.1 + z.2 * z.2

/-!
Lemma. The product of a number and its conjugate is real, with real
coordinate equal to its squared length.

Proof. The mixed products in the imaginary coordinate cancel. The two
minus signs on the square of the imaginary coordinate cancel each other,
so the real part is the sum of the two squares.
-/

theorem conjugateProduct (z : C) : times z (conj z) = (normSq z,0) := by
  apply Prod.ext <;> simp only [times, conj, normSq] <;> grind

/-!
Theorem. Squared length is multiplicative.

Proof. Square the two coordinates of the product. Their mixed terms have
opposite signs. The four remaining terms are the four products of a
coordinate square of the first factor with one of the second factor.
Regrouping gives the product of squared lengths.
-/

theorem productNorm (z w : C) : normSq (times z w) = normSq z * normSq w := by
  simp only [normSq, times]
  grind

/-!
Exercise. Recover the parallelogram identity by adding squared lengths
of the sum and the difference.

Hint. Work one coordinate at a time.

Solution. In each coordinate the two expansions have mixed terms of
opposite signs. Each endpoint square occurs twice. Collecting coordinates
gives twice the sum of the two original squared lengths.
-/

theorem parallelogram (z w : C) :
    normSq (plus z w) + normSq (minus z w) = 2 * (normSq z + normSq w) := by
  simp only [normSq, plus, minus]
  grind

/-!
## 2. Rotations and similarities

[Page 4](books/ComplexPlane.pdf#page=4)

Scope. The multiplier can be zero in the scaling identities. In that case
both transformed vectors are zero.

How can one multiplication turn an entire drawing? If `z = (x,y)`,
the counterclockwise quarter turn sends it to `(−y,x)`.
In particular, a quarter turn `J` sends the positive horizontal unit to the positive
vertical unit. The Euclidean dot product tests orthogonality. The signed
area of an ordered pair measures orientation.
-/

def turn (z : C) : C := (-z.2,z.1)
def dot (z w : C) : Rat := z.1 * w.1 + z.2 * w.2
def signed (z w : C) : Rat := z.1 * w.2 - z.2 * w.1

/-!
Example. Multiplication by `i` is the quarter turn, and the turned vector
is perpendicular to the original one in the sense of a zero dot product.

Proof. Substituting `(0,1)` in the product gives `(-y,x)`. The dot
product with `(x,y)` is `−xy + yx`, which vanishes.
-/

theorem imaginaryUnit (z : C) :
    times (0,1) z = turn z ∧ dot z (turn z) = 0 := by
  constructor
  · apply Prod.ext <;> simp only [times, turn] <;> grind
  · simp only [dot, turn]
    grind

/-!
Theorem. Multiplying both vectors by `a` scales their dot product by
`N(a)`.

Proof. Expand the dot product. The crossed terms cancel in pairs. Each
of the two unmixed products acquires the same coefficient, the sum of the
squares of the coordinates of `a`.
-/

theorem scaleDot (a z w : C) :
    dot (times a z) (times a w) = normSq a * dot z w := by
  simp only [dot, times, normSq]
  grind

/-!
Exercise. Find the corresponding scaling factor for signed area.

Hint. Keep the order of the two transformed vectors fixed.

Solution. The products involving two first coordinates or two second
coordinates cancel. The coefficient on the first crossed product is
`N(a)` and the other coefficient is its negative, giving the same factor.
-/

theorem scaleArea (a z w : C) :
    signed (times a z) (times a w) = normSq a * signed z w := by
  simp only [signed, times, normSq]
  grind

/-!
## 3. The Cauchy–Riemann equations

[Page 5](books/ComplexPlane.pdf#page=5)

Scope. We classify linear maps on coordinate pairs. This is a test on
the linear part of a candidate derivative at a single point.

For a linear map the columns tell us where the horizontal and
vertical units go. If the first becomes `(a,c)` under multiplication
by a complex number, the second must become `(−c,a)`. A shear or
a reflection can fail this test.

Write a matrix by rows `(a,b)` and `(c,d)`. The Cauchy–Riemann equations
are `a = d` and `b = −c`. To recognize a complex multiplier geometrically,
compare the images of a vector and its quarter turn.
-/

def linear (a b c d : Rat) (z : C) : C :=
  (a * z.1 + b * z.2, c * z.1 + d * z.2)

/-!
Lemma. A matrix satisfying the two equations acts by multiplication
by `(a,c)`.

Proof. Replace `b` by `−c` and `d` by `a`. The first coordinate becomes
`ax − cy`, the second `cx + ay`. These are the coordinates of the claimed
complex product.
-/

theorem crMultiplier (a b c d : Rat) (h : a = d ∧ b = -c) (z : C) :
    linear a b c d z = times (a,c) z := by
  apply Prod.ext <;> simp only [linear, times] <;> grind

/-!
Theorem. The matrix commutes with the quarter turn precisely when the
Cauchy–Riemann equations hold.

Proof. Apply the commutation identity to `(1,0)`. It equates the second
column with the quarter turn of the first, forcing both equations.
Conversely substitute these equations into both compositions. Their two
coordinates agree for every input.
-/

theorem commuteTurn (a b c d : Rat) :
    (∀ z, linear a b c d (turn z) = turn (linear a b c d z)) ↔
      a = d ∧ b = -c := by
  constructor
  · intro h
    have e := h (1,0)
    simp only [linear, turn, Prod.mk.injEq] at e
    constructor <;> grind
  · intro h z
    apply Prod.ext <;> simp only [linear, turn] <;> grind

/-!
Workshop. Decide whether conjugation acts by multiplication by a fixed
complex number.

Hint. Try the horizontal and vertical units in that order.

Solution. The horizontal unit forces the multiplier to be one. It would
then fix the vertical unit, but conjugation sends that unit to its negative.
-/

theorem noConjugateMultiplier : ¬∃ a : C, ∀ z, conj z = times a z := by
  rintro ⟨a, h⟩
  have x := h (1,0)
  have y := h (0,1)
  simp only [conj, times, Prod.mk.injEq] at x y
  grind

/-!
## 4. A complex derivative

[Page 6](books/ComplexPlane.pdf#page=6)

Scope. Increments approach zero through arbitrary Gaussian rational
directions. The definition uses a slope continuous at zero in the
coordinate maximum norm.

A derivative predicts the change in output from a small change
in input. Complex multiplication makes a stronger prediction than a
general matrix. One multiplier must account for every direction.

Write `Small ε z` when both coordinates lie strictly between `−ε` and `ε`.
A derivative `d` at `z` is obtained by factoring the increment as `h q(h)`
with `q(0) = d` and requiring the error `q(h) − d` to be arbitrarily
small for every sufficiently small `h`. This avoids dividing by zero.
-/

def Small (ε : Rat) (z : C) : Prop :=
  -ε < z.1 ∧ z.1 < ε ∧ -ε < z.2 ∧ z.2 < ε

def Derivative (f : C → C) (z d : C) : Prop :=
  ∃ q : C → C, q (0,0) = d ∧
    (∀ h, minus (f (plus z h)) (f z) = times h (q h)) ∧
    ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
      ∀ h, Small δ h → Small ε (minus (q h) d)

/-!
Example. The affine map `z ↦ az + b` has derivative `a` everywhere.

Proof. Subtract the initial value to cancel the translation. Distributing
the multiplier leaves exactly `ha`, so choose the constant slope `a`.
Both errors are zero and radius one suffices for every positive tolerance.
-/

theorem affine (a b z : C) :
    Derivative (fun w => plus (times a w) b) z a := by
  refine ⟨fun _ => a, rfl, ?_, ?_⟩
  · intro h
    apply Prod.ext <;> simp only [minus, plus, times] <;> grind
  · intro ε he
    refine ⟨1, by decide, ?_⟩
    intro h _
    simp only [Small, minus]
    grind

/-!
Theorem. The complex square map has derivative `z + z` at `z`.

Proof. Distribute the square of the sum and subtract the original square.
The remaining two mixed terms and one square factor as `h(2z+h)`.
Choose `2z+h` as the slope. Its error is exactly the increment, so the
same tolerance works for the radius in both coordinates simultaneously.
-/

theorem square (z : C) :
    Derivative (fun w => times w w) z (plus z z) := by
  refine ⟨fun h => plus (plus z z) h, ?_, ?_, ?_⟩
  · apply Prod.ext <;> simp only [plus] <;> grind
  · intro h
    apply Prod.ext <;> simp only [minus, plus, times] <;> grind
  · intro ε he
    refine ⟨ε, he, ?_⟩
    intro h hs
    simp only [Small, minus, plus] at *
    grind

/-!
Exercise. Show that translating the output of a differentiable function
by a constant leaves its derivative unchanged.

Hint. Keep the entire slope, including its value at zero.

Solution. The same slope works because the two copies of the translation
cancel in the difference of the outputs. The slope limit contains no
output translation and therefore needs no modification.
-/

theorem translate (f : C → C) (z d b : C) (hf : Derivative f z d) :
    Derivative (fun w => plus (f w) b) z d := by
  obtain ⟨q, hq, fac, lim⟩ := hf
  refine ⟨q, hq, ?_, lim⟩
  intro h
  rw [← fac]
  apply Prod.ext <;> simp only [minus, plus] <;> grind

/-!
## 5. Two approaches to a point

[Page 8](books/ComplexPlane.pdf#page=8)

Scope. We now rule out a complex derivative of conjugation at every point.
The argument uses actual increments of arbitrarily small positive size.

For squaring, a single argument handled every approach to the point.
To refute differentiability we only need two approaches whose predictions
conflict. Conjugation is a particularly useful test because it preserves
distances and reverses the vertical direction.

If a slope function exists, its values must satisfy the increment
factorization even before we examine the limit. Test the real coordinate
of this equation in the horizontal direction and the imaginary coordinate
in the vertical direction.

Lemma. With horizontal increment `(t,0)` for positive `t`, a slope for
conjugation has real part one.

Proof. The horizontal displacement is unchanged by conjugation, so the
first coordinate of the factorization reads `t = t w₁`. After moving all
terms to one side the product `t(w₁ − 1)` is zero. Its first factor is
positive, forcing the second to vanish.
-/

theorem horizontal (z w : C) (t : Rat) (ht : 0 < t)
    (h : minus (conj (plus z (t,0))) (conj z) = times (t,0) w) : w.1 = 1 := by
  have e := congrArg Prod.fst h
  simp only [minus, plus, conj, times] at e
  have p : t * (w.1 - 1) = 0 := by grind
  rw [Rat.mul_eq_zero] at p
  grind

/-!
Lemma. With vertical increment `(0,t)` for positive `t`, the real part
of the slope must instead be negative one.

Proof. Conjugation negates the vertical displacement. The imaginary
coordinate of the product with the vertical increment is `t w₁`.
Thus `t(w₁ + 1) = 0` and cancellation gives the claim.
-/

theorem vertical (z w : C) (t : Rat) (ht : 0 < t)
    (h : minus (conj (plus z (0,t))) (conj z) = times (0,t) w) : w.1 = -1 := by
  have e := congrArg Prod.snd h
  simp only [minus, plus, conj, times] at e
  have p : t * (w.1 + 1) = 0 := by grind
  rw [Rat.mul_eq_zero] at p
  grind

/-!
Workshop. Prove that no complex number is a derivative of conjugation at `z`.

Hint. Use tolerance one and take both increments of size half the radius.

Solution. A derivative would give a positive radius within which every
slope differs from the derivative by less than one in each coordinate.
The horizontal slope has real part one, so the derivative would have
positive real part. The vertical slope has real part negative one, so
the same derivative would have negative real part. This is impossible.
-/

theorem conjugationNowhere (z d : C) : ¬Derivative conj z d := by
  rintro ⟨q, _, fac, lim⟩
  obtain ⟨δ, pos, near⟩ := lim 1 (by decide)
  let t := δ / 2
  have two : (0 : Rat) < 2 := by decide
  have ht : 0 < t := (Rat.lt_div_iff two).mpr (by grind)
  have st : t < δ := (Rat.div_lt_iff two).mpr (by grind)
  have a := near (t,0) (by simp only [Small]; grind)
  have b := near (0,t) (by simp only [Small]; grind)
  have x := horizontal z _ t ht (fac (t,0))
  have y := vertical z _ t ht (fac (0,t))
  simp only [Small, minus] at a b
  rw [x] at a
  rw [y] at b
  grind

/-!
## 6. A primitive on polygonal contours

[Page 10](books/ComplexPlane.pdf#page=10)

Scope. We use the midpoint formula for the linear integrand `2z` on
each directed segment. The integral is defined by this exact finite rule.
We prove path independence for that rule.

A primitive assigns a value to each vertex so that the change along
an edge equals the contribution of that edge. If such values exist,
the intermediate vertices disappear in pairs. Try reading the proof
below once with just two edges before following the list induction.

On an edge from `z` to `w`, twice the midpoint is `z + w` and the
displacement is `w − z`. Multiply them to obtain the edge contribution.
A contour records a starting point and the subsequent vertices in order.
-/

def edge (z w : C) := times (plus z w) (minus w z)

def contour (z : C) : List C → C
  | [] => (0,0)
  | w :: ws => plus (edge z w) (contour w ws)

def endpoint (z : C) : List C → C
  | [] => z
  | w :: ws => endpoint w ws

/-!
Lemma. The edge contribution equals the difference of the endpoint squares.

Proof. Expand the product of the sum and the difference. The two mixed
products cancel because multiplication commutes. The remaining terms
give the final square minus the initial square.
-/

theorem edgePrimitive (z w : C) :
    edge z w = minus (times w w) (times z z) := by
  apply Prod.ext <;> simp only [edge, times, plus, minus] <;> grind

/-!
Theorem. The integral over a polygonal contour equals the square of its
endpoint minus the square of its starting point.

Proof. An empty contour has equal endpoints and integral zero. For a
nonempty contour, apply the edge formula to the first step and the
induction hypothesis to the remaining steps. The first intermediate
square occurs once with each sign, leaving only the two outer squares.
-/

theorem primitive (z : C) (ws : List C) :
    contour z ws = minus (times (endpoint z ws) (endpoint z ws)) (times z z) := by
  induction ws generalizing z with
  | nil =>
    apply Prod.ext <;> simp only [endpoint, contour, minus] <;> grind
  | cons w ws ih =>
    rw [contour, edgePrimitive, ih, endpoint]
    apply Prod.ext <;> simp only [plus, minus] <;> grind

/-!
Exercise. Evaluate the integral on a closed contour that may cross itself.

Hint. The primitive formula only mentions the two endpoints.

Solution. Replace the final point by the initial one. Subtracting the
same square in both coordinates gives the zero vector, irrespective
of crossings.
-/

theorem closedIntegral (z : C) (ws : List C) (h : endpoint z ws = z) :
    contour z ws = (0,0) := by
  rw [primitive, h]
  apply Prod.ext <;> simp only [minus] <;> grind

/-!
## 7. A residue obstructs integration

[Page 12](books/ComplexPlane.pdf#page=12)

Scope. Laurent coefficients here are rational and indexed by all integers.
The computations are formal and make no convergence assumption. The
residue is the coefficient of exponent `−1`.

A coefficient sequence assigns a number to each power. Negative exponents
are allowed. We only shift indices and multiply coefficients, so even
a sequence with infinitely many negative indices makes sense here.

The derivative sends a monomial of exponent `n` to one of exponent
`n − 1` multiplied by `n`. To find the output at index `k` we must
therefore read the input at index `k + 1`. The symbol `↑` converts an
integer to a rational number.
-/

abbrev Series := Int → Rat
def residue (a : Series) := a (-1)
def derive (a : Series) (k : Int) : Rat := ((k + 1 : Int) : Rat) * a (k + 1)

def integrate (a : Series) (n : Int) : Rat := a (n - 1) / (n : Rat)

/-!
Lemma. Every formal derivative has residue zero.

Proof. At index negative one the input index is zero. Its multiplier
is zero, so the constant coefficient of the input makes no contribution.
-/

theorem zeroResidue (a : Series) : residue (derive a) = 0 := by
  unfold residue derive
  rw [show (-1 : Int) + 1 = 0 by decide, Rat.intCast_zero]
  grind

/-!
Theorem. A coefficient sequence has a formal primitive if and only if
its residue is zero.

Proof. Necessity follows from the lemma. For sufficiency assign coefficient
`a(n−1)/n` to every nonzero index `n` of the primitive, choosing zero at
index zero by Lean's division convention. At an output index other than
negative one, differentiation multiplies by exactly the canceled denominator.
At negative one both the derivative and the prescribed coefficient vanish.
-/

theorem primitiveCriterion (a : Series) :
    (∃ b, derive b = a) ↔ residue a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact zeroResidue b
  · intro h
    refine ⟨integrate a, ?_⟩
    funext k
    by_cases hk : k = -1
    · subst k
      exact (zeroResidue (integrate a)).trans h.symm
    · have hcast : ((k + 1 : Int) : Rat) ≠ 0 := by
        intro he
        have hn := congrArg Rat.num he
        change k + 1 = 0 at hn
        omega
      unfold derive integrate
      rw [show k + 1 - 1 = k by omega, Rat.mul_comm, Rat.div_mul_cancel hcast]

/-!
Exercise. Does the single term `z⁻¹` have a formal Laurent primitive?

Hint. Identify the only nonzero coefficient.

Solution. Its coefficient at negative one is one, so the derivative
criterion forbids a primitive within these coefficient sequences.
-/

theorem simplePole :
    ¬∃ b, derive b = (fun k => if k = -1 then 1 else 0) := by
  rw [primitiveCriterion]
  simp only [residue, ite_true]
  decide

/-!
## 8. Four samples of a Fourier transform

[Page 14](books/ComplexPlane.pdf#page=14)

Scope. This is the unnormalized discrete Fourier transform of four real
rational samples `a,b,c,d`. The output is complex. No limiting integral
is involved.

In this lesson a sample is one entry in an ordered list of four
numbers. A frequency measures agreement with a repeating pattern of
weights. In particular, adding all samples tests the constant pattern.
A common convention divides the outputs by a normalization factor.
Here we keep the sums themselves.

At frequency `k` multiply successive samples by successive powers of
`(−i)ᵏ` and add. At zero this gives the sum, at two the alternating sum.
At one the weights are `1,−i,−1,i`. At three they are `1,i,−1,−i`.
We store the real outputs as scalars.
-/

def dc (a b c d : Rat) := a + b + c + d
def first (a b c d : Rat) : C := (a - c, d - b)
def alternating (a b c d : Rat) := a - b + c - d
def third (a b c d : Rat) : C := (a - c, b - d)

/-!
Lemma. The third frequency is the conjugate of the first.

Proof. The horizontal coordinates are both `a − c`. The other coordinates
are `b − d` and `d − b`, so changing the sign interchanges them.
-/

theorem frequencyPair (a b c d : Rat) :
    third a b c d = conj (first a b c d) := by
  apply Prod.ext <;> simp only [first, third, conj] <;> grind

/-!
Theorem. The total squared length of the four frequency outputs equals
four times the sum of the sample squares.

Proof. The squares of the two real outputs add to twice the sum of
`(a+c)²` and `(b+d)²`. The conjugate pair contributes twice the sum
of `(a−c)²` and `(b−d)²`. Adding the two groups cancels the crossed
terms, leaving four copies of each sample square.
-/

theorem parsevalFour (a b c d : Rat) :
    dc a b c d * dc a b c d + normSq (first a b c d) +
      alternating a b c d * alternating a b c d + normSq (third a b c d) =
      4 * (a*a + b*b + c*c + d*d) := by
  simp only [dc, first, alternating, third, normSq]
  grind

/-!
Workshop. Move the last sample to the front, rotating the remaining
samples one place to the right. What happens to the first frequency?

Hint. Compare the old and new real coordinates before multiplying.

Solution. The new first frequency is `(d−b,c−a)`. Its first coordinate
is the old second coordinate and its second is the negative of the old
first. This is multiplication by `−i`.
-/

theorem shiftFour (a b c d : Rat) :
    first d a b c = times (0,-1) (first a b c d) := by
  apply Prod.ext <;> simp only [first, times] <;> grind

/-!
## 9. Fractional linear maps

[Page 15](books/ComplexPlane.pdf#page=15)

Scope. We work with real rational coefficients and homogeneous coordinates.
A numerator and denominator are kept separate so that the pole can be
identified explicitly.

The expression `(az+b)/(cz+d)` has numerator `N(z)` and denominator `D(z)`.
When both denominators are nonzero, equality is equivalent to `N(z)D(w) = N(w)D(z)`.
The determinant `ad − bc` controls whether this can happen for distinct
inputs.
-/

def row (a b : Rat) (z : C) : C := (a * z.1 + b, a * z.2)
def scale (s : Rat) (z : C) : C := (s * z.1, s * z.2)

/-!
Lemma. The difference of the two cross products equals the determinant
times the difference of the inputs.

Proof. On expansion the two quadratic terms agree by commutativity, and
the two constant products agree as well. The remaining linear terms
collect into `ad(z−w) − bc(z−w)`.
-/

theorem crossDifference (a b c d : Rat) (z w : C) :
    minus (times (row a b z) (row c d w)) (times (row a b w) (row c d z)) =
      scale (a*d - b*c) (minus z w) := by
  apply Prod.ext <;> simp only [minus, times, row, scale] <;> grind

/-!
Theorem. With nonzero determinant, equality of cross products forces
the inputs to coincide.

Proof. The difference lemma gives a zero vector after scaling the input
difference by the determinant. Each coordinate product vanishes. The
common scalar is nonzero, so each coordinate difference vanishes as well.
-/

theorem fractionalInjective (a b c d : Rat) (hd : a*d - b*c ≠ 0) (z w : C)
    (h : times (row a b z) (row c d w) = times (row a b w) (row c d z)) :
    z = w := by
  have e := crossDifference a b c d z w
  rw [h] at e
  have zx : (a*d - b*c) * (z.1 - w.1) = 0 := by
    have ex := congrArg Prod.fst e
    simp only [minus, scale] at ex
    grind
  have zy : (a*d - b*c) * (z.2 - w.2) = 0 := by
    have ey := congrArg Prod.snd e
    simp only [minus, scale] at ey
    grind
  rw [Rat.mul_eq_zero] at zx zy
  apply Prod.ext <;> grind

/-!
Exercise. Show that a nonzero first coefficient in the denominator
forces every finite pole to lie on the real axis.

Hint. Read the imaginary coordinate of the vanishing denominator.

Solution. The imaginary coordinate is `c` times the imaginary part of
the input. Since `c` is nonzero, that imaginary part must vanish.
-/

theorem realPole (c d : Rat) (hc : c ≠ 0) (z : C) (h : row c d z = (0,0)) :
    z.2 = 0 := by
  have e : c * z.2 = 0 := congrArg Prod.snd h
  exact (Rat.mul_eq_zero.mp e).resolve_left hc

/-!
## 10. From the upper half-plane to the disc

[Page 16](books/ComplexPlane.pdf#page=16)

Scope. We describe the Cayley transform by the equation `(z+i)w = z−i`.
The disc criterion below is for pairs satisfying this equation with a
positive squared denominator.

Lesson 9 used real coefficients. We now allow the imaginary unit
in a numerator and denominator. Avoiding division still lets us ask
where a point satisfying the equation must lie. Lesson 19 will solve
the inverse problem over the full complex plane.

The open unit disc consists of points with squared length below one.
The upper half-plane consists of points with positive imaginary coordinate.
Compare the squared distances to `i` and `−i` before attempting division.
-/

def cayley (z w : C) : Prop :=
  times (plus z (0,1)) w = minus z (0,1)

/-!
Lemma. The squared distance to `−i` minus the squared distance to `i`
equals four times the imaginary coordinate.

Proof. The two horizontal squares cancel. In the vertical contribution
`(y+1)² − (y−1)²` the squares and constants also cancel, while the
two linear contributions add.
-/

theorem distanceGap (z : C) :
    normSq (plus z (0,1)) - normSq (minus z (0,1)) = 4 * z.2 := by
  simp only [normSq, plus, minus]
  grind

/-!
Theorem. For a Cayley pair with positive squared denominator, the output
lies in the open unit disc exactly when the input lies in the upper
half-plane.

Proof. Multiplicativity rewrites the numerator square as the denominator
square times `N(w)`. Multiply `N(w) < 1` by the positive denominator
square. The resulting comparison says that the squared distance gap is
positive, equivalent by the lemma to positivity of the imaginary part.
The same steps reverse because the multiplier is positive.
-/

theorem discTest (z w : C) (hw : cayley z w) (hp : 0 < normSq (plus z (0,1))) :
    normSq w < 1 ↔ 0 < z.2 := by
  have e := congrArg normSq hw
  rw [productNorm] at e
  have gap := distanceGap z
  constructor
  · intro h
    have result := Rat.mul_lt_mul_of_pos_left h hp
    grind
  · intro h
    by_cases small : normSq w < 1
    · exact small
    · have ge : 1 ≤ normSq w := by grind
      have result := Rat.mul_le_mul_of_nonneg_left ge
        (by grind : 0 ≤ normSq (plus z (0,1)))
      grind

/-!
Exercise. Find the input whose Cayley output is zero.

Hint. Evaluate the defining equation with a zero right factor.

Solution. The product vanishes, so both coordinates of `z−i` must be zero.
This forces `z = i`. At that input the numerator vanishes, confirming
that zero satisfies the equation.
-/

theorem cayleyCenter (z : C) : cayley z (0,0) ↔ z = (0,1) := by
  simp only [cayley, times, plus, minus, Prod.mk.injEq]
  constructor
  · intro h
    apply Prod.ext <;> simp only <;> grind
  · intro h
    subst z
    constructor <;> grind

/-!
## 11. Periods and translations

[Page 18](books/ComplexPlane.pdf#page=18)

Scope. A period is a translation that fixes every value of a function on
the Gaussian rational plane. The target type is arbitrary. No regularity
of the function is needed.

Where the earlier transformations changed a point by multiplication,
we now move it by adding a fixed vector. A period need not be the
shortest such displacement, and we allow zero.

The simplest periodicity calculation asks which new translations can be
assembled from two known periods. We start with the entire plane so each
translated point is in the domain.
-/

def Period {T : Type} (f : C → T) (p : C) : Prop :=
  ∀ z, f (plus z p) = f z

/-!
Lemma. Reversing a period gives a period.

Proof. Apply the original period law at `z−p`. Adding `p` there gives `z`.
Thus the value at `z−p` agrees with the value at `z`, as required.
-/

theorem oppositePeriod {T : Type} (f : C → T) (p : C) (hp : Period f p) :
    Period f (minus (0,0) p) := by
  intro z
  have back : plus (plus z (minus (0,0) p)) p = z := by
    apply Prod.ext <;> simp only [plus, minus] <;> grind
  have e := hp (plus z (minus (0,0) p))
  rw [back] at e
  exact e.symm

/-!
Theorem. The difference of two periods is a period.

Proof. Translate by the first period and then by the opposite of the
second. The opposite is a period by the lemma, so the second translation
preserves the value. The first translation also preserves it, and together
they add precisely the difference.
-/

theorem differencePeriod {T : Type} (f : C → T) (p q : C)
    (hp : Period f p) (hq : Period f q) : Period f (minus p q) := by
  intro z
  have e : plus z (minus p q) = plus (plus z p) (minus (0,0) q) := by
    apply Prod.ext <;> simp only [plus, minus] <;> grind
  rw [e, oppositePeriod f q hq, hp]

/-!
Workshop. Suppose every translation is a period. Prove that the function
is constant, with value equal to its value at the origin.

Hint. Fix the starting point and vary the translation.

Solution. Start at the origin and use the desired argument itself as
the period. Translating from the origin reaches exactly that argument,
and periodicity preserves the value.
-/

theorem allPeriods {T : Type} (f : C → T) (h : ∀ p, Period f p) (z : C) :
    f z = f (0,0) := by
  have e := h z (0,0)
  rw [show plus (0,0) z = z by apply Prod.ext <;> simp only [plus] <;> grind] at e
  exact e

/-!
## 12. Dividing by a complex number

[Page 19](books/ComplexPlane.pdf#page=19)

Scope. We construct a reciprocal explicitly for every input of positive
squared length. The estimates will apply on the smaller disc
`2 N(z) ≤ 1`, where the geometric series has a uniform decay bound.

We shall sum powers by multiplying a finite sum by `1−z`.
Recovering the sum requires a way to undo multiplication. The positive
length condition below is exactly what makes cancellation legal.

For `w` of positive squared length, the product of `w` with its conjugate
is `N(w)`. Divide both coordinates of the conjugate by this scalar to
produce a candidate reciprocal.
-/

def reciprocal (w : C) := scale (1 / normSq w) (conj w)

/-!
Lemma. Squared length is nonnegative.

Proof. Each coordinate square is nonnegative. For a negative coordinate
this follows by negating both factors, which preserves the product.
The sum of the two squares is therefore nonnegative.
-/

theorem lengthNonnegative (z : C) : 0 ≤ normSq z := by
  have sq : ∀ t : Rat, 0 ≤ t*t := by
    intro t
    by_cases h : 0 ≤ t
    · exact Rat.mul_nonneg h h
    · have p : 0 ≤ -t := by grind
      have q := Rat.mul_nonneg p p
      grind
  have a := sq z.1
  have b := sq z.2
  unfold normSq
  grind

/-!
Theorem. Multiplying an input of positive squared length by its
reciprocal gives the horizontal unit.

Proof. Factor the scalar out of the product with the scaled conjugate.
The conjugate product has imaginary coordinate zero and real coordinate
`N(w)`. Multiplying by `1/N(w)` changes that coordinate to one since
the denominator is positive.
-/

theorem reciprocalLaw (w : C) (h : 0 < normSq w) :
    times w (reciprocal w) = (1,0) := by
  have factor : times w (reciprocal w) =
      scale (1 / normSq w) (times w (conj w)) := by
    apply Prod.ext <;> simp only [reciprocal, times, scale] <;> grind
  rw [factor, conjugateProduct]
  apply Prod.ext
  · exact Rat.div_mul_cancel (by grind : normSq w ≠ 0)
  · simp only [scale]
    grind

/-!
Exercise. Prove that `1−z` has positive squared length when `2 N(z) ≤ 1`.

Hint. If two nonnegative squares add to zero, each vanishes.

Solution. A zero squared length would force both coordinates of `1−z`
to vanish. Then `z` is the horizontal unit with squared length one,
contradicting the bound. Nonnegativity excludes negative values as well.
-/

theorem denominatorPositive (z : C) (h : 2 * normSq z ≤ 1) :
    0 < normSq (minus (1,0) z) := by
  have x := lengthNonnegative (1-z.1,0)
  have y := lengthNonnegative (0,z.2)
  simp only [normSq, minus] at *
  by_cases p : 0 < (1-z.1)*(1-z.1) + (0-z.2)*(0-z.2)
  · exact p
  · have a : (1-z.1)*(1-z.1) = 0 := by grind
    have b : z.2*z.2 = 0 := by grind
    rw [Rat.mul_eq_zero] at a b
    grind

/-!
## 13. Uniform decay of powers

[Page 21](books/ComplexPlane.pdf#page=21)

Scope. Convergence is measured by squared length. Uniform decay means
that a single exponent threshold works for all points of the chosen
disc. We derive a rational bound without using logarithms.

The order of choices matters. First an accuracy is specified. We must
then choose one threshold that works even if a different point in the
disc is selected for each later exponent.

Write `power z n` for the product of `n` copies of `z`, with the empty
product equal to the horizontal unit. At each step the squared length
is multiplied by at most one half.
-/

def power (z : C) : Nat → C
  | 0 => (1,0)
  | n+1 => times z (power z n)

/-!
Lemma. On `2 N(z) ≤ 1`, the squared length of the next power is at most
half the squared length of the present power.

Proof. Multiply the disc inequality by the nonnegative squared length
of the current power. Multiplicativity of squared length identifies the
product on the left with twice the next squared length.
-/

theorem decayStep (z : C) (h : 2 * normSq z ≤ 1) (n : Nat) :
    2 * normSq (power z (n+1)) ≤ normSq (power z n) := by
  rw [power, productNorm]
  have e := Rat.mul_le_mul_of_nonneg_right h (lengthNonnegative (power z n))
  grind

/-!
Theorem. The squared length of `zⁿ` multiplied by `n+1` is at most one
throughout this disc.

Proof. At exponent zero the product equals one. At the next step
`n+2 ≤ 2(n+1)`. Multiply this by the nonnegative next squared length.
The decay lemma cancels the factor two, leaving the previous bound
from the induction hypothesis.
-/

theorem powerBound (z : C) (h : 2 * normSq z ≤ 1) (n : Nat) :
    ((n : Rat) + 1) * normSq (power z n) ≤ 1 := by
  induction n with
  | zero =>
    change ((0 : Rat) + 1) * normSq (1,0) ≤ 1
    unfold normSq
    grind
  | succ n ih =>
    rw [Rat.natCast_add]
    change ((n : Rat) + 1 + 1) * normSq (power z (n+1)) ≤ 1
    have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have step := Rat.mul_le_mul_of_nonneg_left (decayStep z h n)
      (by grind : 0 ≤ (n : Rat) + 1)
    have cmp := Rat.mul_le_mul_of_nonneg_right
      (by grind : (n : Rat) + 1 + 1 ≤ 2 * ((n : Rat) + 1))
      (lengthNonnegative (power z (n+1)))
    grind

/-!
Workshop. Given a positive tolerance, find a common exponent threshold
above which every such squared length is strictly smaller.

Hint. Choose the threshold above the reciprocal of the tolerance.

Solution. Take one plus the floor of the reciprocal, converting to a
natural number. For each exponent at least this large, multiplying the
tolerance by `n+1` exceeds one. A squared length at least the tolerance
would then contradict the theorem.
-/

theorem uniformDecay (ε : Rat) (he : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ z, 2 * normSq z ≤ 1 →
      normSq (power z n) < ε := by
  let k := (1 / ε).floor + 1
  have above : 1 / ε < (k : Rat) := Rat.lt_floor_add_one _
  refine ⟨k.toNat, ?_⟩
  intro n hn z hz
  have c : (k : Rat) ≤ (n : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  have big : 1 < ((n : Rat) + 1) * ε := (Rat.div_lt_iff he).mp (by grind)
  have small := powerBound z hz n
  have hn0 : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  by_cases lt : normSq (power z n) < ε
  · exact lt
  · have e := Rat.mul_le_mul_of_nonneg_left
      (by grind : ε ≤ normSq (power z n)) (by grind : 0 ≤ (n : Rat) + 1)
    grind

/-!
## 14. Summing a complex geometric series

[Page 23](books/ComplexPlane.pdf#page=23)

Scope. We establish convergence to an explicit Gaussian rational value
at each point of the disc `2 N(z) ≤ 1`. The convergence test uses every
positive rational tolerance on the squared error.

Our aim is to identify a limit without assuming that every Cauchy
sequence of rational pairs has a rational limit. Guess the reciprocal
using a finite identity and then estimate the error directly.

The partial sum with `n` terms starts with exponent zero and stops just
before exponent `n`. Its error is controlled by the first omitted power.
-/

def geometric (z : C) : Nat → C
  | 0 => (0,0)
  | n+1 => plus (geometric z n) (power z n)

/-!
Lemma. Multiplying the partial sum by `1−z` gives `1−zⁿ`.

Proof. Both sides are zero for an empty sum. Adding the term `zⁿ` to
the sum adds `zⁿ−zⁿ⁺¹` to the product. The positive power cancels the
negative term in the induction hypothesis, giving the new identity.
-/

theorem geometricIdentity (z : C) (n : Nat) :
    times (minus (1,0) z) (geometric z n) = minus (1,0) (power z n) := by
  induction n with
  | zero =>
    apply Prod.ext <;> simp only [geometric, power, times, minus] <;> grind
  | succ n ih =>
    rw [geometric, power]
    simp only [times, minus, Prod.mk.injEq] at ih
    apply Prod.ext <;> simp only [times, minus, plus] <;> grind

/-!
Theorem. The squared error between the reciprocal of `1−z` and the
partial sum, multiplied by `N(1−z)`, equals `N(zⁿ)` on the disc.

Proof. Distribute `1−z` over the difference. Its product with the
reciprocal is one by positivity of the denominator. The product with
the sum is `1−zⁿ`, leaving `zⁿ`. Take squared lengths and use their
multiplicativity.
-/

theorem geometricError (z : C) (hz : 2 * normSq z ≤ 1) (n : Nat) :
    normSq (minus (1,0) z) *
      normSq (minus (reciprocal (minus (1,0) z)) (geometric z n)) =
      normSq (power z n) := by
  have dist : ∀ u v w, times u (minus v w) = minus (times u v) (times u w) := by
    intro u v w
    apply Prod.ext <;> simp only [times, minus] <;> grind
  rw [← productNorm, dist, reciprocalLaw _ (denominatorPositive z hz),
    geometricIdentity]
  congr 1
  apply Prod.ext <;> simp only [minus] <;> grind

/-!
Exercise. Prove that the partial sums converge to the reciprocal of `1−z`
at each fixed point of this disc.

Hint. Apply uniform decay with a tolerance scaled by the squared
denominator.

Solution. Multiply the desired tolerance by the positive squared
denominator. All sufficiently late powers have squared length below
that product. The error identity then shows that the squared error is
below the original tolerance, since multiplication by a positive
quantity preserves strict order.
-/

theorem geometricLimit (z : C) (hz : 2 * normSq z ≤ 1) :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      normSq (minus (reciprocal (minus (1,0) z)) (geometric z n)) < ε := by
  intro ε he
  have pos := denominatorPositive z hz
  obtain ⟨N, bound⟩ := uniformDecay _ (Rat.mul_pos pos he)
  refine ⟨N, ?_⟩
  intro n hn
  have h := bound n hn z hz
  rw [← geometricError z hz n] at h
  by_cases lt : normSq (minus (reciprocal (minus (1,0) z)) (geometric z n)) < ε
  · exact lt
  · have ge : ε ≤ normSq (minus (reciprocal (minus (1,0) z))
        (geometric z n)) := by grind
    have c := Rat.mul_le_mul_of_nonneg_left ge (Rat.le_of_lt pos)
    grind

/-!
## 15. From rational pairs to the complex plane

[Page 25](books/ComplexPlane.pdf#page=25)

Scope. From here on, `ℂ` denotes all pairs of real numbers. We prove that
the old arithmetic agrees with the new one on rational inputs. Limits in
the larger domain require separate proofs.

A diagonal of a unit square has length `√2`. Our earlier squared length
could record its square, yet a rational coordinate cannot describe the
point at that distance on the positive real axis. We now allow real
coordinates `x,y`, write `z = x + iy` and use the Euclidean norm
`‖z‖ = √(x² + y²)`. The distance between two points is `‖z − w‖`.
A disc of radius `r` about `c` consists of the points with `‖z − c‖ < r`.

The map `embed` reads the same two rationals as real numbers. Angle
brackets construct a complex number from its real and imaginary parts.

-/

noncomputable def embed (z : C) : ℂ := ⟨z.1, z.2⟩

/-!
Lemma. Embedding the sum of two rational pairs gives the sum of their
images in the complex plane.

Proof. The first coordinate on both sides is the real sum of the two
first coordinates since the inclusion of rationals preserves addition.
The same reasoning applies to the second coordinate. Equality of both
coordinates is equality of the complex numbers.

-/

theorem embedAdd (z w : C) :
    embed (plus z w) = embed z + embed w := by
  apply Complex.ext <;> simp [embed, plus]

/-!
Theorem. Embedding also preserves multiplication.

Proof. Write the pairs as `(a,b)` and `(c,d)`. Multiplying before
embedding gives the coordinates `ac − bd` and `ad + bc`. Multiplying
after embedding gives exactly these expressions in real arithmetic.
Rational inclusion preserves each product, sum and difference.

-/

theorem embedMul (z w : C) :
    embed (times z w) = embed z * embed w := by
  apply Complex.ext <;> simp [embed, times]

/-!
Example. For every rational pair the square of the new norm equals its
old squared length viewed as a real number.

Proof. Write `z = (x,y)`. Squaring the nonnegative square root in the
norm gives `x² + y²` because the radicand is nonnegative. Embedding
the old sum of rational squares gives the same real number.

-/

theorem embedLength (z : C) :
    ‖embed z‖ ^ 2 = (normSq z : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [embed, normSq]

/-!
Exercise. Can two distinct rational pairs become the same complex number?

Hint. Apply the two coordinate projections to a proposed equality.

Solution. The real parts give equality of the first coordinates as real
numbers. Two rational numbers that agree as real numbers are equal in
the rational field. Applying that argument to the imaginary parts gives
equality of the second coordinates as well. The embedding is injective.

-/

theorem embedInjective : Function.Injective embed := by
  intro z w h
  have x := congrArg Complex.re h
  have y := congrArg Complex.im h
  apply Prod.ext
  · simpa [embed] using x
  · simpa [embed] using y

/-!
## 16. Polar form and roots of unity

[Page 27](books/ComplexPlane.pdf#page=27)

Scope. Angles are in radians. A nonzero point has a unique principal
argument in `(−π, π]`. We set the argument of zero to zero by convention.

A full turn has angle `2π`. For a real angle `t` the unit vector at that
angle is `exp(it) = cos t + i sin t`. More generally
`exp(x + iy) = exp(x)(cos y + i sin y)`. This description uses the real
exponential and ordinary trigonometry. The sine and cosine addition
formulas give the exponential product law by multiplying the two pairs.

Theorem. Every complex number is its length times the unit vector at
its principal argument.

Proof. If the point is zero, the length factor is zero. Otherwise divide
both coordinates by the length. Their squares now sum to one. By the
definition of the argument, the normalized coordinates are its cosine and
sine. Multiplying by the length recovers both original coordinates.

-/

theorem polarCoordinates (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) = z :=
  Complex.norm_mul_exp_arg_mul_I z

/-!
Lemma. Multiplying two unit vectors adds their angles.

Proof. For angles `s,t` the real part of the product is
`cos s cos t − sin s sin t`. Its imaginary part is
`sin s cos t + cos s sin t`. The addition formulas give the coordinates
at angle `s + t`, even when this sum lies outside the principal interval.

-/

theorem addAngles (s t : ℝ) :
    Complex.exp (s * Complex.I) * Complex.exp (t * Complex.I) =
      Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

/-!
Example. For a positive integer `n` the unit vector at angle `2π/n`
has nth power one.

Proof. In the first power the angle is `2π/n`. Each multiplication
adds another copy of that angle. After `n` factors the angle is `2π`
because `n` is nonzero. Its cosine is one and its sine is zero.

-/

theorem nthTurn (n : ℕ) (hn : n ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I / n) ^ n = 1 := by
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  exact Complex.exp_two_pi_mul_I

/-!
Workshop. Find every fourth root of unity and prove the list is exhaustive.

Hint. Factor a difference of squares twice, using `i² = −1`.

Solution. Subtract one and write `z⁴ − 1 = (z² − 1)(z² + 1)`.
The factors split into `(z − 1)(z + 1)` and `(z − i)(z + i)`.
In a field a product is zero precisely when at least one factor is zero.
Thus the roots are `1, −1, i, −i`. Each kills its own factor, which also
checks the reverse implication. These are the four directions on the cover.

-/

theorem fourthRoots (z : ℂ) :
    z ^ 4 = 1 ↔ z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have factor : z ^ 4 - 1 =
      (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I)) := by
    rw [mul_comm (z - 1) (z + 1), mul_comm (z - Complex.I) (z + Complex.I),
      ← sq_sub_sq, ← sq_sub_sq, Complex.I_sq]
    ring
  rw [← sub_eq_zero, factor]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-!
## 17. Derivatives in every direction

[Page 29](books/ComplexPlane.pdf#page=29)

Scope. The increment now ranges over all nonzero complex numbers tending
to zero. A function is holomorphic on an open set if it has a complex
derivative at every point of that set. An entire function is holomorphic
on the whole plane.

Read `HasDerivAt f d z` as the following test. For each `ε > 0` there
is a `δ > 0` such that `0 < ‖h‖ < δ` implies
`‖(f(z+h) − f(z))/h − d‖ < ε`. One radius must work in every direction.
Two disagreeing directions disprove a derivative. Agreement on just two
directions leaves all other approaches to check.

Example. Squaring has complex derivative `2z` at every point `z`.

Proof. For `h ≠ 0` the numerator is `2zh + h²`. Dividing by `h`
leaves `2z + h`, whose distance from `2z` is `‖h‖`. Set `δ = ε`.
This proves the assertion even for increments whose direction varies
as they shrink.

-/

theorem complexSquare (z : ℂ) :
    HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
  simpa using hasDerivAt_pow 2 z

/-!
Theorem. The complex exponential is its own derivative.

Proof. Use the exponential series `exp h = Σ hⁿ/n!`. It converges
absolutely since for fixed `h` the ratio of successive absolute terms
is eventually below one half. For `0 < ‖h‖ ≤ 1` the tail after `1 + h`
has norm at most `‖h‖²`, since `n! ≥ 2ⁿ⁻¹` for `n ≥ 2` and the
corresponding reciprocal bounds sum to one. Thus `(exp h − 1)/h` tends
to one. The addition law factors `exp z` out of the difference quotient
at `z`, so its limit is `exp z`.

-/

theorem exponentialSlope (z : ℂ) :
    HasDerivAt Complex.exp (Complex.exp z) z :=
  Complex.hasDerivAt_exp z

/-!
Exercise. Differentiate `exp(z²)`. Keep track of which point is fed
to the outer derivative.

Hint. The inner increment is `k = 2zh + h²`. Factor the change in the
outer function using a slope that is defined even for `k = 0`.

Solution. Put `q(k) = (exp(z²+k) − exp(z²))/k` for nonzero `k`
and `q(0) = exp(z²)`. The previous theorem makes this function continuous
at zero. For `h ≠ 0` the composite quotient equals `q(k)(2z+h)`,
also when `k = 0`. Its limit is `exp(z²)·2z`. This is the chain rule
in a case where blindly cancelling the inner increment could lose points.

-/

theorem squareExponential (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (w ^ 2))
      (Complex.exp (z ^ 2) * (2 * z)) z :=
  (complexSquare z).cexp

/-!
Example. The derivative of `exp(z²)` at zero vanishes.

Proof. In the preceding formula the exponential factor is one at zero
and the inner derivative is zero. Their product is zero.

-/

theorem originFlat :
    HasDerivAt (fun w : ℂ => Complex.exp (w ^ 2)) 0 0 := by
  simpa using squareExponential 0

/-!
## 18. Choosing a logarithm

[Page 30](books/ComplexPlane.pdf#page=30)

Scope. The principal logarithm uses arguments in `(−π, π]`. We differentiate
only on the slit plane, obtained by removing zero and the negative real ray.

A positive radius determines the real part of its logarithm. The angle
determines the imaginary part only up to whole turns. We choose
`Log z = ln ‖z‖ + i arg z` for `z ≠ 0`. The convention for a function
value at zero in Lean carries no inverse law there.

Lemma. Exponentiating the principal logarithm recovers every nonzero point.

Proof. The norm is strictly positive, so applying the real exponential to
its real logarithm recovers the norm. Multiplication by the unit vector
at the original argument then recovers the point by polar form.

-/

theorem recoverLog (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (Complex.log z) = z :=
  Complex.exp_log hz

/-!
Theorem. If `−π < Im z ≤ π`, then `Log(exp z) = z`.

Proof. For `z = x + iy` the exponential has positive length `exp x`,
whose real logarithm is `x`. The given bounds make `y` the unique angle
selected in the principal interval. We recover both coordinates. The
open lower endpoint prevents assigning both angles `−π` and `π` to the
same direction.

-/

theorem principalStrip (z : ℂ) (hl : -Real.pi < z.im) (hr : z.im ≤ Real.pi) :
    Complex.log (Complex.exp z) = z :=
  Complex.log_exp hl hr

/-!
Proposition. On the slit plane the derivative of `Log` at `z` is `1/z`.

Proof. Away from the cut one may vary the angle continuously in a small
disc. Indeed, relative to the central direction the nearby rotated points
have positive real part, so their small angular change is given by the
continuous arctangent of imaginary part divided by real part. Shrink the
disc to avoid a whole turn adjustment. Then `k = Log(z+h) − Log z` tends
to zero. For nonzero small `h`, exponentiation gives `h = z(exp k − 1)`
and forces `k ≠ 0`. Since `(exp k − 1)/k` tends to one, `k/h` tends
to `1/z`.

-/

theorem logSlope (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.log z⁻¹ z :=
  Complex.hasDerivAt_log hz

/-!
Workshop. Test the rule `Log(uv) = Log u + Log v` at `u = v = −1`.

Hint. Determine the principal argument before adding the two angles.

Solution. The product is one, with logarithm zero. Each factor has
logarithm `πi`. Their sum is `2πi`, which is nonzero. The missing whole
turn explains why local differentiation cannot justify this global rule.

-/

theorem logProductFailure :
    Complex.log ((-1 : ℂ) * -1) ≠ Complex.log (-1) + Complex.log (-1) := by
  rw [neg_mul_neg, one_mul, Complex.log_one, Complex.log_neg_one, ← two_mul,
    ← mul_assoc]
  exact Complex.two_pi_I_ne_zero.symm

/-!
## 19. The Cayley map in both directions

[Page 32](books/ComplexPlane.pdf#page=32)

Scope. We now use division in the full complex field. The forward
formula excludes `−i` and the inverse formula excludes `1`.

For `T(z) = (z − i)/(z + i)` the condition `‖T(z)‖ < 1` compares two
distances. The input should be closer to `i` than to `−i`. The real axis
is their perpendicular bisector. We also want to know whether any part
of the open disc is missed.

Lemma. For every complex `z` the squared distance to `−i` minus the
squared distance to `i` equals `4 Im z`.

Proof. Write `z = x + iy`. Subtract `x² + (y − 1)²` from
`x² + (y + 1)²`. The copies of `x²` cancel and the difference of the
remaining squares factors as `2·2y`.

-/

theorem complexGap (z : ℂ) :
    ‖z + Complex.I‖ ^ 2 - ‖z - Complex.I‖ ^ 2 = 4 * z.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

/-!
Theorem. For `z ≠ −i` the point `T(z)` lies in the open unit disc
exactly when `Im z > 0`.

Proof. The denominator has positive norm. The norm of the quotient
is below one exactly when `‖z − i‖ < ‖z + i‖`. Both lengths are
nonnegative, so we can compare their squares instead. The lemma gives
the equivalent strict inequality `4 Im z > 0`.

-/

theorem cayleyDisc (z : ℂ) (hz : z + Complex.I ≠ 0) :
    ‖(z - Complex.I) / (z + Complex.I)‖ < 1 ↔ 0 < z.im := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hz)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith [complexGap z]

/-!
Exercise. Given `‖w‖ < 1`, construct a point in the upper half-plane
that maps to `w`.

Hint. Group the terms containing `z` in `w(z+i) = z−i`. Check the two
denominators separately.

Solution. Since `w ≠ 1` we may set `z = i(1+w)/(1−w)`.
Now `(z+i)(1−w) = 2i`, so `z+i` cannot be zero. Subtracting instead
gives `(z−i)(1−w) = 2iw`. Dividing these identities yields `T(z) = w`.
The preceding theorem places this point strictly above the real axis.

-/

theorem cayleyOnto (w : ℂ) (hw : ‖w‖ < 1) :
    ∃ z : ℂ, 0 < z.im ∧ (z - Complex.I) / (z + Complex.I) = w := by
  have h : 1 - w ≠ 0 := sub_ne_zero.mpr (by
    intro e
    rw [← e, norm_one] at hw
    exact (lt_irrefl _) hw)
  let z := Complex.I * (1 + w) / (1 - w)
  have aux : (z + Complex.I) * (1 - w) = 2 * Complex.I := by
    unfold z
    rw [add_mul, div_mul_cancel₀ _ h]
    ring
  have hz : z + Complex.I ≠ 0 := by
    intro e
    rw [e, zero_mul] at aux
    exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) aux.symm
  have e : (z - Complex.I) / (z + Complex.I) = w := by
    apply (div_eq_iff hz).mpr
    unfold z
    field_simp
    ring
  exact ⟨z, (cayleyDisc z hz).mp (e.symm ▸ hw), e⟩

/-!
## 20. The exact disc of convergence

[Page 33](books/ComplexPlane.pdf#page=33)

Scope. The ratio is an arbitrary complex number. We decide convergence
at each point, including every point of the boundary. The result asserts
no common rate of convergence on the entire open disc.

For a complex sequence of terms `aₙ`, `HasSum a S` says that sums over
finite sets eventually stay as close to `S` as desired once they contain
a sufficiently large fixed finite set. The word `Summable` asserts that
such an `S` exists. Absolute convergence ensures this form of summation,
because the norms of all omitted terms bound every possible tail.

Theorem. For `‖z‖ < 1` the geometric series starting at exponent zero
sums to `1/(1−z)`.

Proof. Put `r = ‖z‖`. The case `r = 0` leaves only the first term.
For `0 < r < 1` write `1/r = 1 + u` with `u > 0`. The binomial expansion
gives `rⁿ ≤ 1/(1+nu)`, which tends to zero. A finite tail beginning
at or beyond `n` has norm at most `rⁿ/(1−r)` by comparison with the
real geometric sum. For the first `n` terms multiplication by `1−z`
telescopes to `1−zⁿ`. Their limit is the stated reciprocal. The tail
bound gives the same limit for all finite supersets of this initial segment.

-/

theorem wholeDiscSeries (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ :=
  hasSum_geometric_of_norm_lt_one hz

/-!
Corollary. The series of powers is summable exactly when `‖z‖ < 1`.

Proof. The theorem supplies sufficiency. If the sums converge, consecutive
initial sums approach the same limit, so their difference `zⁿ` must
approach zero. For `‖z‖ ≥ 1` its norm is `‖z‖ⁿ ≥ 1` for every exponent.
This contradicts convergence to zero.

-/

theorem seriesCriterion (z : ℂ) :
    Summable (fun n : ℕ => z ^ n) ↔ ‖z‖ < 1 :=
  summable_geometric_iff_norm_lt_one

/-!
Exercise. Decide whether a point on the unit circle can yield a convergent
geometric series.

Hint. Apply the strict inequality in the criterion, even for a rotating ratio.

Solution. On the boundary the criterion would require `1 < 1`. Rotation
can cancel some blocks of terms, yet every individual term still has norm one.

-/

theorem boundarySeries (z : ℂ) (hz : ‖z‖ = 1) :
    ¬Summable (fun n : ℕ => z ^ n) := by
  rw [seriesCriterion, hz]
  exact lt_irrefl _

/-!
Workshop. Sum the powers of `i/2`, starting with the constant term.

Hint. Multiply numerator and denominator of the reciprocal by `1 + i/2`.

Solution. The norm of the ratio is one half. The theorem applies, giving
`1/(1−i/2)`. The conjugate product in the denominator is `1 + 1/4 = 5/4`.
After multiplying both numerator and denominator by four, the answer
is `(4 + 2i)/5`.

-/

theorem imaginaryRatio :
    HasSum (fun n : ℕ => (Complex.I / 2) ^ n) ((4 + 2 * Complex.I) / 5) := by
  have upper : ‖Complex.I / 2‖ < 1 := by
    rw [norm_div, Complex.norm_I, Complex.norm_two]
    norm_num
  have value : (1 - Complex.I / 2)⁻¹ = (4 + 2 * Complex.I) / 5 := by
    apply inv_eq_of_mul_eq_one_right
    calc
      _ = (4 - Complex.I ^ 2) / 5 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [← value]
  exact wholeDiscSeries _ upper

/-!
## 21. Integrating Laurent monomials

[Page 35](books/ComplexPlane.pdf#page=35)

Scope. All circles have positive radius and are traversed once anticlockwise.
We integrate individual integer powers with complex coefficients. Passing
to an infinite Laurent series would require a convergence argument.

Which term from lesson 7 survives a trip around a circle? Parametrize the
circle by `γ(t) = c + R exp(it)` for `0 ≤ t ≤ 2π`. In Lean, `Metric.sphere c R`
is the set of points at distance `R` from `c`. The notation `∮ z in C(c, R), g z`
means the integral of `g(γ(t)) γ′(t)` over this interval. Integrate the real
and imaginary parts separately. A bound `B` on the modulus of the integrand
along a path of length `L` gives an integral of modulus at most `BL`, by the
triangle inequality applied to the integral with respect to the path parameter.

Lemma. The integral of `1/(z−c)` around the circle is `2πi`, whatever its radius.

Proof. The velocity is `γ′(t) = i(γ(t)−c)`. Since `γ(t)−c` has modulus `R > 0`,
the product in the parameter integral reduces to `i`. Its integral over
an interval of length `2π` is `2πi`. The factor of `R` in the speed has
cancelled the reciprocal factor in the integrand.
-/

theorem simplePoleIntegral (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(c, R), (z - c)⁻¹) = 2 * Real.pi * Complex.I :=
  circleIntegral.integral_sub_center_inv c hR.ne'

/-!
Theorem. For any integer `n`, the integral of `a(z−c)ⁿ` is `2πia` when
`n = −1` and zero otherwise.

Proof. Pull out the constant `a`. The lemma handles exponent `−1`.
For every other integer the function `(z−c)^(n+1)/(n+1)` is a primitive
away from the centre. Its derivative along the path is the required
parameter integrand by the chain rule. The fundamental theorem of calculus
subtracts the two endpoint values, which coincide because the path closes.
-/

theorem laurentMoment (a c : ℂ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    (∮ z in C(c, R), a * (z - c) ^ n) =
      if n = -1 then a * (2 * Real.pi * Complex.I) else 0 := by
  rw [circleIntegral.integral_const_mul]
  split
  · subst n
    simp only [zpow_neg_one, simplePoleIntegral c hR]
  · rename_i hn
    rw [circleIntegral.integral_sub_zpow_of_ne hn, mul_zero]

/-!
Exercise. Can a single function `F` have derivative `1/(z−c)` at every
point of the circle, even if we impose no condition inside it?

Hint. Apply the chain rule to `F(γ(t))`.

Solution. Such a function would give a continuously differentiable
composition with derivative `γ′(t)/(γ(t)−c)`. The integral of this
derivative would vanish because the endpoint values agree. The lemma
gives `2πi ≠ 0` for exactly that integral, a contradiction.
-/

theorem noPolePrimitive (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ F : ℂ → ℂ, ∀ z ∈ Metric.sphere c R,
      HasDerivAt F (z - c)⁻¹ z := by
  rintro ⟨F, hF⟩
  have hz : (∮ z in C(c, R), (z - c)⁻¹) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le
      (fun z hz => (hF z hz).hasDerivWithinAt)
  rw [simplePoleIntegral c hR] at hz
  simp at hz

/-!
## 22. Cauchy’s integral formula

[Page 37](books/ComplexPlane.pdf#page=37)

Scope. The open disc `Metric.ball c R` consists of points with `|z−c| < R`.
The hypothesis `DiffContOnCl` means complex differentiability on this disc
and continuity on its closure. Evaluation points must lie strictly inside.

A function complex differentiable throughout an open set is called
holomorphic there. We first need to know why its integral around a disc
vanishes even when no primitive has been given.

Theorem. If `R > 0` and `f` is holomorphic on the disc and continuous on
the closed disc, its boundary integral is zero.

Proof. First take a triangle wholly inside. Join the side midpoints.
The four oriented boundary integrals sum to the original integral `J`
because shared edges cancel. Keep a triangle whose integral has modulus
at least `|J|/4`, and repeat. The nested closed triangles shrink to a
point `p`. At step `k` their diameter and perimeter are `D/2ᵏ` and `L/2ᵏ`,
where `D,L` are the original values.

Subtract `f(p) + f′(p)(z−p)`, whose integral vanishes by a polynomial
primitive. Given any `ε > 0`, differentiability bounds the remainder by
`ε|z−p|` near `p`. For large `k` we obtain `|J|/4ᵏ ≤ εDL/4ᵏ`. Thus `J = 0`.

Now integrate along the segment from `c` to `z` to define `F(z)`.
The triangle identity makes `F(z+h)−F(z)` the short segment integral
from `z` to `z+h`. After division by `h`, its difference from `f(z)` is at
most the maximum of `|f(u)−f(z)|` on that segment. This tends to zero.
Hence `F′ = f` and every smaller concentric circle has zero integral.
Let its radius increase to `R`. Uniform continuity on the compact closed
disc and uniform convergence of the velocities give the boundary result.
-/

theorem discIntegralZero {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) :
    (∮ z in C(c, R), f z) = 0 :=
  hf.circleIntegral_eq_zero hR.le

/-!
Theorem. For such a function and an interior point `w`, integrating
`f(z)/(z−w)` around the boundary gives `2πi f(w)`.

Proof. Split the quotient into `f(w)/(z−w)` and `g(z) = (f(z)−f(w))/(z−w)`.
Define `g(w) = f′(w)` to make `g` continuous. Its boundary integral vanishes
by the preceding triangle argument with one exceptional point. Indeed,
split any triangle containing `w` into triangles with that vertex. Cut off
each affected corner by a segment parallel to the opposite side. The
remaining quadrilateral splits into ordinary triangles. The small corner
integral tends to zero because `g` is bounded and its perimeter tends to zero.

For the first term expand `1/(z−w)` as the sum of `(w−c)ⁿ/(z−c)^(n+1)`
over `n ≥ 0`. After `N` terms the remainder has modulus at most
`qᴺ/(R(1−q))` where `q = |w−c|/R < 1`. Its integral therefore tends to zero.
Only the term `n = 0` contributes by lesson 21. Multiplying by `f(w)`
gives the claimed value.
-/

theorem cauchyFormula {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) (hw : w ∈ Metric.ball c R) :
    (∮ z in C(c, R), f z / (z - w)) = 2 * Real.pi * Complex.I * f w := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using hf.circleIntegral_sub_inv_smul hw

/-!
Workshop. Integrate `(z²+1)/(z−1)` around the circle of radius two centred
at zero.

Hint. Identify the point where the denominator vanishes. Check its
distance from the centre before evaluating the numerator.

Solution. The pole lies at distance one, strictly inside. The polynomial
`f(z) = z²+1` is holomorphic everywhere and `f(1) = 2`. Cauchy’s formula
gives `2πi · 2 = 4πi`. Evaluating at the centre instead would miss a factor
of two.
-/

theorem shiftedExample :
    (∮ z in C(0, 2), (z ^ 2 + 1) / (z - 1)) = 4 * Real.pi * Complex.I := by
  have h : Differentiable ℂ (fun z : ℂ => z ^ 2 + 1) :=
    (differentiable_id.pow 2).add_const 1
  have hw : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    norm_num
  rw [cauchyFormula h.diffContOnCl hw]
  ring

/-!
## 23. Circle averages and derivative bounds

[Page 39](books/ComplexPlane.pdf#page=39)

Scope. The hypotheses on the disc are those of lesson 22. The average
uses uniform angle. The derivative estimate uses only a boundary bound.

Theorem. The angular average of `f` on a circle of positive radius is
its value at the centre.

Proof. The average is the integral of `f(c + R exp(it))` from zero to
`2π`, divided by `2π`. In Cauchy’s formula set `w = c` and use the velocity
`i(z−c)` from lesson 21. Cancelling the denominator leaves `i` times the
angular integral. Divide by `2πi` to recover the average.
-/

theorem boundaryMean {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) :
    Real.circleAverage f c R = f c := by
  rw [Real.circleAverage_eq_circleIntegral hR.ne']
  exact hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)

/-!
Theorem. Integrating `f(z)/(z−c)²` around the boundary gives `2πi f′(c)`.

Proof. Write Cauchy’s formula at `c+h` and at `c`. Subtract and divide
by a nonzero `h` of modulus less than `R/2`. The factor multiplying
`f(z)` in the integral is now `1/((z−c−h)(z−c))`. It differs from
`1/(z−c)²` by `h/((z−c−h)(z−c)²)`, of modulus at most `2|h|/R³`.
Continuity bounds `|f|` on the circle. The error in the integral tends
to zero by the length bound. The other side tends to `2πi f′(c)`.
-/

theorem cauchyDerivative {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) :
    (∮ z in C(c, R), f z / (z - c) ^ 2) =
      2 * Real.pi * Complex.I * deriv f c := by
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_one] using
    hf.deriv_eq_smul_circleIntegral hR

/-!
Exercise. Assume `|f(z)| ≤ M` on the boundary. Prove `|f′(c)| ≤ M/R`.

Hint. Keep separate the two powers of the radius in the denominator
and the single power in the circumference.

Solution. The last integrand has modulus at most `M/R²` at each
boundary point. Its integral thus has modulus at most `2πR · M/R²`.
The derivative formula identifies the same modulus with `2π|f′(c)|`.
Cancel `2π` and simplify.
-/

theorem derivativeBound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball c R))
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  have hb (z) (hz : z ∈ Metric.sphere c R) :
      ‖f z / (z - c) ^ 2‖ ≤ M / R ^ 2 := by
    rw [norm_div, norm_pow, mem_sphere_iff_norm.mp hz]
    exact div_le_div_of_nonneg_right (hM z hz) (sq_nonneg _)
  have he := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    hR.le hb
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  rw [cauchyDerivative hR hf, smul_eq_mul, inv_mul_cancel_left₀ hn] at he
  refine he.trans_eq ?_
  field_simp

/-!
## 24. Liouville’s theorem and dense images

[Page 40](books/ComplexPlane.pdf#page=40)

Scope. An entire function is holomorphic on all of `ℂ`. A global bound
uses one constant everywhere. A separate bound for each disc would not
give the same conclusion.

Lemma. Every bounded entire function has derivative zero at every point.

Proof. Suppose `|f| ≤ M`. Fix a point `c` and suppose `d = |f′(c)| > 0`.
Use the freedom to draw a circle of radius `R = (M+1)/d`. This is positive
because `M ≥ |f(c)| ≥ 0`. Lesson 23 gives `dR ≤ M`, yet `dR = M+1`.
This contradiction forces `d = 0`.
-/

theorem boundedSlopeZero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) (c : ℂ) : deriv f c = 0 := by
  by_contra h
  have hd := norm_pos_iff.mpr h
  have hm := (norm_nonneg _).trans (hM c)
  have hR : 0 < (M + 1) / ‖deriv f c‖ := div_pos (by linarith) hd
  have e := derivativeBound (c := c) hR hf.diffContOnCl (fun z _ => hM z)
  have hbad := (le_div_iff₀ hR).mp e
  rw [mul_div_cancel₀ _ hd.ne'] at hbad
  linarith

/-!
Theorem. A bounded entire function is constant.

Proof. Join any two points `x,y` by the segment `x+t(y−x)` with
`0 ≤ t ≤ 1`. By the chain rule and the lemma the derivative along the
segment is zero. Apply the real mean value theorem separately to the
real and imaginary parts. Both have equal endpoint values, so `f(x) = f(y)`.
-/

theorem liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) (x y : ℂ) : f x = f y :=
  is_const_of_deriv_eq_zero hf (boundedSlopeZero hf hM) x y

/-!
Workshop. Suppose an entire function takes two distinct values. Show
that its image is dense in the plane. Given any target `a` and any
`r > 0`, find a reason some value lies within distance `r` of `a`.

Hint. If a whole open disc were missed, which reciprocal would be
bounded everywhere?

Solution. If every value were at least `r` from `a`, the function
`g(z) = 1/(f(z)−a)` would be entire since its denominator never vanishes.
It would satisfy `|g(z)| ≤ 1/r`. Liouville’s theorem would make `g`
constant. Taking reciprocals and adding `a` would then make `f` constant,
contrary to the two distinct values. The conclusion guarantees arbitrary
closeness to each target. It does not assert equality with the target.
-/

theorem denseEntireImage {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {x y : ℂ} (hne : f x ≠ f y) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z, ‖f z - a‖ < r := by
  by_contra! h
  have hg : Differentiable ℂ (fun z => (f z - a)⁻¹) :=
    (hf.sub_const a).inv (fun z => norm_pos_iff.mp (hr.trans_le (h z)))
  have hb (z) : ‖(f z - a)⁻¹‖ ≤ r⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hr (h z)
  exact hne (sub_left_inj.mp (inv_injective (liouville hg hb x y)))

/-!
[Verification and proof index](books/ComplexPlane.pdf#page=42)
-/

end MathBooks.ComplexPlane
