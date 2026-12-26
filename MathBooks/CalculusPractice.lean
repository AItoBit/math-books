import Std

namespace MathBooks.CalculusPractice

/-!
# Calculus II practice

Try the numbered problem on paper first. Each solution checks an argument with exact
arithmetic. For analytic questions, the text identifies the calculus step to supply
before running the algebra.

Year 1 · Semester 2 · 18 pages · [Open book](books/CalculusPractice.pdf#page=1)

 * [How to use this booklet · 2](books/CalculusPractice.pdf#page=2)
 * [Contents · 3](books/CalculusPractice.pdf#page=3)
-/

/-!
## 1. Vector spaces and projection

[Read page 4](books/CalculusPractice.pdf#page=4) · [Textbook](MathBooks/Calculus/?chapter=1)

Exercise 1.02. Replace the distinguished points by any two elements of the domain.
Check zero first. For the closure test, write a general linear combination and compare
its values at the two points. This saves separate proofs for addition and scaling.
-/

theorem zeroMatches {D : Type} (p q : D) :
    (fun _ : D => (0 : Rat)) p = (fun _ : D => (0 : Rat)) q := rfl

theorem matchingCombination {D : Type} (p q : D) (f g : D → Rat)
    (hf : f p = f q) (hg : g p = g q) (a b : Rat) :
    a * f p + b * g p = a * f q + b * g q := by
  rw [hf, hg]

/-!
## 2. Linear maps and matrices

[Read page 5](books/CalculusPractice.pdf#page=5) · [Textbook](MathBooks/Calculus/?chapter=2)

Exercise 2.10. If the outputs are cumulative totals, recover each entry after the
first by subtracting adjacent totals. Inverting in the first order proves that no
information was lost. Inverting in the other order proves that every target occurs.
-/

abbrev Triple := Rat × Rat × Rat

def totals (p : Triple) : Triple :=
  let (x, y, z) := p
  (x, x + y, x + y + z)

def differences (q : Triple) : Triple :=
  let (a, b, c) := q
  (a, b - a, c - b)

theorem undoTotals (p : Triple) : differences (totals p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [differences, totals]
  grind

theorem reachTotals (q : Triple) : totals (differences q) = q := by
  rcases q with ⟨a, b, c⟩
  simp [differences, totals]
  grind

/-!
## 3. Determinants and systems

[Read page 6](books/CalculusPractice.pdf#page=6) · [Textbook](MathBooks/Calculus/?chapter=3)

Exercise 3.07. Start with two copies of the identity matrix. Doubling a two by two
matrix doubles both rows. Its determinant therefore scales by four, whereas adding
the two original determinants gives only two.
-/

def determinant (a b c d : Int) := a * d - b * c

theorem determinantNotAdditive :
    determinant (1+1) (0+0) (0+0) (1+1) ≠
      determinant 1 0 0 1 + determinant 1 0 0 1 := by
  decide

/-!
## 4. Eigenvectors and similarity

[Read page 7](books/CalculusPractice.pdf#page=7) · [Textbook](MathBooks/Calculus/?chapter=4)

Exercise 4.05. Look at a single coordinate of the proposed common eigenvector.
Each operator acts by its own scalar on that coordinate. The proof holds for every
index, so it also works for an arbitrary number of coordinates.
-/

theorem sharedDirection {ι : Type} (v s t : ι → Rat) (a b c d : Rat)
    (hs : ∀ i, s i = a * v i) (ht : ∀ i, t i = b * v i) :
    (fun i => c * s i + d * t i) = (fun i => (c * a + d * b) * v i) := by
  funext i
  rw [hs, ht]
  grind

/-!
## 5. Symmetry and quadratic forms

[Read page 8](books/CalculusPractice.pdf#page=8) · [Textbook](MathBooks/Calculus/?chapter=5)

Exercise 5.04. Moving two maps across a pairing reverses their order. The
commutation hypothesis restores it in the last step. This argument uses only
equalities, so the pairing can take values in any type, including complex numbers.
-/

theorem symmetricProduct {V K : Type} (pair : V → V → K) (S T : V → V)
    (symS : ∀ x y, pair (S x) y = pair x (S y))
    (symT : ∀ x y, pair (T x) y = pair x (T y))
    (commute : ∀ x, T (S x) = S (T x)) (x y : V) :
    pair (S (T x)) y = pair x (S (T y)) := by
  rw [symS, symT, commute]

/-!
## 6. Linear differential equations

[Read page 9](books/CalculusPractice.pdf#page=9) · [Textbook](MathBooks/Calculus/?chapter=6)

Exercise 6.12. Differentiate $`P(t)=(3t^2-1)/2` twice to obtain $`3t` and $`3`.
The substitution below tests the differential equation for every rational argument.
The value at one fixes the normalization, which the homogeneous equation alone
cannot determine.
-/

def legendreTwo (t : Rat) := (3 * t^2 - 1) / 2

theorem legendreSubstitution (t : Rat) :
    (1 - t^2) * 3 - 2 * t * (3 * t) + 6 * legendreTwo t = 0 ∧ legendreTwo 1 = 1 := by
  unfold legendreTwo
  grind

/-!
## 7. Linear systems and fixed points

[Read page 10](books/CalculusPractice.pdf#page=10) · [Textbook](MathBooks/Calculus/?chapter=7)

Exercise 7.09. In one dimension let the linear map be multiplication by $`k`.
After differentiating the exponential ansatz, replace its common exponential
factor by $`e`. Only the reverse implication needs the fact that this factor
never vanishes.
-/

theorem exponentialInput (e a k b c : Rat) (positiveFactor : e ≠ 0) :
    a * e * b = k * (e * b) + e * c ↔ a * b - k * b = c := by
  constructor
  · intro h
    have product : e * (a * b - k * b - c) = 0 := by grind
    have := (Rat.mul_eq_zero.mp product).resolve_left positiveFactor
    grind
  · intro h
    rw [← h]
    grind

/-!
## 8. Differentiation in several variables

[Read page 11](books/CalculusPractice.pdf#page=11) · [Textbook](MathBooks/Calculus/?chapter=8)

Exercise 8.05. For a displacement $`(h,k,l)`, expand the change of the quadratic
field. The coefficients of the terms linear in the displacement give the gradient
$`(2x,-2y,4z)`. Every remaining term contains two factors of the displacement.
-/

def fieldValue (x y z : Rat) := x^2 - y^2 + 2 * z^2

theorem fieldIncrement (x y z h k l : Rat) :
    fieldValue (x+h) (y+k) (z+l) - fieldValue x y z =
      (2*x*h - 2*y*k + 4*z*l) + fieldValue h k l := by
  unfold fieldValue
  grind

/-!
## 9. Waves, constraints and extrema

[Read page 12](books/CalculusPractice.pdf#page=12) · [Textbook](MathBooks/Calculus/?chapter=9)

Exercise 9.09. On the line $`x+y=1`, completing the square gives an upper bound
of one quarter. The midpoint attains it. To see the opposite behavior, prescribe a
positive depth $`d` and take $`x=1+d`, $`y=-d`. Their product lies below $`-d`.
-/

theorem nonnegativeSquare (r : Rat) : 0 ≤ r^2 := by
  rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with h | h
  · have := Rat.mul_nonneg h h
    grind
  · have hn : 0 ≤ -r := by grind
    have := Rat.mul_nonneg hn hn
    grind

theorem productMaximum (x y : Rat) (line : x + y = 1) :
    4 * (x * y) ≤ 1 ∧ (4 * (x * y) = 1 ↔ x = y) := by
  have sq := nonnegativeSquare (x - y)
  have identity : 4 * (x * y) + (x - y)^2 = 1 := by
    calc
      _ = (x + y)^2 := by grind
      _ = 1 := by rw [line]; decide
  have only : (x - y)^2 = 0 → x = y := by grind
  grind

theorem productBelow (d : Rat) (hd : 0 < d) :
    ∃ x y : Rat, x + y = 1 ∧ x * y < -d := by
  refine ⟨1 + d, -d, ?_, ?_⟩
  · grind
  · have pos := Rat.mul_pos hd hd
    have identity : (1 + d) * (-d) = -d - d*d := by grind
    rw [identity]
    grind

/-!
## 10. Line integrals and potentials

[Read page 13](books/CalculusPractice.pdf#page=13) · [Textbook](MathBooks/Calculus/?chapter=10)

Exercise 10.04. Integrate the first component in $`x` to get $`x^2y` plus a
function of $`y,z`. The other components determine the missing term $`yz`.
The endpoint formula reduces the work to two evaluations and one subtraction.
-/

def potential (x y z : Rat) := x^2 * y + y * z

theorem segmentWork : potential 3 4 1 - potential 1 0 2 = 40 := by
  unfold potential
  grind

/-!
## 11. Multiple integrals and area

[Read page 14](books/CalculusPractice.pdf#page=14) · [Textbook](MathBooks/Calculus/?chapter=11)

Exercise 11.04. Split the integrand into two products of one-variable functions.
On the unit interval the first and second moments of length are one half and
one third. Substitution gives two equal contributions of one sixth.
-/

theorem symmetricSplit (x y : Rat) : x * y * (x + y) = x^2 * y + x * y^2 := by
  grind

theorem symmetricMoment :
    (1/3 : Rat) * (1/2) + (1/2) * (1/3) = 1/3 := by grind

/-!
## 12. Surface area, flux and orientation

[Read page 15](books/CalculusPractice.pdf#page=15) · [Textbook](MathBooks/Calculus/?chapter=12)

Exercise 12.03. The parameter derivatives are $`(1,1,0)` and $`(1,-1,8v)`.
Find the oriented normal first. Its squared length is $`4+128v^2`, so the area
factor is the positive square root of this expression. Interchanging the tangents
changes the sign of the normal and preserves this area.
-/

def cross (u v : Triple) : Triple :=
  let (a,b,c) := u
  let (x,y,z) := v
  (b*z - c*y, c*x - a*z, a*y - b*x)

def lengthSquared (u : Triple) : Rat :=
  let (x,y,z) := u
  x^2 + y^2 + z^2

theorem patchNormal (v : Rat) :
    cross (1,1,0) (1,-1,8*v) = (8*v, -8*v, -2) := by
  simp [cross]
  grind

theorem patchScale (v : Rat) :
    lengthSquared (cross (1,1,0) (1,-1,8*v)) = 4 + 128*v^2 := by
  rw [patchNormal]
  unfold lengthSquared
  grind

/-!
## 13. Events and probability

[Read page 16](books/CalculusPractice.pdf#page=16) · [Textbook](MathBooks/Calculus/?chapter=13)

Exercise 13.12. Stop after a finite number of trials. Split the first trial into
success and failure. On a failure, the remaining trials repeat the same problem.
The residual mass is exactly the chance of failing every time. The infinite case
then uses convergence of the geometric tail for positive success probability.
-/

def successBy (p : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => p + (1-p) * successBy p n

theorem remainingMass (p : Rat) (n : Nat) :
    successBy p n + (1-p)^n = 1 := by
  induction n with
  | zero => simp [successBy]; grind
  | succ n ih =>
    rw [successBy, Rat.pow_succ]
    have prev : successBy p n = 1 - (1-p)^n := by grind
    rw [prev]
    grind

/-!
## 14. Distributions and variability

[Read page 17](books/CalculusPractice.pdf#page=17) · [Textbook](MathBooks/Calculus/?chapter=14)

Exercise 14.06. Pair opposite faces of a fair die. Each pair sums to seven, so
the mean is seven halves. For the variance, square the six distances from this
mean before averaging. Rational arithmetic preserves the exact denominator.
-/

def dieAverage (f : Rat → Rat) : Rat :=
  (f 1 + f 2 + f 3 + f 4 + f 5 + f 6) / 6

theorem fairDie :
    dieAverage id = 7/2 ∧ dieAverage (fun x => (x - 7/2)^2) = 35/12 := by
  dsimp [dieAverage]
  grind

/-!
## 15. Interpolation and quadrature

[Read page 18](books/CalculusPractice.pdf#page=18) · [Textbook](MathBooks/Calculus/?chapter=15)

Exercise 15.04. The two middle nodes are roots, suggesting a polynomial with
factors $`x-2` and $`x-3`. The outside nodes both give the product two.
Halve the product and check the four values. An affine function with the two
prescribed roots would vanish everywhere, proving minimality.
-/

def interpolant (x : Rat) := (x - 2) * (x - 3) / 2

theorem fourSamples :
    interpolant 1 = 1 ∧ interpolant 2 = 0 ∧ interpolant 3 = 0 ∧ interpolant 4 = 1 := by
  unfold interpolant
  grind

theorem noAffineFit (a b : Rat) (left : 2*a + b = 0) (right : 3*a + b = 0) :
    a + b ≠ 1 := by
  grind

end MathBooks.CalculusPractice
