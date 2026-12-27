import Std
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.PartitionOfUnity

set_option doc.verso.suggestions false

namespace MathBooks.Manifolds

/-!
# Analysis on Manifolds

[Open book](books/Manifolds.pdf#page=1) · [Reading routes](books/Manifolds.pdf#page=2)

How does an orientation change what we measure? A moving point traces a
wire. Its length stays the same on the return journey, but the work done
by a fixed force changes sign. Follow that distinction from a single edge
to an integral over a parametrized surface.

Route. Lessons 1 to 14 build small models from definitions. Lessons 15 to 23
develop real analysis and geometry in 41 units. Lessons 24 to 26 cover
periods, varying metrics and the Stokes formula for a surface patch.
Start at lesson 15 for the analysis course. Use lesson 4 before unit 9,
lessons 6 and 7 before unit 28, and lesson 9 before unit 37.

Prerequisites. We assume elementary algebra and one-variable calculus.
The opening pages of the PDF collect notation and the analysis results
used as inputs. Here `Rat` means the rational field, `.1` and `.2` select
coordinates, and `∀` means for every choice of the following arguments.
A chart on a patch uses the points of that patch as its source.
-/

/-!
## 1. Changing coordinates

[Page 8](books/Manifolds.pdf#page=8)

Three charts describe the same patch. Can a detour through the middle chart change the final coordinate?

Scope. All charts in a transition share one patch. We study the inverse laws
before imposing any continuity or differentiability conditions.

A chart gives each point a coordinate and recovers the point from it.
The transition from `A` to `B` first reads a coordinate with the inverse
of `A` and then writes the point in `B`.
-/

structure Chart (P U : Type) where
  write : P → U
  read : U → P
  recover : ∀ p, read (write p) = p
  encode : ∀ u, write (read u) = u

variable {P U V W : Type}

def change (A : Chart P U) (B : Chart P V) (x : U) : V :=
  B.write (A.read x)

/-!
Lemma. Equal coordinates in a chart imply equal points.

Proof. Apply the reading map to the equality. Reading each written coordinate
recovers its own point, so the two sides become the original points.
-/

theorem chartSeparates (A : Chart P U) {p q : P}
    (h : A.write p = A.write q) : p = q := by
  have eq := congrArg A.read h
  rwa [A.recover, A.recover] at eq

/-!
Theorem. Changing from `A` to `B` and then to `C` gives the direct transition.

Proof. In the composite, `B` writes the point read by `A` and immediately reads
it back. The recovery law removes those two operations. What remains is the
coordinate of the same point in `C`.
-/

theorem transitionLaw (A : Chart P U) (B : Chart P V) (C : Chart P W) (x : U) :
    change B C (change A B x) = change A C x := by
  unfold change
  rw [B.recover]

/-!
Exercise. Prove that changing coordinates twice in opposite directions fixes
every coordinate, including one given without an underlying point.

Hint. Which of the two inverse laws acts on a coordinate?

Solution. The transition law reduces the trip to a change from `A` to itself.
Reading and rewriting an arbitrary coordinate fixes it by the encoding law.
-/

theorem roundTrip (A : Chart P U) (B : Chart P V) (x : U) :
    change B A (change A B x) = x := by
  rw [transitionLaw]
  exact A.encode x

/-!
The inverse laws recover points. To track a whole neighborhood, we need to know which sets are open.
-/

/-!
## 2. Transporting open sets

[Page 10](books/Manifolds.pdf#page=10)

If a target coordinate lies in an open set, which starting coordinates land there after the change of chart?

Scope. We use the open set definition of continuity for arbitrary topologies.
A set of points of type `U` is a predicate `U → Prop`.

An open family contains the whole space and is closed under binary intersections
and arbitrary unions. Taking the empty family in the union rule produces the
empty set. For a map `f`, the inverse image of a predicate `s` is the predicate
`fun x => s (f x)`.
-/

structure Top (U : Type) where
  isOpen : (U → Prop) → Prop
  whole : isOpen (fun _ => True)
  inter : ∀ s t, isOpen s → isOpen t → isOpen (fun x => s x ∧ t x)
  unions : ∀ (I : Type) (s : I → U → Prop),
    (∀ i, isOpen (s i)) → isOpen (fun x => ∃ i, s i x)

def Continuous (X : Top U) (Y : Top V) (f : U → V) : Prop :=
  ∀ s, Y.isOpen s → X.isOpen (fun x => s (f x))

/-!
Lemma. A constant function is continuous.

Proof. For an open set containing the value, every point maps into the set.
Otherwise the inverse image is empty, the union of a family indexed by the
empty type. In each case the corresponding topology rule proves openness.
-/

theorem constantContinuous (X : Top U) (Y : Top V) (v : V) :
    Continuous X Y (fun _ => v) := by
  intro s _
  by_cases h : s v
  · simpa [h] using X.whole
  · have e := X.unions Empty (fun _ _ => True) (fun _ => X.whole)
    have ne : ¬∃ _ : Empty, True := fun ⟨i, _⟩ => nomatch i
    simpa [h, ne] using e

/-!
Theorem. Continuous maps compose.

Proof. Pull an open set in the final space back along the second map. Its
openness in the middle space allows a second pullback along the first map.
The resulting membership test is precisely the test for the composite.
-/

theorem continuousComposite (X : Top U) (Y : Top V) (Z : Top W)
    (f : U → V) (g : V → W) (hf : Continuous X Y f) (hg : Continuous Y Z g) :
    Continuous X Z (fun x => g (f x)) := by
  intro s hs
  exact hf _ (hg s hs)

/-!
Workshop. Suppose reading in `A` and writing in `B` are continuous. Prove that
the transition from `A` to `B` preserves openness by inverse image.

Hint. Identify the topology on the patch in the middle.

Solution. The patch lies between the coordinate spaces. Compose the two
continuous maps through that patch, with the reading map first.
-/

theorem continuousTransition (X : Top U) (S : Top P) (Y : Top V)
    (A : Chart P U) (B : Chart P V) (ha : Continuous X S A.read)
    (hb : Continuous S Y B.write) : Continuous X Y (change A B) :=
  continuousComposite X S Y A.read B.write ha hb

/-!
We pulled a set back through a map. For a slope, the target set will be a short interval about a proposed derivative.
-/

/-!
## 3. A derivative from a continuous slope

[Page 12](books/Manifolds.pdf#page=12)

The difference quotient for the square function is undefined at zero increment. What value fills the gap continuously?

Scope. Limits here run through the rational numbers. The proof uses the
order on this field and requires no completeness assumption.

A slope function `q` at `a` factors the increment as `f(a+h) − f(a) = h q(h)`.
We require `q` to be continuous at zero with value `d`. Thus the quotient at
a nonzero increment has a specified continuous extension across zero.
The two inequalities in the definition express absolute error below `ε`.
-/

def AtZero (q : Rat → Rat) (d : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, -δ < h → h < δ → -ε < q h - d ∧ q h - d < ε

def Derivative (f : Rat → Rat) (a d : Rat) : Prop :=
  ∃ q : Rat → Rat, q 0 = d ∧ AtZero q d ∧
    ∀ h, f (a + h) - f a = h * q h

/-!
Example. An affine function `x ↦ m x + b` has derivative `m` at every point.

Proof. Use the constant slope `m`. Its error is zero on every interval, so
radius one works for any positive tolerance. Subtracting the starting value
cancels the offset and leaves the increment times `m`.
-/

theorem affineDerivative (m b a : Rat) :
    Derivative (fun x => m * x + b) a m := by
  refine ⟨fun _ => m, rfl, ?_, ?_⟩
  · intro ε hε
    exact ⟨1, by decide, by intros; constructor <;> grind⟩
  · intro h
    grind

/-!
Theorem. The function `x ↦ x²` has derivative `2a` at `a`.

Proof. Expanding the square gives an increment of `h(2a+h)`. The slope
`2a+h` has value `2a` at zero and its error is exactly `h`. Taking the
radius equal to the tolerance verifies both strict inequalities.
-/

theorem squareDerivative (a : Rat) :
    Derivative (fun x => x * x) a (2 * a) := by
  refine ⟨fun h => 2 * a + h, by grind, ?_, ?_⟩
  · intro ε hε
    exact ⟨ε, hε, by intros; constructor <;> grind⟩
  · intro h
    grind

/-!
Exercise. Show that a derivative also gives an ordinary error estimate
`−ε h < f(a+h) − f(a) − h d < ε h` for sufficiently small positive `h`.

Hint. Positivity determines the direction of both inequalities.

Solution. Choose the radius supplied by the slope limit. A positive increment
below that radius lies above its negative. Multiply the slope bounds by the
increment and use the exact factorization to rewrite the error.
-/

theorem rightError (f : Rat → Rat) (a d : Rat) (hd : Derivative f a d)
    (ε : Rat) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, 0 < h → h < δ →
      -ε * h < f (a + h) - f a - h * d ∧
      f (a + h) - f a - h * d < ε * h := by
  obtain ⟨q, _, lim, fac⟩ := hd
  obtain ⟨δ, pos, near⟩ := lim ε he
  refine ⟨δ, pos, ?_⟩
  intro h hp hs
  obtain ⟨l, r⟩ := near h (by grind) hs
  rw [fac]
  have low := Rat.mul_lt_mul_of_pos_right l hp
  have high := Rat.mul_lt_mul_of_pos_right r hp
  constructor <;> grind

/-!
Theorem. At a fixed input a function on the rationals has at most
one derivative value.

Proof. Suppose two values are ordered strictly. Use half their gap as
tolerance in both slope tests. Take a positive increment smaller than
both radii. Its two factorizations give the same slope by cancellation.
This common slope would be strictly below and strictly above the midpoint.
Interchanging the two candidates also rules out the opposite strict order.
-/

theorem derivativeUnique (f : Rat → Rat) (a d e : Rat)
    (hd : Derivative f a d) (he : Derivative f a e) : d = e := by
  have order : ∀ u v, Derivative f a u → Derivative f a v → ¬u < v := by
    intro u v hu hv lt
    obtain ⟨p, _, lp, fp⟩ := hu
    obtain ⟨q, _, lq, fq⟩ := hv
    let ε := (v - u) / 2
    have two : (0 : Rat) < 2 := by decide
    have pos : 0 < ε := (Rat.lt_div_iff two).mpr (by grind)
    have twice : ε * 2 = v - u := Rat.div_mul_cancel (by decide)
    obtain ⟨δ, hd', ep⟩ := lp ε pos
    obtain ⟨η, he', eq⟩ := lq ε pos
    have small : ∃ t : Rat, 0 < t ∧ t < δ ∧ t < η := by
      by_cases h : δ ≤ η
      · have h₁ : 0 < δ / 2 := (Rat.lt_div_iff two).mpr (by grind)
        have h₂ : δ / 2 < δ := (Rat.div_lt_iff two).mpr (by grind)
        exact ⟨δ / 2, h₁, h₂, by grind⟩
      · have h₁ : 0 < η / 2 := (Rat.lt_div_iff two).mpr (by grind)
        have h₂ : η / 2 < η := (Rat.div_lt_iff two).mpr (by grind)
        exact ⟨η / 2, h₁, by grind, h₂⟩
    obtain ⟨t, ht, hδ, hη⟩ := small
    have upper := (ep t (by grind) hδ).2
    have lower := (eq t (by grind) hη).1
    have same := (fp t).symm.trans (fq t)
    have less : p t < q t := by grind
    have strict := Rat.mul_lt_mul_of_pos_right less ht
    grind
  have h := order d e hd he
  have k := order e d he hd
  grind

/-!
Now let both coordinates move. Restricting the level function to a line brings us back to a single increment.
-/

/-!
## 4. Recovering a tangent from two coordinates

[Page 15](books/Manifolds.pdf#page=15)

A line through a point of the parabola may leave the curve immediately. How can its first-order departure still vanish?

Scope. We compute derivatives along straight lines for the graph `y = x²`.
A tangent direction here means a direction where the defining function
has zero directional derivative.

Write `F(x,y) = y − x²`. For a point `p` and direction `v`, substitute
`p + h v` into `F` and take a one variable derivative at zero.
-/

abbrev Plane := Rat × Rat

def along (p v : Plane) (h : Rat) : Plane :=
  (p.1 + h * v.1, p.2 + h * v.2)

def level (p : Plane) : Rat := p.2 - p.1 * p.1

def normal (p v : Plane) : Rat := v.2 - 2 * p.1 * v.1

/-!
Lemma. The increment of the level function has a linear part with coefficient
`normal p v` and an exact quadratic remainder `−h² v₁²`.

Proof. Expand the first coordinate squared. The constant square and the old
second coordinate cancel on subtraction. Group the two mixed products with
the second coordinate increment and factor out one power of `h`.
-/

theorem increment (p v : Plane) (h : Rat) :
    level (along p v h) - level p =
      h * (normal p v - h * (v.1 * v.1)) := by
  simp only [level, along, normal]
  grind

/-!
Theorem. In the direction `(1,m)` the derivative of the level function is
`m − 2p₁`.

Proof. The increment lemma gives slope `m − 2p₁ − h`. At zero its value is
the proposed derivative. Its error has the opposite sign to the increment
and the same size, so radius `ε` again suffices.
-/

theorem graphDerivative (p : Plane) (m : Rat) :
    Derivative (fun t => level (along p (1,m) t)) 0 (m - 2 * p.1) := by
  refine ⟨fun h => m - 2 * p.1 - h, by grind, ?_, ?_⟩
  · intro ε hε
    exact ⟨ε, hε, by intros; constructor <;> grind⟩
  · intro h
    simp only [level, along]
    grind

/-!
Exercise. At the point `(a,a²)`, find the unique slope with vanishing
linear coefficient among directions whose first coordinate is one.

Hint. Keep the second coordinate unknown in the normal functional.

Solution. The equation reduces to `m − 2a = 0`. Adding `2a` forces the only
possible value, and substituting it cancels both terms.
-/

theorem tangentSlope (a m : Rat) :
    normal (a,a*a) (1,m) = 0 ↔ m = 2 * a := by
  simp only [normal]
  constructor <;> grind

/-!
Workshop. Prove that the derivative along the line through (a,a²) with
velocity (1,m) is zero exactly when m equals 2a.

Hint. Knowing one derivative value does not by itself exclude another.

Solution. The graph calculation supplies the derivative m − 2a.
Uniqueness forces this number to equal zero if zero is a derivative.
Conversely, setting m equal to 2a makes the computed value vanish.
The direction still has horizontal speed one, so this is a genuine tangent.
-/

theorem tangentCriterion (a m : Rat) :
    Derivative (fun t => level (along (a,a*a) (1,m) t)) 0 0 ↔
      m = 2 * a := by
  have d := graphDerivative (a,a*a) m
  constructor
  · intro h
    have eq := derivativeUnique _ _ _ _ d h
    change m - 2 * a = 0 at eq
    grind
  · intro h
    have eq : m - 2 * a = 0 := by grind
    change Derivative _ _ (m - 2 * a) at d
    rw [eq] at d
    exact d

/-!
The level function measures vertical displacement from the graph. Use that displacement as a new coordinate.
-/

/-!
## 5. Straightening a level set

[Page 18](books/Manifolds.pdf#page=18)

Can one change of coordinates turn the entire parabola into an axis and still let us recover every point of the plane?

Scope. This graph has a global polynomial change of coordinates. We can
construct both maps directly without a general inverse function theorem.

The new vertical coordinate is the signed vertical displacement from the
graph. The inverse adds the height of the graph back at the same abscissa.
-/

def flatten (p : Plane) : Plane := (p.1, level p)
def liftPoint (u : Plane) : Plane := (u.1, u.2 + u.1 * u.1)

/-!
Lemma. Flattening and lifting are inverse in both orders.

Proof. The horizontal coordinate never changes. The vertical coordinate
loses and regains the same square, or gains and loses it. Pair equality
then follows coordinate by coordinate.
-/

theorem inversePair (p : Plane) :
    liftPoint (flatten p) = p ∧ flatten (liftPoint p) = p := by
  obtain ⟨x,y⟩ := p
  simp [liftPoint, flatten, level]

def graphChart : Chart Plane Plane where
  write := flatten
  read := liftPoint
  recover p := (inversePair p).1
  encode p := (inversePair p).2

/-!
Theorem. A point lies on the zero level exactly when it is the lift of
a point on the horizontal axis.

Proof. For a point on the zero level use its own first coordinate as the
parameter. Its equation identifies its height with the square of that
parameter. Conversely the lift of any axis point has just that height.
-/

theorem parametrization (p : Plane) :
    level p = 0 ↔ ∃ x : Rat, p = liftPoint (x,0) := by
  constructor
  · intro hp
    refine ⟨p.1, ?_⟩
    apply Prod.ext
    · rfl
    · simp only [level, liftPoint] at *
      grind
  · rintro ⟨x, rfl⟩
    simp only [liftPoint, level]
    grind

/-!
Workshop. Prove that the parameter on the horizontal axis is unique.

Hint. Recover a parameter without taking a square root.

Solution. Project the equality of lifted points onto their first coordinates.
This recovers the parameters themselves and works even at the vertex.
-/

theorem parameterUnique (x y : Rat)
    (h : liftPoint (x,0) = liftPoint (y,0)) : x = y :=
  congrArg Prod.fst h

/-!
The graph chart changes heights by a square. To isolate the effect of a change of coordinates on area, we next study linear maps.
-/

/-!
## 6. Oriented area and linear substitution

[Page 20](books/Manifolds.pdf#page=20)

A shear turns a rectangle into a slanted parallelogram. Why does its signed area stay the same?

Scope. We prove the signed Jacobian rule for linear coordinate changes in
two dimensions. The vectors may be dependent.

An ordered pair `u,v` spans a parallelogram of signed area `u₁v₂ − u₂v₁`.
A matrix is stored by rows. Its determinant uses the same alternating
expression on the rows.
-/

abbrev Matrix := Plane × Plane

def area (u v : Plane) : Rat := u.1 * v.2 - u.2 * v.1
def dot (u v : Plane) : Rat := u.1 * v.1 + u.2 * v.2
def act (A : Matrix) (v : Plane) : Plane := (dot A.1 v, dot A.2 v)
def det (A : Matrix) : Rat := area A.1 A.2

/-!
Lemma. Interchanging the ordered vectors reverses the sign of their area.

Proof. In the reversed expression commute each product. The old negative
term is now positive and the old positive term is now negative.
-/

theorem reverseArea (u v : Plane) : area v u = -area u v := by
  unfold area
  grind

/-!
Theorem. Applying a matrix to both vectors multiplies oriented area by
its determinant.

Proof. Expand the two products in the transformed area. Terms involving
two first coordinates or two second coordinates occur with opposite signs.
The coefficient of `u₁v₂` is the determinant, and the coefficient of
`u₂v₁` is its negative. Factor the common determinant.
-/

theorem jacobian (A : Matrix) (u v : Plane) :
    area (act A u) (act A v) = det A * area u v := by
  simp only [act, dot, det, area]
  grind

/-!
Exercise. A shear adds `t` times the second coordinate to the first.
Prove that it preserves oriented area for every `t`.

Hint. Write the two rows of its matrix.

Solution. The rows are `(1,t)` and `(0,1)`. The determinant is
`1·1 − t·0 = 1`, so the Jacobian rule leaves the area unchanged.
-/

theorem shear (t : Rat) (u v : Plane) :
    area (act ((1,t),(0,1)) u) (act ((1,t),(0,1)) v) = area u v := by
  rw [jacobian]
  simp only [det, area]
  grind

/-!
So far the matrix has acted on vectors. We can also move the matrix onto the rule that measures a vector.
-/

/-!
## 7. Covectors and the wedge product

[Page 22](books/Manifolds.pdf#page=22)

Can we leave the input vectors in place and change the measuring covectors instead?

Scope. A constant one-form on the plane is represented by its two
coefficients. The pullback is computed for arbitrary linear maps.

A covector `a` evaluates a vector `v` by `dot a v`. Its pullback through a
matrix is the covector obtained by multiplying the row `a` by the matrix.
The wedge evaluates two covectors on two vectors in both orders and
subtracts the crossed pairing.
-/

def pull (A : Matrix) (a : Plane) : Plane :=
  (a.1 * A.1.1 + a.2 * A.2.1, a.1 * A.1.2 + a.2 * A.2.2)

def wedge (a b u v : Plane) : Rat :=
  dot a u * dot b v - dot a v * dot b u

/-!
Lemma. Evaluating a pulled-back covector gives its original value on
the transformed vector.

Proof. Distribute both coordinates of the pulled-back row against the
input vector. Grouping by the two coefficients of the original covector
produces the two rows of the matrix applied to the vector.
-/

theorem evaluation (A : Matrix) (a v : Plane) :
    dot (pull A a) v = dot a (act A v) := by
  simp only [pull, dot, act]
  grind

/-!
Theorem. Pullback commutes with the wedge product.

Proof. There are four scalar evaluations in the alternating expression.
Move the matrix from each covector to its vector by the evaluation lemma.
The signs and order of multiplication are unchanged.
-/

theorem pullWedge (A : Matrix) (a b u v : Plane) :
    wedge (pull A a) (pull A b) u v = wedge a b (act A u) (act A v) := by
  simp only [wedge, evaluation]

/-!
Exercise. Express the wedge as a multiple of oriented area.

Hint. Use the covectors as the rows of a matrix.

Solution. The transformed vectors have coordinates given by the evaluations.
Their signed area is exactly the wedge after commuting the factors in the
crossed product. The Jacobian rule supplies the factor `area a b`.
-/

theorem wedgeArea (a b u v : Plane) :
    wedge a b u v = area a b * area u v := by
  have h := jacobian (a,b) u v
  simp only [act, det, area] at h
  unfold wedge area
  grind

/-!
The wedge compares two pairings by subtraction. On a triangle we will compare two routes between the same endpoints.
-/

/-!
## 8. Edge integrals and exterior differences

[Page 24](books/Manifolds.pdf#page=24)

If an edge records a change in height, can a detour through a third vertex alter the total change?

Scope. Edges and triangles are ordered tuples, possibly with repetitions.
Edge values are arbitrary rational numbers. Antisymmetry is an extra condition.

For a potential `f`, its first difference along an edge is the final value
minus the initial value. For edge data `ω`, its exterior difference on
`(x,y,z)` is the value on the broken path through `y` minus the value on
the direct edge. These are consecutive degrees of the coboundary operator.
-/

def diff (f : P → Rat) (x y : P) := f y - f x

def curl (ω : P → P → Rat) (x y z : P) := ω x y + ω y z - ω x z

/-!
Lemma. Reversing an edge negates the first difference.

Proof. Reversal exchanges the endpoint values in the subtraction. Adding
the original and the reversed difference cancels both endpoint values.
-/

theorem reverseDifference (f : P → Rat) (x y : P) :
    diff f y x = -diff f x y := by
  unfold diff
  grind

/-!
Theorem. The exterior difference of a first difference vanishes.

Proof. The broken path contributes `f(y) − f(x) + f(z) − f(y)`. The two
middle terms cancel, leaving precisely the direct edge contribution, which
is subtracted by the last term of the exterior difference.
-/

theorem twiceZero (f : P → Rat) (x y z : P) :
    curl (diff f) x y z = 0 := by
  unfold curl diff
  grind

/-!
Exercise. Add a potential difference to arbitrary edge data. Which
triangle values change?

Hint. Separate the original contributions from the new ones.

Solution. No triangle value changes. The extra three contributions make
the exterior difference of a first difference, just proved to be zero.
-/

theorem gauge (ω : P → P → Rat) (f : P → Rat) (x y z : P) :
    curl (fun a b => ω a b + diff f a b) x y z = curl ω x y z := by
  have h := twiceZero f x y z
  unfold curl at *
  grind

/-!
Example. Assign the value one to every ordered edge, including loops.
Show why subtracting the direct edge in the exterior difference cannot
in general be replaced by adding the reversed edge.

Proof. The broken path has value two. Subtracting the direct edge leaves
one. Adding the reversed edge gives three. Equality of the two rules would
require reversal to negate the edge value, which fails for these data.
-/

theorem reversalExample (x y z : P) :
    let w : P → P → Rat := fun _ _ => 1
    curl w x y z ≠ w x y + w y z + w z x := by
  change (1 : Rat) + 1 - 1 ≠ 1 + 1 + 1
  grind

/-!
Place two triangles side by side. Look for the same spoke with opposite coefficients when their exterior differences are added.
-/

/-!
## 9. Stokes on a fan of triangles

[Page 26](books/Manifolds.pdf#page=26)

When we add the contributions of a whole fan of triangles, which spokes survive?

Scope. The statement covers arbitrarily long finite fans. Signs are fixed
by the order of the vertices. A repeated vertex or a crossing creates no
exception because we sum oriented contributions.

Starting at `x`, visit the vertices of a list in order. The path integral
adds one edge at a time. The fan with apex `o` adds the triangle
`(o,x,y)` for each consecutive pair `x,y`. The endpoint of an empty trip
is the starting vertex. Each interior spoke occurs twice with opposite
coefficients. The two occurrences use the same ordered pair.
-/

def finishAt (x : P) : List P → P
  | [] => x
  | y :: ys => finishAt y ys

def integral (ω : P → P → Rat) (x : P) : List P → Rat
  | [] => 0
  | y :: ys => ω x y + integral ω y ys

def fan (t : P → P → P → Rat) (o x : P) : List P → Rat
  | [] => 0
  | y :: ys => t o x y + fan t o y ys

/-!
Lemma. Integrating a potential difference along any finite path gives
the potential at the final vertex minus the potential at the start.

Proof. An empty trip has integral zero and equal endpoints. Otherwise
split off the first edge. The induction hypothesis computes the integral
from the second vertex onwards. Its negative initial value cancels the
positive final value of the first edge.
-/

theorem fundamental (f : P → Rat) (x : P) (xs : List P) :
    integral (diff f) x xs = f (finishAt x xs) - f x := by
  induction xs generalizing x with
  | nil => simp only [integral, finishAt]; grind
  | cons y ys ih =>
    rw [integral, ih, finishAt, diff]
    grind

/-!
Theorem. The sum of exterior differences over the fan equals the integral
along the path plus the initial spoke minus the final spoke.

Proof. With no triangles the spokes coincide and cancel. Attach the first
triangle to the fan over the remaining path. Its negative spoke from `o`
to the second vertex cancels the initial spoke of that smaller fan.
The other two terms supply the first spoke and the first path edge.
-/

theorem fanStokes (ω : P → P → Rat) (o x : P) (xs : List P) :
    fan (curl ω) o x xs =
      ω o x + integral ω x xs - ω o (finishAt x xs) := by
  induction xs generalizing x with
  | nil => simp only [fan, integral, finishAt]; grind
  | cons y ys ih =>
    rw [fan, ih, integral, finishAt, curl]
    grind

/-!
Workshop. Close the path and eliminate the apex terms from the formula.

Hint. A closed path ends at its starting point.

Solution. In the fan identity replace the final vertex by the start.
The same spoke appears once with each sign, leaving the edge integral alone.
-/

theorem closedStokes (ω : P → P → Rat) (o x : P) (xs : List P)
    (closed : finishAt x xs = x) :
    fan (curl ω) o x xs = integral ω x xs := by
  rw [fanStokes, closed]
  grind

/-!
Potential differences give endpoint formulas for every path. We now reverse the question and try to recover a potential from edge data.
-/

/-!
## 10. Detecting a potential

[Page 28](books/Manifolds.pdf#page=28)

If we know the values on every edge from one base point, how can we check whether they determine a potential?

Scope. Every pair of vertices is connected by an edge. For the existence
argument it suffices to fill the triangles incident to one fixed vertex.
A function on the vertices is a potential for `ω` if `ω = diff f`.

To build a potential, choose a base point `o` and prescribe value zero
there. The edge from `o` to a vertex then suggests the value at that
vertex. Triangle tests decide whether these guesses agree on every edge.

Theorem. If the exterior difference vanishes on all triangles with first
vertex `o`, then `x ↦ ω(o,x)` is a potential.

Proof. The triangle equation reads `ω(o,x) + ω(x,y) − ω(o,y) = 0`.
Solving for the middle edge gives the proposed potential difference.
In particular, setting both endpoints equal to `o` forces `ω(o,o) = 0`.
-/

theorem potential (ω : P → P → Rat) (o : P)
    (flat : ∀ x y, curl ω o x y = 0) : ω = diff (ω o) := by
  funext x y
  have h := flat x y
  unfold curl at h
  unfold diff
  grind

/-!
Lemma. Two potentials for the same edge data differ by a constant.

Proof. Compare their increments from `o` to any point `x`. Move the
two terms at `x` to one side. Their difference equals the fixed difference
of the values at `o`, independent of `x`.
-/

theorem potentialUnique (f g : P → Rat) (o : P) (eq : diff f = diff g) :
    ∃ c : Rat, ∀ x, f x - g x = c := by
  refine ⟨f o - g o, ?_⟩
  intro x
  have h := congrFun (congrFun eq o) x
  unfold diff at h
  grind

def displacement (x y : Plane) : Plane := (y.1 - x.1, y.2 - x.2)

/-!
Example. Assign each plane edge `u,v` its signed area from lesson 6.
On a triangle `x,y,z` the exterior difference equals the signed
parallelogram area of the two displacement vectors based at `x`, twice the signed area of the triangle.

Proof. Expand the two displacement vectors in the determinant. The
two terms involving only `x` cancel. The remaining six products group
into the three edge determinants, with the direct edge subtracted.
-/

theorem triangleArea (x y z : Plane) :
    curl area x y z = area (displacement x y) (displacement x z) := by
  simp only [curl, displacement, area]
  grind

/-!
Exercise. Can a potential produce this area assignment on the entire plane?

Hint. Test the triangle from the origin to the two coordinate unit vectors.

Solution. A first difference would give zero exterior difference. At the
chosen triangle both edges touching the origin contribute zero, while
the other edge contributes one. The contradiction rules out a potential.
-/

theorem areaObstruction : ¬∃ f : Plane → Rat, area = diff f := by
  rintro ⟨f, hf⟩
  have h : curl area (0,0) (1,0) (0,1) = 0 := by
    rw [hf]
    exact twiceZero f _ _ _
  simp only [curl, area] at h
  grind

/-!
A potential gives an exact increment on each edge. To approximate increments by rectangles, we first need a way to control every width.
-/

/-!
## 11. Partitions of arbitrarily small mesh

[Page 30](books/Manifolds.pdf#page=30)

Could a proposed integral pass every fine-partition test simply because there are no partitions fine enough?

Scope. All endpoints, tags and widths are rational. Tags may be endpoints.
A zero width cell is allowed, and a partition of a point can be empty.

Starting at `a`, a pair `(y,t)` records the next endpoint and a tag in
the interval from `a` to `y`. Continue with new starting point `y`.
A partition is fine at scale `δ` if it ends at `b` and each width is
at most `δ`. Existence matters because an integral defined by testing
all fine partitions would otherwise risk testing none.
-/

abbrev Tags := List (Rat × Rat)

def Fine (δ a b : Rat) : Tags → Prop
  | [] => a = b
  | (y,t) :: xs => a ≤ t ∧ t ≤ y ∧ y - a ≤ δ ∧ Fine δ y b xs

/-!
Lemma. If the interval has length at most `nδ` and `δ` is positive,
there is a partition fine at that scale.

Proof. Induct on the natural number `n`. A zero budget forces equal
endpoints, so use the empty list. With a positive budget, finish in
one cell if the remaining width fits. Otherwise take a cell of width
`δ` with its left endpoint as tag. The remaining length is smaller by
exactly one allowance of `δ`, so the induction hypothesis applies.
-/

theorem budget (n : Nat) (δ a b : Rat) (hd : 0 < δ)
    (hab : a ≤ b) (bound : b - a ≤ (n : Rat) * δ) :
    ∃ xs, Fine δ a b xs := by
  induction n generalizing a with
  | zero =>
    change b - a ≤ 0 * δ at bound
    exact ⟨[], by change a = b; grind⟩
  | succ n ih =>
    by_cases short : b - a ≤ δ
    · exact ⟨[(b,a)], Rat.le_refl, hab, short, rfl⟩
    · rw [Rat.natCast_add] at bound
      change b - a ≤ ((n : Rat) + 1) * δ at bound
      obtain ⟨xs, tail⟩ := ih (a + δ) (by grind) (by grind)
      exact ⟨(a + δ,a) :: xs, Rat.le_refl, by grind, by grind, tail⟩

/-!
Theorem. Every positive scale admits a fine partition of every ordered
rational interval.

Proof. Divide the length by the scale. The integer one above the floor
of the quotient strictly exceeds it. Replacing a negative integer by zero
could only increase this bound. Multiply by the positive scale and use
the resulting natural number as the budget in the lemma.
-/

theorem fineExists (δ a b : Rat) (hd : 0 < δ) (hab : a ≤ b) :
    ∃ xs, Fine δ a b xs := by
  let k := ((b - a) / δ).floor + 1
  have above : (b - a) / δ < (k : Rat) := Rat.lt_floor_add_one _
  have bound : (k : Rat) ≤ (k.toNat : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  apply budget k.toNat δ a b hd hab
  exact Rat.le_of_lt ((Rat.div_lt_iff hd).mp (by grind))

/-!
Exercise. If the scale increases, must the same partition still pass?

Hint. Keep the tags and endpoints unchanged.

Solution. Induct on the list. An empty list requires only equal endpoints.
On each nonempty step, transitivity gives the new width bound. Apply the
induction hypothesis to the remaining cells.
-/

theorem loosen (δ η a b : Rat) (xs : Tags) (le : δ ≤ η) (h : Fine δ a b xs) :
    Fine η a b xs := by
  induction xs generalizing a with
  | nil => exact h
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    obtain ⟨lo,hi,w,tail⟩ := h
    exact ⟨lo,hi,by grind,ih y tail⟩

/-!
Every positive scale now has a witness. We can ask how the sums behave for all choices of tags at that scale.
-/

/-!
## 12. Defining the integral by tagged sums

[Page 32](books/Manifolds.pdf#page=32)

For a constant function, what changes in the sum when we move a tag from one end of its cell to the other?

Scope. An integral value here is rational. The definition quantifies over
every positive rational tolerance and every sufficiently fine tagged
partition, allowing independent tag choices in all cells.

The sum samples `f` at each tag and multiplies the sample by the cell width.
The error bound for a proposed value `I` must hold for the same scale
across all partitions and tags. Lesson 11 ensures these tests are nonempty.
-/

def taggedSum (f : Rat → Rat) (a : Rat) : Tags → Rat
  | [] => 0
  | (y,t) :: xs => f t * (y - a) + taggedSum f y xs

def Integral (f : Rat → Rat) (a b I : Rat) : Prop :=
  a ≤ b ∧ ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ xs, Fine δ a b xs →
      -ε < taggedSum f a xs - I ∧ taggedSum f a xs - I < ε

/-!
Lemma. A constant function has tagged sum equal to its value times the
total interval length.

Proof. The empty partition has length zero. Otherwise the first cell
contributes `c(y−a)` and the induction hypothesis gives `c(b−y)` on
the remaining cells. Their sum is `c(b−a)`.
-/

theorem constantSum (c δ a b : Rat) (xs : Tags) (h : Fine δ a b xs) :
    taggedSum (fun _ => c) a xs = c * (b - a) := by
  induction xs generalizing a with
  | nil =>
    change a = b at h
    rw [taggedSum]
    grind
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    rw [taggedSum, ih y h.2.2.2]
    grind

/-!
Theorem. The integral of the constant `c` over an ordered interval is
`c(b−a)`.

Proof. For any positive tolerance choose scale one. Every permitted
tagged sum already equals the proposed value by the lemma. The zero
error lies strictly between the two tolerance bounds.
-/

theorem constantIntegral (c a b : Rat) (hab : a ≤ b) :
    Integral (fun _ => c) a b (c * (b - a)) := by
  refine ⟨hab, ?_⟩
  intro ε he
  refine ⟨1, by decide, ?_⟩
  intro xs h
  rw [constantSum c _ _ _ xs h]
  constructor <;> grind

/-!
Exercise. Show that the sum of two functions has tagged sum equal to
the sum of their tagged sums.

Hint. Use the same tags for both functions.

Solution. The statement is immediate for an empty list. On the first
cell distribute its width over the two values. Use the induction hypothesis
on the tail and regroup the terms belonging to each function.
-/

theorem addSums (f g : Rat → Rat) (a : Rat) (xs : Tags) :
    taggedSum (fun x => f x + g x) a xs = taggedSum f a xs + taggedSum g a xs := by
  induction xs generalizing a with
  | nil => simp only [taggedSum]; grind
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    simp only [taggedSum, ih]
    grind

/-!
For the function twice the input, moving a tag changes the rectangle height. Compare each rectangle with an increment of the square function.
-/

/-!
## 13. Integrating a nonconstant derivative

[Page 34](books/Manifolds.pdf#page=34)

How can the total error stay small when a partition may contain arbitrarily many rectangles?

Scope. We compute the integral of `x ↦ 2x` on the unit interval using
all fine tagged partitions. The candidate primitive is the square map
whose derivative was established in lesson 3.

On one cell the error compares a rectangle of height `2t` with the
increment `y²−a²`. Factoring out the width produces a bound that can
be added over an arbitrary number of cells.

Lemma. If `a ≤ t ≤ y` and `y−a ≤ δ`, the error of one rectangle lies
between `−δ(y−a)` and `δ(y−a)`.

Proof. The error is `(2t−a−y)(y−a)`. The factor involving the tag lies
between the negative width and the width, hence between `−δ` and `δ`.
Multiply these inequalities by the nonnegative width.
-/

theorem cellEstimate (a t y δ : Rat) (lo : a ≤ t) (hi : t ≤ y) (w : y - a ≤ δ) :
    -δ * (y-a) ≤ 2*t*(y-a) - (y*y - a*a) ∧
    2*t*(y-a) - (y*y - a*a) ≤ δ * (y-a) := by
  have pos : 0 ≤ y-a := by grind
  have l := Rat.mul_le_mul_of_nonneg_right (by grind : -δ ≤ 2*t-a-y) pos
  have r := Rat.mul_le_mul_of_nonneg_right (by grind : 2*t-a-y ≤ δ) pos
  constructor <;> grind

/-!
Theorem. On any fine partition the total error against `b²−a²` is
bounded on both sides by the scale times the interval length.

Proof. The empty list has equal endpoints and zero error. Add the first
cell estimates to the corresponding inductive estimates for the tail.
The intermediate square cancels. The lengths in the bounds add to
the original interval length, so no factor counting cells is needed.
-/

theorem sumEstimate (δ a b : Rat) (xs : Tags) (h : Fine δ a b xs) :
    -δ * (b-a) ≤ taggedSum (fun x => 2*x) a xs - (b*b - a*a) ∧
    taggedSum (fun x => 2*x) a xs - (b*b - a*a) ≤ δ * (b-a) := by
  induction xs generalizing a with
  | nil =>
    change a = b at h
    rw [taggedSum]
    constructor <;> grind
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    obtain ⟨lo,hi,w,tail⟩ := h
    obtain ⟨l,r⟩ := cellEstimate a t y δ lo hi w
    obtain ⟨lt,rt⟩ := ih y tail
    rw [taggedSum]
    constructor <;> grind

/-!
Workshop. Prove directly that the integral of `2x` from zero to one is one.

Hint. Choose the scale strictly smaller than the tolerance.

Solution. Take half the tolerance as scale. The endpoint square difference
and total length are both one. The error is between the negative and
positive half-tolerances and therefore satisfies both strict bounds.
-/

theorem twiceIntegral : Integral (fun x => 2*x) 0 1 1 := by
  refine ⟨by decide, ?_⟩
  intro ε he
  have two : (0 : Rat) < 2 := by decide
  have hd : 0 < ε / 2 := (Rat.lt_div_iff two).mpr (by grind)
  have sm : ε / 2 < ε := (Rat.div_lt_iff two).mpr (by grind)
  refine ⟨ε / 2, hd, ?_⟩
  intro xs h
  obtain ⟨l,r⟩ := sumEstimate _ _ _ xs h
  constructor <;> grind

/-!
Theorem. On every ordered rational interval the integral of the function
x ↦ 2x is the change in the square, including a zero-length interval.

Proof. Write L for the length. The sum estimate gives an error of at most
δL. To turn this into a strict inequality take δ = ε/(L+1). The extra one
keeps the denominator positive even when both endpoints coincide. The
identity δL = ε − δ then makes the bound strictly smaller than ε.
-/

theorem twiceOnInterval (a b : Rat) (hab : a ≤ b) :
    Integral (fun x => 2*x) a b (b*b - a*a) := by
  refine ⟨hab, ?_⟩
  intro ε he
  have pos : 0 < b-a+1 := by grind
  let δ := ε / (b-a+1)
  have hd : 0 < δ := (Rat.lt_div_iff pos).mpr (by grind)
  have mul : δ * (b-a+1) = ε := Rat.div_mul_cancel (by grind)
  refine ⟨δ, hd, ?_⟩
  intro xs hx
  obtain ⟨lo, hi⟩ := sumEstimate _ _ _ xs hx
  constructor <;> grind

/-!
We have found one integral value. To exclude a second candidate, we must make both candidates face the same tagged sum.
-/

/-!
## 14. Comparing two limits of sums

[Page 36](books/Manifolds.pdf#page=36)

Two proposed limits come with different mesh requirements. How can one partition test them both?

Scope. We prove uniqueness and additivity whenever rational integral
values exist. We impose no continuity assumption on the two functions.

Two integral estimates may come with different scales. Using a common
smaller positive scale lets both estimates refer to the very same sum
or to the same set of tags.
-/

/-!
Lemma. Two positive rational scales have a common positive lower bound.

Proof. Compare the scales. Choose the first when it is at most the second,
and otherwise choose the second. In either case positivity is inherited
from the chosen scale.
-/

theorem commonScale (δ η : Rat) (hd : 0 < δ) (he : 0 < η) :
    ∃ s : Rat, 0 < s ∧ s ≤ δ ∧ s ≤ η := by
  by_cases h : δ ≤ η
  · exact ⟨δ, hd, Rat.le_refl, h⟩
  · exact ⟨η, he, by grind, Rat.le_refl⟩

/-!
Theorem. A function has at most one integral value on a given interval.

Proof. If the first value were smaller, use half the gap as tolerance
for both integrals. Take a partition fine for both scales. Its sum must
lie strictly below the midpoint by the first estimate and strictly above
it by the second. This contradiction rules out either strict ordering.
-/

theorem integralUnique (f : Rat → Rat) (a b I J : Rat)
    (hi : Integral f a b I) (hj : Integral f a b J) : I = J := by
  have order : ∀ u v, Integral f a b u → Integral f a b v → ¬u < v := by
    intro u v hu hv lt
    let ε := (v - u) / 2
    have pos : 0 < ε :=
      (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by grind)
    have twice : ε * 2 = v - u := Rat.div_mul_cancel (by decide)
    obtain ⟨δ,hd,p⟩ := hu.2 ε pos
    obtain ⟨η,he,q⟩ := hv.2 ε pos
    obtain ⟨s,hs,d,e⟩ := commonScale δ η hd he
    obtain ⟨xs,h⟩ := fineExists s a b hs hu.1
    have l := (p xs (loosen s δ a b xs d h)).2
    have r := (q xs (loosen s η a b xs e h)).1
    grind
  have h := order I J hi hj
  have k := order J I hj hi
  grind

/-!
Exercise. Prove additivity of the integral for two integrable functions.

Hint. Allocate half the tolerance to each error.

Solution. Use the common scale lemma for the two half-tolerance tests.
Every partition fine for the common scale passes both tests. By additivity
of tagged sums the new error is exactly the sum of the two original errors.
Adding the lower and upper inequalities yields the required bounds.
-/

theorem integralAdd (f g : Rat → Rat) (a b I J : Rat)
    (hf : Integral f a b I) (hg : Integral g a b J) :
    Integral (fun x => f x + g x) a b (I + J) := by
  refine ⟨hf.1, ?_⟩
  intro ε he
  have pos : 0 < ε / 2 :=
    (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by grind)
  have twice : ε / 2 * 2 = ε := Rat.div_mul_cancel (by decide)
  obtain ⟨δ,hd,p⟩ := hf.2 _ pos
  obtain ⟨η,hη,q⟩ := hg.2 _ pos
  obtain ⟨s,hs,d,e⟩ := commonScale δ η hd hη
  refine ⟨s, hs, ?_⟩
  intro xs h
  obtain ⟨l,r⟩ := p xs (loosen s δ a b xs d h)
  obtain ⟨u,v⟩ := q xs (loosen s η a b xs e h)
  rw [addSums]
  constructor <;> grind

/-!
Next we replace the rational plane by real vector spaces. A projection will tell us what information is lost when we record only one coordinate.
-/

end MathBooks.Manifolds

/-!
## 15. Linear maps and topology

[Page 41](books/Manifolds.pdf#page=41)

### What does a projection forget?

A vector space is built from addition and multiplication by scalars. A list is independent if a linear combination can vanish only with every coefficient zero. Its span is the set of all combinations. A basis is an independent list that spans. In an $`n`-dimensional real space, coordinates relative to a basis identify each vector with a column of $`n` real numbers.

A distance $`d` determines the open balls $`B(x,r)=\{y:d(x,y)<r\}`. An open set contains a small ball about each of its points. A set is closed if its complement is open. The closure consists of points whose every neighborhood meets the set. These definitions let us ask whether a function sends nearby inputs to nearby outputs.

-/

noncomputable section
open Set Matrix Module Metric
namespace Atlas.C1

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-!
### Unit 01. Fibers and dimensions

A real vector space allows sums and scalar multiples. A linear map $`T:V\to W` preserves both operations. Its range consists of the outputs it actually produces. Its kernel is the set of inputs sent to zero. A fiber is the set of inputs giving a specified output. Think of projecting a sheet of paper onto a line. Each point of the shadow conceals an entire direction.

Lemma. Equality of outputs

For a real linear map $`T:V\to W` and $`x,y\in V`, the equality $`Tx=Ty` holds exactly when $`x-y` belongs to the kernel of $`T`.

Proof. The kernel test asks whether $`T(x-y)=0`. Write the difference as $`x+(-1)y` and apply the two rules of linearity. This gives $`T(x-y)=Tx-Ty`. If the two original outputs agree, the last difference is zero. Conversely, if the difference is zero, adding $`Ty` to both sides gives $`Tx=Ty`. These steps work for an arbitrary pair of inputs. In particular, fixing one input $`y` turns the test into a description of its whole fiber as $`y+\ker T`.

Scope. The codomain need not be finite dimensional or equal to the domain.
-/

lemma fiberCriterion (T : V →ₗ[ℝ] W) (x y : V) :
    T x = T y ↔ x - y ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-!
Theorem. The rank and nullity formula

For a linear map $`T:V\to W` with $`V` finite dimensional, the dimensions satisfy $$`\dim(\operatorname{range} T)+\dim(\ker T)=\dim V.`

Proof. A basis is a list of independent vectors spanning the space. Its length is the dimension. Take a basis $`k_1,\ldots,k_s` of the kernel and extend it to a basis of $`V` by adjoining $`v_1,\ldots,v_r`. One can extend by adding a vector outside the current span until that span is all of $`V`. Applying $`T` to a basis expansion shows that the $`Tv_i` span the range, since all $`Tk_j` vanish. If $`\sum_i c_i Tv_i=0`, then $`\sum_i c_i v_i` is a combination of the $`k_j`. Independence of the extended basis forces all $`c_i=0`. Thus the range has dimension $`r` and the kernel dimension $`s`. Lean invokes Mathlib's rank and nullity theorem.

Scope. Only the input space must have finite dimension.
-/

theorem rankNullity [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] W) :
    finrank ℝ (LinearMap.range T) + finrank ℝ (LinearMap.ker T)
      = finrank ℝ V :=
  T.finrank_range_add_finrank_ker

/-!
Example. A direction hidden by projection

Let $`\pi:\mathbb{R}^2\to\mathbb{R}` send $`(x,y)` to $`x`. Show that $`(x,y)-(x,t)` belongs to $`\ker\pi` for every $`x,y,t`.

Solution. First inspect the two points before subtracting them. Projection sends the first to $`x` and the second to the same $`x`, regardless of the values of $`y` and $`t`. The fiber criterion turns this equality into the desired membership. To see the geometry of the result, compute the displacement directly. It is $`(0,y-t)`, a vertical vector. This is precisely the direction that disappears when the plane is projected onto its first axis.

Scope. The two inputs share their first coordinate. Their second coordinates are arbitrary.
-/

theorem projectionFiber (x y t : ℝ) :
    (x, y) - (x, t) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
  rw [← fiberCriterion]
  rfl

/-!
Exercise. Counting lost directions

A real linear map on a five-dimensional input space has three-dimensional range. Determine the dimension of the kernel and justify the answer.

Hint. Count basis vectors in the domain, separating those that disappear under the map.

Solution. Take a basis of the kernel and extend it as in the dimension theorem. Exactly three added vectors are needed because their images form a basis for a range of dimension three. The complete list has five entries. Hence the number $`d` of original kernel vectors satisfies $`3+d=5`. As $`3+2=5`, cancellation in the natural numbers gives $`d=2`. This argument uses the dimension of the actual range, even if the codomain itself has more than three dimensions.

Scope. The rank is supplied as a hypothesis. No matrix reduction is needed.
-/

theorem dimensionLoss [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] W) (hV : finrank ℝ V = 5)
    (hT : finrank ℝ (LinearMap.range T) = 3) :
    finrank ℝ (LinearMap.ker T) = 2 := by
  have h := rankNullity T
  rw [hV, hT] at h
  omega

/-!
### Unit 02. Determinants and reversibility

For a square matrix $`A`, its determinant is the alternating multilinear function of its columns normalized to equal one on the identity. Multilinear means linear in each column separately. Alternating means the value vanishes when two columns coincide. In the plane the formula is $`ad-bc` for rows $`(a,b),(c,d)`. Its sign records orientation, and its magnitude gives an area scale.

Lemma. The order of two transformations

If $`A` and $`B` are square real matrices on the same finite index set, then $`\det(AB)=\det(A)\det(B)`.

Proof. Fix $`A` and let $`b_i` denote the columns of $`B`. The columns of the product are $`Ab_i`. The function sending the list of $`b_i` to the determinant of their images is alternating and multilinear. Expand each $`b_i` in the standard basis. Repeated basis vectors contribute zero, so only permutations survive. Interchanging two entries reverses the sign, as follows by expanding the alternating expression with their sum in both positions. The surviving sum is therefore $`\det(B)` times the value on the ordered standard basis. That value is $`\det(A)`. Lean uses Mathlib's multiplicativity theorem.

Scope. The same reasoning includes the empty matrix with determinant one.
-/

lemma compositeDet (A B : Matrix n n ℝ) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-!
Theorem. When a matrix has an inverse

A square real matrix $`A` is a unit, meaning it has a two-sided matrix inverse, if and only if $`\det A\ne 0`.

Proof. If $`AB=BA=I`, multiplicativity gives $`(\det A)(\det B)=1`, so $`\det A` cannot be zero. In the other direction form the adjugate by transposing the matrix of cofactors, the signed determinants obtained by deleting a row and a column. Expanding a determinant along one row or column gives the diagonal entries of $`A\operatorname{adj}(A)` and $`\operatorname{adj}(A)A`. Off the diagonal the same expansion repeats a row or column and gives zero. Both products are therefore $`(\det A)I`. Divide the adjugate by the nonzero determinant. Lean applies Mathlib's unit criterion and the characterization of real units.

Scope. Over a nontrivial commutative ring the determinant must be a unit. The integer 2 is nonzero but is not a unit.
-/

theorem inverseCriterion (A : Matrix n n ℝ) :
    IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-!
Example. A shear of the plane

Compute the determinant of the shear with matrix $$`S_t=\begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad t\in\mathbb{R}.`

Solution. The first column fixes the horizontal basis vector. The second moves the vertical basis vector horizontally by $`t`. In the two-dimensional formula the main diagonal contributes $`1\cdot 1` and the opposite diagonal contributes $`t\cdot 0`. Subtracting gives one for every $`t`. This agrees with the area calculation for the resulting parallelogram. Its bottom edge has length one and its height above that edge remains one, however far the upper edge slides.

Scope. The result holds for positive, negative and zero shear parameters.
-/

theorem shearDet (t : ℝ) :
    (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  simp [Matrix.det_fin_two]

/-!
Exercise. Recovering a reciprocal

Suppose $`A` and $`B` are square real matrices of the same size and $`AB=I`. Prove $`\det B=(\det A)^{-1}`.

Hint. Apply the determinant to the product before trying to divide by either factor.

Solution. The determinant of $`I` is one by normalization. Taking determinants in the given equation and using multiplicativity gives $`(\det A)(\det B)=1`. This already ensures $`\det A\ne0`, since zero times any real number is zero. Multiply the equation by the reciprocal of $`\det A`. Associativity and the inverse law reduce the left side to $`\det B`, while the right side becomes $`(\det A)^{-1}`. Lean uses the same inverse law in the form of uniqueness of a right inverse.

Scope. Only one matrix product is assumed to be the identity.
-/

theorem inverseVolume (A B : Matrix n n ℝ) (h : A * B = 1) :
    B.det = A.det⁻¹ := by
  have hp : A.det * B.det = 1 := by
    rw [← compositeDet, h, Matrix.det_one]
  exact (inv_eq_of_mul_eq_one_right hp).symm

/-!
### Unit 03. Continuity at the scale of a ball

In a metric space $`X`, the distance $`d(x,y)` is symmetric, vanishes exactly for equal points and obeys the triangle inequality. The open ball $`B(x,r)` consists of points $`y` with $`d(y,x)<r`. A set is open when each of its points has a positive-radius ball inside the set. A map is continuous when inverse images of open sets are open.

Lemma. Finding room around a point

If $`U` is open in a metric space and $`x\in U`, then some real $`r>0` satisfies $`B(x,r)\subseteq U`.

Proof. An open set containing $`x` is a neighborhood of $`x`. In the metric topology, the positive-radius balls centered at $`x` form a neighborhood basis. In other words, a neighborhood contains at least one such ball. Apply this definition to $`U` and keep both pieces of the resulting witness, the positivity of $`r` and the inclusion. In Lean, Mathlib's metric characterization of openness explicitly quantifies over each center. Supplying $`x` and its membership selects the required radius.

Scope. The radius can depend on the point and on the open set.
-/

lemma innerBall {U : Set X} (h : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U :=
  Metric.isOpen_iff.mp h x hx

/-!
Theorem. The epsilon and delta test

A map $`f:X\to Y` between metric spaces is continuous exactly when for each $`x` and each $`\varepsilon>0` there is $`\delta>0` such that $$`d_X(y,x)<\delta\ \Longrightarrow\ d_Y(f(y),f(x))<\varepsilon\quad\text{for all }y.`

Proof. Suppose $`f` is continuous. Pull back the open ball around $`f(x)` of radius $`\varepsilon`. Its inverse image is open and contains $`x`. A ball around $`x` inside that inverse image supplies $`\delta`. Conversely, take an open set $`V` in the target and any $`x` with $`f(x)\in V`. Choose a positive $`\varepsilon` for which $`B(f(x),\varepsilon)\subseteq V`. The hypothesis produces a ball $`B(x,\delta)` mapped into that smaller ball, hence into $`V`. This proves openness of the inverse image. Lean combines the pointwise continuity criterion with Mathlib's metric characterization at a point.

Scope. The choice of $`\delta` precedes the choice of $`y` and may depend on $`x`.
-/

theorem metricTest (f : X → Y) :
    Continuous f ↔ ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : X,
        dist y x < δ → dist (f y) (f x) < ε := by
  simp only [continuous_iff_continuousAt, Metric.continuousAt_iff]

/-!
Example. An open annulus

Fix $`x` in a metric space and any two real numbers $`r,R`. Prove that the set of $`y` with $`r<d(y,x)<R` is open.

Solution. For any $`y,z`, the triangle inequality gives $`d(y,x)-d(z,x)\le d(y,z)`. Interchange $`y` and $`z` to obtain the opposite bound. Thus $`|d(y,x)-d(z,x)|\le d(y,z)`, proving continuity of distance to the fixed point by taking $`\delta=\varepsilon`. The strict inequalities describe the inverse image of the open interval $`(r,R)` under this continuous function. The definition of continuity now gives openness. The formal proof builds the distance function from the identity and a constant map.

Scope. If the two inequalities are incompatible, the annulus is empty and still open.
-/

theorem annulusOpen (x : X) (r R : ℝ) :
    IsOpen {y : X | r < dist y x ∧ dist y x < R} :=
  isOpen_Ioo.preimage (continuous_id.dist continuous_const)

/-!
Exercise. One radius for two constraints

Given two open sets $`U,V` containing $`x`, find a single $`r>0` with both $`B(x,r)\subseteq U` and $`B(x,r)\subseteq V`.

Hint. An intersection combines the two constraints. Alternatively, compare the two admissible radii.

Solution. The set $`U\cap V` is open. Indeed, at any common point choose a radius for each set separately and take their minimum. It is positive because both radii are positive. Every point at distance less than the minimum belongs to both sets. Now apply the inner ball lemma at the specified $`x` to this intersection, obtaining $`r`. The inclusion in the intersection yields two conclusions by taking its first and second components. Lean uses precisely this final pair of projections.

Scope. Finitely many radius requirements can be combined by taking a minimum.
-/

theorem intersectRadius {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) {x : X} (hx : x ∈ U ∩ V) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ ball x r ⊆ V := by
  obtain ⟨r, hr, h⟩ := innerBall (hU.inter hV) hx
  exact ⟨r, hr, fun _ hy => (h hy).1, fun _ hy => (h hy).2⟩

/-!
### Unit 04. Attained values and gaps

A compact set $`K` has a finite subcover for every open cover. A preconnected set cannot be split into two disjoint nonempty relatively open pieces. Here relatively open means an intersection with an ambient open set. A connected set is nonempty and preconnected. For a real function continuous on $`K`, compactness supplies endpoints of the range, while connectedness controls the values in between.

Lemma. Two attained extrema

If $`K` is nonempty and compact and $`f:X\to\mathbb{R}` is continuous on $`K`, then there are $`a,b\in K` with $`f(a)\le f(x)\le f(b)` for every $`x\in K`.

Proof. The image is compact because pulling an open cover back along $`f` gives a relative open cover of $`K`, and a finite subcover there covers the image after mapping forward. A compact subset of the real line is bounded by the finite subcover property applied to $`(-n,n)` and closed because a point outside it can be separated from each of its points by disjoint neighborhoods, then from the entire compact set using finitely many of them. The nonempty image therefore contains its infimum and supremum, both limits of points in the image. Choose preimages $`a,b`. Lean combines Mathlib's minimum and maximum theorems.

Scope. Continuity is needed only on the compact set. The extrema may coincide.
-/

lemma extremePair {K : Set X} (hc : IsCompact K) (hn : K.Nonempty)
    {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ K, f a ≤ f x ∧ f x ≤ f b := by
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hn hf
  obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hn hf
  exact ⟨a, ha, b, hb, fun _ hx => ⟨hmin hx, hmax hx⟩⟩

/-!
Theorem. Every intermediate value occurs

Let $`K` be preconnected and $`a,b\in K`. If a real function $`f` is continuous on $`K`, then $`[f(a),f(b)]\subseteq f(K)`.

Proof. Choose $`t` in the indicated interval. If either endpoint equals $`t`, an existing point realizes it. Otherwise $`f(a)<t<f(b)`. Suppose $`t` were missing. The parts of $`K` where $`f<t` and where $`f>t` are relatively open by continuity. They are disjoint, they contain $`a` and $`b` respectively, and together they cover $`K` because the value $`t` is missing. This contradicts preconnectedness. Lean invokes Mathlib's intermediate value theorem for preconnected sets, which returns this inclusion directly.

Scope. An ordered interval with lower endpoint larger than its upper endpoint is empty.
-/

theorem fillInterval {K : Set X} (hc : IsPreconnected K)
    {a b : X} (ha : a ∈ K) (hb : b ∈ K)
    {f : X → ℝ} (hf : ContinuousOn f K) :
    Icc (f a) (f b) ⊆ f '' K :=
  hc.intermediate_value ha hb hf

/-!
Example. A square root from continuity

Prove that a real number $`x` in the interval $`[1,2]` satisfies $`x^2=2` for at least one choice of $`x`.

Solution. Take $`f(t)=t^2`. Multiplication of continuous functions is continuous, so this function is continuous on the whole line and hence on $`[1,2]`. Real intervals are connected by the least upper bound property. At the left endpoint the function equals $`1` and at the right it equals $`4`. Since $`1\le 2\le4`, the intermediate value theorem places $`2` in the image of the interval. Membership in the image means exactly that some $`x` in the interval has $`x^2=2`.

Scope. This argument gives existence of a positive root without requiring a root formula.
-/

set_option maxHeartbeats 800000 in
theorem squareRootTwo :
    ∃ x ∈ Icc (1 : ℝ) 2, x ^ 2 = 2 := by
  have h := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  apply h
  norm_num [Set.mem_Icc]

/-!
Exercise. A zero between opposite signs

A continuous real function on a connected set $`K` is negative at $`a\in K` and positive at $`b\in K`. Show that it vanishes somewhere in $`K`.

Hint. Interpret zero as a member of an interval in the target, even if the domain has no order.

Solution. By the definition used here, connectedness supplies preconnectedness. The two sign assumptions imply $`f(a)\le0` and $`0\le f(b)`. Together these are exactly the conditions for membership of $`0` in $`[f(a),f(b)]`. The interval inclusion just proved places $`0` in $`f(K)`. Unpack that membership to get $`x\in K` with $`f(x)=0`. The argument uses the order on the real line only after applying $`f` to the two input points.

Scope. A path between the two inputs is unnecessary.
-/

theorem zeroOnConnected {K : Set X} (h : IsConnected K)
    {a b : X} (ha : a ∈ K) (hb : b ∈ K)
    {f : X → ℝ} (hf : ContinuousOn f K)
    (ha' : f a < 0) (hb' : 0 < f b) :
    ∃ x ∈ K, f x = 0 :=
  fillInterval h.isPreconnected ha hb hf ⟨ha'.le, hb'.le⟩

/-!
A single continuous measurement can reveal the geometry of its domain. Imagine a temperature reading on a compact connected surface. First locate the hottest and coldest points. Next decide whether the set of readings might skip a temperature strictly between those values. Finally express the answer as equality of two sets.

Workshop. The entire range of a measurement

Let $`K` be compact and connected in a metric space. For any real function continuous on $`K`, prove that there exist $`a,b\in K` such that $$`f(K)=[f(a),f(b)].`

Hint. Prove each inclusion separately. Use compactness in the forward direction and preconnectedness in the reverse direction.

Solution. Connectedness supplies a point of $`K`, so the extreme pair lemma applies to this compact domain. Select $`a,b` attaining the minimum and maximum. To prove the first inclusion, start with any $`t` in the image. By definition there is $`x\in K` with $`f(x)=t`. Apply the bounds $`f(a)\le f(x)\le f(b)` to put $`t` in the closed interval. To prove the other inclusion, retain exactly these same $`a,b`. Connectedness supplies preconnectedness, so every number between their readings is attained by the interval theorem. The two inclusions prove equality. When the readings coincide, the same proof identifies the image with a singleton.

Scope. The function may be defined on a larger ambient space. Only its restriction to $`K` matters.
-/

theorem imageInterval {K : Set X} (hc : IsCompact K)
    (hk : IsConnected K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ a ∈ K, ∃ b ∈ K, f '' K = Icc (f a) (f b) := by
  obtain ⟨a, ha, b, hb, h⟩ := extremePair hc hk.nonempty hf
  refine ⟨a, ha, b, hb, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · exact fillInterval hk.isPreconnected ha hb hf

end Atlas.C1
end

/-!
## 16. Differentiation

[Page 51](books/Manifolds.pdf#page=51)

### When does a tangent predict a map?

A norm is positive away from zero, homogeneous in absolute value and subadditive. Its distance is $`d(x,y)=\lVert x-y\rVert`. We call the space Banach when every Cauchy sequence converges. Here Cauchy means that for every $`\varepsilon>0`, any two terms sufficiently far along the sequence have distance less than $`\varepsilon`.

A continuous linear map $`A` has operator norm $`\sup_{\lVert v\rVert\le1}\lVert Av\rVert`. We use this norm to compare derivatives. A continuous linear isomorphism has a continuous linear inverse. In the plane the term vertical derivative means the restriction of the derivative to vectors $`(0,v)`. Local statements hold on some neighborhood of the indicated point.

-/

noncomputable section
open Filter
open scoped Topology
namespace Atlas.C2

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : E → F} {A B : E →L[ℝ] F} {a : E}

/-!
### Unit 05. Linear approximation at a point

A norm $`\lVert v\rVert` measures length, obeys the triangle inequality and scales by the absolute value of a scalar. Take real normed spaces $`E,F` and a function $`f:E\to F`. Its Fréchet derivative at $`a` is a continuous linear map $`A` for which $`f(a+h)=f(a)+Ah+r(h)` and $`r(h)=o(\lVert h\rVert)`. The last condition means every positive multiple of $`\lVert h\rVert` eventually bounds the error in norm.

Lemma. A test for the remainder

The map $`A` is a derivative of $`f` at $`a` precisely when the following limit holds, with the quotient defined as zero at $`a`. $$`\lim_{x\to a}\frac{\lVert f(x)-f(a)-A(x-a)\rVert}{\lVert x-a\rVert}=0.`

Proof. Put $`h=x-a`. For $`h\ne0`, dividing the remainder estimate $`\lVert r(h)\rVert\le\varepsilon\lVert h\rVert` by a positive norm shows that the normalized error tends to zero. At $`h=0` the remainder vanishes because $`A0=0`. Giving the quotient value zero there preserves the limit. Conversely, apply the limit for any $`\varepsilon>0` and multiply by the norm at nonzero displacements. The same inequality is automatic for $`h=0`. This recovers the small remainder condition. Lean uses Mathlib's limit characterization, with the reciprocal written before the numerator.

Scope. The zero value at the center makes an ordinary neighborhood limit possible.
-/

lemma normalizedError :
    HasFDerivAt f A a ↔ Tendsto
      (fun x => ‖x - a‖⁻¹ * ‖f x - f a - A (x - a)‖)
      (𝓝 a) (𝓝 0) :=
  hasFDerivAt_iff_tendsto

/-!
Theorem. Uniqueness of the linear part

If continuous linear maps $`A` and $`B` both satisfy the derivative condition for the same function at the same point, then $`A=B`.

Proof. Subtract the two approximations. The constant terms cancel, leaving $`(A-B)h` equal to the difference of two small remainders. For each $`\varepsilon>0`, bound each remainder by $`\frac{\varepsilon}{2}\lVert h\rVert` in a sufficiently small common ball. Now fix $`v\ne0` and take $`h=tv` with $`t>0` so small that $`tv` lies in that ball. Linearity and the triangle inequality give $`t\lVert(A-B)v\rVert\le\varepsilon t\lVert v\rVert`. Cancel $`t`. As this holds for every $`\varepsilon>0`, $`(A-B)v=0`. At zero the conclusion follows from linearity. Lean uses Mathlib's uniqueness theorem.

Scope. The argument uses all sufficiently small displacements in the domain.
-/

theorem uniqueApproximation (hA : HasFDerivAt f A a)
    (hB : HasFDerivAt f B a) : A = B :=
  hA.unique hB

/-!
Example. The derivative of an affine map

For a continuous linear map $`L:E\to F` and a fixed vector $`b\in F`, find the derivative of $`x\mapsto Lx+b` at an arbitrary $`x`.

Solution. Evaluate the difference at $`x+h` and $`x`. Subtracting the two outputs cancels $`b`, and linearity gives $`L(x+h)-Lx=Lh`. Thus the approximation with linear part $`L` leaves the zero remainder at every displacement. Its normalized error is zero, so the derivative test applies. Uniqueness guarantees that this is the only possible derivative. The formal proof combines the derivative of a continuous linear map with the rule for adding a constant.

Scope. The translation can be any fixed vector in the output space.
-/

theorem affineDerivative (L : E →L[ℝ] F) (b : F) (x : E) :
    HasFDerivAt (fun y => L y + b) L x :=
  L.hasFDerivAt.add_const b

/-!
Exercise. Transporting a limit

Assume $`f` has derivative $`A` at $`a`. If a sequence $`u_n` converges to $`a` in $`E`, prove that $`f(u_n)` converges to $`f(a)` in $`F`.

Hint. Separate the output difference into its linear term and the remainder.

Solution. Put $`h_n=u_n-a`. These displacements tend to zero. Continuity of $`A` implies $`Ah_n\to A0=0`. In the remainder estimate take the multiplier to be one. For all sufficiently large $`n`, $`\lVert r(h_n)\rVert\le\lVert h_n\rVert`, so this term also tends to zero. Since $`f(u_n)-f(a)=Ah_n+r(h_n)`, the triangle inequality proves the required convergence. Lean uses the general implication from differentiability to continuity at a point, then composes that limit with the sequence limit.

Scope. The sequence may visit $`a` infinitely often or be eventually constant.
-/

theorem transportLimit (hA : HasFDerivAt f A a)
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (f ∘ u) atTop (𝓝 (f a)) :=
  hA.continuousAt.tendsto.comp hu

/-!
### Unit 06. Continuity of the derivative

For each $`x`, a derivative $`Df(x)` is itself an operator. Its size in the operator norm is the supremum of $`\lVert Df(x)v\rVert` over vectors with $`\lVert v\rVert\le1`. A continuously differentiable map, also called a $`C^1` map, has a derivative everywhere that varies continuously in this norm. A $`C^2` map has a continuously differentiable derivative field.

Lemma. Certifying a proposed field

Let $`D` be a continuous function from $`E` to the continuous linear maps $`E\to F`. If $`D(x)` differentiates $`f` at every $`x`, then $`f` is $`C^1`.

Proof. At each $`x` the assumed derivative gives a valid first-order approximation. By uniqueness, $`D(x)` equals the derivative selected by the derivative operator. The fields therefore agree at every point, and the derivative field inherits the assumed continuity of $`D`. This is exactly first-order continuous differentiability. Lean applies the existence form of Mathlib's $`C^1` characterization. The proposed field serves as the witness and the two hypotheses verify its continuity and the pointwise derivative condition.

Scope. A field of linear maps must give the derivative at every point.
-/

lemma continuousField (D : E → E →L[ℝ] F) (hc : Continuous D)
    (hD : ∀ x, HasFDerivAt f (D x) x) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨D, hc, hD⟩

/-!
Theorem. A test using the derivative operator

For $`f:E\to F`, being $`C^1` is equivalent to being differentiable everywhere and having the continuous operator-valued function $`x\mapsto Df(x)`.

Proof. If $`f` is $`C^1`, a continuous field of derivatives exists. At any $`x` this supplies differentiability, and uniqueness identifies the field with $`Df` pointwise. Hence $`Df` is continuous. Conversely, differentiability ensures that the selected $`Df(x)` truly is a derivative at $`x`. Continuity of this field now allows the preceding lemma to be applied with $`D=Df`. Mathlib's characterization supplies these two implications in one equivalence. The differentiability condition is essential in Lean because the derivative operator is defined even where a genuine derivative does not exist.

Scope. Continuity of the library's total derivative operator alone is insufficient.
-/

theorem firstOrderTest :
    ContDiff ℝ 1 f ↔ Differentiable ℝ f ∧ Continuous (fderiv ℝ f) :=
  contDiff_one_iff_fderiv

/-!
Example. A polynomial with no singularities

Show that the real polynomial function $`f(t)=t^3+t` is continuously differentiable on the whole real line.

Solution. For an increment $`h`, expansion gives $`f(t+h)-f(t)=(3t^2+1)h+3th^2+h^3`. For fixed $`t`, the error divided in absolute value by $`|h|` is bounded by $`3|t||h|+|h|^2`, which tends to zero. The derivative is multiplication by $`3t^2+1`. The coefficient is a continuous polynomial, and the operator norm of multiplication by a scalar is its absolute value. Thus the derivative field is continuous. Lean's regularity tactic composes the standard power and addition rules.

Scope. The formal conclusion is the first order of continuous differentiability.
-/

theorem polynomialSmooth : ContDiff ℝ 1 (fun t : ℝ => t^3 + t) := by
  fun_prop

/-!
Exercise. One order lower

For a twice continuously differentiable map $`f:E\to F`, show that $`Df` is continuously differentiable as a function taking values in the space of continuous linear maps.

Hint. Apply the derivative regularity theorem, checking that the requested order plus one is available.

Solution. A second derivative at $`x` describes how the first derivative changes with a displacement $`h`. In operator notation this means $`Df(x+h)=Df(x)+D^2f(x)h+o(\lVert h\rVert)`, where the remainder is measured in operator norm. A $`C^2` function has this expansion with a continuous second derivative field. Hence that field supplies a continuous family of first derivatives for $`Df`, which proves $`Df` is $`C^1`. Lean uses Mathlib's order reduction theorem and checks $`1+1\le 2`.

Scope. The codomain of $`Df` carries its operator norm throughout.
-/

theorem secondOrderField (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fderiv ℝ f) :=
  hf.fderiv_right (by norm_num)

/-!
### Unit 07. The chain rule

Let $`E,F,G` be real normed spaces and consider $`E\xrightarrow{f} F\xrightarrow{g}G`. A displacement based at $`a` first changes $`f` by an amount close to $`Df(a)h`. The second map sees that change at the point $`f(a)`. This order of evaluation explains both the point at which the outer derivative is taken and the order of multiplication of Jacobian matrices.

Lemma. Composing two approximations

If $`A` differentiates $`f` at $`a` and $`D` differentiates $`g` at $`f(a)`, then $`D\circ A` differentiates $`g\circ f` at $`a`.

Proof. Set $`k=f(a+h)-f(a)=Ah+r(h)` with $`r(h)=o(\lVert h\rVert)`. For sufficiently small $`h`, $`\lVert k\rVert\le(\lVert A\rVert+1)\lVert h\rVert`. In particular $`k` tends to zero. Expand $`g` at $`f(a)`. After subtracting $`D(Ah)` the remaining terms are $`D(r(h))` and the outer remainder $`s(k)`. Boundedness of $`D` makes the first term small compared with $`\lVert h\rVert`. For the second, $`\lVert s(k)\rVert\le\varepsilon\lVert k\rVert` eventually. The previous bound on $`k` makes it small on the same scale. Lean calls Mathlib's pointwise composition rule.

Scope. The outer map need only be differentiable at the image point.
-/

lemma composeAt {g : F → G} {D : F →L[ℝ] G}
    (hf : HasFDerivAt f A a) (hg : HasFDerivAt g D (f a)) :
    HasFDerivAt (g ∘ f) (D.comp A) a :=
  hg.comp a hf

/-!
Theorem. The operator identity

If $`f` is differentiable at $`a` and $`g` is differentiable at $`f(a)`, then $$`D(g\circ f)(a)=Dg(f(a))\circ Df(a).`

Proof. Differentiability gives two specific continuous linear maps, $`Df(a)` and $`Dg(f(a))`, together with their approximation properties. Apply the previous lemma to them. It shows that the composed operator on the right is a valid derivative of $`g\circ f` at $`a`. The unique linear approximation theorem identifies this operator with the derivative on the left. The formal proof uses the operation that extracts the equality of the selected derivative with the map in a proved derivative statement.

Scope. The composition order matters even when all three spaces coincide.
-/

theorem chainRule {g : F → G}
    (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g (f a)) :
    fderiv ℝ (g ∘ f) a = (fderiv ℝ g (f a)).comp (fderiv ℝ f a) :=
  (composeAt hf.hasFDerivAt hg.hasFDerivAt).fderiv

/-!
Example. A cubic after a square

Differentiate $`t\mapsto(t^2)^3` at an arbitrary real $`x`, keeping track of the intermediate value.

Solution. The inner map sends $`x` to $`x^2` and has derivative $`2x`. The outer map is cubing, whose derivative at a real argument $`u` is $`3u^2`. Substitute $`u=x^2` before multiplying. The chain rule gives the scalar product $`3(x^2)^2\cdot 2x=6x^5`. This also works at zero because no step requires dividing by $`x`. Lean applies the derivative rule for a power twice, then simplifies the resulting polynomial.

Scope. Both functions are real valued. Composition of their derivatives is scalar multiplication.
-/

theorem cubicOfSquare (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t^2)^3) (6*x^5) x := by
  convert ((hasDerivAt_id' x).fun_pow 2).fun_pow 3 using 1
  ring

/-!
Exercise. A stationary inner map

Suppose $`Df(a)=0` in the sense that the zero linear map is a derivative of $`f` at $`a`. If $`g` is differentiable at $`f(a)`, prove the zero map differentiates $`g\circ f` at $`a`.

Hint. Apply the first lemma with the zero linear map as the inner approximation.

Solution. The two available derivative statements meet the hypotheses of the composition lemma. It produces the derivative $`Dg(f(a))\circ0` for the composite. Evaluate this map on any vector $`v`. The inner derivative sends $`v` to zero, and linearity of the outer derivative sends that zero to zero again. Thus the composite linear operator agrees with the zero operator at every argument. Replacing it by that operator in the derivative statement proves the claim.

Scope. The outer derivative may be large. Its value on the zero vector is fixed.
-/

theorem stationaryInner {g : F → G}
    (hf : HasFDerivAt f (0 : E →L[ℝ] F) a)
    (hg : DifferentiableAt ℝ g (f a)) :
    HasFDerivAt (g ∘ f) (0 : E →L[ℝ] G) a := by
  simpa using composeAt hf hg.hasFDerivAt

/-!
### Unit 08. Inverting near a point

A Banach space is a normed space in which every Cauchy sequence converges. A continuous linear isomorphism $`L` has a continuous linear inverse. Local inversion needs control of differences at two moving points. The strict derivative condition says that $`\lVert f(x)-f(y)-L(x-y)\rVert` is bounded by $`\varepsilon\lVert x-y\rVert` whenever $`x,y` are sufficiently near $`a`, for each $`\varepsilon>0`.

Lemma. From a continuous derivative to a strict one

If $`f` is $`C^1` near $`a` with derivative $`A` at $`a`, then $`A` is a strict derivative there.

Proof. Fix $`\varepsilon>0`. By continuity of the derivative choose a ball about $`a` where $`\lVert Df(z)-A\rVert<\varepsilon`. The auxiliary function $`q(z)=f(z)-Az` has derivative $`Df(z)-A`. Each segment joining two points in the ball stays in the ball by convexity. The mean value bound applied along that segment yields $`\lVert q(x)-q(y)\rVert\le\varepsilon\lVert x-y\rVert`. Substitution gives the strict derivative estimate. Lean uses Mathlib's result converting positive-order continuous differentiability and the specified ordinary derivative to strict differentiability.

Scope. The estimate is uniform for two points in one sufficiently small ball.
-/

lemma strictAt (hc : ContDiffAt ℝ 1 f a)
    (hf : HasFDerivAt f A a) :
    HasStrictFDerivAt f A a :=
  hc.hasStrictFDerivAt hf one_ne_zero

/-!
Theorem. A local inverse with its derivative

Let $`E` be Banach, $`f:E\to F` be $`C^1` near $`a`, and $`Df(a)=L` a continuous linear isomorphism. Some $`g:F\to E` satisfies $`g(f(x))=x` near $`a`, $`f(g(y))=y` near $`f(a)`, and has strict derivative $`L^{-1}` at $`f(a)`.

Proof. By the lemma $`L` is a strict derivative. For $`y` near $`f(a)` consider $`T_y(x)=x+L^{-1}(y-f(x))`. On a small closed ball about $`a` the strict estimate makes $`T_y` a contraction with factor $`1/2`. Choose $`y` so that $`T_y(a)` lies within half the radius. The ball maps into itself. Iteration converges by completeness since successive differences decay geometrically. The unique fixed point $`g(y)` solves $`f(g(y))=y`, giving both inverse identities locally. Subtracting two fixed point equations yields $`\lVert g(y)-g(z)\rVert\le 2\lVert L^{-1}\rVert\lVert y-z\rVert`. Apply $`L^{-1}` to the strict remainder for those inputs and use this bound to obtain the strict derivative of $`g`. Lean uses Mathlib's strict inverse function theorem.

Scope. The identities hold locally. The total function outside the inverse neighborhood is unrestricted.
-/

theorem localInverse [CompleteSpace E] {L : E ≃L[ℝ] F}
    (hc : ContDiffAt ℝ 1 f a)
    (hf : HasFDerivAt f (L : E →L[ℝ] F) a) :
    ∃ g : F → E, (∀ᶠ x in 𝓝 a, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧
      HasStrictFDerivAt g (L.symm : F →L[ℝ] E) (f a) := by
  have h := strictAt hc hf
  exact ⟨h.localInverse f L a, h.eventually_left_inverse,
    h.eventually_right_inverse, h.to_localInverse⟩

/-!
Example. An inverse branch of squaring

Find a real function $`g` satisfying $`g(x^2)=x` for $`x` near $`2`, with strict derivative $`1/4` at $`4`.

Solution. At $`x=2` the squaring function takes the value $`4` and has derivative $`2\cdot2=4`. To see strictness directly, subtract $`4(x-y)` from $`x^2-y^2` and factor the result as $`(x-y)(x+y-4)`. Near $`(2,2)` the second factor is arbitrarily small. Since the derivative is nonzero, the one-dimensional inverse function theorem gives a local inverse whose derivative at $`4` is the reciprocal of $`4`. This is the branch taking $`4` to $`2`.

Scope. The choice of the base point distinguishes the positive branch.
-/

theorem squareBranch :
    ∃ g : ℝ → ℝ, (∀ᶠ x in 𝓝 (2 : ℝ), g (x^2) = x) ∧
      HasStrictDerivAt g (4 : ℝ)⁻¹ 4 := by
  have h : HasStrictDerivAt (fun x : ℝ => x^2) 4 2 := by
    convert! (hasStrictDerivAt_id (2 : ℝ)).pow 2 using 1
    norm_num [id, Pi.pow_def]
  have nz : (4 : ℝ) ≠ 0 := by norm_num
  refine ⟨h.localInverse _ _ _ nz, h.eventually_left_inverse nz, ?_⟩
  convert h.to_localInverse nz using 1
  norm_num

/-!
Exercise. Local uniqueness

Suppose $`E` is Banach and $`f` has a strict derivative at $`a` that is a continuous linear isomorphism. Two maps $`u,v` satisfy $`u(f(x))=x=v(f(x))` near $`a`. Show that $`u=v` near $`f(a)`.

Hint. Test both maps on the same local inverse image of $`y`.

Solution. The contraction argument for the inverse theorem starts from strict differentiability and therefore applies here. Its inverse map $`g` is continuous at $`f(a)` and takes that point to $`a`. Intersect the input neighborhoods on which the two left inverse identities hold. Shrinking the output neighborhood ensures that $`g(y)` lies in this intersection and $`f(g(y))=y`. Consequently $`u(y)=u(f(g(y)))=g(y)=v(f(g(y)))=v(y)`. The formal proof compares each map separately with the canonical inverse.

Scope. No continuity of either proposed left inverse is assumed.
-/

theorem inverseUnique [CompleteSpace E] {L : E ≃L[ℝ] F}
    (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a) {u v : F → E}
    (hu : ∀ᶠ x in 𝓝 a, u (f x) = x)
    (hv : ∀ᶠ x in 𝓝 a, v (f x) = x) :
    ∀ᶠ y in 𝓝 (f a), u y = v y := by
  filter_upwards [h.localInverse_unique hu, h.localInverse_unique hv]
    with y hy hy' using hy.trans hy'.symm

/-!
### Unit 09. Solving on a level set

Consider an equation $`H(x,y)=H(a,b)` on a product of Banach spaces. A level set is the collection of points satisfying this equation. A local graph describes it by a function $`y=g(x)` close to $`(a,b)`. The derivative $`T=DH(a,b)` has a vertical part $`v\mapsto T(0,v)`, which measures how changing only $`y` affects the output.

Lemma. The vertical equation

For a continuous linear map $`T:E\times F\to G`, its vertical part is bijective precisely when for each $`z\in G` there is exactly one $`v\in F` satisfying $`T(0,v)=z`.

Proof. Write $`B(v)=T(0,v)`. Surjectivity means that for every $`z` there is at least one $`v` with $`B(v)=z`. Injectivity means two vectors with the same output must coincide. Together these yield existence and uniqueness. Conversely, existence for every $`z` proves surjectivity. If $`B(u)=B(v)`, name this common value $`z`. Both vectors solve the equation for $`z` and uniqueness forces $`u=v`. Lean composes $`T` with the inclusion of the second factor.

Scope. This test for bijectivity itself has no completeness requirement.
-/

lemma verticalCriterion (T : E × F →L[ℝ] G) :
    Function.Bijective (T.comp (ContinuousLinearMap.inr ℝ E F)) ↔
      ∀ z : G, ∃! y : F, T (0, y) = z :=
  Function.bijective_iff_existsUnique _

/-!
Theorem. A level set becomes a graph

Let $`E,F,G` be Banach spaces. Suppose $`H:E\times F\to G` is $`C^1` near $`p=(a,b)` with derivative $`T` whose vertical equation is uniquely solvable for every output. A $`C^1` function $`g` near $`a` satisfies $`g(a)=b` and $`H(x,g(x))=H(p)` locally. Every nearby solution lies on this graph.

Proof. Form $`P(x,y)=(x,H(x,y))`. Its derivative sends $`(u,v)` to $`(u,T(u,v))`. For prescribed output $`(u,w)` the remaining equation is $`T(0,v)=w-T(u,0)`, uniquely solvable by hypothesis. This derivative has a bounded inverse by the Banach inverse mapping theorem. Local inversion of $`P` gives a $`C^1` inverse, using the regularity form of the inverse function theorem. Fix the second output at $`H(p)` and take the second component of that inverse as $`g`. The right inverse identity gives the level equation. The left inverse identity puts every nearby solution on the graph, including $`p`. Lean packages Mathlib's implicit function theorem and both identities.

Scope. The graph describes solutions near the specified pair. Other branches may exist elsewhere.
-/

theorem levelGraph [CompleteSpace E] [CompleteSpace F]
    [CompleteSpace G] (p : E × F) (H : E × F → G)
    (T : E × F →L[ℝ] G) (hd : HasFDerivAt H T p)
    (hc : ContDiffAt ℝ 1 H p)
    (hv : ∀ z : G, ∃! y : F, T (0, y) = z) :
    ∃ g : E → F, g p.1 = p.2 ∧ ContDiffAt ℝ 1 g p.1 ∧
      (∀ᶠ x in 𝓝 p.1, H (x, g x) = H p) ∧
      (∀ᶠ q in 𝓝 p, H q = H p → g q.1 = q.2) := by
  have inv : ((fderiv ℝ H p).comp
      (ContinuousLinearMap.inr ℝ E F)).IsInvertible := by
    rw [hd.fderiv]
    let B := T.comp (ContinuousLinearMap.inr ℝ E F)
    have hb : Function.Bijective B := (verticalCriterion T).mpr hv
    have hi : B.ker = ⊥ := LinearMap.ker_eq_bot.mpr hb.1
    have hs : B.range = ⊤ := LinearMap.range_eq_top.mpr hb.2
    change B.IsInvertible
    rw [← ContinuousLinearEquiv.coe_ofBijective B hi hs]
    exact ContinuousLinearMap.isInvertible_equiv
  refine ⟨hc.implicitFunction one_ne_zero inv,
    hc.implicitFunction_apply_self one_ne_zero inv,
    hc.contDiffAt_implicitFunction one_ne_zero inv,
    hc.eventually_apply_implicitFunction one_ne_zero inv, ?_⟩
  exact (hc.eventually_apply_eq_iff_implicitFunction
    one_ne_zero inv).mono fun _ h => h.mp

/-!
Example. An equation with a global graph

Prove that $`g(t)=-t^2` is $`C^1` on the real line and that $`x^2+y=0` holds exactly when $`y=g(x)`.

Solution. The identity function is continuously differentiable, and multiplication and negation preserve this regularity. Their combination $`g(t)=-(t\cdot t)` is therefore $`C^1`. To solve the equation add $`-x^2` to both sides. This gives $`y=-x^2`. Conversely, substituting that expression for $`y` makes the sum zero. Thus every horizontal input has exactly the indicated vertical output, with no restriction on the size of either coordinate.

Scope. In this example simple algebra gives a global solution.
-/

theorem parabolaGraph (x y : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => -(t^2)) ∧
      (x^2 + y = 0 ↔ y = -(x^2)) := by
  refine ⟨by fun_prop, ?_⟩
  constructor <;> intro h <;> linarith

/-!
Exercise. Differentiating a circle constraint

Let a real function $`g` have derivative $`m` at $`a` and satisfy $`x^2+g(x)^2=1` for all $`x` sufficiently near $`a`. Prove $`a+g(a)m=0`.

Hint. Differentiate the equality on a neighborhood and use uniqueness of derivatives.

Solution. The first term has derivative $`2a`. The second is the composition of squaring with $`g`, so its derivative at $`a` is $`2g(a)m`. The sum therefore has derivative $`2a+2g(a)m`. On the specified neighborhood this sum equals the constant function one. The difference quotients at $`a` are consequently the same as those of that constant function, whose derivative is zero. Uniqueness gives $`2a+2g(a)m=0`. Dividing by two gives the result without dividing by the possibly zero $`g(a)`.

Scope. Agreement only at a single point would give no derivative information.
-/

theorem circleSlope {g : ℝ → ℝ} {a m : ℝ}
    (hg : HasDerivAt g m a)
    (h : ∀ᶠ x in 𝓝 a, x^2 + (g x)^2 = 1) :
    a + g a * m = 0 := by
  have hd := ((hasDerivAt_id' a).fun_pow 2).add (hg.fun_pow 2)
  have hc : HasDerivAt (fun x : ℝ => x^2 + (g x)^2) 0 a :=
    (hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq h
  have hm := hd.unique hc
  norm_num at hm
  linarith

/-!
A local graph can be proved to exist before writing down a formula for it. At the north pole of the unit circle, first test the vertical derivative. Then obtain a graph through the pole and use the differentiated constraint to compute its tangent. This approach will also work in situations where solving the defining equation by hand is impractical.

Workshop. The tangent at the north pole

Construct $`g:\mathbb{R}\to\mathbb{R}` with $`g(0)=1`, of class $`C^1` near $`0`, satisfying $`x^2+g(x)^2=1` there. Prove that $`g'(0)=0`.

Hint. Use $`H(x,y)=x^2+y^2` at $`p=(0,1)` and solve the vertical equation for an arbitrary right side.

Solution. The polynomial $`H` is continuously differentiable. At an arbitrary point its derivative sends $`(u,v)` to $`2xu+2yv` by the power and sum rules. At $`p` this reduces to $`2v`. For every real $`z`, the vertical equation $`2v=z` has the unique solution $`v=z/2`. Apply the level graph theorem to obtain $`g` through $`p` with the desired regularity. Because $`H(p)=1`, its local level equation is the circle constraint. Continuous differentiability gives a derivative $`m` at zero. The preceding exercise now reads $`0+g(0)m=0`. Since $`g(0)=1`, this forces $`m=0`. The horizontal tangent follows without choosing a square root.

Scope. The conclusion is local at the north pole and does not parametrize the entire circle.
-/

theorem circleChart :
    ∃ g : ℝ → ℝ, g 0 = 1 ∧ ContDiffAt ℝ 1 g 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), x^2 + (g x)^2 = 1) ∧
      HasDerivAt g 0 0 := by
  let H := fun p : ℝ × ℝ => p.1^2 + p.2^2
  let p : ℝ × ℝ := (0, 1)
  have hH : ContDiffAt ℝ 1 H p := by
    unfold H
    fun_prop
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
  have he := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2
  have hh := hd.fun_add he
  have hv : ∀ z : ℝ, ∃! y : ℝ, fderiv ℝ H p (0, y) = z := by
    unfold H
    rw [hh.fderiv]
    intro z
    refine ⟨z / 2, ?_, ?_⟩
    · norm_num [p]
      ring
    · intro y h
      norm_num [p] at h
      linarith
  obtain ⟨g, hg, hc, hl, _⟩ := levelGraph p H _
    (hH.differentiableAt one_ne_zero).hasFDerivAt hH hv
  change g 0 = 1 at hg
  have heq : ∀ᶠ x in 𝓝 (0 : ℝ), x^2 + (g x)^2 = 1 := by
    simpa [p, H] using hl
  have dg : HasDerivAt g (deriv g 0) 0 :=
    (hc.differentiableAt one_ne_zero).hasDerivAt
  have hz := circleSlope dg heq
  simp [hg] at hz
  rw [hz] at dg
  exact ⟨g, hg, hc, heq, dg⟩

end Atlas.C2
end

/-!
## 17. Integrals and measure

[Page 63](books/Manifolds.pdf#page=63)

### What exactly is being integrated?

A measure assigns a nonnegative size to measurable sets, gives the empty set size zero and adds over countably many disjoint sets. The Borel sets are generated by open sets using complements and countable unions. Lebesgue measure is normalized so the unit interval has length one and ordinary boxes have the product of their side lengths.

A nonnegative simple function has finitely many values on measurable pieces. Its integral adds each value times the size of its piece. For a nonnegative measurable function take the supremum over simple functions below it. A signed function is integrable when measurable up to a null set and its absolute integral is finite. Subtract the integrals of its positive and negative parts.

-/

noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace Atlas.C3

variable {a b c d : ℝ} {S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-!
### Unit 10. Measuring a rectangle

Think of a thin plate cut from a sheet of uniform density. Its mass is density times area. The first step is to translate area into the measure of a product set. Throughout this chapter $`dz` means Lebesgue measure, and a set integral uses the measure restricted to the indicated set. Bounds on a set have no orientation.

Lemma. The length of a closed interval

For real numbers $`a\le b`, the real-valued Lebesgue measure of $`[a,b]` is $`b-a`. This includes an interval consisting of a single point.

Proof. Lebesgue measure assigns length to intervals. The library formula for the real measure of an arbitrary closed interval is $`\max(b-a,0)`, because the interval is empty for $`b<a`. The hypothesis gives $`0\le b-a` by subtracting $`a` from both sides. The maximum therefore chooses the first argument. In particular, when $`a=b` the formula gives zero even though the set contains its endpoint.

Scope. The order assumption removes the maximum from the length formula.
-/

lemma sideLength (h : a ≤ b) :
    volume.real (Icc a b) = b - a := by
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr h)]

/-!
Theorem. Weighing a rectangular plate

For $`a\le b`, $`c\le d` and any real constant $`q`, $$`\int_{[a,b]\times[c,d]}q\,dz=(b-a)(d-c)q.`

Proof. Write $`R=[a,b]\times[c,d]`. The integral of a constant on a finite-measure set is its value multiplied by the measure of that set. To compute this measure, use the defining rectangle property of product measure. The two-dimensional measure of $`R` is the product of the one-dimensional measures of its two factors. Apply the side-length lemma first to $`[a,b]`, then to $`[c,d]`. Multiplication by $`q` gives the formula. Its validity for signed $`q` lets us also interpret the result as total charge.

Scope. Real scalar multiplication in the integral reduces to ordinary multiplication.
-/

theorem constantRectangle (h : a ≤ b) (k : c ≤ d) (q : ℝ) :
    (∫ _z in (Icc a b ×ˢ Icc c d), q) =
      (b - a) * (d - c) * q := by
  rw [setIntegral_const]
  change (volume.prod volume).real (Icc a b ×ˢ Icc c d) * q = _
  rw [measureReal_prod_prod, sideLength h, sideLength k]

/-!
Example. A plate crossing an axis

A plate fills $`[-1,2]\times[1,5]`. With constant density $`3` in the chosen units, its total mass is $`36`.

Solution. Both intervals have their endpoints in increasing order. The horizontal side runs one unit to the left of the origin and two units to its right, so its length is $`2-(-1)=3`. The vertical side has length $`5-1=4`. Thus the plate has area $`12`. Insert the density in the constant integral formula to obtain $`12\cdot3=36`. The negative coordinate of the left edge does not introduce a sign.

Scope. The density is constant throughout the plate, including its boundary.
-/

theorem plateMass :
    (∫ _z in (Icc (-1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 5), (3 : ℝ)) = 36 := by
  rw [constantRectangle (by norm_num) (by norm_num)]
  norm_num

/-!
Exercise. When a side collapses

Show that the integral of a constant $`q` over $`[x,x]\times[c,d]` vanishes for every choice of real $`x,c,d,q`.

Hint. Apply the length formula to just one factor. Check whether the other endpoints need ordering.

Solution. Begin with the integral of a constant and express the area as a product of two real measures. The first measure is $`x-x=0` by the side-length lemma with the reflexive inequality $`x\le x`. The second factor can be left unevaluated. Its product with zero is zero, whether $`[c,d]` is an ordinary interval or empty. Multiplying by $`q` preserves this value. This argument explains why the claim needs no hypothesis involving $`c` and $`d`.

Scope. A line segment can have positive length and still have zero area.
-/

theorem degeneratePlate (x c d q : ℝ) :
    (∫ _z in (Icc x x ×ˢ Icc c d), q) = 0 := by
  rw [setIntegral_const]
  change (volume.prod volume).real (Icc x x ×ˢ Icc c d) * q = _
  rw [measureReal_prod_prod, sideLength le_rfl]
  simp

/-!
### Unit 11. Recognizing integrable functions

To say that $`f` is integrable on $`S` means that it is measurable up to a null set there and that the extended nonnegative integral $`\int_S |f|` is finite. A default value of zero for a real integral cannot certify integrability. Continuity on a compact rectangle supplies both ingredients. A second route is to dominate a measurable function by one already known to be integrable. These tests let us justify a calculation before starting it.

Lemma. Compact boxes

For any real endpoints $`a,b,c,d`, the rectangle $`[a,b]\times[c,d]` is a compact subset of the plane.

Proof. Each closed bounded interval in the real line is compact by the Heine--Borel theorem, including the empty interval when the bounds are reversed. The product theorem for compact sets applied to these two intervals gives compactness of the rectangle in the product topology. One can see why in terms of sequences. Extract a converging subsequence of first coordinates, then a further subsequence with converging second coordinates. Both limits stay in their respective intervals.

Scope. The product topology agrees with the topology from the maximum norm.
-/

lemma compactBox (a b c d : ℝ) :
    IsCompact (Icc a b ×ˢ Icc c d) :=
  isCompact_Icc.prod isCompact_Icc

/-!
Theorem. Continuity is enough on the box

Let $`R=[a,b]\times[c,d]`. A real function on the plane whose restriction to $`R` is continuous is integrable on $`R`.

Proof. The preceding lemma makes $`R` compact. A continuous restriction to a compact set is bounded, so there is a constant $`M` with $`|f(z)|\le M` throughout $`R`. The restriction is measurable and $`R` has finite measure. Consequently the integral of $`|f|` is at most $`M` times the area of $`R`. The library theorem on continuous functions on compact sets combines precisely these facts. Apply it with $`R` as the compact set and the given relative continuity as its second input.

Scope. Behavior outside the rectangle plays no role in this test.
-/

theorem continuousBox
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    IntegrableOn f (Icc a b ×ˢ Icc c d) :=
  hf.integrableOn_compact (compactBox a b c d)

/-!
Example. A saddle on a bounded patch

On every closed rectangle with finite real endpoints, the signed height function $`f(x,y)=x^2-y^2` is integrable.

Solution. Each coordinate projection is continuous on the entire product space. Composing with the square operation preserves continuity, and the difference of the two resulting functions is again continuous. Restrict this global continuous function to the chosen rectangle and apply the compact-box integrability theorem. This verifies integrability even on boxes that meet both sides of the lines $`x=\pm y`, where the height changes sign. It also avoids computing separate bounds on the positive and negative parts.

Scope. The assertion concerns absolute integrability on each individual bounded box.
-/

theorem saddleIntegrable (a b c d : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => z.1 ^ 2 - z.2 ^ 2)
      (Icc a b ×ˢ Icc c d) :=
  continuousBox
    ((continuous_fst.pow 2).sub (continuous_snd.pow 2)).continuousOn

/-!
Exercise. A rough surface beneath a continuous roof

Suppose $`S` is a measurable subset of a closed rectangle, $`f` is measurable and $`g` is continuous on the plane. If $`|f|\le g` on $`S`, prove that $`f` is integrable on $`S`.

Hint. First establish integrability of the roof on the larger rectangle, then restrict the measure.

Solution. Continuity of $`g` gives integrability on the rectangle. Since $`S` lies inside it, restriction preserves integrability of $`g`. For the restricted measure, almost every point belongs to $`S`, so the pointwise estimate gives $`\lVert f\rVert\le g` almost everywhere. Measurability of $`f` implies the almost-everywhere strong measurability required for the comparison test. Apply that test with majorant $`g`. It bounds the integral of the norm of $`f` by a finite integral and proves the assertion.

Scope. No continuity of the dominated function or regularity of the boundary is needed.
-/

theorem dominatedBox {g : ℝ × ℝ → ℝ}
    (hS : S ⊆ Icc a b ×ˢ Icc c d)
    (hg : Continuous g) (hf : Measurable f)
    (h : ∀ z ∈ S, |f z| ≤ g z) (hm : MeasurableSet S) :
    IntegrableOn f S := by
  have hi := (continuousBox hg.continuousOn).mono_set hS
  apply Integrable.mono' hi hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hm] with z hz
  exact (Real.norm_eq_abs _).trans_le (h z hz)

/-!
### Unit 12. Slices and iterated integrals

A double integral can sometimes be evaluated one variable at a time. At fixed $`x`, integrate along the vertical slice. The resulting number depends on $`x` and supplies the integrand for the second step. Fubini's theorem justifies this procedure under absolute integrability. When variables separate, the calculation reduces further to multiplication of two ordinary integrals.

Lemma. Separated factors

If $`u` is integrable on $`s\subseteq\mathbb R` and $`v` on $`t\subseteq\mathbb R`, then $$`\int_{s\times t}u(x)v(y)\,dz=\left(\int_s u\right)\left(\int_t v\right).`

Proof. Product measure restricted to $`s\times t` is the product of the two restricted measures. The integrability theorem for products of independent factors therefore makes $`(x,y)\mapsto u(x)v(y)` integrable there. Now apply Fubini's theorem. For fixed $`x`, the factor $`u(x)` comes outside the inner integral. The remaining quantity $`\int_t v` is independent of $`x`, so it can also come outside the outer integral. The two factors left are exactly the ones in the stated order.

Scope. The two separate integrability assumptions permit unbounded factors and unbounded regions.
-/

lemma separateFactors (u v : ℝ → ℝ) (s t : Set ℝ)
    (hu : IntegrableOn u s) (hv : IntegrableOn v t) :
    (∫ z in s ×ˢ t, u z.1 * v z.2) =
      (∫ x in s, u x) * ∫ y in t, v y := by
  have hi : IntegrableOn (fun z => u z.1 * v z.2) (s ×ˢ t) := by
    unfold IntegrableOn
    change Integrable _ ((volume.prod volume).restrict _)
    rw [← Measure.prod_restrict]
    exact hu.mul_prod hv
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp_rw [integral_const_mul, integral_mul_const]

/-!
Theorem. Vertical slicing

If $`f` is continuous on $`R=[a,b]\times[c,d]`, then $$`\int_R f(z)\,dz=\int_{[a,b]}\left(\int_{[c,d]} f(x,y)\,dy\right)dx.`

Proof. Fubini's theorem for a product of restricted measures states that an integrable function has the same integral as its successive slice integrals. To meet its main hypothesis, use continuity on the compact rectangle as in the previous unit. The product formula for restricted measures identifies the region on the left with the product of the two sets of integration on the right. Applying Fubini with the horizontal coordinate first in the product makes the vertical coordinate the inner integration variable.

Scope. Both inner and outer integrals are set integrals, including for reversed bounds.
-/

theorem sliceBox (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    (∫ z in Icc a b ×ˢ Icc c d, f z) =
      ∫ x in Icc a b, ∫ y in Icc c d, f (x, y) :=
  setIntegral_prod f (continuousBox hf)

/-!
Example. A mixed moment of the unit square

Compute the integral of the product of the coordinates over the unit square. Its value is $`\int_{[0,1]^2}xy\,dz=1/4`.

Solution. Use $`u(x)=x` and $`v(y)=y`. Both functions are continuous on $`[0,1]` and hence integrable there. The separation lemma reduces the desired integral to the square of $`\int_{[0,1]} x\,dx`. Since a singleton has zero measure, dropping the lower endpoint leaves this integral unchanged. In increasing order the resulting half-open integral equals the usual interval integral. The antiderivative $`x^2/2` gives $`(1^2-0^2)/2=1/2`. Squaring gives $`1/4`.

Scope. The endpoint convention matters when translating between the two integral notations.
-/

theorem unitMoment :
    (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z.1 * z.2) =
      1 / 4 := by
  have hi : IntegrableOn (fun x : ℝ => x) (Icc 0 1) :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  rw [separateFactors (fun x => x) (fun x => x) _ _ hi hi,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (show (0 : ℝ) ≤ 1 from zero_le_one), integral_id]
  norm_num

/-!
Exercise. Turn the slices around

Assume $`g` is integrable on $`s\times t`. Show that $`\int_s\int_t g(x,y)\,dy\,dx=\int_t\int_s g(x,y)\,dx\,dy`.

Hint. Apply Fubini once on each product, swapping the variables in the second integrand.

Solution. Fubini first identifies the left side with the product integral of $`g`. The coordinate exchange $`(y,x)\mapsto(x,y)` transports the product measure on $`t\times s` to the product measure on $`s\times t`. Thus the same number is the product integral of the swapped function on $`t\times s`. This function inherits integrability under the exchange. Apply Fubini a second time to the new product. Evaluating the swapped function at $`(y,x)` gives $`g(x,y)`, as required.

Scope. Separate existence of two iterated integrals alone does not justify this exchange.
-/

theorem exchangeAxes (s t : Set ℝ) (g : ℝ × ℝ → ℝ)
    (hg : IntegrableOn g (s ×ˢ t)) :
    (∫ x in s, ∫ y in t, g (x, y)) =
      ∫ y in t, ∫ x in s, g (x, y) := by
  have hs : IntegrableOn (fun z => g z.swap) (t ×ˢ s) := hg.swap
  rw [← setIntegral_prod g hg, ← setIntegral_prod_swap s t g,
    setIntegral_prod _ hs]
  rfl

/-!
### Unit 13. Regions cut from a box

For a set $`T`, the indicator applied to $`f` agrees with $`f` on $`T` and equals zero elsewhere. It lets us keep a simple outer rectangle while encoding an irregular region in the function. In this unit $`S` and $`T` are planar sets. We will use the same device to compare regions and then to cut a hole in a plate.

Lemma. Clipping a function

If $`T` is measurable, then for every planar set $`S` and real function $`f` one has $`\int_S\mathbf 1_T f=\int_{S\cap T} f`.

Proof. Integrating on $`S` means integrating against the measure restricted to $`S`. For that measure, the indicator identity restricts integration once more, this time to $`T`. Since $`T` is measurable, the two restrictions combine into the restriction to $`S\cap T`. This gives the formula. In formal computations a real integral has value zero by convention when its function is nonintegrable. The two sides here use equivalent restrictions, so this identity also respects that convention.

Scope. An equality of integral values alone does not certify integrability.
-/

lemma clipRegion (hT : MeasurableSet T) :
    (∫ z in S, T.indicator f z) = ∫ z in S ∩ T, f z :=
  setIntegral_indicator hT

/-!
Theorem. More room for a nonnegative integrand

Suppose $`T\subseteq S` are measurable, $`f` is integrable on $`S`, and $`f(z)\ge0` on $`S`. Then $`\int_T f\le\int_S f`.

Proof. Since $`S\cap T=T`, the clipping lemma rewrites the smaller integral as the integral of $`\mathbf 1_T f` over $`S`. That clipped function is integrable because $`f` is integrable on $`S` and $`T` is measurable. At a point of $`T`, its value equals $`f`. At a point of $`S` outside $`T`, its value is zero and hence at most $`f`. These two cases establish the comparison almost everywhere for the measure restricted to $`S`. Monotonicity of the integral gives the inequality.

Scope. The sign assumption is essential when the integration region grows.
-/

theorem encloseRegion (h : T ⊆ S) (hT : MeasurableSet T)
    (hf : IntegrableOn f S) (hp : ∀ z ∈ S, 0 ≤ f z)
    (hS : MeasurableSet S) :
    (∫ z in T, f z) ≤ ∫ z in S, f z := by
  rw [← inter_eq_self_of_subset_right h, ← clipRegion hT]
  apply integral_mono_ae (hf.indicator hT) hf
  filter_upwards [ae_restrict_mem hS] with z hz
  by_cases ht : z ∈ T
  · simp [ht]
  · simpa [ht] using hp z hz

/-!
Example. Area without drawing the boundary

If a measurable set $`T` lies inside the unit square, the integral of the constant function $`1` over $`T` is at most $`1`.

Solution. Take the unit square as $`S` and choose $`f` identically one. This function is continuous, so it is integrable on the square, and it is nonnegative. The square is measurable because it is a product of closed intervals. The comparison theorem bounds the desired integral by the integral of $`1` over that rectangle. The constant rectangle formula evaluates the upper bound as $`(1-0)(1-0)\cdot1=1`. No description of the shape of $`T` is needed.

Scope. The smaller region may have many connected components.
-/

theorem unitSquareBound
    (h : T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (ht : MeasurableSet T) :
    (∫ _z in T, (1 : ℝ)) ≤ 1 := by
  have hi := encloseRegion (f := fun _ => 1) h ht
    (continuousBox continuousOn_const) (fun _ _ => zero_le_one)
    (measurableSet_Icc.prod measurableSet_Icc)
  rw [constantRectangle zero_le_one zero_le_one] at hi
  simpa using hi

/-!
Exercise. Subtract a hole

Let $`T\subseteq S` be a measurable patch within a plate. If $`f` is integrable on $`S`, prove $`\int_{S\setminus T} f=\int_S f-\int_T f`.

Hint. Add the patch integral to both sides, then use a disjoint union.

Solution. Integrability on $`S` passes to the two subsets $`S\setminus T` and $`T`. They are disjoint by construction, and their union equals $`S` because $`T\subseteq S`. Additivity of the integral over a disjoint union applies with the measurable set $`T` as the second piece. It gives $`\int_{S\setminus T} f+\int_T f=\int_S f`. Subtract the patch integral from both sides. This argument also works for a density that changes sign.

Scope. Only the removed patch is required to be measurable here.
-/

theorem removePatch (h : T ⊆ S) (ht : MeasurableSet T)
    (hf : IntegrableOn f S) :
    (∫ z in S \ T, f z) = (∫ z in S, f z) - ∫ z in T, f z := by
  apply eq_sub_of_add_eq
  rw [← setIntegral_union disjoint_sdiff_left ht
    (hf.mono_set sdiff_subset) (hf.mono_set h),
    sdiff_union_of_subset h]

/-!
### Unit 14. Boundaries of measure zero

The interior $`S^\circ` consists of points with a neighborhood contained in $`S`. The closure $`\overline S` consists of points whose every neighborhood meets $`S`. Their difference is the frontier $`\partial S`. A bounded set with a null frontier is called Jordan measurable. Here we investigate the consequence that choosing which boundary points to include cannot change an integral.

Lemma. Delete the entire boundary

Suppose the frontier of a planar set $`S` has measure zero. For any real function $`f`, the integrals over $`S^\circ` and $`S` agree.

Proof. The inclusion $`S^\circ\subseteq S` is automatic. A point of $`S` outside $`S^\circ` belongs to $`\overline S\setminus S^\circ`, so the set on which membership differs lies inside the null frontier. Thus the two membership predicates are equal almost everywhere, meaning outside a set of measure zero. The library comparison for integrals over almost-everywhere equal sets identifies the two restricted measures and hence their integrals. This comparison does not require boundedness of the sets.

Scope. The null frontier assumption remains useful on unbounded regions.
-/

lemma eraseBoundary (h : volume (frontier S) = 0) :
    (∫ z in interior S, f z) = ∫ z in S, f z :=
  setIntegral_congr_set (interior_ae_eq_of_null_frontier h)

/-!
Theorem. The boundary sandwich

If $`\partial S` is null and $`S^\circ\subseteq T\subseteq\overline S`, then $`\int_T f=\int_S f` for every real function on the plane.

Proof. Outside the null frontier, membership in $`S^\circ` and in $`\overline S` each agrees with membership in $`S`. Work at such a point $`z`. If $`z\in T`, the second inclusion gives $`z\in\overline S` and therefore $`z\in S`. Conversely if $`z\in S`, then $`z\in S^\circ`, so the first inclusion gives $`z\in T`. The sets $`S` and $`T` therefore agree almost everywhere. Replace one by the other under the integral using equality of the restricted measures.

Scope. The intermediate set can select any subset of the boundary.
-/

theorem boundarySandwich (h : volume (frontier S) = 0)
    (h₁ : interior S ⊆ T) (h₂ : T ⊆ closure S) :
    (∫ z in T, f z) = ∫ z in S, f z := by
  apply setIntegral_congr_set
  filter_upwards [interior_ae_eq_of_null_frontier h,
    closure_ae_eq_of_null_frontier h] with z hi hc
  exact ⟨fun hz => hc.mp (h₂ hz), fun hz => h₁ (hi.mpr hz)⟩

/-!
Example. A square viewed as a ball

In $`\mathbb R\times\mathbb R` with the maximum norm, the boundary of the closed ball centered at any $`p` with real radius $`r` has measure zero.

Solution. For positive $`r`, the closed ball in the maximum norm is a square with faces parallel to the coordinate axes. Its frontier is the sphere of radius $`r`. The same frontier identity holds at $`r=0`, when the ball is a singleton, and for negative $`r`, when both sets are empty. Apply the finite-dimensional sphere theorem to the product Lebesgue measure. Its key observation for positive radius is that the sphere lies in arbitrarily thin concentric shells whose volumes tend to zero by dilation.

Scope. The product norm draws squares, while the Euclidean norm draws disks.
-/

theorem squareRim (p : ℝ × ℝ) (r : ℝ) :
    volume (frontier (closedBall p r)) = 0 := by
  rw [frontier_closedBall']
  exact Measure.addHaar_sphere (volume.prod volume) p r

/-!
Exercise. Omit the rim

Show that for every center $`p`, real radius $`r` and function $`g` on the plane, $`\int_{B(p,r)}g=\int_{\overline B(p,r)}g` in the maximum norm.

Hint. Identify the interior of a closed ball, including the zero-radius case.

Solution. Put $`S=\overline B(p,r)`, where this notation denotes the closed metric ball. Its frontier has measure zero by the preceding example. The deletion lemma replaces integration over $`S` by integration over its interior. In this nontrivial normed space, the interior equals the open ball. Indeed points strictly within the radius have a small ball of their own inside $`S`, and points at a positive limiting radius can be moved radially outward. For radius zero the singleton has empty interior, as required.

Scope. For negative radii both balls are empty by definition.
-/

theorem omitRim (p : ℝ × ℝ) (r : ℝ) (g : ℝ × ℝ → ℝ) :
    (∫ z in ball p r, g z) = ∫ z in closedBall p r, g z := by
  simpa only [interior_closedBall'] using
    eraseBoundary (f := g) (squareRim p r)

/-!
### Unit 15. Passing to an infinite endpoint

An integral over a half-line can be approached by truncation. For a signed function, cancellation may make the truncated integrals converge even if the absolute integral diverges. We first assume absolute integrability. Then we give a test that proves it directly when a nonnegative integrand has a primitive with a finite limiting value. The model calculation will be exponential decay.

Lemma. Truncation on a half-line

If $`u` is integrable on $`(a,\infty)`, then $`\int_a^b u(x)\,dx` tends to $`\int_{(a,\infty)}u` as $`b\to+\infty`.

Proof. For all sufficiently large $`b` the interval integral equals the integral on $`(a,b]`. At every fixed $`x>a`, the indicator of this interval eventually takes the value one. Multiplying $`u` by these indicators gives pointwise convergence to $`u` on the half-line. The common absolute bound is $`|u|`, which is integrable by hypothesis. This is the dominated convergence argument behind the library truncation theorem. Instantiate that theorem with the endpoint function $`b\mapsto b`, which itself tends to positive infinity.

Scope. This implication assumes absolute integrability before taking the limit.
-/

lemma truncateTail {u : ℝ → ℝ} (h : IntegrableOn u (Ioi a)) :
    Tendsto (fun b => ∫ x in a..b, u x) atTop
      (𝓝 (∫ x in Ioi a, u x)) :=
  intervalIntegral_tendsto_integral_Ioi a h tendsto_id

/-!
Theorem. Finite rise controls a positive derivative

Suppose $`U'(x)=u(x)` for $`x\ge a`, $`u(x)\ge0` for $`x>a` and $`U(x)\to L\in\mathbb R` as $`x\to\infty`. Then $`u` is integrable on $`(a,\infty)` and its integral is $`L-U(a)`.

Proof. The nonnegative derivative makes $`U` increasing, with total rise bounded by $`L-U(a)`. The library theorem for a nonnegative derivative on a half-line turns these hypotheses into integrability. Its finite-interval argument uses the fundamental theorem for a differentiable primitive with derivative of fixed sign, followed by exhaustion of the half-line. For each upper endpoint $`b>a`, the integral is $`U(b)-U(a)`. Letting $`b` increase gives $`L-U(a)`. Lean records both the integrability conclusion and the value using the paired half-line theorems.

Scope. A derivative at the lower endpoint supplies the required right continuity.
-/

theorem positiveTail {u U : ℝ → ℝ} {L : ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt U (u x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ u x)
    (hl : Tendsto U atTop (𝓝 L)) :
    IntegrableOn u (Ioi a) ∧ (∫ x in Ioi a, u x) = L - U a :=
  ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl⟩

/-!
Example. Exponential tails

For any real $`a`, the function $`x\mapsto e^{-x}` is integrable on $`(a,\infty)` and $`\int_{(a,\infty)}e^{-x}\,dx=e^{-a}`.

Solution. Choose $`U(x)=-e^{-x}`. Differentiating the exponential introduces the derivative $`-1` of its inner function. The outer minus sign cancels this factor, so $`U'(x)=e^{-x}`. This quantity is positive everywhere. As $`x` tends to positive infinity the exponential decays to zero, and its negative has the same limit. The preceding theorem gives integrability together with the value $`0-(-e^{-a})=e^{-a}`. The sign of $`a` does not affect the argument.

Scope. The lower limit is any finite real number.
-/

theorem exponentialTail (a : ℝ) :
    IntegrableOn (fun x => Real.exp (-x)) (Ioi a) ∧
    (∫ x in Ioi a, Real.exp (-x)) = Real.exp (-a) := by
  have hd : ∀ x ∈ Ici a,
      HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x :=
    fun x _ => by simpa using! (hasDerivAt_id' x).neg.exp.neg
  have hl := Real.tendsto_exp_neg_atTop_nhds_zero.neg
  simpa using positiveTail hd (fun x _ => (Real.exp_pos _).le) hl

/-!
Exercise. The ordinary improper limit

For fixed $`a`, prove that the finite-interval integrals $`\int_a^b e^{-x}\,dx` converge to $`e^{-a}` as $`b` tends to positive infinity.

Hint. The preceding example supplied two conclusions. Use them separately.

Solution. Take the integrability conclusion from the exponential-tail computation. The truncation lemma now guarantees that the finite-interval integrals converge to the half-line integral. Use the second conclusion of the same example to replace that limit by $`e^{-a}`. This argument separates two useful tasks. The first is to obtain a genuine convergence theorem for increasing endpoints. The second is to evaluate the resulting integral, which was possible here by choosing a simple primitive.

Scope. The parameter tending to infinity is a real endpoint.
-/

theorem exponentialLimit (a : ℝ) :
    Tendsto (fun b => ∫ x in a..b, Real.exp (-x))
      atTop (𝓝 (Real.exp (-a))) := by
  obtain ⟨hi, hv⟩ := exponentialTail a
  exact hv ▸ truncateTail hi

/-!
A density $`e^{-(x+y)}` extends across the entire plane. We want its mass in the region to the right of $`a` and above $`b`. There are two independent questions. Does the unbounded region carry finite mass, and how does that mass depend on the corner? Begin with integrability before simplifying the integral.

Workshop. An unbounded plate with finite mass

For real $`a,b`, prove integrability of $`e^{-(x+y)}` on $`(a,\infty)\times(b,\infty)` and compute the mass there as $`e^{-(a+b)}`.

Hint. Separate the exponential. Write the restricted area measure as a product of restricted line measures.

Solution. First, the exponential addition law gives $`e^{-(x+y)}=e^{-x}e^{-y}`. Apply the tail computation at $`a` and $`b`. It gives integrability of the two factors on their respective half-lines, together with the values $`e^{-a}` and $`e^{-b}`. Next identify restricted planar measure with the product of those two restricted line measures. The product integrability theorem now proves absolute integrability of the density on the entire quadrant. Finally apply the separated-factors lemma. The integral is $`e^{-a}e^{-b}`, and the same exponential law combines these factors into $`e^{-(a+b)}`. In particular the corner $`(0,0)` gives unit mass.

Scope. Both the finite mass and the formula for it are formal conclusions.
-/

theorem quadrantMass (a b : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => Real.exp (-(z.1 + z.2)))
      (Ioi a ×ˢ Ioi b) ∧
    (∫ z in Ioi a ×ˢ Ioi b, Real.exp (-(z.1 + z.2))) =
      Real.exp (-(a + b)) := by
  obtain ⟨ha, ha'⟩ := exponentialTail a
  obtain ⟨hb, hb'⟩ := exponentialTail b
  simp_rw [neg_add, Real.exp_add]
  constructor
  · unfold IntegrableOn
    change Integrable _ ((volume.prod volume).restrict _)
    rw [← Measure.prod_restrict]
    exact ha.mul_prod hb
  · rw [separateFactors _ _ _ _ ha hb, ha', hb']

end Atlas.C3
end

/-!
## 18. Changing coordinates

[Page 77](books/Manifolds.pdf#page=77)

### Why does area acquire a factor?

The derivative within a set uses only increments ending inside that set. An image $`F(S)` consists of values $`F(x)` with $`x\in S`. The injectivity test on $`S` asks whether equal values force equal inputs there. Without it, integrating over the source may count part of the target more than once.

In finite-dimensional space we use a translation-invariant volume, also called an additive Haar measure, finite on compact sets and positive on nonempty open sets. Both sides of the transformation formula use the same normalization. The absolute determinant measures size. Later we retain its sign to track orientation.

-/

noncomputable section
open Set MeasureTheory Filter Topology
namespace Atlas.C4

variable {ι X : Type*} [TopologicalSpace X] {K : Set X}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]
variable {s : Set E} {F : E → E} {D : E → E →L[ℝ] E}

/-!
### Unit 16. Combining local data

A continuous partition of unity on $`K\subseteq X` is a family of continuous nonnegative weights $`\rho_i` summing to one on $`K` and at most one everywhere. The family of supports is locally finite. Each point has a neighborhood meeting only finitely many of the sets where weights are nonzero. Put $`I_x=\{i:\rho_i(x)\ne0\}`. Every sum over $`I_x` is finite, even for an infinite family.

Lemma. Finding an active weight

For any partition of unity on $`K` and each $`x\in K`, there is an index $`i` with $`0<\rho_i(x)\le1`.

Proof. Fix $`x\in K`. If all the weights were nonpositive at $`x`, nonnegativity would force every one of them to vanish there, contradicting their sum of one. This proves existence of a positive weight, the first partition property used by Lean. To bound it from above, separate this single term from the finite sum of active terms. The remaining terms have nonnegative sum. Consequently the selected term is at most the full sum, which is one.

Scope. The index may depend on the point being considered.
-/

lemma activeWeight (ρ : PartitionOfUnity ι X K) {x : X} (hx : x ∈ K) :
    ∃ i, 0 < ρ i x ∧ ρ i x ≤ 1 := by
  obtain ⟨i, hi⟩ := ρ.exists_pos hx
  exact ⟨i, hi, ρ.le_one i x⟩

/-!
Theorem. Weights adapted to an open cover

In a normal paracompact space $`X`, let $`K` be closed and $`U_i` an open cover of $`K`. There exists a partition of unity on $`K` with $`\overline{\{x:\rho_i(x)\ne0\}}\subseteq U_i` for every $`i`.

Proof. Normality allows disjoint closed sets to be separated by open neighborhoods. Paracompactness supplies locally finite open refinements of covers. Apply the continuous partition theorem with the given closed set, open family and covering inclusion. Its construction first obtains locally finite continuous bumps $`b_i` supported inside $`U_i`, valued in $`[0,1]`, with some bump equal to one near each covered point. In a well-order of the indices use $`\rho_i=b_i\prod_{j<i}(1-b_j)`. Locally only finitely many factors matter. Their telescoping sum gives $`1-\prod_j(1-b_j)`, equal to one on $`K` and at most one elsewhere. Each weight vanishes wherever its own bump vanishes.

Scope. This is the continuous partition theorem. Smooth partitions require additional arguments.
-/

theorem subordinateFamily [NormalSpace X] [ParacompactSpace X]
    (hK : IsClosed K) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ ρ : PartitionOfUnity ι X K, ρ.IsSubordinate U :=
  PartitionOfUnity.exists_isSubordinate hK U ho hc

/-!
Example. Reconstructing one measurement

For any real-valued function $`g` on $`X` and any $`x\in K`, the sum of its weighted copies satisfies $`\sum_{i\in I_x}\rho_i(x)g(x)=g(x)`.

Solution. The point $`x` is fixed, so the value $`g(x)` is identical in each term. Distributivity in the finite sum lets us factor it out on the right, giving $`(\sum_{i\in I_x}\rho_i(x))g(x)`. The indices outside $`I_x` would contribute only zeros. Thus the sum in parentheses is the full sum of weights, equal to one because $`x\in K`. Multiplication by this one leaves the measured value unchanged.

Scope. Continuity of the measurement is irrelevant for this pointwise identity.
-/

theorem recoverValue (ρ : PartitionOfUnity ι X K)
    {x : X} (hx : x ∈ K) (g : X → ℝ) :
    (∑ i ∈ ρ.finsupport x, ρ i x * g x) = g x := by
  rw [← Finset.sum_mul, ρ.sum_finsupport hx, one_mul]

/-!
Exercise. Blending preserves upper bounds

Suppose $`x\in K` and the real numbers $`g_i(x)` are at most $`M` for every $`i\in I_x`. Prove $`\sum_{i\in I_x}\rho_i(x)g_i(x)\le M`.

Hint. Multiply each local estimate by its own weight before summing.

Solution. For every active index, multiplication by the nonnegative weight preserves the given inequality, yielding $`\rho_i(x)g_i(x)\le\rho_i(x)M`. The index set is finite, so these inequalities can be added. The resulting upper bound is the sum of the weighted copies of a single constant $`M`. The reconstruction identity applied to the constant function $`g=M` evaluates this sum as $`M`. No bound is needed on contributions with zero weight, and $`M` may be negative.

Scope. Only weights active at the specified point enter the estimate.
-/

theorem localBound (ρ : PartitionOfUnity ι X K)
    {x : X} (hx : x ∈ K) (g : ι → X → ℝ) {M : ℝ}
    (h : ∀ i ∈ ρ.finsupport x, g i x ≤ M) :
    (∑ i ∈ ρ.finsupport x, ρ i x * g i x) ≤ M := by
  calc
    _ ≤ ∑ i ∈ ρ.finsupport x, ρ i x * M :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (h i hi) (ρ.nonneg i x)
    _ = M := recoverValue ρ hx (fun _ => M)

/-!
### Unit 17. The Jacobian rule

Work in a finite-dimensional real normed space $`E` with its Borel sets and a Lebesgue measure $`\mu`, meaning any translation-invariant Haar normalization. A derivative $`D_x` of $`F` within $`s` gives a linear approximation along points of $`s` approaching $`x`. Write $`J(x)=|\det D_x|`. A small parallelepiped transformed by this linear map has its volume multiplied by $`J(x)`. The absolute value removes orientation.

Lemma. The image is measurable

Let $`s\subseteq E` be Borel, and $`F:E\to E` injective on $`s`. If $`F` has a derivative within $`s` at every point of $`s`, then $`F(s)` is Borel.

Proof. A linear approximation within the set implies continuity relative to that set. Indeed the linear term tends to zero with the increment, as does the smaller error term. Thus $`F` is continuous on $`s`. Finite-dimensional real normed spaces are separable complete metric spaces. The Lusin--Souslin theorem applies to an injective Borel map on a Borel subset of such a space and guarantees a Borel image. The Mathlib measurable-image theorem implements this deduction directly from the supplied within-set derivatives.

Scope. The argument needs injectivity on the domain being mapped.
-/

lemma chartImage (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hi : InjOn F s) : MeasurableSet (F '' s) :=
  measurable_image_of_fderivWithin hs hd hi

/-!
Theorem. Integrability and the transformed integral

Under the preceding hypotheses, suppose $`g` is real-valued and integrable on $`F(s)`. Then $`J(x)g(F(x))` is integrable on $`s` and $$`\int_{F(s)}g\,d\mu=\int_s J(x)g(F(x))\,d\mu(x).`

Proof. Use the measure transformation theorem for an injective differentiable map on a Borel set. Its input consists exactly of measurability, the within-set derivatives and injectivity. It says that transporting the measure with density $`J` on $`s` through $`F` gives the restriction of $`\mu` to $`F(s)`. Unit 19 examines the volume estimate underlying this step. Applied to $`|g|`, the transformation gives finiteness of the integral of $`J|g\circ F|`. The measurable embedding on $`s` transfers measurability for the weighted measure. The integrability criterion for densities gives almost-everywhere measurability of the product as well as finiteness of its absolute integral. Apply the signed integral identity for the same transformation to obtain the displayed equation. Lean uses both consequences of the measure theorem.

Scope. Invertibility of the derivative at every point is unnecessary.
-/

theorem jacobianRule (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hi : InjOn F s) {g : E → ℝ} (hg : IntegrableOn g (F '' s) μ) :
    IntegrableOn (fun x => |(D x).det| * g (F x)) s μ ∧
    (∫ y in F '' s, g y ∂μ) =
      ∫ x in s, |(D x).det| * g (F x) ∂μ := by
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    μ hs hd hi g).mp hg,
    integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hi g⟩

/-!
Example. A constant linear stretch

Let $`L:E\to E` be a continuous linear isomorphism, $`s` Borel and $`g` integrable on $`L(s)`. Then $`\int_{L(s)}g\,d\mu=|\det L|\int_s g(Lx)\,d\mu(x)`.

Solution. At every point the derivative of $`L` is $`L` itself. Indeed $`L(x+h)-L(x)=Lh` exactly, so the approximation error vanishes. Restricting this derivative to $`s` retains the derivative property. The inverse of $`L` ensures injectivity on $`s`. The Jacobian rule therefore applies with $`D_x=L` for every $`x`. The absolute determinant is constant and comes out of the integral. Since $`L` is invertible, this constant is nonzero and the unweighted composition is integrable as well.

Scope. The domain need only be measurable and may be unbounded.
-/

theorem linearStretch (L : E ≃L[ℝ] E) (hs : MeasurableSet s)
    {g : E → ℝ} (hg : IntegrableOn g (L '' s) μ) :
    (∫ y in L '' s, g y ∂μ) =
      |(L : E →L[ℝ] E).det| * ∫ x in s, g (L x) ∂μ := by
  have hd : ∀ x ∈ s,
      HasFDerivWithinAt L (L : E →L[ℝ] E) s x :=
    fun _ _ => L.hasFDerivAt.hasFDerivWithinAt
  rw [(jacobianRule (D := fun _ => L) hs hd L.injective.injOn hg).2,
    integral_const_mul]

/-!
Exercise. Preserve volume, allow a change of orientation

Under the Jacobian rule hypotheses, assume $`|\det D_x|=1` throughout $`s`. Show that $`\int_{F(s)}g\,d\mu=\int_s g(F(x))\,d\mu(x)`.

Hint. Apply the formula before replacing the Jacobian. Its value may be unknown outside the integration set.

Solution. By the Jacobian rule the left side equals the integral on $`s` of $`J(x)g(F(x))`. To replace that integrand, it suffices to check equality at each point of the measurable set $`s`. For any such $`x`, the assumption gives $`J(x)=1`, so multiplication by it leaves $`g(F(x))` unchanged. The two set integrals are equal by pointwise agreement on $`s`. A determinant of $`-1` meets the assumption just as a determinant of $`1` does.

Scope. This is a rule for scalar densities, which ignore orientation.
-/

theorem unitDistortion (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hi : InjOn F s) (hu : ∀ x ∈ s, |(D x).det| = 1)
    {g : E → ℝ} (hg : IntegrableOn g (F '' s) μ) :
    (∫ y in F '' s, g y ∂μ) = ∫ x in s, g (F x) ∂μ := by
  rw [(jacobianRule hs hd hi hg).2]
  apply setIntegral_congr_fun hs
  intro x hx
  simp only [hu x hx, one_mul]

/-!
### Unit 18. Tangents in inverse coordinates

An open partial homeomorphism $`e` identifies open sets $`U` and $`V` by continuous inverse maps. Only its values on the source $`U`, and those of $`e^{-1}` on the target $`V`, are prescribed. When both maps are differentiable with continuous derivatives, this gives a $`C^1` diffeomorphism. The next calculation needs derivatives only at a matching pair of points.

Lemma. Undoing a tangent map

In a real normed space $`H`, let $`x\in U`. If $`A=De(x)` and $`B=D(e^{-1})(e(x))` exist for an open partial homeomorphism, then $`B\circ A` is the identity.

Proof. The chain rule gives the derivative $`B\circ A` for $`e^{-1}\circ e` at $`x`. Because the source $`U` is open and contains $`x`, some whole neighborhood of $`x` is contained in $`U`. On this neighborhood $`e^{-1}(e(y))=y`. The derivative depends only on the values of a function near the point, so the derivative of this composite equals the derivative of the identity map, namely the identity linear map. Uniqueness of the derivative identifies the two candidates.

Scope. Neither finite dimension nor differentiability away from the matched points is needed.
-/

lemma undoTangent (e : OpenPartialHomeomorph H H) {x : H}
    (hx : x ∈ e.source) {A B : H →L[ℝ] H}
    (ha : HasFDerivAt e A x) (hb : HasFDerivAt e.symm B (e x)) :
    B.comp A = ContinuousLinearMap.id ℝ H := by
  have hg : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  exact (hb.comp x ha).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq hg)

/-!
Theorem. Reciprocal determinants

In finite dimensions, let $`x` belong to the source of an open partial homeomorphism with derivatives $`A=De(x)` and $`B=D(e^{-1})(e(x))`. Then $`\det B\det A=1`.

Proof. The tangent maps act on one finite-dimensional space, so their determinants are defined in any common basis. By multiplicativity of determinants, $`\det B\det A=\det(B\circ A)`. The preceding lemma turns the composite into the identity. Its matrix in the same basis is the identity matrix and has determinant one. Consequently neither factor can be zero, and division gives the useful reading $`\det B=1/\det A`. This also explains why the sign of the inverse determinant agrees with the original sign.

Scope. The identity uses signed determinants, before taking any absolute values.
-/

theorem reciprocalJacobian [FiniteDimensional ℝ H]
    (e : OpenPartialHomeomorph H H) {x : H}
    (hx : x ∈ e.source) {A B : H →L[ℝ] H}
    (ha : HasFDerivAt e A x) (hb : HasFDerivAt e.symm B (e x)) :
    B.det * A.det = 1 := by
  calc
    B.det * A.det = (B.comp A).det :=
      (LinearMap.det_comp B.toLinearMap A.toLinearMap).symm
    _ = 1 := by rw [undoTangent e hx ha hb]; exact LinearMap.det_id

/-!
Example. An orientation-reversing stretch

In the finite-dimensional setting above, suppose the forward determinant at $`x` is $`-3`. Then the inverse determinant at $`e(x)` equals $`-1/3`.

Solution. Write $`b` for the unknown inverse determinant. Both derivatives are taken at corresponding points, so the preceding theorem applies to their product. Substituting the given determinant produces $`b(-3)=1`. Division by $`-3` is legitimate and gives $`b=-1/3`. The sign records the orientation reversal of the inverse. The absolute value $`1/3` is the local volume factor that compensates for the forward stretch by a factor of three.

Scope. This computes the determinant at one target point only.
-/

theorem inverseTriple [FiniteDimensional ℝ H]
    (e : OpenPartialHomeomorph H H) {x : H}
    (hx : x ∈ e.source) {A B : H →L[ℝ] H}
    (ha : HasFDerivAt e A x) (hb : HasFDerivAt e.symm B (e x))
    (h : A.det = -3) : B.det = -(1 / 3) := by
  have hh := reciprocalJacobian e hx ha hb
  rw [h] at hh
  linarith

/-!
Exercise. Substitution on the entire target

Let $`e:U\to V` be an open partial homeomorphism of $`E`, with derivative $`D_x` on $`U`. If $`g` is integrable on $`V`, prove $`\int_Vg\,d\mu=\int_U|\det D_x|g(e(x))\,d\mu(x)`.

Hint. Which three hypotheses of the Jacobian rule follow from the chart structure and the derivative assumption?

Solution. The two inverse identities for the chart show that $`e(U)=V` and that $`e` is injective on its source. Since $`U` is open, it is Borel. At any point of $`U`, the assumed derivative also serves as a derivative within $`U`. Replace $`V` by $`e(U)` in the integrability hypothesis and in the desired integral. Every input of the Jacobian rule is now available. Its equality component gives the formula with exactly the original source $`U` on the right.

Scope. Only the forward derivative is needed for this change of variables.
-/

theorem openChart (e : OpenPartialHomeomorph E E)
    (hd : ∀ x ∈ e.source, HasFDerivAt e (D x) x)
    {g : E → ℝ} (hg : IntegrableOn g e.target μ) :
    (∫ y in e.target, g y ∂μ) =
      ∫ x in e.source, |(D x).det| * g (e x) ∂μ := by
  have ht : e '' e.source = e.target :=
    e.toPartialEquiv.image_source_eq_target
  rw [← ht] at hg ⊢
  exact (jacobianRule (D := D) e.open_source.measurableSet
    (fun x hx => (hd x hx).hasFDerivWithinAt) e.injOn hg).2

/-!
### Unit 19. Volume and overlapping images

Return to a finite-dimensional real normed space $`E` and Lebesgue measure $`\mu`. The extended nonnegative integral, printed with a minus superscript in Lean, allows the value $`+\infty`. We can therefore compare volumes without first proving finiteness. Overlapping image pieces explain why an upper estimate is often available even when a change of variables equality fails.

Lemma. One side survives overlap

Let $`s` be Borel and $`D_x` a derivative of $`F` within $`s` at every $`x\in s`. Then $`\mu(F(s))\le\int_s|\det D_x|\,d\mu`.

Proof. Apply the upper Jacobian estimate with the Borel set $`s` and the supplied derivatives. Here is the mechanism of this measure theorem. One decomposes the domain into countably many pieces on which the increments of $`F` are uniformly close to a linear model. A covering argument bounds each image volume by the model's absolute determinant times the source volume, up to a controlled error. Countable subadditivity permits summing these upper bounds even when images overlap. Refining the linear approximations removes the error. The formal application invokes Mathlib's general estimate, including the covering and measurability arguments.

Scope. Injectivity is absent, and the upper bound may be infinite.
-/

lemma imageUpperBound (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x) :
    μ (F '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(D x).det| ∂μ :=
  addHaar_image_le_lintegral_abs_det_fderiv μ hs hd

/-!
Theorem. Exact volume under injectivity

If $`F` is also injective on the Borel set $`s` and has the within-set derivatives $`D_x`, then $`\mu(F(s))=\int_s|\det D_x|\,d\mu`.

Proof. The upper bound is the previous lemma. For the other direction use the lower Jacobian estimate, which applies to an injective map with these same derivatives on a Borel set. Its essential extra input is that disjoint domain pieces now have disjoint images. Lower estimates on pieces where the linear model is invertible can therefore be added without counting any part twice. Singular models contribute zero determinant. This gives $`\int_s|\det D_x|\,d\mu\le\mu(F(s))`. Antisymmetry of the extended nonnegative order combines the inequalities, even if both quantities are infinite.

Scope. The right side is a nonnegative integral with no signed cancellation.
-/

theorem imageVolume (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hi : InjOn F s) :
    μ (F '' s) = ∫⁻ x in s, ENNReal.ofReal |(D x).det| ∂μ :=
  le_antisymm (imageUpperBound hs hd)
    (lintegral_abs_det_fderiv_le_addHaar_image μ hs hd hi)

/-!
Example. Collapse in every tangent map

Let $`s` be any subset of $`E`. Suppose $`F` has a derivative $`D_x` within $`s` at each $`x\in s` and every $`\det D_x` vanishes. Then $`\mu(F(s))=0`.

Solution. For Borel $`s` the upper estimate immediately bounds the image measure by the integral of the zero function. For an arbitrary subset one needs the null-image theorem for singular derivatives. It applies directly to the given family of within-set derivatives and their zero determinants. The underlying approximation argument uses pieces modeled by singular maps, on which the upper volume factors can be made arbitrarily small. Exhaustion by bounded regions and countable subadditivity give zero outer measure. Lean invokes this more general theorem, so no measurability assumption on $`s` has been introduced.

Scope. The source and target have the same finite dimension.
-/

theorem singularImage
    (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hz : ∀ x ∈ s, (D x).det = 0) : μ (F '' s) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hd hz

/-!
Exercise. Adding a negligible seam

Suppose $`\mu(t)=0` and $`F` is differentiable within $`t` at every point of $`t`. For any set $`s`, prove $`\mu(F(s\cup t))=\mu(F(s))`.

Hint. First transport the null set. Then use an upper estimate and an inclusion.

Solution. The equal-dimensional null-image theorem says that a differentiable map on a null set sends that set to a null set. It applies on $`t` alone, giving $`\mu(F(t))=0`. Now $`F(s\cup t)=F(s)\cup F(t)`. Subadditivity bounds its measure by $`\mu(F(s))+\mu(F(t))=\mu(F(s))`. Conversely the union contains $`F(s)`, so monotonicity gives the reverse inequality. Antisymmetry proves equality. Notice that no regularity of $`F` was required on the rest of $`s`.

Scope. The conclusion holds even if the two image sets intersect.
-/

theorem ignoreSeam {t : Set E}
    (hf : DifferentiableOn ℝ F t) (ht : μ t = 0) :
    μ (F '' (s ∪ t)) = μ (F '' s) := by
  have hz :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      μ hf ht
  rw [image_union]
  apply le_antisymm
  · exact (measure_union_le _ _).trans (by rw [hz, add_zero])
  · exact measure_mono subset_union_left

/-!
### Unit 20. Substitution on the line

In one dimension a real linear transformation is multiplication by a number, so its determinant is that number. The general Jacobian rule becomes a familiar substitution formula with an absolute derivative. We apply it to a logarithmic coordinate and a reflection, then return to the exponential integral to construct densities whose tails decay at different rates.

Lemma. The one-dimensional rule

Let $`u` be injective on a Borel set $`t\subseteq\mathbb R` with derivative $`v(x)` within $`t`. If $`g` is integrable on $`u(t)`, then $`\int_{u(t)}g(y)\,dy=\int_t|v(x)|g(u(x))\,dx`.

Proof. Convert the real derivative at each point into the linear map $`h\mapsto h\,v(x)`. This map represents the same first-order approximation within $`t`, and its matrix in the standard basis has the single entry $`v(x)`. Its determinant therefore equals $`v(x)`. Apply the Jacobian rule to these linear derivatives, the Borel set $`t`, the injectivity assumption and integrability of $`g`. Substituting the one-by-one determinant into the resulting equality gives exactly the desired formula.

Scope. An absolute derivative appears because the integrals use sets as domains.
-/

lemma lineSubstitution {t : Set ℝ} {u v : ℝ → ℝ}
    (ht : MeasurableSet t)
    (hd : ∀ x ∈ t, HasDerivWithinAt u (v x) t x)
    (hi : InjOn u t) {g : ℝ → ℝ} (hg : IntegrableOn g (u '' t)) :
    (∫ y in u '' t, g y) = ∫ x in t, |v x| * g (u x) := by
  exact (jacobianRule (D := fun x =>
    ContinuousLinearMap.toSpanSingleton ℝ (v x)) ht
    (fun x hx => (hd x hx).hasFDerivWithinAt) hi hg).2.trans
      (by simp only [ContinuousLinearMap.det_toSpanSingleton])

/-!
Theorem. Exponential coordinates on the positive axis

For any real-valued integrable function $`g` on $`(0,\infty)`, $$`\int_{(0,\infty)}g(y)\,dy=\int_{\mathbb R}e^x g(e^x)\,dx.`

Proof. Use $`u(x)=e^x` on the entire real line. The image is $`(0,\infty)` because every exponential is positive and each positive number $`y` has the preimage $`\log y`. Strict increase gives injectivity. The derivative is $`e^x` itself, also when interpreted as a derivative within the full line. Rewrite the domain in the integrability hypothesis and the integral as this image, then apply the one-dimensional rule. Positivity removes the absolute value from the derivative. Integrating over the universal set is integration over all real numbers.

Scope. A single coordinate covers the positive half-line without repetition.
-/

theorem expCoordinates {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    (∫ y in Ioi 0, g y) =
      ∫ x, Real.exp x * g (Real.exp x) := by
  have he : Real.exp '' univ = Ioi 0 := by
    rw [image_univ, Real.range_exp]
  rw [← he] at hg ⊢
  have hd : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  rw [lineSubstitution MeasurableSet.univ hd
    Real.exp_injective.injOn hg, setIntegral_univ]
  simp only [abs_of_pos (Real.exp_pos _)]

/-!
Example. Reflecting a set

Let $`t` be a Borel subset of the line and $`g` integrable on $`-t=\{-x:x\in t\}`. Then $`\int_{-t}g(y)\,dy=\int_t g(-x)\,dx`.

Solution. Consider $`u(x)=-x`. Negating twice gives the original value, which proves injectivity. Its derivative everywhere is $`-1`, obtained by negating the derivative of the identity map. Use the line substitution formula on $`t` with this constant derivative. The density factor is $`|-1|=1`, and the transformed integrand is $`g(-x)`. Removing the redundant multiplication by one proves the equality. The negative derivative reverses direction, but the length of a set remains unchanged.

Scope. Reflecting a set differs from reversing the endpoints of an oriented integral.
-/

theorem reflectedMass {t : Set ℝ} (ht : MeasurableSet t)
    {g : ℝ → ℝ} (hg : IntegrableOn g ((fun x => -x) '' t)) :
    (∫ y in (fun x => -x) '' t, g y) = ∫ x in t, g (-x) := by
  have hd : ∀ x ∈ t, HasDerivWithinAt (fun y => -y) (-1) t x :=
    fun x _ => (hasDerivAt_id' x).neg.hasDerivWithinAt
  rw [lineSubstitution (v := fun _ => -1) ht hd
    neg_injective.injOn hg]
  simp

/-!
Exercise. Rescale the exponential tail

Let $`b>0`. For every real $`a`, prove $`\int_{(a,\infty)}e^{-bx}\,dx=b^{-1}e^{-ba}`.

Hint. Make the substitution $`y=bx` and track the new lower endpoint.

Solution. Multiplication by $`b` is increasing and carries $`(a,\infty)` bijectively to $`(ba,\infty)`. Its derivative is the positive constant $`b`, so the line substitution formula gives the transformed integral with an overall factor $`1/b`. In Lean this specialized substitution is the positive dilation theorem for a half-line. Apply it to $`y\mapsto e^{-y}`. The exponential-tail formula from Unit 15 evaluates the remaining integral on $`(ba,\infty)` as $`e^{-ba}`. Multiplying by $`1/b` gives the result.

Scope. Positivity of the rate keeps the image a right half-line.
-/

theorem shiftedRate {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫ x in Ioi a, Real.exp (-(b * x))) =
      b⁻¹ * Real.exp (-(b * a)) := by
  have h := integral_comp_mul_left_Ioi (fun y => Real.exp (-y)) a hb
  rw [(Atlas.C3.exponentialTail (b * a)).2] at h
  exact h

/-!
A probability density on the positive half-line is a nonnegative integrable function there with total integral one. Begin with the density $`e^{-y}` and choose a power coordinate $`y=x^p`. For $`0<p<1` the new derivative grows without bound near zero. We must justify integrability at this endpoint as well as normalization.

Workshop. A normalized family with a singular endpoint

For every real $`p>0`, show that $`w_p(x)=p x^{p-1}e^{-x^p}` is positive and integrable on $`(0,\infty)` and that $`\int_{(0,\infty)} w_p(x)\,dx=1`.

Hint. Use the integrability equivalence for a power substitution before applying the identity for integral values.

Solution. For $`x>0`, all three factors are positive, since every real power of a positive base is positive. Unit 15 gives both integrability of $`y\mapsto e^{-y}` on $`(0,\infty)` and its integral $`e^{-0}=1`. For $`p>0`, the map $`x\mapsto x^p` takes this open half-line bijectively onto itself and has derivative $`p x^{p-1}`. The integrability equivalence for a nonzero power substitution transfers integrability to $`|p|x^{p-1}e^{-x^p}`. Since $`p>0`, this is precisely $`w_p`. Next apply the corresponding positive-power integral identity. Its right side is the original exponential integral, already evaluated as one. No derivative at zero has been used, which is why the calculation remains valid for $`0<p<1`.

Scope. The open domain permits densities unbounded near the missing endpoint.
-/

theorem powerDensity {p : ℝ} (hp : 0 < p) :
    (∀ x ∈ Ioi (0 : ℝ),
      0 < p * x ^ (p - 1) * Real.exp (-(x ^ p))) ∧
    IntegrableOn (fun x : ℝ =>
      p * x ^ (p - 1) * Real.exp (-(x ^ p))) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), p * x ^ (p - 1) * Real.exp (-(x ^ p))) =
      1 := by
  constructor
  · intro x hx
    exact mul_pos (mul_pos hp (Real.rpow_pos_of_pos hx _))
      (Real.exp_pos _)
  obtain ⟨hi, hv⟩ := Atlas.C3.exponentialTail 0
  have he := (integrableOn_Ioi_comp_rpow_iff
    (fun x => Real.exp (-x)) hp.ne').mpr hi
  rw [abs_of_pos hp] at he
  refine ⟨he, ?_⟩
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun y => Real.exp (-y)) hp
  rw [hv, neg_zero, Real.exp_zero] at h
  exact h

end Atlas.C4
end

/-!
## 19. Curves and manifolds

[Page 89](books/Manifolds.pdf#page=89)

### How can a curved graph look flat?

A parametrization assigns a point of space to each parameter. In one dimension its derivative gives velocity. In two dimensions the two partial derivatives span a tangent parallelogram whenever they are independent. The matrix of their pairwise dot products is the Gram matrix. Its determinant detects collapse of that parallelogram.

For an embedded manifold, local coordinates in the ambient space straighten a neighborhood into a coordinate plane, or a half-plane at a boundary point. The graph calculation builds such coordinates explicitly. The intrinsic viewpoint instead describes the points by charts in a model space. Unit 24 uses that viewpoint to find the boundary of a product.

-/

noncomputable section
open Set MeasureTheory
namespace Atlas.C5

def speed (u v : ℝ) := Real.sqrt (u^2 + v^2)

def flatten (g : ℝ → ℝ) (p : ℝ × ℝ) := (p.1, p.2 - g p.1)

def mass (ρ v : ℝ → ℝ) (a b : ℝ) :=
  ∫ t in a..b, ρ t * v t

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)

/-!
### Unit 21. From lengths to area

Take two columns $`u=(a,b)` and $`v=(c,d)`. Their Gram matrix records every pairwise dot product. Its determinant is $`G=(a^2+b^2)(c^2+d^2)-(ac+bd)^2`. Why subtract a square? Sliding one edge along the other changes its length without changing the height of the parallelogram. The subtracted term removes exactly that parallel contribution.

Lemma. A cancellation of cross terms

For arbitrary real $`a,b,c,d`, the Gram determinant of the two columns is $`(ad-bc)^2`.

Proof. Multiply out the first product. Its terms are $`a^2c^2,a^2d^2,b^2c^2,b^2d^2`. The square being subtracted has the first and last of these as well as $`2abcd`. The remaining expression is $`a^2d^2-2abcd+b^2c^2`. Recognize the square of the difference of the diagonal products.

Scope. This polynomial identity also holds for parallel or zero columns.
-/

lemma gramIdentity (a b c d : ℝ) :
    (a^2 + b^2) * (c^2 + d^2) - (a*c + b*d)^2 =
      (a*d - b*c)^2 := by
  ring

/-!
Theorem. Unsigned volume in the plane

The density $`\sqrt{G}` of a two-dimensional linear parametrization equals $`\lvert ad-bc\rvert`.

Proof. Write $`D=ad-bc`. The preceding identity gives $`G=D^2`, which proves in particular that the square root is real. If $`D\geq0`, it is itself the nonnegative square root. If $`D<0`, the nonnegative number $`-D` has the required square. Both cases give $`\lvert D\rvert`. Interchanging the columns can change the sign of $`D` while leaving this density unchanged.

Scope. The result concerns the Gram density of two real planar vectors.
-/

theorem planarVolume (a b c d : ℝ) :
    Real.sqrt ((a^2 + b^2) * (c^2 + d^2) - (a*c + b*d)^2)
      = |a*d - b*c| := by
  rw [gramIdentity, Real.sqrt_sq_eq_abs]

/-!
Example. A shear of the square

Compute $`\sqrt G` for $`u=(1,0)` and $`v=(t,1)`, where the shear parameter $`t` is any real number.

Solution. The determinant is $`1\cdot1-0\cdot t=1`. The density theorem gives $`1`. As a check, the second edge has squared length $`1+t^2` and dot product $`t` with the first. In the Gram determinant the extra $`t^2` is precisely canceled by subtracting the square of that dot product.

Scope. The shear need not be small or positive.
-/

theorem areaOfShear (t : ℝ) :
    Real.sqrt ((1^2 + 0^2) * (t^2 + 1^2) - (1*t + 0*1)^2) = 1 := by
  rw [planarVolume]
  norm_num

/-!
Exercise. Detecting collapse

Show that $`(a^2+b^2)(c^2+d^2)=(ac+bd)^2` holds exactly when $`ad=bc`.

Hint. Subtract the right side before taking any square root.

Solution. Equality means that the difference of the two expressions is zero. By the lemma this is equivalent to $`(ad-bc)^2=0`. A real square vanishes exactly when its base vanishes, and subtracting two numbers gives zero precisely when they agree. Each step is reversible, so both implications hold even if a column vanishes.

Scope. This tests degeneracy without dividing by the length of an edge.
-/

theorem gramZero (a b c d : ℝ) :
    (a^2 + b^2) * (c^2 + d^2) = (a*c + b*d)^2 ↔ a*d = b*c := by
  rw [← sub_eq_zero, gramIdentity, sq_eq_zero_iff, sub_eq_zero]

/-!
### Unit 22. The length element

For a differentiable path $`\gamma(t)=(x(t),y(t))`, the velocity is $`(u,v)=(x'(t),y'(t))`. Its Euclidean length $`s(u,v)=\sqrt{u^2+v^2}` gives the speed. The length element is $`s(u,v)\,dt` for an increasing parameter. We study this coefficient separately so that the effect of reversing or stretching the parameter is visible.

Lemma. Recover the squared norm

For every real pair of velocity components, $`s(u,v)^2=u^2+v^2`.

Proof. Each square is nonnegative, so their sum belongs to the domain on which the nonnegative square root is an inverse to squaring. Substituting this sum for the radicand proves the formula. The nonnegativity check matters because the square of a real square root cannot recover a negative number.

Scope. The input is a pair of components, with no regularity assumption.
-/

lemma speedSquared (u v : ℝ) : speed u v ^ 2 = u^2 + v^2 := by
  exact Real.sq_sqrt (by positivity)

/-!
Theorem. A rescaled velocity

For real $`c`, the identity $`s(cu,cv)=\lvert c\rvert s(u,v)` holds.

Proof. Factor $`c^2` out of $`(cu)^2+(cv)^2`. The two factors $`c^2` and $`u^2+v^2` are both nonnegative. Their square root is the product of their square roots, since this product is nonnegative and has the correct square. Replacing $`\sqrt{c^2}` by $`\lvert c\rvert` now gives the formula. A negative multiplier reverses direction but cannot produce a negative speed.

Scope. This is pointwise homogeneity, including at a stationary point.
-/

theorem speedScale (c u v : ℝ) :
    speed (c*u) (c*v) = |c| * speed u v := by
  unfold speed
  rw [show (c*u)^2 + (c*v)^2 = c^2 * (u^2 + v^2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-!
Example. A moving velocity

A particle has velocity $`(3t,4t)` at time $`t`. Determine its speed for positive and negative times.

Solution. Write the velocity as $`t(3,4)`. Its fixed direction vector has length $`\sqrt{9+16}=5`. The scaling theorem gives $`5\lvert t\rvert`. In particular the particle slows to zero at $`t=0`. At negative times the sign change reverses the velocity vector's direction.

Scope. The calculation concerns instantaneous speed, independent of the starting position.
-/

theorem lineSpeed (t : ℝ) : speed (3*t) (4*t) = |t| * 5 := by
  rw [mul_comm 3, mul_comm 4, speedScale]
  congr 1
  unfold speed
  rw [show (3:ℝ)^2 + 4^2 = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-!
Exercise. Why graphs are regular

Prove $`s(1,u)\geq1` for every real slope $`u`.

Hint. Compare the square of the speed with $`1` and check its sign.

Solution. By the lemma the squared speed is $`1+u^2\geq1`. Since the speed is a square root, it is nonnegative. If it were less than one, multiplying by itself would give a square less than one, a contradiction. A graph parametrized by its horizontal coordinate therefore cannot come to rest at any finite slope.

Scope. A different parametrization of the same graph may have zero velocity.
-/

theorem regularGraph (u : ℝ) : 1 ≤ speed 1 u := by
  have h := speedSquared 1 u
  have hp : 0 ≤ speed 1 u := Real.sqrt_nonneg _
  nlinarith [sq_nonneg u]

/-!
### Unit 23. Flattening a graph

A local coordinate system is a homeomorphism to a model region. A homeomorphism is a continuous bijection with continuous inverse. For the graph of $`g` we try the change $`F_g(x,y)=(x,y-g(x))`. The second coordinate measures vertical displacement from the graph. The key question is whether information is lost when that coordinate becomes zero.

Lemma. The graph becomes an axis

For any function $`g\colon\mathbb R\to\mathbb R` and any $`x`, we have $`F_g(x,g(x))=(x,0)`.

Proof. The first component of $`F_g` is horizontal projection. Its second component at this point is $`g(x)-g(x)=0`. Equality of both coordinates gives the stated equality of ordered pairs. This computation alone says nothing about continuity of the coordinate change.

Scope. Evaluation on the graph requires no continuity of $`g`.
-/

lemma flattenGraph (g : ℝ → ℝ) (x : ℝ) :
    flatten g (x, g x) = (x, 0) := by
  simp [flatten]

/-!
Theorem. Global graph coordinates

For continuous $`g`, there exists a homeomorphism of the plane whose value at every $`p` is $`F_g(p)`.

Proof. Define $`B(u,v)=(u,v+g(u))`. Subtracting $`g(x)` and then adding it restores the second coordinate, since the first never changed. Adding first and subtracting second also restores it. Thus the maps are mutual inverses. Both projections are continuous and so is $`g` composed with the first projection. Addition and subtraction preserve continuity, hence both components of each map are continuous. These two maps supply the homeomorphism.

Scope. These coordinates cover the whole plane for a globally continuous graph.
-/

theorem graphCoordinates (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ p, e p = flatten g p := by
  refine ⟨{ toFun := flatten g
            invFun := fun p => (p.1, p.2 + g p.1)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro p
    simp [flatten]
  · intro p
    simp [flatten]
  · exact continuous_fst.prodMk
      (continuous_snd.sub (hg.comp continuous_fst))
  · exact continuous_fst.prodMk
      (continuous_snd.add (hg.comp continuous_fst))

/-!
Example. Straightening a parabola

Construct a plane homeomorphism carrying every $`(x,x^2)` to $`(x,0)`.

Solution. Squaring is continuous because it is the product of the identity map with itself. Put $`g(x)=x^2` in the theorem. This gives the homeomorphism $`(x,y)\mapsto(x,y-x^2)`, with inverse $`(u,v)\mapsto(u,v+u^2)`. The graph evaluation lemma shows that every point of the parabola has the required image.

Scope. The example uses a nonlinear change of ambient coordinates.
-/

theorem parabolaChart :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x : ℝ, e (x, x^2) = (x, 0) := by
  obtain ⟨e, he⟩ := graphCoordinates (fun x => x^2)
    (continuous_id.pow 2)
  exact ⟨e, fun x => (he _).trans (flattenGraph _ x)⟩

/-!
Exercise. Differentiability of the coordinates

If $`g` is continuously differentiable, prove $`F_g` is continuously differentiable on the plane.

Hint. Build the second component by composition and subtraction.

Solution. Both coordinate projections are continuous linear functions, hence are $`C^1`. By the composition rule from Chapter 2, $`(x,y)\mapsto g(x)` is $`C^1`. Its difference from the second projection is $`C^1`. Pair this difference, in the order $`y-g(x)`, with the first projection. The componentwise rule gives the desired regularity.

Scope. This exercise checks the forward map at order one.
-/

theorem smoothGraph {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (flatten g) := by
  exact contDiff_fst.prodMk (contDiff_snd.sub (hg.comp contDiff_fst))

/-!
### Unit 24. Where the boundary lies

A model with corners $`I` places a chart model $`H` inside a real normed space $`E`. In the chosen chart at $`x`, the point is interior if its model coordinate lies in the interior of $`I(H)`. It is a boundary point if that coordinate lies on the frontier. Write $`M^\circ` and $`\partial M` for these two sets. For products use paired charts and paired models.

Lemma. Complementary tests

For a charted space $`M` with model $`I`, one has $`x\in\partial M` exactly when $`x\notin M^\circ`.

Proof. The model coordinate of $`x` belongs to $`I(H)` and therefore to its closure. The frontier of any subset is its closure with its interior removed. Membership in that closure is already guaranteed, leaving just the condition that the coordinate is outside the interior. This is the complement identity for the model boundary.

Scope. These definitions use the distinguished chart at each point.
-/

lemma boundaryTest (x : M) :
    x ∈ I.boundary M ↔ x ∉ I.interior M := by
  rw [← I.compl_interior]
  rfl

/-!
Theorem. Boundary of a product

For the product model, $`\partial(M\times N)=(M\times\partial N)\cup(\partial M\times N)`.

Proof. A point is interior to a product of model ranges exactly when both coordinates are interior. Indeed an open product neighborhood suffices, and every open neighborhood contains one. Taking the complement, at least one coordinate must fail its interior test. The first failure gives $`\partial M\times N`, the second gives $`M\times\partial N`. Using a union allows both failures at the same point.

Scope. The formula includes corners where both factors meet their boundaries.
-/

theorem productBoundary :
    (I.prod J).boundary (M × N) =
      univ ×ˢ J.boundary N ∪ I.boundary M ×ˢ univ := by
  rw [← ModelWithCorners.compl_interior, ModelWithCorners.interior_prod,
    compl_prod_eq_union, I.compl_interior, J.compl_interior, union_comm]

/-!
Example. A cylinder without a side boundary

Suppose $`M` is boundaryless. Show that $`\partial(M\times N)=M\times\partial N`.

Solution. Boundaryless means $`\partial M=\varnothing`. Substitute this equality into the product formula. No ordered pair has its first coordinate in the empty set, so the second piece is empty. The first piece remains. For a circle and a segment this describes the two end circles of a cylinder.

Scope. No compactness of the first factor is needed.
-/

theorem cylinder [BoundarylessManifold I M] :
    (I.prod J).boundary (M × N) = (univ : Set M) ×ˢ J.boundary N := by
  rw [productBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty
    (I := I), Set.empty_prod, union_empty]

/-!
Exercise. A boundary point persists

Given $`x\in\partial M` and any $`y\in N`, prove $`(x,y)\in\partial(M\times N)`.

Hint. Identify a specific member of the union in the product formula.

Solution. The pair has first coordinate in $`\partial M`. Its second coordinate lies in the entire underlying space of $`N`. It therefore belongs to $`\partial M\times N`. This is the second term of the union describing the product boundary, which gives the claim without any test on the local chart at $`y`.

Scope. The second coordinate may itself be a boundary point.
-/

theorem boundaryHit (x : M) (y : N) (hx : x ∈ I.boundary M) :
    (x, y) ∈ (I.prod J).boundary (M × N) := by
  rw [productBoundary]
  exact Or.inr ⟨hx, mem_univ _⟩

/-!
### Unit 25. Mass along a wire

Along a parametrized curve let $`\rho(t)` denote the sampled density and $`v(t)` its speed. Define $`M(\rho,v;a,b)=\int_a^b\rho(t)v(t)\,dt`. For $`a\leq b` and nonnegative data this represents mass. The integral is directed when the bounds are reversed. We use the interval integral of Chapter 3, with the same conventions on existence.

Lemma. A uniform wire

For constant density $`d` and constant speed $`v`, the integral is $`(b-a)dv`.

Proof. The integrand is the single real number $`dv`. Its integral over a directed interval is that number multiplied by the signed length $`b-a`. This also accounts for coincident endpoints and for reversal of the bounds. Parenthesizing $`dv` first keeps the density and speed together.

Scope. Physical mass assumes increasing bounds and nonnegative data.
-/

lemma constantMass (c v a b : ℝ) :
    mass (fun _ => c) (fun _ => v) a b = (b-a) * (c*v) := by
  rw [mass, intervalIntegral.integral_const, smul_eq_mul]

/-!
Theorem. Changing the clock

Let $`c\geq0`. For any real functions $`\rho,v`, show $$`M(\rho(ct),\lvert c\rvert v(ct);a,b)=M(\rho,v;ac,bc),` where the first two arguments on the left denote functions of $`t`.

Proof. Replace $`\lvert c\rvert` by $`c` and factor $`c` out of the integrand. Apply interval substitution with $`u=tc` to $`f=\rho v`. For $`c>0` the two integrals transform with the factor $`c` and are integrable together. If integrability fails, both interval integrals have the library's default value zero. When $`c=0` the integrand is zero and the new interval consists of one point.

Scope. The equality alone does not assert integrability for arbitrary inputs.
-/

theorem speedChange (ρ v : ℝ → ℝ) (a b c : ℝ) (hc : 0 ≤ c) :
    mass (fun t => ρ (t*c)) (fun t => |c| * v (t*c)) a b =
      mass ρ v (a*c) (b*c) := by
  unfold mass
  rw [abs_of_nonneg hc]
  simp_rw [mul_left_comm (ρ _) c]
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_right (fun x => ρ x * v x)]

/-!
Example. A nonuniform wire

Find the mass for $`\rho(t)=t`, $`v(t)=s(3,4)` and $`0\leq t\leq2`.

Solution. The speed is the constant $`\sqrt{3^2+4^2}=5`. Pull it outside the integral. The primitive of $`t` is $`t^2/2`, so the directed integral from $`0` to $`2` is $`(4-0)/2=2`. Multiplication by the speed yields $`10`. The increasing density doubles the contribution per unit length between times one and two.

Scope. A continuous density on a finite interval is used here.
-/

theorem massOfWire :
    mass (fun t => t) (fun _ => speed 3 4) 0 2 = 10 := by
  unfold mass
  rw [intervalIntegral.integral_mul_const, integral_id]
  have h : speed 3 4 = 5 := by simpa using lineSpeed 1
  rw [h]
  norm_num

/-!
Exercise. Cutting and joining

For continuous $`\rho,v`, prove $`M(\rho,v;a,b)+M(\rho,v;b,c)=M(\rho,v;a,c)` for all real endpoints.

Hint. Establish both interval integrability hypotheses before applying additivity.

Solution. The product $`\rho v` is continuous, hence integrable on each of the compact intervals determined by the two successive pairs of endpoints. Apply additivity of directed interval integrals. If the middle endpoint lies outside the interval from $`a` to $`c`, the overlapped part is traversed twice with opposite signs and cancels. No ordering condition is necessary.

Scope. The conclusion concerns signed integrals with arbitrary cutting point.
-/

theorem splitWire (ρ v : ℝ → ℝ) (a b c : ℝ)
    (hρ : Continuous ρ) (hv : Continuous v) :
    mass ρ v a b + mass ρ v b c = mass ρ v a c := by
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hρ.mul hv).intervalIntegrable _ _)
    ((hρ.mul hv).intervalIntegrable _ _)

/-!
Imagine recording a wire with a camera whose clock runs $`c` times as fast. Both its measured velocity and the density sampled at each time change. Follow the two factors separately, then use the transformed endpoint to check the reported mass.

Workshop. One wire, two clocks

For $`c>0`, compute the mass with density $`ct`, speed $`s(3c,4c)` and time range $`[0,2/c]`. Prove that the result is independent of $`c`.

Hint. Use the linear change of clock before evaluating the integral. Keep the absolute value until the speed formula is applied.

Solution. First transform the velocity using homogeneity. It contributes $`\lvert c\rvert s(3,4)`. Meanwhile the density is the original function $`\rho(u)=u` sampled at $`u=tc`. These two changes are exactly the left side of the change-of-clock theorem. The transformed lower endpoint is zero. The upper endpoint is $`(2/c)c=2` because $`c>0` excludes zero. The resulting integral is the mass of the nonuniform wire computed above, namely $`10`. The factor gained in speed is offset by the shorter time range.

Scope. The parameter is positive. Division at zero would destroy the endpoint calculation.
-/

theorem threeFourWire (c : ℝ) (hc : 0 < c) :
    mass (fun t => t*c) (fun _ => speed (3*c) (4*c)) 0 (2/c) = 10 := by
  have h := speedChange (fun t => t) (fun _ => speed 3 4)
    0 (2/c) c hc.le
  rw [zero_mul, div_mul_cancel₀ _ hc.ne', massOfWire] at h
  rw [mul_comm 3, mul_comm 4, speedScale]
  exact h

end Atlas.C5
end

/-!
## 20. Differential forms

[Page 101](books/Manifolds.pdf#page=101)

### What can see the order of two vectors?

A covector is a continuous linear function from vectors to scalars. A $`k`-form at a point takes $`k` vectors, depends linearly on each input separately and vanishes if two inputs agree. A differential form assigns such a function to each point. A zero-form is a scalar function. Applying a one-form to a velocity returns the signed rate sampled by that motion.

The wedge combines covectors into an alternating measurement. The exterior derivative $`d` increases the degree by one and records alternating changes. A pullback by $`F` moves a form to the input space by feeding the images $`DF(v_i)` into the original form at $`F(x)`. Keep the base point separate from the vectors plugged into its slots.

-/

noncomputable section

open Function ContinuousAlternatingMap
namespace Atlas.C6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

def wedge (p q : E →L[ℝ] ℝ) (u v : E) : ℝ :=
  p u * q v - p v * q u

def rotation (A : E → E →L[ℝ] ℝ) (x u v : E) : ℝ :=
  fderiv ℝ A x u v - fderiv ℝ A x v u

def pull (f : E → F) (ω : F → F [⋀^Fin n]→L[ℝ] ℝ) (x : E) :=
  (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-!
### Unit 26. Scaling the slots of a tensor

Fix a real normed vector space $`E`. A scalar $`n`-tensor here means a function $`T` of $`n` vectors, linear in each argument while the other arguments stay fixed. We index slots from $`0` to $`n-1`. Write $`v[i:=u]` for the tuple $`v` with its $`i`th entry replaced by $`u`. This notation lets us follow one slot through a calculation.

Lemma. A weighted substitution

For any slot $`i`, vectors $`u,w` and real scalar $`c`, a multilinear $`T` satisfies $$`T(v[i:=u+cw])=T(v[i:=u])+cT(v[i:=w]).`

Proof. Fix all entries other than $`i`. The resulting map $`L` sends a vector $`y` to $`T(v[i:=y])`. Splitting the sum in the varying slot gives $`L(u+cw)=L(u)+L(cw)`. Homogeneity in this same slot gives $`L(cw)=cL(w)`. Substituting it into the first identity proves the formula. Neither term on the right depends on the old value of $`v_i`, since both updates replace it.

Scope. An actual index $`i` is needed, so there is no nullary case.
-/

lemma weightedSlot (T : (Fin n → E) →ₘₗ[ℝ] ℝ)
    (v : Fin n → E) (i : Fin n) (u w : E) (c : ℝ) :
    T (update v i (u + c • w)) =
      T (update v i u) + c * T (update v i w) := by
  simp [T.map_update_add, T.map_update_smul, smul_eq_mul]

/-!
Theorem. Independent dilations

Given a real coefficient $`c_i` for each slot, rescaling the arguments independently gives $$`T((c_i v_i)_i)=\Big(\prod_i c_i\Big)T(v).`

Proof. Starting with the scaled tuple, pull $`c_0` out of the first slot. Now the first entry is $`v_0` and all later entries are unchanged. After $`k` such steps the outside factor is the product over $`i<k`, and the entries with $`i\ge k` still carry their factors. Homogeneity in slot $`k` extends this description to $`k+1`. At $`k=n` this is the desired product rule, formalized by Mathlib's multilinear scaling theorem.

Scope. The empty product is one, so this also holds for degree zero.
-/

theorem tensorScale (T : (Fin n → E) →ₘₗ[ℝ] ℝ)
    (v : Fin n → E) (c : Fin n → ℝ) :
    T (fun i => c i • v i) = (∏ i, c i) * T v :=
  by simpa [smul_eq_mul] using T.map_smul_univ c v

/-!
Example. A common magnification

Multiply every input of a multilinear $`n`-tensor $`T` by the same real number $`r`. Its value becomes $`r^n T(v)`.

Solution. Choose the constant family $`c_i=r` in the independent dilation formula. Since the indexing set has exactly $`n` elements, the product of those $`n` equal factors is $`r^n`. Thus doubling both arguments of a bilinear form multiplies its value by four. A frequent mistake is to pull out only one factor of $`r` when the whole tuple is rescaled. The exponent counts how many slots actually received that factor.

Scope. Homogeneity of degree $`n` is a consequence of separate linearity.
-/

theorem commonScale (T : (Fin n → E) →ₘₗ[ℝ] ℝ)
    (v : Fin n → E) (r : ℝ) :
    T (fun i => r • v i) = r ^ n * T v := by
  simpa using tensorScale T v (fun _ => r)

/-!
Exercise. Leave one slot unscaled

Scale a tuple by $`r` and then overwrite slot $`i` with $`u`. Show that the resulting value is $`r^{n-1}T(v[i:=u])`.

Hint. Count the surviving copies of $`r`. Avoid cancelling a factor of $`r`.

Solution. At every index $`j` other than $`i`, the new tuple has entry $`rv_j`. At $`i` it has $`u`. Start instead with $`v[i:=u]` and multiply its slots by the family equal to $`1` at $`i` and $`r` elsewhere. The two tuples agree coordinate by coordinate. Applying independent dilations gives one factor of $`1` and $`n-1` factors of $`r`. Mathlib packages this argument as the scaling rule for an updated tuple.

Scope. This works at $`r=0`, including the one-slot case where the exponent vanishes.
-/

theorem protectedSlot (T : (Fin n → E) →ₘₗ[ℝ] ℝ)
    (v : Fin n → E) (i : Fin n) (r : ℝ) (u : E) :
    T (update (r • v) i u) = r ^ (n - 1) * T (update v i u) := by
  simp [smul_eq_mul]

/-!
### Unit 27. Alternation and orientation

An alternating tensor is a multilinear function that vanishes whenever two distinct slots receive the same vector. This one condition explains both the sign change under a swap and the invariance under a shear. Think of a parallelogram with one side fixed. Sliding the other side parallel to the fixed one keeps the signed area unchanged. Exchanging the sides reverses its orientation.

Lemma. Proportional entries force zero

If $`A` is alternating and $`i\ne j`, replacing $`v_i` by any scalar multiple of $`v_j` makes the evaluation vanish.

Proof. Pull the scalar out by linearity in slot $`i`. The updated tuple now has exactly $`v_j` at slot $`i`. Since $`i\ne j`, the entry at $`j` survived the update and is still $`v_j`. The two equal entries force zero by alternation, so multiplying by the extracted scalar still gives zero. This uses only the equality of two entries and works even when other entries already repeat.

Scope. The slots must be distinct. Updating the same slot only rescales it.
-/

lemma proportionalSlot (A : E [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin n → E) {i j : Fin n} (h : i ≠ j) (c : ℝ) :
    A (update v i (c • v j)) = 0 := by
  rw [A.map_update_smul, A.map_update_self v h, smul_zero]

/-!
Theorem. The sign of a reordering

If $`\sigma` is any permutation of the slots, then $`A(v\circ\sigma)=\operatorname{sgn}(\sigma) A(v)` for every alternating tensor $`A`.

Proof. For two distinct slots carrying $`u,w`, put $`u+w` into both. The result is zero. Expand both sums. The two diagonal terms vanish and the remaining terms are the original evaluation and the swapped one. Their sum is zero, so a transposition contributes a minus sign. Every permutation is a product of transpositions. The accumulated factor is its sign, independent of the decomposition. This is the permutation theorem for alternating maps used below.

Scope. The sign acts on real scalars by multiplication by $`1` or $`-1`.
-/

theorem reorder (A : E [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    A (v ∘ σ) = Equiv.Perm.sign σ • A v :=
  A.map_perm v σ

/-!
Example. Two swaps restore the sign

Swapping two distinct slots, then swapping another pair of distinct slots, preserves the value of an alternating tensor, even if the pairs overlap.

Solution. Denote the intermediate tuple by $`w=v\circ(i\,j)`. The first transposition gives $`A(w)=-A(v)`. The second gives $`A(w\circ(k\,l))=-A(w)`. Substituting the first equality into the second gives $`-(-A(v))=A(v)`. What is restored is the signed evaluation. For instance, with two pairs that share exactly one slot the final ordering is a three-cycle and the tuple can change.

Scope. Distinctness is required within each pair only. The pairs may coincide.
-/

theorem twoSwaps (A : E [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin n → E)
    {i j k l : Fin n} (h : i ≠ j) (g : k ≠ l) :
    A ((v ∘ Equiv.swap i j) ∘ Equiv.swap k l) = A v := by
  rw [A.map_swap _ g, A.map_swap v h, neg_neg]

/-!
Exercise. Shear without changing volume

Prove that $`A` is unchanged if $`v_i` is replaced by $`v_i+cv_j` for $`i\ne j`, with the other entries fixed.

Hint. Expand the updated slot before considering whether $`v_i` and $`v_j` are independent.

Solution. Use additivity in slot $`i` to separate the new entry into $`v_i` and $`cv_j`. The first term evaluates $`A` on the original tuple because replacing a coordinate by its own value changes nothing. The second term has proportional entries at $`i` and $`j`, so the preceding lemma kills it. Adding the two terms leaves $`A(v)`. No division or choice of a basis is involved.

Scope. The tensor may have any degree for which distinct slots exist.
-/

theorem shear (A : E [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin n → E) {i j : Fin n} (h : i ≠ j) (c : ℝ) :
    A (update v i (v i + c • v j)) = A v := by
  rw [A.map_update_add, proportionalSlot A v h, update_eq_self,
    add_zero]

/-!
### Unit 28. The wedge of two covectors

A covector is a continuous linear functional. Two covectors $`p,q` project vectors to a coordinate plane by $`u\mapsto(p(u),q(u))`. Their wedge measures signed area after that projection. We use $`(p\wedge q)(u,v)=p(u)q(v)-p(v)q(u)`. Each argument occurs linearly, and setting $`v=u` cancels both products. In Lean the function called wedge evaluates this formula directly, so the order of its four arguments matters.

Lemma. Exchange of covectors

For any two real covectors $`p,q` and vectors $`u,v`, exchanging the covectors reverses the sign of the wedge evaluation.

Proof. Expand the left side to get $`q(u)p(v)-q(v)p(u)`. The entries are real numbers, so commuting the factors in each product gives $`p(v)q(u)-p(u)q(v)`. This is precisely the negative of $`p(u)q(v)-p(v)q(u)`. Geometrically, exchanging the covectors interchanges the two output coordinates of the projection. It reverses the convention for positive area while leaving the two input vectors fixed.

Scope. This sign is the degree-one case of graded commutativity.
-/

lemma wedgeFlip (p q : E →L[ℝ] ℝ) (u v : E) :
    wedge q p u v = -wedge p q u v := by
  unfold wedge
  ring

/-!
Theorem. A change of measurement coordinates

For $`p'=ap+bq` and $`q'=cp+dq`, the wedge obeys $$`(p'\wedge q')(u,v)=(ad-bc)(p\wedge q)(u,v).`

Proof. Substitute the two new functionals into the definition and expand both products. Terms containing $`ac` cancel because they involve $`p(u)p(v)` in opposite orders. The $`bd` terms cancel for the same reason with $`q`. The $`ad` terms yield $`ad` times the original wedge. The $`bc` terms yield $`bc` times the reversed wedge, hence its negative. Factoring out the original wedge leaves the determinant $`ad-bc`.

Scope. No invertibility assumption is needed. A singular change gives zero area.
-/

theorem wedgeTransform (p q : E →L[ℝ] ℝ) (u v : E)
    (a b c d : ℝ) :
    wedge (a • p + b • q) (c • p + d • q) u v =
      (a*d - b*c) * wedge p q u v := by
  simp only [wedge, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

/-!
Example. Sum and difference coordinates

Let the new measurements be $`p+q` and $`p-q`. Their wedge has twice the magnitude and the opposite sign of the original wedge.

Solution. The coefficient matrix has rows $`(1,1)` and $`(1,-1)`. Its determinant is $`1(-1)-1(1)=-2`. Apply the change-of-measurement rule with those four numbers. The factor $`2` describes the area scaling and the minus sign records the orientation reversal. For a numerical check on the sign, the ordered coordinate vectors of the plane go to $`(1,1)` and $`(1,-1)`, in clockwise order.

Scope. The equality of signed values still holds when both areas vanish.
-/

theorem sumDifference (p q : E →L[ℝ] ℝ) (u v : E) :
    wedge (p + q) (p - q) u v = -2 * wedge p q u v := by
  simp only [wedge, _root_.sub_apply, _root_.add_apply]
  ring

/-!
Exercise. Detecting dependence

Suppose $`p(u)=1` for some $`u` and $`(p\wedge q)(u,v)=0` for every $`v`. Prove $`q=q(u)p`.

Hint. Keep $`u` fixed. Solve the determinant equation for $`q(v)`.

Solution. Take an arbitrary $`v`. The hypothesis expands to $`p(u)q(v)-p(v)q(u)=0`. Use $`p(u)=1` and move the second term to the other side. This gives $`q(v)=p(v)q(u)=q(u)p(v)`. The last expression is the value of $`q(u)p` at $`v`. Since this equality holds on every vector, the two continuous linear maps agree by extensionality. Normalizing $`u` avoided dividing by the value of a functional.

Scope. A zero first covector cannot supply a vector with $`p(u)=1`.
-/

theorem wedgeDependence (p q : E →L[ℝ] ℝ) (u : E)
    (hu : p u = 1) (hz : ∀ v, wedge p q u v = 0) :
    q = q u • p := by
  ext v
  have h := hz v
  rw [wedge, hu, one_mul, sub_eq_zero, mul_comm] at h
  exact h

/-!
### Unit 29. Velocities and differentials

In a vector space, represent a tangent vector at $`x` by a curve $`\gamma` with $`\gamma(t)=x` and velocity $`\gamma'(t)=u`. A scalar field $`f` has differential $`df_x`, a covector that measures the rate of change along $`u`. A one-form assigns a covector to each point. We first examine the one-forms arising as differentials.

Lemma. Velocity seen by a linear sensor

Let $`p` be a continuous real covector. If a curve $`\gamma` has velocity $`u` at time $`t`, then $`(p\circ\gamma)'(t)=p(u)`.

Proof. A continuous linear map is its own derivative at every point. Indeed $`p(x+h)-p(x)=p(h)`, so there is no remainder. Compose this derivative at $`\gamma(t)` with the velocity of $`\gamma` at $`t` by the chain rule. The derivative of the composite is the linear map $`p` evaluated on $`u`. Equivalently, one can pass $`p` through each difference quotient and use its continuity at the limit.

Scope. Continuity of the covector matters in a general normed space.
-/

lemma linearVelocity (p : E →L[ℝ] ℝ) (γ : ℝ → E)
    {t : ℝ} {u : E} (h : HasDerivAt γ u t) :
    HasDerivAt (p ∘ γ) (p u) t :=
  p.hasFDerivAt.comp_hasDerivAt t h

/-!
Theorem. A differential sees only the velocity

Suppose $`\gamma` and $`\eta` meet at time $`t` with common velocity $`u`, and $`f` is differentiable at the meeting point. Their readings through $`f` have equal derivatives at $`t`.

Proof. Write $`L=Df(\gamma(t))`. The chain rule gives $`(f\circ\gamma)'(t)=L(u)`. The position equality identifies the point of differentiation for $`f` on the second path with that on the first. Thus the same $`L` is the derivative at $`\eta(t)`. A second application of the chain rule yields $`(f\circ\eta)'(t)=L(u)`. Comparing these two equalities shows why testing with scalar fields cannot distinguish curves with the same first-order data.

Scope. Agreement of accelerations or of neighboring curve points is unnecessary.
-/

theorem sameReading (f : E → ℝ) (γ η : ℝ → E)
    {t : ℝ} {u : E} (hγ : HasDerivAt γ u t)
    (hη : HasDerivAt η u t) (h : γ t = η t)
    (hf : DifferentiableAt ℝ f (γ t)) :
    deriv (f ∘ γ) t = deriv (f ∘ η) t := by
  have H := hf.hasFDerivAt
  exact (H.comp_hasDerivAt t hγ).deriv.trans
    (H.comp_hasDerivAt_of_eq t hη h).deriv.symm

/-!
Example. A stationary parameter

If $`\gamma'(t)=0` and $`f` is differentiable at $`\gamma(t)`, the scalar signal $`f(\gamma(t))` has derivative zero at that instant.

Solution. Let $`L` be the derivative of $`f` at the point reached by the curve. Since $`L` is linear, $`L(0)=0`. Composing the given derivative of the path with $`L` therefore gives zero. For example, a parametrization may pause at a point where the scalar field is changing rapidly in nearby directions. A single stationary path gives no evidence that the whole differential of $`f` vanishes there.

Scope. This tests the zero vector, without any condition on other directions.
-/

theorem stationary (f : E → ℝ) (γ : ℝ → E) {t : ℝ}
    (h : HasDerivAt γ 0 t) (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (f ∘ γ) 0 t := by
  simpa only [_root_.map_zero] using hf.hasFDerivAt.comp_hasDerivAt t h

/-!
Exercise. A constraint on tangent vectors

A curve $`\gamma` remains on the level $`f=c`. If $`\gamma'(t)=u` and $`f` is differentiable at $`\gamma(t)`, show that $`df_{\gamma(t)}(u)=0`.

Hint. Compute the derivative of $`f\circ\gamma` in two ways and invoke uniqueness.

Solution. The velocity hypothesis and differentiability of $`f` give $`df_{\gamma(t)}(u)` as a derivative of the composite. The constraint identifies the entire composite with the constant function $`s\mapsto c`, whose derivative is zero. Derivatives of a fixed function at a fixed point are unique, so the two values coincide. Consequently the velocities of all such curves lie in the kernel of the differential, including at a critical point where this condition becomes vacuous.

Scope. This gives one inclusion. Realizing every kernel vector may need regularity.
-/

theorem levelTangent (f : E → ℝ) (γ : ℝ → E) {t c : ℝ}
    {u : E} (h : HasDerivAt γ u t)
    (hf : DifferentiableAt ℝ f (γ t)) (hc : ∀ s, f (γ s) = c) :
    fderiv ℝ f (γ t) u = 0 := by
  have D := hf.hasFDerivAt.comp_hasDerivAt t h
  have eq : f ∘ γ = fun _ => c := funext hc
  rw [eq] at D
  exact D.unique (hasDerivAt_const _ _)

/-!
### Unit 30. The exterior derivative

An $`n`-form $`\omega` on $`E` assigns a continuous alternating $`n`-tensor to each point. The exterior derivative $`d\omega` differentiates this assignment and alternates the new slot with the old ones. Order the vectors from $`v_0` to $`v_n` and write $`v_{\widehat i}` for the tuple omitting $`v_i`. For differentiable forms and differentiable primitives we call $`\omega` closed if $`d\omega=0` and exact if $`\omega=d\eta` for a form $`\eta`.

Lemma. The signed directional sum

At a differentiability point $`x` of $`\omega`, one has $$`(d\omega)_x(v)=\sum_{i=0}^n(-1)^i D[y\mapsto\omega_y(v_{\widehat i})]_x(v_i).`

Proof. Before alternation, differentiating $`\omega` produces a linear map sending a direction $`u` to the derivative tensor $`D\omega_x(u)`. To alternate it, select $`v_i` as this direction and leave the other arguments in their original order. Moving $`v_i` to the first position crosses $`i` slots, hence gives the sign $`(-1)^i`. Evaluation on the fixed remaining tuple is continuous linear, so it commutes with differentiation. Mathlib's evaluation formula combines these two steps.

Scope. All vectors in the tuple are held fixed while the base point varies.
-/

lemma signedDifferential (ω : E → E [⋀^Fin n]→L[ℝ] ℝ)
    {x : E} (h : DifferentiableAt ℝ ω x) (v : Fin (n+1) → E) :
    extDeriv ω x v =
      ∑ i, (-1)^i.val • fderiv ℝ (ω · (i.removeNth v)) x (v i) :=
  extDeriv_apply h v

/-!
Theorem. Differentiating twice gives zero

For any real $`C^2` form $`\omega` of degree $`n` on a normed vector space, the entire $`(n+2)`-form $`d(d\omega)` is zero.

Proof. Expand the signed sum twice. For indices $`i<j`, differentiating first in the outer direction $`v_i` leaves $`v_j` in position $`j-1` of the shortened tuple. Its coefficient is $`(-1)^{i+j-1}`. Choosing $`v_j` first leaves $`v_i` in position $`i`, with coefficient $`(-1)^{j+i}`. The undifferentiated arguments have the same order. Symmetry of the second derivative for $`C^2` maps makes the two unsigned terms equal. They cancel in pairs. Mathlib proves the general identity by alternating the symmetric second derivative.

Scope. The argument assumes two continuous derivatives in the real normed-space setting.
-/

theorem squareZero (ω : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (h : ContDiff ℝ 2 ω) :
    extDeriv (extDeriv ω) = 0 :=
  extDeriv_extDeriv h (by simp)

/-!
Example. A constant coefficient form

If $`A` is a fixed continuous alternating $`n`-tensor and $`\omega_x=A` everywhere, then $`d\omega` vanishes at every point.

Solution. Fix $`x` and a tuple of vectors. For each omitted index the scalar function $`y\mapsto A(v_{\widehat i})` is constant, so its derivative in the direction $`v_i` is zero. Thus every summand vanishes separately. The formal calculation takes a shorter route. The derivative of the tensor-valued constant map is already the zero linear map, and alternating it gives the zero tensor. This works independently of the size of $`A`.

Scope. Constancy refers to the base point, with the vector slots still multilinear.
-/

theorem constantForm (A : E [⋀^Fin n]→L[ℝ] ℝ) (x : E) :
    extDeriv (fun _ : E => A) x = 0 := by
  rw [extDeriv, fderiv_const_apply, alternatizeUncurryFin,
    _root_.map_zero]

/-!
Exercise. Superpose two closed forms

If $`\omega,\eta` are differentiable at $`x` and both exterior derivatives vanish there, show $`d(\omega+c\eta)_x=0` for every real constant $`c`.

Hint. Justify differentiability of $`c\eta` before applying additivity.

Solution. Multiplication by the fixed real scalar $`c` is continuous linear on the tensor space, hence preserves differentiability. Additivity of the derivative and linearity of alternation then give $`d(\omega+c\eta)_x=d\omega_x+d(c\eta)_x`. The scalar can pass through differentiation and alternation, leaving $`d\omega_x+c\,d\eta_x`. Both terms are zero by the hypotheses. A variable coefficient would contribute an additional derivative term and would require a different argument.

Scope. Closedness is used at just one point. No neighborhood condition is needed.
-/

theorem closedCombination (ω η : E → E [⋀^Fin n]→L[ℝ] ℝ)
    {x : E} (hω : DifferentiableAt ℝ ω x)
    (hη : DifferentiableAt ℝ η x) (z : extDeriv ω x = 0)
    (w : extDeriv η x = 0) (c : ℝ) :
    extDeriv (ω + c • η) x = 0 := by
  rw [extDeriv_add hω (hη.const_smul c), extDeriv_smul, z, w,
    smul_zero, add_zero]

/-!
### Unit 31. Curl and the obstruction to a potential

Identify a vector field on Euclidean space with the covector field obtained by taking scalar products. For a differentiable covector field $`A`, define its rotation on an ordered pair by $`R_A(x;u,v)=DA_x(u)(v)-DA_x(v)(u)`. In the plane the standard ordered basis recovers scalar curl. This formula also makes sense in any normed space, using the covector field directly.

Lemma. Curl is an exterior derivative

Regard a covector field $`A` as an alternating one-form $`\alpha`. Using zero for a missing derivative, its exterior derivative on the pair $`v_0,v_1` equals $`R_A(x;v_0,v_1)`.

Proof. Passing from a covector to a tensor with one slot changes only how the argument is packaged. This identification is an invertible linear isometry, hence carries $`DA_x(u)` to $`D\alpha_x(u)`. Its inverse also preserves differentiability. Thus if one derivative fails to exist, both fail and both default to zero. In the signed sum defining $`d\alpha`, the index $`0` leaves $`v_1` as the only argument. The index $`1` leaves $`v_0` and has negative sign. We obtain $`DA_x(v_0)(v_1)-DA_x(v_1)(v_0)`, exactly the stated rotation.

Scope. The total derivative convention in Lean also gives equality at singular points.
-/

lemma rotationFormula (A : E → E →L[ℝ] ℝ) (x : E)
    (v : Fin 2 → E) :
    extDeriv (ofSubsingletonLIE (0 : Fin 1) ∘ A) x v =
      rotation A x (v 0) (v 1) := by
  rw [extDeriv, LinearIsometryEquiv.comp_fderiv,
    alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [rotation, sub_eq_add_neg, Fin.removeNth]
  rfl

/-!
Theorem. A gradient has zero rotation

If $`f` is a real scalar field of class $`C^2` at $`x`, its differential field $`Df` has zero rotation at $`x` on every ordered pair.

Proof. The field $`A(y)=Df_y` has derivative $`DA_x=D^2 f_x`. By the symmetry theorem for continuous second derivatives, $`D^2f_x(u,v)=D^2f_x(v,u)`. One way to see the symmetry is to form the mixed finite difference over the parallelogram with sides $`su,tv`. Divide by $`st` and let both numbers tend to zero. Integrating the two derivatives in either order gives the same limit by continuity. The rotation subtracts these equal entries, giving zero.

Scope. No choice of inner product is needed when using the differential field.
-/

theorem gradientRotation (f : E → ℝ) {x : E}
    (h : ContDiffAt ℝ 2 f x) (u v : E) :
    rotation (fderiv ℝ f) x u v = 0 := by
  exact sub_eq_zero.mpr (h.isSymmSndFDerivAt (by simp) u v)

/-!
Example. A field with constant rotation

For continuous covectors $`p,q`, take the field $`A(x)=p(x)q`. Its rotation on $`u,v` is $`(p\wedge q)(u,v)` at every point.

Solution. The map $`x\mapsto p(x)q` is continuous linear with values in the space of covectors. It therefore has derivative $`u\mapsto p(u)q` at each $`x`. Applying the resulting covector to $`v` gives $`p(u)q(v)`. The reversed order gives $`p(v)q(u)`. Their difference is the wedge from Unit 28. In plane coordinates $`p(x,y)=x` and $`q(x,y)=y`, the field is $`x\,dy`, and the wedge reads one on the standard ordered basis.

Scope. This field is linear in position and the resulting rotation is constant.
-/

theorem tiltedField (p q : E →L[ℝ] ℝ) (x u v : E) :
    rotation (p.smulRight q) x u v = wedge p q u v := by
  rw [rotation, (p.smulRight q).hasFDerivAt.fderiv]
  rfl

/-!
Exercise. Rule out a global potential

Suppose $`(p\wedge q)(u,v)\ne0` for some pair. Prove that no global $`C^2` scalar function $`f` satisfies $`Df_x=p(x)q` everywhere.

Hint. Compare rotations of the two proposed fields at the origin.

Solution. Assume such $`f` exists. At the origin, the rotation of its differential on $`u,v` is zero by symmetry of its second derivative. The hypothesized identity is an equality of entire covector fields, so it remains valid after taking the rotation. The preceding example evaluates that rotation as $`(p\wedge q)(u,v)` even at the origin. This contradicts the hypothesis. Equality of only the field values at the origin would not justify comparing their derivatives.

Scope. A single nonzero rotation prevents the existence of a global potential.
-/

theorem noPotential (p q : E →L[ℝ] ℝ) {u v : E}
    (h : wedge p q u v ≠ 0) :
    ¬ ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ fderiv ℝ f = p.smulRight q := by
  rintro ⟨f, hf, he⟩
  have H := gradientRotation f (x := 0) hf.contDiffAt u v
  rw [he, tiltedField] at H
  exact h H

/-!
### Unit 32. Transporting forms by a map

Given $`f:E\to F`, the pullback of a form $`\omega` on $`F` is the form on $`E` defined by $`(f^*\omega)_x(v)=\omega_{f(x)}(Df_x\circ v)`. The tuple $`v` lists the vectors to insert. Each vector moves forward under the derivative while the form moves back to the source. The Lean function pull implements this convention.

Lemma. Order of successive pullbacks

Let $`f:E\to F` be differentiable at $`x` and $`g:F\to G` differentiable at $`f(x)`. For any $`n`-form $`\omega` on $`G`, $$`((g\circ f)^*\omega)_x=(f^*(g^*\omega))_x.`

Proof. Fix a tuple of vectors at $`x`. Both sides evaluate the same tensor at $`g(f(x))`. On the left each vector is sent through $`D(g\circ f)_x`. On the right each first passes through $`Df_x` and then through $`Dg_{f(x)}`. The chain rule says the resulting vectors coincide slot by slot. Evaluation gives the same scalar for every tuple, hence equality of the alternating tensors.

Scope. Differentiability of the maps suffices. No differential of $`\omega` enters.
-/

lemma pullComposition {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : E → F) (g : F → G)
    (ω : G → G [⋀^Fin n]→L[ℝ] ℝ) {x : E}
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    pull (g ∘ f) ω x = pull f (pull g ω) x := by
  unfold pull
  rw [fderiv_comp x hg hf]
  rfl

/-!
Theorem. The exterior derivative commutes with pullback

If $`f` is $`C^2` at $`x` and $`\omega` is differentiable at $`f(x)`, then $$`d(f^*\omega)_x=(f^*d\omega)_x.`

Proof. Differentiate $`\omega_{f(x)}(Df_x v_1,\ldots,Df_x v_n)` in a new direction. Differentiating the coefficient tensor contributes $`D\omega` evaluated along the image of that direction, by the chain rule. Differentiating a vector argument contributes a second derivative of $`f`. After alternation, each second-derivative term occurs twice with opposite signs, since $`D^2f_x` is symmetric in the two involved directions. The first contribution therefore remains alone, giving $`d\omega` on the pushed-forward tuple. Mathlib formalizes this cancellation in its exterior pullback theorem.

Scope. The map need not be invertible, injective or of constant rank.
-/

theorem pullDifferential (f : E → F)
    (ω : F → F [⋀^Fin n]→L[ℝ] ℝ) {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hω : DifferentiableAt ℝ ω (f x)) :
    extDeriv (pull f ω) x = pull f (extDeriv ω) x :=
  extDeriv_pullback hω hf (by simp)

/-!
Example. Collapse of two directions

Using zero for a missing derivative, suppose $`Df_x(v_i)=Df_x(v_j)` for distinct slots $`i,j`. Then $`(f^*\omega)_x(v)=0` for every $`\omega` of the matching degree.

Solution. Evaluate the pullback on the entire tuple $`v`. The tensor $`\omega_{f(x)}` receives the tuple $`w` with $`w_k=Df_x(v_k)`. Its entries $`w_i` and $`w_j` are equal by hypothesis. Alternation forces the value to vanish. For a projection this occurs when the two original directions differ by a vector in the kernel. Their original values can be quite different even though the projection cannot distinguish them.

Scope. The evaluation identity extends to the default derivative used by Lean.
-/

theorem collapsedPair (f : E → F)
    (ω : F → F [⋀^Fin n]→L[ℝ] ℝ) (x : E) (v : Fin n → E)
    {i j : Fin n} (h : i ≠ j)
    (he : fderiv ℝ f x (v i) = fderiv ℝ f x (v j)) :
    pull f ω x v = 0 := by
  exact (ω (f x)).map_eq_zero_of_eq (fderiv ℝ f x ∘ v) he h

/-!
Exercise. Pulling back a primitive

Let $`f` be $`C^2` and $`\eta` a differentiable form. If $`\omega=d\eta`, prove that $`f^*\omega` is exact by giving a primitive.

Hint. Apply commutation to $`\eta` itself. Pay attention to the degree of the candidate.

Solution. Try $`f^*\eta`. This form is differentiable by the chain and product rules since $`Df` and $`\eta` are differentiable. It has degree one less than $`f^*\omega`, as required. Fix a point $`x`. Commutation gives $`d(f^*\eta)_x=(f^*d\eta)_x`. Replace $`d\eta` by $`\omega` using the assumed equality of forms. The remaining expression is $`(f^*\omega)_x`. Since $`x` was arbitrary, we have an equality of forms on the entire source. This gives an explicit primitive without solving a new differential equation.

Scope. Lean checks the displayed derivative identity. The regularity of the primitive is explained above.
-/

theorem pullPrimitive (f : E → F) (η : F → F [⋀^Fin n]→L[ℝ] ℝ)
    (ω : F → F [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (hf : ContDiff ℝ 2 f) (hη : Differentiable ℝ η)
    (hω : ω = extDeriv η) :
    pull f ω = extDeriv (pull f η) := by
  subst ω
  funext x
  exact (pullDifferential f η hf.contDiffAt (hη (f x))).symm

/-!
A projection can hide information from the evaluation of a particular tuple. Does access to all tuples restore it? The key condition is that the derivative reaches every target direction. First commute differentiation and pullback. Then lift an arbitrary list of target vectors, one vector at a time, and compare the resulting evaluations.

Workshop. Detecting closedness through a submersion

Let $`f:E\to F` be $`C^2` at $`x` with surjective derivative there. Let $`\omega` be differentiable at $`f(x)`. Establish $$`d(f^*\omega)_x=0\quad\Longleftrightarrow\quad d\omega_{f(x)}=0.`

Hint. After commutation, apply the equality of alternating maps to a tuple of preimages. No common linear right inverse is needed.

Solution. Put $`L=Df_x` and $`B=d\omega_{f(x)}`. By commutation the tensor on the left sends any tuple $`w` to $`B(L\circ w)`. Suppose this vanishes for every $`w`. To test $`B`, take an arbitrary tuple $`v` in $`F`. For each index $`i`, surjectivity supplies $`w_i` with $`Lw_i=v_i`. This gives $`L\circ w=v`, hence $`B(v)=B(L\circ w)=0`. An alternating map vanishing on all tuples is the zero map. Conversely, if $`B=0` then every evaluation $`B(L\circ w)` is zero, even without the surjectivity hypothesis. The two directions explain exactly where the extra assumption enters.

Scope. Surjectivity is required only for the derivative at the specified point.
-/

theorem detectClosed (f : E → F) (ω : F → F [⋀^Fin n]→L[ℝ] ℝ)
    {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hs : Surjective (fderiv ℝ f x))
    (hω : DifferentiableAt ℝ ω (f x)) :
    extDeriv (pull f ω) x = 0 ↔ extDeriv ω (f x) = 0 := by
  rw [pullDifferential f ω hf hω]
  constructor
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    let w := fun i => Classical.choose (hs (v i))
    have hw : fderiv ℝ f x ∘ w = v :=
      funext fun i => Classical.choose_spec (hs (v i))
    have H := congrArg (fun A => A w) h
    change extDeriv ω (f x) (fderiv ℝ f x ∘ w) = 0 at H
    rw [hw] at H
    exact H
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    change extDeriv ω (f x) (fderiv ℝ f x ∘ v) = 0
    rw [h]
    rfl

end Atlas.C6
end

/-!
## 21. Orientation and Stokes

[Page 117](books/Manifolds.pdf#page=117)

### Which pieces of a boundary survive?

Orient the plane by the ordered standard basis. A positively oriented boundary is followed with the interior to the left. For a form $`P\,dx+Q\,dy` its integral along a path $`(x(t),y(t))` has integrand $`P(x,y)x'(t)+Q(x,y)y'(t)`. Reversing the path changes the sign.

In a box with coordinates $`x_1,\dots,x_m`, the outward flux of $`F` uses $`+F_i` at the upper face and $`-F_i` at the lower face in direction $`i`. The interior quantity is the trace of the derivative. Unit 37 proves the box identity, Unit 38 changes flux to circulation, and Unit 44 transfers the calculation to a parametrized surface.

-/

noncomputable section
open Set MeasureTheory
namespace Atlas.C7

def along (f v : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, f t * v t
def turn (a b c d : ℝ) := a*d - b*c
def edge (p q : ℝ × ℝ) := turn p.1 p.2 q.1 q.2 / 2

abbrev R (n : ℕ) := Fin (n+1) → ℝ
variable {n : ℕ}
def div (D : R n → R n →L[ℝ] R n) (x : R n) :=
  ∑ i, D x (Pi.single i 1) i
def flux (a b : R n) (F : R n → R n) :=
  ∑ i : Fin (n+1),
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F (i.insertNth (b i) y) i) -
     ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F (i.insertNth (a i) y) i)
def rim (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) :=
  ((∫ x in a..b, P (x,c)) - ∫ x in a..b, P (x,d)) +
  ((∫ y in c..d, Q (b,y)) - ∫ y in c..d, Q (a,y))

/-!
### Unit 33. Work and endpoints

A one-form on the line has the shape $`A(x)\,dx`. Along $`x=\gamma(t)` its coefficient is $`p(t)=A(\gamma(t))` and the velocity is $`v(t)=\gamma'(t)`. Write $`L(p,v;a,b)=\int_a^b p(t)v(t)\,dt`. In contrast to the mass of a wire, work records the sign of velocity. It is exact when $`A` is the derivative of a potential $`U`.

Lemma. Constant work rate

If the coefficient is the constant $`k` and the velocity is the constant $`v`, then $`L=(b-a)kv`.

Proof. The pullback to the time axis has coefficient $`kv` at every instant. Its integral is the signed length of the time interval multiplied by this coefficient. Thus the displacement $`(b-a)v`, multiplied by $`k`, gives the required work. In particular a zero velocity contributes nothing however large the coefficient is.

Scope. Constant data give an integrable function for all finite endpoints.
-/

lemma constantAlong (k v a b : ℝ) :
    along (fun _ => k) (fun _ => v) a b = (b-a)*(k*v) := by
  rw [along, intervalIntegral.integral_const, smul_eq_mul]

/-!
Theorem. The endpoint rule

Suppose $`U'(\gamma(t))=p(t)` and $`\gamma'(t)=v(t)` exist for all $`t`, and $`pv` is interval integrable between $`a` and $`b`. Then $$`L(p,v;a,b)=U(\gamma(b))-U(\gamma(a)).`

Proof. Put $`H(t)=U(\gamma(t))`. By the one-variable chain rule the derivative at $`t` is $`U'(\gamma(t))\gamma'(t)=p(t)v(t)`. The fundamental theorem of calculus for an everywhere differentiable function with integrable derivative says that integrating $`H'` gives $`H(b)-H(a)`. Its hypotheses hold by the two derivative assumptions and the separate integrability condition. Substitute the definition of $`H` to obtain the endpoint rule.

Scope. The potential only needs derivatives at points visited by the path.
-/

theorem exactAlong (U γ p v : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ t, HasDerivAt U (p t) (γ t))
    (hg : ∀ t, HasDerivAt γ (v t) t)
    (hi : IntervalIntegrable (fun t => p t * v t) volume a b) :
    along p v a b = U (γ b) - U (γ a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := U ∘ γ) _ hi
  exact fun t _ => (hu t).comp t (hg t)

/-!
Example. Moving against a constant force

Compute $`L` when $`p=2`, $`v=-3`, $`a=0` and $`b=1`.

Solution. The displacement is $`(1-0)(-3)=-3`. The constant work formula gives $`2(-3)=-6`. The negative sign is meaningful. Over a unit interval the motion is opposite to the positive coordinate direction in which the force acts. Replacing the signed velocity by its absolute value would incorrectly give positive work.

Scope. This example distinguishes signed work from a scalar length integral.
-/

theorem backwards :
    along (fun _ => (2 : ℝ)) (fun _ => -3) 0 1 = -6 := by
  rw [constantAlong]
  norm_num

/-!
Exercise. A closed trip

Under the endpoint rule's hypotheses, assume also $`\gamma(a)=\gamma(b)`. Show that the work is zero.

Hint. Compare the two values of the same potential, even if the path turns around repeatedly.

Solution. Apply the endpoint rule before imposing the extra assumption. Substituting $`\gamma(b)` for $`\gamma(a)` gives the same real number $`U(\gamma(b))` in both terms. Their difference is zero. Thus every cancellation along the route is accounted for by a single equality of endpoints. No monotonicity of the parametrization was required.

Scope. The existence of a single potential along the entire trip is essential here.
-/

theorem loopAlong (U γ p v : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ t, HasDerivAt U (p t) (γ t))
    (hg : ∀ t, HasDerivAt γ (v t) t)
    (hi : IntervalIntegrable (fun t => p t * v t) volume a b)
    (h : γ a = γ b) : along p v a b = 0 := by
  rw [exactAlong U γ p v a b hu hg hi, h, sub_self]

/-!
### Unit 34. Orientation through overlaps

An ordered pair of planar vectors forms a frame when $`D(a,b,c,d)=ad-bc` is nonzero, with columns $`(a,b),(c,d)`. Its sign gives one of two orientations. An oriented atlas requires positive transition determinants on overlaps. To see why signs can be compared consistently through a third chart, we need to follow the order of the columns under composition.

Lemma. Interchanging columns

Exchanging the two vectors changes $`D(a,b,c,d)` into $`-D(a,b,c,d)`.

Proof. The new diagonal products are $`cb` and $`da`. Their difference is $`bc-ad`, the negative of $`ad-bc`. This proves the identity without any assumption of independence. For a genuine frame the value is nonzero and the change of sign therefore changes the orientation.

Scope. The sign formula holds for all columns. Only frames define an orientation.
-/

lemma swapFrame (a b c d : ℝ) : turn c d a b = -turn a b c d := by
  unfold turn
  ring

/-!
Theorem. Composing two transitions

For two real plane matrices with columns $`(a,b),(c,d)` and $`(e,f),(g,h)`, the signed determinant of their product is the product of their signed determinants.

Proof. The first output column is $`(ae+cf,be+df)` and the second is $`(ag+ch,bg+dh)`. Expand the product of the first and fourth entries and subtract the product of the middle two. The terms $`abeg` and $`cdfh` occur with both signs. The survivors group as $`ad(eh-fg)-bc(eh-fg)`. Factoring gives $`(ad-bc)(eh-fg)`, as claimed.

Scope. This calculation is the two-dimensional transition law at a point.
-/

theorem transitionSign (a b c d e f g h : ℝ) :
    turn (a*e+c*f) (b*e+d*f) (a*g+c*h) (b*g+d*h) =
      turn a b c d * turn e f g h := by
  unfold turn
  ring

/-!
Example. Two positive changes

If both initial signed determinants are positive, prove that their composed transition has positive signed determinant.

Solution. The composition law expresses the final determinant as the product of the two given real numbers. Multiplication by a positive number preserves strict inequalities. Multiply the first positivity inequality by the second determinant to conclude that the product is positive. This explains the compatibility test on successive overlaps.

Scope. All statements here are pointwise. Existence of an oriented atlas is a global question.
-/

theorem positiveOverlap (a b c d e f g h : ℝ)
    (h₁ : 0 < turn a b c d) (h₂ : 0 < turn e f g h) :
    0 < turn (a*e+c*f) (b*e+d*f) (a*g+c*h) (b*g+d*h) := by
  rw [transitionSign]
  exact mul_pos h₁ h₂

/-!
Exercise. Turning both arrows around

Show that replacing both columns by their negatives preserves the signed determinant.

Hint. Count the minus signs in each of the two products.

Solution. The new first product equals $`(-a)(-d)=ad`. The other becomes $`(-b)(-c)=bc`. Their difference is unchanged. The two sign changes therefore compensate, including for a nonorthogonal frame. This is different from exchanging the two columns, which contributes a single minus sign.

Scope. The exercise concerns two simultaneous column negations.
-/

theorem doubleFlip (a b c d : ℝ) :
    turn (-a) (-b) (-c) (-d) = turn a b c d := by
  unfold turn
  ring

/-!
### Unit 35. Gluing directed integrals

An oriented path can be described on several successive parameter intervals. Each piece gives an integral of the same kind as in Unit 33. Consistency requires two tests. Subdivision must preserve the sum, and reversing direction must negate the contribution. The distinction between reversing the endpoints and changing the parameter explains the velocity sign in the pullback.

Lemma. Reversing the bounds

For any $`f,v` and endpoints $`a,b`, $`L(f,v;b,a)=-L(f,v;a,b)`.

Proof. By definition the directed integral is the integral over the interval going forward minus the one going backward, with the half-open interval empty when its endpoints are out of order. Interchanging $`a` and $`b` interchanges these two terms. The difference is therefore negated. This argument also covers the case $`a=b`.

Scope. This symmetry uses the directed interval convention even for the default integral.
-/

lemma reverseBounds (f v : ℝ → ℝ) (a b : ℝ) :
    along f v b a = -along f v a b :=
  intervalIntegral.integral_symm _ _

/-!
Theorem. Subdivision along a path

If $`f` and $`v` are continuous on the line, then $`L(f,v;a,b)+L(f,v;b,c)=L(f,v;a,c)` for all endpoints.

Proof. The product is continuous, hence integrable on each of the intervals with endpoints $`a,b` and $`b,c`. For increasing endpoints, additivity of the integral on disjoint half-open pieces gives the equality. Reversing any directed piece changes its sign by the lemma. This also accounts for the case in which one piece retraces part of the other. The directed additivity rule therefore applies in every ordering.

Scope. The two pieces arise by cutting the same parametrized data.
-/

theorem joinPaths (f v : ℝ → ℝ) (a b c : ℝ)
    (hf : Continuous f) (hv : Continuous v) :
    along f v a b + along f v b c = along f v a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((hf.mul hv).intervalIntegrable _ _)
    ((hf.mul hv).intervalIntegrable _ _)

/-!
Example. An immediate return

Show that traversing $`[a,b]` and then retracing it in reverse yields zero total directed integral.

Solution. Write the total as $`L(f,v;a,b)+L(f,v;b,a)`. By reversal the second term is the additive inverse of the first. Adding a real number and its inverse gives zero. This argument uses no potential. The cancellation follows solely because every piece of the outward route is repeated in reverse.

Scope. The two contributions use exactly the same data with opposite bounds.
-/

theorem retrace (f v : ℝ → ℝ) (a b : ℝ) :
    along f v a b + along f v b a = 0 := by
  rw [reverseBounds f v a b, add_neg_cancel]

/-!
Exercise. Reverse the clock itself

Prove $`L(f(-t),-v(-t);-b,-a)=-L(f,v;a,b)`, reading the first two arguments as functions of $`t`.

Hint. Separate the minus sign from the velocity, then substitute $`u=-t`.

Solution. The integrand is $`-f(-t)v(-t)`. Factor out the negative sign. Reflection sends the interval with endpoints $`-b,-a` onto the one with endpoints $`a,b` in the interval substitution rule. The absolute scale is one, so the remaining integral becomes $`\int_a^b f(u)v(u)\,du`. The extracted minus sign gives the asserted result. Reflection preserves integrability in both directions.

Scope. The transformation is reflection of the parameter and includes the induced change in velocity.
-/

theorem reverseClock (f v : ℝ → ℝ) (a b : ℝ) :
    along (fun t => f (-t)) (fun t => -v (-t)) (-b) (-a) =
      -along f v a b := by
  unfold along
  simp_rw [mul_neg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_neg (fun x => f x * v x)]
  simp

/-!
### Unit 36. Area from oriented edges

Define the edge contribution $`E(p,q)=(p_1q_2-p_2q_1)/2`. It is the signed area of the triangle with vertices $`0,p,q`. Half the parallelogram area in Unit 21 gives its magnitude, and ordering the vertices gives its sign. Summing these contributions around a loop will eliminate the arbitrary choice of origin. We first examine a triangle.

Lemma. An interior edge disappears

For any two planar points $`p` and $`q`, $`E(p,q)+E(q,p)=0`.

Proof. Both terms use the same pair of columns in opposite order. The swap law of Unit 34 negates the determinant, and dividing by two preserves this sign relation. Their sum is zero. It follows that if two oriented triangles traverse their common side in opposite directions, that side has no net contribution.

Scope. The identity also covers a segment reduced to a point.
-/

lemma cancelEdge (p q : ℝ × ℝ) : edge p q + edge q p = 0 := by
  unfold edge
  rw [swapFrame p.1 p.2]
  ring

/-!
Theorem. Three edges and one determinant

For any planar $`p,q,r`, $$`E(p,q)+E(q,r)+E(r,p)=\tfrac12\det(q-p,r-p).`

Proof. Distribute the two differences in the determinant. This gives $`\det(q,r)-\det(q,p)-\det(p,r)+\det(p,p)`. The last term vanishes. Reverse the order in each of the two subtracted terms, changing their signs. The expression becomes $`\det(q,r)+\det(p,q)+\det(r,p)`. Halving gives the edge sum. The differences on the right also explain why translating the whole triangle has no effect.

Scope. The formula returns signed area and allows collinear vertices.
-/

theorem polygonTriangle (p q r : ℝ × ℝ) :
    edge p q + edge q r + edge r p =
      turn (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2) / 2 := by
  unfold edge turn
  ring

/-!
Example. Away from the origin

Evaluate the cyclic edge sum for $`(1,1),(4,1),(1,3)` in that order.

Solution. Subtract the first vertex from the other two. The displacement columns are $`(3,0)` and $`(0,2)`, with determinant $`6`. The triangle identity gives $`6/2=3`. The sign is positive because the first displacement points right and the second points up. This calculation avoids computing three separate edge determinants.

Scope. A cyclic ordering of the vertices is part of the data.
-/

theorem triangleExample :
    edge (1,1) (4,1) + edge (4,1) (1,3) + edge (1,3) (1,1) = 3 := by
  rw [polygonTriangle]
  norm_num [turn]

/-!
Exercise. Erase the diagonal

Add the edge sums of $`(p,q,r)` and $`(p,r,s)`. Show that exactly the four outer contributions remain.

Hint. Look for the two appearances of the same diagonal.

Solution. The first triangle contributes $`E(p,q)+E(q,r)+E(r,p)`. The second contributes $`E(p,r)+E(r,s)+E(s,p)`. Group $`E(r,p)` with $`E(p,r)`. Their sum is zero by the edge lemma. Reading the remaining terms in cyclic order gives the desired four edges. The proof uses algebra alone and continues to hold for self-intersecting loops.

Scope. For a crossing loop the algebraic sum can include negative contributions.
-/

theorem triangulate (p q r s : ℝ × ℝ) :
    (edge p q + edge q r + edge r p) +
    (edge p r + edge r s + edge s p) =
      edge p q + edge q r + edge r s + edge s p := by
  linarith [cancelEdge p r]

/-!
### Unit 37. Stokes on boxes

Let $`B=[a,b]\subset\mathbb R^{n+1}`, with bounds taken coordinatewise. For $`D(x)=DF(x)` put $`\operatorname{div}F=\sum_i(D(x)e_i)_i`. Define $`\Phi_B(F)` by summing the integral of $`F_i` on the face $`x_i=b_i` minus its integral on $`x_i=a_i`. Face integrals use the remaining coordinates. These are precisely the opposing boundary signs of the flux form.

Lemma. The shared face

Let $`u,v,w` be flux values on consecutive parallel sections with a common reference normal. Then $`(v-u)+(w-v)=w-u`.

Proof. Each slab contributes its final face value minus its initial face value. On the common section the first slab uses $`+v` while the second uses $`-v`. By associativity and commutativity bring these terms together. They add to zero, leaving only $`w-u`. The equality depends on measuring the shared flux in the same reference direction.

Scope. This algebraic step treats one pair of opposite signs.
-/

lemma oppositeFaces (u v w : ℝ) :
    (v-u) + (w-v) = w-u := by ring

/-!
Theorem. The box flux formula

Suppose $`a\leq b`, $`F` has derivative $`D(x)` at every point of $`\mathbb R^{n+1}`, and its divergence is integrable on $`B`. Then $$`\int_B\operatorname{div}F=\Phi_B(F).`

Proof. Apply the rectangular divergence theorem for fields continuous on the closed box and differentiable in the interior except on a countable set, with integrable divergence. Differentiability gives continuity on the box. Take the exceptional set empty. The integrand in that theorem is the sum of the diagonal entries of $`D(x)`, and each boundary term inserts the upper or lower endpoint into the omitted coordinate. These are exactly the definitions above. For smooth fields the mechanism is integration of each partial derivative along its coordinate, then slicing. The cited Mathlib theorem handles the weaker integrability hypotheses too.

Scope. This is the Euclidean box case of Stokes. The analytic divergence theorem is a library input.
-/

theorem stokesBox (a b : R n) (hab : a ≤ b) (F : R n → R n)
    (D : R n → R n →L[ℝ] R n) (hd : ∀ x, HasFDerivAt F (D x) x)
    (hi : IntegrableOn (div D) (Icc a b)) :
    (∫ x in Icc a b, div D x) = flux a b F := by
  exact integral_divergence_of_hasFDerivAt_off_countable a b hab
    F D ∅ countable_empty (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => hd x) hi

/-!
Example. An incompressible field

Suppose $`F` is differentiable everywhere with derivative $`D`, $`a\leq b` and $`\operatorname{div}F=0` everywhere. Compute its total outward flux.

Solution. The divergence agrees pointwise with the zero function. This supplies the integrability hypothesis, because the integral of the absolute value of zero is zero on every set. Apply the box formula and replace the integrand by zero. The resulting flux is zero. Individual faces need not have zero flow, since the incoming and outgoing contributions enter with opposite signs.

Scope. Zero divergence is assumed globally. Only the total over all faces is determined.
-/

theorem incompressible (a b : R n) (hab : a ≤ b) (F : R n → R n)
    (D : R n → R n →L[ℝ] R n) (hd : ∀ x, HasFDerivAt F (D x) x)
    (hz : ∀ x, div D x = 0) : flux a b F = 0 := by
  have he : div D = fun _ => 0 := funext hz
  have hi : IntegrableOn (div D) (Icc a b) := by
    rw [he]
    exact integrable_zero _ _ _
  rw [← stokesBox a b hab F D hd hi, he]
  simp

/-!
Exercise. A weighted family of boxes

For a finite family $`B_j=[a_j,b_j]` with $`a_j\le b_j`, an everywhere differentiable field $`F`, and divergence integrable on each box, prove $`\sum_j w_j\int_{B_j}\operatorname{div}F=\sum_j w_j\Phi_{B_j}(F)` for arbitrary real $`w_j`.

Hint. Use the theorem before summing. The boxes need not be disjoint.

Solution. Fix an index $`j`. The bounds and integrability assumptions give the box formula for this index. Multiply the equality by $`w_j`, preserving equality for every sign. Now sum over the finite index set. Since corresponding summands are equal, the sums agree. Overlapping regions are counted with their assigned multiplicities, which is exactly what a weighted sum requires.

Scope. This is a finite linear combination of box identities, without a general manifold construction.
-/

theorem stokesChain {ι : Type*} [Fintype ι]
    (a b : ι → R n) (h : ∀ j, a j ≤ b j) (w : ι → ℝ)
    (F : R n → R n) (D : R n → R n →L[ℝ] R n)
    (hd : ∀ x, HasFDerivAt F (D x) x)
    (hi : ∀ j, IntegrableOn (div D) (Icc (a j) (b j))) :
    (∑ j, w j * ∫ x in Icc (a j) (b j), div D x) =
      ∑ j, w j * flux (a j) (b j) F := by
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (w j * ·) (stokesBox _ _ (h j) F D hd (hi j))

/-!
### Unit 38. Circulation around a rectangle

For the form $`P\,dx+Q\,dy`, write $`C(P,Q;a,b,c,d)` for its four directed edge integrals. Integrate $`P` from $`a` to $`b` on the bottom minus the top, then $`Q` from $`c` to $`d` on the right minus the left. For increasing bounds this runs counterclockwise. To relate it to flux, rotate the coefficient pair to $`(Q,-P)`.

Lemma. Rotation turns flux into circulation

For the rotated field $`(Q,-P)` the top minus bottom integrals of $`-P` plus right minus left integrals of $`Q` equal $`C(P,Q;a,b,c,d)`.

Proof. Move the minus signs on $`P` outside each horizontal integral. Subtracting the negative bottom integral adds it, while the top integral remains negative. The vertical terms already have the required order, so regrouping gives bottom minus top plus right minus left. This proves the stated equality of the four directed integrals.

Scope. Only the identity of boundary expressions is used.
-/

lemma rotateField (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    (((∫ x in a..b, -P (x,d)) - ∫ x in a..b, -P (x,c)) +
      ∫ y in c..d, Q (b,y)) - (∫ y in c..d, Q (a,y)) =
      rim P Q a b c d := by
  unfold rim
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg]
  ring

/-!
Theorem. Green's formula

Let $`P,Q` be differentiable everywhere with derivatives $`A,B`. Assume $`K(x,y)=B(x,y)e_1-A(x,y)e_2` is integrable over the rectangle between the endpoints. Then $$`\int_a^b\int_c^d K(x,y)\,dy\,dx=C(P,Q;a,b,c,d).`

Proof. Apply the directed two-dimensional divergence theorem to $`F=(Q,-P)`. The derivatives are $`B` and $`-A` and differentiability supplies continuity. Thus the divergence is $`B e_1+(-A)e_2=K`, integrable by hypothesis. The theorem gives the upper minus lower contributions of $`-P` together with the right minus left contributions of $`Q`. The rotation lemma rewrites these as the required circulation. Directed limits allow either order of each pair of bounds.

Scope. The analytic input is the rectangular divergence theorem in its iterated-integral form.
-/

theorem green (P Q : ℝ × ℝ → ℝ)
    (A B : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (a b c d : ℝ)
    (hp : ∀ x, HasFDerivAt P (A x) x)
    (hq : ∀ x, HasFDerivAt Q (B x) x)
    (hi : IntegrableOn (fun x => B x (1,0) - A x (0,1))
      (uIcc a b ×ˢ uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, B (x,y) (1,0) - A (x,y) (0,1)) =
      rim P Q a b c d := by
  have h := integral2_divergence_prod_of_hasFDerivAt Q (fun x => -P x)
    B (fun x => -A x) a c b d
    (fun x _ => (hq x).continuousAt.continuousWithinAt)
    (fun x _ => (hp x).neg.continuousAt.continuousWithinAt)
    (fun x _ => hq x) (fun x _ => (hp x).neg)
    (by simpa only [neg_apply, ← sub_eq_add_neg] using hi)
  rw [← rotateField]
  simpa only [neg_apply, ← sub_eq_add_neg] using h

/-!
Example. Area from one coordinate

For $`P=0` and $`Q(x,y)=x`, compute $`C(P,Q;a,b,c,d)`.

Solution. The horizontal integrals vanish. On the right edge $`Q=b` is constant, giving $`b(d-c)`. On the left $`Q=a`, giving $`a(d-c)` before the boundary sign. Subtraction gives $`(b-a)(d-c)`. For increasing bounds this is the usual area. Equivalently, the scalar curl is the constant one.

Scope. The sign depends on the directions encoded by the bounds.
-/

theorem areaByRim (a b c d : ℝ) :
    rim (fun _ => 0) (fun p => p.1) a b c d = (b-a)*(d-c) := by
  unfold rim
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-!
Exercise. A reflected rectangle

Prove $`C(P,Q;b,a,c,d)=-C(P,Q;a,b,c,d)` for arbitrary coefficient functions.

Hint. Track vertical and horizontal contributions separately.

Solution. The two horizontal integrals reverse their bounds. By the directed reversal lemma each is negated, so their difference is negated. The two vertical integrals retain their bounds but exchange places because the left and right coordinates are interchanged. Their difference is also negated. The sum is therefore the negative of the original circulation.

Scope. The height endpoints are fixed during this reversal.
-/

theorem reverseRim (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    rim P Q b a c d = -rim P Q a b c d := by
  unfold rim
  rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a]
  ring

/-!
Split a region using a vertical cut. The shared edge will cancel, while the two horizontal edges have to be reassembled. These steps require different facts about the coefficient functions. The resulting proof explains why local boundary formulas fit together.

Workshop. What survives a vertical cut

For continuous $`P` and arbitrary $`Q`, prove $$`C(P,Q;a,b,c,d)+C(P,Q;b,e,c,d)=C(P,Q;a,e,c,d).`

Hint. Apply interval additivity on the two horizontal lines at heights $`c` and $`d`. Identify the internal vertical contribution before using any regularity of $`Q`.

Solution. For fixed $`y` the map $`x\mapsto(x,y)` is continuous. Composing with $`P` gives a continuous integrand, so its intervals from $`a` to $`b` and $`b` to $`e` can be joined. Do this at $`c` and at $`d` to obtain the two full horizontal pieces. The vertical integral at $`x=b` enters positively for the first rectangle and negatively for the second. It cancels without splitting an integral of $`Q`. What remains is the right edge at $`e` minus the left edge at $`a`, completing the circulation formula.

Scope. For arbitrary $`Q` this is an identity of totalized integrals. Ordinary circulation also needs integrable vertical data.
-/

theorem joinRims (P Q : ℝ × ℝ → ℝ) (a b c d e : ℝ)
    (hp : Continuous P) :
    rim P Q a b c d + rim P Q b e c d = rim P Q a e c d := by
  have layer (y : ℝ) : Continuous (fun x => P (x,y)) :=
    hp.comp (continuous_id.prodMk continuous_const)
  have cut (y : ℝ) :
      (∫ x in a..b, P (x,y)) + (∫ x in b..e, P (x,y)) =
        ∫ x in a..e, P (x,y) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((layer y).intervalIntegrable _ _) ((layer y).intervalIntegrable _ _)
  unfold rim
  rw [← cut c, ← cut d]
  ring

end Atlas.C7
end

/-!
## 22. Potentials and periods

[Page 131](books/Manifolds.pdf#page=131)

### Can local primitives be joined?

A one-form is exact if it is the derivative of one potential defined throughout the domain. It is closed if its exterior derivative vanishes. The integral around a closed path is called a period. A nonzero period rules out a global potential, although small pieces of the path may each have a local primitive.

We first work over real normed spaces, then use the complex plane. Write $`z=x+iy`, where $`i^2=-1`. A complex derivative uses the same difference quotient for all nonzero complex directions approaching zero. A holomorphic function has a complex derivative at every point of its open domain. The counterclockwise circle is $`z=c+r e^{it}` for $`0\le t\le2\pi`.

-/

noncomputable section

open Metric MeasureTheory Complex
open scoped Real
namespace Atlas.C8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {a b c : E} {ω : E → E →L[ℝ] ℝ}

def work (ω : E → E →L[ℝ] ℝ) (a b : E) : ℝ :=
  curveIntegral ω (Path.segment a b)

/-!
### Unit 39. Building a potential on a convex set

For a real one-form $`\omega`, let $`W(a,b)` denote the integral along the straight segment from $`a` to $`b`. Its integrand on $`[0,1]` is $`\omega_{a+t(b-a)}(b-a)`. A potential is a scalar function $`P` with $`DP=\omega`. Closedness means $`D\omega_x(u)(v)=D\omega_x(v)(u)`, the vanishing of the rotation in Unit 31. Convexity keeps every segment used below inside the domain.

Lemma. Work around a triangle

On a convex set $`S`, suppose $`\omega` is differentiable and closed at each point of $`S`. For $`a,b,c\in S`, $$`W(a,b)+W(b,c)=W(a,c).`

Proof. Use the map $`H(s,t)=a+t((1-s)b+sc-a)` on the unit square. Convexity keeps its image in $`S`. The pulled-back coefficients on the square have equal cross derivatives. The terms involving $`D\omega` agree by closedness and the terms involving $`H` agree by equality of its mixed partials. The version of the circulation theorem using derivatives within the square therefore gives zero, even without continuity of the derivative. Traverse the square clockwise in $`(s,t)` coordinates. The edge $`t=0` is constant and the other edges give $`W(a,b)`, $`W(b,c)` and $`-W(a,c)`. Mathlib's triangle theorem carries out this argument, allowing derivatives within the set. We restrict the given full derivatives to $`S`.

Scope. Full derivatives suffice even on boundary points. The set need not be open.
-/

lemma triangleWork (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ ω x)
    (hc : ∀ x ∈ s, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u)
    (ha : a ∈ s) (hb : b ∈ s) (hz : c ∈ s) :
    work ω a b + work ω b c = work ω a c :=
  hs.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx u _ v _ => hc x hx u v) ha hb hz

/-!
Theorem. Poincaré lemma for one-forms

If $`\omega` is differentiable and closed on an open convex set $`S` and $`a\in S`, then $`P(b)=W(a,b)` satisfies $`DP_b=\omega_b` at every $`b\in S`.

Proof. Fix $`b\in S`. By the triangle identity, $`P(y)=W(a,b)+W(b,y)` for $`y\in S`. For small $`h`, the difference between $`W(b,b+h)` and $`\omega_b(h)` is bounded by $`\|h\|\sup_{0\le t\le1}\|\omega_{b+th}-\omega_b\|`. Continuity at $`b` makes this supremum tend to zero. Thus $`y\mapsto W(b,y)` has derivative $`\omega_b` at $`b`, the segment-source estimate used in Lean. Adding the constant changes no derivative. The triangle identity transfers the derivative to $`P` within $`S`, and openness gives the ordinary derivative.

Scope. This constructs a primitive in degree one, with a chosen base point.
-/

theorem segmentPotential (hs : Convex ℝ s) (ho : IsOpen s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ ω x)
    (hc : ∀ x ∈ s, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u)
    (ha : a ∈ s) (hb : b ∈ s) :
    HasFDerivAt (work ω a) (ω b) b := by
  have hw : ContinuousOn ω s :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have H : HasFDerivWithinAt (work ω b) (ω b) s b :=
    .curveIntegral_segment_source hs hw hb
  apply HasFDerivWithinAt.hasFDerivAt _ (ho.mem_nhds hb)
  exact (H.const_add (work ω a b)).congr'
    (fun _ hy => (triangleWork hs hd hc ha hb hy).symm) hb

/-!
Example. A uniform field

A fixed covector $`L` gives the constant one-form $`\omega_x=L`. Show that its segment potential based at $`a` equals $`L(b)-L(a)` at $`b`.

Solution. Parameterize the segment by $`\gamma(t)=a+t(b-a)`. The velocity is the fixed vector $`b-a`, and the form is constant. The integrand is consequently $`L(b-a)` throughout the unit interval. Its integral is $`L(b-a)` times the length one of the interval. Use linearity to obtain $`L(b)-L(a)`. At $`b=a` the velocity and the potential both vanish, as expected for a segment of zero length.

Scope. This formula applies on the entire space and does not require boundedness.
-/

theorem uniformWork (L : E →L[ℝ] ℝ) (a b : E) :
    work (fun _ => L) a b = L b - L a := by
  rw [work, curveIntegral_segment_const, map_sub]

/-!
Exercise. Fixing the additive constant

Suppose $`P,Q` have derivative $`\omega_x` at every $`x` of an open convex set $`S`. If $`P(a)=Q(a)` at a single point $`a\in S`, prove $`P=Q` on $`S`.

Hint. Restrict $`P-Q` to the segment joining $`a` to an arbitrary point of $`S`.

Solution. Both functions are differentiable, and their difference has zero derivative throughout $`S`. Fix $`b\in S`. The segment $`\gamma(t)=a+t(b-a)` lies in $`S`. By the chain rule, $`(P-Q)\circ\gamma` has derivative zero on the interior of the unit interval and is continuous up to the endpoints. The mean value theorem gives equal endpoint values. The value at $`a` is zero by normalization, so the value at $`b` is zero. Lean uses the same uniqueness principle on a connected open set, with connectedness supplied by convexity and the base point.

Scope. The conclusion concerns values on $`S`. Outside $`S` the functions may differ.
-/

theorem normalizedUnique (hs : Convex ℝ s) (ho : IsOpen s)
    (P Q : E → ℝ) (hP : ∀ x ∈ s, HasFDerivAt P (ω x) x)
    (hQ : ∀ x ∈ s, HasFDerivAt Q (ω x) x)
    (ha : a ∈ s) (he : P a = Q a) : s.EqOn P Q :=
  ho.eqOn_of_fderiv_eq hs.isPreconnected
    (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hQ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hP x hx).fderiv.trans (hQ x hx).fderiv.symm) ha he

/-!
### Unit 40. A missing point and a nonzero period

Identify the punctured plane with $`\mathbb C\setminus\{c\}`. A complex coefficient $`g` determines the form $`g(z)\,dz` acting by $`v\mapsto g(z)v`. A primitive $`F` has complex derivative $`F'=g`. The period around a circle is the integral of $`g(\gamma(t))\gamma'(t)` for $`\gamma(t)=c+Re^{it}`, $`0\le t\le2\pi`. A nonzero period will detect a global obstruction that disappears on convex neighborhoods.

Lemma. The period of a derivative

Let $`g` be continuous away from $`c` and suppose $`F'=g` there. For every $`R>0`, $`g` is circle integrable on $`|z-c|=R` and its period vanishes.

Proof. Every point on the circle differs from $`c` because the radius is positive. Continuity of $`g` there gives integrability on the compact parameter interval. The chain rule gives $`(F\circ\gamma)'(t)=g(\gamma(t))\gamma'(t)`. By the fundamental theorem of calculus the integral equals $`F(\gamma(2\pi))-F(\gamma(0))`. The two endpoints coincide, so this is zero. The library version permits a derivative within the circle. An ordinary derivative at each circle point supplies that weaker condition.

Scope. Lean extends $`F` arbitrarily at $`c`, since all derivatives here are taken away from $`c`.
-/

lemma periodZero (c : ℂ) {R : ℝ} (hR : 0 < R) (F g : ℂ → ℂ)
    (hg : ∀ z, z ≠ c → ContinuousAt g z)
    (hF : ∀ z, z ≠ c → HasDerivAt F (g z) z) :
    CircleIntegrable g c R ∧ (∮ z in C(c, R), g z) = 0 := by
  constructor
  · apply ContinuousOn.circleIntegrable hR.le
    exact fun z hz =>
      (hg z (ne_of_mem_sphere hz hR.ne')).continuousWithinAt
  · apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := F) hR.le
    exact fun z hz =>
      (hF z (ne_of_mem_sphere hz hR.ne')).hasDerivWithinAt

/-!
Theorem. A simple pole has no primitive

For any complex $`r\ne0`, the one-form $`r\,dz/(z-c)` has no single-valued complex primitive on the whole punctured plane.

Proof. Assume a primitive exists. The coefficient is continuous away from $`c`, so the preceding lemma forces its period on the unit circle about $`c` to vanish. But on $`\gamma(t)=c+e^{it}` we have $`\gamma'(t)=ie^{it}` and $`\gamma(t)-c=e^{it}`. The integrand simplifies to $`ri` for the whole turn. Its integral is $`2\pi i r`, which is nonzero because all factors are nonzero. Lean uses the integral of the reciprocal about its center and pulls out the scalar $`r`. The contradictory period values rule out a primitive.

Scope. This is an obstruction for a specific family, without a classification of all periods.
-/

theorem simplePole (c r : ℂ) (hr : r ≠ 0) :
    ¬ ∃ F : ℂ → ℂ, ∀ z, z ≠ c →
      HasDerivAt F (r * (z-c)⁻¹) z := by
  rintro ⟨F, hF⟩
  have H := (periodZero c zero_lt_one F (fun z => r * (z-c)⁻¹)
    (fun z hz => continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr hz))) hF).2
  rw [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv c one_ne_zero] at H
  exact mul_ne_zero hr (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) Complex.I_ne_zero) H

/-!
Example. Local logarithms

If $`U` is an open convex subset of the complex plane omitting $`c`, then $`1/(z-c)` does have a complex primitive on $`U`.

Solution. Each $`z\in U` has $`z-c\ne0`. Inversion is complex differentiable there, so $`z\mapsto(z-c)^{-1}` is differentiable on $`U`. The one-dimensional complex version of the convex primitive theorem applies. Its closedness condition holds because the derivative of the coefficient acts by complex multiplication and the two direction factors commute. It supplies a primitive with derivatives within $`U`. At any point of an open set the within-set derivative is the ordinary derivative, giving the claim.

Scope. Any open ball about $`z_0\ne c` of radius $`|z_0-c|` qualifies.
-/

theorem localLog (c : ℂ) (U : Set ℂ) (ho : IsOpen U)
    (hs : Convex ℝ U) (hc : c ∉ U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (z-c)⁻¹ z := by
  have hd : DifferentiableOn ℂ (fun z => (z-c)⁻¹) U := by
    intro z hz
    have h : z ≠ c := fun he => hc (he ▸ hz)
    exact ((differentiableAt_id.sub_const c).inv
      (sub_ne_zero.mpr h)).differentiableWithinAt
  obtain ⟨F, hF⟩ := hs.exists_forall_hasDerivWithinAt hd
  exact ⟨F, fun z hz => (hF z hz).hasDerivAt (ho.mem_nhds hz)⟩

/-!
Exercise. Removing an exact summand

On $`\mathbb C\setminus\{c\}` suppose $`G'=g`. Prove $`h+g` has a primitive if and only if $`h` has one.

Hint. Use subtraction in one direction and addition in the other.

Solution. Suppose $`F` is a primitive for $`h+g`. By the derivative rule for differences, $`F-G` has derivative $`(h+g)-g=h` at every point away from $`c`. Conversely, given $`H` with $`H'=h`, the sum $`H+G` has derivative $`h+g` throughout the punctured plane. Each construction uses the same fixed global primitive $`G`. Independently chosen local primitives on several small disks would leave an extra problem of making the choices agree.

Scope. This equivalence uses no integral, continuity of $`h`, or behavior at $`c`.
-/

theorem stripExact (c : ℂ) (h g G : ℂ → ℂ)
    (hG : ∀ z, z ≠ c → HasDerivAt G (g z) z) :
    (∃ F : ℂ → ℂ, ∀ z, z ≠ c → HasDerivAt F (h z + g z) z) ↔
    (∃ H : ℂ → ℂ, ∀ z, z ≠ c → HasDerivAt H (h z) z) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F - G, fun z hz => ?_⟩
    simpa only [add_sub_cancel_right] using
      (hF z hz).sub (hG z hz)
  · rintro ⟨H, hH⟩
    exact ⟨H + G, fun z hz => (hH z hz).add (hG z hz)⟩

/-!
Consider a measurement with a known potential plus an unknown multiple of the reciprocal form. A potential contribution can look complicated pointwise, yet its derivative can be removed before any integration. The remaining term gives a sharp test. Recover both the obstruction when the coefficient is nonzero and the primitive when it vanishes.

Workshop. Which coefficients permit a global primitive?

Fix $`c,r\in\mathbb C` and let $`G'=g` away from $`c`. Show that $$`\left(\frac{r}{z-c}+g(z)\right)dz` has a global primitive on $`\mathbb C\setminus\{c\}` exactly when $`r=0`.

Hint. Remove the exact summand first. In the zero case exhibit an actual function with the required derivative.

Solution. Set $`h(z)=r(z-c)^{-1}`. The preceding exercise gives an equivalence between existence of a primitive of $`h+g` and of $`h`. If $`r\ne0`, the simple-pole theorem rules out the latter by evaluating its period once around $`c`. Thus existence forces $`r=0`. Conversely, when $`r=0`, the function $`h` vanishes at every point of the domain. The zero function has this derivative, and restoring $`G` gives the desired primitive $`G` for $`h+g`. This argument detects the coefficient without imposing a size condition on $`g` near $`c`.

Scope. The conclusion uses the supplied global primitive of the remainder.
-/

theorem poleCriterion (c r : ℂ) (g G : ℂ → ℂ)
    (hG : ∀ z, z ≠ c → HasDerivAt G (g z) z) :
    (∃ F : ℂ → ℂ, ∀ z, z ≠ c →
      HasDerivAt F (r * (z-c)⁻¹ + g z) z) ↔ r = 0 := by
  rw [stripExact c (fun z => r * (z-c)⁻¹) g G hG]
  constructor
  · intro h
    by_contra hr
    exact simplePole c r hr h
  · intro hr
    subst r
    refine ⟨fun _ => 0, fun z _ => ?_⟩
    rw [zero_mul]
    exact hasDerivAt_const _ _

end Atlas.C8
end

/-!
## 23. Calculus in charts

[Page 137](books/Manifolds.pdf#page=137)

### What does a coordinate change preserve?

A topological space specifies its open sets, closed under arbitrary unions and finite intersections and including both the empty set and the whole space. A chart assigns coordinates on an open subset. An atlas is a covering family of charts. On an overlap, go back through one chart and forward through the other. The resulting map between coordinate regions is a transition.

For a differentiable atlas these transitions are differentiable to the chosen order, in both directions. In a model with a boundary, derivatives are taken within the model range. A map between charted spaces is tested using coordinates at the input and at its image. This chapter uses that local test to control repeated measurements of a compact set.

-/

noncomputable section
open Set
namespace Atlas.C9

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {f : M → N} {ι : Type*}

/-!
### Unit 41. Calculus in overlapping charts

A chart on $`M` is a homeomorphism from an open neighborhood onto an open part of its model $`H`. A charted space chooses such a chart around every point. Models $`I` and $`J` place the chart coordinates in real normed spaces, possibly with corners. A $`C^1` map is continuous and has continuously differentiable coordinate expressions in the model ranges. In a $`C^1` atlas, the changes of coordinates are themselves $`C^1` on overlaps.

Lemma. From charts to continuity

Every map $`f\colon M\to N` of class $`C^1` relative to the chosen models $`I,J` is continuous.

Proof. Fix a point of the source. Being $`C^1` there requires continuity at that point together with a differentiability condition on the expression in charts. Take the continuity part at each point. To see the global conclusion directly, let $`V` be open in $`N`. Every point of $`f^{-1}(V)` has a neighborhood mapped into $`V`, so this preimage is open. This is continuity of $`f`.

Scope. The chart-based definition includes continuity, even at points on a model boundary.
-/

lemma continuousMap (hf : ContMDiff I J 1 f) : Continuous f :=
  hf.continuous

/-!
Theorem. Testing a map locally

Let $`(U_i)_{i\in A}` be open subsets whose union is $`M`. A map $`f\colon M\to N` is $`C^1` if and only if $`f` is $`C^1` on every $`U_i`.

Proof. Restriction preserves continuity and the derivative estimates, so the global condition gives every local one. Conversely, fix $`x\in M` and choose $`i` with $`x\in U_i`. Openness means that $`U_i` contains a full neighborhood of $`x` in $`M`. The chart test at $`x` therefore sees exactly the same nearby points whether we restrict to $`U_i` or use all of $`M`. The given regularity on this piece implies regularity at $`x`. Varying $`x` gives the global property. A boundary point is treated with its relative neighborhood in the model.

Scope. This tests one already defined map. Patching different maps also requires agreement on overlaps.
-/

theorem localCriterion (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = univ) :
    ContMDiff I J 1 f ↔ ∀ i, ContMDiffOn I J 1 f (U i) := by
  constructor
  · exact fun h _ => h.contMDiffOn
  · exact fun h => contMDiff_of_contMDiffOn_iUnion_of_isOpen h ho hc

/-!
Example. A stationary map

For a fixed point $`p` of the target, show that the map sending every source point to $`p` is $`C^1`.

Solution. The map is continuous since the inverse image of an open set is either the whole domain or empty. In local coordinates its value is always the coordinate of $`p`. All increments vanish, so the zero linear map gives a derivative with zero remainder. The derivative is constant and thus continuous. The same calculation works on any restricted model range.

Scope. The point $`p` can lie anywhere in the target.
-/

theorem stationary (p : N) : ContMDiff I J 1 (fun _ : M => p) :=
  contMDiff_const

/-!
Exercise. Repeated return maps

Let $`f\colon M\to N` and $`g\colon N\to M` be $`C^1`. Prove that the $`k`-fold iterate of $`g\circ f` is $`C^1` for every natural number $`k`.

Hint. Identify the zeroth iterate, then use composition with one additional return.

Solution. In the middle space choose the same chart to express the output of $`f` and the input of $`g`. Their coordinate expressions compose, so the chain rule gives a $`C^1` return map $`T=g\circ f`. Start with $`T^0` equal to the identity, whose coordinate expression is the identity on the model range. If $`T^k` is $`C^1`, then composing it with $`T` proves $`T^{k+1}` is $`C^1`. This completes induction.

Scope. Only finite iteration is involved. No convergence of the orbit is assumed.
-/

theorem roundTrip {g : N → M} (hf : ContMDiff I J 1 f)
    (hg : ContMDiff J I 1 g) (k : ℕ) :
    ContMDiff I I 1 ((g ∘ f)^[k]) :=
  (hg.comp hf).iterate k

/-!
A measurement procedure sends a state to a second space and a reconstruction returns it. The state space may have no single chart. Use the local information on the measurements to control the image of an entire compact family under repeated experiments.

Workshop. Compactness after repeated measurements

Suppose $`U_i` form an open cover of $`M`, $`f\colon M\to N` is $`C^1` on every $`U_i`, and $`g\colon N\to M` is $`C^1`. For compact $`S\subseteq M`, prove $`(g\circ f)^k(S)` compact for each $`k\geq0`.

Hint. Separate local regularity, iteration and the topological argument. The final step needs only continuity.

Solution. The local criterion upgrades the hypotheses on $`f` to global $`C^1` regularity. The previous exercise then applies to $`f` and $`g`. Denote the resulting $`k`-fold return by $`R`. By the lemma, $`R` is continuous. Given an open cover of $`R(S)`, take inverse images under $`R`. They are open and cover $`S`. Compactness selects finitely many of them still covering $`S`. Each point in $`R(S)` comes from some point of $`S`, so the corresponding original open sets cover $`R(S)`. This proves compactness for every fixed $`k`, including zero.

Scope. This gives compactness of each image separately, without a common compact bound over all $`k`.
-/

theorem localReturn {g : N → M} (U : ι → Set M)
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hf : ∀ i, ContMDiffOn I J 1 f (U i))
    (hg : ContMDiff J I 1 g) (k : ℕ) (s : Set M) (hs : IsCompact s) :
    IsCompact (((g ∘ f)^[k]) '' s) := by
  have h := (localCriterion U ho hc).mpr hf
  exact hs.image (continuousMap (roundTrip h hg k))

end Atlas.C9
end

/-!
## 24. A period on a quotient space

[Page 141](books/Manifolds.pdf#page=141)

### From local formulas to global information

The three studies apply the course in different ways. A period descends to a quotient because changing a coefficient by an exact one leaves its period unchanged. A variable metric supplies a rule for length at each point. A two-parameter map transports a circulation calculation onto a surface.

For the first study recall that the quotient $`V/B` identifies $`x` and $`y` when $`x-y\in B`. For the second, a symmetric bilinear form assigns an inner product if it is positive on every nonzero vector paired with itself. For the third, compare the two mixed derivatives before subtracting them. Each study has its own worked example and solved exercise.

-/

noncomputable section
open Metric Complex
open scoped Real
namespace Atlas.C10

def holo (c : ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {g | ∀ z, z ≠ c → DifferentiableAt ℂ g z}
  zero_mem' := fun _ _ => differentiableAt_const _
  add_mem' := fun hf hg z h => (hf z h).add (hg z h)
  smul_mem' := fun r _ hf z h => (hf z h).const_smul r

def exactForms (c : ℂ) : Submodule ℂ (holo c) where
  carrier := {g | ∃ G : ℂ → ℂ, ∀ z, z ≠ c → HasDerivAt G (g.val z) z}
  zero_mem' := ⟨fun _ => 0, fun z _ => hasDerivAt_const z 0⟩
  add_mem' := by
    rintro f g ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F + G, fun z h => (hF z h).add (hG z h)⟩
  smul_mem' := by
    rintro r f ⟨F, hF⟩
    exact ⟨fun z => r * F z, fun z h => (hF z h).const_mul r⟩

abbrev Classes (c : ℂ) := (holo c) ⧸ exactForms c

def pole (c : ℂ) : holo c :=
  ⟨fun z => (z-c)⁻¹, fun _ h =>
    (differentiableAt_id.sub_const c).inv (sub_ne_zero.mpr h)⟩

def poleClass (c : ℂ) : Classes c := (exactForms c).mkQ (pole c)

/-!
### Unit 42. A period on a quotient space

Fix $`U=\mathbb C\setminus\{c\}`. Write $`V` for the complex vector space of coefficients $`g` holomorphic on $`U`, meaning complex differentiable at every point there. The exact coefficients $`G'` in $`V` form a subspace $`B` by addition and scalar multiplication of primitives. In $`H=V/B`, two coefficients represent the same class if their difference belongs to $`B`. Changing a value only at $`c` leaves the class unchanged, since the difference has the zero function as a primitive on $`U`. We study this holomorphic quotient of one-forms. Real de Rham cohomology uses smooth real forms and the real exterior derivative.

Lemma. The period is well defined on classes

There exists a complex-linear $`L:H\to\mathbb C` with $$`L([g])=\oint_{|z-c|=1}g(z)\,dz` for every $`g\in V`. Integrate counterclockwise.

Proof. Each coefficient is continuous on the unit circle about $`c`, since complex differentiability implies continuity at every circle point. The integrals therefore exist and integration defines a linear functional $`T` on $`V`. If $`g` belongs to $`B`, it has a single-valued primitive on $`U`. The period lemma in Unit 40 gives $`T(g)=0`. Thus $`B` is contained in the kernel of $`T`. When $`[f]=[g]`, we have $`f-g\in B`, giving $`T(f)-T(g)=0`. Hence $`L([g])=T(g)` is independent of the representative and inherits linearity. The quotient lift in Lean implements this construction.

Scope. Vanishing on exact coefficients suffices. The converse is not assumed.
-/

lemma periodDescends (c : ℂ) :
    ∃ L : Classes c →ₗ[ℂ] ℂ, ∀ g : holo c,
      L ((exactForms c).mkQ g) = ∮ z in C(c, 1), g.val z := by
  have hi (g : holo c) : CircleIntegrable g.val c 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact fun z hz => (g.property z (ne_of_mem_sphere hz
      one_ne_zero)).continuousAt.continuousWithinAt
  let T : holo c →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∮ z in C(c, 1), g.val z
      map_add' := fun f g => circleIntegral.integral_add (hi f) (hi g)
      map_smul' := fun r f =>
        circleIntegral.integral_smul r f.val c 1 }
  have hk : exactForms c ≤ LinearMap.ker T := by
    rintro g ⟨G, hG⟩
    exact (C8.periodZero c zero_lt_one G g.val
      (fun z hz => (g.property z hz).continuousAt) hG).2
  exact ⟨(exactForms c).liftQ T hk, fun _ => rfl⟩

/-!
Theorem. A copy of the complex line

Put $`e=[1/(z-c)]\in H`. There exists a complex-linear $`P:H\to\mathbb C` equal to the period divided by $`2\pi i` on every representative, with $`P(re)=r` for every $`r\in\mathbb C`.

Proof. The coefficient $`1/(z-c)` is holomorphic on $`U` since its denominator never vanishes there. For the period functional $`L`, evaluate its class using $`z=c+e^{it}`. The integrand including $`dz` becomes $`i\,dt`. Integration from zero to $`2\pi` gives $`L(e)=2\pi i`. This number is nonzero. Multiply $`L` by its reciprocal to form the linear map $`P`. Then $`P(e)=1` and linearity gives $`P(re)=rP(e)=r`. In particular the linear map sending $`r` to $`re` has a left inverse, so it embeds a complex line in the quotient.

Scope. This proves a lower bound on dimension. Surjectivity of the embedding is a separate question.
-/

theorem periodSplits (c : ℂ) :
    ∃ P : Classes c →ₗ[ℂ] ℂ,
      (∀ g : holo c, P ((exactForms c).mkQ g) =
        (2 * π * I)⁻¹ * ∮ z in C(c, 1), g.val z) ∧
      ∀ r : ℂ, P (r • poleClass c) = r := by
  obtain ⟨L, hL⟩ := periodDescends c
  have hv : L (poleClass c) = 2 * π * I :=
    (hL (pole c)).trans
      (circleIntegral.integral_sub_center_inv c one_ne_zero)
  have hn : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let P := (2 * π * I)⁻¹ • L
  have hp : P (poleClass c) = 1 := by
    change (2 * π * I)⁻¹ * L (poleClass c) = 1
    rw [hv, inv_mul_cancel₀ hn]
  refine ⟨P, fun g => congrArg ((2 * π * I)⁻¹ * ·) (hL g), ?_⟩
  intro r
  rw [map_smul, hp, smul_eq_mul, mul_one]

/-!
Example. Distinguishing two singular coefficients

For any complex scalars $`r,s`, the classes of $`r/(z-c)` and $`s/(z-c)` agree exactly when $`r=s`.

Solution. Linearity of the quotient projection identifies the two classes with $`re` and $`se`. Suppose they coincide. Apply the same normalized period functional $`P` to both. The theorem evaluates the first image as $`r` and the second as $`s`. Equality of images forces $`r=s`. Conversely equal scalars give the same multiple of the same class. Taking $`r=1` and $`s=0` shows explicitly that this quotient has at least two elements.

Scope. The conclusion distinguishes the multiples of a particular class.
-/

theorem distinguish (c r s : ℂ) :
    r • poleClass c = s • poleClass c ↔ r = s := by
  obtain ⟨P, _, hP⟩ := periodSplits c
  constructor
  · intro h
    exact (hP r).symm.trans ((congrArg P h).trans (hP s))
  · rintro rfl
    rfl

/-!
Exercise. Removing the measured component

For any complex-linear $`P:H\to\mathbb C` with $`P(e)=1` and any $`x\in H`, prove that there is a unique $`a\in\mathbb C` for which $`x-ae\in\ker P`.

Hint. Apply $`P` to the proposed remainder and solve the resulting scalar equation.

Solution. The kernel condition means $`P(x-ae)=0`. Linearity reduces its left side to $`P(x)-aP(e)=P(x)-a`. This vanishes for $`a=P(x)`, proving existence. Conversely if $`b` works, the same computation gives $`P(x)-b=0`, so $`b=P(x)`. The decomposition $`x=P(x)e+(x-P(x)e)` separates a measured component from a remainder invisible to $`P`. For the normalized period above, this describes precisely what the single integral detects.

Scope. The splitting argument alone does not determine the size of the kernel.
-/

theorem uniqueRemainder (c : ℂ) (P : Classes c →ₗ[ℂ] ℂ)
    (hP : P (poleClass c) = 1) (x : Classes c) :
    ∃! a : ℂ, x - a • poleClass c ∈ LinearMap.ker P := by
  refine ⟨P x, ?_, ?_⟩
  · change x - P x • poleClass c ∈ LinearMap.ker P
    rw [LinearMap.mem_ker, map_sub, map_smul, hP, smul_eq_mul,
      mul_one, sub_self]
  · intro b hb
    rw [LinearMap.mem_ker, map_sub, map_smul, hP, smul_eq_mul,
      mul_one, sub_eq_zero] at hb
    exact hb.symm

end Atlas.C10
end

/-!
## 25. Measuring a curve with a varying metric

[Page 145](books/Manifolds.pdf#page=145)

-/

noncomputable section
open scoped ContDiff
namespace Atlas.C11

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def SmoothMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  (ContDiff ℝ ∞ fun q : E × E × E => g q.1 q.2.1 q.2.2) ∧
  (∀ x u v, g x u v = g x v u) ∧
  ∀ x v, v ≠ 0 → 0 < g x v v

def induced (g : F → F →L[ℝ] F →L[ℝ] ℝ) (f : E → F) (x : E) :=
  (g (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)

def plane (p : ℝ × ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  X.smulRight X + (1 + p.1^2) • Y.smulRight Y

def arc (t : ℝ) := (t, t^2)

/-!
### Unit 43. Measuring a curve with a varying metric

In finite-dimensional coordinates a Riemannian metric assigns each point $`p` a symmetric positive definite bilinear form $`g_p`, varying smoothly with $`p`. Here we test smoothness jointly in the point and both vectors. Positive definite means $`g_p(v,v)>0` for every nonzero vector $`v`. The speed of a curve $`\gamma` is $`\sqrt{g_{\gamma(t)}(\gamma'(t),\gamma'(t))}`, and its length over an increasing interval is the integral of this speed. This allows a fixed displacement to have different lengths at different locations.

Lemma. A metric that changes across the plane

At $`p=(x,y)` define $$`g_p(u,v)=u_1v_1+(1+x^2)u_2v_2.` Prove that $`g` is a smooth Riemannian metric on $`\mathbb R^2`.

Proof. Each product of coordinate functionals is continuous and linear in each vector separately. The two fixed bilinear forms are combined using the constant coefficient one and the polynomial coefficient $`1+x^2`. Both vary smoothly with the base point, so the resulting field is smooth. Interchanging $`u` and $`v` leaves each product unchanged, giving symmetry. For a nonzero vector $`v`, at least one of its coordinates is nonzero. The expression $`v_1^2+v_2^2+x^2v_2^2` therefore has at least one strictly positive term and no negative terms. This proves positive definiteness.

Scope. A vertical unit displacement has length $`\sqrt{1+x^2}` at the point, while a horizontal one has length one.
-/

lemma weightedPlane : SmoothMetric plane := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      q.2.1.1 * q.2.2.1 + (1 + q.1.1^2) * (q.2.1.2 * q.2.2.2))
    fun_prop
  · intro p u v
    change u.1*v.1 + (1+p.1^2)*(u.2*v.2) =
      v.1*u.1 + (1+p.1^2)*(v.2*u.2)
    ring
  · intro p v hv
    change 0 < v.1*v.1 + (1+p.1^2)*(v.2*v.2)
    have h : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! h
      exact hv (Prod.ext h.1 h.2)
    rcases h with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (p.1*v.2)]

/-!
Theorem. The induced metric of an immersion

For real normed spaces $`E,F`, let $`g` be a smooth field of positive definite symmetric continuous bilinear forms on $`F`. Suppose $`f:E\to F` is smooth with injective derivative everywhere. Then the same properties hold for $$`(f^*g)_x(u,v)=g_{f(x)}(Df_xu,Df_xv).`

Proof. At each $`x`, the linear map $`Df_x` acts on both slots. Bilinearity and continuity follow by composing continuous linear maps. Interchanging the slots gives symmetry because the target form is symmetric. If $`v\ne0`, injectivity gives $`Df_xv\ne Df_x0=0`, so positivity of $`g` proves positivity of the pullback. For smoothness, the map $`x\mapsto Df_x` is smooth. Evaluating a continuous linear map on a vector is continuous bilinear, hence smooth. Therefore $`(x,u,v)\mapsto(f(x),Df_xu,Df_xv)` is smooth. Compose this map with $`(p,w,z)\mapsto g_p(w,z)`, smooth by hypothesis. This gives joint smoothness of the pullback.

Scope. In infinite dimensions the conclusion makes no assertion about equivalence of the induced and original norms.
-/

theorem immersionMetric (g : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hg : SmoothMetric g) (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x)) :
    SmoothMetric (induced g f) := by
  refine ⟨?_, ?_, ?_⟩
  · have D : ContDiff ℝ ∞ (fderiv ℝ f) :=
      hf.fderiv_right (by simp)
    have P : ContDiff ℝ ∞ (fun q : E × E × E => q.1) :=
      contDiff_fst
    have H := D.comp P
    exact hg.1.comp ((hf.comp P).prodMk
      ((H.clm_apply (contDiff_fst.comp contDiff_snd)).prodMk
        (H.clm_apply (contDiff_snd.comp contDiff_snd))))
  · intro x u v
    exact hg.2.1 (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)
  · intro x v hv
    apply hg.2.2 (f x) (fderiv ℝ f x v)
    exact fun h => hv (hi x (h.trans (map_zero _).symm))

/-!
Example. Speed on a parabolic graph

For $`\gamma(t)=(t,t^2)` in the weighted plane of the lemma, compute the speed $`\sqrt{(\gamma^*g)_t(1,1)}` for every real $`t`.

Solution. Differentiate both components to get $`\gamma'(t)=(1,2t)`. This is $`D\gamma_t` applied to the parameter vector $`1`. Thus the pullback evaluates the metric on two copies of $`(1,2t)` at the point $`(t,t^2)`. The weight on vertical motion is $`1+t^2`. The squared speed is $`1+(1+t^2)(2t)^2=1+4t^2+4t^4=(1+2t^2)^2`. Since $`1+2t^2` is positive, taking the nonnegative square root gives precisely $`1+2t^2`.

Scope. The metric coefficient uses the horizontal position, even though it weights the vertical velocity.
-/

theorem parabolaSpeed (t : ℝ) :
    Real.sqrt (induced plane arc t 1 1) = 1 + 2*t^2 := by
  have hd : HasDerivAt arc (1, 2*t) t := by
    unfold arc
    convert (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).fun_pow 2)
      using 1
    norm_num
  rw [induced, ContinuousLinearMap.bilinearComp_apply,
    fderiv_apply_one_eq_deriv, hd.deriv]
  change Real.sqrt (1*1 + (1+t^2)*((2*t)*(2*t))) = _
  rw [show (1:ℝ)*1 + (1+t^2)*((2*t)*(2*t)) =
    (1+2*t^2)^2 by ring, Real.sqrt_sq (by positivity)]

/-!
Exercise. Length from the vertex

Determine the length of the parabolic arc $`\gamma(t)=(t,t^2)` from $`t=0` to $`t=1` in the metric of the lemma.

Hint. Integrate the speed obtained in the example. Take the square root before integration.

Solution. The speed is the continuous function $`1+2t^2`, hence integrable on $`[0,1]`. By additivity in the integrand, the length is the integral of one plus twice the integral of $`t^2`. The first contribution is the interval length, one. The second is $`2[t^3/3]_0^1=2/3`. Adding gives $`\frac53`. To see why the extra term appears, note that the path has increasing vertical velocity while the weight assigned to that motion also increases.

Scope. This is the length of the specified path. No minimizing property is asserted.
-/

theorem parabolaLength :
    (∫ t in (0:ℝ)..1, Real.sqrt (induced plane arc t 1 1))
      = 5 / 3 := by
  simp_rw [parabolaSpeed]
  have h : Continuous (fun t : ℝ => 2*t^2) :=
    continuous_const.mul (continuous_id.pow 2)
  rw [intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _)
    (h.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

end Atlas.C11
end

/-!
## 26. Stokes on a parametrized patch

[Page 148](books/Manifolds.pdf#page=148)

-/

noncomputable section
open Set MeasureTheory Atlas.C6 Atlas.C7
namespace Atlas.C12

abbrev Plane := ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Plane → E} {A : E → E →L[ℝ] ℝ}
def coeff (F : Plane → E) (A : E → E →L[ℝ] ℝ) (v z : Plane) :=
  A (F z) (fderiv ℝ F z v)
def density (F : Plane → E) (A : E → E →L[ℝ] ℝ) (z : Plane) :=
  rotation A (F z) (fderiv ℝ F z (1,0)) (fderiv ℝ F z (0,1))
def around (F : Plane → E) (A : E → E →L[ℝ] ℝ) :=
  rim (coeff F A (1,0)) (coeff F A (0,1))

/-!
### Unit 44. Stokes on a parametrized patch

Take a map $`F:\mathbb R^2\to E` into a real normed space and a one-form $`A` assigning a continuous linear functional to each point of $`E`. Set $`F_i(z)=DF(z)e_i`, $`P=A(F)F_1` and $`Q=A(F)F_2`. The pulled-back form is $`P\,dx+Q\,dy`. Write $`C_F(A)` for its four directed edge integrals as in Unit 38. The ordered pair $`(F_1,F_2)` fixes the order of evaluation of two-forms.

Lemma. How mixed derivatives cancel

If $`F` is $`C^2` and $`A` differentiable, then at every parameter point $`z`, $$`\partial_1Q-\partial_2P=(dA)_{F(z)}(F_1,F_2).`

Proof. Use the chain and product rules for evaluation of a varying linear functional on a varying vector. Differentiating $`Q` in direction $`e_1` gives $`DA(F)[F_1](F_2)+A(F)(D^2F[e_1,e_2])`. Differentiating $`P` in direction $`e_2` yields the same expression with the two indices exchanged. The second derivative of the $`C^2` map $`F` is symmetric, so the two terms containing it cancel in the difference. What remains is the alternating part $`DA(F)[F_1](F_2)-DA(F)[F_2](F_1)`. Unit 31 identifies this quantity with evaluation of the exterior derivative of $`A`.

Scope. This identity holds even where the tangent vectors become dependent.
-/

lemma pullbackCurl (hF : ContDiff ℝ 2 F) (hA : Differentiable ℝ A)
    (z : Plane) :
    fderiv ℝ (coeff F A (0,1)) z (1,0) -
    fderiv ℝ (coeff F A (1,0)) z (0,1) = density F A z := by
  have hd := ((hF.fderiv_right (m := 1) le_rfl).differentiable_one z)
  have hc := (hA (F z)).hasFDerivAt.comp z
    (hF.differentiable (by simp) z).hasFDerivAt
  have hp (v : Plane) := hc.clm_apply
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  unfold coeff density rotation
  simp only [Function.comp_def] at hp
  rw [(hp (0,1)).fderiv, (hp (1,0)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rw [hF.contDiffAt.isSymmSndFDerivAt (by simp) (1,0) (0,1)]
  ring

/-!
Theorem. From a surface integral to four edges

For $`F` of class $`C^2`, $`A` of class $`C^1`, and real endpoints $`a,b,c,d`, $$`\int_a^b\!\int_c^d (dA)_{F(x,y)}(F_1,F_2)\,dy\,dx=C_F(A).`

Proof. The coefficient $`P` is the evaluation of the $`C^1` family $`A\circ F` on the $`C^1` field $`F_1`. Evaluation is continuous bilinear, so $`P` is $`C^1`. The same argument applies to $`Q`. Their first partial derivatives are continuous, hence $`\partial_1Q-\partial_2P` is integrable on the compact rectangle bounded by the given endpoints. Green's formula from Unit 38 now equates its iterated integral to the four directed integrals of $`P\,dx+Q\,dy`. Replace the integrand by the expression in the lemma. The right side already uses precisely the coefficient of $`A` along each parametrized edge.

Scope. One parametrized rectangle is covered. Overlapping sheets retain their induced orientations and multiplicities.
-/

theorem stokesPatch (hF : ContDiff ℝ 2 F) (hA : ContDiff ℝ 1 A)
    (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, density F A (x,y)) =
      around F A a b c d := by
  have hc (v : Plane) : ContDiff ℝ 1 (coeff F A v) :=
    (hA.comp (hF.of_le (by decide))).clm_apply
      ((hF.fderiv_right le_rfl).clm_apply contDiff_const)
  have hi (v w : Plane) :
      Continuous (fun z => fderiv ℝ (coeff F A v) z w) :=
    ((hc v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := (hi (0,1) (1,0)).sub (hi (1,0) (0,1))
  have hg := green _ _ _ _ a b c d
    (fun z => ((hc (1,0)).differentiable_one z).hasFDerivAt)
    (fun z => ((hc (0,1)).differentiable_one z).hasFDerivAt)
    (h.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc))
  simp_rw [pullbackCurl hF hA.differentiable_one] at hg
  exact hg

/-!
Example. Projected area from the rim

For continuous linear functionals $`p,q` and a $`C^2` patch $`F`, take $`A(y)=p(y)q`. Then $$`C_F(A)=\int_a^b\!\int_c^d(p\wedge q)(F_1,F_2)\,dy\,dx.`

Solution. The map $`y\mapsto p(y)q` is continuous linear with values in the space of linear functionals. It is consequently $`C^1`, with derivative in direction $`u` equal to $`p(u)q`. Alternating its evaluations on $`u,v` gives $`p(u)q(v)-p(v)q(u)`, exactly $`(p\wedge q)(u,v)`. Insert this identity into the preceding theorem. The integrand is the signed Jacobian of the planar parametrization with coordinate functions $`p\circ F` and $`q\circ F`. The boundary description therefore measures signed projected area, including possible cancellation.

Scope. Signed area in two chosen linear coordinates may differ from surface area.
-/

theorem projectedArea (hF : ContDiff ℝ 2 F) (p q : E →L[ℝ] ℝ)
    (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, wedge p q
      (fderiv ℝ F (x,y) (1,0)) (fderiv ℝ F (x,y) (0,1))) =
      around F (p.smulRight q) a b c d := by
  have h := stokesPatch hF (A := p.smulRight q)
    (p.smulRight q).contDiff a b c d
  simp only [density, tiltedField] at h
  exact h

/-!
Exercise. A potential has zero boundary work

Suppose $`F` is $`C^2` and $`U:E\to\mathbb R` is $`C^2`. Prove $`C_F(DU)=0` for every choice of endpoints.

Hint. Apply the surface formula to the first derivative of the potential. Then alternate its Hessian.

Solution. The derivative $`DU` is a $`C^1` one-form, so it satisfies the surface theorem's regularity requirement. Its exterior derivative on two tangent vectors is the difference of the two evaluations of $`D^2U` with their arguments exchanged. Symmetry of the Hessian makes that difference zero at every point. Thus the inner interval integral has zero integrand and is zero for every outer parameter. Integrating zero again proves that the four directed edge contributions sum to zero.

Scope. The argument requires no injectivity of the parametrization.
-/

theorem gradientLoop (hF : ContDiff ℝ 2 F) {U : E → ℝ}
    (hU : ContDiff ℝ 2 U) (a b c d : ℝ) :
    around F (fderiv ℝ U) a b c d = 0 := by
  rw [← stokesPatch hF (hU.fderiv_right le_rfl)]
  simp [density, gradientRotation U hU.contDiffAt]

end Atlas.C12
end

/-!
[Verification and proof index](books/Manifolds.pdf#page=166)
-/
