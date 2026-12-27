module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathBooks.Physics

/-!
# Physics in Lean 4

[Open the book](books/Physics.pdf#page=1) · [Proof index](verification/Physics/)

Two light gates record the velocities of a cart. The clock fails between the gates.
Can we recover how far the cart moved? If we know the acceleration, Chapter 2 shows
how to make the clock disappear. If the acceleration is zero, the very same calculation
explains why the readings alone cannot determine displacement.

Reading routes. For a first pass follow the chapter numbers. The eight workshops
ask what can be recovered from observations. Chapters 45–48 revisit earlier models
using derivatives. Each chapter pairs a lemma and theorem with an example and
two exercises. Try the questions on paper before opening a hint or checking a proof.

## Working with physical models

Choose an axis, units and a system boundary. A positive velocity points along
the chosen axis. A negative one points against it. A negative acceleration can
increase speed if the velocity is already negative. A force on one part of a system
may disappear from its total force when the reaction acts on a second part inside
the boundary. The two carts of Chapter 5 illustrate this distinction.

A model begins with assumptions. For example, take a constant acceleration and
a signed velocity that changes linearly with time. The average velocity is the mean
of the endpoint readings. If acceleration varies, those same endpoint readings may
enclose a different area under the velocity graph. The equations supplied to Lean
record the model used for the deduction.

Notation. Real numbers describe ideal measurements, integers signed counts and
natural numbers counts starting at zero. Products in the prose often omit the
multiplication sign. In Lean, {lit}`a * b` multiplies two numbers and f x applies a function.
The notation ∀ means for every, ∃ means there exists, ∧ joins two requirements,
and ↔ asks for both directions. A name in parentheses before a colon can identify a
hypothesis. The final goal is what remains to be proved from those hypotheses.

## Four moves to use throughout

To eliminate a quantity, arrange two equations so that its terms cancel when you
add or subtract them. To solve a product equation by division, show the divisor
is nonzero first. For example, if at = 0 and t is positive, only a can be zero.
Without that sign information a zero time is also possible.

To prove an upper bound, subtract the quantity from its proposed ceiling and
look for a square. The same calculation often identifies equality. The identity
(a + b)² − 4ab = (a − b)² shows why equal shares appear in Chapters 21 and 33.

To prove existence, give a candidate and substitute it into every requirement.
To prove uniqueness, take two candidates and force them to agree. Chapter 38
separates the two tasks. To prove a claim at every natural step, establish it at
zero and show how the claim at one step implies the next. Chapter 42 uses this
method to count half-lives.

For calculus, write f′(t) for the limit of (f(t + h) − f(t))/h as nonzero h tends
to zero. A product differentiates to the sum of the two terms obtained by
differentiating one factor at a time. For a composition, multiply the derivative
of the outer function evaluated at the inner value by the inner derivative.
The final four chapters use these rules and the mean value theorem from calculus.
-/

/-!
## 1. What survives a change of units?

[Read chapter 1](books/Physics.pdf#page=7)

Reading note. A measurement is a number times a unit. The number of metres in one
kilometre is 1000, so a fixed distance has a smaller reading in kilometres. Time sits in
the denominator of speed. That reverses the effect of a change in its reading.

A bicycle computer counts wheel turns and clock ticks. Changing the calibration changes
both numbers that enter the reported speed. Write d and t for the numerical distance and
time in the first system. In the new system the same interval reads ad and bt. How can
two different speed readings describe one ride?

Model. v′ = (ad)/(bt) = (a/b)v

Scope. Physical conversion factors are positive. The algebra also works for signed
nonzero scales. A zero elapsed time cannot define a measured average speed, even when
software assigns a value to division by zero.
-/

namespace C01

/-!
Lemma 1.1. Rescaling a ratio

For real a, b, d and t, with b and t nonzero, the new ratio equals the old ratio times
a/b.

Proof. Clear the denominators by multiplying both sides by bt. This is reversible
because bt is nonzero. The remaining products differ only in the order of factors.
-/
theorem ratioScale (a b d t : ℝ) (hb : b ≠ 0)
    (ht : t ≠ 0) : a*d/(b*t) = a/b*(d/t) := by
  field_simp

/-!
Theorem 1.1. Recovering the physical speed

If the two scale factors and elapsed time are nonzero, converting the new speed back
with b/a recovers d/t exactly.

Proof. First factor out a/b using the lemma. Its reciprocal is b/a, so their product is
one. The order of the conversions cannot introduce a physical acceleration.
-/
theorem roundTrip (a b d t : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    b/a * (a*d/(b*t)) = d/t := by
  rw [ratioScale a b d t hb ht]
  field_simp

/-!
Example 1.1. A short timing gate

A rider crosses 150 m in 12 s. Express the average speed in km/h.

Solution. Divide 150 by 12 to obtain 12.5 m/s. Each metre becomes 1/1000 km and each
second becomes 1/3600 h. The numerical speed therefore grows by 3.6, giving 45 km/h.
-/
theorem timingGate :
    (1/1000 : ℝ)/(1/3600)*(150/12) = 45 := by
  norm_num

/-!
Exercise 1.1. The area trap

A square sensor has side s metres. Show that its area reading in square centimetres is
10,000 times the reading in square metres.

Hint. Draw one square metre as a grid. How many small squares fit along each side?

Solution. Both dimensions acquire a factor of 100. Squaring 100s thus squares the
conversion factor as well. A single factor of 100 would give the wrong area.
-/
theorem squareScale (s : ℝ) :
    (100*s)^2 = 10000*s^2 := by ring

/-!
Exercise 1.2. When two errors cancel

Suppose a positive common factor k distorts both the recorded distance and elapsed time.
Prove that the average speed reading is unchanged when t is positive.

Hint. Track the two scale factors separately before setting them equal.

Solution. The ratio lemma separates the common calibration error as k/k. Since k is
positive, this factor is exactly one. Such a speed check cannot reveal the shared error.
-/
theorem commonBias (k d t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    k*d/(k*t) = d/t := by
  rw [ratioScale k k d t hk.ne' ht.ne', div_self hk.ne', one_mul]

end C01

/-!
## 2. Eliminating the clock

[Read chapter 2](books/Physics.pdf#page=10)

Reading note. Choose a positive direction on the track. Displacement is final position
minus initial position. Velocity is signed, while speed is its magnitude. Constant
acceleration makes the velocity graph a straight line. The signed area under it is the
average of its endpoint heights times its width.

A cart crosses a light gate at velocity u and reaches another gate at v. The distance
sensor gives the signed displacement s, but the timer fails. Under constant acceleration
a, write v = u + at and 2s = (u + v)t. The second relation comes from the trapezoid
under the velocity graph. Can we eliminate t without dividing by a?

Model. v² − u² = 2as

Scope. A squared velocity loses directional information. If the cart reverses, a gate
can record the same speed on either pass. A separate sign observation selects the
branch.
-/

namespace C02

/-!
Lemma 2.1. A product of sums and changes

For any two signed velocities, the change in their squares equals the velocity change
times the sum.

Proof. Expand (v − u)(v + u). The cross terms vu and −uv cancel. This factorization
creates exactly the two expressions that the velocity and displacement laws control.
-/
theorem squareChange (u v : ℝ) :
    v^2 - u^2 = (v-u)*(v+u) := by ring

/-!
Theorem 2.1. Velocity without elapsed time

Whenever v = u + at and 2s = (u + v)t, one has v² − u² = 2as, including when a vanishes.

Proof. Replace v − u by at in the lemma. Regroup as a times (u + v)t and insert 2s. No
cancellation of elapsed time or acceleration occurs.
-/
theorem gateLaw (u v a t s : ℝ)
    (hv : v = u+a*t) (hs : 2*s = (u+v)*t) :
    v^2 - u^2 = 2*a*s := by
  rw [squareChange, show v-u = a*t by linarith]
  calc
    _ = a*((u+v)*t) := by ring
    _ = 2*a*s := by rw [← hs]; ring

/-!
Example 2.1. Braking on a level track

A cart slows from 8 m/s to 2 m/s with a = −3 m/s². Using the gate law, find its
displacement.

Solution. The change in squared velocity is 4 − 64 = −60 m²/s². Divide by twice the
acceleration, −6 m/s², to obtain 10 m. The displacement is forward even though the
acceleration points back.
-/
theorem brake (s : ℝ)
    (h : 2^2 - 8^2 = 2*(-3)*s) : s = 10 := by
  linarith

/-!
Exercise 2.1. A camera at the midpoint

Show that for a quadratic displacement law with initial velocity u, the displacement
over t equals t times the velocity at time t/2.

Hint. Write the velocity at an arbitrary time r as u + ar, then set r to half the
elapsed time.

Solution. At half time the velocity is u + a(t/2). Multiply it by t. The two terms are
ut and at²/2, just the displacement law measured from the initial position.
-/
theorem midpoint (u a t : ℝ) :
    u*t + a*t^2/2 = t*(u+a*(t/2)) := by ring

/-!
Exercise 2.2. The other branch

A ball returns to its launch height with squared velocity 25 m²/s². Its final motion is
downward. Take upward as positive and find v.

Hint. Sketch both intersections of the parabola y = v² with the horizontal line y = 25.

Solution. Factoring v² − 25 gives (v − 5)(v + 5) = 0. The positive root contradicts the
observation. Therefore the ball returns at −5 m/s.
-/
theorem returning (v : ℝ) (h : v^2 = 25) (hd : v < 0) :
    v = -5 := by
  have hp : (v-5)*(v+5) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h₁ | h₂ <;> linarith

end C02

/-!
## 3. The geometry of a force

[Read chapter 3](books/Physics.pdf#page=13)

Reading note. A planar vector is an ordered pair of components along perpendicular axes.
Its squared length is the sum of their squares. The dot product multiplies matching
components and adds. For constant force and displacement it gives work, measured in
joules. The determinant multiplies opposite components and subtracts.

A robot exerts a constant force (a,b) while its tool moves by (x,y). The dot product
ax + by measures the part of the push that can do work. The signed area ay − bx measures
misalignment. A single polynomial identity explains why turning the force sideways
cannot improve the work at fixed force and displacement magnitudes.

Model. (ax + by)² + (ay − bx)² = (a² + b²)(x² + y²)

Scope. The determinant vanishes for parallel and antiparallel vectors. The squared bound
treats both alike. Only the sign of the dot product distinguishes energy delivery from
energy removal.
-/

namespace C03

/-!
Lemma 3.1. The planar Lagrange identity

For real components, the square of the dot product plus the square of the determinant
equals the product of squared lengths.

Proof. Expand both squares. The mixed terms 2abxy and −2abxy cancel. Group the remaining
terms by x² and y² to recover the common factor a² + b².
-/
theorem dotArea (a b x y : ℝ) :
    (a*x+b*y)^2 + (a*y-b*x)^2 =
    (a^2+b^2)*(x^2+y^2) := by ring

/-!
Theorem 3.1. A sharp bound on work

For every pair of planar vectors, the squared work is at most the product of their
squared lengths.

Proof. Solve the identity for the squared work. The quantity subtracted from the product
is a square of a real number and hence nonnegative. This proves the planar
Cauchy–Schwarz inequality.
-/
theorem workBound (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  linarith [dotArea a b x y, sq_nonneg (a*y-b*x)]

/-!
Example 3.1. A guide that does no work

A guide exerts (3,4) N on a tool moving through (−8,6) m. Find the work and the signed
determinant.

Solution. The two contributions to work are −24 J and 24 J, so the net work is zero. The
determinant is 18 + 32 = 50 N m. The force is perpendicular to the displacement.
-/
theorem guide :
    (3 : ℝ)*(-8)+4*6 = 0 ∧ (3 : ℝ)*6-4*(-8) = 50 := by
  norm_num

/-!
Exercise 3.1. A quarter turn

Rotate (x,y) to (−y,x). Verify that the squared length stays fixed and that the old and
new vectors are orthogonal.

Hint. Compute the new squared length and the dot product as two separate quantities.

Solution. The sign disappears when squared, and permuting the two squared components
preserves their sum. In the dot product, −xy and yx cancel. Both statements also hold
for the zero vector.
-/
theorem quarterTurn (x y : ℝ) :
    (-y)^2+x^2 = x^2+y^2 ∧ x*(-y)+y*x = 0 := by
  constructor <;> ring

/-!
Exercise 3.2. The equality test

Prove that the work bound is attained exactly when ay − bx = 0. Include the case in
which either vector is zero.

Hint. Look for the discarded nonnegative term in the work bound. When can it be zero?

Solution. Subtract the squared dot product from the product of squared lengths. The
lemma identifies the difference as a square. A real square vanishes exactly when its
base vanishes. No normalization is needed.
-/
theorem tight (a b x y : ℝ) :
    (a*x+b*y)^2 = (a^2+b^2)*(x^2+y^2) ↔
    a*y-b*x = 0 := by
  rw [← dotArea]
  constructor
  · intro h
    exact sq_eq_zero_iff.mp (by linarith)
  · intro h
    rw [h]; ring

end C03

/-!
## 4. The longest level flight

[Read chapter 4](books/Physics.pdf#page=16)

Reading note. Ignore air resistance. A launch with horizontal and vertical components u
and w follows two copies of the motion in Chapter 2. Only the vertical component
accelerates. At fixed launch speed, u² + w² is fixed, so a bound on gR compares all
level flights at once.

Launch a ball with horizontal and vertical velocity components u and w, both positive.
Take uniform downward acceleration of magnitude g and ignore drag. At the launch height,
the positive flight time t obeys wt − gt²/2 = 0. Horizontal motion gives range R = ut.
Which split of a fixed squared speed u² + w² yields the longest flight distance?

Model. gR = 2uw ≤ u² + w²

Scope. The bound is specific to landing at launch height. For a lower landing surface
the time equation gains a constant term, and the optimum need not occur at equal
components.
-/

namespace C04

/-!
Lemma 4.1. Discarding the launch instant

If t is positive and wt − gt²/2 = 0, then gt = 2w.

Proof. Double the height equation and factor it as t(gt − 2w) = 0. The first factor
corresponds to the launch event. Positivity excludes it, leaving the equation for the
return.
-/
theorem returnTime (w g t : ℝ) (ht : 0 < t)
    (hy : w*t-g*t^2/2 = 0) : g*t = 2*w := by
  have h : t*(g*t-2*w) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht.ne')

/-!
Theorem 4.1. Bounding the range

If t > 0, wt − gt²/2 = 0 and R = ut, then gR ≤ u² + w².

Proof. Reorder the product g(ut) and insert gt = 2w. The difference between the squared
speed and the resulting 2uw is (u − w)², a nonnegative quantity.
-/
theorem longest (u w g t R : ℝ) (ht : 0 < t)
    (hy : w*t-g*t^2/2 = 0) (hx : R = u*t) :
    g*R ≤ u^2+w^2 := by
  rw [hx, mul_left_comm, returnTime w g t ht hy]
  nlinarith [sq_nonneg (u-w)]

/-!
Example 4.1. An oblique launch

Use u = 12 m/s, w = 5 m/s and g = 10 m/s². Check the return height and horizontal
position after 1 s.

Solution. Vertical motion gives 5 − 10/2 = 0 m, so the ball is back at its original
height. During that second the horizontal component remains 12 m/s. The range is 12 m.
-/
theorem flight :
    (5 : ℝ)*1-10*1^2/2 = 0 ∧ (12 : ℝ)*1 = 12 := by
  norm_num

/-!
Exercise 4.1. How much range is lost?

Assume gR = 2uw. Express the gap from the upper bound as one square and identify the
optimal split.

Hint. Which square has the cross term −2uw? Check when that square is zero.

Solution. Subtract 2uw from u² + w² and complete the square. The gap vanishes when u =
w. For positive components this is the 45° launch, with equal shares of the initial
kinetic energy.
-/
theorem shortfall (g R u w : ℝ) (hr : g*R = 2*u*w) :
    u^2 + w^2 - g*R = (u-w)^2 ∧
    (g*R = u^2+w^2 ↔ u = w) := by
  have h : u^2+w^2-g*R = (u-w)^2 := by rw [hr]; ring
  refine ⟨h, ?_⟩
  rw [eq_comm, ← sub_eq_zero, h, sq_eq_zero_iff, sub_eq_zero]

/-!
Exercise 4.2. Two trajectories, one target

Two flights under the same positive g obey gR = 2uw and gS = 2wu. Prove that their
horizontal ranges coincide.

Hint. Compare gR with gS before trying to recover either flight time.

Solution. Swapping the components leaves their product unchanged. Subtract the range
equations and factor out g. Positivity permits cancellation even when the two flight
times differ.
-/
theorem pairedRanges (g R S u w : ℝ) (hg : 0 < g)
    (hr : g*R = 2*u*w) (hs : g*S = 2*w*u) : R = S := by
  apply mul_left_cancel₀ hg.ne'
  rw [hr, hs]; ring

/-!
### Workshop 1 · Two launch settings

A launcher holds u² + w² fixed. Two settings (u,w) and (p,q) have equal level ranges, so
2uw = 2pq. Show that if both component sums are positive, the settings agree or exchange
their components.

Hint. Compare the squares of the two sums. Once the sums agree, look for a quadratic
with both components as roots.

Solution. The given equalities imply (u + w)² = (p + q)². Positivity selects equal sums.
Substituting w = p + q − u into uw = pq gives (u − p)(u − q) = 0. Either choice of u
fixes w by the sum. Swapping the components is therefore the only possible ambiguity.
-/
theorem settings (u w p q : ℝ)
    (hu : 0 < u+w) (hp : 0 < p+q)
    (hs : u^2+w^2 = p^2+q^2) (hr : 2*u*w = 2*p*q) :
    (u = p ∧ w = q) ∨ (u = q ∧ w = p) := by
  have a : ((u+w)-(p+q))*((u+w)+(p+q)) = 0 := by
    linarith
  have b : u+w = p+q := by
    rcases mul_eq_zero.mp a with h | h <;> linarith
  have d : (u-p)*(u-q) = 0 := by
    nlinarith [congrArg (u * ·) b]
  rcases mul_eq_zero.mp d with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end C04

/-!
## 5. What the coupling transmits

[Read chapter 5](books/Physics.pdf#page=20)

Reading note. An ideal coupling keeps two carts a fixed distance apart, so their
accelerations agree. It pulls backward on the front cart and forward on the rear. A
free-body diagram lists the forces on one chosen body. Drawing two diagrams makes the
opposite signs visible.

Two carts of masses m and n travel on a level frictionless track. A horizontal force F
pulls the front cart m. A taut massless link transmits tension T to the rear cart n.
Take forward as positive. Both carts share acceleration a. Drawing a separate force
diagram for each cart reveals which forces cancel when the system boundary expands.

Model. F − T = ma, T = na

Scope. The algebra works with signed forces. A string can pull but cannot push. A
predicted negative tension would invalidate the taut string model and call for a
different constraint.
-/

namespace C05

/-!
Lemma 5.1. Adding force balances

If F − T = ma and T = na, then F = (m + n)a.

Proof. Add the two equations. The link contributes −T to one cart and T to the other, so
its total contribution vanishes. The common acceleration factors out of ma + na.
-/
theorem wholeTrain (F T m n a : ℝ)
    (hf : F-T = m*a) (hr : T = n*a) :
    F = (m+n)*a := by linarith

/-!
Theorem 5.1. The rear mass sets the tension

For positive masses under the two balances, T = nF/(m + n).

Proof. The combined mass is positive. Multiply the desired equation by m + n. Replace T
by na and F by the total force just obtained. The two sides agree after reordering the
factors.
-/
theorem linkForce (F T m n a : ℝ)
    (hm : 0 < m) (hn : 0 < n)
    (hf : F-T = m*a) (hr : T = n*a) :
    T = n*F/(m+n) := by
  apply (eq_div_iff (add_pos hm hn).ne').mpr
  rw [hr, wholeTrain F T m n a hf hr]
  ring

/-!
Example 5.1. A pair of laboratory carts

A 15 N force pulls a 2 kg front cart attached to a 3 kg rear cart. Determine a and T
from the two force balances.

Solution. The total mass is 5 kg, so a = 15/5 = 3 m/s². The rear cart needs 3 × 3 = 9 N.
The front cart keeps a net 6 N, consistent with its smaller mass.
-/
theorem labPair (T a : ℝ)
    (h : 15-T = 2*a) (k : T = 3*a) :
    a = 3 ∧ T = 9 := by constructor <;> linarith

/-!
Exercise 5.1. An opposing load

A constant drag D acts only on the rear cart. Find the new combined force equation when
F − T = ma and T − D = na.

Hint. Circle the two appearances of the internal force. Which external terms have no
partner?

Solution. Add the equations as before. T still cancels, but D has no partner on the
front cart. The exterior force becomes F − D. The sign of this difference controls the
acceleration for positive masses.
-/
theorem loaded (F T D m n a : ℝ)
    (h : F-T = m*a) (k : T-D = n*a) :
    F-D = (m+n)*a := by linarith

/-!
Exercise 5.2. Identifying a hidden mass

The rear cart experiences tension T at nonzero acceleration a. Prove that two candidate
masses n and p consistent with T = na and T = pa must agree.

Hint. Subtract the two proposed force laws. Which factor can you cancel?

Solution. Both products equal T. Equating them and cancelling a identifies the rear mass
uniquely. When a vanishes and T is zero, every mass fits the same reading.
-/
theorem identifiable (n p T a : ℝ) (ha : a ≠ 0)
    (h : T = n*a) (k : T = p*a) : n = p := by
  exact mul_right_cancel₀ ha (h.symm.trans k)

end C05

/-!
## 6. The threshold of slipping

[Read chapter 6](books/Physics.pdf#page=23)

Reading note. Static friction adjusts to prevent sliding until it reaches its limit L.
The usual model takes L to be the nonnegative product of a coefficient and the normal
load. Either sign of friction is possible along the chosen axis. This turns the question
of rest into an existence problem.

A crate rests on a horizontal floor. Let F be the signed applied horizontal force and f
the signed static friction. Call the friction limit L, physically the product of the
static coefficient and the normal force. Static equilibrium asks for a force f in the
closed interval \[−L,L\] that balances F. When does such a force exist?

Model. F + f = 0, −L ≤ f ≤ L

Scope. The endpoint is part of the static model. Once motion starts, the kinetic law
supplies a different force. Exceeding the static threshold alone gives no numerical
value for kinetic friction.
-/

namespace C06

/-!
Lemma 6.1. The only candidate

Any balancing force f must equal −F.

Proof. Subtract F from both sides of the balance equation. No constitutive law is needed
for this step. It fixes a unique candidate, which can then be checked against the
material limit.
-/
theorem balance (F f : ℝ) (h : F+f = 0) :
    f = -F := by linarith

/-!
Theorem 6.1. Existence is an interval test

A balancing force within \[−L,L\] exists if and only if F itself lies in that interval.

Proof. For necessity, replace f by −F in the bounds and reverse each inequality when
changing signs. Conversely, select f = −F. The same sign reversal verifies its bounds,
and opposite forces sum to zero.
-/
theorem canRest (F L : ℝ) :
    (∃ f : ℝ, F+f = 0 ∧ -L ≤ f ∧ f ≤ L) ↔
    -L ≤ F ∧ F ≤ L := by
  constructor
  · rintro ⟨f,h,hl,hr⟩
    rw [balance F f h] at hl hr
    constructor <;> linarith
  · rintro ⟨hl,hr⟩
    exact ⟨-F, by ring, by linarith, by linarith⟩

/-!
Example 6.1. Right on the boundary

A 40 N normal load and a static coefficient of 0.3 give L = 12 N. Can the crate rest
under an applied force of −12 N?

Solution. Yes. The applied force equals the lower endpoint. Choosing f = 12 N uses the
full positive capacity of the contact. This is a valid equilibrium at the boundary.
-/
theorem boundary :
    ∃ f : ℝ, -12+f = 0 ∧ -(3/10*40) ≤ f ∧
      f ≤ 3/10*40 := by
  exact ⟨12, by norm_num, by norm_num, by norm_num⟩

/-!
Exercise 6.1. An impossible balance

Prove that a 13 N push cannot be balanced by any static friction force of magnitude at
most 12 N.

Hint. Balance fixes f before you test the two bounds. Check the lower bound carefully.

Solution. The interval test requires 13 ≤ 12. This is false, so there is no admissible
force. The conclusion excludes every candidate without guessing a value for f.
-/
theorem overload :
    ¬ ∃ f : ℝ, 13+f = 0 ∧ -12 ≤ f ∧ f ≤ 12 := by
  rw [canRest]; norm_num

/-!
Exercise 6.2. A higher normal load

Suppose the force can be balanced under limit L. Show that increasing the limit to M ≥ L
preserves this possibility.

Hint. Keep the same force. Compare the left endpoints of the two allowed intervals.

Solution. Reuse the old witness f. It continues to balance the applied force. Its upper
bound rises from L to M and the lower bound falls from −L to −M, so the new interval
contains it.
-/
theorem enlarge (F L M : ℝ) (h : L ≤ M)
    (ok : ∃ f : ℝ, F+f = 0 ∧ -L ≤ f ∧ f ≤ L) :
    ∃ f : ℝ, F+f = 0 ∧ -M ≤ f ∧ f ≤ M := by
  obtain ⟨f,hf,hl,hr⟩ := ok
  exact ⟨f,hf,by linarith,by linarith⟩

end C06

/-!
## 7. Work along a straight track

[Read chapter 7](books/Physics.pdf#page=26)

Reading note. Work measures energy transferred by a force along the displacement. A
newton times a metre is one joule. Kinetic energy K = mv²/2 depends on speed. Use the
acceleration law from Chapter 2 and the net force law from Chapter 5 to connect the two
descriptions.

For a particle of fixed mass m, write u and v for initial and final velocities along a
track. A constant net force F acts through a signed displacement s. Combine the two
physical inputs F = ma and v² − u² = 2as. The objective is to replace the kinematic
description with a statement about kinetic energy.

Model. Fs = mv²/2 − mu²/2

Scope. Work uses signed displacement in this one-dimensional constant-force model. A
force that changes sign along the track requires a finer account of its work over each
segment.
-/

namespace C07

/-!
Lemma 7.1. The mass factor

For all m, u and v, the difference between the two kinetic energies is m/2 times the
change in squared velocity.

Proof. Pull the common mass and the denominator 2 outside the subtraction. The remaining
difference involves precisely the squared speeds in the gate law of Chapter 2.
-/
theorem kineticGap (m u v : ℝ) :
    m*v^2/2 - m*u^2/2 = m/2*(v^2-u^2) := by ring

/-!
Theorem 7.1. The work–energy theorem

If the force and the change in squared velocity satisfy the stated laws, the work equals
the change in kinetic energy.

Proof. Use the lemma to combine the energies. Replace the difference of squares by 2as,
cancel the numerical factor 2 and identify ma as the net force F.
-/
theorem workEnergy (m u v a F s : ℝ)
    (hf : F = m*a) (hv : v^2-u^2 = 2*a*s) :
    F*s = m*v^2/2 - m*u^2/2 := by
  rw [kineticGap, hv, hf]
  ring

/-!
Example 7.1. A braking pad

A pad supplies the only horizontal force as a 4 kg slider slows from 6 m/s to 2 m/s.
Find the work on the slider.

Solution. The final kinetic energy is 8 J, while the initial energy is 72 J. Subtracting
in that order gives −64 J. Negative work measures the energy removed from the
translational motion.
-/
theorem padWork :
    (4 : ℝ)*2^2/2 - 4*6^2/2 = -64 := by norm_num

/-!
Exercise 7.1. Equal speeds, opposite directions

A particle reverses from u to −u at fixed mass. Determine its net change in kinetic
energy.

Hint. Write the final energy first, keeping the minus sign inside parentheses.

Solution. Both velocities have the same square, so the two kinetic energies cancel. A
large velocity change can coexist with zero net work. Momentum retains the sign that
kinetic energy loses.
-/
theorem reverseSpeed (m u : ℝ) :
    m*(-u)^2/2 - m*u^2/2 = 0 := by ring

/-!
Exercise 7.2. Two different pushes

Let the first and second pushes do work A and B. If each equals its own kinetic energy
change between K₀, K₁ and K₂, show that the total depends only on the endpoints.

Hint. Write the sum without simplifying either change. Which measured energy appears
twice?

Solution. Add the two work relations. The intermediate energy enters once positively and
once negatively, so it disappears. This telescoping argument also explains why
subdividing the track is useful.
-/
theorem stages (A B K₀ K₁ K₂ : ℝ)
    (h : A = K₁-K₀) (k : B = K₂-K₁) :
    A+B = K₂-K₀ := by linarith

end C07

/-!
## 8. How far can a spring move?

[Read chapter 8](books/Physics.pdf#page=29)

Reading note. Potential energy U records energy associated with configuration. For an
ideal spring of stiffness k, U = kx²/2 at displacement x from equilibrium. At an
endpoint A with zero speed the entire energy is potential. Multiplying energy
conservation by two gives the model below.

A mass slides on a frictionless rail attached to an ideal spring. Let x be displacement
from equilibrium, v its velocity, m its mass and k the stiffness. Suppose the mass was
released from rest at x = A. Conservation of energy gives a constraint on every later
state. We can locate the allowed region without solving the equation of motion.

Model. mv² + kx² = kA²

Scope. The allowed region gives no arrival times. A point satisfying the energy equation
is a candidate state. To follow the mass through that state in time requires a dynamical
law.
-/

namespace C08

/-!
Lemma 8.1. The kinetic term cannot be negative

For a nonnegative mass m and any real velocity v, the doubled kinetic energy mv² is
nonnegative.

Proof. Every real square is nonnegative. Multiplication by a nonnegative mass preserves
this inequality. Keeping the factor 2 out of the denominator makes the energy comparison
simpler.
-/
theorem motionTerm (m v : ℝ) (hm : 0 ≤ m) :
    0 ≤ m*v^2 := mul_nonneg hm (sq_nonneg v)

/-!
Theorem 8.1. Confinement by energy

If m ≥ 0, k > 0 and the stated energy equation holds, then x² ≤ A².

Proof. Remove the nonnegative kinetic term from the left. What remains is kx² ≤ kA².
Since the spring stiffness is strictly positive, cancel it without changing the order.
-/
theorem confined (m v k x A : ℝ) (hm : 0 ≤ m)
    (hk : 0 < k) (h : m*v^2+k*x^2 = k*A^2) :
    x^2 ≤ A^2 := by
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith [motionTerm m v hm]

/-!
Example 8.1. A speed reading away from centre

With m = 2 kg, k = 8 N/m and A = 5 m, an instrument records x = 3 m. Determine v².

Solution. Insert the displacement to give 2v² + 72 = 200. Thus 2v² = 128 and v² = 64
m²/s². Both directions of travel are possible at this position.
-/
theorem offCentre (v : ℝ)
    (h : 2*v^2+8*3^2 = 8*5^2) : v^2 = 64 := by
  linarith

/-!
Exercise 8.1. At the other endpoint

At x = −A, show from the energy equation that v must vanish for positive m.

Hint. At the left endpoint compare the two spring terms before dividing by anything.

Solution. The spring terms are equal because the sign disappears under squaring.
Subtract to obtain mv² = 0. A positive mass cannot be the zero factor, so v² = 0 and v =
0.
-/
theorem endpoint (m v k A : ℝ) (hm : 0 < m)
    (h : m*v^2+k*(-A)^2 = k*A^2) : v = 0 := by
  have z : m*v^2 = 0 := by linarith
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hm.ne')

/-!
Exercise 8.2. Shifting the zero

Prove that adding an arbitrary energy offset C to both sides of K + U = E preserves the
set of solutions.

Hint. Translate the equation back by the opposite offset to check the reverse
implication.

Solution. Addition of C is reversible by subtraction. Subtract it in the forward
direction and add it in the reverse direction. Thus the arbitrary choice of a potential
zero does not change admissible motions.
-/
theorem zeroLevel (K U E C : ℝ) :
    K+(U+C) = E+C ↔ K+U = E := by
  constructor <;> intro h <;> linarith

end C08

/-!
## 9. The cost of sticking together

[Read chapter 9](books/Physics.pdf#page=32)

Reading note. Momentum in one dimension is mass times signed velocity. In a short
collision with negligible external impulse the total stays fixed. Sticking imposes one
final velocity w. Let D be twice the loss of translational kinetic energy. This
convention removes every factor of one half.

Two carts with masses m and n and velocities u and v lock together on impact. Ignore
external impulse. Momentum conservation fixes the common velocity w through (m + n)w =
mu + nv. To see where the kinetic energy goes, compare twice the initial kinetic energy
with twice the final value. Call their difference D.

Model. D = mu² + nv² − (m + n)w²

Scope. The missing translational energy can appear in deformation, vibration and heat.
The calculation does not identify the individual shares. It determines their combined
energy in an isolated impact.
-/

namespace C09

/-!
Lemma 9.1. Separating relative motion

Multiplying mu² + nv² by the total mass and subtracting the squared momentum leaves mn(u
− v)².

Proof. Expand the product and the squared momentum. The terms m²u² and n²v² cancel.
Factor mn out of the remaining u² − 2uv + v² expression.
-/
theorem split (m n u v : ℝ) :
    (m+n)*(m*u^2+n*v^2) - (m*u+n*v)^2 =
    m*n*(u-v)^2 := by ring

/-!
Theorem 9.1. Exact energy loss

If momentum is conserved and D has the stated value, then (m + n)D = mn(u − v)².

Proof. Multiply D by the total mass. Its final kinetic term becomes the square of the
final momentum. Replace this by the squared initial momentum and use the lemma. For
positive masses the resulting loss cannot be negative.
-/
theorem impact (m n u v w D : ℝ)
    (hp : (m+n)*w = m*u+n*v)
    (hd : D = m*u^2+n*v^2-(m+n)*w^2) :
    (m+n)*D = m*n*(u-v)^2 := by
  rw [hd, ← split, ← hp]
  ring

/-!
Example 9.1. A catch on the track

A 2 kg cart at 6 m/s catches a stationary 1 kg cart. Find the common velocity and the
kinetic energy lost.

Solution. The common momentum is 12 kg m/s. Dividing by 3 kg gives w = 4 m/s. The energy
falls from 36 J to 24 J, so the loss is 12 J. Remember that D is twice this loss.
-/
theorem catchUp (w : ℝ) (h : (2+1)*w = 2*6+1*0) :
    w = 4 ∧ (2*6^2 - 3*w^2)/2 = 12 := by
  have hw : w = 4 := by linarith
  rw [hw]; norm_num

/-!
Exercise 9.1. A moving observer

Shift both initial velocities by the same frame velocity c. Prove that the
relative-motion term in the loss is invariant.

Hint. Apply the frame change to both velocities inside the same parentheses.

Solution. The observer subtracts c from each velocity. Their difference becomes u − c −
(v − c) = u − v. Multiplying its square by the two masses therefore produces the same
result.
-/
theorem boost (m n u v c : ℝ) :
    m*n*((u-c)-(v-c))^2 = m*n*(u-v)^2 := by ring

/-!
Exercise 9.2. When is the loss zero?

For positive masses satisfying the scaled loss formula, prove that D = 0 forces u = v.

Hint. Isolate the square of the relative velocity. What prevents its coefficient from
vanishing?

Solution. Insert D = 0 and reverse the equality. The product mn is positive, leaving (u
− v)² = 0. Taking the zero square back to its base proves the velocities coincide.
-/
theorem lossless (m n u v D : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : (m+n)*D = m*n*(u-v)^2) (z : D = 0) : u = v := by
  rw [z, mul_zero] at h
  have k := (mul_eq_zero.mp h.symm).resolve_left (mul_pos hm hn).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp k)

end C09

/-!
## 10. Which axis minimizes inertia?

[Read chapter 10](books/Physics.pdf#page=35)

Reading note. Rotational inertia about a chosen axis is the sum of each mass times its
squared perpendicular distance. Place the two masses on a line across parallel axes. A
centred origin makes the mass-weighted sum of signed positions, called the first moment,
zero.

Two beads of masses m and n sit at signed coordinates x and y along a thin rod of
negligible mass. Consider axes perpendicular to the rod, indexed by the coordinate a at
which they cross it. Take the centre of mass as the origin, so mx + ny = 0. What happens
to rotational inertia as the axis slides along the rod?

Model. I(a) = m(x − a)² + n(y − a)²

Scope. The centred coordinates are essential. In arbitrary coordinates there is a cross
term depending on the first moment mx + ny. Dropping that term would single out an
arbitrary origin.
-/

namespace C10

/-!
Lemma 10.1. The full translation formula

The translated inertia is the original inertia plus (m + n)a² minus twice a times the
first moment.

Proof. Expand each squared distance about zero. The constant terms give the old inertia,
both quadratic terms contain a², and the linear terms contribute −2a(mx + ny).
-/
theorem axisShift (m n x y a : ℝ) :
    m*(x-a)^2+n*(y-a)^2 =
    m*x^2+n*y^2+(m+n)*a^2-2*a*(m*x+n*y) := by ring

/-!
Theorem 10.1. The centre minimizes inertia

If the first moment vanishes and the total mass is positive, the inertia about the
origin is at most that about every translated axis.

Proof. Apply the shift formula. The first moment term is zero. Only (m + n)a² remains as
a correction, and its factors are nonnegative. It therefore cannot reduce the inertia.
-/
theorem bestAxis (m n x y a : ℝ)
    (hc : m*x+n*y = 0) (hm : 0 < m+n) :
    m*x^2+n*y^2 ≤ m*(x-a)^2+n*(y-a)^2 := by
  rw [axisShift, hc]
  linarith [mul_nonneg hm.le (sq_nonneg a)]

/-!
Example 10.1. Off centre by one metre

Place 2 kg at −1 m and 1 kg at 2 m. Check that the first moment vanishes and compute the
inertia about a = 1 m.

Solution. The first moment is −2 + 2 = 0 kg m. Relative to the new axis, the signed
distances are −2 m and 1 m. Their weighted squares add to 9 kg m².
-/
theorem beads :
    (2 : ℝ)*(-1)+1*2 = 0 ∧
    (2 : ℝ)*(-1-1)^2+1*(2-1)^2 = 9 := by norm_num

/-!
Exercise 10.1. Is the minimum unique?

For a positive total mass M, prove that equality I + Ma² = I forces the shift a to
vanish.

Hint. Cancel the common inertia. What does positivity tell you about the coefficient of
the square?

Solution. Subtract I and factor the result as M times a square. Since M cannot be zero,
the square must vanish. Hence the only minimizing axis in the parallel family passes
through the centre.
-/
theorem uniqueAxis (I M a : ℝ) (hm : 0 < M)
    (h : I+M*a^2 = I) : a = 0 := by
  have z : M*a^2 = 0 := by linarith
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hm.ne')

/-!
Exercise 10.2. An experiment with symmetric shifts

For arbitrary coordinates, subtract the inertia at −a from that at a. Which term
survives?

Hint. Before expanding, sort the powers of the shift into even and odd powers.

Solution. The constant and quadratic terms agree for opposite shifts. Subtracting
reverses the sign of the second linear contribution. The difference is −4a(mx + ny),
which makes asymmetry a test for centring.
-/
theorem difference (m n x y a : ℝ) :
    (m*(x-a)^2+n*(y-a)^2) - (m*(x+a)^2+n*(y+a)^2) =
    -4*a*(m*x+n*y) := by ring

end C10

/-!
## 11. Why a skater speeds up

[Read chapter 11](books/Physics.pdf#page=38)

Reading note. For rotation about a fixed axis the angular momentum is inertia times
angular velocity. If external torque about that axis vanishes, this product stays fixed.
Compare two rigid endpoint states with positive inertias. At nonzero momentum, a smaller
inertia requires a greater angular speed.

A skater pulls her arms inward, changing the rotational inertia from I to J. Neglect the
external torque about the spin axis. Before and after the movement, treat the body as
rotating rigidly about that axis, with signed angular velocities u and v. Angular
momentum is conserved. Does the rotational kinetic energy also stay fixed?

Model. Iu = Jv, K = Iu²/2

Scope. Pulling inward takes muscular work. The increase in rotational energy is
compatible with conservation of total energy. Compare the endpoint states, when the arms
have stopped moving radially.
-/

namespace C11

/-!
Lemma 11.1. Rewriting kinetic energy

For a fixed-axis state with angular momentum L = Iu, twice the rotational energy times I
equals L².

Proof. Insert Iu for L and square. One factor of I belongs with u² in the formula for
twice the rotational energy, leaving the other factor outside.
-/
theorem spinSquare (I u L : ℝ) (h : L = I*u) :
    2*I*(I*u^2/2) = L^2 := by rw [h]; ring

/-!
Theorem 11.1. Energy at fixed angular momentum

For K = Iu²/2 and H = Jv²/2, if Iu = L = Jv, then 2IJ(H − K) = (I − J)L².

Proof. Apply the lemma separately to each endpoint. Multiply the final relation by I and
the initial relation by J. Subtract the second from the first and factor the two sides.
-/
theorem spinChange (I J u v L K H : ℝ)
    (hi : L = I*u) (hf : L = J*v)
    (hk : K = I*u^2/2) (hh : H = J*v^2/2) :
    2*I*J*(H-K) = (I-J)*L^2 := by
  rw [hk, hh]
  have a := congrArg (I * ·) (spinSquare J v L hf)
  have b := congrArg (J * ·) (spinSquare I u L hi)
  linarith

/-!
Example 11.1. A faster finish

A skater starts at 2 rad/s with inertia 6 kg m² and finishes with inertia 3 kg m². Find
the final angular velocity and energy gain.

Solution. Angular momentum stays at 12 kg m²/s, so v = 12/3 = 4 rad/s. Final kinetic
energy is 24 J, compared with 12 J initially. The gain is 12 J.
-/
theorem finish (v : ℝ) (h : 6*2 = 3*v) :
    v = 4 ∧ 3*v^2/2 - 6*2^2/2 = 12 := by
  have hv : v = 4 := by linarith
  rw [hv]; norm_num

/-!
Exercise 11.1. Prove the sign of the change

Use the scaled energy equation to show H > K when 0 < J < I and L is nonzero.

Hint. Determine the signs of both factors on the right, then the sign of the coefficient
of the energy change.

Solution. The right side is strictly positive because I − J is positive and L² is
positive. The scale 2IJ is positive as well. Hence H − K must be positive.
-/
theorem gain (I J L K H : ℝ) (hj : 0 < J) (hi : J < I)
    (hl : L ≠ 0) (h : 2*I*J*(H-K) = (I-J)*L^2) :
    K < H := by
  have hp := mul_pos (sub_pos.mpr hi) (sq_pos_of_ne_zero hl)
  rw [← h] at hp
  have hI := hj.trans hi
  exact sub_pos.mp (pos_of_mul_pos_right hp
    (mul_pos (mul_pos (by norm_num) hI) hj).le)

/-!
Exercise 11.2. No initial spin

With J positive and initial momentum zero, can the final rigid rotation have nonzero
angular speed?

Hint. Use conservation first. Which of the two factors in the final momentum is known to
be nonzero?

Solution. The final product Jv must be zero. Since J is positive, cancellation gives v
= 0. Changing the inertia alone cannot create a net angular momentum about this axis.
-/
theorem noSpin (J v : ℝ) (hj : 0 < J) (h : J*v = 0) :
    v = 0 := (mul_eq_zero.mp h).resolve_left hj.ne'

/-!
### Workshop 2 · Faster in either direction

Suppose 0 < J < I and Iu = Jv with nonzero initial angular velocity. Prove v² > u²
without choosing a positive direction of rotation.

Hint. Square the angular momentum equation and compare the two squared inertias before
cancelling.

Solution. Since I > J > 0, the factor (I − J)(I + J) is positive. Multiplying by u²
preserves strict positivity. The result is I²u² − J²u². Replacing Iu by Jv gives J²(v² −
u²) > 0. The sign of u never enters the comparison.
-/
theorem faster (I J u v : ℝ) (hj : 0 < J) (hi : J < I)
    (hu : u ≠ 0) (h : I*u = J*v) : u^2 < v^2 := by
  have a : 0 < (I-J)*(I+J)*u^2 :=
    mul_pos (mul_pos (by linarith) (by linarith))
      (sq_pos_of_ne_zero hu)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg J)
  nlinarith [congrArg (fun z : ℝ => z^2) h]

end C11

/-!
## 12. Can two torque tests replace a scale?

[Read chapter 12](books/Physics.pdf#page=42)

Reading note. A vertical force produces a signed torque equal to force times horizontal
distance from the pivot. Take upward forces as positive and counterclockwise torques as
positive. Moving the pivot changes every lever arm by the same amount, revealing the sum
of the forces.

A horizontal beam of negligible weight carries a downward load W at x and upward
reactions A and B at 0 and L. Take counterclockwise torque as positive. A force gauge
reports the net vertical force, while a pivot test measures the total torque about a
chosen point p. Can torque readings alone establish equilibrium?

Model. τ(p) = −pA + (L − p)B − (x − p)W

Scope. Assume an initially stationary beam. The two pivots must be distinct. A beam with
just one unbalanced force through a pivot passes that pivot’s torque test regardless of
the force magnitude.
-/

namespace C12

/-!
Lemma 12.1. Moving the pivot

For any real A, B, W, L, x and p, the torque at p equals the torque at 0 minus p times
the net vertical force.

Proof. Expand each product involving p. The terms LB and −xW remain unchanged. The other
three terms contain p and combine into −p(A + B − W), exactly the claimed correction.
-/
theorem shift (A B W L x p : ℝ) :
    -p*A + (L-p)*B - (x-p)*W =
    L*B - x*W - p*(A+B-W) := by
  ring

/-!
Theorem 12.1. Two pivots determine balance

If the torques at 0 and p both vanish and p ≠ 0, the vertical forces balance, A + B = W.

Proof. Use the shift identity in the second torque equation. The first equation erases
its constant term. Thus p times the force residual is zero. Cancel the nonzero pivot
displacement and rearrange to obtain the force balance.
-/
theorem twoPivots (A B W L x p : ℝ) (hp : p ≠ 0)
    (h : L*B - x*W = 0)
    (k : -p*A + (L-p)*B - (x-p)*W = 0) :
    A + B = W := by
  rw [shift, h] at k
  have ht : p*(A+B-W) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hp)

/-!
Example 12.1. A load near the left end

A 6 m beam supports 900 N at 2 m. Find both reactions from the balances.

Solution. Taking moments at the left end gives 6B = 1800 N m, hence B = 300 N. The
supports together carry 900 N, leaving A = 600 N at the nearer support.
-/
theorem reactions (A B : ℝ) (h : A+B = 900)
    (k : 6*B = 2*900) : A = 600 ∧ B = 300 := by
  constructor <;> linarith

/-!
Exercise 12.1. An overhanging load

With the same 6 m spacing and 900 N load, move the load to 8 m on an extension. What
happens to A?

Hint. Balance torques about the left support first. Check whether the right reaction
exceeds the load.

Solution. The moment arm grows to 8 m, giving 6B = 7200 N m. Hence B = 1200 N and A =
−300 N. A support that can only push upward would lose contact.
-/
theorem overhang (A B : ℝ) (h : A+B = 900)
    (k : 6*B = 8*900) : A = -300 := by
  linarith

/-!
Exercise 12.2. Reconstruct the hidden load

In equilibrium, let W be nonzero. Express the load position x using the span L and the
two reactions.

Hint. Use force balance to express the unknown weight in terms of the two measured
reactions.

Solution. Use the torque equation xW = LB. Divide by W and replace W with the measured
sum A + B. This gives x = LB/(A + B), which depends only on the ratio of support forces
and the known span.
-/
theorem locate (A B W L x : ℝ) (h : A+B = W)
    (k : L*B = x*W) (hw : W ≠ 0) :
    x = L*B/(A+B) := by
  rw [h]
  exact (eq_div_iff hw).mpr k.symm

end C12

/-!
## 13. Why a higher orbit costs energy

[Read chapter 13](books/Physics.pdf#page=45)

Reading note. Write μ for the gravitational constant times the central mass. At radius
r > 0 a circular orbit requires v²/r = μ/r². Gravitational potential is measured from
infinity. Energy per unit mass at speed u is u²/2 − μ/r, so zero specific energy means
ru² = 2μ.

A satellite of mass m follows a circular orbit of radius r about a much heavier body.
Write μ = GM for the gravitational parameter. Equating centripetal acceleration to
gravitational acceleration gives rv² = μ. Choose zero potential energy at infinity. The
satellite slows in a higher circular orbit, so where does the added energy go?

Model. K = mv²/2, U = −μm/r, E = K + U

Scope. The balance between kinetic and potential energy below holds instantaneously for
circular motion. At different points of an elliptical orbit the speed varies and this
balance generally fails.
-/

namespace C13

/-!
Lemma 13.1. Eliminating the speed

If r ≠ 0 and rv² = μ, then kinetic energy equals μm/(2r).

Proof. Replace μ on the right by rv². Multiplying both sides by the common denominator
2r reduces the identity to mv²r = rv²m. The factors agree up to order, and the
denominator was nonzero.
-/
theorem circularK (r v μ m : ℝ) (hr : r ≠ 0)
    (h : r*v^2 = μ) : m*v^2/2 = μ*m/(2*r) := by
  rw [← h]
  field_simp

/-!
Theorem 13.1. Energy in a circular orbit

For r ≠ 0 and rv² = μ, the sum of kinetic and potential energy is −μm/(2r).

Proof. Substitute the kinetic energy just obtained. The potential energy is negative and
twice as large in magnitude. Putting both fractions over 2r leaves one negative copy of
μm in the numerator. For positive μ, m and r the resulting orbit has negative energy.
-/
theorem circularE (r v μ m : ℝ) (hr : r ≠ 0)
    (h : r*v^2 = μ) :
    m*v^2/2 - μ*m/r = -(μ*m)/(2*r) := by
  rw [circularK r v μ m hr h]
  ring

/-!
Example 13.1. A normalized orbit

In a consistent choice of units, let μ = 36, m = 2 and r = 4. For speed 3, find the
total energy.

Solution. The circular condition is satisfied since 4 × 3² = 36. The satellite has 9
energy units of motion and −18 units of potential energy. Their sum is −9 energy units.
-/
theorem orbitExample :
    (4:ℝ)*3^2 = 36 ∧ 2*3^2/2 - 36*2/4 = -9 := by
  norm_num

/-!
Exercise 13.1. Doubling the radius

For r ≠ 0, calculate the change in total energy between circular orbits of radii r and
2r.

Hint. Write the two energies over the common denominator 4r. Subtract the initial value
last.

Solution. Subtract the initial energy from the final energy. The final denominator is
4r, so the difference is (−1 + 2)μm/(4r) = μm/(4r). This positive gain for physical
parameters includes a decrease in kinetic energy.
-/
theorem orbitRaise (r μ m : ℝ) (hr : r ≠ 0) :
    -(μ*m)/(2*(2*r)) - -(μ*m)/(2*r) = μ*m/(4*r) := by
  field_simp
  ring

/-!
Exercise 13.2. Threshold for escape

At radius r, a satellite has circular speed v. If speed u at this radius gives zero
specific energy, relate u² to v².

Hint. Use the circular condition to remove μ from the zero-energy equation.

Solution. Multiplying the zero-energy equation by 2r gives ru² = 2μ. Replace μ by rv²
and cancel the nonzero r. Thus u² = 2v². For positive speeds the ratio is √2.
-/
theorem escape (r u v μ : ℝ) (hr : r ≠ 0)
    (h : r*v^2 = μ) (k : r*u^2 = 2*μ) :
    u^2 = 2*v^2 := by
  apply mul_left_cancel₀ hr
  nlinarith

end C13

/-!
## 14. A pressure gauge in a narrow pipe

[Read chapter 14](books/Physics.pdf#page=48)

Reading note. In steady incompressible flow the same volume crosses each section per
second. That volume rate is area times normal velocity. Along a horizontal streamline of
an ideal fluid, pressure plus kinetic energy per unit volume is constant. Both terms
have units of pascals.

Water flows steadily through a horizontal pipe. The area drops from A to A/2, the speed
changes from u to v and the static pressure from p to q. Model the liquid as
incompressible with density ρ and neglect viscosity. Conservation of volume fixes the
speed change. Bernoulli’s law then predicts the gauge reading downstream.

Model. Au = (A/2)v, p + ρu²/2 = q + ρv²/2

Scope. Bernoulli’s equation here compares two points on a streamline at equal height.
Viscous losses or a height difference require additional terms in the pressure balance.
-/

namespace C14

/-!
Lemma 14.1. Speed through the throat

If A ≠ 0 and the volume flow rates are equal, the speed v in the narrow section is 2u.

Proof. Double the continuity equation to obtain 2Au = Av. Factor the left as A(2u) and
cancel the common nonzero area. The speed must compensate for the halving of area.
-/
theorem throat (A u v : ℝ) (ha : A ≠ 0)
    (h : A*u = A/2*v) : v = 2*u := by
  apply mul_left_cancel₀ ha
  linarith

/-!
Theorem 14.1. The pressure drop

If A ≠ 0 and both model equations hold, then p − q = 3ρu²/2.

Proof. Replace v in Bernoulli’s equation by 2u. The outgoing kinetic energy per unit
volume is four times the incoming value. Bringing the kinetic terms together leaves
three copies of ρu²/2. Their sum equals the lost static pressure.
-/
theorem drop (A u v p q ρ : ℝ) (ha : A ≠ 0)
    (h : A*u = A/2*v)
    (b : p + ρ*u^2/2 = q + ρ*v^2/2) :
    p-q = 3*ρ*u^2/2 := by
  rw [throat A u v ha h] at b
  linarith

/-!
Example 14.1. The downstream reading

Water of density 1000 kg/m³ enters at 2 m/s and 150 kPa. Find q in pascals for the
half-area throat.

Solution. Convert 150 kPa to 150000 Pa. Substitution gives a drop of 3 × 1000 × 4/2 =
6000 Pa. Subtract the drop to get 144000 Pa at the throat.
-/
theorem gauge (q : ℝ)
    (h : 150000-q = 3*1000*2^2/2) : q = 144000 := by
  linarith

/-!
Exercise 14.1. Can a gauge detect flow reversal?

Show that the predicted pressure drop is unchanged when both velocities reverse. Assume
the same ideal pipe model.

Hint. Compare squared velocities for the original and the reversed experiment at the
same two locations.

Solution. Reversal sends the upstream speed variable u to −u when written as a signed
velocity along the pipe. Squaring erases the sign. Thus the pressure difference between
the wide and narrow sections cannot by itself determine the direction.
-/
theorem reversal (ρ u : ℝ) :
    3*ρ*(-u)^2/2 = 3*ρ*u^2/2 := by
  ring

/-!
Exercise 14.2. Infer the squared speed

Given the measured pressure difference and ρ ≠ 0, recover u² in the half-area model.

Hint. Isolate the squared speed before taking any square root. Does pressure determine a
sign?

Solution. Multiply the drop by 2 and divide by 3ρ, permissible for nonzero density. The
result is 2(p − q)/(3ρ). A negative value would be inconsistent with a real velocity in
this model.
-/
theorem flowMeter (ρ u p q : ℝ) (hρ : ρ ≠ 0)
    (h : p-q = 3*ρ*u^2/2) :
    u^2 = 2*(p-q)/(3*ρ) := by
  rw [h]
  field_simp

end C14

/-!
## 15. A rotation in oscillator coordinates

[Read chapter 15](books/Physics.pdf#page=51)

Reading note. For angular frequency ω > 0, define y = v/ω. It has the same units as
displacement x. The point (x,y) advances around a circle. The coefficients c and s
represent cosine and sine of the phase advance. Their squared sum is one, as in Chapter
3.

A mass m on an ideal spring has angular frequency ω and spring constant k = mω². Put
displacement x on the horizontal axis and scaled velocity y = v/ω on the vertical axis,
with ω positive. Over a time interval with phase advance θ, write c = cos θ and s = sin
θ. The harmonic motion formula rotates the point clockwise. What does that geometry
conserve?

Model. x′ = cx + sy, y′ = cy − sx, c² + s² = 1

Scope. Both coordinates have units of length. On an unscaled plot of velocity against
position, a nonzero energy level is generally drawn as an ellipse.
-/

namespace C15

/-!
Lemma 15.1. The squared radius

For all real c, s, x and y, the sum of the squares of the two transformed coordinates is
(c² + s²)(x² + y²).

Proof. Expand both squares. The mixed products 2csxy and −2csxy cancel. Collect the
coefficients of x² and y². Each is c² + s², giving the factorization even before
imposing the trigonometric identity.
-/
theorem radius (c s x y : ℝ) :
    (c*x+s*y)^2 + (c*y-s*x)^2 =
    (c^2+s^2)*(x^2+y^2) := by
  ring

/-!
Theorem 15.1. Energy is invariant

When c² + s² = 1 and k = mω², the spring energy plus the kinetic energy after the phase
advance equals its initial value.

Proof. Write each velocity as ω times the scaled coordinate. Replace k by mω², so both
squares have the common coefficient mω²/2. Apply the radius identity and use c² + s²
= 1. The energy therefore remains constant.
-/
theorem energy (c s x y k m ω : ℝ)
    (hu : c^2+s^2 = 1) (hk : k = m*ω^2) :
    k*(c*x+s*y)^2/2 + m*(ω*(c*y-s*x))^2/2 =
    k*x^2/2 + m*(ω*y)^2/2 := by
  have h := radius c s x y
  rw [hu, one_mul] at h
  rw [hk]
  linarith [congrArg (fun z => m*ω^2*z) h]

/-!
Example 15.1. A quarter turn

A mass starts 3 cm to the right of equilibrium at rest. Find x and v after a quarter
period for ω = 4 rad/s.

Solution. A quarter turn gives c = 0 and s = 1. The initial scaled velocity is zero. The
new displacement is zero and y′ = −3 cm, so v′ = 4y′ = −12 cm/s. The mass crosses
equilibrium moving left.
-/
theorem quarterTurn :
    (0:ℝ)*3 + 1*0 = 0 ∧ 4*(0*0-1*3 : ℝ) = -12 := by
  norm_num

/-!
Exercise 15.1. Read an amplitude from one state

At one instant x = 5 cm and v = 24 cm/s with ω = 2 rad/s. Verify that the squared
amplitude equals (13 cm)².

Hint. Convert the measured velocity to a length before using the Pythagorean theorem.

Solution. Divide 24 by 2 to obtain the scaled velocity 12 cm. The squared radius is 25 +
144 = 169 cm². This invariant equals the squared displacement at a turning point, where
velocity vanishes.
-/
theorem amplitude :
    (5:ℝ)^2 + (24/2)^2 = 13^2 := by
  norm_num

/-!
Exercise 15.2. Undo the phase advance

Given c² + s² = 1, recover the initial displacement from the transformed pair.

Hint. Multiply the two new coordinates by coefficients that cancel y when you subtract.

Solution. Multiply x′ by c and subtract s times y′. Substitution cancels both terms in y
and leaves (c² + s²)x = x. The inverse uses a phase advance of the opposite sign.
-/
theorem rewind (c s x y : ℝ) (h : c^2+s^2 = 1) :
    c*(c*x+s*y) - s*(c*y-s*x) = x := by
  calc
    _ = (c^2+s^2)*x := by ring
    _ = x := by rw [h, one_mul]

end C15

/-!
## 16. Tracking a pulse on a grid

[Read chapter 16](books/Physics.pdf#page=54)

Reading note. In grid units, one tick moves a right-going profile one cell to the right.
Consequently its value at a cell comes from the previous cell on the left. A left-going
profile has the opposite shift. The sum of both displacements describes superposition.

Imagine measuring a string at equally spaced marks and equal time intervals. Choose the
units so each pulse travels one mark per tick. The profiles F and G travel in opposite
directions, and their displacements add. On this grid a second difference means the sum
of adjacent readings minus twice the central reading. Compare time and space
differences.

Model. Y(x,t) = F(x − t) + G(x + t)

Scope. The identity below is exact for translated profiles at this matched grid spacing.
It requires no smoothness. Deriving the continuous wave equation by differentiation
would require additional regularity.
-/

namespace C16

/-!
Lemma 16.1. A right-moving pulse

For any real profile F and real x and t, the next reading F(x − (t + 1)) equals the
current reading one unit to the left.

Proof. Expand the argument to obtain x − t − 1. Regroup as (x − 1) − t. The two inputs
are equal, so applying the same function yields identical readings.
-/
theorem rightStep (F : ℝ → ℝ) (x t : ℝ) :
    F (x-(t+1)) = F ((x-1)-t) := by
  congr 1
  ring

/-!
Theorem 16.1. A discrete wave equation

Suppose Y(x,t) = F(x − t) + G(x + t) everywhere. Then the sums of the two temporal
neighbors and the two spatial neighbors agree at every point.

Proof. Expand all four readings. A time step forward samples F from the left and G from
the right. A backward step exchanges their roles. The two sums thus contain identical
terms. Removing twice the center gives the second-difference equality.
-/
theorem grid (F G : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
    (h : ∀ a b, Y a b = F (a-b) + G (a+b)) (x t : ℝ) :
    Y x (t+1) + Y x (t-1) = Y (x+1) t + Y (x-1) t := by
  simp only [h, rightStep]
  rw [show x-(t-1) = x+1-t by ring,
      show x+(t+1) = x+1+t by ring,
      show x+(t-1) = x-1+t by ring]
  ring

/-!
Example 16.1. Predict the next reading

At one time the two neighbors read 7 mm and −2 mm. The previous central reading was 3
mm. Find the next central reading.

Solution. The spatial neighbors sum to 5 mm. The two time neighbors must have that same
sum. Subtract the previous 3 mm to obtain a predicted displacement of 2 mm.
-/
theorem prediction (y : ℝ) (h : y + 3 = 7 + (-2)) :
    y = 2 := by
  linarith

/-!
Exercise 16.1. Check a proposed signal

Does Y(x,t) = xt² pass the neighbor test at x = 1 and t = 0?

Hint. Compare the two readings in time with the two readings in space. One unequal pair
of sums suffices.

Solution. The time neighbors each give 1, since both 1 and −1 square to 1. Both space
neighbors have t = 0 and vanish. The sums differ, excluding a decomposition into waves
of these two speeds.
-/
theorem mismatch :
    (1:ℝ)*1^2 + 1*(-1)^2 ≠ 2*0^2 + 0*0^2 := by
  norm_num

/-!
Exercise 16.2. A standing node

Suppose G(z) = −F(−z) for every z. Show that x = 0 is a permanent node.

Hint. At the origin the two arguments are opposites. Apply the relation to the second
profile.

Solution. Set x to zero in the profile sum. The two arguments become −t and t. The
relation between the profiles turns the second reading into the negative of the first,
so their sum vanishes at every time.
-/
theorem node (F G : ℝ → ℝ) (h : ∀ z, G z = -F (-z))
    (t : ℝ) : F (0-t) + G (0+t) = 0 := by
  simp [h]

end C16

/-!
## 17. Finding speed from a passing tone

[Read chapter 17](books/Physics.pdf#page=57)

Reading note. A sound source moving toward a stationary detector shortens the spacing of
successive crests. During one source period 1/f, the first crest travels c/f while the
source travels u/f. On recession the spacing grows instead. Assume 0 ≤ u < c in a still
medium.

A source emits a steady frequency f while moving through still air at speed u less than
the sound speed c. A stationary microphone measures frequency a on direct approach and b
on direct recession. The Doppler equations express how many compressed or stretched
wavefronts arrive each second. Can a listener find u without knowing the source pitch?

Model. a(c − u) = fc, b(c + u) = fc

Scope. Use readings on the line of motion. At an oblique angle the change in source
distance depends on a velocity component, so the two formulas need adjustment.
-/

namespace C17

/-!
Lemma 17.1. Canceling the source pitch

For any real readings satisfying the two Doppler equations, c(a − b) = u(a + b).

Proof. Subtract the recession equation from the approach equation. Their right sides
cancel. Expanding leaves ac − au − bc − bu = 0. Group the terms containing c on one side
and those containing u on the other.
-/
theorem eliminate (a b c u f : ℝ)
    (ha : a*(c-u) = f*c) (hb : b*(c+u) = f*c) :
    c*(a-b) = u*(a+b) := by
  linarith

/-!
Theorem 17.1. The inverse Doppler formula

If the two frequencies sum to a nonzero value, the source speed is c(a − b)/(a + b).

Proof. Apply the cancellation identity. Divide by the sum of the measured frequencies,
which is positive in the physical model. The ratio has no units, so multiplying it by c
yields a speed. The unknown emitted frequency has disappeared.
-/
theorem inferSpeed (a b c u f : ℝ) (hn : a+b ≠ 0)
    (ha : a*(c-u) = f*c) (hb : b*(c+u) = f*c) :
    u = c*(a-b)/(a+b) := by
  exact (eq_div_iff hn).mpr (eliminate a b c u f ha hb).symm

/-!
Example 17.1. A passing tone

A microphone measures 550 Hz and 450 Hz before and after passage. Take c = 340 m/s. Find
the vehicle speed.

Solution. The observed difference is 100 Hz and the sum is 1000 Hz. The vehicle moves at
one tenth of the sound speed, or 34 m/s. This uses the two readings symmetrically.
-/
theorem roadside :
    (340:ℝ)*(550-450)/(550+450) = 34 := by
  norm_num

/-!
Exercise 17.1. A calibration error

Show that multiplying both readings by a common nonzero factor k leaves the inferred
speed unchanged, assuming a + b ≠ 0.

Hint. The speed formula contains a difference divided by a sum. Factor each one
separately.

Solution. Factor k out of both the difference and the sum. The two factors cancel. This
explains why a common clock calibration error does not affect the ratio, provided c
comes from an independent measurement.
-/
theorem calibration (a b c k : ℝ)
    (hk : k ≠ 0) (hn : a+b ≠ 0) :
    c*(k*a-k*b)/(k*a+k*b) = c*(a-b)/(a+b) := by
  rw [← mul_sub, ← mul_add]
  field_simp

/-!
Exercise 17.2. Recover the emitted tone

Show that f is the harmonic mean 2ab/(a + b) when the model holds, c ≠ 0 and a + b ≠ 0.

Hint. Weight each equation by the other measured frequency so the two coefficients of u
match.

Solution. Multiply the approach equation by b and the recession equation by a. Add to
cancel the terms in u, leaving 2abc = fc(a + b). Cancel c and then divide by the
frequency sum.
-/
theorem tone (a b c u f : ℝ) (hc : c ≠ 0)
    (hn : a+b ≠ 0) (ha : a*(c-u) = f*c)
    (hb : b*(c+u) = f*c) : f = 2*a*b/(a+b) := by
  apply (eq_div_iff hn).mpr
  apply mul_left_cancel₀ hc
  linarith [congrArg (b * ·) ha, congrArg (a * ·) hb]

/-!
### Workshop 3 · Drift in just one reading

A constant error e changes the approaching frequency from a to a + e. What is the signed
change in inferred speed if a + b and a + b + e are nonzero? Prove that the change is 2bce
divided by their product.

Hint. Form the difference of the two inferred speeds before cancelling anything. Only
the approaching reading changes.

Solution. Put the two fractions over the common denominator (a + b + e)(a + b). The
numerator becomes c times the difference of (a − b + e)(a + b) and (a − b)(a + b + e).
Their terms independent of e cancel. The remainder is ce times the difference of a + b
and a − b, giving 2bce.
-/
theorem bias (a b c e : ℝ) (h : a+b ≠ 0)
    (k : a+b+e ≠ 0) :
    c*(a-b+e)/(a+b+e) - c*(a-b)/(a+b) =
    2*b*c*e/((a+b+e)*(a+b)) := by
  field_simp
  ring

end C17

/-!
## 18. Heat exchange as a weighted mean

[Read chapter 18](books/Physics.pdf#page=61)

Reading note. A heat capacity is the energy needed per unit temperature rise. Treat it
as constant over the interval. With no heat escaping and no phase change, gains and
losses of thermal energy cancel. Positive capacities weight the final temperature toward
the larger body’s initial temperature.

Two bodies with constant positive heat capacities A and B start at temperatures x and y.
Place them in thermal contact inside an insulated enclosure. With negligible work, no
phase change and no energy absorbed by the container, their changes in thermal energy
sum to zero. The final common temperature z encodes their relative heat capacities.

Model. A(z − x) + B(z − y) = 0

Scope. Only temperature differences occur in the balance. Differences have the same
numerical value on Kelvin and Celsius scales, so one consistent choice works throughout
the calculation.
-/

namespace C18

/-!
Lemma 18.1. Separate known and unknown terms

For all real inputs, the heat residual equals (A + B)z − (Ax + By).

Proof. Distribute each heat capacity over its temperature change. Both final-temperature
terms contain z. Collect their coefficients into A + B and put the two
initial-temperature terms inside a common pair of parentheses with a minus sign.
-/
theorem residual (A B x y z : ℝ) :
    A*(z-x)+B*(z-y) = (A+B)*z-(A*x+B*y) := by
  ring

/-!
Theorem 18.1. Equilibrium temperature

If the heat balance holds and A + B ≠ 0, the common temperature equals (Ax + By)/(A +
B).

Proof. Rewrite the residual using the lemma. Setting it to zero gives (A + B)z = Ax +
By. The sum of capacities is nonzero, so division gives the weighted mean. Each body
influences the result in proportion to its heat capacity.
-/
theorem mixed (A B x y z : ℝ) (hn : A+B ≠ 0)
    (h : A*(z-x)+B*(z-y) = 0) : z = (A*x+B*y)/(A+B) := by
  rw [residual] at h
  apply (eq_div_iff hn).mpr
  linarith

/-!
Example 18.1. Unequal samples

Two samples have capacities 300 and 100 J/K at 20 and 80 °C respectively. Find the final
temperature.

Solution. The weighted numerator is 300 × 20 + 100 × 80 = 14000. Divide by the combined
capacity of 400 J/K to get 35 °C. The colder body has three times the capacity and its
temperature changes less.
-/
theorem samples :
    ((300:ℝ)*20 + 100*80)/(300+100) = 35 := by
  norm_num

/-!
Exercise 18.1. Infer an unknown capacity

A body at 70 °C is combined with a 200 J/K body at 10 °C. They settle at 30 °C. Find the
first body’s capacity A.

Hint. Find the cold body’s energy gain and compare it with the hot body’s temperature
drop.

Solution. The colder body gains 200 × 20 = 4000 J. The hotter body cools by 40 K.
Equating the energy lost to 4000 J gives A = 100 J/K.
-/
theorem capacity (A : ℝ)
    (h : A*(30-70)+200*(30-10) = 0) : A = 100 := by
  linarith

/-!
Exercise 18.2. No overshoot

Assuming positive capacities, x ≤ y and zero heat residual, prove x ≤ z ≤ y.

Hint. If the final temperature lay beyond both starting values, could the heat terms
have opposite signs?

Solution. If z were below x, both temperature changes would be strictly negative and
their positively weighted sum would be negative. If z were above y, both terms would be
positive. Each alternative contradicts the balance.
-/
theorem bounds (A B x y z : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hxy : x ≤ y) (h : A*(z-x)+B*(z-y) = 0) :
    x ≤ z ∧ z ≤ y := by
  constructor
  · by_contra! hz
    nlinarith [mul_neg_of_pos_of_neg ha (sub_neg.mpr hz),
      mul_neg_of_pos_of_neg hb (sub_neg.mpr (hz.trans_le hxy))]
  · by_contra! hz
    nlinarith [mul_pos hb (sub_pos.mpr hz),
      mul_pos ha (sub_pos.mpr (hxy.trans_lt hz))]

end C18

/-!
## 19. Which molecular speed matters?

[Read chapter 19](books/Physics.pdf#page=64)

Reading note. The mean of a quantity is its sum over the molecules divided by their
number. Let X, Y and Z be the means of the squared velocity components. Isotropy means
no direction is preferred and makes these three averages equal. The wall model supplies
the pressure relation.

A gas of N identical molecules of mass m occupies volume V. Write X, Y and Z for the
means of the squared velocity components, and S for the mean squared speed. The
collision model gives pV = NmX from impacts on a wall normal to the x-axis. Isotropy
implies all three component averages coincide.

Model. S = X + Y + Z, X = Y = Z, pV = NmX

Scope. A gas can have zero mean velocity and still exert pressure. Molecules traveling
in opposite directions contribute equally to the mean squared component because squaring
removes the sign.
-/

namespace C19

/-!
Lemma 19.1. Reducing three components to one

If the three mean squared components agree and sum to S, then S = 3X.

Proof. Replace Y by X and Z by Y in the sum of components. This gives three identical
contributions. The factor three comes from the number of spatial directions, without
assuming that each individual molecule travels equally in every direction.
-/
theorem isotropic (X Y Z S : ℝ) (h : S = X+Y+Z)
    (h₁ : X = Y) (h₂ : Y = Z) : S = 3*X := by
  linarith

/-!
Theorem 19.1. Translational energy from pressure

For an isotropic gas obeying the wall collision model, the total translational kinetic
energy NmS/2 is 3pV/2.

Proof. Replace S with 3X. The product NmX is precisely pV by the assumed pressure
relation. Substituting it leaves 3pV/2. Internal rotation and vibration are absent from
this calculation.
-/
theorem translation (N m X Y Z S p V : ℝ)
    (h : S = X+Y+Z) (h₁ : X = Y) (h₂ : Y = Z)
    (hp : p*V = N*m*X) : N*m*S/2 = 3*p*V/2 := by
  rw [isotropic X Y Z S h h₁ h₂]
  linarith

/-!
Example 19.1. A small chamber

A gas has pressure 100000 Pa in a chamber of volume 0.020 m³. What energy is associated
with translation?

Solution. The pressure-volume product is 100000 × 0.020 = 2000 J because a pascal times
a cubic meter is a joule. Multiply by 3/2 to obtain 3000 J of translational energy.
-/
theorem chamber : 3*(100000:ℝ)*(20/1000)/2 = 3000 := by
  norm_num

/-!
Exercise 19.1. Two counterpropagating beams

Equal groups of molecules have velocities +300 and −300 m/s along x. Compare the mean
component with its mean square.

Hint. Average the signed components first. Then start again and square each observation
before averaging.

Solution. The arithmetic mean of the signed velocities is zero. Squaring before
averaging instead gives 90000 m²/s². This example separates the two statistics even
though the beam distribution itself is anisotropic.
-/
theorem beams : ((300:ℝ)+(-300))/2 = 0 ∧
    ((300:ℝ)^2+(-300)^2)/2 = 90000 := by
  norm_num

/-!
Exercise 19.2. Molecules of unequal mass

Two species have equal mean translational energy. Their masses are m and 4m, with m ≠ 0.
Relate the first mean squared speed S to the second T.

Hint. Write the two mean energies including their mass factors. Decide which factor is
common.

Solution. Write energy equality as mS/2 = 4mT/2. Multiply by two and cancel m to obtain
S = 4T. Thus a heavier molecule can carry the same mean energy at a smaller
root-mean-square speed.
-/
theorem masses (m S T : ℝ) (hm : m ≠ 0)
    (h : m*S/2 = 4*m*T/2) : S = 4*T := by
  apply mul_left_cancel₀ hm
  linarith

end C19

/-!
## 20. The cost of rejected heat

[Read chapter 20](books/Physics.pdf#page=67)

Reading note. An engine returns to its initial state each cycle. It absorbs heat Q from
a hot reservoir at H kelvin and rejects R to a cold one at C kelvin. The reservoirs’
entropy changes are the signed heats they receive divided by their absolute
temperatures. Take H > C > 0.

A cyclic engine absorbs Q joules from a hot reservoir at H kelvin, rejects R joules to a
cooler one at C kelvin and delivers work W. Let H > C > 0 and Q > 0. The working
substance returns to its initial state, so the two reservoirs account for the entire
entropy change. What limit follows for the efficiency?

Model. W = Q − R, ΔS = R/C − Q/H ≥ 0

Scope. Use absolute temperatures in the entropy ratios. The proof assumes just two heat
reservoirs. A third heat stream would add another contribution to the entropy change.
-/

namespace C20

/-!
Lemma 20.1. The minimum rejected heat

If H and C are positive and the reservoir entropy change is nonnegative, then CQ ≤ HR.

Proof. The entropy inequality gives Q/H ≤ R/C. Cross-multiplication by both positive
temperatures preserves the direction. Rearrange the resulting products to obtain the
bound. A positive intake therefore requires some heat rejection.
-/
theorem rejection (H C Q R : ℝ) (hh : 0 < H)
    (hc : 0 < C) (hs : 0 ≤ R/C-Q/H) : C*Q ≤ H*R := by
  have h := (div_le_div_iff₀ hh hc).mp (sub_nonneg.mp hs)
  linarith

/-!
Theorem 20.1. The Carnot bound

For positive Q, H and C, the entropy inequality and energy balance imply W/Q ≤ 1 − C/H.

Proof. Write the proposed upper bound as (H − C)/H. Clearing positive denominators gives
HW ≤ (H − C)Q. Substitute W = Q − R and cancel HQ. The remaining condition is exactly CQ
≤ HR from the lemma.
-/
theorem efficiency (H C Q R W : ℝ) (hh : 0 < H)
    (hc : 0 < C) (hq : 0 < Q) (hs : 0 ≤ R/C-Q/H)
    (he : W = Q-R) : W/Q ≤ 1-C/H := by
  rw [show 1-C/H = (H-C)/H by field_simp]
  apply (div_le_div_iff₀ hq hh).mpr
  rw [he]
  linarith [rejection H C Q R hh hc hs]

/-!
Example 20.1. An engine at the limit

An engine takes 900 J at 600 K and rejects 450 J at 300 K. Compute the entropy change
and efficiency.

Solution. The reservoirs gain and lose 1.5 J/K respectively. The total change is zero.
The engine delivers 450 J from a 900 J intake, giving efficiency 1/2. This equals the
temperature bound for these reservoirs.
-/
theorem idealCycle :
    (450:ℝ)/300-900/600 = 0 ∧ (900-450 : ℝ)/900 = 1/2 := by
  norm_num

/-!
Exercise 20.1. An impossible reading

A proposed cycle draws 900 J at 600 K but rejects only 400 J at 300 K. Check the entropy
condition.

Hint. Convert both contributions to sixths of a joule per kelvin and retain their signs.

Solution. The cold reservoir gains 4/3 J/K while the hot one loses 3/2 J/K. Their sum is
−1/6 J/K. The negative sign rules out this pair of measurements for the stated
two-reservoir cycle.
-/
theorem impossible : (400:ℝ)/300-900/600 < 0 := by
  norm_num

/-!
Exercise 20.2. What does irreversibility cost?

Show that for nonzero H and C, the gap between the ideal work Q(1 − C/H) and actual work
Q − R equals C times the entropy produced.

Hint. Distribute C over the entropy difference. Compare the terms left after cancelling
Q in the work gap.

Solution. Expand the ideal work and subtract the actual work. The intake terms cancel,
leaving R − CQ/H. Factor C to obtain C(R/C − Q/H). Each extra joule per kelvin of
entropy production costs C joules of work.
-/
theorem workGap (Q R H C : ℝ) (hh : H ≠ 0) (hc : C ≠ 0) :
    Q*(1-C/H) - (Q-R) = C*(R/C-Q/H) := by
  field_simp
  ring

end C20

/-!
## 21. How should two charges share a total?

[Read chapter 21](books/Physics.pdf#page=70)

Reading note. At fixed separation Coulomb’s law makes the signed force proportional to
the product of the charges. With a fixed total Q, choosing one share x fixes the other.
The force is repulsive for like signs. The algebraic inequality also covers signed
shares outside the physical splitting interval.

Split a fixed positive charge Q between two small bodies held a fixed distance r apart.
Treat them as point charges, with shares x and Q − x. In Coulomb’s law collect the
positive constants into K = k/r². Measure force along the outward direction so that
repulsion is positive. Which allocation gives the strongest repulsion?

Model. F(x) = Kx(Q − x), K > 0

Scope. This optimization treats the charge as continuously divisible. When the total
contains an odd number of elementary charges, an exactly equal split into whole
elementary charges is unavailable.
-/

namespace C21

/-!
Lemma 21.1. The penalty for imbalance

For all real K, Q and x, the gap between KQ²/4 and the signed force is K(x − Q/2)².

Proof. Expand the square on the right. The three terms are Kx², −KQx and KQ²/4. The
first two recombine into −Kx(Q − x), exactly the negative of the force. This isolates
the effect of unequal sharing.
-/
theorem gap (K Q x : ℝ) :
    K*Q^2/4 - K*x*(Q-x) = K*(x-Q/2)^2 := by
  ring

/-!
Theorem 21.1. The largest repulsion

For K > 0 the signed force is at most KQ²/4, with equality exactly when x = Q/2.

Proof. A positive coefficient times a square is nonnegative, so the gap proves the upper
bound. Equality requires the product to vanish. Since K is nonzero, the square must
vanish, forcing equal shares. Conversely an equal split makes the gap zero.
-/
theorem optimal (K Q x : ℝ) (hk : 0 < K) :
    K*x*(Q-x) ≤ K*Q^2/4 ∧
    (K*x*(Q-x) = K*Q^2/4 ↔ x = Q/2) := by
  constructor
  · apply sub_nonneg.mp
    rw [gap]
    exact mul_nonneg hk.le (sq_nonneg _)
  · rw [eq_comm, ← sub_eq_zero, gap, mul_eq_zero,
        or_iff_right hk.ne', sq_eq_zero_iff, sub_eq_zero]

/-!
Example 21.1. Eight microcoulombs

Let Q = 8 μC and K = 9 mN per squared microcoulomb. Compare the equal split with a 3 μC
and 5 μC split.

Solution. The equal split gives 9 × 4 × 4 = 144 mN. Unequal sharing gives 9 × 3 × 5 =
135 mN. The loss of 9 mN matches the penalty for being 1 μC away from the midpoint.
-/
theorem splitForce :
    (9:ℝ)*4*4 = 144 ∧ (9:ℝ)*3*5 = 135 := by
  norm_num

/-!
Exercise 21.1. Swapping the bodies

Show that the signed force is unchanged if the share x is replaced by Q − x.

Hint. Find the complement of the complementary share. How has the product changed?

Solution. The second share becomes Q − (Q − x) = x. The two charge factors in Coulomb’s
formula have traded places. Commutativity of multiplication therefore leaves the
repulsion unchanged at the same separation.
-/
theorem exchange (K Q x : ℝ) :
    K*(Q-x)*(Q-(Q-x)) = K*x*(Q-x) := by
  ring

/-!
Exercise 21.2. A quarter of the total

Prove that a one-quarter and three-quarter split gives three quarters of the equal-split
force.

Hint. Express both charge products as multiples of Q² before comparing them.

Solution. Set x = Q/4. The product of the shares becomes (Q/4)(3Q/4) = 3Q²/16.
Multiplying by K gives (3/4)(KQ²/4). The fractional loss is independent of the
separation for a fixed pair of point charges.
-/
theorem quarter (K Q : ℝ) :
    K*(Q/4)*(Q-Q/4) = 3/4*(K*Q^2/4) := by
  ring

end C21

/-!
## 22. An exact field for a finite dipole

[Read chapter 22](books/Physics.pdf#page=73)

Reading note. Place charges of equal magnitude and opposite sign at ±a, positive on the
right. On the axis to their right the nearer charge pushes a positive probe rightward.
The farther charge pulls leftward. Write K for the Coulomb constant times the charge
magnitude.

Put charges +q and −q at positions a and −a on a line, where q and a are positive. Take
a field reading at x > a. The nearer charge pushes a positive test charge to the right
and the farther one pulls it left. Write K = kq. Subtract the magnitudes before
estimating the field at large distances.

Model. E = K/(x − a)² − K/(x + a)²

Scope. Use the field formula only to the right of the positive charge, with x > a > 0.
Between the charges the fields point the same way. The last exercise extends the
algebraic identity to other nonsingular inputs.
-/

namespace C22

/-!
Lemma 22.1. What survives subtraction

For all real x and a, the difference between (x + a)² and (x − a)² equals 4ax.

Proof. Expand each square. Their x² and a² contributions match and cancel. The cross
terms have opposite signs and therefore add on subtraction. This cancellation determines
which power of distance survives in the dipole formula.
-/
theorem numerator (x a : ℝ) :
    (x+a)^2 - (x-a)^2 = 4*a*x := by
  ring

/-!
Theorem 22.1. The axial field

For 0 < a < x, the net field on the positive axis equals 4Kax/(x² − a²)².

Proof. Both distances are positive. Bring the two terms over the product of their
squared denominators. The numerator becomes K times the difference of squares in the
lemma. The denominator factors as ((x − a)(x + a))², giving the result.
-/
theorem axial (K a x : ℝ) (ha : 0 < a) (hx : a < x) :
    K/(x-a)^2 - K/(x+a)^2 = 4*K*a*x/(x^2-a^2)^2 := by
  have hm : x-a ≠ 0 := by linarith
  have hp : x+a ≠ 0 := by linarith
  rw [show x^2-a^2 = (x-a)*(x+a) by ring]
  field_simp
  linarith [congrArg (K * ·) (numerator x a)]

/-!
Example 22.1. Fields from unequal distances

Let K = 36 N m²/C, a = 1 m and x = 5 m. Find the net field.

Solution. The distances are 4 m and 6 m. The nearer charge contributes 36/16 = 9/4 N/C
to the right. The farther contributes 36/36 = 1 N/C to the left. Their signed sum is 5/4
N/C.
-/
theorem fieldReading :
    (36:ℝ)/(5-1)^2 - 36/(5+1)^2 = 5/4 := by
  norm_num

/-!
Exercise 22.1. Test a far-field estimate

Using the same data, compare the approximation 4Ka/x³ to the exact field. How large is
the difference?

Hint. Keep both values as fractions. A common denominator of 500 avoids rounding.

Solution. The estimate is 144/125 N/C. Subtract it from the exact 5/4 N/C to get 49/500
N/C. At only five half-separations from the center, the leading term still
underestimates the field by a measurable amount.
-/
theorem estimateGap :
    (5:ℝ)/4 - 4*36*1/5^3 = 49/500 := by
  norm_num

/-!
Exercise 22.2. Isolate the correction factor

For x ≠ 0 and x² ≠ a², express the rational expression 4Kax/(x² − a²)² as the leading
term 4Ka/x³ times a factor depending only on a/x.

Hint. Extract x² from the difference of squares before squaring the denominator.

Solution. Factor x² from x² − a², then square. The denominator becomes x⁴ times (1 −
(a/x)²)². Cancel the numerator’s factor of x to obtain the leading term multiplied by
1/(1 − (a/x)²)².
-/
theorem correction (K a x : ℝ) (hx : x ≠ 0)
    (hn : x^2 ≠ a^2) :
    4*K*a*x/(x^2-a^2)^2 = 4*K*a/x^3 / (1-(a/x)^2)^2 := by
  have h : 1-(a/x)^2 = (x^2-a^2)/x^2 := by field_simp
  rw [h]
  have hne := sub_ne_zero.mpr hn
  field_simp

end C22

/-!
## 23. A sphere with charge throughout

[Read chapter 23](books/Physics.pdf#page=76)

Reading note. A spherical surface of radius r encloses a fraction (r/R)³ of a uniform
ball when r ≤ R. Spherical symmetry makes the field radial. Gauss’s law relates the
field times the surface area to the enclosed charge. Absorb the geometric and electrical
constants into K.

A solid insulating ball of radius R > 0 carries uniform volume charge. At distance r > 0
from its center, let E be the signed outward field and put K = kQ for total charge Q and
Coulomb constant k. Gauss’s law gives E r² = K times the enclosed fraction. Inside, that
fraction is the ratio of volumes. Outside, it is one.

Model. E r² = K r³/R³ inside, E r² = K outside

Scope. At the center the flux equation reduces to zero equals zero. The field there
vanishes by spherical symmetry. Canceling r² would lose this distinction.
-/

namespace C23

/-!
Lemma 23.1. Cancel the area factor

For r > 0, if E r² = a r³, then E = ar for any real coefficient a.

Proof. Write the right side as (ar)r². Both sides now contain the same factor. Its
positivity follows from r > 0, so cancellation is legitimate regardless of the sign of
a.
-/
theorem cancelArea (E a r : ℝ) (hr : 0 < r)
    (h : E * r^2 = a * r^3) : E = a * r := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [h]
  ring

/-!
Theorem 23.1. Interior field

Given R > 0, r > 0 and the interior flux equation, prove E = Kr/R³. Physically this
branch applies for r ≤ R.

Proof. Regroup the volume fraction so its denominator belongs to the constant K/R³. The
lemma leaves one power of r. A final rearrangement gives the claimed slope and shows how
the field varies with radius.
-/
theorem insideField (E K r R : ℝ) (hr : 0 < r)
    (hR : 0 < R) (h : E * r^2 = K * r^3 / R^3) :
    E = K * r / R^3 := by
  have hh : E * r^2 = (K / R^3) * r^3 := by rw [h]; ring
  rw [cancelArea E _ _ hr hh]
  field_simp

/-!
Example 23.1. Halfway to the boundary

Take K = 0.08 N m²/C and R = 0.20 m. What field does the interior formula predict at r =
0.10 m?

Solution. The numerator is 0.008 N m³/C. Cubing the radius gives 0.008 m³, so division
gives 1 N/C. The sign indicates outward acceleration for a positive test charge.
-/
theorem halfway : (0.08 : ℝ) * 0.10 / 0.20^3 = 1 := by
  norm_num

/-!
Exercise 23.1. Join the two branches

For any R > 0 and any K, verify that the interior and exterior formulas predict the same
surface field.

Hint. Evaluate each branch at the same boundary radius before simplifying.

Solution. Substitute r = R. The interior expression contains R in the numerator and R³
below. Canceling one R gives K/R², exactly the value found from all the enclosed charge.
-/
theorem surfaceMatch (K R : ℝ) (hR : 0 < R) :
    K * R / R^3 = K / R^2 := by
  field_simp

/-!
Exercise 23.2. Two positions, one field value

Compare the radial fields at R/4 and 2R for R > 0. Can the field reading alone determine
the radius?

Hint. Use the interior rule for the first point and the exterior rule for the second.

Solution. The interior formula gives K/(4R²). Squaring the exterior radius produces the
same denominator. A sensor reporting this signed radial component cannot distinguish the
two radii without more information.
-/
theorem pairedRadii (K R : ℝ) (hR : 0 < R) :
    K * (R / 4) / R^3 = K / (2 * R)^2 := by
  field_simp
  ring

end C23

/-!
## 24. Can a work table define a voltage?

[Read chapter 24](books/Physics.pdf#page=79)

Reading note. Work per unit positive charge has units of volts. A potential V assigns a
value to each location so that the work from a to b per unit charge is V(a) − V(b). A
reference point sets an arbitrary zero. The test below checks whether the readings fit
together.

An electrostatic experiment records work per unit charge between several labeled points.
Treat each point as an element of a set X. A table w maps an ordered pair of points to a
real number. A potential V predicts w(a,b) = V(a) − V(b). What simple consistency test
lets us recover V from the table?

Model. w(a,b) + w(b,c) = w(a,c)

Scope. A changing magnetic flux can make work depend on the route. A single number for
each pair of endpoints then discards information needed to describe the electric field.
-/

namespace C24

/-!
Lemma 24.1. A necessary test

For any potential V and points a, b, c, prove that the two successive voltage drops sum
to the direct drop.

Proof. Expand the drops using the initial potential minus the final potential. The
intermediate point contributes once with each sign. Its cancellation leaves precisely
the difference between the two endpoint values.
-/
theorem addDrops {X : Type} (V : X → ℝ) (a b c : X) :
    (V a - V b) + (V b - V c) = V a - V c := by
  ring

/-!
Theorem 24.1. Reconstruct the potential

Fix a reference o in X. If the test holds for every triple, a potential representing
every table entry exists.

Proof. Set V(a) equal to w(a,o). Use the test for the triple a,b,o. It gives w(a,b) +
w(b,o) = w(a,o). Subtraction yields the required representation for arbitrary a and b.
-/
theorem recover {X : Type} (o : X) (w : X → X → ℝ)
    (h : ∀ a b c, w a b + w b c = w a c) :
    ∃ V : X → ℝ, ∀ a b, w a b = V a - V b := by
  refine ⟨fun a => w a o, ?_⟩
  intro a b
  exact eq_sub_of_add_eq (h a b o)

/-!
Example 24.1. A negative test charge

Relative to the same reference, the table gives 7 V at a and −2 V at b. Find the field’s
work on −3 μC moving from a to b.

Solution. The drop is 7 − (−2) = 9 V. Multiplying by the signed charge gives −27 μJ.
This sign means the electric potential energy of the charge increases.
-/
theorem signedWork : (-3 : ℝ) * (7 - (-2)) = -27 := by
  norm_num

/-!
Exercise 24.1. Detect a bad measurement

A table records successive drops of 8 V and −3 V but a direct drop of 4 V. Can any three
real potentials fit all readings exactly?

Hint. If three readings really came from potentials, add the two successive drops and
cancel the middle value.

Solution. Adding the first two differences cancels the middle potential and predicts 5
V. Since this conflicts with 4 V, there is no exact fit even after changing the
reference.
-/
theorem noFit (a b c : ℝ) (h : a - b = 8)
    (k : b - c = -3) : a - c ≠ 4 := by
  intro e
  linarith

/-!
Exercise 24.2. How unique is the answer?

Suppose V and U give identical drops for every ordered pair. For a fixed o, prove their
difference at every point equals their difference at o.

Hint. Fix the second endpoint at the reference point. Group terms by endpoint.

Solution. Evaluate the hypothesis on a and o. Move the two terms at a to one side and
the two terms at o to the other. The difference is a single constant.
-/
theorem gauge {X : Type} (V U : X → ℝ) (o : X)
    (h : ∀ a b, V a - V b = U a - U b) (a : X) :
    V a - U a = V o - U o := by
  linarith [h a o]

end C24

/-!
## 25. Where did the stored energy go?

[Read chapter 25](books/Physics.pdf#page=82)

Reading note. Capacitance is charge on a chosen plate divided by the voltage across the
pair. Join corresponding plates of two isolated capacitors. Charge is conserved on each
connected group of plates. Use the same voltage orientation for both. Compare the energy
before connection with the energy after settling.

Two isolated capacitors of positive capacitances a and b start at signed voltages x and
y. Connect corresponding terminals through resistive leads and wait for a common voltage
v. The sum of charges on the two plates joined by one lead is conserved. The energy of a
capacitor is half its capacitance times the squared voltage. How much energy leaves the
electric fields during equilibration?

Model. (a + b)v = ax + by, U = CV²/2

Scope. A common final voltage assumes the transient has decayed. With inductance and no
dissipation an ideal circuit can oscillate, so the assumed final state deserves
attention.
-/

namespace C25

/-!
Lemma 25.1. Weighted square identity

For arbitrary real a, b, x, y, show that (a + b)(ax² + by²) − (ax + by)² equals ab(x −
y)².

Proof. The terms a²x² and b²y² occur in both expanded products. Subtraction leaves
abx² + aby² − 2abxy. Factoring out ab exposes the square of the voltage difference.
-/
theorem weightedSquare (a b x y : ℝ) :
    (a+b)*(a*x^2+b*y^2) - (a*x+b*y)^2 = a*b*(x-y)^2 := by
  ring

/-!
Theorem 25.1. The energy deficit

Under charge conservation, twice the lost field energy multiplied by a + b equals ab(x −
y)².

Proof. Write twice the initial energy as ax² + by² and twice the final energy as (a +
b)v². Distribute the factor a + b. The final term becomes the square of the conserved
charge, so the lemma applies.
-/
theorem deficit (a b x y v : ℝ)
    (h : (a+b)*v = a*x+b*y) :
    (a+b)*(a*x^2+b*y^2-(a+b)*v^2) = a*b*(x-y)^2 := by
  rw [← weightedSquare, ← h]
  ring

/-!
Example 25.1. Charge sharing

Connect a 2 μF capacitor at 9 V to an uncharged 4 μF capacitor. Compute the common
voltage and the energy deficit.

Solution. Initially the charge is 18 μC. Divide by 6 μF to obtain 3 V. The initial 81 μJ
falls to 27 μJ. The difference of 54 μJ leaves the fields.
-/
theorem sharing :
    (2 : ℝ)*9/(2+4) = 3 ∧ (2*9^2-(2+4)*3^2 : ℝ)/2 = 54 := by
  norm_num

/-!
Exercise 25.1. Can the fields gain energy?

For a,b > 0, prove that twice the final energy is at most twice the initial energy
whenever charge is conserved.

Hint. The deficit is multiplied by a sum. Determine the sign of that sum before
cancelling it.

Solution. The right side of the deficit identity is nonnegative since ab is positive and
the square is nonnegative. Divide the inequality by the positive sum a + b.
Rearrangement gives the bound.
-/
theorem cannotGain (a b x y v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : (a+b)*v = a*x+b*y) :
    (a+b)*v^2 ≤ a*x^2+b*y^2 := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (add_pos ha hb)
  rw [deficit a b x y v h]
  exact mul_nonneg (mul_pos ha hb).le (sq_nonneg _)

/-!
Exercise 25.2. No loss

If a,b > 0 and the scaled deficit ab(x − y)² vanishes, what must be true of the initial
voltages?

Hint. List all factors that could make the scaled deficit zero. Use positivity to
eliminate two.

Solution. Since neither capacitance is zero, their product cannot vanish. The square
must therefore vanish. Over the reals this forces x − y = 0, which means the capacitors
were already at equal voltage.
-/
theorem noLoss (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a*b*(x-y)^2 = 0) : x = y := by
  have h0 := (mul_eq_zero.mp h).resolve_left (mul_pos ha hb).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-!
### Workshop 4 · Three initial voltages

Add a capacitor of capacitance c at voltage z. Given a common final voltage v and
conserved charge, express twice the energy deficit times total capacitance as a sum over
the three pairs.

Hint. Replace the square of the final total charge by the square of its initial
expression.

Solution. Expand (a + b + c)(ax² + by² + cz²) and subtract (ax + by + cz)². Pure terms
such as a²x² cancel. The terms containing ab are ab(x² − 2xy + y²). Grouping the other
two pairs gives ab(x − y)² + bc(y − z)² + ca(z − x)². Positive capacitances make
each summand nonnegative.
-/
theorem threePlates (a b c x y z v : ℝ)
    (h : (a+b+c)*v = a*x+b*y+c*z) :
    (a+b+c)*(a*x^2+b*y^2+c*z^2-(a+b+c)*v^2) =
    a*b*(x-y)^2+b*c*(y-z)^2+c*a*(z-x)^2 := by
  have k := congrArg (fun u : ℝ => u^2) h
  linarith

end C25

/-!
## 26. Stretching a conducting wire

[Read chapter 26](books/Physics.pdf#page=86)

Reading note. Resistance opposes current. For a uniform wire of length L and
cross-sectional area A, the material constant ρ is its resistivity. Stretching at fixed
volume changes both dimensions. A fixed voltage and a fixed current describe different
experiments.

A uniform wire has length L, area A and resistivity ρ. Draw it into a longer wire
without changing its volume. Assume the material remains homogeneous, the temperature
stays fixed and ρ does not change. Let s > 0 be the length multiplier. The resistance
responds both to the longer conducting path and to the smaller cross section.

Model. R = ρL/A, L′ = sL, L′A′ = LA

Scope. Actual drawing can alter the material’s microstructure. Measuring a resistance
different from the prediction would give a reason to test the constant resistivity
assumption.
-/

namespace C26

/-!
Lemma 26.1. Find the new cross section

For L,s > 0 and initial area A, show that any area B satisfying (sL)B = LA must equal
A/s.

Proof. Move the nonzero factor s across the quotient. The required equality becomes Bs =
A. Multiply both sides by L and regroup the factors to obtain the volume constraint.
-/
theorem newArea (L s A B : ℝ) (hl : 0 < L) (hs : 0 < s)
    (h : s*L*B = L*A) : B = A/s := by
  apply (eq_div_iff hs.ne').mpr
  apply mul_left_cancel₀ hl.ne'
  rw [← h]
  ring

/-!
Theorem 26.1. Quadratic resistance law

For L,s,A > 0 under the same volume constraint, show that the new resistance is s² times
the original resistance.

Proof. Use the lemma to replace the new area B by A/s. Dividing by A/s introduces
another factor s alongside the factor from length. Together they multiply the original
resistance by s².
-/
theorem newResistance (L s A B ρ : ℝ) (hl : 0 < L)
    (hs : 0 < s) (ha : 0 < A) (h : s*L*B = L*A) :
    ρ*(s*L)/B = s^2*(ρ*L/A) := by
  rw [newArea L s A B hl hs h]
  field_simp

/-!
Example 26.1. A fifty percent extension

A wire of resistance 8 Ω is drawn to 150 percent of its original length. Predict its new
resistance at the same temperature.

Solution. The length multiplier is 3/2. Squaring gives 9/4. Multiplication by 8 Ω gives
18 Ω, more than double the starting value despite a length increase of only one half.
-/
theorem drawnWire : ((3:ℝ)/2)^2*8 = 18 := by
  norm_num

/-!
Exercise 26.1. Power at fixed voltage

Let R,s > 0. Keep the end voltage V fixed. Express the new Joule power V²/(s²R) in terms
of the old power V²/R.

Hint. Write the ratio of the two power formulas by factoring the new denominator. Avoid
dividing by V.

Solution. Separate the factors in the denominator to obtain the old power divided by s².
For a stretch beyond the initial length, the greater resistance lowers current at the
same applied voltage.
-/
theorem fixedVoltage (R s V : ℝ) (hr : 0 < R) (hs : 0 < s) :
    V^2/(s^2*R) = (V^2/R)/s^2 := by
  field_simp

/-!
Exercise 26.2. Power at fixed current

Instead hold current I fixed. Show that the new power minus the old power is (s − 1)(s +
1)I²R.

Hint. Factor out the current squared and the original resistance. What familiar
polynomial remains?

Solution. Use the power law I²R with the new resistance s²R, then subtract I²R. Factor
out I²R and apply the difference of squares. A stretch now increases heating for a
nonzero current and positive resistance.
-/
theorem fixedCurrent (R s I : ℝ) :
    I^2*(s^2*R) - I^2*R = (s-1)*(s+1)*I^2*R := by
  ring

end C26

/-!
## 27. How much power reaches the load?

[Read chapter 27](books/Physics.pdf#page=89)

Reading note. Model a source as an ideal electromotive force E in series with an
internal resistance r. The same current passes through r and the load R. The voltage
drop across a resistance is current times resistance. Multiplying this by current gives
dissipated power.

Model a battery by an ideal emf E in series with internal resistance r > 0. A load of
resistance R ≥ 0 draws current I. The loop rule gives E = (R + r)I. We seek an upper
bound on the load power P that holds for every R and a load that attains the bound.

Model. P = RI², E = (R + r)I

Scope. For a nonzero source voltage and a matched load, equal resistances dissipate
equal powers. Half the generated power reaches the load. At zero voltage the efficiency
ratio is undefined.
-/

namespace C27

/-!
Lemma 27.1. Complete the square

For any real parameters satisfying the loop rule, prove E² − 4rRI² = ((R − r)I)².

Proof. Substitute (R + r)I for E. Factor out I² from the difference. Expanding (R + r)²
and subtracting 4rR reverses the sign of the middle term, leaving (R − r)².
-/
theorem powerGap (E r R I : ℝ) (h : E = (R+r)*I) :
    E^2 - 4*r*(R*I^2) = ((R-r)*I)^2 := by
  rw [h]
  ring

/-!
Theorem 27.1. A sharp upper bound

Whenever r > 0 and the loop rule holds, RI² ≤ E²/(4r).

Proof. Clear the positive denominator 4r without reversing the inequality. The required
difference between the two sides is the square in the lemma. Every real square is
nonnegative, so the inequality follows.
-/
theorem powerBound (E r R I : ℝ) (hr : 0 < r)
    (h : E = (R+r)*I) : R*I^2 ≤ E^2/(4*r) := by
  apply (le_div_iff₀ (by linarith : 0 < 4*r)).mpr
  rw [mul_comm]
  apply sub_nonneg.mp
  rw [powerGap E r R I h]
  exact sq_nonneg _

/-!
Example 27.1. A matched resistor

A source has E = 12 V and r = 3 Ω. Connect R = 3 Ω. Find the current, load power and
bound.

Solution. Divide the emf by 6 Ω to get 2 A. The load dissipates 3 × 2² = 12 W as heat.
The theoretical maximum 144/(4 × 3) W equals that value.
-/
theorem matched :
    (12:ℝ)/(3+3) = 2 ∧ (3:ℝ)*2^2 = 12 ∧
    (12:ℝ)^2/(4*3) = 12 := by
  norm_num

/-!
Exercise 27.1. Prove attainability

For arbitrary E and r > 0, connect R = r. Verify that the predicted power reaches the
bound.

Hint. Substitute the matching resistance in the loop equation to find the current before
computing power.

Solution. The total resistance is 2r and hence the current is E/(2r). Its square
contributes a factor 4r² in the denominator. The load contributes one factor r in the
numerator, leaving E²/(4r).
-/
theorem reaches (E r : ℝ) (hr : 0 < r) :
    r*(E/(2*r))^2 = E^2/(4*r) := by
  field_simp
  ring

/-!
Exercise 27.2. Uniqueness for nonzero current

Suppose the loop rule holds, I ≠ 0 and the cleared bound is an equality. Prove that R =
r.

Hint. Use the square in the gap identity. Decide which factor the nonzero current
excludes.

Solution. The gap vanishes. By the lemma, the square of (R − r)I is zero, so the product
itself vanishes. Exclude the zero current factor and conclude R − r = 0.
-/
theorem onlyMatch (E r R I : ℝ) (hi : I ≠ 0)
    (h : E = (R+r)*I) (hp : E^2 = 4*r*(R*I^2)) : R = r := by
  have hh := powerGap E r R I h
  rw [hp, sub_self] at hh
  have h0 := sq_eq_zero_iff.mp hh.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hi)

end C27

/-!
## 28. A force that turns the velocity

[Read chapter 28](books/Physics.pdf#page=92)

Reading note. Choose right-handed perpendicular axes. For velocity V and magnetic field
B the magnetic force is q times their cross product. Its components are signed
two-by-two determinants. Instantaneous mechanical power is the dot product of velocity
and force, extending Chapter 3 to three components.

Write a particle’s velocity as V = (x,y,z) and the magnetic field as B = (a,b,c) in a
right-handed Cartesian frame. The magnetic part of the Lorentz force on charge q is a
scaled cross product. Its components let us test which part of the velocity matters and
whether this force can transfer energy.

Model. F = q(yc − zb, za − xc, xb − ya)

Scope. A force can change direction of motion even when instantaneous power is zero. An
electric field acting on the same particle can still change its kinetic energy.
-/

namespace C28

/-!
Lemma 28.1. Orthogonality

For arbitrary real components, prove that the dot product of V with V × B vanishes.

Proof. Multiply each cross product component by the corresponding velocity component and
sum. Each of xyc, xzb and yza occurs once with a positive sign and once with a negative
sign. All three pairs cancel.
-/
theorem perpendicular (x y z a b c : ℝ) :
    x*(y*c-z*b)+y*(z*a-x*c)+z*(x*b-y*a) = 0 := by
  ring

/-!
Theorem 28.1. Zero magnetic power

For any charge q and force components u, v, w satisfying the magnetic force law, prove
xu + yv + zw = 0.

Proof. Replace each force component by its expression in the field and the velocity.
Pull the common scalar q outside the sum. The lemma makes the remaining scalar product
zero, including when velocity and field are parallel.
-/
theorem powerZero (x y z a b c q u v w : ℝ)
    (hu : u = q*(y*c-z*b)) (hv : v = q*(z*a-x*c))
    (hw : w = q*(x*b-y*a)) : x*u+y*v+z*w = 0 := by
  rw [hu, hv, hw]
  calc
    _ = q*(x*(y*c-z*b)+y*(z*a-x*c)+z*(x*b-y*a)) := by ring
    _ = 0 := by rw [perpendicular, mul_zero]

/-!
Example 28.1. Signs in the plane

Take q = −2 μC, velocity (3,4,0) m/s and field (0,0,0.5) T. Find the x and y force
components in μN.

Solution. With an axial field only the terms yc and −xc survive in the first two
components. Multiply by the signed charge to get −4 μN and 3 μN. Their dot product with
(3,4) vanishes.
-/
theorem axial :
    (-2:ℝ)*(4*0.5) = -4 ∧ (-2:ℝ)*(-(3*0.5)) = 3 := by
  norm_num

/-!
Exercise 28.1. Invisible motion

For an axial field (0,0,c), show that the squared magnetic force equals q²c²(x² + y²),
independent of z.

Hint. Set the first two field components to zero before squaring anything.

Solution. The axial component of force vanishes. Square the two transverse components
qyc and −qxc and add. The sign of charge drops out, along with the entire velocity
component parallel to the field.
-/
theorem transverse (q c x y : ℝ) :
    (q*y*c)^2+(-q*x*c)^2 = q^2*c^2*(x^2+y^2) := by
  ring

/-!
Exercise 28.2. A coordinate identity

Show that the squared length of V × B plus the squared dot product equals the product of
the two squared lengths.

Hint. Group the mixed products by pairs of coordinate directions. Match each one to a
cross term in the dot product squared.

Solution. Expand the four squares. The mixed terms from the dot product cancel those
from the cross product. The nine terms left are all possible products of one squared
velocity component with one squared field component.
-/
theorem lagrange (x y z a b c : ℝ) :
    (y*c-z*b)^2+(z*a-x*c)^2+(x*b-y*a)^2+
    (x*a+y*b+z*c)^2 = (x^2+y^2+z^2)*(a^2+b^2+c^2) := by
  ring

end C28

/-!
## 29. A magnetic null between two wires

[Read chapter 29](books/Physics.pdf#page=95)

Reading note. A long straight wire produces a magnetic field whose magnitude is
proportional to current divided by distance. For parallel currents in the same direction
the fields between the wires point oppositely. The distances to an interior point must
add to d.

Two long, straight parallel wires are a distance d > 0 apart and carry steady currents
I,J > 0 in the same direction. Between them the magnetic fields oppose one another. Each
magnitude is proportional to current divided by distance. After the common constant
cancels, zero total field at distance x from the first wire requires the equation below.

Model. I/x = J/(d − x), 0 < x < d

Scope. Reversing one current makes the contributions point the same way between the
wires. Equality of magnitudes alone then cannot produce a magnetic null there.
-/

namespace C29

/-!
Lemma 29.1. Clear the distances

Assume 0 < x < d. Show that field balance is equivalent to (I + J)x = Id.

Proof. Both distances are positive. Multiply the two sides by their product to obtain
I(d − x) = Jx. Expand and collect terms in x. Reversing the operations is valid
throughout the open interval.
-/
theorem balance (I J d x : ℝ) (hx : 0 < x) (hd : x < d) :
    I/x = J/(d-x) ↔ (I+J)*x = I*d := by
  rw [div_eq_div_iff hx.ne' (sub_pos.mpr hd).ne']
  constructor <;> intro h <;> linarith

/-!
Theorem 29.1. Identify the null

For positive currents and an interior point, prove that the fields balance exactly when
x = Id/(I + J).

Proof. Use the equivalent linear equation from the lemma. The sum I + J is positive, so
dividing through by it gives exactly one candidate. Conversely, multiplying the proposed
value by the sum restores the linear equation.
-/
theorem nullLocation (I J d x : ℝ) (hi : 0 < I)
    (hj : 0 < J) (hx : 0 < x) (hd : x < d) :
    I/x = J/(d-x) ↔ x = I*d/(I+J) := by
  rw [balance I J d x hx hd, eq_div_iff (add_pos hi hj).ne']
  rw [mul_comm x]

/-!
Example 29.1. Unequal currents

Wires 30 cm apart carry 2 A and 3 A respectively. Locate the null and verify the two
current-to-distance ratios.

Solution. The first wire contributes two fifths of the current sum. Multiply 30 cm by
2/5 to obtain 12 cm. The second distance is 18 cm and both ratios equal 1/6 A per cm.
-/
theorem unequal : (2:ℝ)*30/(2+3) = 12 ∧
    (2:ℝ)/12 = 3/(30-12) := by
  norm_num

/-!
Exercise 29.1. Existence inside the gap

Prove that the candidate Id/(I + J) really lies strictly between 0 and d for I,J,d > 0.

Hint. Clear the positive denominator when testing the upper endpoint. Identify the
strictly positive remainder.

Solution. A quotient of positive quantities is positive. For the upper bound, multiply
by I + J. The resulting difference d(I + J) − Id equals dJ, strictly positive by the
hypotheses.
-/
theorem interior (I J d : ℝ) (hi : 0 < I) (hj : 0 < J)
    (hd : 0 < d) : 0 < I*d/(I+J) ∧ I*d/(I+J) < d := by
  refine ⟨div_pos (mul_pos hi hd) (add_pos hi hj), ?_⟩
  apply (div_lt_iff₀ (add_pos hi hj)).mpr
  linarith [mul_pos hd hj]

/-!
Exercise 29.2. Swap the sources

Show that exchanging the two positive current values reflects the candidate location
about the midpoint of the gap.

Hint. Instead of subtracting the new coordinate from the old, add them and compare with
the width.

Solution. The distance from the left after the swap is Jd/(J + I). Add this to the
original distance. Once the denominators are written in the same order, the numerator
becomes (I + J)d. The sum is d.
-/
theorem reflected (I J d : ℝ) (hi : 0 < I) (hj : 0 < J) :
    I*d/(I+J)+J*d/(J+I) = d := by
  rw [add_comm J I, ← add_div, ← add_mul]
  exact mul_div_cancel_left₀ d (add_pos hi hj).ne'

end C29

/-!
## 30. A sliding rod as a generator

[Read chapter 30](books/Physics.pdf#page=98)

Reading note. A rod of length L moves across a uniform perpendicular field B. Its
changing loop area induces a voltage BLv. A closed resistive circuit carries current I,
and the field then exerts a force on the rod. Choose the positive direction of current
consistently with the motion.

A rod of length L slides along conducting rails with signed velocity v in a uniform
perpendicular magnetic field B. Choose signs so the motional emf is BLv. Neglect
self-inductance. With circuit resistance R > 0 the current I satisfies RI = BLv. Lenz’s
law fixes the sign of the magnetic force F along the rails.

Model. RI = BLv, F = −BLI

Scope. If an external agent maintains constant velocity, it must compensate for the
magnetic force. The circuit’s thermal energy then comes from mechanical work done by
that agent.
-/

namespace C30

/-!
Lemma 30.1. Mechanical power

If F = −BLI, prove that the magnetic force acting on the rod delivers mechanical power
Fv equal to −(BLv)I.

Proof. Insert the force into the product Fv and group the factors B, L and v. Their
product is the signed motional emf. The minus sign records the direction of energy
transfer.
-/
theorem rodPower (F B L I v : ℝ) (hf : F = -B*L*I) :
    F*v = -(B*L*v)*I := by
  rw [hf]
  ring

/-!
Theorem 30.1. Power balance

Given the two circuit equations, show that Fv + RI² = 0 for either direction of travel.

Proof. The lemma expresses mechanical power as negative emf times current. Replace the
emf by RI. Multiplying by the second factor I gives −RI², exactly canceling the power
dissipated as heat.
-/
theorem powerBalance (F B L I v R : ℝ)
    (hf : F = -B*L*I) (hi : R*I = B*L*v) :
    F*v + R*I^2 = 0 := by
  rw [rodPower F B L I v hf, ← hi]
  ring

/-!
Example 30.1. A motor pulls the rod

Use B = 2 T, L = 0.5 m, v = 6 m/s and R = 3 Ω. Calculate current and required mechanical
input power at constant speed.

Solution. The rod develops 6 V, so 2 A flows. Heat appears at 3 × 2² = 12 W. Balance
requires the motor to supply 12 W when there are no other losses.
-/
theorem movingRod : (2:ℝ)*0.5*6/3 = 2 ∧
    (3:ℝ)*2^2 = 12 := by
  norm_num

/-!
Exercise 30.1. Can the rod gain kinetic energy?

Under the two circuit equations with R > 0, prove that the magnetic force’s mechanical
power cannot be positive.

Hint. Solve the power balance for mechanical power. Can Joule heating ever be negative
here?

Solution. The balance expresses Fv as minus the product of a positive resistance and a
nonnegative squared current. Its sign is therefore nonpositive. This remains true when
the rod reverses direction.
-/
theorem braking (F B L I v R : ℝ) (hr : 0 < R)
    (hf : F = -B*L*I) (hi : R*I = B*L*v) : F*v ≤ 0 := by
  linarith [powerBalance F B L I v R hf hi,
    mul_nonneg hr.le (sq_nonneg I)]

/-!
Exercise 30.2. Eliminate the current

With R > 0, derive the force directly as a function of v, B, L and R.

Hint. Multiply the force by R so that the combination RI appears without dividing by the
magnetic field.

Solution. Multiply the force law by R and group RI. Replace this by BLv. Dividing by R
gives F = −(BL)²v/R. The coefficient is insensitive to the field’s sign.
-/
theorem drag (F B L I v R : ℝ) (hr : 0 < R)
    (hf : F = -B*L*I) (hi : R*I = B*L*v) :
    F = -(B*L)^2*v/R := by
  apply (eq_div_iff hr.ne').mpr
  rw [hf]
  calc
    _ = -(B*L)*(R*I) := by ring
    _ = _ := by rw [hi]; ring

end C30

/-!
## 31. Resonance and paired frequencies

[Read chapter 31](books/Physics.pdf#page=101)

Reading note. Alternating current changes direction periodically. The root-mean-square
voltage V is the constant voltage that would heat a resistor equally. Reactance X
describes the out-of-phase part of the opposition to current. At resonance the inductive
and capacitive terms cancel.

A resistor R > 0, inductor L > 0 and capacitor C > 0 are connected in series to a
sinusoidal voltage source. At angular frequency ω > 0 the net reactance is X = ωL −
1/(ωC). The squared impedance is Z² = R² + X². For fixed root-mean-square voltage V, the
average resistor power is V²R/Z².

Model. X = ωL − 1/(ωC), P = V²R/(R² + X²)

Scope. A low and a high driving frequency can give the same power. The sign of reactance
still distinguishes them through the phase relation between voltage and current.
-/

namespace C31

/-!
Lemma 31.1. Resonance condition

For ω,C > 0 prove that zero reactance is equivalent to ω²LC = 1.

Proof. Move the capacitive term to the other side. Multiplication by ωC is reversible
because the frequency and capacitance are positive. Collect the two factors of ω to get
the claimed equation.
-/
theorem atResonance (ω L C : ℝ) (hw : 0 < ω) (hc : 0 < C) :
    ω*L - 1/(ω*C) = 0 ↔ ω^2*L*C = 1 := by
  rw [sub_eq_zero, eq_div_iff (mul_pos hw hc).ne']
  ring_nf

/-!
Theorem 31.1. Peak power

For R > 0 and any V and X, prove that V²R/(R² + X²) ≤ V²/R.

Proof. Both denominators are positive. Cross multiply and subtract the left product from
the right one. What remains is V²X², a nonnegative product. Zero reactance removes
precisely this term, so resonance reaches the bound.
-/
theorem peakPower (R V X : ℝ) (hr : 0 < R) :
    V^2*R/(R^2+X^2) ≤ V^2/R := by
  have hd := add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg X)
  apply (div_le_div_iff₀ hd hr).mpr
  linarith [mul_nonneg (sq_nonneg V) (sq_nonneg X)]

/-!
Example 31.1. At the peak

Set L = 0.1 H, C = 0.001 F, R = 5 Ω and V = 10 V rms. Test ω = 100 rad/s for resonance
and compute the peak power.

Solution. The dimensionless product ω²LC equals 10000 × 0.1 × 0.001 = 1. Reactance
vanishes. The resistor receives the full rms voltage, which gives 100/5 = 20 W.
-/
theorem tuned : (100:ℝ)^2*0.1*0.001 = 1 ∧
    (10:ℝ)^2/5 = 20 := by
  norm_num

/-!
Exercise 31.1. Half-power points

For R > 0, show that if X² = R² then the power is one half of its resonant value.

Hint. Replace X² by R² in the denominator. How does it compare to the resonant
denominator?

Solution. The two contributions to the squared impedance are now equal. Substitute to
obtain V²R/(2R²). Cancel the common factor R, leaving V²/(2R). Either sign of reactance
gives this same value.
-/
theorem halfPower (R V X : ℝ) (hr : 0 < R) (h : X^2 = R^2) :
    V^2*R/(R^2+X^2) = (V^2/R)/2 := by
  rw [h, ← two_mul]
  field_simp

/-!
Exercise 31.2. Opposite reactances

Take u,v,C > 0 with uvLC = 1. Prove that the reactances at u and v have opposite signs
or are both zero by showing that they are negatives.

Hint. Regroup the frequency condition to pair the inductive term at one frequency with
the reciprocal at the other.

Solution. Regroup the condition as vL(uC) = 1 and uL(vC) = 1. Thus the inductive term at
either frequency equals the capacitive term at the other. Subtracting in opposite orders
changes the sign.
-/
theorem paired (u v L C : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < C) (h : u*v*L*C = 1) :
    u*L - 1/(u*C) = -(v*L - 1/(v*C)) := by
  have a : v*L = 1/(u*C) := by
    apply (eq_div_iff (mul_pos hu hc).ne').mpr
    rw [← h]; ring
  have b : u*L = 1/(v*C) := by
    apply (eq_div_iff (mul_pos hv hc).ne').mpr
    rw [← h]; ring
  rw [← a, ← b, neg_sub]

end C31

/-!
## 32. Current across a capacitor gap

[Read chapter 32](books/Physics.pdf#page=104)

Reading note. Electric flux measures the normal component of the electric field summed
over a surface. In an ideal parallel-plate gap the enclosed charge equals permittivity ε
times flux. Divide changes between two snapshots by the same elapsed time to compare
average currents.

Choose the positive lead current to increase charge q on one plate of an ideal vacuum
parallel-plate capacitor. Orient the electric flux Φ through the full gap cross section
so that q = εΦ, where ε is the vacuum permittivity. Neglect fringing. Over a time
interval t > 0, compare the average current in the lead with Maxwell’s average
displacement current in the gap.

Model. I = (q₁ − q₀)/t, D = ε(Φ₁ − Φ₀)/t

Scope. No charge carriers need to cross the vacuum. These formulas compare averages over
the same interval. Agreement for a single interval would say little about the shape of
the current pulse.
-/

namespace C32

/-!
Lemma 32.1. Two snapshots

If q₀ = εΦ₀ and q₁ = εΦ₁, then q₁ − q₀ = ε(Φ₁ − Φ₀).

Proof. Substitute the two charge expressions. The permittivity is the same at both times
and can be factored out. The chosen orientation is important because reversing just one
flux would change the difference.
-/
theorem snapshots (q₀ q₁ ε Φ₀ Φ₁ : ℝ)
    (h₀ : q₀ = ε*Φ₀) (h₁ : q₁ = ε*Φ₁) :
    q₁-q₀ = ε*(Φ₁-Φ₀) := by
  rw [h₁, h₀, mul_sub]

/-!
Theorem 32.1. Matching average currents

For a common positive duration t, suppose It is the charge change and Dt is ε times the
flux change. Under the snapshot hypotheses prove I = D.

Proof. Use the lemma to identify the two changes. Their equality gives It = Dt. The
duration is nonzero, so cancellation proves the result even during discharge, when both
averages can be negative.
-/
theorem sameAverage (q₀ q₁ ε Φ₀ Φ₁ I D t : ℝ)
    (ht : 0 < t) (h₀ : q₀ = ε*Φ₀) (h₁ : q₁ = ε*Φ₁)
    (hi : I*t = q₁-q₀) (hd : D*t = ε*(Φ₁-Φ₀)) :
    I = D := by
  apply mul_right_cancel₀ ht.ne'
  rw [hi, hd, snapshots q₀ q₁ ε Φ₀ Φ₁ h₀ h₁]

/-!
Example 32.1. A discharge pulse

A plate’s charge falls from 17 nC to 5 nC in 4 μs. What signed average displacement
current flows in the full gap?

Solution. The change in plate charge is −12 nC. Divide by the duration to get −3 nC/μs,
or −3 mA. The theorem transfers this signed lead current directly to the displacement
current.
-/
theorem discharge : ((5:ℝ)-17)/4 = -3 := by
  norm_num

/-!
Exercise 32.1. Combine unequal windows

During 2 μs the average current is 5 mA. For the next 6 μs it is −1 mA. Find the average
over the combined window.

Hint. Convert each interval to transferred charge first. A milliampere times a
microsecond gives a nanocoulomb.

Solution. Multiply each signed current by its duration. The two transferred charges are
10 nC and −6 nC. Their sum divided by 8 μs gives 0.5 mA. A simple mean would overweight
the first interval.
-/
theorem windows :
    ((5:ℝ)*2 + (-1)*6)/(2+6) = 1/2 := by
  norm_num

/-!
Exercise 32.2. Why the middle reading disappears

Take three successive flux readings f, g, h. For positive durations s,t prove that the
time-weighted average of the two displacement currents equals ε(h − f)/(s + t).

Hint. Recover the separate flux changes from each average before adding. Which reading
appears twice?

Solution. Multiply each average by its own duration to recover a scaled flux change.
When added, the two middle readings cancel. Dividing by the full duration gives the same
answer as using only the endpoints.
-/
theorem telescope (ε f g h s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ((ε*(g-f)/s)*s+(ε*(h-g)/t)*t)/(s+t) =
    ε*(h-f)/(s+t) := by
  rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ ht.ne']
  ring

/-!
### Workshop 5 · An invisible calibration offset

The meter compares flux readings f and g with a constant added offset k. Show the
reported average is unchanged. Let ε denote the permittivity and t > 0 the elapsed time.

Hint. Take the difference of the two biased readings before applying the scale factor.

Solution. The measured change is (g + k) − (f + k). Reordering gives g − f. Multiplying
by ε and dividing by the same duration therefore returns the true average. This test
cannot detect a constant offset.
-/
theorem fluxOffset (f g k ε t : ℝ) (_ht : 0 < t) :
    ε*((g+k)-(f+k))/t = ε*(g-f)/t := by
  rw [add_sub_add_right_eq_sub]

end C32

/-!
## 33. Light between crossed polarizers

[Read chapter 33](books/Physics.pdf#page=108)

Reading note. An ideal polarizer transmits the component of a light wave along its axis.
Intensity is proportional to squared amplitude. A rotation through θ therefore transmits
a fraction cos² θ. The angle to the perpendicular final axis gives the complementary
fraction sin² θ.

Two ideal polarizers with perpendicular axes extinguish a normally incident beam. Insert
a third polarizer between them. Let I be the intensity just after the first polarizer.
If the middle axis makes angle θ with the first, Malus’s law gives successive intensity
factors p = cos²θ and q = sin²θ. Which choice transmits the most light?

Model. p + q = 1, J = Ipq

Scope. The reference intensity is measured after the first polarizer. For unpolarized
incident light an ideal first sheet already transmits only half of the incident
intensity.
-/

namespace C33

/-!
Lemma 33.1. The transmission deficit

Whenever p + q = 1, prove that 1 − 4pq = (p − q)².

Proof. Start from the difference between the squares of the sum and the difference.
Their pure squares cancel, leaving 4pq. Replace the sum by one and move the product term
across the equality.
-/
theorem contrast (p q : ℝ) (h : p+q = 1) :
    1-4*p*q = (p-q)^2 := by
  calc
    _ = (p+q)^2-4*p*q := by rw [h, one_pow]
    _ = _ := by ring

/-!
Theorem 33.1. A quarter of the available light

For I ≥ 0 and p + q = 1, show Ipq ≤ I/4.

Proof. The square in the lemma is nonnegative, so 4pq ≤ 1. Multiplying by the
nonnegative intensity keeps the direction of the inequality. Divide by four to obtain
the maximum possible transmitted intensity.
-/
theorem maximumLight (I p q : ℝ) (hi : 0 ≤ I)
    (h : p+q = 1) : I*p*q ≤ I/4 := by
  have h0 : 0 ≤ 1-4*p*q := by
    rw [contrast p q h]
    exact sq_nonneg _
  linarith [mul_nonneg hi h0]

/-!
Example 33.1. A tilted middle sheet

A beam of 80 W/m² emerges from the first sheet. At a middle angle of 30°, take p = 3/4
and q = 1/4. What emerges at the end?

Solution. The middle sheet passes three quarters, giving 60 W/m². The final sheet passes
one quarter of that intensity. The output is 15 W/m² despite the perpendicular outer
axes.
-/
theorem tilted : (80:ℝ)*(3/4)*(1/4) = 15 := by
  norm_num

/-!
Exercise 33.1. From the original beam

For unpolarized incident intensity A, compute the output when the middle axis bisects
the outer axes, so both later factors are one half.

Hint. Count the first sheet as well as the two that follow. What intensity is available
to the middle sheet?

Solution. The first sheet passes A/2. The next two each halve the intensity once more.
Their product gives A/8, attaining the theorem’s bound relative to the light available
after the first sheet.
-/
theorem bisector (A : ℝ) :
    (A/2)*(1/2)*(1/2) = A/8 := by
  ring

/-!
Exercise 33.2. Recover the optimal setting

Suppose I > 0, p + q = 1 and the output equals I/4. Show that both factors must be one
half.

Hint. The upper bound was obtained by discarding a square. Under what condition is that
step exact?

Solution. Cancel I to obtain pq = 1/4. The deficit identity gives (p − q)² = 0, so p and
q agree. Equal factors with sum one must each equal one half.
-/
theorem equalityCase (I p q : ℝ) (hi : 0 < I)
    (h : p+q = 1) (he : I*p*q = I/4) :
    p = 1/2 ∧ q = 1/2 := by
  have hp : p*q = 1/4 := by
    apply mul_left_cancel₀ hi.ne'
    rw [← mul_assoc, he]; ring
  have hz : (p-q)^2 = 0 := by
    rw [← contrast p q h]; linarith
  have heq := sq_eq_zero_iff.mp hz
  constructor <;> linarith

end C33

/-!
## 34. How short can a projector be?

[Read chapter 34](books/Physics.pdf#page=111)

Reading note. A thin converging lens forms a real image when positive object and image
distances obey 1/p + 1/q = 1/f. Multiplying by fpq gives the focus condition. The bench
must accommodate both distances. This reduces an optical design problem to the geometry
of two positive numbers.

A projector has a converging lens of focal length f between an object and a screen. Let
p and q be the positive distances from the lens to the object and its sharp real image.
In the paraxial approximation, 1/p + 1/q = 1/f. Clearing denominators gives a way to
test whether a short optical bench can hold the projector.

Model. pq = f(p + q), L = p + q

Scope. The shortest arrangement puts the lens halfway along the bench. Its magnification
is −1, so a projector that must enlarge the image needs more room.
-/

namespace C34

/-!
Lemma 34.1. A square measures the excess

Assume pq = f(p + q). Show that L(L − 4f) = (p − q)², where L = p + q.

Proof. Expand the left side to get (p + q)² − 4f(p + q). The focus condition replaces
the last product with 4pq. The coefficient of pq falls from 2 to −2, giving the square
of the difference.
-/
theorem focusSquare (p q f : ℝ) (h : p*q = f*(p+q)) :
    (p+q)*(p+q-4*f) = (p-q)^2 := by
  nlinarith

/-!
Theorem 34.1. Minimum bench length

For positive p and q satisfying the focus condition, prove that the total length is at
least four focal lengths.

Proof. The lemma makes L(L − 4f) nonnegative. Since L is positive, L − 4f cannot be
negative. Otherwise multiplication by L would preserve its negative sign and contradict
the square identity.
-/
theorem benchBound (p q f : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p*q = f*(p+q)) : 4*f ≤ p+q := by
  by_contra! hshort
  have hn := mul_neg_of_pos_of_neg (add_pos hp hq)
    (sub_neg.mpr hshort)
  rw [focusSquare p q f h] at hn
  exact (sq_nonneg _).not_gt hn

/-!
Example 34.1. A slide on a rail

A lens with f = 6 cm sits 9 cm from the slide. Where must the screen go for a sharp
image?

Solution. The focus equation gives 9q = 6(9 + q). Collect q on the left to get 3q = 54.
The screen belongs 18 cm beyond the lens.
-/
theorem slide (q : ℝ) (h : 9*q = 6*(9+q)) : q = 18 := by
  linarith

/-!
Exercise 34.1. Test the limiting design

For any positive f, check that p = q = 2f satisfies the focus condition and attains the
lower bound.

Hint. Check the product and the sum of the proposed distances independently.

Solution. The product of the distances is 4f². The sum is 4f, so multiplication by f
gives exactly the same product. The second equality verifies the claimed bench length
directly.
-/
theorem limitDesign (f : ℝ) :
    (2*f)*(2*f) = f*(2*f+2*f) ∧ 2*f+2*f = 4*f := by
  constructor <;> ring

/-!
Exercise 34.2. Is the midpoint forced?

Suppose an arrangement focuses at total length 4f. Can the lens be off center?

Hint. Insert the specified sum into the square identity. Can two unequal numbers have
zero squared difference?

Solution. Substitute the prescribed length into the lemma. Its left side vanishes,
forcing (p − q)² = 0. Only zero squares to zero in the reals, so p and q coincide.
-/
theorem midpoint (p q f : ℝ) (h : p*q = f*(p+q))
    (hl : p+q = 4*f) : p = q := by
  have hs := focusSquare p q f h
  rw [hl, sub_self, mul_zero] at hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs.symm)

end C34

/-!
## 35. Why a dark fringe can glow

[Read chapter 35](books/Physics.pdf#page=114)

Reading note. Coherent beams maintain a fixed phase difference at a given detector.
Represent them by arrows with lengths equal to their amplitudes. Intensity is the
squared length of the sum. The cosine c of the phase difference enters through the dot
product, as in Chapter 3.

Extend the equal-slit model to two coherent beams of the same frequency and polarization
with possibly unequal amplitudes. Normalize each amplitude so its square gives the
intensity of that beam alone. Let a and b be their nonnegative amplitudes and let c be
the cosine of their phase difference. Adding the two phasors and squaring their length
gives the intensity I at a detector.

Model. I = a² + b² + 2abc, −1 ≤ c ≤ 1

Scope. The two endpoint values of c correspond to opposite and aligned phasors. A
residual minimum can therefore be consistent with perfectly coherent light.
-/

namespace C35

/-!
Lemma 35.1. Separate the residual light

Rewrite I as the sum of (a − b)² and a term proportional to 1 + c.

Proof. Expand (a − b)². It contributes −2ab, which we must restore by adding 2ab.
Combine this correction with the original 2abc. The new form isolates the entire
dependence on phase in a single factor.
-/
theorem splitLight (a b c : ℝ) :
    a^2+b^2+2*a*b*c = (a-b)^2+2*a*b*(1+c) := by
  ring

/-!
Theorem 35.1. A lower bound at every phase

For a, b ≥ 0 and c ≥ −1, show that the intensity is at least (a − b)².

Proof. Both 2ab and 1 + c are nonnegative. Their product in the lemma can only increase
the intensity above the squared mismatch. The lower bound needs just the lower endpoint
of the cosine range.
-/
theorem minimumLight (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : -1 ≤ c) :
    (a-b)^2 ≤ a^2+b^2+2*a*b*c := by
  rw [splitLight]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by linarith) hb) (by linarith))

/-!
Example 35.1. An imperfect minimum

With separate intensities of 25 and 9 W/m², what intensity reaches a detector where the
beams are half a cycle out of phase?

Solution. The nonnegative amplitudes are 5 and 3. Opposite phases give c = −1, so the
cross term subtracts 30 W/m² from 34 W/m². The remaining intensity is 4 W/m².
-/
theorem dimFringe :
    (5:ℝ)^2+3^2+2*5*3*(-1) = 4 := by norm_num

/-!
Exercise 35.1. The bright edge

Assuming a, b ≥ 0 and c ≤ 1, prove the companion upper bound I ≤ (a + b)².

Hint. Expand the proposed ceiling and subtract the measured intensity. Factor the cross
terms.

Solution. Subtract I from the proposed maximum. The difference is 2ab(1 − c). Each
factor is nonnegative, so the difference has the required sign. At c = 1 the two
expressions agree.
-/
theorem maximumLight (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : c ≤ 1) :
    a^2+b^2+2*a*b*c ≤ (a+b)^2 := by
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc)]

/-!
Exercise 35.2. A test for equal amplitudes

If the combined intensity vanishes at some physical phase, must the two nonnegative
amplitudes agree?

Hint. Compare the minimum possible intensity with zero and use the sign of a square.

Solution. The lower bound forces (a − b)² ≤ 0. Every real square is also nonnegative, so
this square is zero. Its base must vanish. This argument covers even the case of two
extinguished beams.
-/
theorem darkTest (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : -1 ≤ c) (h : a^2+b^2+2*a*b*c = 0) : a = b := by
  have hu := minimumLight a b c ha hb hc
  rw [h] at hu
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hu (sq_nonneg _)))

end C35

/-!
## 36. Which bright orders disappear?

[Read chapter 36](books/Physics.pdf#page=117)

Reading note. A double slit gives interference peaks from the separation of the two
openings. Each opening also has a diffraction envelope from its finite width. In the far
field write s for the sine of the angle on one side. A missing bright order requires
both a peak and an envelope zero.

Light of wavelength λ passes through two identical slits of width a and center spacing
d. In the far field write s = sin θ. The interference factor peaks at order m, while the
single-slit envelope vanishes at nonzero order k. Can a nominal bright fringe land
exactly on an envelope zero? Work on the positive side of the pattern.

Model. ds = mλ, as = kλ

Scope. The Lean identities use real coefficients. For physical orders require integers m
and k, with k nonzero and 0 ≤ s ≤ 1. The central maximum at k = 0 is not an envelope
zero.
-/

namespace C36

/-!
Lemma 36.1. Eliminate the observation angle

Suppose ds = mλ and as = kλ at the same angle. Show that (am − dk)λ vanishes.

Proof. Multiply the bright-order equation by a and the dark-order equation by d. Both
left sides are ads. Subtract the equations and collect the common wavelength. This step
works even before imposing λ > 0.
-/
theorem removeAngle (a d s m k w : ℝ)
    (h : d*s = m*w) (g : a*s = k*w) :
    (a*m-d*k)*w = 0 := by
  nlinarith [congrArg (a * ·) h, congrArg (d * ·) g]

/-!
Theorem 36.1. A spacing of three slit widths

Let d = 3a with a, λ > 0. At any coincidence of the two equations, prove m = 3k.

Proof. Apply the lemma and cancel λ. Substitute the spacing to obtain a(m − 3k) = 0.
Since the slit has positive width, only m − 3k can vanish. Restricting the real
coefficients to integer orders gives the missing-order rule.
-/
theorem thirdOrder (a s m k w : ℝ) (ha : 0 < a)
    (hw : 0 < w) (h : 3*a*s = m*w) (g : a*s = k*w) :
    m = 3*k := by
  have h0 := removeAngle a (3*a) s m k w h g
  have h1 := (mul_eq_zero.mp h0).resolve_right hw.ne'
  apply mul_left_cancel₀ ha.ne'
  linarith

/-!
Example 36.1. An actual coincidence

Use a = 2 μm, d = 6 μm and λ = 0.5 μm. Verify that at s = 1/4 the first envelope zero
suppresses the third interference order.

Solution. The path difference across one slit is 2/4 = 0.5 μm, exactly one wavelength.
Between centers it is 6/4 = 1.5 μm, exactly three wavelengths.
-/
theorem overlap :
    (2:ℝ)*(1/4) = 1/2 ∧ (6:ℝ)*(1/4) = 3*(1/2) := by
  norm_num

/-!
Exercise 36.1. Reverse the implication

Given as = kλ, show algebraically that spacing d = ra puts the interference condition at
coefficient rk.

Hint. Multiply the equation for the single slit by the ratio of spacing to width. Is the
resulting coefficient an integer?

Solution. Multiply the envelope equation by r and regroup the products. The result gives
ds = (rk)λ. To interpret this as an interference peak, check separately that rk is an
integer.
-/
theorem recoverPeak (a s k w r : ℝ) (h : a*s = k*w) :
    (r*a)*s = (r*k)*w := by
  rw [mul_assoc, h, mul_assoc]

/-!
Exercise 36.2. When no zero fits

Suppose 0 < a < λ. Prove that the first envelope zero is inaccessible for every s ≤ 1.

Hint. What is the largest possible product of the width and a sine no larger than one?

Solution. Multiply s ≤ 1 by the positive width. This gives as ≤ a. The strict comparison
of width with wavelength now forces as < λ, excluding the required equality as = λ.
-/
theorem tooNarrow (a s w : ℝ) (ha : 0 < a)
    (haw : a < w) (hs : s ≤ 1) : a*s < w := by
  exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le hs) haw

end C36

/-!
## 37. What a Lorentz boost preserves

[Read chapter 37](books/Physics.pdf#page=120)

Reading note. An event has a position and a time. Measure time in units of length by
multiplying elapsed seconds by the speed of light. Then a right-moving light pulse obeys
x = t. A boost changes the coordinates assigned by inertial observers. The relative
velocity in light-speed units is b.

Two observers compare a pair of events on a line. Use t for the time separation
multiplied by the speed of light, so both t and the spatial separation x have units of
length. A boost with signed speed fraction b and positive factor g mixes these
coordinates. Which quadratic measurement survives the change of frame?

Model. T = g(t − bx), X = g(x − bt), g²(1 − b²) = 1

Scope. The identity needs only the normalization of g. Physical boosts choose g > 0 and
the magnitude of b < 1 so that clock orientation is preserved.
-/

namespace C37

/-!
Lemma 37.1. Cancel the mixed terms

Show that the unscaled transformation multiplies the difference t² − x² by 1 − b².

Proof. Each transformed square contributes a cross term −2btx. Subtracting the squares
cancels both terms. The remaining coefficients of t² and x² are opposites, so the
expression factors into a scale and the original interval.
-/
theorem bareBoost (t x b : ℝ) :
    (t-b*x)^2-(x-b*t)^2 = (1-b^2)*(t^2-x^2) := by
  ring

/-!
Theorem 37.1. Invariance of the interval

Given g²(1 − b²) = 1, prove T² − X² = t² − x² for every pair t, x.

Proof. Both squares acquire a common factor g². Pull it outside the subtraction and
apply the lemma. Group g² with 1 − b². The normalization turns their product into 1 and
leaves the original interval.
-/
theorem interval (t x b g : ℝ) (h : g^2*(1-b^2) = 1) :
    (g*(t-b*x))^2-(g*(x-b*t))^2 = t^2-x^2 := by
  rw [mul_pow, mul_pow g, ← mul_sub, bareBoost,
      ← mul_assoc, h, one_mul]

/-!
Example 37.1. The frame of a moving clock

Take t = 5 m, x = 3 m, b = 3/5 and g = 5/4. What coordinates does the boosted observer
record?

Solution. The spatial difference becomes zero because the boost follows the clock. The
transformed time coordinate is (5/4)(5 − 9/5) = 4 m. Dividing this length by the speed
of light gives the elapsed proper time.
-/
theorem clock :
    (5/4:ℝ)*(5-3/5*3) = 4 ∧ (5/4:ℝ)*(3-3/5*5) = 0 := by
  norm_num

/-!
Exercise 37.1. Follow a right-moving flash

A light pulse has x = t. Prove directly that the transformed coordinates satisfy X = T.

Hint. Compare the two transformed expressions after setting x equal to t. No square is
needed.

Solution. Substitute x = t in the two boost formulas. Both now read g(t − bt). This
preserves the direction of the null line and is stronger than checking only that the
interval vanishes.
-/
theorem flash (t x b g : ℝ) (h : x = t) :
    g*(x-b*t) = g*(t-b*x) := by rw [h]

/-!
Exercise 37.2. Recover the time coordinate

Apply the opposite boost to T and X with the same factor g. Verify that g(T + bX)
recovers t.

Hint. Expand the two terms inside the outer factor. Which two contributions contain x?

Solution. After substitution the terms involving x cancel. What remains is g²(1 − b²)t.
The same normalization responsible for interval invariance now restores the original
time coordinate.
-/
theorem recoverTime (t x b g : ℝ) (h : g^2*(1-b^2) = 1) :
    g*(g*(t-b*x)+b*(g*(x-b*t))) = t := by
  calc
    _ = (g^2*(1-b^2))*t := by ring
    _ = t := by rw [h, one_mul]

/-!
### Workshop 6 · Recover both coordinates

Take transformed coordinates T and X from the boost laws. Assuming g²(1 − b²) = 1, prove
that the boost with opposite velocity recovers the ordered pair (t,x).

Hint. Use the same factor g in both directions. Check each mixed term before invoking
normalization.

Solution. The first component expands to g²(t − bx + bx − b²t). The second expands to
g²(x − bt + bt − b²x). In each component the mixed terms cancel, leaving the original
coordinate multiplied by the same factor g²(1 − b²), which is one.
-/
theorem inversePair (t x b g T X : ℝ)
    (ht : T = g*(t-b*x)) (hx : X = g*(x-b*t))
    (h : g^2*(1-b^2) = 1) :
    g*(T+b*X) = t ∧ g*(X+b*T) = x := by
  rw [ht, hx]
  constructor
  · linarith [congrArg (· * t) h]
  · linarith [congrArg (· * x) h]

end C37

/-!
## 38. Reading a photoelectric graph

[Read chapter 38](books/Physics.pdf#page=124)

Reading note. A photon delivers energy hf at frequency f. A surface needs energy W to
release an electron. The largest remaining kinetic energy K is a linear function of
frequency where emission occurs. Fitting this line amounts to finding a slope and a
vertical intercept.

A photocathode emits electrons when individual photons supply enough energy to overcome
the surface work function W. Denote the incident frequency by f, Planck’s constant by h
and the largest emitted kinetic energy by K. Suppose two points on a graph of K against
f are known. Can we recover both the slope and the surface parameter from these data?

Model. K₁ = hf₁ − W, K₂ = hf₂ − W

Scope. Distinct frequencies guarantee a unique real line. Use data from the emitting
regime of one unchanged surface. A fitted negative kinetic energy lies outside this
model.
-/

namespace C38

/-!
Lemma 38.1. Eliminate the surface

For two measurements obeying the model, prove that the difference of the maximum kinetic
energies equals h times the frequency difference.

Proof. Subtract the first measurement from the second. The surface term appears once
with each sign and cancels. Factor h out of the remaining terms, preserving the order of
subtraction in both differences.
-/
theorem energyShift (a b x y h w : ℝ)
    (hx : x = h*a-w) (hy : y = h*b-w) :
    y-x = h*(b-a) := by
  rw [hx, hy]
  ring

/-!
Theorem 38.1. Two points identify the model

Suppose f₁ ≠ f₂. If two parameter pairs (h, W) and (g, V) fit the same measurements,
prove that h = g and W = V.

Proof. Apply the lemma to both fits. Their energy differences agree, so the slopes agree
after cancelling the nonzero frequency difference. Substitute this equality into the two
first-point equations to obtain W = V.
-/
theorem uniqueFit (a b x y h w g v : ℝ) (hne : a ≠ b)
    (hx : x = h*a-w) (hy : y = h*b-w)
    (gx : x = g*a-v) (gy : y = g*b-v) : h = g ∧ w = v := by
  have he := (energyShift a b x y h w hx hy).symm.trans
    (energyShift a b x y g v gx gy)
  have heq := mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) he
  rw [heq] at hx
  exact ⟨heq, by linarith⟩

/-!
Example 38.1. A work function in eV

Photons of energy 4.8 eV produce electrons with maximum kinetic energy 1.7 eV. What is
W?

Solution. Write the single-photon energy balance in eV and isolate W. Subtracting the
measured upper kinetic energy from the incident energy leaves 3.1 eV required to escape
the surface.
-/
theorem escapeCost (w : ℝ) (h : 17/10 = 48/10-w) :
    w = 31/10 := by linarith

/-!
Exercise 38.1. Find the slope directly

Derive an explicit formula for h from measurements at distinct frequencies.

Hint. Take a difference to remove the work function. What guarantees that you can
divide?

Solution. The lemma gives the equation y − x = h(b − a) for measured energies x and y.
Since b − a is nonzero, divide both sides by this difference to obtain h = (y − x)/(b −
a).
-/
theorem slope (a b x y h w : ℝ) (hne : a ≠ b)
    (hx : x = h*a-w) (hy : y = h*b-w) :
    h = (y-x)/(b-a) := by
  apply (eq_div_iff (sub_ne_zero.mpr hne.symm)).mpr
  exact (energyShift a b x y h w hx hy).symm

/-!
Exercise 38.2. A failed extrapolation

If the photon energy E is less than W, prove there exists no nonnegative kinetic energy
satisfying K = E − W.

Hint. Compare the sign forced by the energy balance with the sign allowed for kinetic
energy.

Solution. Suppose an emitted electron did have such an energy. The assumed strict
inequality would force K below zero by subtraction, contradicting nonnegativity. The
graph of emitted energies stops at the threshold.
-/
theorem belowThreshold (e w : ℝ) (h : e < w) :
    ¬ ∃ k : ℝ, 0 ≤ k ∧ k = e-w := by
  rintro ⟨k, hk, he⟩
  linarith

/-!
### Workshop 7 · Does a fitted line exist?

For real energies x and y measured at distinct frequencies a and b, construct real h and
W such that x = ha − W and y = hb − W. Which parts of the construction are model checks?

Hint. Fix the slope by subtracting the measurements. Force the first equation to hold by
choosing W.

Solution. Choose h = (y − x)/(b − a) and W = ha − x. Substitution gives ha − W = x. At b
the value is x + h(b − a) = y. This proves existence over the reals. Physical
interpretation still requires a positive slope, a physically admissible work function
and data in the emitting regime.
-/
theorem fitExists (a b x y : ℝ) (hne : a ≠ b) :
    ∃ h W : ℝ, x = h*a-W ∧ y = h*b-W := by
  let h := (y-x)/(b-a)
  have hs : h*(b-a) = y-x :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  exact ⟨h, h*a-x, by ring, by linarith⟩

end C38

/-!
## 39. The spacing of a quantum ladder

[Read chapter 39](books/Physics.pdf#page=128)

Reading note. Confinement selects standing waves. A string of length L accommodating n
half wavelengths has wavelength 2L/n. In the ideal well, momentum is inversely
proportional to wavelength and energy is proportional to momentum squared. This
motivates the assumed square law.

For a particle of mass M in a one-dimensional infinite square well of width L, the
energy unit is ε = h²/(8ML²), where h is Planck’s constant. At a positive integer level
n the energy is n²ε. We can study the allowed energy gaps exactly by counting units of ε
with natural numbers.

Model. Eₙ / ε = n², n = 1, 2, 3, …

Scope. The indices count stationary levels. The algebra below also holds at n = 0,
though the infinite well has no physical state at that index.
-/

namespace C39

/-!
Lemma 39.1. One step upward

For any natural n, show that adding 2n + 1 energy units to level n gives level n + 1.

Proof. Multiply n + 1 by itself. The square contributes n², the two cross products
contribute n each, and the final product is 1. Keeping the relation additive avoids any
ambiguity about subtraction on natural numbers.
-/
theorem nextLevel (n : ℕ) :
    (n+1)^2 = n^2+(2*n+1) := by ring

/-!
Theorem 39.1. Gaps grow at a constant rate

Prove that the gap from n + 1 to n + 2 exceeds the preceding gap by exactly two energy
units.

Proof. Rewrite the two upper levels with the lemma. Each subtraction now removes
precisely the base energy. The remaining expressions are 2(n + 1) + 1 and 2n + 1. Their
difference is 2.
-/
theorem gapGrowth (n : ℕ) :
    (n+2)^2-(n+1)^2 = ((n+1)^2-n^2)+2 := by
  have h (k : ℕ) : (k+1)^2-k^2 = 2*k+1 := by
    rw [nextLevel, Nat.add_sub_cancel_left]
  rw [h (n+1), h n]
  ring

/-!
Example 39.1. An absorption line

For ε = 2 meV, what energy difference separates n = 3 from n = 4?

Solution. The gap is 4² − 3² = 7 units, also given by 2 × 3 + 1. Multiplication by 2 meV
per unit gives a required energy transfer of 14 meV.
-/
theorem absorption : ((4:ℕ)^2-3^2)*2 = 14 := by decide

/-!
Exercise 39.1. Skip several levels

For a jump of k natural steps from n, prove that the required energy in units of ε is
k(2n + k).

Hint. To avoid truncated subtraction on natural numbers, write the larger square as the
smaller square plus a remainder.

Solution. Expand the upper square and collect all terms except n² into a product with k.
Once the lower energy appears as an explicit summand, cancel it. The formula includes
the zero-step case.
-/
theorem jump (n k : ℕ) :
    (n+k)^2-n^2 = k*(2*n+k) := by
  have h : (n+k)^2 = n^2+k*(2*n+k) := by ring
  rw [h, Nat.add_sub_cancel_left]

/-!
Exercise 39.2. Can two adjacent gaps agree?

Suppose the steps above indices m and n have equal energies. Prove that the indices
coincide.

Hint. Express each one-step gap as a linear function of its lower index.

Solution. Use the jump formula at k = 1 to express both gaps as odd numbers. Equality
then reads 2m + 1 = 2n + 1. Removing one and cancelling the common factor gives m = n.
-/
theorem uniqueStep (m n : ℕ)
    (h : (m+1)^2-m^2 = (n+1)^2-n^2) : m = n := by
  rw [jump, jump, one_mul, one_mul] at h
  omega

end C39

/-!
## 40. Three electrons and two spin states

[Read chapter 40](books/Physics.pdf#page=131)

Reading note. A spatial level in this model offers two spin choices. Exclusion allows at
most one electron per combined spatial and spin state. In an ordered triple, the extreme
indices agree exactly when all three do. Requiring a smaller first than last index
encodes this restriction.

Place three noninteracting electrons in the one-dimensional well of Chapter 39. Order
their positive spatial indices a ≤ b ≤ c. At each index the spin offers two distinct
states. Pauli exclusion therefore forbids a = c, since the ordering would put all three
into one spatial level. How does this restriction change the least possible total
energy?

Model. E / ε = a² + b² + c², 1 ≤ a ≤ b ≤ c, a < c

Scope. Different levels may carry the same spin. Two electrons sharing a spatial level
must occupy opposite spin states. Spin-dependent energy shifts are excluded from this
model.
-/

namespace C40

/-!
Lemma 40.1. The third electron

For natural indices satisfying 1 ≤ a and a < c, prove that the third electron
contributes at least four energy units.

Proof. The strict step between natural indices means c ≥ a + 1, hence c ≥ 2. Multiply
this inequality by itself using nonnegativity to obtain c² ≥ 4. The middle index plays
no role in this estimate.
-/
theorem topEnergy (a c : ℕ) (ha : 1 ≤ a) (hc : a < c) :
    4 ≤ c^2 := by
  have h : 2 ≤ c := by omega
  nlinarith

/-!
Theorem 40.1. A lower bound for the ground state

For three ordered positive natural indices with a < c, prove that the total energy is at
least 6ε.

Proof. The lemma bounds the last contribution by four units from below. Both a and b are
at least one, so each of their squares supplies at least one more unit. Adding gives 1 +
1 + 4 = 6.
-/
theorem groundBound (a b c : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) (_hbc : b ≤ c) (hc : a < c) :
    6 ≤ a^2+b^2+c^2 := by
  have hb := ha.trans hab
  have h1 : 1 ≤ a^2 := by nlinarith
  have h2 : 1 ≤ b^2 := by nlinarith
  have h3 := topEnergy a c ha hc
  omega

/-!
Example 40.1. Attaining the bound

Exhibit an allowed configuration with total energy 6ε.

Solution. Put two electrons of opposite spin in level 1 and a third in level 2. The
ordered indices (1, 1, 2) satisfy the exclusion restriction. Their squared indices add
to six, so the lower bound is attained.
-/
theorem groundWitness :
    (1:ℕ) < 2 ∧ (1:ℕ)^2+1^2+2^2 = 6 := by decide

/-!
Exercise 40.1. A promotion

Promote one electron from level 1 to level 2, leaving the other two in place. What extra
energy is required?

Hint. Write the ordered configurations before and after the move. Cancel the unchanged
contributions.

Solution. The new level-2 electron can occupy the previously empty spin state there. The
final configuration (1, 2, 2) costs nine units. Subtract the initial six units to obtain
an increase of 3ε.
-/
theorem promotion :
    ((1:ℕ)^2+2^2+2^2)-(1^2+1^2+2^2) = 3 := by decide

/-!
Exercise 40.2. Exclude another ground pattern

Prove that if the ordered middle index b is at least two, the energy is at least 9ε.

Hint. Use the order to bound the last two indices separately, then square those lower
bounds.

Solution. The top index c is at least b, hence also at least two. The last two squares
each contribute at least four units, and a contributes at least one. Their sum exceeds
the ground energy.
-/
theorem highMiddle (a b c : ℕ)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hbc : b ≤ c) :
    9 ≤ a^2+b^2+c^2 := by
  have hc := hb.trans hbc
  nlinarith

end C40

/-!
## 41. Occupancy around the Fermi level

[Read chapter 41](books/Physics.pdf#page=134)

Reading note. Occupation is the probability that a single state is filled. The Fermi
level μ is the central energy of this model. Opposite offsets change the sign in an
exponential weight, and exponentials of opposite arguments multiply to one. We take that
reciprocal relation as input.

At positive temperature T, the Fermi–Dirac occupation probability for a state at energy
E is 1/(1 + r), where r = exp((E − μ)/(kT)), μ is the chemical potential and k is
Boltzmann’s constant. Reflection about μ replaces the exponent by its negative. Take the
resulting reciprocal relation for the two positive weights r and s as our model input.

Model. rs = 1, P = 1/(1 + r), Q = 1/(1 + s)

Scope. The symmetry concerns occupation probabilities per state. The number of available
states in equal energy windows may differ on the two sides of μ.
-/

namespace C41

/-!
Lemma 41.1. Rewrite the reflected probability

For positive r and s with rs = 1, prove 1/(1 + s) = r/(1 + r).

Proof. Both denominators are positive. Cross multiplication reduces the proposed
identity to 1 + r = r(1 + s). Expanding the right side gives r + rs, and the product
condition supplies the missing 1.
-/
theorem reflectWeight (r s : ℝ) (hr : 0 < r)
    (hs : 0 < s) (h : r*s = 1) :
    1/(1+s) = r/(1+r) := by
  apply (div_eq_div_iff (by linarith) (by linarith)).mpr
  linarith

/-!
Theorem 41.1. Complementary occupations

Assuming positive reciprocal weights, show that the occupation probabilities at opposite
offsets from μ sum to exactly one.

Proof. Apply the lemma to put both probabilities over 1 + r. Their numerators are 1 and
r. The sum of the numerators equals the denominator, which is positive and can therefore
be cancelled.
-/
theorem complementary (r s : ℝ) (hr : 0 < r)
    (hs : 0 < s) (h : r*s = 1) :
    1/(1+r)+1/(1+s) = 1 := by
  rw [reflectWeight r s hr hs h, ← add_div, div_self]
  linarith

/-!
Example 41.1. A pair of energy states

A state above μ has weight r = 9. Find the occupation probabilities for it and for a
state equally far below μ.

Solution. The first denominator is 10, so the upper probability is 0.1. The reflected
weight is 1/9, giving the lower probability 1/(1 + 1/9) = 0.9. Both are dimensionless.
-/
theorem pair :
    (1:ℝ)/(1+9) = 1/10 ∧ (1:ℝ)/(1+1/9) = 9/10 := by
  norm_num

/-!
Exercise 41.1. Which side is more occupied?

Compare the occupations for two strictly ordered positive weights r < s.

Hint. Compare the positive denominators first. Which way does taking a reciprocal move
the inequality?

Solution. Adding 1 preserves their strict order and keeps both denominators positive.
Taking reciprocals reverses the order. The larger weight therefore corresponds to a
smaller occupation probability.
-/
theorem lessOccupied (r s : ℝ) (hr : 0 < r) (h : r < s) :
    1/(1+s) < 1/(1+r) := by
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

/-!
Exercise 41.2. Recover the midpoint

If a positive weight gives occupation probability 1/2, show it must equal one.

Hint. If the numerator is one, what denominator gives the requested probability?

Solution. The equation 1/(1 + r) = 1/2 has positive denominators. Clearing them gives 2
= 1 + r, so r = 1. This agrees with the exponential of zero at E = μ.
-/
theorem halfWeight (r : ℝ) (hr : 0 < r)
    (h : 1/(1+r) = 1/2) : r = 1 := by
  have he := (div_eq_iff (by linarith : 1+r ≠ 0)).mp h
  linarith

end C41

/-!
## 42. Counting half-lives by induction

[Read chapter 42](books/Physics.pdf#page=137)

Reading note. A becquerel is one expected decay per second. A half-life is the interval
in which mean activity falls to half its initial value. Count complete intervals with
natural numbers starting at zero. Induction extends the one-step rule to every finite
count.

A sealed sample contains one radioactive species with no replenishment. Let A(n) be its
expected activity in becquerels after n complete half-lives. Treat the halving rule as a
recurrence on natural numbers with real values. The question is whether a single
relation between neighbors determines the activity arbitrarily far into the future.

Model. A(n + 1) = A(n)/2, n = 0, 1, 2, …

Scope. Activity is a mean decay rate. Individual detector counts fluctuate, so a
sequence of short counting windows need not obey the exact recurrence.
-/

namespace C42

/-!
Lemma 42.1. Rescale one step

If y = x/2, show that multiplying y by 2 raised to n + 1 gives the same value as
multiplying x by 2 raised to n.

Proof. Write the higher power as the lower power times two and replace y by x/2.
Associativity puts the extra factor of two next to the denominator, where they cancel.
-/
theorem scaledStep (x y : ℝ) (n : ℕ) (h : y = x/2) :
    2^(n+1)*y = 2^n*x := by
  rw [pow_succ, h]
  ring

/-!
Theorem 42.1. The conserved scaled activity

For every real sequence obeying the halving rule at every natural step, prove 2ⁿA(n) =
A(0) for all n.

Proof. At zero the scaling factor is one. Assume the assertion at n. The lemma converts
the next scaled activity into the current one. The induction hypothesis identifies that
value with the initial activity, completing the induction.
-/
theorem scaledActivity (A : ℕ → ℝ)
    (h : ∀ n, A (n+1) = A n/2) (n : ℕ) :
    2^n*A n = A 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    exact (scaledStep (A k) (A (k+1)) k (h k)).trans ih

/-!
Example 42.1. After four half-lives

A sample initially registers a mean activity of 720 Bq. What mean rate remains after
four complete half-lives?

Solution. Four halvings correspond to the divisor 2⁴ = 16. The invariant gives 16A(4) =
720 Bq. Dividing by sixteen leaves an activity of 45 Bq.
-/
theorem fourSteps (A : ℕ → ℝ)
    (h : ∀ n, A (n+1) = A n/2) (h0 : A 0 = 720) :
    A 4 = 45 := by
  have he := scaledActivity A h 4
  norm_num at he
  linarith

/-!
Exercise 42.1. Recover a starting activity

An ideal sample has mean activity 13 Bq after three half-lives. Determine the original
activity.

Hint. Restore one factor of two for each completed interval. Which direction in time are
you going?

Solution. Run the scaling relation backward. Three factors of two restore the original
rate, giving 8 × 13 = 104 Bq. This computation uses the measured activity as a mean
value.
-/
theorem original (A : ℕ → ℝ)
    (h : ∀ n, A (n+1) = A n/2) (h3 : A 3 = 13) :
    A 0 = 104 := by
  rw [← scaledActivity A h 3, h3]
  norm_num

/-!
Exercise 42.2. A unique decay curve

Two sequences start at the same activity and both obey the recurrence. Prove that they
agree at every index.

Hint. Compare the two scaled sequences at an arbitrary common index. Can their common
scale vanish?

Solution. At a fixed n, multiplication by 2ⁿ sends both activities to their common
initial value. Since this multiplier is nonzero, cancel it. The argument works for
arbitrary n.
-/
theorem uniqueDecay (A B : ℕ → ℝ) (he : A 0 = B 0)
    (ha : ∀ n, A (n+1) = A n/2)
    (hb : ∀ n, B (n+1) = B n/2) (n : ℕ) : A n = B n := by
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0))
  rw [scaledActivity A ha, scaledActivity B hb, he]

end C42

/-!
## 43. Binding energy after a split

[Read chapter 43](books/Physics.pdf#page=140)

Reading note. Binding energy is the energy needed to separate a bound nucleus into its
constituents. Greater binding means a lower energy state. Multiply each mean binding
energy by its nucleon count before taking the difference. Free neutrons contribute to
the initial count alone.

Consider a fission model in which a compound nucleus produces fragments of mass numbers
a and b together with r free neutrons. The initial mass number is a + b + r. Write u for
the initial mean binding energy per nucleon and v, w for the fragment means. With proton
and neutron totals conserved, the gain in binding energy gives the release Q.

Model. Q = av + bw − (a + b + r)u

Scope. A free neutron contributes no nuclear binding energy. The model uses mean binding
values and ignores later radioactive decays of the fragments.
-/

namespace C43

/-!
Lemma 43.1. Account for the free neutrons

Express Q as the sum of two fragment gains relative to u, less a correction for unbound
neutrons.

Proof. Expand the initial binding term into au, bu and ru. Group the first two with
their respective final fragment energies. The final state has no positive binding term
to offset ru, so the correction is negative.
-/
theorem gains (a b r u v w : ℝ) :
    a*v+b*w-(a+b+r)*u = a*(v-u)+b*(w-u)-r*u := by
  ring

/-!
Theorem 43.1. A sufficient condition for release

Suppose a, b ≥ 0 and both fragment means exceed or equal u + d. If (a + b)d > ru, prove
Q > 0.

Proof. The lemma separates the fragment gains. Multiplying the two lower bounds by their
nonnegative fragment sizes yields gains of at least ad and bd. Their sum strictly
exceeds the neutron correction by hypothesis.
-/
theorem release (a b r u v w d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : u+d ≤ v)
    (hw : u+d ≤ w) (h : r*u < (a+b)*d) :
    0 < a*v+b*w-(a+b+r)*u := by
  rw [gains]
  nlinarith [mul_le_mul_of_nonneg_left hv ha,
    mul_le_mul_of_nonneg_left hw hb]

/-!
Example 43.1. An illustrative energy budget

Use a = 100, b = 134, r = 2 and mean energies u = 7.6, v = 8.5, w = 8.4 in MeV per
nucleon. Estimate Q.

Solution. The fragment gains are 100 × 0.9 = 90 MeV and 134 × 0.8 = 107.2 MeV. Deduct
15.2 MeV for the two neutrons, leaving 182 MeV.
-/
theorem splitBudget :
    (100:ℝ)*(85/10)+134*(84/10)-236*(76/10) = 182 := by
  norm_num

/-!
Exercise 43.1. Equal fragment means

If the fragments have the same mean v, prove that their combined contribution to Q
depends on a and b only through their sum.

Hint. Collect the terms multiplying the common final mean before subtracting the
original binding.

Solution. Factor v out of av + bv and u out of the corresponding initial terms. The
difference is (a + b)(v − u) − ru, which contains no separate dependence on the two
fragment sizes.
-/
theorem equalMeans (a b r u v : ℝ) :
    a*v+b*v-(a+b+r)*u = (a+b)*(v-u)-r*u := by
  ring

/-!
Exercise 43.2. A borderline gain

Assume the two fragment means both equal v and that (a + b)(v − u) = ru. How much energy
does the model release?

Hint. Use the equal-means expression and identify two quantities of the same size with
opposite signs.

Solution. The equal-means formula leaves precisely the fragment gain less the neutron
correction. The given equality makes them cancel. This identifies the break-even
condition Q = 0.
-/
theorem balance (a b r u v : ℝ)
    (h : (a+b)*(v-u) = r*u) :
    a*v+b*v-(a+b+r)*u = 0 := by
  rw [equalMeans, h, sub_self]

end C43

/-!
## 44. Counting quarks from charge

[Read chapter 44](books/Physics.pdf#page=143)

Reading note. Use the elementary charge as one unit. An up quark contributes two thirds
and a down or strange quark contributes minus one third. Multiplying the charge relation
by three avoids fractions. The problem is to reconstruct three nonnegative integers from
the two measured quantum numbers and the total count.

Restrict attention to baryons with three valence quarks of flavors up, down and strange.
Let u, d and s count those flavors. In units of the positive elementary charge, an up
quark contributes 2/3 and each other flavor contributes −1/3. Multiply the charge
equation by three so that the entire inference can be done over integers.

Model. u + d + s = 3, 3Q = 2u − d − s

Scope. Strangeness is S = −s in this model. Quark counts alone leave spin and internal
excitation unspecified, so several particles can have the same flavor counts.
-/

namespace C44

/-!
Lemma 44.1. Charge counts up quarks

For integer counts totaling three, prove that the charge equation implies Q = u − 1.

Proof. The total gives d + s = 3 − u. Replace the two negative contributions in the
charge equation to obtain 3Q = 3u − 3. Cancelling three gives the result even before one
requires nonnegative counts.
-/
theorem upCount (u d s q : ℤ)
    (ht : u+d+s = 3) (hq : 3*q = 2*u-d-s) :
    q = u-1 := by omega

/-!
Theorem 44.1. Reconstruct the flavor counts

Given total three, charge Q and strangeness S = −s, prove the unique formulas u = Q + 1,
d = 2 − Q + S and s = −S.

Proof. Solve the lemma for u and negate S to recover s. Subtract these two counts from
three to obtain d. Thus any composition meeting the measurements has the displayed
values.
-/
theorem reconstruct (u d s q z : ℤ)
    (ht : u+d+s = 3) (hq : 3*q = 2*u-d-s) (hz : z = -s) :
    u = q+1 ∧ d = 2-q+z ∧ s = -z := by
  have hu := upCount u d s q ht hq
  omega

/-!
Example 44.1. A neutral strange baryon

A baryon in this model has Q = 0 and S = −1. Find its three valence counts.

Solution. Neutrality forces u = 1. The single unit of negative strangeness gives s = 1,
leaving one down quark to complete the triple. The quark charges 2/3, −1/3 and −1/3 sum
to zero.
-/
theorem neutral (u d s : ℤ) (ht : u+d+s = 3)
    (hq : 0 = 2*u-d-s) (hz : -1 = -s) :
    u = 1 ∧ d = 1 ∧ s = 1 := by omega

/-!
Exercise 44.1. The charge range

For nonnegative integer counts satisfying the model, show that Q lies between −1 and 2
inclusive.

Hint. Bound the up count using the total of three. Translate that interval using the
charge identity.

Solution. There are at least zero and at most three up quarks because the other two
counts are nonnegative. Subtracting one from both bounds and applying the charge lemma
gives the stated interval.
-/
theorem chargeBounds (u d s q : ℤ) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hs : 0 ≤ s)
    (ht : u+d+s = 3) (hq : 3*q = 2*u-d-s) :
    -1 ≤ q ∧ q ≤ 2 := by
  have h := upCount u d s q ht hq
  omega

/-!
Exercise 44.2. When do measurements fit?

For integers Q and S, prove that Q ≥ −1, S ≤ 0 and Q ≤ 2 + S suffice for an integer
composition with three nonnegative counts.

Hint. Try the three explicit reconstruction formulas as witnesses. Check each sign
before verifying the equalities.

Solution. Use the reconstructed counts as witnesses. The first inequality gives u ≥ 0,
the second gives s ≥ 0 and the third gives d ≥ 0. Substitution verifies the count,
charge and strangeness equations. This is a feasibility test for the counting model.
-/
theorem feasible (q z : ℤ) (hq : -1 ≤ q)
    (hz : z ≤ 0) (hd : q ≤ 2+z) :
    ∃ u d s : ℤ, 0 ≤ u ∧ 0 ≤ d ∧ 0 ≤ s ∧ u+d+s = 3 ∧
      3*q = 2*u-d-s ∧ z = -s := by
  exact ⟨q+1, 2-q+z, -z, by omega⟩

end C44

/-!
## 45. From a trajectory to a tangent

[Read chapter 45](books/Physics.pdf#page=146)

Reading note. The derivative at t is the limit of the change in position divided by the
elapsed time as that time tends to zero through nonzero values. A constant has
derivative zero. The power rule sends s² to 2s. A physical forward exposure uses h > 0,
though the algebra allows either sign.

Two gates measure an average velocity. To recover the velocity at a single instant we
need a limit. Write x(t) = ut + bt² for motion from the origin. Here b has the
dimensions of acceleration. In Lean, HasDerivAt f d t certifies that f has derivative d
at t, including the existence of that derivative.

Model. x′(t) = u + 2bt, x″(t) = 2b

Scope. Taking a derivative is a mathematical operation on the chosen smooth trajectory.
Finitely many measurements alone cannot certify that this quadratic describes the path
between the gates.
-/

namespace LabA

/-!
Lemma 45.1. A scaled square

For all real b and t, the function s ↦ bs² has derivative 2bt at t.

Proof. The identity function has derivative one. The power rule gives the derivative of
its square as 2t. The constant multiple rule multiplies that answer by b. Reordering the
factors gives the displayed derivative.
-/
theorem scaledSquare (b t : ℝ) :
    HasDerivAt (fun s => b*s^2) (2*b*t) t := by
  have h := ((hasDerivAt_id' t).fun_pow 2).const_mul b
  convert h using 1
  norm_num
  ring

/-!
Theorem 45.1. Recover the instantaneous velocity

For every u, b and t the function s ↦ us + bs² has derivative u + 2bt at t.

Proof. The derivative of the linear term is u. Apply the lemma to the quadratic term at
the same instant, then use the sum rule. No small but finite time increment is
substituted for a limit.
-/
theorem tangent (u b t : ℝ) :
    HasDerivAt (fun s => u*s+b*s^2) (u+2*b*t) t := by
  have h : HasDerivAt (fun s : ℝ => u*s) u t := by
    simpa using (hasDerivAt_id' t).const_mul u
  exact h.add (scaledSquare b t)

/-!
Example 45.1. A momentary stop

A test body moves along x(t) = 12t − 3t² in SI units. Prove that the derivative at 2 s
vanishes.

Solution. Use the tangent theorem with u = 12 and b = −3. At 2 s the derivative is 12 +
2 × (−3) × 2 = 0 m/s. A vanishing velocity at a single time is compatible with
acceleration.
-/
theorem stop :
    HasDerivAt (fun s : ℝ => 12*s+(-3)*s^2) 0 2 := by
  convert tangent 12 (-3) 2 using 1
  norm_num

/-!
Exercise 45.1. A second derivative

Prove that the velocity function s ↦ u + 2bs has derivative 2b for every t.

Hint. Separate the constant term from the multiple of the identity function.

Solution. The constant u has zero derivative. The remaining term is linear with slope
2b. This explains the familiar coefficient of one half when the position formula is
written in terms of acceleration.
-/
theorem acceleration (u b t : ℝ) :
    HasDerivAt (fun s => u+2*b*s) (2*b) t := by
  simpa using ((hasDerivAt_id' t).const_mul (2*b)).const_add u

/-!
Exercise 45.2. A finite camera exposure

For h ≠ 0, compute the difference quotient over the interval from t to t + h, including
its exact error relative to the tangent.

Hint. Take the difference before dividing. Separate the term linear in the step from the
quadratic remainder.

Solution. Expand the quadratic and cancel the repeated terms. The numerator becomes
h(u + 2bt + bh). Cancel h. The remaining error bh is first order in the exposure length.
-/
theorem exposure (u b t h : ℝ) (hh : h ≠ 0) :
    (u*(t+h)+b*(t+h)^2-(u*t+b*t^2))/h =
    (u+2*b*t)+b*h := by
  field_simp
  ring

end LabA

/-!
## 46. Why oscillator energy stays fixed

[Read chapter 46](books/Physics.pdf#page=149)

Reading note. A first integral is a quantity that stays constant along a solution.
Differentiate the proposed energy with the chain rule. If its derivative is zero
everywhere between any two times, the mean value theorem gives zero change between them.
The oscillator laws supply the needed derivatives.

For a unit mass on an ideal spring, suppose differentiable functions x and v satisfy x′
= v and v′ = −kx at all times. Chapter 8 assumed a conserved energy. Here we derive it
from these equations. We use twice the mechanical energy so that the factors of one half
never enter the differentiation.

Model. E(t) = v(t)² + kx(t)², E′(t) = 0

Scope. The derivative argument requires the motion laws throughout the interval of
interest. A derivative that vanishes at a single turning point cannot justify
conservation over a whole trajectory.
-/

namespace LabB

/-!
Lemma 46.1. Cancellation of power

If the two motion laws hold at t, then the doubled energy has derivative zero at t.

Proof. The product rule differentiates v² to (−kx)v + v(−kx). It differentiates kx² to
k(vx + xv). The two contributions cancel exactly, even when either position or velocity
is zero.
-/
theorem energyRate (x v : ℝ → ℝ) (k t : ℝ)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-k*x t) t) :
    HasDerivAt (fun s => v s*v s+k*(x s*x s)) 0 t := by
  have h := (hv.mul hv).add ((hx.mul hx).const_mul k)
  convert h using 1
  ring

/-!
Theorem 46.1. A first integral

If both laws hold for every real time, the doubled energy has equal values at any times
a and b.

Proof. Use the lemma at each time. It supplies both differentiability and the value zero
for the derivative. The mean value theorem then implies constancy on the real line.
Compare the chosen endpoints.
-/
theorem conserve (x v : ℝ → ℝ) (k a b : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-k*x t) t) :
    v a*v a+k*(x a*x a) = v b*v b+k*(x b*x b) := by
  have h := fun t => energyRate x v k t (hx t) (hv t)
  exact is_const_of_deriv_eq_zero
    (fun t => (h t).differentiableAt) (fun t => (h t).deriv) a b

/-!
Example 46.1. A circular orbit in phase space

In dimensionless coordinates with k = 1, check that x(t) = sin t, v(t) = cos t has
doubled energy one at every time.

Solution. Substitute the two functions. The energy is cos² t + sin² t. Rearrange its
terms and apply the trigonometric identity for a point on the unit circle.
-/
theorem unitEnergy (t : ℝ) :
    Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
  rw [add_comm, Real.sin_sq_add_cos_sq]

/-!
Exercise 46.1. Check the two motion laws

Prove the derivative relations for the sine and cosine trajectory just used, for all
real t.

Hint. Differentiate each proposed function separately. Compare the second derivative
relation with stiffness one.

Solution. Differentiate the position to get cosine, the proposed velocity. Differentiate
cosine to get negative sine, the required restoring acceleration. This certifies the
trajectory itself as a solution.
-/
theorem orbit (t : ℝ) :
    HasDerivAt Real.sin (Real.cos t) t ∧
    HasDerivAt Real.cos (-Real.sin t) t :=
  ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩

/-!
Exercise 46.2. Introduce linear drag

Suppose x′ = v and v′ = −kx − dv hold at t. Derive the new rate of change of doubled
energy.

Hint. Only the derivative of velocity changes. Keep the extra term when differentiating
the square.

Solution. The spring terms still cancel. The two differentiated velocity factors each
contribute −dv². The result is −2dv². A positive drag coefficient therefore drains
energy during motion.
-/
theorem dragRate (x v : ℝ → ℝ) (k d t : ℝ)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-k*x t-d*v t) t) :
    HasDerivAt (fun s => v s*v s+k*(x s*x s))
      (-2*d*(v t)^2) t := by
  have h := (hv.mul hv).add ((hx.mul hx).const_mul k)
  convert h using 1
  ring

end LabB

/-!
## 47. One decay law, one trajectory

[Read chapter 47](books/Physics.pdf#page=152)

Reading note. An integrating factor multiplies a differential equation so the product
rule combines two terms into a single derivative. Here exp(kt) has derivative k exp(kt).
Its growth offsets the loss in q. Because the exponential is positive, recovering q
never requires division by the population.

A discharging capacitor and the expected population of an unstable species share an
equation. Write q′ = −kq, with constant rate k > 0. Instead of dividing by q, multiply
the unknown function by exp(kt). This technique also handles zero initial data. The
formal model uses a differentiable extension to all real times.

Model. q(t) exp(kt) = q(0), q(t) = q(0) exp(−kt)

Scope. The population equation describes a continuous mean. A single observed sample has
an integer count with random jumps. The differential equation does not specify those
individual jumps.
-/

namespace LabC

/-!
Lemma 47.1. An integrating factor

If q′(t) = −kq(t), then the product of q with the function s ↦ exp(ks) has derivative
zero at t.

Proof. The exponential contributes derivative k exp(kt). The product rule combines this
with −kq(t) exp(kt). Their sum vanishes. No division by the initial or current amount
occurs.
-/
theorem weightedRate (q : ℝ → ℝ) (k t : ℝ)
    (h : HasDerivAt q (-k*q t) t) :
    HasDerivAt (fun s => q s*Real.exp (k*s)) 0 t := by
  have he := ((hasDerivAt_id' t).const_mul k).exp
  convert h.mul he using 1
  ring

/-!
Theorem 47.1. Every solution is exponential

For constant k, if the differential equation holds at every real t, then q(t) = q(0)
exp(−kt) for every t.

Proof. The lemma and the mean value theorem make the weighted product constant. Its
value at zero is q(0). Divide by the strictly positive exponential, then use the
identity exp(−x) = 1/exp(x).
-/
theorem decay (q : ℝ → ℝ) (k t : ℝ)
    (h : ∀ s, HasDerivAt q (-k*q s) s) :
    q t = q 0*Real.exp (-(k*t)) := by
  have a := fun s => weightedRate q k s (h s)
  have e := is_const_of_deriv_eq_zero
    (fun s => (a s).differentiableAt) (fun s => (a s).deriv) t 0
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (eq_div_iff (Real.exp_pos _).ne').mpr
  simpa using e

/-!
Example 47.1. One half remains

A capacitor starts with 18 μC. Evaluate the predicted charge when the dimensionless
elapsed time kt equals log 2, using the natural logarithm.

Solution. Exponentiating log 2 gives 2. Negating the exponent gives its reciprocal, so
18 μC is multiplied by one half. The remaining charge is 9 μC.
-/
theorem halfCharge :
    18 * Real.exp (-(Real.log 2)) = 9 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-!
Exercise 47.1. Existence by direct substitution

For arbitrary initial scale A, verify that s ↦ A exp(−ks) satisfies the differential
equation at every t.

Hint. Differentiate the exponent first. Keep the initial scale outside the derivative.

Solution. The exponent has derivative −k. Differentiate the exponential using the chain
rule, multiply by A and regroup the constant factors. The answer is −k times the
proposed function itself.
-/
theorem solution (A k t : ℝ) :
    HasDerivAt (fun s => A*Real.exp (-(k*s)))
      (-k*(A*Real.exp (-(k*t)))) t := by
  have h := (((hasDerivAt_id' t).const_mul k).neg.exp).const_mul A
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-!
Exercise 47.2. Uniqueness without division by q

Two solutions q and r have the same rate and the same value at zero. Show that they
agree at any chosen time.

Hint. Use the explicit formula on each solution. Which two pieces of data determine its
value at a fixed time?

Solution. Apply the theorem once to each function. Their exponential factors coincide.
The equality of their initial values replaces the remaining coefficient, proving the
desired pointwise equality.
-/
theorem unique (q r : ℝ → ℝ) (k t : ℝ)
    (hq : ∀ s, HasDerivAt q (-k*q s) s)
    (hr : ∀ s, HasDerivAt r (-k*r s) s)
    (he : q 0 = r 0) : q t = r t := by
  rw [decay q k t hq, decay r k t hr, he]

end LabC

/-!
## 48. Travelling waves and smoothness

[Read chapter 48](books/Physics.pdf#page=155)

Reading note. A partial derivative varies one coordinate while holding the other fixed.
A detector at fixed x sees the profile argument decrease at rate c for c > 0. A spatial
scan at fixed time changes the argument at unit rate. Two applications of the chain rule
account for the squared speed.

Let f describe the shape of a pulse on an infinite string. The profile at time t is
u(x,t) = f(x − ct), with constant speed parameter c. Write g for the derivative of f and
h for the derivative of g. Hold one coordinate fixed at a time to interpret the partial
derivatives as ordinary derivatives in Lean.

Model. uₜ = −c g(x − ct), uₜₜ = c² uₓₓ

Scope. An arbitrary twice differentiable profile works on the whole line. A string fixed
at two ends imposes additional boundary conditions. A single travelling pulse need not
satisfy them.
-/

namespace LabD

/-!
Lemma 48.1. The time slice

If f has derivative g at every point, the time derivative of f(x − ct) at fixed x is −c
g(x − ct).

Proof. The inner affine function has derivative −c. Apply the chain rule to f at the
moving argument x − ct. The result is the product of the profile derivative with that
constant slope.
-/
theorem timeSlice (f g : ℝ → ℝ) (c x t : ℝ)
    (hf : ∀ z, HasDerivAt f (g z) z) :
    HasDerivAt (fun s => f (x-c*s)) (-c*g (x-c*t)) t := by
  have a := ((hasDerivAt_id' t).const_mul c).const_sub x
  convert (hf (x-c*t)).comp t a using 1
  · rfl
  · ring

/-!
Theorem 48.1. The wave equation

If f′ = g and g′ = h everywhere, the second time derivative of the travelling profile
equals c² times its second space derivative.

Proof. Apply the lemma first to f and then to g, acquiring two factors of −c. In the
space variable the inner slope is one, so two differentiations give h directly. Both
evaluations use the same argument.
-/
theorem wave (f g h : ℝ → ℝ) (c x t : ℝ)
    (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z, HasDerivAt g (h z) z) :
    deriv (deriv (fun s => f (x-c*s))) t =
    c^2 * deriv (deriv (fun y => f (y-c*t))) x := by
  have ht := funext (fun s => (timeSlice f g c x s hf).deriv)
  have hs := funext (fun y => ((hf (y-c*t)).comp y
    ((hasDerivAt_id' y).sub_const (c*t))).deriv)
  have hu := ((hg (x-c*t)).comp x
    ((hasDerivAt_id' x).sub_const (c*t))).deriv
  simp only [Function.comp_def, mul_one] at hs hu
  change deriv (fun y => f (y-c*t)) = (fun y => g (y-c*t)) at hs
  rw [ht, hs, hu, ((timeSlice g h c x t hg).const_mul (-c)).deriv]
  ring

/-!
Example 48.1. Following a crest

A crest initially at coordinate 2 m travels at 3 m/s. Which profile coordinate does the
detector at 14 m sample after 4 s?

Solution. Compute x − ct = 14 − 3 × 4 = 2 m. The signal at that detector equals the
original value at 2 m. The equality works for every profile, even a nonsmooth one.
-/
theorem detector (f : ℝ → ℝ) : f (14-3*4) = f 2 := by
  norm_num

/-!
Exercise 48.1. Move with the pulse

Show that for any shape f and any label a, the value along x = a + ct stays equal to
f(a).

Hint. Insert the detector path into the profile argument before using any property of
the shape.

Solution. Substitute the moving coordinate. Its displacement ct cancels the translation
in the argument. This is a geometric statement about translating a graph, so no
regularity assumption is needed.
-/
theorem ride (f : ℝ → ℝ) (a c t : ℝ) :
    f ((a+c*t)-c*t) = f a := by
  rw [add_sub_cancel_right]

/-!
Exercise 48.2. A sinusoidal profile

Verify the time derivative of sin(x − ct) by using the time-slice lemma, with phase
expressed in dimensionless coordinates.

Hint. Use the cosine as the derivative profile. Which factor comes from differentiating
the inside function?

Solution. The derivative of the sine profile is cosine. Substitute this derivative into
the lemma. The factor −c comes from holding x fixed as time increases. Changing
propagation direction reverses the sign of that factor.
-/
theorem sinePulse (c x t : ℝ) :
    HasDerivAt (fun s => Real.sin (x-c*s))
      (-c*Real.cos (x-c*t)) t :=
  timeSlice Real.sin Real.cos c x t Real.hasDerivAt_sin

/-!
### Workshop 8 · A detector moving with the pulse

Let the detector follow x(t) = a + ct. Show that its recorded signal has derivative zero
at every time even if f itself has no derivative.

Hint. Simplify the whole signal as a function before attempting to differentiate its
parts.

Solution. At every time s, the argument a + cs − cs equals a. The recorded function is
therefore constant with value f(a). The constant function has derivative zero
everywhere. Differentiating the profile first would impose an unnecessary smoothness
assumption.
-/
theorem movingDetector (f : ℝ → ℝ) (a c t : ℝ) :
    HasDerivAt (fun s => f ((a+c*s)-c*s)) 0 t := by
  simp only [add_sub_cancel_right]
  exact hasDerivAt_const t (f a)

end LabD

end MathBooks.Physics
