import Std

namespace MathBooks.Physics

/-!
# Physics in Lean 4

The models below use rational measurements. The proofs check algebraic
consequences of the assumptions in each model. Choosing a model and
testing it against observations remain separate tasks.

Year 1 · Semester 2 · 110 pages · [Open book](books/Physics.pdf#page=1)

 * [Reading the book · 2](books/Physics.pdf#page=2)
 * [Contents 1 · 3](books/Physics.pdf#page=3)
 * [Contents 2 · 4](books/Physics.pdf#page=4)
-/

/-!
## 1. Quantities and motion

[Read pages 5–13](books/Physics.pdf#page=5)

 * [01 What survives a change of units? · 6](books/Physics.pdf#page=6)
 * [02 Eliminating the clock · 8](books/Physics.pdf#page=8)
 * [03 The geometry of a force · 10](books/Physics.pdf#page=10)
 * [04 The longest level flight · 12](books/Physics.pdf#page=12)

When the timer fails in chapter 2, the light gates still provide two
velocities. Factor the difference of their squares. The first factor
comes from acceleration, the second from the area under the velocity
graph. This also handles a cart moving at constant velocity.
-/
theorem eliminateClock (u v t a s : Rat)
    (speed : v - u = a * t) (area : (v + u) * t = 2 * s) :
    v^2 - u^2 = 2 * a * s := by
  calc
    v^2 - u^2 = (v - u) * (v + u) := by grind
    _ = a * ((v + u) * t) := by rw [speed]; grind
    _ = 2 * a * s := by rw [area]; grind

/-!
The robot in chapter 3 can push along or across its displacement.
The squared dot product measures the first contribution. The squared
determinant accounts exactly for the rest.
-/
theorem dotArea (a b x y : Rat) :
    (a*x + b*y)^2 + (a*y - b*x)^2 = (a^2 + b^2) * (x^2 + y^2) := by
  grind

/-!
## 2. Forces, work and rotation

[Read pages 14–28](books/Physics.pdf#page=14)

 * [05 What the coupling transmits · 15](books/Physics.pdf#page=15)
 * [06 The threshold of slipping · 17](books/Physics.pdf#page=17)
 * [07 Work along a straight track · 19](books/Physics.pdf#page=19)
 * [08 Where motion must turn · 21](books/Physics.pdf#page=21)
 * [09 The cost of sticking together · 23](books/Physics.pdf#page=23)
 * [10 Which axis minimizes inertia? · 25](books/Physics.pdf#page=25)
 * [11 Why a skater speeds up · 27](books/Physics.pdf#page=27)

In chapter 7, double both sides of the work and energy relation. The
kinematic term then matches the result from the gates exactly. The mass
is constant throughout the displacement.
-/
theorem doubleWork (u v t a s m F : Rat)
    (speed : v - u = a * t) (area : (v + u) * t = 2 * s) (force : F = m * a) :
    2 * F * s = m * v^2 - m * u^2 := by
  have kin := eliminateClock u v t a s speed area
  calc
    2 * F * s = m * (2 * a * s) := by rw [force]; grind
    _ = m * v^2 - m * u^2 := by rw [← kin]; grind

/-!
In chapter 9 the carts lock together. Multiply the energy difference
by the combined mass so that the conserved momentum appears as a square.
The remaining term depends on relative speed alone.
-/
theorem collision (m n u v w : Rat) (momentum : (m+n)*w = m*u+n*v) :
    (m+n) * (m*u^2 + n*v^2 - (m+n)*w^2) = m*n*(u-v)^2 := by
  calc
    _ = (m+n) * (m*u^2 + n*v^2) - ((m+n)*w)^2 := by grind
    _ = _ := by rw [momentum]; grind

/-!
## 3. Matter and waves

[Read pages 29–41](books/Physics.pdf#page=29)

 * [12 Can two torque tests replace a scale? · 30](books/Physics.pdf#page=30)
 * [13 Why a higher orbit costs energy · 32](books/Physics.pdf#page=32)
 * [14 A pressure gauge in a narrow pipe · 34](books/Physics.pdf#page=34)
 * [15 A rotation in oscillator coordinates · 36](books/Physics.pdf#page=36)
 * [16 Tracking a pulse on a grid · 38](books/Physics.pdf#page=38)
 * [17 Finding speed from a passing tone · 40](books/Physics.pdf#page=40)

The oscillator in chapter 15 rotates a point with coordinates displacement
and scaled velocity. Reuse the identity from chapter 3. The only property
of the phase coefficients needed here is that they lie on the unit circle.
-/
theorem oscillator (c s x y : Rat) (unit : c^2 + s^2 = 1) :
    (c*x + s*y)^2 + (c*y - s*x)^2 = x^2 + y^2 := by
  rw [dotArea, unit, Rat.one_mul]

/-!
## 4. Heat and electricity

[Read pages 42–58](books/Physics.pdf#page=42)

 * [18 Heat exchange as a weighted mean · 43](books/Physics.pdf#page=43)
 * [19 Which molecular speed matters? · 45](books/Physics.pdf#page=45)
 * [20 The cost of rejected heat · 47](books/Physics.pdf#page=47)
 * [21 How should two charges share a total? · 49](books/Physics.pdf#page=49)
 * [22 An exact field for a finite dipole · 51](books/Physics.pdf#page=51)
 * [23 A sphere with charge throughout · 53](books/Physics.pdf#page=53)
 * [24 Can a work table define a voltage? · 55](books/Physics.pdf#page=55)
 * [25 Where did the stored energy go? · 57](books/Physics.pdf#page=57)

For the isolated bodies in chapter 18, a gain of thermal energy in one
body matches a loss in the other. Collect the terms involving the common
temperature on one side. Dividing by total capacity would require an
extra nonzero hypothesis.
-/
theorem heatBalance (a b x y z : Rat) (isolated : a*(z-x) + b*(z-y) = 0) :
    (a+b)*z = a*x + b*y := by
  grind

/-!
Chapter 21 splits a fixed charge between two bodies. Four times the
gap between the optimal product and the current product is a square.
The square vanishes at the equal split.
-/
theorem chargeGap (q x : Rat) : q^2 - 4*x*(q-x) = (q-2*x)^2 := by
  grind

/-!
## 5. Circuits and magnetic fields

[Read pages 59–73](books/Physics.pdf#page=59)

 * [26 Stretching a conducting wire · 60](books/Physics.pdf#page=60)
 * [27 How much power reaches the load? · 62](books/Physics.pdf#page=62)
 * [28 A force that turns the velocity · 64](books/Physics.pdf#page=64)
 * [29 A magnetic null between two wires · 66](books/Physics.pdf#page=66)
 * [30 A sliding rod as a generator · 68](books/Physics.pdf#page=68)
 * [31 Resonance and paired frequencies · 70](books/Physics.pdf#page=70)
 * [32 Current across a capacitor gap · 72](books/Physics.pdf#page=72)

Chapter 28 gives the three components of the magnetic force. Dot these
with the velocity. Each mixed term occurs twice with opposite signs,
so the instantaneous power is zero for every charge.
-/
theorem magneticPower (q x y z a b c : Rat) :
    x*(q*(y*c-z*b)) + y*(q*(z*a-x*c)) + z*(q*(x*b-y*a)) = 0 := by
  grind

/-!
## 6. Optics and relativity

[Read pages 74–84](books/Physics.pdf#page=74)

 * [33 Light between crossed polarizers · 75](books/Physics.pdf#page=75)
 * [34 How short can a projector be? · 77](books/Physics.pdf#page=77)
 * [35 Why a dark fringe can glow · 79](books/Physics.pdf#page=79)
 * [36 Which bright orders disappear? · 81](books/Physics.pdf#page=81)
 * [37 What a Lorentz boost preserves · 83](books/Physics.pdf#page=83)

In chapter 37 use units in which the time coordinate is a length. First
factor the transformed interval. Applying the normalization of the boost
only at the last step separates the algebra from the physical assumption.
-/
theorem intervalInvariant (g b t x : Rat) (normalized : g^2*(1-b^2) = 1) :
    (g*(t-b*x))^2 - (g*(x-b*t))^2 = t^2 - x^2 := by
  calc
    _ = (g^2*(1-b^2))*(t^2-x^2) := by grind
    _ = _ := by rw [normalized, Rat.one_mul]

/-!
## 7. Quantum and nuclear models

[Read pages 85–99](books/Physics.pdf#page=85)

 * [38 Reading a photoelectric graph · 86](books/Physics.pdf#page=86)
 * [39 The spacing of a quantum ladder · 88](books/Physics.pdf#page=88)
 * [40 Three electrons and two spin states · 90](books/Physics.pdf#page=90)
 * [41 Occupancy around the Fermi level · 92](books/Physics.pdf#page=92)
 * [42 Counting half-lives by induction · 94](books/Physics.pdf#page=94)
 * [43 Binding energy after a split · 96](books/Physics.pdf#page=96)
 * [44 Counting quarks from charge · 98](books/Physics.pdf#page=98)

Chapter 42 specifies activity at successive half-lives. Multiplying
activity by an increasing power of two reverses each halving. Induction
shows that the resulting quantity always equals the initial activity.
-/
theorem halfLives (A : Nat → Rat) (step : ∀ k, 2 * A (k + 1) = A k) (n : Nat) :
    2^n * A n = A 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, Rat.mul_assoc, step, ih]

/-!
## 8. Calculus investigations

[Read pages 100–108](books/Physics.pdf#page=100)

 * [A From a trajectory to a tangent · 101](books/Physics.pdf#page=101)
 * [B Why oscillator energy stays fixed · 103](books/Physics.pdf#page=103)
 * [C One decay law, one trajectory · 105](books/Physics.pdf#page=105)
 * [D A travelling wave of any shape · 107](books/Physics.pdf#page=107)

For investigation A, separate the linear change in position from the
quadratic remainder. After division by a nonzero time step, the error is
proportional to the step. The limit argument belongs to the analysis of
the trajectory. Here we verify the exact finite identity.
-/
def position (u b t : Rat) : Rat := u*t + b*t^2

theorem trajectoryRemainder (u b t h : Rat) :
    position u b (t+h) - position u b t = (u+2*b*t)*h + b*h^2 := by
  unfold position
  grind

/-!
Investigation D translates a wave profile without changing its shape.
A detector moving at the wave speed samples the same point after any
time increment. This conclusion requires no smoothness assumption.
-/
def wave (f : Rat → Rat) (c x t : Rat) : Rat := f (x - c*t)

theorem rideWave (f : Rat → Rat) (c x t h : Rat) :
    wave f c (x+c*h) (t+h) = wave f c x t := by
  unfold wave
  congr 1
  grind

/-!
## Further reading and reference

 * [Lean tactics and proof strategies · 109](books/Physics.pdf#page=109)
 * [Source and verification notes · 110](books/Physics.pdf#page=110)
-/

end MathBooks.Physics
