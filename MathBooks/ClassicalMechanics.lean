import Std

namespace MathBooks.ClassicalMechanics

/-!
# Classical Mechanics · Algebra of conservation laws

Undergraduate, year four. December 2026 study edition for Lean 4.36.0.

The four chapters develop the algebra that sits inside the differential
equations of mechanics. We use exact rational scalars, corresponding to
instantaneous states in one spatial dimension. Dot symbols in the prose
refer to candidate rates. When a differentiable trajectory realizes those
rates, the sum and product rules give the corresponding physical derivative.
Prerequisites are weighted means, fractions, and the product rule.
-/

/-!
## 1. Internal forces and the center of mass

For masses m₁ and m₂ and velocities v₁ and v₂, total momentum is
m₁v₁ + m₂v₂. Internal forces of equal magnitude and opposite sign cancel
when the two momentum equations are added. This remains true in the
presence of external forces, whose sum is the rate of total momentum.
-/
def totalMomentum (m₁ m₂ v₁ v₂ : Rat) : Rat := m₁ * v₁ + m₂ * v₂

/-!
**C8.1.1. Balance of momentum.** Write the momentum rates of the particles
as F + e₁ and −F + e₂, with internal force F and external forces e₁ and e₂.
Adding these equations cancels F, leaving e₁ + e₂.
-/
theorem momentum_balance (m₁ m₂ a₁ a₂ force e₁ e₂ : Rat)
    (first : m₁ * a₁ = force + e₁) (second : m₂ * a₂ = -force + e₂) :
    totalMomentum m₁ m₂ a₁ a₂ = e₁ + e₂ := by
  unfold totalMomentum
  rw [first, second]
  grind

/-!
**Exercise C8.1.E1.** Suppose the total mass M is nonzero and the total
external force is zero. Find the center-of-mass acceleration from
M a = m₁a₁ + m₂a₂. Hint. Substitute the momentum balance before dividing.
Solution. The balance makes the right side zero. Since M is nonzero,
the zero-product property gives a = 0.
-/
theorem center_acceleration_zero (mass acceleration : Rat)
    (mass_nonzero : mass ≠ 0) (balance : mass * acceleration = 0) :
    acceleration = 0 := by
  grind

/-!
## 2. Oscillators and the energy rate

A harmonic oscillator has mass m, spring constant k, position x and
velocity v. Its energy is (mv² + kx²)/2. Differentiating with ẋ = v
and v̇ = a gives the rate mva + kxv. We check the cancellation for this
rate when the spring force law is ma = −kx.
-/
def energyRate (mass stiffness position velocity acceleration : Rat) : Rat :=
  mass * acceleration * velocity + stiffness * position * velocity

/-!
**C8.2.1. Energy balance.** Factor the velocity out of the two terms.
The remaining coefficient is ma + kx, which vanishes by the force law.
The same reasoning applies at a turning point where the velocity is zero.
-/
theorem oscillator_energy_rate_zero (m k x v a : Rat)
    (forceLaw : m * a = -(k * x)) : energyRate m k x v a = 0 := by
  unfold energyRate
  rw [forceLaw]
  grind

/-!
**Exercise C8.2.E1.** Add a damping force −cv and compute the energy
rate. Hint. The spring terms still cancel. Solution. Substitute
ma = −kx − cv and distribute the outer velocity. The remaining rate
is −cv². The next theorem checks its sign for c ≥ 0.
-/
theorem damped_energy_rate (m k x v a c : Rat)
    (forceLaw : m * a = -(k * x) - c * v) :
    energyRate m k x v a = -(c * (v * v)) := by
  unfold energyRate
  rw [forceLaw]
  grind

theorem dissipation_nonpositive (c v : Rat) (nonnegative : 0 ≤ c) :
    -(c * (v * v)) ≤ 0 := by
  have square : 0 ≤ v * v := by
    rcases (show 0 ≤ v ∨ v ≤ 0 by grind) with h | h
    · exact Rat.mul_nonneg h h
    · have flipped : 0 ≤ -v := by grind
      have product := Rat.mul_nonneg flipped flipped
      have equal : (-v) * (-v) = v * v := by grind
      rwa [equal] at product
  have product := Rat.mul_nonneg nonnegative square
  grind

/-!
## 3. Hamiltonian evolution in one degree of freedom

Let H be a differentiable function of position q and momentum p, with
partial derivatives Hq and Hp. Hamilton's equations are q̇ = Hp and
ṗ = −Hq. The chain rule gives the instantaneous rate Hq q̇ + Hp ṗ.
The Poisson bracket of observables A and B generalizes this calculation.
For each observable we model its pair of partial derivatives as
(aq, ap). The bracket is aq bp − ap bq.
-/
def bracket (a b : Rat × Rat) : Rat := a.1 * b.2 - a.2 * b.1

/-!
**C8.3.1. Autonomous Hamiltonian.** Substitute Hamilton's equations into
the chain-rule expression. The two products cancel by commutativity.
Given a differentiable trajectory with no explicit time dependence in H,
the computed rate is zero at each point of the trajectory.
-/
theorem hamiltonian_rate_zero (Hq Hp qRate pRate : Rat)
    (positionLaw : qRate = Hp) (momentumLaw : pRate = -Hq) :
    Hq * qRate + Hp * pRate = 0 := by
  rw [positionLaw, momentumLaw]
  grind

/-!
**Exercise C8.3.E1.** Swap A and B in the bracket. Hint. Reverse the
order in each product using commutativity. Solution. The minuend and
subtrahend exchange roles, giving the negative of the original bracket.
In particular the bracket of a pair with itself is zero.
-/
theorem bracket_antisymmetric (a b : Rat × Rat) : bracket b a = -bracket a b := by
  unfold bracket
  grind

theorem bracket_self (a : Rat × Rat) : bracket a a = 0 := by
  unfold bracket
  grind

/-!
## 4. A change to scaled canonical coordinates

Take a nonzero scale s and use Q = sq and P = p/s. The chain rule
multiplies the first partial derivative by 1/s and the second by s
when an observable is expressed in the new coordinates. We represent
that change by factors u and v satisfying uv = 1. Bracket invariance
then follows by a direct two-term calculation.
-/
def scalePartials (u v : Rat) (a : Rat × Rat) : Rat × Rat :=
  (u * a.1, v * a.2)

/-!
**C8.4.1. Reciprocal factors preserve brackets.** Expand the transformed
bracket and move the two scaling factors together in each product.
Both products have factor uv, so the common factor is one.
-/
theorem bracket_scale (u v : Rat) (reciprocal : u * v = 1) (a b : Rat × Rat) :
    bracket (scalePartials u v a) (scalePartials u v b) = bracket a b := by
  unfold bracket scalePartials
  change u * a.1 * (v * b.2) - v * a.2 * (u * b.1) = a.1 * b.2 - a.2 * b.1
  grind

/-!
**Exercise C8.4.E1.** Compute the bracket of the coordinate observables q
and p. Hint. Their derivative pairs are (1, 0) and (0, 1).
Solution. Substituting these into the bracket gives 1·1 − 0·0 = 1.
-/
theorem position_momentum_bracket : bracket (1, 0) (0, 1) = 1 := by
  unfold bracket
  grind

end MathBooks.ClassicalMechanics
