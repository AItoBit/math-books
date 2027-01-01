module

public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.ClassicalMechanics

noncomputable section

/-!
# Classical Mechanics · Motion, Symmetry, and Hamiltonian Models

December 2026 · AItoBit Mathematics Series · Undergraduate

We develop the algebra of mechanical models from balance of momentum
through variational stationarity and Hamiltonian motion to simple
action-angle examples. A proof about instantaneous states is an
algebraic part of the full differential problem. When we use such a
proof, the text states which derivative or evolution law is assumed.

Prerequisites are single-variable calculus, vectors, and basic ordinary
differential equations. Chapters 1–5 develop mechanics from forces and
variations. Chapter 6 studies principal axes. Chapters 7–11 use
Hamiltonian variables and discuss integrable models and their changes.
Every exercise pairs a written solution with a Lean statement.
-/

/-!
## 1. Newton's equations and two-body momentum balance

For two masses, Newton's law equates the rate of momentum to the applied
force. The internal interaction contributes F to one particle and −F
to the other. External forces e₁ and e₂ need not cancel. Adding the
two equations gives the balance for total momentum.
-/
def totalMomentum (m₁ m₂ v₁ v₂ : ℝ) : ℝ := m₁*v₁+m₂*v₂

theorem momentum_balance (m₁ m₂ a₁ a₂ force e₁ e₂ : ℝ)
    (first : m₁*a₁=force+e₁) (second : m₂*a₂=-force+e₂) :
    totalMomentum m₁ m₂ a₁ a₂=e₁+e₂ := by
  unfold totalMomentum
  linarith

/-!
**Exercise 1A.** If the net force is zero, show that the center of mass
has zero acceleration. Solution. The balance gives M a=0, where
M is the total mass. A nonzero M forces a=0.
-/
theorem center_acceleration_zero (mass acceleration : ℝ)
    (mass_nonzero : mass≠0) (balance : mass*acceleration=0) :
    acceleration=0 :=
  (mul_eq_zero.mp balance).resolve_left mass_nonzero

/-!
**Exercise 1B.** Add a common velocity c to the two particles.
Find the change in total momentum. Solution. Distribute each mass
across the velocity sum. The two new terms add to (m₁+m₂)c.
-/
theorem momentum_velocity_shift (m₁ m₂ v₁ v₂ c : ℝ) :
    totalMomentum m₁ m₂ (v₁+c) (v₂+c)=totalMomentum m₁ m₂ v₁ v₂+(m₁+m₂)*c := by
  unfold totalMomentum
  ring

/-!
## 2. A quadratic Lagrangian

For one degree of freedom, the Lagrangian L=mv²/2−V(q) subtracts
potential energy from kinetic energy. With V(q)=kq²/2, the
velocity derivative is mv and the position derivative is −kq.
The Euler–Lagrange equation says the time derivative of mv is
the position derivative. For constant mass this recovers ma=−kq.
-/
def lagrangian (m k q v : ℝ) : ℝ := m*v^2/2-k*q^2/2

theorem velocity_perturbation (m k q v ε : ℝ) :
    lagrangian m k q (v+ε)-lagrangian m k q v = m*v*ε+m*ε^2/2 := by
  unfold lagrangian
  ring

/-!
**Exercise 2A.** Extract the linear term in a position perturbation.
Solution. Expand (q+ε)². The mixed term contributes −kqε and the
last term contributes −kε²/2.
-/
theorem position_perturbation (m k q v ε : ℝ) :
    lagrangian m k (q+ε) v-lagrangian m k q v = -k*q*ε-k*ε^2/2 := by
  unfold lagrangian
  ring

/-!
**Exercise 2B.** Express the momentum relation p=mv as a velocity
formula when m≠0. Solution. Divide by the nonzero mass.
-/
theorem velocity_from_momentum (m p v : ℝ) (nonzero : m≠0) (relation : p=m*v) :
    v=p/m := by
  rw [eq_div_iff nonzero, mul_comm, ← relation]

/-!
## 3. Variations with fixed endpoints

A variation perturbs a trial path while keeping the endpoints fixed.
To see stationarity without functional analysis, use a discrete path
with two segments and vary only the middle point. With equal time
intervals the kinetic objective is proportional to the sum of squared
displacements. The midpoint uniquely minimizes it. This is a finite
analogue of a free constant-velocity path.
-/
def twoSegmentAction (a q b : ℝ) : ℝ := (q-a)^2+(b-q)^2

theorem action_gap (a q b : ℝ) :
    twoSegmentAction a q b-twoSegmentAction a ((a+b)/2) b =
      2*(q-(a+b)/2)^2 := by
  unfold twoSegmentAction
  ring

/-!
**Exercise 3A.** Show that the midpoint minimizes the action.
Solution. Subtract the midpoint action from any trial action.
The gap identity gives twice a nonnegative square.
-/
theorem midpoint_minimum_action (a q b : ℝ) :
    twoSegmentAction a ((a+b)/2) b≤twoSegmentAction a q b := by
  have identity := action_gap a q b
  linarith [sq_nonneg (q-(a+b)/2)]

/-!
**Exercise 3B.** Compare the two segment displacements at the midpoint.
Solution. Both are half of b−a, so the discrete velocities are equal
when the time intervals are equal.
-/
theorem midpoint_equal_displacements (a b : ℝ) :
    (a+b)/2-a=b-(a+b)/2 := by ring

/-!
## 4. Small oscillations and damping

For a harmonic oscillator with position x, velocity v and acceleration
a, the energy is (mv²+kx²)/2. Using x′=v and v′=a, the
chain rule gives the energy rate mva+kxv. For ideal spring motion,
ma=−kx, making this rate zero. A damping force −cv gives a rate of
−cv² and removes energy when c>0 and v≠0.
-/
def energyRate (mass stiffness position velocity acceleration : ℝ) : ℝ :=
  mass*acceleration*velocity+stiffness*position*velocity

theorem oscillator_energy_rate_zero (m k x v a : ℝ)
    (forceLaw : m*a=-(k*x)) : energyRate m k x v a=0 := by
  unfold energyRate
  rw [forceLaw]
  ring

/-!
**Exercise 4A.** Insert a damping term −cv in the force law.
Solution. After replacing ma, the spring contribution cancels as
before, leaving −c times the velocity squared.
-/
theorem damped_energy_rate (m k x v a c : ℝ)
    (forceLaw : m*a=-(k*x)-c*v) : energyRate m k x v a=-(c*(v*v)) := by
  unfold energyRate
  rw [forceLaw]
  ring

/-!
**Exercise 4B.** Check the sign of the damping contribution for
c≥0. Solution. Both c and v² are nonnegative, so their product
has a nonpositive negative.
-/
theorem dissipation_nonpositive (c v : ℝ) (nonnegative : 0≤c) :
    -(c*(v*v))≤0 := by
  have product := mul_nonneg nonnegative (sq_nonneg v)
  nlinarith only [product]

/-!
## 5. Symmetry and cyclic coordinates

An infinitesimal symmetry of a Lagrangian produces a conservation
law under the Euler–Lagrange equations. The simplest example is a
cyclic coordinate: the Lagrangian has no dependence on that position.
Its position derivative is zero. Therefore the time derivative of the
conjugate momentum is zero. The statement below isolates that
instantaneous consequence, while the written law for a differentiable
trajectory uses the usual fact that a zero derivative on an interval
implies constancy there.
-/
theorem cyclic_momentum_rate (rate positionDerivative : ℝ)
    (eulerLagrange : rate=positionDerivative) (cyclic : positionDerivative=0) : rate=0 :=
  eulerLagrange.trans cyclic

/-!
**Exercise 5A.** Check that a free quadratic Lagrangian is invariant
under a constant translation of q. Solution. Setting the spring
constant to zero removes every position term.
-/
theorem free_translation (m q v c : ℝ) :
    lagrangian m 0 (q+c) v=lagrangian m 0 q v := by
  simp [lagrangian]

/-!
**Exercise 5B.** Suppose a nonzero constant mass has zero momentum
rate. Find its acceleration. Solution. The rate is ma, so the
zero-product property and nonzero mass imply a=0.
-/
theorem cyclic_free_acceleration (m a : ℝ) (nonzero : m≠0) (rate : m*a=0) :
    a=0 := center_acceleration_zero m a nonzero rate

/-!
## 6. Rigid bodies and principal axes

In principal-axis coordinates, the inertia matrix is diagonal and
rotational kinetic energy is a weighted sum of squares. A rotation in
a plane with identical moments preserves that part of the energy.
We use two components to exhibit the cancellation explicitly.
The entries c and s of the coordinate rotation satisfy c²+s²=1.
-/
theorem rotated_plane_norm (c s x y : ℝ) (unit : c^2+s^2=1) :
    (c*x-s*y)^2+(s*x+c*y)^2=x^2+y^2 := by
  have identity : (c*x-s*y)^2+(s*x+c*y)^2=(c^2+s^2)*(x^2+y^2) := by ring
  rw [identity,unit,one_mul]

/-!
**Exercise 6A.** Prove that equal planar moments give invariant
rotational kinetic energy. Solution. Both component squares carry
the common factor I/2. Factor it out and apply the rotation identity.
-/
theorem equal_planar_inertia (i c s x y : ℝ) (unit : c^2+s^2=1) :
    i/2*((c*x-s*y)^2+(s*x+c*y)^2)=i/2*(x^2+y^2) := by
  rw [rotated_plane_norm c s x y unit]

/-!
**Exercise 6B.** Find the kinetic energy for rotation entirely
about the first principal axis. Solution. Set the other velocity
to zero. Only I₁x²/2 remains.
-/
theorem principal_axis_energy (i j x : ℝ) :
    (i*x^2+j*(0:ℝ)^2)/2=i*x^2/2 := by ring

/-!
## 7. Hamiltonian evolution

For an autonomous Hamiltonian H(q,p), write Hq and Hp for its
partial derivatives. Hamilton's equations are q′=Hp and p′=−Hq.
The chain-rule expression for the energy rate is Hq q′+Hp p′.
Substitution shows cancellation. With explicit time dependence,
the additional partial derivative with respect to time remains.
-/
theorem hamiltonian_rate_zero (Hq Hp qRate pRate : ℝ)
    (positionLaw : qRate=Hp) (momentumLaw : pRate=-Hq) :
    Hq*qRate+Hp*pRate=0 := by
  rw [positionLaw,momentumLaw]
  ring

/-!
**Exercise 7A.** Compute the energy rate when an explicit time
partial Ht is present. Solution. The autonomous terms cancel as
before, leaving Ht.
-/
theorem time_dependent_energy_rate (Hq Hp Ht : ℝ) :
    Hq*Hp+Hp*(-Hq)+Ht=Ht := by ring

/-!
**Exercise 7B.** For a free particle Hamiltonian p²/(2m), check that
the Hamiltonian value is unchanged by changing p to −p.
Solution. Only the squared momentum enters, and squaring removes the sign.
-/
theorem free_hamiltonian_even (m p : ℝ) : (-p)^2/(2*m)=p^2/(2*m) := by
  rw [neg_sq]

/-!
## 8. Poisson brackets and canonical scaling

For one degree of freedom, the Poisson bracket of observables A
and B is Aq Bp−Ap Bq. We represent their derivative pairs directly.
Antisymmetry follows from swapping the products. If coordinates
are scaled by reciprocal factors, the chain rule gives the two
partial derivatives reciprocal factors as well, and each product
in the bracket stays unchanged.
-/
def bracket (a b : ℝ × ℝ) : ℝ := a.1*b.2-a.2*b.1

theorem bracket_antisymmetric (a b : ℝ × ℝ) : bracket b a=-bracket a b := by
  unfold bracket
  ring

/-!
**Exercise 8A.** Compute the bracket of q and p using their derivative
pairs (1,0) and (0,1). Solution. The products give one and zero,
so the difference is one.
-/
theorem position_momentum_bracket : bracket ((1:ℝ),0) (0,1)=1 := by
  norm_num [bracket]

/-!
**Exercise 8B.** Show invariance of the bracket when first
partials scale by u and second partials by v with uv=1.
Solution. In each term factor out uv. Replace that factor by one.
-/
def scalePartials (u v : ℝ) (a : ℝ × ℝ) : ℝ × ℝ := (u*a.1,v*a.2)

theorem bracket_scale (u v : ℝ) (reciprocal : u*v=1) (a b : ℝ × ℝ) :
    bracket (scalePartials u v a) (scalePartials u v b)=bracket a b := by
  simp only [bracket,scalePartials]
  have factor : u*a.1*(v*b.2)-v*a.2*(u*b.1) =
      (u*v)*(a.1*b.2-a.2*b.1) := by ring
  rw [factor,reciprocal,one_mul]

/-!
## 9. A Hamilton–Jacobi example

The Hamilton–Jacobi equation has the form Sₜ+H(q,Sq,t)=0.
For a free particle of mass m, fix a constant momentum P and choose
S(q,t)=Pq−P²t/(2m). The time rate is −P²/(2m) and the position
rate is P. Substituting these into the equation gives cancellation.
-/
def freePrincipal (m momentum q t : ℝ) : ℝ := momentum*q-momentum^2*t/(2*m)

theorem free_hj_identity (m momentum : ℝ) :
    -(momentum^2/(2*m))+momentum^2/(2*m)=0 := by ring

/-!
**Exercise 9A.** Find the change in S when q changes by Δq.
Solution. The time term cancels, leaving PΔq. Since S is affine
in q, this exact increment identifies its position rate.
-/
theorem principal_position_increment (m P q t δ : ℝ) :
    freePrincipal m P (q+δ) t-freePrincipal m P q t=P*δ := by
  unfold freePrincipal
  ring

/-!
**Exercise 9B.** Find the change in S when t changes by Δt.
Solution. The position term cancels, leaving −P²Δt/(2m).
-/
theorem principal_time_increment (m P q t δ : ℝ) :
    freePrincipal m P q (t+δ)-freePrincipal m P q t=-(P^2/(2*m))*δ := by
  unfold freePrincipal
  rw [mul_add,add_div]
  ring

/-!
## 10. Actions, angles, and integrable models

When a Hamiltonian depends only on actions, Hamilton's equations
keep the actions constant and make the angular rates constant along
each trajectory. We model the lifted angle by θ(t)=θ₀+ωt.
Reducing it modulo the angular period yields torus motion.
The general Liouville–Arnold theorem provides such coordinates
under additional regularity, independence and compactness assumptions.
-/
def angleLift (θ₀ ω t : ℝ) : ℝ := θ₀+ω*t

theorem angle_increment (θ₀ ω t s : ℝ) :
    angleLift θ₀ ω (t+s)-angleLift θ₀ ω t=ω*s := by
  unfold angleLift
  ring

/-!
**Exercise 10A.** If ωT is one angular period ℓ, verify
that time shift T moves the lifted angle by ℓ. Solution.
Use the exact increment formula and replace ωT by ℓ.
-/
theorem angle_period_shift (θ₀ ω t T ell : ℝ) (period : ω*T=ell) :
    angleLift θ₀ ω (t+T)=angleLift θ₀ ω t+ell := by
  have h := angle_increment θ₀ ω t T
  linarith

/-!
**Exercise 10B.** Compare two angles with the same frequency.
Solution. The two terms ωt cancel, so the difference
is the difference of the starting angles.
-/
theorem equal_frequency_gap (θ₀ φ₀ ω t : ℝ) :
    angleLift θ₀ ω t-angleLift φ₀ ω t=θ₀-φ₀ := by
  unfold angleLift
  ring

/-!
## 11. Perturbations and frequency drift

Perturbation theory compares a simpler integrable system to a nearby
one. Even a small frequency change can accumulate a large phase
difference over long times. For constant frequencies the comparison
is exact. Under identical initial angles and frequency shift ε,
the lifted difference is εt. A bound on ε is therefore useful only
when accompanied by a time scale. Persistence of invariant tori in
KAM theory requires substantially stronger hypotheses.
-/
theorem frequency_drift (θ₀ ω ε t : ℝ) :
    angleLift θ₀ (ω+ε) t-angleLift θ₀ ω t=ε*t := by
  unfold angleLift
  ring

/-!
**Exercise 11A.** Bound the magnitude of the phase difference when
the frequency discrepancy is at most ε in magnitude. Solution.
Factor the absolute value of the exact drift product.
-/
theorem frequency_drift_bound (θ₀ ω δ ε t : ℝ) (small : |δ|≤ε) :
    |angleLift θ₀ (ω+δ) t-angleLift θ₀ ω t|≤ε*|t| := by
  rw [frequency_drift,abs_mul]
  exact mul_le_mul_of_nonneg_right small (abs_nonneg _)

/-!
**Exercise 11B.** Evaluate the drift at t=1/ε when ε≠0.
Solution. The product ε(1/ε) is one, even when the frequency
discrepancy is small.
-/
theorem inverse_frequency_time (θ₀ ω ε : ℝ) (nonzero : ε≠0) :
    angleLift θ₀ (ω+ε) (1/ε)-angleLift θ₀ ω (1/ε)=1 := by
  rw [frequency_drift,mul_one_div_cancel nonzero]

/-!
## References and further study

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*.
- Herbert Goldstein, Charles Poole, and John Safko, *Classical Mechanics*,
  third edition.

The formal scope is the stated algebraic and finite mechanical models.
Full analytic developments of the two-body orbit problem, general
variational calculus, symplectic manifolds, Liouville–Arnold, and
KAM theory remain beyond these checked models.
-/

end
end MathBooks.ClassicalMechanics
