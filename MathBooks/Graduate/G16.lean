import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

/-!
# Symplectic Geometry

## The standard symplectic plane

On the real plane define ω(u,v) = u₁v₂ − u₂v₁. It is bilinear and alternating. Nondegeneracy means that if ω(u,v) vanishes for every v, then u is zero. Testing v = (0,1) and v = (1,0) extracts the two coordinates.

### Argument

For energy H(q,p) = (q² + p²)/2 the oscillator vector is (p,−q). With the sign convention used here, ω((p,−q),(q,p)) = q² + p² = 2H. The sign convention matters when relating the form to Hamiltonian vector fields.

### Worked exercise

Show that every line through the origin is isotropic.

### Solution

Any two vectors on the line are au and bu. Bilinearity gives ω(au,bu) = abω(u,u) = 0.

## Scope and next work

The full development remains to be written and formalized. Topics include Darboux, Moser, reduction, contact geometry and non-squeezing.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G16: Symplectic Geometry*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G16

abbrev Plane := ℝ × ℝ

def omega (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

theorem omega_self (u : Plane) : omega u u = 0 := by
  unfold omega
  ring

theorem omega_swap (u v : Plane) : omega u v = - omega v u := by
  unfold omega
  ring

theorem omega_add_left (u v w : Plane) :
    omega (u+v) w = omega u w + omega v w := by
  unfold omega
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem omega_add_right (u v w : Plane) :
    omega u (v+w) = omega u v + omega u w := by
  unfold omega
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem omega_smul_left (a : ℝ) (u v : Plane) :
    omega (a • u) v = a * omega u v := by
  unfold omega
  change (a*u.1)*v.2 - (a*u.2)*v.1 = _
  ring

theorem omega_smul_right (a : ℝ) (u v : Plane) :
    omega u (a • v) = a * omega u v := by
  unfold omega
  change u.1*(a*v.2) - u.2*(a*v.1) = _
  ring

theorem omega_nondegenerate (u : Plane) (h : ∀ v, omega u v = 0) : u = 0 := by
  have h₁ := h (0, 1)
  have h₂ := h (1, 0)
  simp [omega] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

def energy (u : Plane) : ℝ := (u.1^2 + u.2^2) / 2

def oscillator (u : Plane) : Plane := (u.2, -u.1)

theorem oscillator_energy_pairing (u : Plane) :
    omega (oscillator u) u = 2 * energy u := by
  unfold omega oscillator energy
  dsimp
  ring

theorem energy_nonneg (u : Plane) : 0 ≤ energy u := by
  unfold energy
  positivity

theorem energy_zero_iff (u : Plane) : energy u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold energy at h
    have h₁ : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h₂ : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact Prod.ext h₁ h₂
  · rintro rfl
    norm_num [energy]

theorem exercise_isotropic_line (u : Plane) (a b : ℝ) :
    omega (a • u) (b • u) = 0 := by
  rw [omega_smul_left, omega_smul_right, omega_self]
  ring

theorem exercise_energy_scaling (u : Plane) (a : ℝ) :
    energy (a • u) = a^2 * energy u := by
  unfold energy
  change ((a*u.1)^2 + (a*u.2)^2) / 2 = _
  ring

end MathBooks.Graduate.G16
