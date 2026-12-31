import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false

/-!
# Cohomology of Schemes

## An elementary Čech calculation

For a nonempty index set I and an abelian group A, give each vertex i a label s(i). Define the edge cochain d₀s(i,j) = s(j) − s(i). For an edge cochain c, define d₁c(i,j,k) = c(j,k) − c(i,k) + c(i,j).

### Argument

Substituting the vertex differences into d₁ gives zero by cancellation. Conversely, if d₁c vanishes on all triples, fix a base vertex b and set s(i) = c(b,i). The equation on the triple (b,i,j) gives c(i,j) = s(j) − s(i). This calculation concerns a full simplex with constant coefficients.

### Worked exercise

If s takes values 1, 4 and 8, compute d₀s on edges 01, 12 and 02.

### Solution

The values are 3, 4 and 7. Substituting gives d₁ = 4 − 7 + 3 = 0. This computation alone does not establish a sheaf-cohomology vanishing theorem.

## Scope and next work

The full development remains to be written and formalized. Topics include Derived functors, affine vanishing, Serre duality, Riemann–Roch and base change.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G14: Cohomology of Schemes*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G14
variable {I M : Type*} [AddCommGroup M]

def d₀ (s : I → M) (i j : I) : M := s j - s i

def d₁ (c : I → I → M) (i j k : I) : M :=
  c j k - c i k + c i j

theorem d₁_d₀ (s : I → M) (i j k : I) :
    d₁ (d₀ s) i j k = 0 := by
  unfold d₁ d₀
  abel

theorem d₀_constant (m : M) (i j : I) : d₀ (fun _ : I => m) i j = 0 := by
  simp [d₀]

theorem d₀_zero_iff_constant (s : I → M) :
    (∀ i j, d₀ s i j = 0) ↔ (∀ i j, s i = s j) := by
  constructor
  · intro h i j
    have := sub_eq_zero.mp (h j i)
    exact this
  · intro h i j
    exact sub_eq_zero.mpr (h j i)

theorem cocycle_exact (c : I → I → M) (base : I)
    (hc : ∀ i j k, d₁ c i j k = 0) :
    ∀ i j, d₀ (fun k => c base k) i j = c i j := by
  intro i j
  have h := hc base i j
  unfold d₁ at h
  unfold d₀
  have hz : c base j - c base i - c i j = 0 := by
    calc
      c base j - c base i - c i j = -(c i j - c base j + c base i) := by abel
      _ = 0 := by rw [h]; simp
  calc
    c base j - c base i = (c base j - c base i - c i j) + c i j := by abel
    _ = c i j := by rw [hz]; simp

end MathBooks.Graduate.G14
