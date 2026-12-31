import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

/-!
# Manifolds

## Changing coordinates

A chart records a point using coordinates. In the simplified global model, two charts are equivalences e : M ≃ E and f : M ≃ F. The transition from E to F first applies e⁻¹ and then f. Real manifold charts have restricted open domains.

### Argument

If a third chart g is available, the transition from e to f followed by the transition from f to g equals the transition from e to g. The middle equivalence and its inverse cancel.

### Worked exercise

Show that changing from e to f and back leaves a coordinate unchanged.

### Solution

For x in E, the composite sends x to f(e⁻¹(x)) and then to e(f⁻¹(f(e⁻¹(x)))) = x. The other composite is identical by the inverse laws.

## Scope and next work

The full development remains to be written and formalized. Topics include Smooth atlases, tangent bundles, differential forms, Stokes and flows.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G4: Manifolds*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G4
variable {M E F H : Type*}

def change (e : M ≃ E) (f : M ≃ F) : E ≃ F := e.symm.trans f

theorem change_apply (e : M ≃ E) (f : M ≃ F) (x : M) :
    change e f (e x) = f x := by simp [change]

theorem change_inverse (e : M ≃ E) (f : M ≃ F) :
    (change e f).symm = change f e := by
  ext x
  rfl

theorem change_cocycle (e : M ≃ E) (f : M ≃ F) (g : M ≃ H) :
    (change e f).trans (change f g) = change e g := by
  ext x
  simp [change]

end MathBooks.Graduate.G4
