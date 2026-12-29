import Std

set_option warningAsError true

namespace C26.Probes

open Lean.Grind

/-!
# Two samplers on the plane

Keep all four sign vectors in the sample space, even when opposite
vectors yield identical answers. Coordinate sampling measures twice the
selected diagonal. The two lists therefore have different lengths.
We compare them with the trace, which equals two for both examples.
-/

def signs (a b d : Int) :=
  [(1,1), (1,-1), (-1,1), (-1,-1)].map
    (fun p => let (x,y) := p
              a*x*x + b*x*y + b*y*x + d*y*y)

def coordinates (a d : Int) := [2*a,2*d]

theorem samples :
    signs 2 0 0 = [2,2,2,2] ∧ coordinates 2 0 = [4,0] ∧
    signs 1 1 1 = [4,0,0,4] ∧ coordinates 1 1 = [2,2] := by
  decide

theorem blind : signs 1 (-1) 1 = [0,4,4,0] := by decide

variable {K : Type} [Field K]

def characteristic (a b d x : K) := (x-a)*(x-d)-b*b

theorem equal_polynomials (x : K) :
    characteristic 2 0 0 x = x*(x-2) ∧
    characteristic 1 1 1 x = x*(x-2) := by
  unfold characteristic
  grind

/-- An eigenvalue calculation with an explicit converse. -/
def Eigen (a b d t : K) : Prop :=
  ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
    a*x+b*y = t*x ∧ b*x+d*y = t*y

theorem roots (a b d t : K) (h : Eigen a b d t) :
    characteristic a b d t = 0 := by
  obtain ⟨x,y,hn,hx,hy⟩ := h
  let c := characteristic a b d t
  change c = 0
  have p : c*x = 0 := by unfold c characteristic; grind
  have q : c*y = 0 := by unfold c characteristic; grind
  rcases hn with nz | nz
  · have e := Field.mul_inv_cancel nz
    have := congrArg (fun z => z*x⁻¹) p
    grind
  · have e := Field.mul_inv_cancel nz
    have := congrArg (fun z => z*y⁻¹) q
    grind

theorem alternatives (t : K) (h : t*(t-2) = 0) :
    t = 0 ∨ t = 2 := by
  by_cases z : t = 0
  · exact .inl z
  · have e := Field.mul_inv_cancel z
    have := congrArg (fun x => t⁻¹*x) h
    right
    grind

theorem spectrum (t : K) (h : (1:K) ≠ 0) :
    (Eigen 2 0 0 t ↔ t = 0 ∨ t = 2) ∧
    (Eigen 1 1 1 t ↔ t = 0 ∨ t = 2) := by
  constructor
  · constructor
    · intro v
      have w := roots _ _ _ _ v
      rw [(equal_polynomials t).1] at w
      exact alternatives t w
    · rintro (rfl|rfl)
      · exact ⟨0,1,Or.inr h,by grind,by grind⟩
      · exact ⟨1,0,Or.inl h,by grind,by grind⟩
  · constructor
    · intro v
      have w := roots _ _ _ _ v
      rw [(equal_polynomials t).2] at w
      exact alternatives t w
    · rintro (rfl|rfl)
      · exact ⟨1,-1,Or.inl h,by grind,by grind⟩
      · exact ⟨1,1,Or.inl h,by grind,by grind⟩

/-- The component parallel to (1,1) has both coordinates h(x+y).
Subtract it and double the result. This gives the matrix in 46.3.
The removed component is orthogonal to the retained one. -/
theorem complement (h x y : K) (half : h+h = 1) :
    let p := h*(x+y)
    2*(x-p) = x-y ∧ 2*(y-p) = y-x ∧
    p*(x-p)+p*(y-p) = 0 ∧ (x-p)+(y-p) = 0 := by
  dsimp only
  grind

end C26.Probes
