import Std

set_option warningAsError true

namespace C26.Angles

open Std Lean.Grind

/-!
# Testing axes, certifying a whole plane

For Proposition 5.1 the list counts erasures. An erasure preserves the
entire chosen axis if it leaves its unit generator untouched. The same
formula evaluates an axis selected after the erasure is known. The order
of those choices is the difference between a small failure probability
and certain failure.
-/

def kept (i : Nat) (xs : List Nat) :=
  (xs.filter (fun j => decide (i ≠ j))).length

theorem erasures (xs : List Nat) (i : Nat)
    (hx : xs.Nodup) (hi : i ∈ xs) :
    kept i xs + 1 = xs.length := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hx
    by_cases h : i = j
    · subst j
      have clean : xs.filter (fun j => decide (i ≠ j)) = xs :=
        List.filter_eq_self.mpr (fun y hy =>
          decide_eq_true (by intro he; rw [he] at a; contradiction))
      rw [kept,List.filter_cons,clean]
      simp
    · have t := ih b ((List.mem_cons.mp hi).resolve_left h)
      unfold kept at *
      rw [List.filter_cons, ite_eq_left (decide_eq_true h),
        List.length_cons, List.length_cons,t]

theorem adaptive (i : Nat) : kept i [i] = 0 := by simp [kept]

/-!
## The sharp threshold

Suppose c is the nonnegative estimate of the condition number. We
specify its square by a product equation. This states exactly which
square root is used without choosing a square-root implementation.
The multiplier 1 − e is strictly positive, so the test is reversible.
-/

variable {K : Type} [CommRing K] [LE K] [LT K]
  [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem condition (e c : K) (he : e < 1) (hc : 0 ≤ c)
    (eq : (1-e)*c^2 = 1+e) : c ≤ 2 ↔ 5*e ≤ 3 := by
  have eq' : (1-e)*(c-2)*(c+2) = 5*e-3 := by grind
  have p : 0 < 1-e := by grind
  have q : 0 < c+2 := by grind
  constructor
  · intro h
    have u := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (Std.le_of_lt p) (show c-2 ≤ 0 by grind)
    have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg u
      (Std.le_of_lt q)
    grind
  · intro h
    by_cases k : c ≤ 2
    · exact k
    · have t := OrderedRing.mul_pos
        (OrderedRing.mul_pos p (show 0 < c-2 by grind)) q
      grind

/-- The horizontal and vertical stretch factors need not themselves
be rational. Orthogonal columns (6,2)/5 and (-1,3)/5 attain the two
extremes with rational coordinates. We clear the denominator of each
squared length by multiplying by 25. -/
def image25 (x y : K) := (6*x-y)^2 + (2*x+3*y)^2

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] in
theorem diagonal (x y : K) :
    image25 x y = 40*x^2 + 10*y^2 := by
  unfold image25
  grind

theorem sharp_plane (x y : K) :
    10*(x^2+y^2) ≤ image25 x y ∧
    image25 x y ≤ 40*(x^2+y^2) ∧
    image25 (1 : K) 0 = 40 ∧ image25 (0 : K) 1 = 10 ∧
    image25 (1 : K) 0 = 2^2 * image25 (0 : K) 1 := by
  have a := OrderedRing.sq_nonneg (a := x)
  have b := OrderedRing.sq_nonneg (a := y)
  rw [diagonal,diagonal,diagonal]
  grind

/-!
## Why mixed measurements are indispensable

Subtract bounds for the plus and minus directions. In the unit-vector
case the error budgets add to four times the squared distortion allowance.
The scalar calculation needs no coordinates or dimension assumptions.
-/

theorem polar (a b p q e h : K)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q)
    (budget : p+q = 4*e) (difference : a-b = 4*h) :
    -e ≤ h ∧ h ≤ e := by
  grind

theorem unit_pair (x y u v e : K)
    (hp : -(e*(2+2*x)) ≤ (u-(2+2*x)) ∧
      (u-(2+2*x)) ≤ e*(2+2*x))
    (hm : -(e*(2-2*x)) ≤ (v-(2-2*x)) ∧
      (v-(2-2*x)) ≤ e*(2-2*x))
    (hy : u-v = 4*y) : -e ≤ y-x ∧ y-x ≤ e := by
  exact polar _ _ _ _ e (y-x) hp hm (by grind) (by grind)

/- A sketch can pass both coordinate tests and lose an entire
direction. Expanding the change for arbitrary coefficients exhibits the
mixed term that neither of the axis tests sees. -/
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] in
theorem hidden_term (x y : K) :
    (x+y)^2 - (x^2+y^2) = 2*x*y ∧
    ((1:K)+0)^2 = 1 ∧ ((0:K)+1)^2 = 1 ∧
    ((1:K)+(-1))^2 = 0 ∧ (1:K)^2+(-1)^2 = 2 ∧
    (1:K)*0+0*1 = 0 ∧ ((1:K)+0)*(0+1) = 1 := by
  grind

end C26.Angles
