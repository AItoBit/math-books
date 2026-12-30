import Std

/-!
# A one-step performance certificate

Normalize L = 1, x⋆ = 0, f⋆ = 0. Write x for the initial point,
a for its gradient and b for the gradient at x − (p/q)a.
The function gaps there are F and U, respectively.

For 0 ≤ p/q ≤ 3/2 this file derives 2(2p+q)U ≤ q‖x‖² from just
three convex smooth interpolation inequalities. The Gram entries
and gaps are integers, which also allows rational data after a common
positive scaling. The certificate is an algebraic implication.
The underlying differentiable functions and their interpolation
inequalities are justified in the book.
-/

set_option warningAsError true

namespace C31.Certificate

/-- Inner products of x, a and b, in common units. -/
structure Gram where
  xx : Int
  ax : Int
  bx : Int
  aa : Int
  ab : Int
  bb : Int

/-- Twice q times the three interpolation slacks. -/
def A0 (q F : Int) (g : Gram) := q*(2*g.ax-2*F-g.aa)

def A1 (p q U : Int) (g : Gram) :=
  q*(2*g.bx-2*U-g.bb)-2*p*g.ab

def diff (g : Gram) := g.aa-2*g.ab+g.bb

def B (p q F U : Int) (g : Gram) :=
  q*(2*F-2*U-diff g)-2*p*g.ab

def Fits (p q F U : Int) (g : Gram) : Prop :=
  0 ≤ A0 q F g ∧ 0 ≤ A1 p q U g ∧ 0 ≤ B p q F U g

/-- Squared length of 2qx − k(a+b). -/
def residual (q k : Int) (g : Gram) :=
  4*q^2*g.xx - 4*q*k*(g.ax+g.bx) +
    k^2*(g.aa+2*g.ab+g.bb)

/-- A symbolic identity with no sign or feasibility assumptions. -/
theorem identity (p q F U : Int) (g : Gram) :
    let k := 2*p+q
    4*q*(q*g.xx-2*k*U) =
      2*k*(A0 q F g + A1 p q U g + B p q F U g) +
      residual q k g + k*(3*q-2*p)*diff g := by
  unfold A0 A1 B diff residual
  grind

/-- General certificate. Only two nonnegative quadratic forms are needed. -/
theorem performance (p q F U : Int) (g : Gram)
    (hp : 0 ≤ p) (hq : 0 < q) (ht : 2*p ≤ 3*q)
    (f : Fits p q F U g)
    (r : 0 ≤ residual q (2*p+q) g) (d : 0 ≤ diff g) :
    2*(2*p+q)*U ≤ q*g.xx := by
  let k := 2*p+q
  have hk : 0 ≤ k := by unfold k; omega
  have hs : 0 ≤ A0 q F g + A1 p q U g + B p q F U g := by
    unfold Fits at f
    omega
  have a := Int.mul_nonneg (show 0 ≤ 2*k by omega) hs
  have b := Int.mul_nonneg
    (Int.mul_nonneg hk (show 0 ≤ 3*q-2*p by omega)) d
  have h : 0 ≤ 4*q*(q*g.xx-2*(2*p+q)*U) := by
    rw [identity p q F U g]
    unfold k at a b
    omega
  have j : 0 ≤ q*g.xx-2*(2*p+q)*U := by
    apply Decidable.byContradiction
    intro he
    have u := Int.mul_neg_of_pos_of_neg
      (show 0 < 4*q by omega) (Int.lt_of_not_ge he)
    omega
  omega

/-- At p/q = 3/2 the coefficient of the gradient difference vanishes. -/
theorem endpoint_identity (F U : Int) (g : Gram) :
    g.xx-8*U =
      A0 2 F g + A1 3 2 U g + B 3 2 F U g +
      (g.xx-4*(g.ax+g.bx)+4*(g.aa+2*g.ab+g.bb)) := by
  unfold A0 A1 B diff
  omega

/-- Direct check with exactly three interpolation slacks and one square. -/
theorem endpoint (F U : Int) (g : Gram) (f : Fits 3 2 F U g)
    (r : 0 ≤ g.xx-4*(g.ax+g.bx)+4*(g.aa+2*g.ab+g.bb)) :
    8*U ≤ g.xx := by
  have h := endpoint_identity F U g
  unfold Fits at f
  omega

/-- The three vectors stored together, one coordinate per entry. -/
structure Row where
  x : Int
  a : Int
  b : Int

def gram : List Row → Gram
  | [] => ⟨0,0,0,0,0,0⟩
  | v :: vs =>
    let g := gram vs
    ⟨v.x^2+g.xx,v.a*v.x+g.ax,v.b*v.x+g.bx,
      v.a^2+g.aa,v.a*v.b+g.ab,v.b^2+g.bb⟩

private theorem sq_nonneg (x : Int) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have n : 0 ≤ -x := by omega
  rw [show x*x = (-x)*(-x) by grind]
  exact Int.mul_nonneg n n

theorem diff_cons (v : Row) (vs : List Row) :
    diff (gram (v :: vs)) = (v.a-v.b)^2 + diff (gram vs) := by
  simp only [diff,gram]
  grind

theorem residual_cons (v : Row) (vs : List Row) (q k : Int) :
    residual q k (gram (v :: vs)) =
      (2*q*v.x-k*(v.a+v.b))^2 + residual q k (gram vs) := by
  simp only [residual,gram]
  grind

/-- Positivity is derived by summing actual coordinate squares. -/
theorem positive (vs : List Row) (q k : Int) :
    0 ≤ residual q k (gram vs) ∧ 0 ≤ diff (gram vs) := by
  induction vs with
  | nil => simp [residual,gram,diff]
  | cons v vs ih =>
    rw [residual_cons,diff_cons]
    exact ⟨Int.add_nonneg (sq_nonneg _) ih.1,
      Int.add_nonneg (sq_nonneg _) ih.2⟩

/-- Arbitrary dimension. No matrix positivity assumptions remain. -/
theorem finite_bound (vs : List Row) (p q F U : Int)
    (hp : 0 ≤ p) (hq : 0 < q) (ht : 2*p ≤ 3*q)
    (f : Fits p q F U (gram vs)) :
    2*(2*p+q)*U ≤ q*(gram vs).xx := by
  obtain ⟨a,b⟩ := positive vs q (2*p+q)
  exact performance p q F U _ hp hq ht f a b

theorem three_halves (vs : List Row) (F U : Int)
    (f : Fits 3 2 F U (gram vs)) :
    8*U ≤ (gram vs).xx := by
  have h := finite_bound vs 3 2 F U (by decide) (by decide)
    (by decide) f
  omega


/-- On the affine side of a Huber function of threshold 2q, start
at 2(2p+q). The new point is 2(p+q). Both gradients are 2q. -/
def huber (p q : Int) : List Row := [⟨2*(2*p+q),2*q,2*q⟩]

def startGap (p q : Int) := 4*q*(2*p+q)-2*q^2
def endGap (p q : Int) := 2*q*(2*p+q)

/-- The one-step upper bound is exact for this data throughout
the certified step range. Validity of the model as a Huber example
requires a nonnegative step and q positive. -/
theorem huber_witness (p q : Int) :
    Fits p q (startGap p q) (endGap p q) (gram (huber p q)) ∧
    2*(2*p+q)*endGap p q = q*(gram (huber p q)).xx := by
  unfold Fits
  have f :
      A0 q (startGap p q) (gram (huber p q)) = 0 ∧
      A1 p q (endGap p q) (gram (huber p q)) = 0 ∧
      B p q (startGap p q) (endGap p q) (gram (huber p q)) = 0 := by
    simp only [A0,A1,B,diff,startGap,endGap,huber,gram]
    grind
  rw [f.1,f.2.1,f.2.2]
  simp only [endGap,huber,gram]
  grind

/-- At step 3/2 the quadratic with derivative x is also extremal.
Starting at 4, its next point is −2. The two function gaps are 8 and 2. -/
theorem quadratic_witness :
    let vs : List Row := [⟨4,4,-2⟩]
    Fits 3 2 8 2 (gram vs) ∧ 8*2 = (gram vs).xx := by
  simp only [Fits,A0,A1,B,diff,gram]
  decide

end C31.Certificate
