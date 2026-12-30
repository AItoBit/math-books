import C26Lab.Tails
import C26Lab.Slope

set_option warningAsError true

namespace C26.Validation

open Std Lean.Grind C26.Fit
open C26.Sensitivity (axis axis_sq read_axis const_sum cauchy)
open C26.Tails (Mean Positive sum_mean)
attribute [local instance] Semiring.natCast

variable {K Ω I : Type} [Field K] {n d r m : Nat}

open scoped Classical in
noncomputable def indicator (K : Type) [Field K] (p : Prop) : K := if p then 1 else 0

/-! Keep the small-ball constant c explicit. A fixed matrix A is the
error operator. Work with squared observed lengths, avoiding any
choice of square root in the coefficient field. -/

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem dominant (A : Mat K n d) (v x : Vec K d) (s : K)
    (unit : sq v = 1) (eig : mv (tr A) (mv A v) = mix (s^2) 0 v v) :
    s^2*(dot v x)^2 ≤ sq (mv A x) := by
  have pair (z : Vec K d) :
      dot (mv A v) (mv A z) = s^2 * dot v z := by
    rw [dot_swap,dot_adj,eig,dot_mix,dot_swap z]
    grind
  have norm : sq (mv A v) = s^2 := by
    rw [sq,pair,show dot v v = 1 from unit,Semiring.mul_one]
  by_cases zero : s^2 = 0
  · rw [zero,Semiring.zero_mul]
    exact sq_nonneg _
  have p : 0 < s^2 := by have := OrderedRing.sq_nonneg (a := s); grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
  have h := cauchy (mv A v) (mv A x)
  rw [norm,pair] at h
  grind

theorem small (s t u M : K) (obs : s^2*u^2 ≤ M)
    (miss : t^2*M < s^2) : (t*u)^2 < 1 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left obs (OrderedRing.sq_nonneg (a := t))
  have p : 0 < s^2 := by
    have := OrderedRing.sq_nonneg (a := s)
    by_cases z : s^2 = 0
    · rw [z] at h miss
      grind
    grind
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left p).mp
  grind

theorem event_le (p q : Prop) (sub : p → q) : indicator K p ≤ indicator K q := by
  unfold indicator
  split <;> split <;> grind

theorem independent_test (E : Mean Ω K) (mono : Positive E)
    (A : Mat K n d) (v : Vec K d) (s α c : K)
    (unit : sq v = 1) (eig : mv (tr A) (mv A v) = mix (s^2) 0 v v)
    (g : Ω → Fin m → Vec K d) (M : Ω → K)
    (observed : ∀ ω i, sq (mv A (g ω i)) ≤ M ω)
    (q risk : K) (ball : 0 ≤ q ∧ q ≤ 1/α)
    (joint : E.reads (fun ω => indicator K
      (∀ i, (α*c*dot v (g ω i))^2 < 1)) (q^m))
    (failure : E.reads (fun ω => indicator K ((α*c)^2 * M ω < s^2)) risk) :
    risk ≤ (1/α)^m := by
  apply Std.le_trans _ (Slope.powers q _ ball.1 ball.2 m).2
  apply mono failure joint
  intro ω
  apply event_le
  intro bad i
  exact small s _ _ (M ω)
    (Std.le_trans (dominant A v _ s unit eig) (observed ω i)) bad

theorem zero_norm (t M : K) (lo : 0 ≤ M) : ¬ (t^2*M < 0) := by
  have := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := t)) lo
  grind

theorem budget (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (α : K) (m : Nat) :
    (1/10:K)^3 = 1/1000 ∧ (1/α)^(m+m) = (1/α)^m*(1/α)^m := by
  rw [Semiring.pow_add]
  grind

theorem holdout (Q : Mat K d r) (orth : Orthonormal Q) (few : r < d)
    (g : Fin m → Vec K d) (selected : ∀ i, ∃ x, g i = mv Q x) :
    (∀ i, residual Q (g i) = fun _ => 0) ∧
    (∀ x, residual Q (residual Q x) = residual Q x) ∧
    (∀ x, sq (residual Q x) ≤ sq x) ∧
    ∃ y, 0 < sq y ∧ sq (residual Q y) = sq y := by
  have spec := Tails.flat_spectral Q orth 1 few
  simp only [Semiring.one_mul,show (1:K)^2 = 1 by grind] at spec
  refine ⟨?_,?_,spec⟩
  · intro i
    obtain ⟨x,h⟩ := selected i
    rw [h,residual,orth]
    funext j
    unfold sub
    grind
  · intro x
    change sub (residual Q x) (mv Q (mv (tr Q) (residual Q x))) = _
    rw [perpendicular Q orth]
    funext j
    unfold sub
    rw [show mv Q (fun _ => 0) j = 0 from dot_zero _]
    grind

end Order

theorem axes (x : Vec K 2) :
    let Q : Mat K 2 1 := fun i _ => axis 0 i
    residual Q x 0 = 0 ∧ residual Q x 1 = x 1 := by
  intro Q
  have e : mv (tr Q) x 0 = x 0 := read_axis 0 x
  have one (i : Fin 2) :
      mv Q (mv (tr Q) x) i = axis 0 i * x 0 := by
    change dot (Q i) (mv (tr Q) x) = _
    rw [dot]
    simp only [show List.finRange 1 = [0] by decide,total,e]
    unfold Q
    grind
  unfold residual sub
  rw [one,one]
  simp only [axis]
  grind

/-! Coordinates are in a supplied singular basis. The mathematical
inputs are the first moments and centered cross moments of squared
coordinates. Pairwise uncorrelated squares suffice for the variance. -/

theorem weighted_mean (E : Mean Ω K) (x g : Vec K n) (f : Ω → Vec K n)
    (hf : ∀ i, E.reads (fun ω => f ω i) (g i)) :
    E.reads (fun ω => dot x (f ω)) (dot x g) :=
  sum_mean E (List.finRange n) (fun i ω => x i * f ω i)
    (fun i => x i * g i) (fun i => E.scale (x i) (hf i))

theorem weighted_scale (x y : Vec K n) (a : K) :
    dot x (fun i => y i*a) = dot x y*a := by
  rw [dot,dot,CommSemiring.mul_comm _ a,← total_scale]
  congr 1
  funext i
  grind

theorem weighted_cross (E : Mean Ω K) (x y : Vec K n) (f g : Ω → Vec K n)
    (v : K) (cross : ∀ i j, E.reads (fun ω => f ω i*g ω j) (axis i j*v)) :
    E.reads (fun ω => dot x (f ω)*dot y (g ω)) (dot x y*v) := by
  have h (i : Fin n) : E.reads (fun ω => f ω i * dot y (g ω)) (y i*v) := by
    have a := weighted_mean E y (fun j => axis i j*v) (fun ω j => g ω j*f ω i)
      (fun j => by simp only [CommSemiring.mul_comm (g _ j)]; exact cross i j)
    simp only [weighted_scale,dot_swap y (axis i),read_axis] at a
    simp only [CommSemiring.mul_comm (f _ i)]
    exact a
  have t := weighted_mean E x (fun i => y i*v) (fun ω i => f ω i*dot y (g ω)) h
  simp only [weighted_scale] at t
  exact t


def mass (a : Vec K r) := dot a (fun _ => 1)

def estimate (a : Vec K r) (g : Mat K m r) :=
  dot (fun _ => 1/(m:K)) (fun i => dot a (fun j => (g i j)^2))

theorem constant (x y : K) (m : Nat) :
    dot (fun _ : Fin m => x) (fun _ => y) = (m:K)*(x*y) := by
  rw [dot,const_sum,List.length_finRange]

theorem unbiased (E : Mean Ω K) (g : Ω → Mat K m r) (a : Vec K r)
    (nz : (m:K) ≠ 0) (mom : ∀ i j, E.reads (fun ω => (g ω i j)^2) 1) :
    E.reads (fun ω => estimate a (g ω)) (mass a) := by
  have h := weighted_mean E (fun _ : Fin m => 1/(m:K)) (fun _ => mass a)
    (fun ω i => dot a (fun j => (g ω i j)^2))
    (fun i => weighted_mean E a (fun _ => 1) (fun ω j => (g ω i j)^2) (mom i))
  rw [constant,show (m:K)*(1/(m:K)*mass a) = mass a by
    have := Field.mul_inv_cancel nz
    grind] at h
  exact h

theorem deviation (g : Mat K m r) (a : Vec K r) (nz : (m:K) ≠ 0) :
    dot (fun _ : Fin m => 1/(m:K)) (fun i => dot a (fun j => (g i j)^2-1)) =
      estimate a g - mass a := by
  have e : (fun i => dot a (fun j => (g i j)^2-1)) =
      sub (fun i => dot a (fun j => (g i j)^2)) (fun _ => mass a) := by
    funext i
    exact dot_sub a (fun j => (g i j)^2) (fun _ => 1)
  rw [e,dot_sub,constant,estimate]
  have := Field.mul_inv_cancel nz
  grind

theorem variance (E : Mean Ω K) (g : Ω → Mat K m r) (a : Vec K r)
    (nz : (m:K) ≠ 0)
    (cov : ∀ i k j l, E.reads (fun ω => ((g ω i j)^2-1)*((g ω k l)^2-1))
      (axis j l*(2*axis i k))) :
    E.reads (fun ω => (estimate a (g ω)-mass a)^2) (2*sq a/(m:K)) := by
  let f := fun ω i => dot a (fun j => (g ω i j)^2-1)
  have cross (i k : Fin m) : E.reads (fun ω => f ω i*f ω k) (axis i k*(2*sq a)) := by
    have h := weighted_cross E a a (fun ω j => (g ω i j)^2-1)
      (fun ω j => (g ω k j)^2-1) (2*axis i k) (cov i k)
    rw [show dot a a*(2*axis i k) = axis i k*(2*sq a) by unfold sq; grind] at h
    exact h
  have z := weighted_cross E (fun _ => 1/(m:K)) (fun _ => 1/(m:K)) f f (2*sq a) cross
  have p : (m:K)*(1/(m:K)*(1/(m:K)))*(2*sq a) = 2*sq a/(m:K) := by
    have := Field.mul_inv_cancel nz
    grind
  rw [constant,p] at z
  simp only [f,deviation _ _ nz] at z
  simp only [show ∀ x : K, x^2 = x*x from fun x => by grind]
  exact z

def effective (a : Vec K r) := mass a ^ 2 / sq a

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem positive_sum (a : Vec K r) (nn : ∀ i, 0 ≤ a i) (xs : List (Fin r)) :
    0 ≤ total xs a ∧ total xs (fun i => a i*a i) ≤ (total xs a)^2 := by
  induction xs with
  | nil => rw [total,total]; grind
  | cons i xs ih =>
    rw [total,total]
    have := nn i
    have := OrderedRing.mul_nonneg (nn i) ih.1
    grind

theorem sandwich (a : Vec K r) (nn : ∀ i, 0 ≤ a i) (pos : 0 < sq a) :
    1 ≤ effective a ∧ effective a ≤ (r:K) := by
  have lo : sq a ≤ mass a ^ 2 := by
    simp only [mass,sq,dot,Semiring.mul_one]
    exact (positive_sum a nn _).2
  have hi := cauchy a (fun _ => 1)
  rw [show sq (fun _ : Fin r => (1:K)) = (r:K) by
    rw [sq,constant,Semiring.one_mul,Semiring.mul_one]] at hi
  change mass a ^ 2 ≤ sq a*(r:K) at hi
  unfold effective
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp <;>
    rw [Field.div_mul_cancel (by grind)] <;> grind

end Order

theorem equal_weights (r : Nat) (a : K) (nz : (r:K)*a ≠ 0) :
    effective (fun _ : Fin r => a) = (r:K) := by
  rw [effective,mass,sq,constant,constant]
  have e : (r:K)*(a*a) ≠ 0 := by
    intro z
    have := Field.mul_inv_cancel nz
    grind
  have := Field.mul_inv_cancel e
  grind

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem chebyshev (E : Mean Ω K) (mono : Positive E) (x : Ω → K) (F V p : K)
    (moment : E.reads (fun ω => (x ω-F)^2) V)
    (event : E.reads (fun ω => indicator K (F^2 ≤ 25*(x ω-F)^2)) p) :
    F^2*p ≤ 25*V := by
  apply mono (E.scale _ event) (E.scale _ moment)
  intro ω
  have := OrderedRing.sq_nonneg (a := x ω-F)
  unfold indicator
  split <;> grind

theorem sufficient (m q F p : K) (pm : 0 < m) (pf : 0 < F^2)
    (risk : F^2*p ≤ 25*(2*q/m)) (cost : 500*q ≤ m*F^2) :
    10*p ≤ 1 := by
  have h := (Field.IsOrdered.mul_le_mul_iff_of_pos_right pm).mpr risk
  rw [Semiring.mul_assoc 25,Field.div_mul_cancel (by grind)] at h
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos pm pf)).mp
  grind

theorem effective_budget (a : Vec K r) (pos : 0 < sq a) (m : K) :
    500 ≤ m*effective a ↔ 500*sq a ≤ m*(mass a)^2 := by
  unfold effective
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right pos,
    Semiring.mul_assoc m,Field.div_mul_cancel (by grind)]

theorem floor_budget (m : K) :
    (500 ≤ m*10 ↔ 50 ≤ m) ∧ (500 ≤ m*1 ↔ 500 ≤ m) := by grind

theorem uneven (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let F : K := 1+100*(1/100)
    let q : K := 1+100*(1/100)^2
    F = 2 ∧ q = 101/100 ∧ F^2/q = 400/101 ∧
      126*F^2 < 500*q ∧ 500*q ≤ 127*F^2 := by
  dsimp only
  grind

end Order
end C26.Validation
