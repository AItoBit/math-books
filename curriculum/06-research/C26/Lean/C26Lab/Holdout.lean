import C26Lab.Range
import C26Lab.Powers
import C26Lab.Tails

set_option warningAsError true

namespace C26.Holdout

open Std Lean.Grind C26.Fit
open C26.Transfer (compose compose_apply)
open C26.Projection (energy columns col_product by_action preserve plus action_plus nonnegative)
open C26.Sensitivity (axis axis_sq read_axis axis_image const_sum)
open C26.Tails (Mean Positive Column FullRows sum_mean)
attribute [local instance] Semiring.natCast

variable {K Ω Ξ I : Type} [Field K] {n m d k s r t : Nat}

/-! A separate regression. The rows of U are minimum right inverse
columns of the transpose of H. No independent randomness is required
for the regression, update or error decomposition. -/

def InverseFit (H : Mat K s r) (U : Mat K r s) :=
  ∀ i, Column (tr H) i (U i)

theorem left (H : Mat K s r) (U : Mat K r s) (inv : InverseFit H U)
    (x : Vec K r) : mv U (mv H x) = x := by
  funext i
  change dot (U i) (mv H x) = x i
  rw [dot_swap,dot_adj,(inv i).1,dot_swap,read_axis]

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem regression (H : Mat K s r) (U : Mat K r s) (inv : InverseFit H U)
    (b : Vec K s) : Minimizes H b (mv U b) ∧
    ∀ z, Minimizes H b z → z = mv U b := by
  have pd (x : Vec K r) (nx : x ≠ (fun _ => 0)) : 0 < sq (mv H x) := by
    have nz : sq (mv H x) ≠ 0 := by
      intro z
      apply nx
      rw [← left H U inv x,(sq_zero _).mp z]
      funext i
      exact dot_zero (U i)
    have := sq_nonneg (mv H x)
    grind
  obtain ⟨x,hx,unique⟩ := Ridge.full_rank_fit H b pd
  have e : mv U b = x := by
    have norm := (all_directions H _).mp (optimal_normal H b x hx)
    conv => rhs; rw [← left H U inv x]
    funext i
    obtain ⟨y,hy⟩ := (inv i).2
    have a := norm y
    change mv H y = U i at hy
    rw [hy,dot_sub] at a
    change dot (U i) b = dot (U i) (mv H x)
    grind
  rw [e]
  exact ⟨hx,unique⟩

end Order

theorem updates (A B : Mat K n d) (P : Mat K s n) (W : Mat K d k) :
    compose (plus A B) W = plus (compose A W) (compose B W) ∧
    compose P (plus A B) = plus (compose P A) (compose P B) := by
  constructor <;> apply by_action <;> intro x <;>
    simp only [action_plus,compose_apply,mv_mix]

theorem recovery (A : Mat K n d) (Q : Mat K n r) (J : Mat K n t)
    (D : Mat K t d) (decomp : Range.lost A Q = compose J D)
    (P : Mat K s n) (U : Mat K r s) (inv : InverseFit (compose P Q) U) :
    compose U (compose P A) =
      plus (Range.coordinates A Q) (compose U (compose (compose P J) D)) := by
  apply by_action
  intro x
  have e := congrArg (fun E => mv E x) decomp
  change mv (Range.lost A Q) x = mv (compose J D) x at e
  rw [Range.lost,Range.err,Range.action,compose_apply,compose_apply] at e
  have split : mv A x =
      mix 1 1 (mv Q (mv (Range.coordinates A Q) x)) (mv J (mv D x)) := by
    funext i
    have a := congrFun e i
    unfold sub at a
    unfold mix
    grind
  rw [compose_apply,compose_apply,split,mv_mix,mv_mix,← compose_apply P Q,left _ _ inv,
    action_plus,compose_apply,compose_apply,compose_apply]

theorem reconstructed (A : Mat K n d) (Q : Mat K n r) (orth : Orthonormal Q)
    (J : Mat K n t) (oj : Orthonormal J)
    (D : Mat K t d) (decomp : Range.lost A Q = compose J D)
    (P : Mat K s n) (U : Mat K r s) (inv : InverseFit (compose P Q) U) :
    energy (Range.err A Q (compose U (compose P A))) =
      energy D + energy (compose U (compose (compose P J) D)) := by
  have diff (B C : Mat K r d) :
      energy (Range.difference B (plus B C)) = energy C := by
    have row (i : Fin r) :
        Range.difference B (plus B C) i = mix (-1) 0 (C i) (C i) := by
      funext j
      unfold Range.difference sub plus Projection.blend mix
      grind
    have e (i : Fin r) : sq (Range.difference B (plus B C) i) = sq (C i) := by
      rw [row,Leverage.combination]
      grind
    simp only [energy,e]
  rw [Range.frobenius _ _ orth,recovery A Q J D decomp P U inv,
      diff,decomp,preserve _ _ oj]

/-! Expectations are partial relations as in Chapter 33. Supply the
individual centered means and the covariance of the entries. -/

def Centered (E : Mean Ω K) (Z : Ω → Mat K s t) :=
  ∀ i j, E.reads (fun ω => Z ω i j) 0

def White (E : Mean Ω K) (Z : Ω → Mat K s t) :=
  ∀ i j a b, E.reads (fun ω => Z ω i a * Z ω j b) (axis i j * axis a b)

theorem dot_mean (E : Mean Ω K) (x g : Vec K n) (f : Ω → Vec K n)
    (hf : ∀ i, E.reads (fun ω => f ω i) (g i)) :
    E.reads (fun ω => dot x (f ω)) (dot x g) :=
  sum_mean E (List.finRange n) (fun i ω => x i * f ω i)
    (fun i => x i * g i) (fun i => E.scale (x i) (hf i))

theorem dot_times (x y : Vec K n) (a : K) :
    dot x (fun i => y i*a) = dot x y*a := by
  rw [dot,dot,CommSemiring.mul_comm _ a,← total_scale]
  congr 1
  funext i
  grind

theorem dot_cov (E : Mean Ω K) (x : Vec K n) (f g : Ω → Vec K n)
    (v : K) (cross : ∀ i j, E.reads (fun ω => f ω i*g ω j) (axis i j*v)) :
    E.reads (fun ω => dot x (f ω)*dot x (g ω)) (sq x*v) := by
  have h (i : Fin n) : E.reads (fun ω => f ω i * dot x (g ω)) (x i*v) := by
    have a := dot_mean E x (fun j => axis i j*v) (fun ω j => g ω j*f ω i)
      (fun j => by simp only [CommSemiring.mul_comm (g _ j)]; exact cross i j)
    simp only [dot_times,dot_swap x (axis i),read_axis] at a
    simp only [CommSemiring.mul_comm (f _ i)]
    exact a
  have t := dot_mean E x (fun i => x i*v) (fun ω i => f ω i*dot x (g ω)) h
  simp only [dot_times] at t
  exact t

theorem mean_entry (E : Mean Ω K) (Z : Ω → Mat K s t) (zero : Centered E Z)
    (u : Vec K s) (x : Vec K t) :
    E.reads (fun ω => dot u (mv (Z ω) x)) 0 := by
  have h (i : Fin s) : E.reads (fun ω => mv (Z ω) x i) 0 := by
    have a := dot_mean E x (fun _ => 0) (fun ω => Z ω i) (zero i)
    rw [dot_zero] at a
    simp only [dot_swap x] at a
    exact a
  have b := dot_mean E u (fun _ => 0) (fun ω => mv (Z ω) x) h
  rw [dot_zero] at b
  exact b

theorem second_entry (E : Mean Ω K) (Z : Ω → Mat K s t) (white : White E Z)
    (u : Vec K s) (x : Vec K t) :
    E.reads (fun ω => dot u (mv (Z ω) x)*dot u (mv (Z ω) x)) (sq u*sq x) := by
  apply dot_cov E u (fun ω => mv (Z ω) x) (fun ω => mv (Z ω) x)
  intro i j
  have a := dot_cov E x (fun ω => Z ω i) (fun ω => Z ω j) (axis i j)
    (fun a b => by rw [CommSemiring.mul_comm (axis a b)]; exact white i j a b)
  rw [CommSemiring.mul_comm (sq x)] at a
  simp only [dot_swap x] at a
  exact a

theorem entry (U : Mat K r s) (Z : Mat K s t) (D : Mat K t d)
    (i : Fin r) (j : Fin d) :
    compose U (compose Z D) i j = dot (U i) (mv Z (tr D j)) := by
  change tr (compose U (compose Z D)) j i = _
  rw [col_product,col_product]
  rfl

theorem mean_product (E : Mean Ω K) (Z : Ω → Mat K s t) (white : White E Z)
    (U : Mat K r s) (D : Mat K t d) :
    E.reads (fun ω => energy (compose U (compose (Z ω) D))) (energy D*energy U) := by
  have row (i : Fin r) : E.reads (fun ω => sq (compose U (compose (Z ω) D) i))
      (energy D*sq (U i)) := by
    have col (j : Fin d) :
        E.reads (fun ω => compose U (compose (Z ω) D) i j*compose U (compose (Z ω) D) i j)
        (sq (U i)*sq (tr D j)) := by
      simp only [entry]
      exact second_entry E Z white (U i) (tr D j)
    have h := sum_mean E (List.finRange d)
      (fun j ω => compose U (compose (Z ω) D) i j*compose U (compose (Z ω) D) i j)
      (fun j => sq (U i)*sq (tr D j)) col
    rw [total_scale] at h
    rw [columns D,CommSemiring.mul_comm]
    exact h
  have g := sum_mean E (List.finRange r)
    (fun i ω => sq (compose U (compose (Z ω) D) i)) (fun i => energy D*sq (U i)) row
  rw [total_scale] at g
  exact g

theorem unbiased (E : Mean Ω K) (Z : Ω → Mat K s t) (zero : Centered E Z)
    (U : Mat K r s) (D : Mat K t d) (B : Mat K r d) (i : Fin r) (j : Fin d) :
    E.reads (fun ω => plus B (compose U (compose (Z ω) D)) i j) (B i j) := by
  have h := E.plus (E.const (B i j)) (mean_entry E Z zero (U i) (tr D j))
  simp only [plus,Projection.blend,mix,Semiring.one_mul,entry]
  rw [Semiring.add_zero] at h
  exact h

def Iterated (F : Mean Ξ K) (E : Mean Ω K) (f : Ξ → Ω → K) (a : K) :=
  ∃ g, F.reads g a ∧ ∀ ξ, E.reads (f ξ) (g ξ)

theorem conditional_recovery (F : Mean Ξ K) (E : Mean Ω K)
    (A : Mat K n d) (Q : Mat K n r) (orth : Orthonormal Q)
    (J : Mat K n t) (oj : Orthonormal J)
    (D : Mat K t d) (decomp : Range.lost A Q = compose J D)
    (P : Ξ → Ω → Mat K s n) (U : Ξ → Mat K r s)
    (inv : ∀ ξ ω, InverseFit (compose (P ξ ω) Q) (U ξ))
    (white : ∀ ξ, White E (fun ω => compose (P ξ ω) J))
    (mom : F.reads (fun ξ => energy (U ξ)) ((r:K)/((s:K)-(r:K)-1))) :
    Iterated F E (fun ξ ω => energy (Range.err A Q (compose (U ξ) (compose (P ξ ω) A))))
      ((1+(r:K)/((s:K)-(r:K)-1))*energy (Range.lost A Q)) := by
  rw [decomp,preserve _ _ oj]
  refine ⟨fun ξ => energy D + energy D*energy (U ξ),?_,?_⟩
  · rw [show (1+(r:K)/((s:K)-(r:K)-1))*energy D =
        energy D + energy D*((r:K)/((s:K)-(r:K)-1)) by grind]
    exact F.plus (F.const (energy D)) (F.scale (energy D) mom)
  · intro ξ
    have h (ω : Ω) := reconstructed A Q orth J oj D decomp (P ξ ω) (U ξ) (inv ξ ω)
    simp only [h]
    exact E.plus (E.const (energy D)) (mean_product E _ (white ξ) (U ξ) D)

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem gaussian_input (F : Mean Ξ K) (H : Ξ → Mat K s r)
    (rank : ∀ ξ, FullRows (tr (H ξ))) (wide : 1 < (s:K)-(r:K))
    (law : ∀ j w, (∀ ξ, Tails.Removed (tr (H ξ)) j (w ξ)) →
      Tails.RadialLaw F w ((s:K)-(r:K)+1)) :
    ∃ U : Ξ → Mat K r s, (∀ ξ, InverseFit (H ξ) (U ξ)) ∧
      F.reads (fun ξ => energy (U ξ)) ((r:K)/((s:K)-(r:K)-1)) := by
  obtain ⟨V,mv',av⟩ := Tails.mean_minimum F (fun ξ => tr (H ξ)) rank _ wide law
  refine ⟨fun ξ => tr (V ξ),mv',?_⟩
  have e : (fun ξ => energy (tr (V ξ))) = fun ξ => energy (V ξ) :=
    funext (fun ξ => (columns (V ξ)).symm)
  rw [e]
  exact av

def factor (s r : K) := 1+r/(s-r-1)

theorem cancel (s r : K) (wide : r+1 < s) : factor s r = (s-1)/(s-r-1) := by
  have := Field.mul_inv_cancel (show s-r-1 ≠ 0 by grind)
  unfold factor
  grind

theorem rank_order (s l r t : K) (sample : l+1 < s) (bound : r ≤ l)
    (pos : 0 ≤ t) : t/(s-r-1) ≤ t/(s-l-1) := by
  have p : 0 < s-r-1 := by grind
  have q : 0 < s-l-1 := by grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  rw [Field.div_mul_cancel (by grind)]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right q).mp
  rw [Semiring.mul_assoc,CommSemiring.mul_comm (s-r-1),← Semiring.mul_assoc,
    Field.div_mul_cancel (by grind)]
  exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) pos

theorem allocation_bound (E : Mean Ω K) (mono : Positive E)
    (s l k T b a : K) (rank loss : Ω → K) (hl : 0 ≤ l) (sample : l+1 < s)
    (bound : ∀ ω, rank ω ≤ l) (pos : ∀ ω, 0 ≤ loss ω)
    (first : E.reads loss b) (range : b ≤ factor l k * T)
    (tower : E.reads (fun ω => factor s (rank ω)*loss ω) a) :
    a ≤ factor s l * factor l k * T := by
  have h : a ≤ factor s l * b := by
    apply mono tower (E.scale _ first)
    intro ω
    apply OrderedRing.mul_le_mul_of_nonneg_right _ (pos ω)
    have := bound ω
    rw [cancel _ _ (by grind),cancel _ _ sample]
    exact rank_order _ _ _ _ sample this (by grind)
  have nn : 0 ≤ factor s l := by
    rw [cancel _ _ sample]
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < s-l-1 by grind)).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  rw [Semiring.mul_assoc]
  exact Std.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left range nn)

theorem average_pair (E : Mean Ω K) (x y : Ω → K) (a b : K)
    (xx : E.reads (fun ω => x ω^2) a) (yy : E.reads (fun ω => y ω^2) b)
    (center : E.reads (fun ω => x ω*y ω) 0) :
    E.reads (fun ω => ((x ω+y ω)/2)^2) ((a+b)/4) := by
  have h := E.scale (1/4) (E.plus (E.plus xx yy) (E.scale 2 center))
  have t := Field.mul_inv_cancel (show (2:K) ≠ 0 by grind)
  have u := Field.mul_inv_cancel (show (4:K) ≠ 0 by grind)
  have e : (fun ω => ((x ω+y ω)/2)^2) =
      fun ω => 1/4 * ((x ω^2+y ω^2)+2*(x ω*y ω)) := by
    funext ω
    grind
  rw [e,show (a+b)/4 = 1/4*((a+b)+2*0) by grind]
  exact h

theorem batches (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    (factor (32:K) 10 - 1)/2 = 5/21 ∧ factor (64:K) 10 - 1 = 10/53 ∧
      (10:K)/53 < 5/21 := by
  unfold factor
  grind

end Order

def plan (l : K) := factor (64-l) l * factor l 8

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem allocation (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    plan (16:K) < plan 12 ∧ plan (16:K) < plan 24 ∧
      plan (18:K) < plan 16 ∧ plan (18:K) = 85/27 := by
  unfold plan factor
  grind

theorem best_split (l : K) (first : 10 ≤ l) (second : l ≤ 31)
    (grid : l < 18 ∨ 19 ≤ l) : 85/27 < plan l := by
  have p : 0 < 64-l-l-1 := by grind
  have q : 0 < l-8-1 := by grind
  have gap : 0 < (l-18)*(143*l-2583) := by
    rcases grid with lo | hi
    · have := OrderedRing.mul_pos (show 0 < 18-l by grind) (show 0 < 2583-143*l by grind)
      grind
    · exact OrderedRing.mul_pos (by grind) (by grind)
  rw [plan,cancel _ _ (by grind),cancel _ _ (by grind)]
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right q).mp
  rw [Semiring.mul_assoc _ ((l-1)/(l-8-1)),Field.div_mul_cancel (by grind)]
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
  rw [Semiring.mul_assoc _ (l-1),CommSemiring.mul_comm (l-1),← Semiring.mul_assoc,
      Field.div_mul_cancel (by grind)]
  have a : (85:K)/27*27=85 := Field.div_mul_cancel (by grind)
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show (0:K) < 27 by grind)).mp
  have e : 85/27*(l-8-1)*(64-l-l-1)*27 = 85*(l-8-1)*(64-l-l-1) := by grind
  rw [e]
  grind

end Order

theorem blind (P : Mat K s n) (small : s < n) :
    ∃ x y : Vec K n, x ≠ y ∧ mv P x = mv P y := by
  have lin : Dimension.Linear (mv P) := by
    intro a b x y i
    exact congrFun (mv_mix P a b x y) i
  obtain ⟨x,⟨i,ni⟩,zero⟩ := Dimension.kernel (mv P) lin small
  refine ⟨x,fun _ => 0,fun e => ni (congrFun e i),?_⟩
  funext j
  exact (zero j).trans (dot_zero (P j)).symm

theorem axis_blind (a b : K) (ne : a ≠ b) :
    let P : Mat K 1 2 := fun _ => axis 1
    let x : K → Vec K 2 := fun t => mix t 0 (axis 0) (axis 0)
    mv P (x a) = mv P (x b) ∧ x a ≠ x b := by
  intro P x
  constructor
  · funext i
    change dot (axis 1) (x a) = dot (axis 1) (x b)
    rw [read_axis,read_axis]
    simp only [x,mix,axis]
    grind
  · intro h
    have e := congrFun h 0
    simp only [x,mix,axis] at e
    grind

/-! A shifted system. Express spectral assumptions as bounds on
quadratic forms. A change of variable normalizing the denominator is
supplied explicitly. There is no simultaneous diagonalization. -/

def shifted (A : Mat K n n) (l : K) (x : Vec K n) :=
  dot x (mv A x) + l*sq x

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem quotient (m a l t e : K) (pl : 0 < l) (pt : 0 < t) (pe : 0 ≤ e)
    (lower : l*t ≤ m) (order : 0 ≤ a) (residual : a ≤ e*t) :
    0 < m ∧ 1 ≤ (m+a)/m ∧ (m+a)/m ≤ 1+e/l := by
  have pm : 0 < m := Std.lt_of_lt_of_le (OrderedRing.mul_pos pl pt) lower
  refine ⟨pm,?_,?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pm).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pm).mp
    rw [Field.div_mul_cancel (by grind)]
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pl).mp
    have h : (1+e/l)*m*l = (l+e)*m := by
      have := Field.mul_inv_cancel (show l ≠ 0 by grind)
      grind
    rw [h]
    have := OrderedRing.mul_le_mul_of_nonneg_left lower pe
    have := OrderedRing.mul_le_mul_of_nonneg_left residual (Std.le_of_lt pl)
    grind

theorem eigen (A N W B : Mat K n n) (l e : K) (pl : 0 < l) (pe : 0 ≤ e)
    (psd : ∀ x, 0 ≤ dot x (mv N x))
    (band : ∀ x, 0 ≤ dot x (mv A x)-dot x (mv N x) ∧
      dot x (mv A x)-dot x (mv N x) ≤ e*sq x)
    (normalize : ∀ y, shifted N l (mv W y) = sq y)
    (transform : ∀ y, shifted A l (mv W y) = dot y (mv B y))
    (v : Vec K n) (pos : 0 < sq v) (μ : K)
    (pair : mv B v = mix μ 0 v v) :
    1 ≤ μ ∧ μ ≤ 1+e/l := by
  let x := mv W v
  have b : shifted N l x = sq v := normalize v
  have a : shifted A l x = μ*sq v := by
    rw [show x = mv W v from rfl,transform,pair,dot_mix,sq]
    grind
  have nn : 0 < sq x := by
    have nz : sq x ≠ 0 := by
      intro z
      rw [shifted,z,(sq_zero _).mp z,dot_swap,dot_zero] at b
      grind
    have := sq_nonneg x
    grind
  have h := quotient (shifted N l x) _ l (sq x) e pl nn pe
    (by have := psd x; unfold shifted; grind) (band x).1 (band x).2
  have f : shifted N l x + (dot x (mv A x)-dot x (mv N x)) = μ*sq v := by
    unfold shifted at *
    grind
  rw [f,b,show μ*sq v/sq v = μ by
    have := Field.mul_inv_cancel (show sq v ≠ 0 by grind)
    grind] at h
  exact h.2

theorem condition (a b l e : K) (low : 1 ≤ a) (hi : b ≤ 1+e/l)
    (pl : 0 < l) (pe : 0 ≤ e) : b/a ≤ 1+e/l := by
  have q : 0 ≤ 1+e/l := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pl).mp
    rw [show (1+e/l)*l = l+e by have := Field.mul_inv_cancel (show l ≠ 0 by grind); grind]
    grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < a by grind)).mp
  rw [Field.div_mul_cancel (by grind)]
  have := OrderedRing.mul_le_mul_of_nonneg_left low q
  grind

end Order

def solve (U : Mat K n r) (w : Vec K r) (l : K) (b : Vec K n) : Vec K n :=
  mix 1 (1/l) (mv U (fun j => mv (tr U) b j / (w j+l))) (residual U b)

theorem inverse (U : Mat K n r) (orth : Orthonormal U)
    (w : Vec K r) (l : K) (nz : l ≠ 0) (sep : ∀ j, w j + l ≠ 0) (b : Vec K n) :
    let y := solve U w l b
    mix 1 l (mv U (Powers.diag w (mv (tr U) y))) y = b := by
  let c : Vec K r := fun j => mv (tr U) b j / (w j+l)
  intro y
  have along : mv (tr U) y = c := by
    unfold y solve
    rw [mv_mix,orth,perpendicular U orth]
    funext j
    unfold mix c
    grind
  have e : mix 1 l (Powers.diag w c) c = mv (tr U) b := by
    funext j
    unfold mix Powers.diag
    have a : c j * (w j + l) = mv (tr U) b j := Field.div_mul_cancel (sep j)
    grind
  have a := congrArg (mv U) e
  rw [mv_mix] at a
  rw [along]
  funext i
  have h := congrFun a i
  change mix 1 l (mv U (Powers.diag w c)) (mix 1 (1/l) (mv U c) (residual U b)) i = _
  unfold mix at h
  unfold mix residual sub
  have := Field.mul_inv_cancel nz
  grind

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem flat (l : K) (pos : 0 < l) (m : Nat) (hm : 0 < m) :
    let A : Mat K m m := fun i => mix l 0 (axis i) (axis i)
    (∀ x, dot x (mv A x) = l*sq x) ∧
    (∃ x, sq x = 1 ∧ dot x (mv A x) = l) ∧
    1 + total (List.finRange m) (fun i => A i i)/l = 1+(m:K) ∧
    1 + l/l = 2 := by
  intro A
  have e (x : Vec K m) : mv A x = mix l 0 x x := by
    funext i
    change dot (mix l 0 (axis i) (axis i)) x = _
    rw [dot_swap,dot_mix,dot_swap x,read_axis]
    rfl
  have eq (x : Vec K m) : dot x (mv A x) = l*sq x := by
    rw [e,dot_mix,sq]
    grind
  have diag (i : Fin m) : A i i = l := by
    simp only [A,mix,axis,ite_true]
    grind
  have := Field.mul_inv_cancel (show l ≠ 0 by grind)
  refine ⟨eq,⟨axis ⟨0,hm⟩,axis_sq _ _,?_⟩,?_,by grind⟩
  · rw [eq,axis_sq,Semiring.mul_one]
  · simp only [diag,const_sum,List.length_finRange]
    grind

theorem excess (x : Vec K 2) :
    let N := Range.diag (9:K) 0
    dot x (mv N x) = 9*(x 0)^2 ∧
    0 ≤ dot x (mv N x) ∧
    sq x ≤ shifted N 1 x ∧ shifted N 1 x ≤ 10*sq x := by
  have a := Range.diag_action 9 0 x
  dsimp only [shifted]
  rw [Ridge.two,a.1,a.2,Range.sq_pair]
  have := OrderedRing.sq_nonneg (a := x 0)
  have := OrderedRing.sq_nonneg (a := x 1)
  grind

theorem wrong_order (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    let N := Range.diag (9:K) 0
    let q := fun x => sq x / shifted N 1 x
    q (axis 0) = 1/10 ∧ q (axis 1) = 1 ∧ q (axis 1)/q (axis 0) = 10 ∧
      q (axis 0) < 1 ∧ -dot (axis 1) (mv N (axis 1)) = 0 := by
  intro N q
  have a : q (axis 0) = 1/10 := by
    unfold q N shifted
    rw [axis_sq,(excess _).1]
    simp only [axis,ite_true]
    grind
  have b : dot (axis 1) (mv N (axis 1)) = 0 := by
    rw [show N = Range.diag 9 0 from rfl,(excess _).1]
    simp only [axis]
    grind
  have c : q (axis 1) = 1 := by
    unfold q shifted
    rw [axis_sq,b]
    grind
  rw [a,b,c]
  grind

end Order

/-! Chebyshev comparison in eigen-coordinates. The error comparison
for the method is a separate input, as is the change to this basis.
The interval has been rescaled to start at one. -/

def coord (h v : K) := (h^2+1-2*v)/(h^2-1)
def rate (h : K) := (h-1)/(h+1)

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem stretch (h v : K) (large : 1 < h) (lo : 1 ≤ v) (hi : v ≤ h^2) :
    -1 ≤ coord h v ∧ coord h v ≤ 1 := by
  have p : 0 < h^2-1 := by
    have := OrderedRing.mul_pos (show 0 < h-1 by grind) (show 0 < h+1 by grind)
    grind
  unfold coord
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp <;>
    rw [Field.div_mul_cancel (by grind)] <;> grind

theorem exterior (h : K) (large : 1 < h) (j : Nat) :
    1 ≤ (2*(rate h)^j)*Powers.T (coord h 0) j := by
  let a := (h+1)/(h-1)
  have p : a*rate h = 1 := by
    have := Field.mul_inv_cancel (show h-1 ≠ 0 by grind)
    have := Field.mul_inv_cancel (show h+1 ≠ 0 by grind)
    unfold rate a
    grind
  have e : a+rate h = 2*coord h 0 := by
    have nz : h^2-1 ≠ 0 := by
      have := OrderedRing.mul_pos (show 0 < h-1 by grind) (show 0 < h+1 by grind)
      grind
    have := Field.mul_inv_cancel nz
    have u : a*(h-1) = h+1 := Field.div_mul_cancel (by grind)
    have v : rate h*(h+1) = h-1 := Field.div_mul_cancel (by grind)
    have eq : (a+rate h)*(h^2-1) = 2*(h^2+1) := by grind
    unfold coord
    grind
  have product (i : Nat) : a^i*(rate h)^i = 1 := by
    induction i with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero,Semiring.one_mul]
    | succ i ih =>
      rw [Semiring.pow_succ,Semiring.pow_succ]
      grind
  have eq : (2*(rate h)^j)*Powers.T (coord h 0) j = 1 + ((rate h)^j)^2 := by
    have := congrArg (fun x => x*(rate h)^j) (Powers.exterior _ _ _ e p j).1
    have := product j
    grind
  rw [eq]
  have := OrderedRing.sq_nonneg (a := (rate h)^j)
  grind

theorem component (h v x y : K) (large : 1 < h) (lo : 1 ≤ v) (hi : v ≤ h^2)
    (j : Nat) (trial : Powers.T (coord h 0) j*y = Powers.T (coord h v) j*x) :
    v*y^2 ≤ (2*(rate h)^j)^2*(v*x^2) := by
  have b := stretch h v large lo hi
  have d := Powers.bounded _ j b.1 b.2
  have p := exterior h large j
  let c := 2*(rate h)^j
  let z := Powers.T (coord h 0) j
  have a : 1 ≤ (c*z)^2 := by
    have q : 1 ≤ c*z := p
    have := OrderedRing.mul_nonneg (show 0 ≤ c*z-1 by grind) (show 0 ≤ c*z+1 by grind)
    grind
  have l := OrderedRing.mul_le_mul_of_nonneg_right a (OrderedRing.sq_nonneg (a := y))
  have r := OrderedRing.mul_le_mul_of_nonneg_right d (OrderedRing.sq_nonneg (a := c*x))
  have e : (c*z)^2*y^2 = (Powers.T (coord h v) j)^2*(c*x)^2 := by
    change z*y = _ at trial
    grind
  rw [e] at l
  have q : y^2 ≤ c^2*x^2 := by grind
  have w := OrderedRing.mul_le_mul_of_nonneg_left q (show 0 ≤ v by grind)
  change v*y^2 ≤ c^2*(v*x^2)
  grind

def errorEnergy (v x : Vec K n) := total (List.finRange n) (fun i => v i*(x i)^2)

theorem cg_comparison (v x y : Vec K n) (h : K) (large : 1 < h)
    (spectrum : ∀ i, 1 ≤ v i ∧ v i ≤ h^2) (j : Nat)
    (trial : ∀ i, Powers.T (coord h 0) j*y i = Powers.T (coord h (v i)) j*x i)
    (final : K) (minimizes : final ≤ errorEnergy v y) :
    final ≤ (2*(rate h)^j)^2*errorEnergy v x := by
  apply Std.le_trans minimizes
  unfold errorEnergy
  rw [← total_scale]
  apply Powers.sum_le
  intro i
  exact component _ _ _ _ large (spectrum i).1 (spectrum i).2 j (trial i)

theorem seven (e l h a b : K) (pl : 0 < l) (resid : e ≤ 3*l)
    (bound : h^2 ≤ 1+e/l) (one : 1 ≤ h) (start : 0 < a)
    (cg : b ≤ (2*(rate h)^7)*a) : 1000*b < a := by
  have u : 1+e/l ≤ 4 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pl).mp
    rw [show (1+e/l)*l = l+e by have := Field.mul_inv_cancel (show l ≠ 0 by grind); grind]
    grind
  have hi : h ≤ 2 := Ridge.from_square _ _ (by grind) (by grind)
  have p : 0 ≤ rate h ∧ rate h ≤ 1/3 := by
    unfold rate
    constructor <;>
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < h+1 by grind)).mp <;>
      rw [Field.div_mul_cancel (by grind)] <;> grind
  have a1 := (Slope.powers _ _ p.1 p.2 7).2
  have a2 : (2000:K)*(1/3)^7 < 1 := by grind
  have small : 0 < 1-2000*(rate h)^7 := by grind
  have := OrderedRing.mul_pos small start
  grind


theorem cg_norm (v x y : Vec K n) (h : K) (large : 1 < h)
    (spectrum : ∀ i, 1 ≤ v i ∧ v i ≤ h^2) (j : Nat)
    (trial : ∀ i, Powers.T (coord h 0) j*y i = Powers.T (coord h (v i)) j*x i)
    (a b : K) (start : 0 ≤ a) (units : errorEnergy v x = a^2)
    (minimizes : b^2 ≤ errorEnergy v y) : b ≤ (2*(rate h)^j)*a := by
  have p : 0 ≤ rate h := by
    unfold rate
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < h+1 by grind)).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  have q := Powers.pow_nn _ p j
  apply Ridge.from_square _ _ (OrderedRing.mul_nonneg (by grind) start)
  have e := cg_comparison v x y h large spectrum j trial _ minimizes
  rw [units] at e
  rw [show (2*(rate h)^j*a)^2 = (2*(rate h)^j)^2*a^2 by grind]
  exact e

theorem scalar_step (B : Mat K n n) (p : K) (hp : 0 < p)
    (scalar : ∀ x, mv B x = mix p 0 x x) (b y : Vec K n) :
    mv B (mix 1 (1/p) y (sub b (mv B y))) = b := by
  rw [scalar,scalar]
  funext i
  unfold mix sub
  have := Field.mul_inv_cancel (show p ≠ 0 by grind)
  grind

theorem averaged_energy (E : Mean Ω K) (X Y : Ω → Mat K r d) (a b : K)
    (first : E.reads (fun ω => energy (X ω)) a)
    (second : E.reads (fun ω => energy (Y ω)) b)
    (uncorrelated : ∀ i j, E.reads (fun ω => X ω i j * Y ω i j) 0) :
    E.reads (fun ω => energy (Projection.blend (1/2) (1/2) (X ω) (Y ω))) ((a+b)/4) := by
  have cross (i : Fin r) : E.reads (fun ω => dot (X ω i) (Y ω i)) 0 := by
    have g := sum_mean E (List.finRange d) (fun j ω => X ω i j * Y ω i j)
      (fun _ => 0) (uncorrelated i)
    rw [total_zero] at g
    exact g
  have all := sum_mean E (List.finRange r) (fun i ω => dot (X ω i) (Y ω i))
    (fun _ => 0) cross
  rw [total_zero] at all
  have h := E.scale (1/4) (E.plus (E.plus first second) (E.scale 2 all))
  have vec (x y : Vec K d) :
      sq (mix (1/2) (1/2) x y) = 1/4*((sq x+sq y)+2*dot x y) := by
    rw [Leverage.combination]
    grind
  have mat (ω : Ω) : energy (Projection.blend (1/2) (1/2) (X ω) (Y ω)) =
      1/4*((energy (X ω)+energy (Y ω))+2*total (List.finRange r)
        (fun i => dot (X ω i) (Y ω i))) := by
    simp only [energy,Projection.blend,vec,total_scale,total_add]
  simp only [mat]
  rw [show (a+b)/4 = 1/4*((a+b)+2*0) by grind]
  exact h

end Order

end C26.Holdout
