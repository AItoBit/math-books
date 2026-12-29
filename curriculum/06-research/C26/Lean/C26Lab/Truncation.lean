import C26Lab.Range
import C26Lab.Tails

set_option warningAsError true

namespace C26.Truncation

open Std Lean.Grind C26.Fit C26.Projection
open C26.Transfer (compose compose_apply)
open C26.Sensitivity (axis axis_image axis_sq read_axis const_sum)
open C26.Range (coordinates difference err lost Upper)

attribute [local instance] Semiring.natCast

variable {K I : Type} [Field K] {n d k r t m : Nat}

/-!
# Chapter 37. The small truncation

A rank certificate consists of a right frame with k columns, together
with coefficients, possibly zero. We do not require a basis selection
algorithm over an arbitrary ordered field. An input spectral frame
diagonalizes the Gram operator in rotated coordinates.
-/

def Certified (k : Nat) (B : Mat K n d) :=
  ∃ (W : Mat K d k) (C : Mat K n k), Orthonormal W ∧ B = compose C (tr W)

def pick (B : Mat K n d) (W : Mat K d k) := compose (compose B W) (tr W)

structure Spectrum (A : Mat K n d) (R : Mat K d d) (s : Vec K d) : Prop where
  forward : Orthonormal R
  backward : Orthonormal (tr R)
  gram : Diagonal (compose A R) s

def chosen (R : Mat K d d) (f : Fin k → Fin d) :=
  compose R (selector K f)

theorem certified (B : Mat K n d) (W : Mat K d k) (h : Orthonormal W) :
    Certified k (pick B W) := ⟨W,compose B W,h,rfl⟩

theorem lift (Q : Mat K n r) (orth : Orthonormal Q) (B : Mat K r d) :
    Certified k (compose Q B) ↔ Certified k B := by
  constructor
  · rintro ⟨W,C,h,p⟩
    refine ⟨W,coordinates C Q,h,?_⟩
    have z : coordinates (compose Q B) Q = B := by
      apply by_action
      intro x
      rw [coordinates,compose_apply,compose_apply,orth]
    rw [← z,p,coordinates,product_assoc]
    rfl
  · rintro ⟨W,C,h,rfl⟩
    exact ⟨W,compose Q C,h,product_assoc _ _ _⟩

theorem subtract_tr (A B : Mat K n d) :
    tr (difference A B) = difference (tr A) (tr B) := rfl

theorem lost_rows (A : Mat K n d) (Q : Mat K n r) :
    tr (lost A Q) = residualRows (tr A) Q := by
  funext j
  have p := Range.residual_action A Q (axis j)
  rw [show mv (lost A Q) (axis j) = tr (lost A Q) j from axis_image (tr _) _,
    show mv A (axis j) = tr A j from axis_image (tr A) _] at p
  exact p

theorem right_split (A : Mat K n d) (W : Mat K d k) (C : Mat K n k)
    (orth : Orthonormal W) :
    energy (difference A (compose C (tr W))) =
      cost A W + energy (difference (compose A W) C) := by
  have e := Range.frobenius (tr A) W orth (tr C)
  rw [columns,columns (lost _ _),columns (difference _ _),lost_rows,Range.err,
    subtract_tr,Range.transpose,subtract_tr,coordinates,Range.transpose] at e
  exact e

theorem exact_cost (A : Mat K n d) (W : Mat K d k) :
    difference A (pick A W) = residualRows A W := rfl

theorem score (A : Mat K n d) (Q : Mat K n r) (W : Mat K d k)
    (oq : Orthonormal Q) (ow : Orthonormal W) :
    energy (err A Q (pick (coordinates A Q) W)) + captured (coordinates A Q) W =
      energy A := by
  have e := cost_identity (tr A) Q oq
  have p : cost (tr A) Q = energy (lost A Q) := by
    rw [columns (lost A Q),lost_rows]
    rfl
  have z : captured (tr A) Q = energy (coordinates A Q) := by
    rw [coordinates,columns (compose _ _),Range.transpose]
    rfl
  rw [p,z,← columns A] at e
  rw [Range.frobenius _ _ oq,exact_cost]
  have t := cost_identity (coordinates A Q) W ow
  unfold cost at t
  grind

theorem retained (A : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum A R s) : energy A = total (List.finRange d) s := by
  have h := total_energy (compose A R) s spec.gram
  rw [columns (compose _ _),Range.transpose,preserve _ _ spec.backward,← columns A] at h
  exact h

theorem rotate (R : Mat K d d) (hr : Orthonormal (tr R)) (W : Mat K d k) :
    compose R (compose (tr R) W) = W := by
  apply by_action
  intro x
  rw [compose_apply,compose_apply]
  exact hr _

theorem capture_rotated (A : Mat K n d) (R : Mat K d d) (W : Mat K d k)
    (hr : Orthonormal (tr R)) :
    captured (compose A R) (compose (tr R) W) = captured A W := by
  rw [captured,← product_assoc,rotate R hr]
  rfl

theorem cost_rotated (A : Mat K n d) (R : Mat K d d) (W : Mat K d k)
    (s : Vec K d) (spec : Spectrum A R s) (orth : Orthonormal W) :
    cost (compose A R) (compose (tr R) W) = cost A W := by
  have h := cost_identity (compose A R) (compose (tr R) W)
    (Range.lift_frame _ _ spec.backward orth)
  rw [capture_rotated _ _ _ spec.backward,total_energy _ _ spec.gram] at h
  have p := cost_identity A W orth
  rw [retained A R s spec] at p
  grind

theorem exact_tail (A : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum A R s) (f : Fin k → Fin d)
    (inj : ∀ i j, f i = f j → i = j) (vs : List (Fin d))
    (order : ((List.finRange k).map f ++ vs).Perm (List.finRange d)) :
    cost A (chosen R f) = total vs s ∧
      captured A (chosen R f) = total ((List.finRange k).map f) s := by
  have h := Range.lift_frame _ _ spec.forward (frame K f inj)
  have z := cost_rotated A R (chosen R f) s spec h
  have p : compose (tr R) (chosen R f) = selector K f := by
    apply by_action
    intro x
    rw [chosen,compose_apply,compose_apply,spec.forward]
  rw [p,attains _ _ spec.gram _ inj _ order] at z
  have w := cost_identity A (chosen R f) h
  rw [retained A R s spec,← reindex _ _ _ order,joined] at w
  exact ⟨z.symm,by grind⟩

theorem projected_trial (A : Mat K n d) (Q : Mat K n r)
    (W : Mat K d k) (ow : Orthonormal W) :
    energy (err A Q (pick (coordinates A Q) W)) =
      cost A W + energy (lost (pick A W) Q) := by
  have h : lost (pick A W) Q = compose (lost (compose A W) Q) (tr W) := by
    apply by_action
    intro x
    rw [Range.residual_action,pick,compose_apply,compose_apply (lost _ _),Range.residual_action]
  rw [Range.err,pick,product_assoc,right_split _ _ _ ow,h,
    columns (compose (lost _ _) _),Range.transpose,preserve (tr (tr W)) _ ow,
    ← columns,coordinates,← product_assoc (tr Q) A W]
  rfl

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Best (A : Mat K n d) (k : Nat) (X : Mat K n d) :=
  ∀ C, Certified k C → energy (difference A X) ≤ energy (difference A C)

theorem extremal (A : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum A R s) (f : Fin k → Fin d)
    (inj : ∀ i j, f i = f j → i = j) (vs : List (Fin d))
    (order : ((List.finRange k).map f ++ vs).Perm (List.finRange d))
    (cut : K) (head : ∀ i ∈ (List.finRange k).map f, cut ≤ s i)
    (tail : ∀ i ∈ vs, s i ≤ cut) :
    Best A k (pick A (chosen R f)) := by
  rintro _ ⟨W,C,ow,rfl⟩
  have h := minimum_cost (compose A R) (compose (tr R) W) s spec.gram
    (Range.lift_frame _ _ spec.backward ow) _ vs cut (by simp) order head tail
  rw [cost_rotated A R W s spec ow] at h
  rw [exact_cost,right_split _ _ _ ow]
  have a := (exact_tail _ _ _ spec f inj vs order).1
  have b := nonnegative (difference (compose A W) C)
  change cost A (chosen R f) ≤ _
  grind

theorem compare (A : Mat K n d) (Q : Mat K n r) (oq : Orthonormal Q)
    (X C : Mat K r d) (best : Best (coordinates A Q) k X)
    (cert : Certified k C) :
    energy (err A Q X) ≤ energy (err A Q C) := by
  rw [Range.frobenius _ _ oq,Range.frobenius _ _ oq]
  have h := best C cert
  grind

theorem leading_bound (A : Mat K n d) (Q : Mat K n r) (oq : Orthonormal Q)
    (X : Mat K r d) (best : Best (coordinates A Q) k X)
    (W : Mat K d k) (ow : Orthonormal W) :
    energy (err A Q X) ≤ cost A W + energy (lost (pick A W) Q) := by
  have h := compare _ _ oq X _ best (certified (coordinates A Q) W ow)
  rw [projected_trial _ _ _ ow] at h
  exact h

theorem sample_bound (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Range.Hits V Ω H)
    (Q : Mat K n r) (oq : Orthonormal Q)
    (c : Range.Contains Q (compose (Range.blocks U S V N T W) Ω))
    (hv : Orthonormal V) (hw : Orthonormal W) (hn : Orthonormal N)
    (perp : ∀ a, mv (tr W) (mv V a) = fun _ => 0)
    (X : Mat K r d) (best : Best (coordinates (Range.blocks U S V N T W) Q) k X) :
    energy (err (Range.blocks U S V N T W) Q X) ≤
      energy T + energy (Range.leak T W Ω H) := by
  let A := Range.blocks U S V N T W
  let B := compose (compose A Ω) H
  let C := compose (coordinates B Q) (tr V)
  have cert : Certified k C := ⟨V,_,hv,rfl⟩
  have h : compose Q C = Range.trial A Ω H V := by
    apply by_action
    intro x
    obtain ⟨z,hz⟩ := c (mv H (mv (tr V) x))
    change mv (compose A Ω) _ = _ at hz
    rw [product_assoc Q (coordinates B Q),compose_apply,Range.lifted,project]
    unfold B
    rw [compose_apply,hz,oq,Range.trial,compose_apply,compose_apply H,hz]
  have z := compare A Q oq X C best cert
  unfold Range.err at z
  rw [h] at z
  unfold A at z
  rw [Range.cancellation _ _ _ _ _ _ _ _ hit,preserve _ _ hn,
    Range.trial_energy _ _ _ _ hv hw perp] at z
  exact z

theorem budget (A : Mat K n d) (Q : Mat K n r) (W : Mat K d k)
    (oq : Orthonormal Q) (ow : Orthonormal W) (b : K) :
    energy (err A Q (pick (coordinates A Q) W)) ≤ b ↔
      energy A ≤ captured (coordinates A Q) W + b := by
  have h := score A Q W oq ow
  grind

theorem separated (A : Mat K n d) (Q : Mat K n r) (oq : Orthonormal Q)
    (C : Mat K r d) (m t : K) (left : Upper (lost A Q) m)
    (right : Upper (difference (coordinates A Q) C) t) :
    Upper (err A Q C) (m+t) := by
  intro x
  rw [Range.pointwise _ _ oq]
  have p := left x
  have q := right x
  grind

end

/-! Spectral transfer uses a dimension argument. A k-row map must
kill a nonzero direction inside any (k+1)-frame. Test the original
rank-k approximation on precisely this direction. -/

theorem column_frame (R : Mat K d d) (f : Fin k → Fin d) (i : Fin k) :
    tr (chosen R f) i = tr R (f i) := by
  rw [chosen,col_product]
  exact axis_image (tr R) (f i)

theorem entry_zero (R : Mat K d d) (f : Fin k → Fin d)
    (h : Orthonormal (chosen R f)) (x : Vec K d) (i : Fin k) :
    mv (tr R) (residual (chosen R f) x) (f i) = 0 := by
  have e := congrFun (perpendicular _ h x) i
  change dot (tr (chosen R f) i) _ = 0 at e
  rw [column_frame] at e
  exact e

theorem beyond (f : Fin k → Fin d) (x : Vec K k) (j : Fin d)
    (absent : ¬ ∃ i, f i = j) : mv (selector K f) x j = 0 := by
  have z : selector K f j = (fun _ => 0) := by
    funext i
    have n : f i ≠ j := fun h => absent ⟨i,h⟩
    simp [selector,axis,n]
  rw [mv,z,dot_swap,dot_zero]

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem upper (B : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum B R s) (f : Fin k → Fin d)
    (inj : ∀ i j, f i = f j → i = j) (u : K) (nn : 0 ≤ u)
    (tail : ∀ j, (¬ ∃ i, f i = j) → s j ≤ u) :
    Upper (difference B (pick B (chosen R f))) u := by
  intro x
  let V := chosen R f
  let y := residual V x
  let z := mv (tr R) y
  have orth := Range.lift_frame _ _ spec.forward (frame K f inj)
  have e : mv (difference B (pick B V)) x = mv (compose B R) z := by
    rw [exact_cost,residual_action,compose_apply]
    unfold z
    have r : mv R (mv (tr R) y) = y := spec.backward y
    rw [r]
    rfl
  have b : sq z ≤ sq x := by
    have m : sq z = sq y := isometry _ spec.backward _ _
    have p := Tails.split_frame V orth x
    have l := sq_nonneg (mv (tr V) x)
    unfold y at m
    grind
  rw [e,diagonal_energy _ _ spec.gram]
  apply Std.le_trans _ (OrderedRing.mul_le_mul_of_nonneg_left b nn)
  unfold sq dot
  rw [← total_scale]
  apply Leverage.totalLe
  intro j _
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    have eq : z (f i) = 0 := entry_zero _ _ orth x i
    rw [eq]
    grind
  · exact OrderedRing.mul_le_mul_of_nonneg_right (tail j h)
      (by have p := OrderedRing.sq_nonneg (a := z j); grind)

theorem lower (B : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum B R s) (f : Fin m → Fin d)
    (inj : ∀ i j, f i = f j → i = j) (u : K)
    (top : ∀ i, u ≤ s (f i)) (x : Vec K m) :
    u * sq x ≤ sq (mv B (mv (chosen R f) x)) := by
  let z := mv (selector K f) x
  have a : sq z = sq x := isometry _ (frame K f inj) _ _
  rw [chosen,compose_apply,← compose_apply B R,diagonal_energy _ _ spec.gram,← a]
  unfold sq dot
  rw [← total_scale]
  apply Leverage.totalLe
  intro j _
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    exact OrderedRing.mul_le_mul_of_nonneg_right (top i)
      (show 0 ≤ z (f i)*z (f i) by
        have b := OrderedRing.sq_nonneg (a := z (f i))
        grind)
  · unfold z
    rw [beyond _ _ _ h]
    grind

theorem interlace (A : Mat K n d) (Q : Mat K n r) (oq : Orthonormal Q)
    (Z : Mat K d m) (oz : Orthonormal Z) (wide : k < m)
    (C : Mat K n k) (W : Mat K k d) (u v : K)
    (lo : ∀ x, u * sq x ≤ sq (mv (coordinates A Q) (mv Z x)))
    (hi : Upper (difference A (compose C W)) v) : u ≤ v := by
  have lin : Dimension.Linear (mv (compose W Z)) := by
    intro a b x y j
    exact congrFun (mv_mix _ a b x y) j
  obtain ⟨x,⟨i,hx⟩,ker⟩ := Dimension.kernel _ lin wide
  have pos : 0 < sq x := by
    have t := sq_nonneg x
    have n : sq x ≠ 0 := fun h => hx (congrFun ((sq_zero _).mp h) i)
    grind
  have zero : mv W (mv Z x) = (fun _ => 0) := by
    rw [← compose_apply]
    exact funext ker
  have eq : mv (difference A (compose C W)) (mv Z x) = mv A (mv Z x) := by
    rw [Range.action,compose_apply,zero]
    funext j
    change _ - dot (C j) (fun _ => 0) = _
    rw [dot_zero]
    grind
  have a := hi (mv Z x)
  rw [eq,show sq (mv Z x) = sq x from isometry _ oz _ _] at a
  have b := lo x
  rw [coordinates,compose_apply] at b
  have c := row_loss Q oq (mv A (mv Z x))
  have e := sq_nonneg (sub (mv A (mv Z x)) (project Q (mv A (mv Z x))))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  grind

theorem spectral (A : Mat K n d) (Q : Mat K n r) (oq : Orthonormal Q)
    (R : Mat K d d) (s : Vec K d) (spec : Spectrum (coordinates A Q) R s)
    (f : Fin k → Fin d) (inj : ∀ i j, f i = f j → i = j)
    (g : Fin (k+1) → Fin d) (one : ∀ i j, g i = g j → i = j)
    (u v b : K) (nn : 0 ≤ u)
    (top : ∀ i, u ≤ s (g i)) (tail : ∀ j, (¬ ∃ i, f i = j) → s j ≤ u)
    (C : Mat K n k) (W : Mat K k d)
    (hi : Upper (difference A (compose C W)) v) (left : Upper (lost A Q) b) :
    Upper (err A Q (pick (coordinates A Q) (chosen R f))) (b+v) := by
  have p := upper _ _ _ spec f inj u nn tail
  have h := interlace A Q oq (chosen R g)
    (Range.lift_frame _ _ spec.forward (frame K g one)) (by omega)
    C W u v (lower _ _ _ spec g one u top) hi
  apply separated _ _ oq _ _ _ left
  intro x
  exact Std.le_trans (p x) (OrderedRing.mul_le_mul_of_nonneg_right h (sq_nonneg x))

end

/-! The two maxima in Exercise 37.2 have different witnesses. -/

def three (a b c : K) : Vec K 3 := fun i => if i = 0 then a else if i = 1 then b else c

def display (K : Type) [Field K] : Mat K 3 3 :=
  fun i => if i = 0 then three 5 0 0 else if i = 1 then three 0 4 0 else three 0 0 3

def sides (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

def keepOne (K : Type) [Field K] := selector K (fun _ : Fin 1 => (0 : Fin 3))

def sample (K : Type) [Field K] := selector K sides

theorem sides_frame (K : Type) [Field K] : Orthonormal (sample K) := by
  apply frame
  intro i j h
  unfold sides at h
  split at h <;> split at h <;> omega

theorem top_frame (K : Type) [Field K] : Orthonormal (keepOne K) :=
  frame K _ (fun i j _ => Subsingleton.elim i j)

theorem three_dot (x y : Vec K 3) :
    dot x y = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  change x 0*y 0 + (x 1*y 1 + (x 2*y 2 + 0)) = _
  grind

theorem three_sq (x : Vec K 3) : sq x = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [sq,three_dot]
  grind

theorem wide (x : Vec K 3) :
    mv (display K) x = three (5*x 0) (4*x 1) (3*x 2) := by
  funext j
  have p : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases p with rfl|rfl|rfl <;>
    simp [mv,display,three_dot,three] <;> grind

theorem compressed (x : Vec K 3) :
    mv (coordinates (display K) (sample K)) x = Range.pair (5*x 0) (3*x 2) := by
  rw [coordinates,compose_apply,wide]
  funext i
  change dot (axis (sides i)) _ = _
  rw [read_axis]
  have p : i = 0 ∨ i = 1 := by omega
  rcases p with rfl|rfl <;> simp [sides,Range.pair,three]

theorem lone (x : Vec K 3) : project (keepOne K) x = three (x 0) 0 0 := by
  funext i
  change dot (keepOne K i) _ = _
  change keepOne K i 0 * dot (axis 0) x + 0 = _
  rw [read_axis]
  have p : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases p with rfl|rfl|rfl <;> simp [keepOne,selector,axis,three] <;> grind

theorem exhibit (x : Vec K 3) :
    let A := display K
    let Q := sample K
    let B := coordinates A Q
    let X := pick B (keepOne K)
    sq (mv (lost A Q) x) = 16*(x 1)^2 ∧
      sq (mv (difference B X) x) = 9*(x 2)^2 ∧
      sq (mv (err A Q X) x) = 16*(x 1)^2 + 9*(x 2)^2 := by
  dsimp only
  rw [Range.pointwise _ _ (sides_frame K)]
  have p : sq (mv (lost (display K) (sample K)) x) = 16*(x 1)^2 := by
    rw [Range.residual_action]
    have loss := row_loss _ (sides_frame K) (mv (display K) x)
    change sq (residual (sample K) (mv (display K) x)) + _ = _ at loss
    rw [wide] at loss ⊢
    have h := compressed x
    rw [coordinates,compose_apply,wide] at h
    rw [h,three_sq (three _ _ _),Range.sq_pair,Range.pair0,Range.pair1] at loss
    simp [three] at loss ⊢
    grind
  have q : sq (mv (difference (coordinates (display K) (sample K))
      (pick (coordinates (display K) (sample K)) (keepOne K))) x) = 9*(x 2)^2 := by
    rw [exact_cost,residual_action,lone,compressed,Range.sq_pair,Range.pair0,Range.pair1]
    simp [sub,three]
    grind
  rw [p,q]
  exact ⟨rfl,rfl,rfl⟩

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Sharp (A : Mat K n d) (s : K) :=
  Upper A s ∧ ∃ x, sq x = 1 ∧ sq (mv A x) = s

theorem separate_maxima :
    let A := display K
    let Q := sample K
    let B := coordinates A Q
    let X := pick B (keepOne K)
    Sharp (lost A Q) 16 ∧ Sharp (difference B X) 9 ∧
      Sharp (err A Q X) 16 ∧ (16:K)+9=25 ∧ (16:K)<25 := by
  dsimp only
  have a : (axis (K := K) (1 : Fin 3)) 1 = 1 := by simp [axis]
  have b : (axis (K := K) (2 : Fin 3)) 2 = 1 := by simp [axis]
  have c : (axis (K := K) (1 : Fin 3)) 2 = 0 := by simp [axis]
  refine ⟨⟨?_,axis 1,axis_sq K _,?_⟩,⟨?_,axis 2,axis_sq K _,?_⟩,
    ⟨?_,axis 1,axis_sq K _,?_⟩,by grind,by grind⟩
  · intro x
    rw [(exhibit x).1,three_sq]
    have i := OrderedRing.sq_nonneg (a := x 0)
    have j := OrderedRing.sq_nonneg (a := x 2)
    grind
  · rw [(exhibit _).1,a]; grind
  · intro x
    rw [(exhibit x).2.1,three_sq]
    have i := OrderedRing.sq_nonneg (a := x 0)
    have j := OrderedRing.sq_nonneg (a := x 1)
    grind
  · rw [(exhibit _).2.1,b]; grind
  · intro x
    rw [(exhibit x).2.2,three_sq]
    have i := OrderedRing.sq_nonneg (a := x 0)
    have j := OrderedRing.sq_nonneg (a := x 2)
    grind
  · rw [(exhibit _).2.2,a,c]; grind

end

def saved (k : Nat) := ([81,64,25,9].take k).sum

theorem affordable (k : Nat) :
    (200 ≤ saved k + 30 ↔ 3 ≤ k) ∧ saved 2 + 55 = 200 ∧
      saved 3 + 30 = 200 ∧ saved 4 + 21 = 200 := by
  refine ⟨?_,by decide,by decide,by decide⟩
  by_cases h : 4 ≤ k
  · have p : saved k = 179 := by
      rw [saved,List.take_of_length_le (by exact h)]
      decide
    omega
  · have p : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases p with rfl|rfl|rfl|rfl <;> decide

/-!
# Chapter 38. Centering and the price of a wrong subspace

The mean is supplied as a feature vector. Both matrix actions apply
to any proposed center. Zero column sums require the true mean.
-/

def center (A : Mat K n d) (m : Vec K d) : Mat K n d :=
  fun i => sub (A i) m

def IsMean (A : Mat K n d) (m : Vec K d) :=
  ∀ j, total (List.finRange n) (tr A j) = (n:K) * m j

theorem centered (A : Mat K n d) (m : Vec K d) (mean : IsMean A m) :
    ∀ j, total (List.finRange n) (tr (center A m) j) = 0 := by
  intro j
  change total _ (fun i => tr A j i - m j) = 0
  rw [diff,mean,const_sum,List.length_finRange]
  grind

theorem forward_center (A : Mat K n d) (m x : Vec K d) :
    mv (center A m) x = fun i => mv A x i - dot m x := by
  funext i
  unfold mv center
  rw [dot_swap,dot_sub,dot_swap x,dot_swap x]

theorem adjoint_center (A : Mat K n d) (m : Vec K d) (u : Vec K n) :
    mv (tr (center A m)) u = fun j => mv (tr A) u j - m j * total (List.finRange n) u := by
  funext j
  unfold mv dot
  rw [← total_scale,← diff]
  apply congrArg (total _)
  funext i
  change (A i j - m j)*u i = A i j*u i - m j*u i
  grind

def covariance (A : Mat K n d) (v : Vec K d) :=
  fun i => mv (tr A) (mv A v) i / ((n:K)-1)

theorem eigen (A : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum A R s) (j : Fin d) :
    covariance A (tr R j) = fun i => s j / ((n:K)-1) * tr R j i := by
  have h := spec.gram (axis j)
  rw [Range.transpose,compose_apply,compose_apply,show mv R (axis j) = tr R j
    from axis_image (tr R) _] at h
  have p := congrArg (mv R) h
  have q : ∀ x, mv R (mv (tr R) x) = x := spec.backward
  rw [q] at p
  have t : (fun i => s i * axis j i) = mix (s j) 0 (axis j) (axis j) := by
    funext i
    unfold mix axis
    split <;> grind
  rw [t,mv_mix,show mv R (axis j) = tr R j from axis_image (tr R) _] at p
  funext i
  unfold covariance
  rw [p]
  unfold mix
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  grind

theorem energy_split (A : Mat K n d) (Q : Mat K n r) (W : Mat K d k)
    (oq : Orthonormal Q) :
    captured A W = captured (coordinates A Q) W + energy (lost (compose A W) Q) := by
  have e := cost_identity (tr (compose A W)) Q oq
  rw [cost,← lost_rows (compose A W) Q,← columns (lost _ _),
    captured,columns (compose _ _),Range.transpose,show tr (tr (compose A W)) = compose A W from rfl,
    product_assoc,← columns (compose A W)] at e
  unfold captured coordinates
  grind

theorem aligned (W : Mat K d k)
    (orth : Orthonormal W) (x : Vec K d) :
    sq (project W x) = sq (mv (tr W) x) := isometry _ orth _ _

def weight (R : Mat K d d) (W : Mat K d k) (j : Fin d) :=
  sq (compose (tr R) W j)

theorem fraction (R : Mat K d d) (W : Mat K d k)
    (orth : Orthonormal W) (j : Fin d) :
    weight R W j = sq (project W (tr R j)) := (aligned W orth _).symm

theorem trace (R : Mat K d d) (W : Mat K d k)
    (hr : Orthonormal (tr R)) (orth : Orthonormal W) :
    total (List.finRange d) (weight R W) = (k:K) :=
  Sensitivity.diagonal_sum _ (Range.lift_frame _ _ hr orth)

theorem weighted (A : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum A R s) (W : Mat K d k) :
    captured A W = total (List.finRange d) (fun i => s i * weight R W i) := by
  rw [← capture_rotated A R W spec.backward,capture _ _ _ spec.gram]
  rfl

theorem misplaced (R : Mat K d d) (W : Mat K d k)
    (hr : Orthonormal (tr R)) (orth : Orthonormal W)
    (us vs : List (Fin d)) (size : us.length = k)
    (order : (us ++ vs).Perm (List.finRange d)) :
    total us (fun i => 1 - weight R W i) = total vs (weight R W) := by
  have p := trace R W hr orth
  rw [← reindex _ _ _ order,joined] at p
  rw [diff,const_sum,size]
  grind

theorem angles (R : Mat K d d) (W : Mat K d k) (f : Fin k → Fin d)
    (S : Mat K k k) (c : Vec K k)
    (spec : Spectrum (compose (tr W) (chosen R f)) S c) :
    total ((List.finRange k).map f) (fun i => 1 - weight R W i) =
      total (List.finRange k) (fun i => 1 - c i) := by
  have h := retained _ _ _ spec
  rw [columns,energy] at h
  simp only [col_product,column_frame] at h
  rw [mapped,diff,diff]
  exact congrArg (fun a => total (List.finRange k) (fun _ => (1:K)) - a) h

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem lower_score (A : Mat K n d) (Q : Mat K n r) (W : Mat K d k)
    (oq : Orthonormal Q) :
    captured (coordinates A Q) W ≤ captured A W := by
  rw [energy_split _ _ _ oq]
  have p := nonnegative (lost (compose A W) Q)
  grind

theorem unit_interval (R : Mat K d d) (W : Mat K d k)
    (hr : Orthonormal (tr R)) (orth : Orthonormal W) (i : Fin d) :
    0 ≤ weight R W i ∧ weight R W i ≤ 1 :=
  (Sensitivity.cap _ (Range.lift_frame _ _ hr orth) i).2

theorem bills (us vs : List I) (s w : I → K) (hi lo m : K)
    (top : ∀ i ∈ us, hi ≤ s i ∧ w i ≤ 1)
    (rest : ∀ i ∈ vs, s i ≤ lo ∧ 0 ≤ w i)
    (missing : total us (fun i => 1-w i) = m) (outside : total vs w = m) :
    (hi-lo)*m ≤ total us (fun i => s i * (1-w i)) -
      total vs (fun i => s i*w i) := by
  have p : total us (fun i => hi*(1-w i)) ≤ total us (fun i => s i*(1-w i)) := by
    apply Leverage.totalLe
    intro i h
    obtain ⟨a,b⟩ := top i h
    exact OrderedRing.mul_le_mul_of_nonneg_right a (by grind)
  have q : total vs (fun i => s i*w i) ≤ total vs (fun i => lo*w i) :=
    Leverage.totalLe _ _ _ (fun i h =>
      OrderedRing.mul_le_mul_of_nonneg_right (rest i h).1 (rest i h).2)
  rw [total_scale,missing] at p
  rw [total_scale,outside] at q
  grind

theorem gap (A : Mat K n d) (R : Mat K d d) (s : Vec K d)
    (spec : Spectrum A R s) (W : Mat K d k) (orth : Orthonormal W)
    (us vs : List (Fin d)) (size : us.length = k)
    (order : (us ++ vs).Perm (List.finRange d))
    (hi lo : K) (top : ∀ i ∈ us, hi ≤ s i) (rest : ∀ i ∈ vs, s i ≤ lo) :
    let miss := total us (fun i => 1 - weight R W i)
    let head := total us (fun i => s i * (1 - weight R W i))
    let tail := total vs (fun i => s i * weight R W i)
    cost A W - total vs s = total us s - captured A W ∧
      cost A W - total vs s = head - tail ∧
      (hi-lo)*miss ≤ cost A W - total vs s := by
  dsimp only
  have m := misplaced R W spec.backward orth us vs size order
  have u := unit_interval R W spec.backward orth
  have b := bills us vs s (weight R W) hi lo _
    (fun i h => ⟨top i h,(u i).2⟩) (fun i h => ⟨rest i h,(u i).1⟩) rfl m.symm
  have a := cost_identity A W orth
  rw [retained _ _ _ spec,← reindex _ _ _ order,joined] at a
  have c := weighted A R s spec W
  rw [← reindex _ _ _ order,joined] at c
  have h : total us (fun i => s i * (1 - weight R W i)) =
      total us s - total us (fun i => s i * weight R W i) := by
    rw [← diff]
    apply congrArg (total _)
    funext i
    grind
  grind

theorem recover_mass (hi lo miss loss ε : K) (pos : lo < hi)
    (gap_bound : (hi-lo)*miss ≤ loss) (accuracy : loss ≤ ε) :
    miss ≤ ε/(hi-lo) := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < hi-lo by grind)).mp
  rw [Field.div_mul_cancel (by grind)]
  grind

theorem covariance_denominator (n : Nat) (hn : 1 < n) : 0 < (n:K) - 1 := by
  obtain ⟨m,h⟩ : ∃ m, n = m+1+1 := ⟨n-2,by omega⟩
  rw [h,Semiring.natCast_succ]
  have a := Fourth.cast_positive K (m+1) (by omega)
  grind

end

/-! A centered three-row realization uses two supplied scale factors.
Their squares are fixed by the desired column energies. -/

def closeColumns (a b : K) : Mat K 3 2 :=
  tr (fun i => if i = 0 then three a (-a) 0 else three b b (-2*b))

theorem zero_mean (a b : K) : IsMean (closeColumns a b) (fun _ => 0) := by
  intro i
  change closeColumns a b 0 i + (closeColumns a b 1 i + (closeColumns a b 2 i + 0)) = _
  have p : i = 0 ∨ i = 1 := by omega
  rcases p with rfl|rfl <;> simp [closeColumns,tr,three] <;> grind

theorem gram_pair (a b : K) (p : 2*a^2 = 10001) (q : 6*b^2 = 10000) :
    Diagonal (closeColumns a b) (Range.pair 10001 10000) := by
  intro x
  rw [← compose_apply]
  funext i
  rw [mv,Ridge.two]
  change dot (tr (closeColumns a b) 0) (tr (closeColumns a b) i) * x 0 +
    dot (tr (closeColumns a b) 1) (tr (closeColumns a b) i) * x 1 = _
  rw [three_dot,three_dot]
  have t : i = 0 ∨ i = 1 := by omega
  rcases t with rfl|rfl <;> simp [closeColumns,tr,three,Range.pair] <;> grind

theorem pair_loss (A : Mat K n 2) (h l : K)
    (spec : Diagonal A (Range.pair h l)) (W : Mat K 2 1) (orth : Orthonormal W) :
    cost A W = l + (h-l) * sq (W 1) := by
  have p := cost_identity A W orth
  rw [total_energy _ _ spec,capture _ _ _ spec] at p
  change cost A W + (Range.pair h l 0 * sq (W 0) + (Range.pair h l 1 * sq (W 1) + 0)) =
    Range.pair h l 0 + (Range.pair h l 1 + 0) at p
  rw [Range.pair0,Range.pair1] at p
  have s := Sensitivity.diagonal_sum W orth
  change sq (W 0) + (sq (W 1) + 0) = ((1:Nat):K) at s
  rw [Semiring.natCast_one] at s
  grind

theorem pair_mass (a b : K) :
    sq (Range.column a b 1) = b^2 := by
  change Range.pair a b 1 * Range.pair a b 1 + 0 = _
  rw [Range.pair1]
  grind

theorem orthogonal_answers (a b : K) (p : 2*a^2 = 10001) (q : 6*b^2 = 10000) :
    let A := closeColumns a b
    let U := Range.column (1:K) 0
    let W := Range.column (0:K) 1
    IsMean A (fun _ => 0) ∧ Orthonormal U ∧ Orthonormal W ∧
      dot (tr U 0) (tr W 0) = 0 ∧ sq (W 1) = 1 ∧
      cost A U = 10000 ∧ cost A W = 10001 ∧
      cost A W - cost A U = (10001-10000) * sq (W 1) := by
  dsimp only
  have u := Range.unit_column (1:K) 0 (by grind)
  have w := Range.unit_column (0:K) 1 (by grind)
  refine ⟨zero_mean a b,u,w,?_,?_,?_⟩
  · change dot (Range.pair 1 (0:K)) (Range.pair 0 1) = 0
    rw [Ridge.two,Range.pair0,Range.pair0,Range.pair1,Range.pair1]
    grind
  · rw [pair_mass]; grind
  · rw [pair_loss _ _ _ (gram_pair a b p q) _ u,pair_loss _ _ _ (gram_pair a b p q) _ w,
      pair_mass,pair_mass]
    grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem relative_tie (A : Mat K n d) (U W : Mat K d k)
    (h : cost A U = 10000) (t : cost A W = 10001) :
    cost A W / cost A U = 1 + 1/10000 := by
  rw [h,t]
  grind

end

/-! Translation of the center and the exact between-batch charge. -/

def sums (xs : List K) := total xs id

def scatter (xs : List K) (m : K) := total xs (fun x => (x-m)^2)

theorem translate (xs : List K) (m g : K)
    (mean : sums xs = (xs.length : K)*m) :
    scatter xs g = scatter xs m + (xs.length : K)*(m-g)^2 := by
  have eq : (fun x : K => (x-g)^2) =
      fun x => (x-m)^2 + (2*(m-g)*(x-m) + (m-g)^2) := by
    funext x
    grind
  have zero : total xs (fun x => x-m) = 0 := by
    change total xs (fun x => id x - m) = 0
    rw [diff,const_sum]
    unfold sums at mean
    grind
  rw [scatter,eq,total_add,total_add,total_scale,zero,const_sum]
  unfold scatter
  grind

theorem merge (xs ys : List K) (a b g : K)
    (p : sums xs = (xs.length : K)*a) (q : sums ys = (ys.length : K)*b)
    (balance : (xs.length : K)*a + (ys.length : K)*b =
      ((xs.length : K) + (ys.length : K))*g) :
    sums (xs ++ ys) = ((xs ++ ys).length : K)*g ∧
      scatter (xs ++ ys) g = scatter xs a + scatter ys b +
        ((xs.length : K)*(a-g)^2 + (ys.length : K)*(b-g)^2) := by
  constructor
  · unfold sums at p q ⊢
    rw [joined,p,q,List.length_append,Semiring.natCast_add,balance]
  · have h : scatter (xs ++ ys) g = scatter xs g + scatter ys g := joined _ _ _
    rw [h,translate xs a g p,translate ys b g q]
    grind

theorem stream :
    let xs := [(1:K),1]
    let ys := [(6:K),6,6]
    sums xs = 2*1 ∧ sums ys = 3*6 ∧ sums (xs ++ ys) = 5*4 ∧
      scatter xs 1 = 0 ∧ scatter ys 6 = 0 ∧
      scatter xs 4 = 2*9 ∧ scatter ys 4 = 3*4 ∧ scatter (xs ++ ys) 4 = 30 := by
  dsimp only
  simp only [sums,scatter,List.cons_append,List.nil_append,total,id]
  grind

/-! Residual terms vanish if the available coordinates already fit.
Rank here is witnessed by a factorization of width at most k.
This direction of the comparison does not require frame completion. -/

def Factored (k : Nat) (A : Mat K n d) :=
  ∃ w, w ≤ k ∧ ∃ (F : Mat K n w) (G : Mat K w d), A = compose F G

theorem right_witness (A : Mat K n d) (h : Certified k A) : Factored k A := by
  obtain ⟨W,C,_,e⟩ := h
  exact ⟨k,by omega,C,tr W,e⟩

theorem rank_iff (A : Mat K r d) (Q : Mat K n r) (oq : Orthonormal Q) :
    Factored k (compose Q A) ↔ Factored k A := by
  constructor
  · rintro ⟨w,hw,F,G,p⟩
    refine ⟨w,hw,coordinates F Q,G,?_⟩
    have z : coordinates (compose Q A) Q = A := by
      apply by_action
      intro x
      rw [coordinates,compose_apply,compose_apply,oq]
    rw [← z,p,coordinates,product_assoc]
    rfl
  · rintro ⟨w,hw,F,G,rfl⟩
    exact ⟨w,hw,compose Q F,G,product_assoc _ _ _⟩

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem short (A : Mat K n d) (Q : Mat K n r) (oq : Orthonormal Q)
    (small : r ≤ k) :
    Factored k (compose Q (coordinates A Q)) ∧
      ∀ C, energy (err A Q (coordinates A Q)) ≤ energy (err A Q C) :=
  ⟨⟨r,small,Q,coordinates A Q,rfl⟩,fun C => (Range.frobenius_minimum A Q oq C).1⟩

end

/-! The diagonal data for the displayed example follow from the action,
so the chosen small factor really is its leading truncation. -/

theorem displayed_gram (K : Type) [Field K] :
    Diagonal (coordinates (display K) (sample K)) (three 25 0 9) := by
  intro x
  funext i
  let B := coordinates (display K) (sample K)
  change dot (tr B i) (mv B x) = _
  rw [← show mv B (axis i) = tr B i from axis_image (tr B) _]
  rw [compressed,compressed,Ridge.two,Range.pair0,Range.pair1,Range.pair0,Range.pair1]
  have a : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases a with rfl|rfl|rfl <;> simp [axis,three] <;> grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem displayed_best :
    let B := coordinates (display K) (sample K)
    Best B 1 (pick B (keepOne K)) := by
  dsimp only
  rintro _ ⟨W,C,ow,rfl⟩
  let B := coordinates (display K) (sample K)
  let s := three (25:K) 0 9
  have h : Diagonal B s := displayed_gram K
  have opt := minimum_cost B W s h ow [0] [1,2] 9 rfl (by decide)
    (by intro i hi; simp at hi; subst i; simp [s,three]; grind)
    (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl <;> simp [s,three] <;> grind)
  have e : cost B (keepOne K) = total [1,2] s :=
    attains B s h (fun _ : Fin 1 => 0) (fun i j _ => Subsingleton.elim _ _)
      [1,2] (by decide)
  rw [exact_cost,right_split _ _ _ ow]
  change cost B (keepOne K) ≤ cost B W + energy (difference (compose B W) C)
  have b := nonnegative (difference (compose B W) C)
  grind
end

end C26.Truncation
