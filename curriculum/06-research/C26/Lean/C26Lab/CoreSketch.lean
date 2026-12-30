import C26Lab.Range

set_option warningAsError true

namespace C26.CoreSketch

open Std Lean.Grind C26.Fit
open C26.Transfer (compose compose_apply)
open C26.Projection (energy columns inner project by_action product_assoc
  identityMatrix identity_action plus product_plus split)
open C26.Range (coordinates difference transpose lost)

variable {K : Type} [Field K] {n d r t s u a b : Nat}

/-!
# Chapter 43. Splitting a rectangular core

The complement widths s and u are independent parameters. Their
defining identities are used instead of dimension arithmetic.
-/

structure Frame (Q : Mat K n r) (J : Mat K n s) : Prop where
  main : Orthonormal Q
  rest : Orthonormal J
  complete : ∀ x, sub x (project Q x) = project J x

def cell (A : Mat K n d) (Q : Mat K n r) (V : Mat K d t) :=
  compose (coordinates A Q) V

def error (A : Mat K n d) (Q : Mat K n r) (V : Mat K d t) (X : Mat K r t) :=
  Range.err A Q (compose X (tr V))

theorem reflect (A : Mat K n d) (Q : Mat K n r) (V : Mat K d t) :
    tr (cell A Q V) = cell (tr A) V Q := by
  rw [cell,coordinates,transpose,transpose,product_assoc]
  rfl

theorem right_half (A : Mat K n d) (V : Mat K d t) (W : Mat K d u) (h : Frame V W) :
    energy A = energy (compose A V) + energy (compose A W) := by
  have e := Projection.cost_identity A V h.main
  rw [Projection.complement_cost _ _ _ h.rest h.complete] at e
  unfold Projection.captured at e
  grind

theorem left_half (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s) (f : Frame Q J) :
    energy A = energy (coordinates A Q) + energy (coordinates A J) := by
  rw [columns,right_half _ _ _ f,coordinates,coordinates,
    columns (compose (tr Q) A),columns (compose (tr J) A),transpose,transpose]
  rfl

theorem omitted (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s) (f : Frame Q J) :
    energy (lost A Q) = energy (coordinates A J) := by
  have eq : lost A Q = compose J (coordinates A J) := by
    apply by_action
    intro x
    rw [Range.residual_action,coordinates,compose_apply,compose_apply]
    exact f.complete _
  rw [eq,Projection.preserve _ _ f.rest]

theorem one_side (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s)
    (V : Mat K d t) (W : Mat K d u) (f : Frame Q J) (g : Frame V W) :
    energy (lost A Q) = energy (cell A J V) + energy (cell A J W) := by
  rw [omitted _ _ _ f,right_half _ _ _ g]
  rfl

theorem row_fit (A : Mat K n d) (V : Mat K d t) (W : Mat K d u)
    (g : Frame V W) (X : Mat K n t) :
    energy (difference A (compose X (tr V))) =
      energy (compose A W) + energy (difference (compose A V) X) := by
  have h := Range.frobenius (tr A) V g.main (tr X)
  rw [omitted _ _ _ g] at h
  rw [columns,columns (compose A W),columns (difference (compose A V) X)]
  have td {k m : Nat} (M N : Mat K k m) :
      tr (difference M N) = difference (tr M) (tr N) := rfl
  rw [td,td,transpose,transpose,transpose]
  exact h

theorem blocks (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s)
    (V : Mat K d t) (W : Mat K d u) (f : Frame Q J) (g : Frame V W)
    (X : Mat K r t) :
    energy (error A Q V X) = energy (cell A Q W) + energy (cell A J V) +
      energy (cell A J W) + energy (difference (cell A Q V) X) := by
  rw [error,Range.frobenius _ _ f.main,one_side _ _ _ _ _ f g,row_fit _ _ _ g]
  unfold cell
  grind

theorem no_error (B : Mat K r t) : energy (difference B B) = 0 := by
  have eq : difference B B = fun _ _ => 0 := by
    funext i j
    change B i j - B i j = 0
    grind
  rw [eq,energy]
  have z : sq (fun _ : Fin t => (0:K)) = 0 := dot_zero _
  simp only [z,total_zero]

theorem overlap (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s)
    (V : Mat K d t) (W : Mat K d u) (f : Frame Q J) (g : Frame V W) :
    energy (lost A Q) + energy (lost (tr A) V) =
      energy (error A Q V (cell A Q V)) + energy (cell A J W) := by
  rw [one_side _ _ _ _ _ f g,one_side _ _ _ _ _ g f,blocks _ _ _ _ _ f g,no_error,
    ← reflect A Q W,← reflect A J W,← columns,← columns]
  grind

/-!
## Recovery from the two small solves

The maps F and G combine each probe with a supplied left inverse.
Expanding the core by columns first groups the three contamination
terms for the subsequent iterated expectation.
-/

def sketch (F : Mat K a n) (A : Mat K n d) (G : Mat K b d) :=
  compose F (compose A (tr G))

def extra (C : Mat K r u) (D : Mat K s t) (E : Mat K s u)
    (L : Mat K r s) (R : Mat K t u) :=
  plus (compose C (tr R)) (compose L (plus D (compose E (tr R))))

theorem solves (F : Mat K a n) (A : Mat K n d) (G : Mat K b d)
    (U : Mat K r a) (T : Mat K t b) :
    sketch U (sketch F A G) T = sketch (compose U F) A (compose T G) := by
  unfold sketch
  rw [transpose]
  simp only [product_assoc]

theorem left_inverse (F : Mat K a n) (U : Mat K r a) (Q : Mat K n r)
    (h : compose U (compose F Q) = identityMatrix K r) :
    compose (compose U F) Q = identityMatrix K r := by
  rw [← product_assoc,h]

theorem expand_left (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s)
    (F : Mat K r n) (f : Frame Q J) (h : compose F Q = identityMatrix K r) :
    compose F A = plus (coordinates A Q) (compose (compose F J) (coordinates A J)) := by
  have e : A = plus (compose Q (coordinates A Q)) (compose J (coordinates A J)) := by
    apply by_action
    intro x
    rw [Projection.action_plus,Range.lifted,Range.lifted,← f.complete]
    funext i
    unfold mix sub
    grind
  calc
    _ = compose F (plus (compose Q (coordinates A Q)) (compose J (coordinates A J))) :=
      congrArg (compose F) e
    _ = _ := by
      rw [product_plus,product_assoc,product_assoc F J,h]
      have u : compose (identityMatrix K r) (coordinates A Q) = coordinates A Q := by
        apply by_action
        intro x
        rw [compose_apply,identity_action]
      rw [u]

theorem expand_right (A : Mat K n d) (V : Mat K d t) (W : Mat K d u)
    (G : Mat K t d) (g : Frame V W) (h : compose G V = identityMatrix K t) :
    compose A (tr G) = plus (compose A V) (compose (compose A W) (tr (compose G W))) := by
  have a := congrArg tr (expand_left (tr A) V W G g h)
  have tp (M N : Mat K t n) : tr (plus M N) = plus (tr M) (tr N) := rfl
  rw [tp,coordinates,coordinates,transpose,transpose,transpose,transpose] at a
  exact a

theorem recover (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s)
    (V : Mat K d t) (W : Mat K d u) (f : Frame Q J) (g : Frame V W)
    (F : Mat K r n) (G : Mat K t d)
    (l : compose F Q = identityMatrix K r) (h : compose G V = identityMatrix K t) :
    sketch F A G = plus (cell A Q V)
      (extra (cell A Q W) (cell A J V) (cell A J W) (compose F J) (compose G W)) := by
  rw [sketch,expand_left _ _ _ _ f l]
  have c {p : Nat} (Y : Mat K n p) :
      coordinates (compose A (tr G)) Y =
        plus (cell A Y V) (compose (cell A Y W) (tr (compose G W))) := by
    rw [coordinates,product_assoc,expand_right _ _ _ _ g h]
    rfl
  rw [c,c,extra]
  funext i j
  unfold plus Projection.blend mix
  grind


/-!
## Two successive averages

A moment law supplies linearity on the expressions used below,
centering against fixed matrices and the second moment identity.
Distinct means act on distinct variables. The resulting nested mean
is the conditional product experiment, with the bases held fixed.
-/

structure Average {I : Type} (μ : (I → K) → K) : Prop where
  constant : ∀ x, μ (fun _ => x) = x
  add : ∀ f g, μ (fun i => f i + g i) = μ f + μ g
  scale : ∀ a f, μ (fun i => a*f i) = a*μ f

structure Moment {I : Type} (μ : (I → K) → K)
    (L : I → Mat K r s) (α : K) : Prop extends Average μ where
  centered : ∀ {p} (A : Mat K r p) (B : Mat K s p),
    μ (fun i => inner A (compose (L i) B)) = 0
  second : ∀ {p} (B : Mat K s p),
    μ (fun i => energy (compose (L i) B)) = α*energy B

variable {I H : Type} {μ : (I → K) → K} {ν : (H → K) → K}
  {L : I → Mat K r s} {R : H → Mat K t u} {α β : K}

theorem affine (m : Moment μ L α) (A : Mat K r d) (B : Mat K s d) :
    μ (fun i => energy (plus A (compose (L i) B))) = energy A + α*energy B := by
  simp only [split]
  rw [m.add,m.add,m.constant,m.second,m.scale,m.centered]
  grind

theorem affine_right (m : Moment ν R β) (D : Mat K s t) (E : Mat K s u) :
    ν (fun j => energy (plus D (compose E (tr (R j))))) = energy D + β*energy E := by
  have eq (j : H) :
      energy (plus D (compose E (tr (R j)))) =
      energy (plus (tr D) (compose (R j) (tr E))) := by
    rw [columns]
    change energy (plus (tr D) (tr (compose E (tr (R j))))) = _
    rw [transpose]
    rfl
  simp only [eq]
  rw [affine m,← columns,← columns]

theorem mean_extra (l : Moment μ L α) (h : Moment ν R β)
    (C : Mat K r u) (D : Mat K s t) (E : Mat K s u) :
    ν (fun j => μ (fun i => energy (extra C D E (L i) (R j)))) =
      β*energy C + α*energy D + α*β*energy E := by
  have eq (j : H) : energy (compose C (tr (R j))) = energy (compose (R j) (tr C)) := by
    rw [columns,transpose]
    rfl
  simp only [extra,affine l,eq]
  rw [h.add,h.second,← columns,h.scale,affine_right h]
  grind

theorem neg_energy (A B : Mat K r t) :
    energy (difference A (plus A B)) = energy B := by
  unfold energy
  apply congrArg (total _)
  funext i
  unfold sq dot
  apply congrArg (total _)
  funext j
  unfold difference sub plus Projection.blend mix
  grind

def risk (α β c d e : K) := (1+β)*c+(1+α)*d+(1+α*β)*e

theorem expected (l : Moment μ L α) (h : Moment ν R β)
    (A : Mat K n d) (Q : Mat K n r) (J : Mat K n s) (V : Mat K d t)
    (W : Mat K d u) (f : Frame Q J) (g : Frame V W) :
    let B := cell A Q V
    let C := cell A Q W
    let D := cell A J V
    let E := cell A J W
    ν (fun j => μ (fun i => energy (error A Q V (plus B (extra C D E (L i) (R j)))))) =
      risk α β (energy C) (energy D) (energy E) := by
  dsimp only
  simp only [blocks _ _ _ _ _ f g,neg_energy]
  simp only [l.add,l.constant]
  rw [h.add,h.constant,mean_extra l h,risk]
  grind


section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem safe (x y u v c d e : K) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (pu : 0 < u) (pv : 0 < v) (a : x ≤ u) (b : y ≤ v)
    (pc : 0 ≤ c) (pd : 0 ≤ d) (pe : 0 ≤ e) :
    u*y*c+x*v*d+x*y*e ≤ u*v*(c+d+e) ∧
      risk (x/u) (y/v) c d e ≤ 2*(c+d+e) := by
  have s := OrderedRing.mul_le_mul_of_nonneg_left b (Std.le_of_lt pu)
  have t := OrderedRing.mul_le_mul_of_nonneg_right a (Std.le_of_lt pv)
  have z := OrderedRing.mul_le_mul_of_nonneg_left b hx
  have a₁ := OrderedRing.mul_le_mul_of_nonneg_right s pc
  have a₂ := OrderedRing.mul_le_mul_of_nonneg_right t pd
  have a₃ := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans z t) pe
  have h : u*y*c+x*v*d+x*y*e ≤ u*v*(c+d+e) := by grind
  refine ⟨h,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (OrderedRing.mul_pos pu pv)).mp
  have q : x/u*u = x := Field.div_mul_cancel (by grind)
  have w : y/v*v = y := Field.div_mul_cancel (by grind)
  have eq : u*v*risk (x/u) (y/v) c d e =
      u*v*(c+d+e) + (u*y*c+x*v*d+x*y*e) := by
    unfold risk
    grind
  rw [eq]
  grind

theorem paired (e : K) (h : 0 < e) :
    risk 2 2 0 0 e = 5*e ∧ e < risk 2 2 0 0 e := by
  unfold risk
  grind

end Ordered

theorem tilted (α β e : K) : risk α β 0 0 e = (1+α*β)*e := by
  unfold risk
  grind

theorem examples (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    risk (2:K) (1/2) 0 0 1 = 2 ∧ risk (2:K) (1/2) 0 1 0 = 3 ∧
    risk (2:K) (1/2) 1 0 0 = 3/2 ∧
    risk (1:K) 1 1 0 0 = 2 ∧ risk (1:K) 1 0 1 0 = 2 ∧
    risk (1:K) 1 0 0 1 = 2 := by
  unfold risk
  grind


/-!
## A shared linear sketch

The two worker corrections use the same final row count. The last
identity permits signed integral measurements without a division.
-/

def outer (x : Vec K n) (y : Vec K d) : Mat K n d := fun i j => x i*y j

theorem outer_left (F : Mat K a n) (x : Vec K n) (y : Vec K d) :
    compose F (outer x y) = outer (mv F x) y := by
  funext i j
  change total _ (fun k => x k*y j * F i k) = dot (F i) x*y j
  rw [show (fun k => x k*y j * F i k) = (fun k => y j*(F i k*x k)) by
    funext k; grind,total_scale]
  change y j * dot (F i) x = _
  grind

theorem outer_tr (x : Vec K n) (y : Vec K d) : tr (outer x y) = outer y x := by
  funext i j
  change x j*y i = _
  unfold outer
  grind

theorem rank_one (F : Mat K a n) (G : Mat K b d) (x : Vec K n) (y : Vec K d) :
    sketch F (outer x y) G = outer (mv F x) (mv G y) := by
  have eq : compose (outer x y) (tr G) = outer x (mv G y) := by
    have t := congrArg tr (outer_left G y x)
    rw [transpose,outer_tr,outer_tr] at t
    exact t
  rw [sketch,eq,outer_left]

theorem add_sketch (F : Mat K a n) (G : Mat K b d) (A B : Mat K n d) :
    sketch F (plus A B) G = plus (sketch F A G) (sketch F B G) := by
  unfold sketch
  rw [product_assoc,product_plus,product_assoc F,product_assoc F]
  apply by_action
  intro x
  simp only [compose_apply,Projection.action_plus]

theorem centered (F : Mat K a n) (G : Mat K b d) (A : Mat K n d)
    (y : Vec K d) (m : K) :
    sketch F (Projection.blend m (-1) A (outer (fun _ => 1) y)) G =
      Projection.blend m (-1) (sketch F A G) (outer (mv F (fun _ => 1)) (mv G y)) := by
  have mix_action (p q : K) {k l : Nat} (M N : Mat K k l) (x : Vec K l) :
      mv (Projection.blend p q M N) x = mix p q (mv M x) (mv N x) := by
    funext i
    change dot (mix p q (M i) (N i)) x = p*dot (M i) x + q*dot (N i) x
    rw [dot_swap,dot_mix,dot_swap x,dot_swap x]
  rw [← rank_one]
  apply by_action
  intro x
  simp only [sketch,compose_apply,mix_action,mv_mix]

theorem merge_integer (m x y u v : Int) :
    m*(x+y)-(u+v) = (m*x-u)+(m*y-v) := by grind

end C26.CoreSketch
