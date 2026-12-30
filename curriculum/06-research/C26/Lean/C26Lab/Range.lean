import C26Lab.Projection
import C26Lab.Ridge

set_option warningAsError true

namespace C26.Range

open Std Lean.Grind C26.Fit
open C26.Transfer (compose compose_apply)
open C26.Projection (energy columns identityMatrix identity_action project
  col_product by_action preserve plus action_plus)
open C26.Sensitivity (axis axis_image axis_sq cauchy)
attribute [local instance] Semiring.natCast

/-!
# Chapters 31 and 32. A trial action and its best coordinates

A frame Q is supplied with orthonormal columns. All statements about
the spectral error compare squared gains on arbitrary vectors. This
allows direct comparisons over ordered fields, also when the gain
has no square root in the field.
-/

variable {K : Type} [Field K] {n d k r t m : Nat}

def coordinates (A : Mat K n d) (Q : Mat K n r) := compose (tr Q) A

def difference (A B : Mat K n d) : Mat K n d := fun i => sub (A i) (B i)

def err (A : Mat K n d) (Q : Mat K n r) (C : Mat K r d) :=
  difference A (compose Q C)

def lost (A : Mat K n d) (Q : Mat K n r) := err A Q (coordinates A Q)

theorem action (A B : Mat K n d) (x : Vec K d) :
    mv (difference A B) x = sub (mv A x) (mv B x) := by
  funext i
  change dot (sub (A i) (B i)) x = dot (A i) x - dot (B i) x
  rw [dot_swap,dot_sub,dot_swap x,dot_swap x]

theorem transpose (A : Mat K n d) (B : Mat K d r) :
    tr (compose A B) = compose (tr B) (tr A) := by
  funext i
  exact col_product A B i

theorem coeff (A : Mat K n d) (Q : Mat K n r) (j : Fin d) (a : Fin r) :
    coordinates A Q a j =
      total (List.finRange n) (fun i => Q i a * A i j) := by
  change tr (compose (tr Q) A) j a = _
  rw [col_product]
  rfl

theorem lifted (A : Mat K n d) (Q : Mat K n r) (x : Vec K d) :
    mv (compose Q (coordinates A Q)) x = project Q (mv A x) := by
  rw [coordinates,compose_apply,compose_apply]
  rfl

theorem lift_frame (Q : Mat K n r) (U : Mat K r k)
    (oq : Orthonormal Q) (ou : Orthonormal U) :
    Orthonormal (compose Q U) := by
  intro y
  rw [transpose,compose_apply,compose_apply,oq,ou]

theorem lift_factors (Q : Mat K n r) (B : Mat K r d)
    (U : Mat K r k) (T : Mat K k k) (V : Mat K d k)
    (factor : B = compose U (compose T (tr V))) :
    compose Q B = compose (compose Q U) (compose T (tr V)) := by
  rw [factor,Projection.product_assoc]

theorem residual_action (A : Mat K n d) (Q : Mat K n r) (x : Vec K d) :
    mv (lost A Q) x = residual Q (mv A x) := by
  rw [lost,err,action,lifted]
  rfl

theorem vector_split (Q : Mat K n r) (h : Orthonormal Q)
    (b : Vec K n) (c : Vec K r) :
    sq (sub b (mv Q c)) = sq (residual Q b) + sq (sub (mv (tr Q) b) c) := by
  have e := Fit.projection Q Q (identityMatrix K r)
    (fun x => by rw [identity_action]) h b c
  rw [loss, identity_action, expand, expand c,dot_swap (mv Q c) b] at e
  rw [expand, expand (mv (tr Q) b),dot_swap (mv (tr Q) b) c]
  grind

theorem pointwise (A : Mat K n d) (Q : Mat K n r) (h : Orthonormal Q)
    (C : Mat K r d) (x : Vec K d) :
    sq (mv (err A Q C) x) = sq (mv (lost A Q) x) +
      sq (mv (difference (coordinates A Q) C) x) := by
  rw [err,action,compose_apply,residual_action,action,coordinates,compose_apply]
  exact vector_split Q h _ _

theorem frobenius (A : Mat K n d) (Q : Mat K n r) (h : Orthonormal Q)
    (C : Mat K r d) :
    energy (err A Q C) = energy (lost A Q) +
      energy (difference (coordinates A Q) C) := by
  rw [columns,columns (lost A Q),columns (difference _ _)]
  unfold energy
  rw [← total_add]
  apply congrArg (total _)
  funext j
  have e := pointwise A Q h C (axis j)
  have read {p : Nat} (M : Mat K p d) : mv M (axis j) = tr M j :=
    axis_image (tr M) j
  simp only [read] at e
  exact e

def Upper [LE K] (A : Mat K n d) (v : K) :=
  ∀ x, sq (mv A x) ≤ v * sq x

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem frobenius_minimum (A : Mat K n d) (Q : Mat K n r) (h : Orthonormal Q)
    (C : Mat K r d) :
    energy (lost A Q) ≤ energy (err A Q C) ∧
    (energy (err A Q C) = energy (lost A Q) ↔ C = coordinates A Q) := by
  rw [frobenius A Q h]
  have a := Projection.nonnegative (difference (coordinates A Q) C)
  refine ⟨by grind, ?_⟩
  constructor
  · intro e
    have z := Projection.vanishing_energy (difference (coordinates A Q) C) (by grind)
    funext i j
    have w := congrFun (congrFun z i) j
    change coordinates A Q i j - C i j = 0 at w
    grind
  · intro eq
    subst C
    exact (frobenius A Q h (coordinates A Q)).symm

theorem spectral_minimum (A : Mat K n d) (Q : Mat K n r)
    (h : Orthonormal Q) (C : Mat K r d) (v : K) (bound : Upper (err A Q C) v) :
    Upper (lost A Q) v := by
  intro x
  have e := bound x
  rw [pointwise A Q h] at e
  have z := sq_nonneg (mv (difference (coordinates A Q) C) x)
  grind

end Ordered

/-!
## The entire family of minimizing rows

For the 3,2 diagonal example, an arbitrary approximation with columns
in the required subspace has one free row (a,b). Testing the second
axis forces b = 0 for every optimal approximation.
-/

def pair (a b : K) : Vec K 2 := fun i => if i = 0 then a else b

def diag (s t : K) : Mat K 2 2 :=
  fun i => if i = 0 then pair s 0 else pair 0 t

def column (a b : K) : Mat K 2 1 := fun i _ => pair a b i

def row (a b : K) : Mat K 1 2 := fun _ => pair a b

omit [Field K] in
theorem pair0 (a b : K) : pair a b 0 = a := by simp [pair]
omit [Field K] in
theorem pair1 (a b : K) : pair a b 1 = b := by
  simp only [pair,ite_eq_right (by decide : (1:Fin 2) ≠ 0)]

theorem eval_col (a b : K) (x : Vec K 1) (i : Fin 2) :
    mv (column a b) x i = pair a b i * x 0 := Ridge.one _ _

theorem eval_row (a b : K) (x : Vec K 2) (i : Fin 1) :
    mv (row a b) x i = a*x 0+b*x 1 := by
  change dot (pair a b) x = _
  rw [Ridge.two,pair0,pair1]

theorem row_kernel (x : Vec K 2) :
    mv (row 1 0) x 0 = x 0 ∧ mv (row 0 1) x 0 = x 1 := by
  rw [eval_row,eval_row]
  grind

theorem same_range (y : Vec K 1) :
    mv (row 1 0) (pair (y 0) 0) = y ∧ mv (row 0 1) (pair 0 (y 0)) = y := by
  constructor <;> funext i <;> rw [show i = 0 from Subsingleton.elim _ _,
    eval_row,pair0,pair1] <;> grind

theorem disjoint_kernels (x y : Vec K 2)
    (p : mv (row 1 0) x 0 = 0) (q : mv (row 0 1) y 0 = 0) : dot x y = 0 := by
  rw [Ridge.two]
  rw [(row_kernel _).1] at p
  rw [(row_kernel _).2] at q
  grind

theorem diag_action (s t : K) (x : Vec K 2) :
    mv (diag s t) x 0 = s*x 0 ∧ mv (diag s t) x 1 = t*x 1 := by
  change dot (pair s 0) x = _ ∧ dot (pair 0 t) x = _
  rw [Ridge.two,Ridge.two,pair0,pair1,pair0,pair1]
  grind

theorem unit_column (a b : K) (h : a^2+b^2=1) :
    Orthonormal (column a b) := by
  intro x
  funext i
  change dot (pair a b) (mv (column a b) x) = x i
  rw [Ridge.two,eval_col,eval_col,pair0,pair1,show i = 0 from Subsingleton.elim _ _]
  have z := congrArg (fun w => w*x 0) h
  grind

theorem sq_pair (x : Vec K 2) : sq x = (x 0)^2+(x 1)^2 := by
  rw [sq,Ridge.two]
  grind

theorem first_axis_error (s t : K) (C : Mat K 1 2) (x : Vec K 2) :
    sq (mv (err (diag s t) (column 1 0) C) x) =
      ((s-C 0 0)*x 0 - C 0 1*x 1)^2 + (t*x 1)^2 := by
  rw [sq_pair,err,action,compose_apply]
  unfold sub
  rw [(diag_action _ _ _).1,(diag_action _ _ _).2,eval_col,eval_col,pair0,pair1]
  have z : mv C x 0 = C 0 0*x 0 + C 0 1*x 1 := Ridge.two _ _
  rw [z]
  grind

theorem frob_columns (A : Mat K n 2) :
    energy A = sq (mv A (pair 1 0)) + sq (mv A (pair 0 1)) := by
  have left : pair (1:K) 0 = axis (n:=2) 0 := by
    funext i
    simp only [pair,axis,eq_comm]
  have right : pair (0:K) 1 = axis (n:=2) 1 := by
    funext i
    unfold pair axis
    split <;> split <;> first | rfl | omega
  rw [left,right,show mv A (axis 0) = tr A 0 from axis_image (tr A) 0,
    show mv A (axis 1) = tr A 1 from axis_image (tr A) 1, columns]
  change sq (tr A 0) + (sq (tr A 1) + 0) = _
  grind

theorem first_axis_frob (s t : K) (C : Mat K 1 2) :
    energy (err (diag s t) (column 1 0) C) =
      (s-C 0 0)^2+(C 0 1)^2+t^2 := by
  rw [frob_columns,first_axis_error,first_axis_error,pair0,pair1,pair0,pair1]
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem square (x : K) : 0 ≤ x^2 := by
  by_cases p : 0 ≤ x
  · have := OrderedRing.mul_nonneg p p
    grind
  have q : 0 ≤ -x := by grind
  have := OrderedRing.mul_nonneg q q
  grind

theorem endpoints (s t a : K) (h : 0 ≤ t) :
    (s-a)^2 ≤ t^2 ↔ s-t ≤ a ∧ a ≤ s+t := by
  constructor
  · intro q
    by_cases p : s-t ≤ a
    · by_cases k : a ≤ s+t
      · exact ⟨p,k⟩
      have z := OrderedRing.mul_pos (show 0 < a-s-t by grind) (show 0 < a-s+t by grind)
      grind
    have z := OrderedRing.mul_pos (show 0 < s-a-t by grind) (show 0 < s-a+t by grind)
    grind
  · rintro ⟨p,q⟩
    have z := OrderedRing.mul_nonneg (show 0 ≤ a-s+t by grind) (show 0 ≤ s+t-a by grind)
    grind

theorem forced (s t : K) (C : Mat K 1 2) (v : K)
    (h : Upper (err (diag s t) (column 1 0) C) v) :
    (s-C 0 0)^2 ≤ v ∧ (C 0 1)^2+t^2 ≤ v ∧ t^2 ≤ v := by
  have f := h (pair 1 0)
  have g := h (pair 0 1)
  rw [first_axis_error,sq_pair,pair0,pair1] at f g
  have z := square (C 0 1)
  grind

theorem minimizers (s t : K) (ht : 0 ≤ t) (C : Mat K 1 2) :
    Upper (err (diag s t) (column 1 0) C) (t^2) ↔
      C 0 1 = 0 ∧ s-t ≤ C 0 0 ∧ C 0 0 ≤ s+t := by
  constructor
  · intro h
    obtain ⟨a,b,_⟩ := forced _ _ _ _ h
    have z := square (C 0 1)
    exact ⟨Fit.square_zero _ (by grind), (endpoints _ _ _ ht).mp a⟩
  · rintro ⟨e,p⟩ x
    have w := (endpoints _ _ _ ht).mpr p
    have z := OrderedRing.mul_le_mul_of_nonneg_right w (square (x 0))
    rw [first_axis_error,sq_pair,e]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem all_directions (s t a : K) (x : Vec K 2) (h : a = s-t ∨ a = s+t) :
    sq (mv (err (diag s t) (column 1 0) (row a 0)) x) = t^2*sq x := by
  rw [first_axis_error,sq_pair]
  unfold row
  rw [pair0,pair1]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem midpoint (s t : K) :
    sq (mv (err (diag s t) (column 1 0) (row s 0)) (pair 1 0)) = 0 := by
  rw [first_axis_error,pair0,pair1]
  unfold row
  rw [pair0,pair1]
  grind

theorem diagonal_example (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let A := diag (3:K) 2
    let Q := column (1:K) 0
    let E := err A Q (row 3 0)
    let F := err A Q (row 2 0)
    Upper E 4 ∧ Upper F 4 ∧ energy E = 4 ∧ energy F = 5 ∧
      (∀ C v, Upper (err A Q C) v → 4 ≤ v) ∧
      coordinates A Q = row 3 0 := by
  dsimp only
  have a : ∀ u : K, 1 ≤ u → u ≤ 5 →
      Upper (err (diag 3 2) (column 1 0) (row u 0)) 4 := by
    intro u p q
    rw [show (4:K) = 2^2 by grind,minimizers _ _ (by grind)]
    unfold row
    rw [pair0,pair1]
    grind
  refine ⟨a _ (by grind) (by grind),a _ (by grind) (by grind),?_,?_,?_,?_⟩
  · rw [first_axis_frob]
    unfold row
    rw [pair0,pair1]
    grind
  · rw [first_axis_frob]
    unfold row
    rw [pair0,pair1]
    grind
  · intro C v h
    have z := (forced _ _ _ _ h).2.2
    grind
  · apply by_action
    intro x
    funext i
    rw [coordinates,compose_apply]
    change dot (pair 1 0) (mv (diag (3:K) 2) x) = _
    rw [Ridge.two,pair0,pair1,(diag_action _ _ _).1,eval_row]
    grind

end Ordered

/-!
## Width and storage

The dense multiplication count records two operations per product.
A counter initialized by the first product instead saves one addition
per nonempty output dot product.
-/

def slots (n d r : Nat) := n*r+r*d

theorem work (n d m r : Nat) :
    n*m*(2*d) + r*d*(2*n) = 2*n*d*(m+r) ∧
    slots n d r + (d*m+n*m) = (r+m)*(n+d) := by
  unfold slots
  grind

theorem threshold (n d r : Nat) (p : r ≤ n) (q : r ≤ d) :
    slots n d r < n*d ↔ r^2 < (n-r)*(d-r) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le p
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le q
  unfold slots
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  grind

theorem final_width (n d r : Nat) (a : 0 < n) (b : 0 < d) :
    slots n d r < n*d ↔ r ≤ (n*d-1)/(n+d) := by
  have p := Nat.mul_pos a b
  unfold slots
  rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_add,Nat.mul_comm r n]
  omega

theorem storage_examples (r : Nat) :
    (slots 120 80 r < 120*80 ↔ r ≤ 47) ∧
    slots 120 80 (40+8) = 120*80 ∧
    slots 120 80 40 = 8000 ∧ 120*80 - slots 120 80 40 = 1600 := by
  unfold slots
  omega

/-!
# Chapter 32. Trial residual on an arbitrary split

We keep separate matrix factors for the two blocks. The head and
tail scale maps need not be diagonal in the proof. Neither a gap
between the scales nor a lower bound on the head scale is used.
-/

def blocks (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t) :=
  plus (compose U (compose S (tr V))) (compose N (compose T (tr W)))

def Hits (V : Mat K d k) (Ω : Mat K d m) (H : Mat K m k) :=
  ∀ a, mv (tr V) (mv Ω (mv H a)) = a

def leak (T : Mat K t t) (W : Mat K d t) (Ω : Mat K d m) (H : Mat K m k) :=
  compose T (compose (tr W) (compose Ω H))

def trial (A : Mat K n d) (Ω : Mat K d m) (H : Mat K m k) (V : Mat K d k) :=
  compose (compose A Ω) (compose H (tr V))

def tailMap (V : Mat K d k) (W : Mat K d t) (T : Mat K t t) (D : Mat K t k) :=
  difference (compose T (tr W)) (compose D (tr V))

def Contains (Q : Mat K n r) (Y : Mat K n m) :=
  ∀ y, ∃ c, mv Y y = mv Q c

theorem hit_from_inverse (V : Mat K d k) (Ω : Mat K d m) (H : Mat K m k)
    (right : compose (compose (tr V) Ω) H = identityMatrix K k) :
    Hits V Ω H := by
  intro a
  rw [← compose_apply,← compose_apply,right,identity_action]

theorem coordinates_hit (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Hits V Ω H) (a : Vec K k) :
    mv (blocks U S V N T W) (mv Ω (mv H a)) =
      mix 1 1 (mv U (mv S a)) (mv N (mv (leak T W Ω H) a)) := by
  simp only [blocks,action_plus,compose_apply,hit a,leak]

theorem graph (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Hits V Ω H)
    (J : Mat K k k) (right : ∀ y, mv S (mv J y) = y) (y : Vec K k) :
    ∃ z, mv (compose (blocks U S V N T W) Ω) z =
      mix 1 1 (mv U y) (mv N (mv (compose (leak T W Ω H) J) y)) := by
  refine ⟨mv H (mv J y),?_⟩
  rw [compose_apply,coordinates_hit _ _ _ _ _ _ _ _ hit,right,compose_apply]

theorem cancellation (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Hits V Ω H) :
    let A := blocks U S V N T W
    difference A (trial A Ω H V) =
      compose N (tailMap V W T (leak T W Ω H)) := by
  dsimp only
  apply by_action
  intro x
  rw [action,trial,compose_apply,compose_apply,compose_apply,
    coordinates_hit _ _ _ _ _ _ _ _ hit,compose_apply,tailMap,action,compose_apply,compose_apply,
    mv_sub,blocks,action_plus,compose_apply,compose_apply,compose_apply,compose_apply]
  funext i
  unfold sub mix
  grind

theorem exact_trial (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Hits V Ω H) :
    let A := compose U (compose S (tr V))
    trial A Ω H V = A := by
  dsimp only
  apply by_action
  intro x
  simp only [trial,compose_apply,hit (mv (tr V) x)]

theorem exact_sample (A : Mat K n d) (Ω : Mat K d m)
    (Q : Mat K n r) (h : Orthonormal Q) (c : Contains Q (compose A Ω))
    (V : Mat K d k) (H : Mat K m k) (exactFit : trial A Ω H V = A) :
    compose Q (coordinates A Q) = A := by
  apply by_action
  intro x
  obtain ⟨v,e⟩ := c (mv H (mv (tr V) x))
  rw [← compose_apply,← compose_apply,← Projection.product_assoc,show
      compose (compose A Ω) (compose H (tr V)) = A from exactFit] at e
  rw [lifted,project,e,h]

theorem image_split (V : Mat K d k) (W : Mat K d t) (T : Mat K t t) (D : Mat K t k)
    (hv : Orthonormal V) (hw : Orthonormal W)
    (perp : ∀ a, mv (tr W) (mv V a) = fun _ => 0) (y : Vec K t) :
    sq (mv (tr (tailMap V W T D)) y) =
      sq (mv (tr T) y) + sq (mv (tr D) y) := by
  have eq : tr (tailMap V W T D) =
      difference (compose W (tr T)) (compose V (tr D)) := by
    have swap (A B : Mat K t d) : tr (difference A B) = difference (tr A) (tr B) := rfl
    rw [tailMap,swap,transpose,transpose]
    rfl
  rw [eq,action,compose_apply,compose_apply,pythagoras _ _ (by
    rw [dot_adj,perp,dot_zero])]
  unfold sq
  rw [isometry _ hw,isometry _ hv]

theorem trial_energy (V : Mat K d k) (W : Mat K d t) (T : Mat K t t) (D : Mat K t k)
    (hv : Orthonormal V) (hw : Orthonormal W)
    (perp : ∀ a, mv (tr W) (mv V a) = fun _ => 0) :
    energy (tailMap V W T D) = energy T + energy D := by
  unfold energy
  rw [← total_add]
  apply congrArg (total _)
  funext j
  have e := image_split V W T D hv hw perp (axis j)
  rw [axis_image,axis_image,axis_image] at e
  exact e

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem trial_comparison (A : Mat K n d) (Q : Mat K n r)
    (h : Orthonormal Q) (Ω : Mat K d m) (c : Contains Q (compose A Ω))
    (H : Mat K m k) (V : Mat K d k) (x : Vec K d) :
    sq (mv (lost A Q) x) ≤ sq (mv (difference A (trial A Ω H V)) x) := by
  obtain ⟨w,e⟩ := c (mv H (mv (tr V) x))
  rw [residual_action,action,trial,compose_apply,compose_apply _ (tr V),e,vector_split _ h]
  have z := sq_nonneg (sub (mv (tr Q) (mv A x)) w)
  grind

theorem energy_le (A B : Mat K n d) (h : ∀ x, sq (mv A x) ≤ sq (mv B x)) :
    energy A ≤ energy B := by
  rw [columns,columns B]
  have aux (js : List (Fin d)) :
      total js (fun j => sq (tr A j)) ≤ total js (fun j => sq (tr B j)) := by
    induction js with
    | nil => rw [total,total]; grind
    | cons j js ih =>
      have z := h (axis j)
      rw [show mv A (axis j) = tr A j from axis_image (tr A) j,
        show mv B (axis j) = tr B j from axis_image (tr B) j] at z
      rw [total,total]
      grind
  exact aux _

theorem frob_bound (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Hits V Ω H)
    (Q : Mat K n r) (h : Orthonormal Q)
    (c : Contains Q (compose (blocks U S V N T W) Ω))
    (hv : Orthonormal V) (hw : Orthonormal W) (hn : Orthonormal N)
    (perp : ∀ a, mv (tr W) (mv V a) = fun _ => 0) :
    energy (lost (blocks U S V N T W) Q) ≤ energy T + energy (leak T W Ω H) := by
  have w := energy_le _ _ (trial_comparison _ Q h Ω c H V)
  rw [cancellation _ _ _ _ _ _ _ _ hit,preserve _ _ hn,trial_energy _ _ _ _ hv hw perp] at w
  exact w

theorem dual (A : Mat K n d) (v : K) (p : 0 ≤ v) (h : Upper A v) :
    Upper (tr A) v := by
  intro y
  let x := mv (tr A) y
  change sq x ≤ v * sq y
  have b := sq_nonneg y
  have a := sq_nonneg x
  by_cases z : sq x = 0
  · rw [z]
    exact OrderedRing.mul_nonneg p b
  have w := cauchy (mv A x) y
  rw [dot_adj,show dot x (mv (tr A) y) = sq x from rfl] at w
  have d := OrderedRing.mul_le_mul_of_nonneg_right (h x) b
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < sq x by grind)).mp
  grind

theorem trial_gain (V : Mat K d k) (W : Mat K d t) (T : Mat K t t) (D : Mat K t k)
    (hv : Orthonormal V) (hw : Orthonormal W)
    (perp : ∀ a, mv (tr W) (mv V a) = fun _ => 0) (v : K) (p : 0 ≤ v) :
    Upper (tailMap V W T D) v ↔
      ∀ y, sq (mv (tr T) y) + sq (mv (tr D) y) ≤ v * sq y := by
  constructor
  · intro a y
    have b := dual _ _ p a y
    rw [image_split _ _ _ _ hv hw perp] at b
    exact b
  · intro b
    have adj : Upper (tr (tailMap V W T D)) v := by
      intro y
      rw [image_split _ _ _ _ hv hw perp]
      exact b y
    exact dual _ _ p adj

theorem spectral_bound (U : Mat K n k) (S : Mat K k k) (V : Mat K d k)
    (N : Mat K n t) (T : Mat K t t) (W : Mat K d t)
    (Ω : Mat K d m) (H : Mat K m k) (hit : Hits V Ω H)
    (Q : Mat K n r) (h : Orthonormal Q)
    (c : Contains Q (compose (blocks U S V N T W) Ω))
    (hv : Orthonormal V) (hw : Orthonormal W) (hn : Orthonormal N)
    (perp : ∀ a, mv (tr W) (mv V a) = fun _ => 0)
    (s z : K) (a : 0 ≤ s) (b : 0 ≤ z)
    (p : Upper T s) (q : Upper (leak T W Ω H) z) :
    Upper (lost (blocks U S V N T W) Q) (s+z) := by
  have e : Upper (tailMap V W T (leak T W Ω H)) (s+z) := by
    apply (trial_gain _ _ _ _ hv hw perp _ (by grind)).mpr
    intro y
    have f := dual _ _ a p y
    have g := dual _ _ b q y
    grind
  intro x
  have w := trial_comparison _ Q h Ω c H V x
  have iso (y : Vec K t) : sq (mv N y) = sq y := isometry _ hn _ _
  rw [cancellation _ _ _ _ _ _ _ _ hit,compose_apply,iso] at w
  exact Std.le_trans w (e x)

theorem relative (e t d u v : K) (h : e ≤ t+d)
    (budget : v*d ≤ u*t) (p : 0 < v) :
    v*e ≤ (v+u)*t ∧ e ≤ (1+u/v)*t := by
  have w := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt p)
  have q : u/v*v = u := Field.div_mul_cancel (by grind)
  have z : v*e ≤ (v+u)*t := by grind
  refine ⟨z,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
  rw [show v*((1+u/v)*t) = (v+u)*t by grind]
  exact z

theorem relative_length (a b factor : K) (pb : 0 ≤ b)
    (pf : 0 ≤ factor) (h : a^2 ≤ factor^2*b^2) : a ≤ factor*b := by
  have z := OrderedRing.mul_nonneg pf pb
  by_cases w : a ≤ factor*b
  · exact w
  have q := OrderedRing.mul_pos (show 0 < a-factor*b by grind)
    (show 0 < a+factor*b by grind)
  grind

end Ordered

/-!
## An exact formula for a tilted sample

A trial fit uses the row (1,0). Completing the square gives both
the best row for the unnormalized sample and the size of the gap.
-/

theorem sampled_column (s u z : K) :
    compose (diag s 1) (column u z) = column (s*u) z := by
  apply by_action
  intro x
  funext i
  rw [compose_apply]
  rcases (show i = 0 ∨ i = 1 from by omega) with e | e
  · rw [e,(diag_action _ _ _).1,eval_col,eval_col,pair0,pair0]
    grind
  · rw [e,(diag_action _ _ _).2,eval_col,eval_col,pair1,pair1]
    grind

theorem tilted_error (s z : K) (C : Mat K 1 2) :
    energy (err (diag s 1) (column s z) C) =
      (s-s*C 0 0)^2+(z*C 0 0)^2+(s*C 0 1)^2+(1-z*C 0 1)^2 := by
  have step (x : Vec K 2) :
      sq (mv (err (diag s 1) (column s z) C) x) =
        (s*x 0-s*(C 0 0*x 0+C 0 1*x 1))^2+(x 1-z*(C 0 0*x 0+C 0 1*x 1))^2 := by
    rw [sq_pair,err,action,compose_apply]
    unfold sub
    have eq : mv C x 0 = C 0 0*x 0+C 0 1*x 1 := Ridge.two _ _
    rw [(diag_action _ _ _).1,(diag_action _ _ _).2,eval_col,eval_col,pair0,pair1,eq]
    grind
  rw [frob_columns,step,step,pair0,pair1,pair0,pair1]
  grind

theorem tilted_identity (s z : K) (C : Mat K 1 2) :
    (s^2+z^2)*energy (err (diag s 1) (column s z) C) =
      s^2*(1+z^2)+((s^2+z^2)*C 0 0-s^2)^2+((s^2+z^2)*C 0 1-z)^2 := by
  rw [tilted_error]
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem tilted_optimum (s z : K) (pos : 0 < s^2+z^2) :
    let A := diag s 1
    let Q := column s z
    let M := row (s^2/(s^2+z^2)) (z/(s^2+z^2))
    (s^2+z^2)*energy (err A Q M) = s^2*(1+z^2) ∧
      (∀ C, energy (err A Q M) ≤ energy (err A Q C)) ∧
      energy (err A Q (row 1 0)) = 1+z^2 := by
  dsimp only
  have a : s^2/(s^2+z^2)*(s^2+z^2) = s^2 := Field.div_mul_cancel (by grind)
  have b : z/(s^2+z^2)*(s^2+z^2) = z := Field.div_mul_cancel (by grind)
  have e : (s^2+z^2)*energy (err (diag s 1) (column s z)
      (row (s^2/(s^2+z^2)) (z/(s^2+z^2)))) = s^2*(1+z^2) := by
    rw [tilted_identity]
    unfold row
    rw [pair0,pair1]
    grind
  refine ⟨e,?_,?_⟩
  · intro C
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
    rw [e,tilted_identity]
    have h := square ((s^2+z^2)*C 0 0-s^2)
    have g := square ((s^2+z^2)*C 0 1-z)
    grind
  · rw [tilted_error]
    unfold row
    rw [pair0,pair1]
    grind

theorem tilted_example (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let A := diag (4:K) 1
    let Y := column (4:K) 2
    compose A (column 1 2) = Y ∧
      (∃ M, energy (err A Y M) = 4 ∧ ∀ C, 4 ≤ energy (err A Y C)) ∧
      energy (err A Y (row 1 0)) = 5 ∧
      dot (pair (-2:K) 4) (pair 4 2) = 0 ∧ sq (pair (-2:K) 4) = 20 ∧
      sq (mv (tr A) (pair (-2) 4)) = 80 := by
  dsimp only
  obtain ⟨e,optimal,trialEq⟩ := tilted_optimum (4:K) 2 (by grind)
  refine ⟨by rw [sampled_column,show (4:K)*1 = 4 by grind],⟨?_,?_,?_⟩,by grind,?_,?_,?_⟩
  · exact row (4^2/(4^2+2^2)) (2/(4^2+2^2))
  · grind
  · intro C
    have := optimal C
    grind
  · rw [Ridge.two,pair0,pair1,pair0,pair1]
    grind
  · rw [sq_pair,pair0,pair1]
    grind
  · have eq : tr (diag (4:K) 1) = diag 4 1 := by
      funext i j
      rcases (show i = 0 ∨ i = 1 from by omega) with e | e <;>
        rcases (show j = 0 ∨ j = 1 from by omega) with h | h <;> rw [e,h] <;> rfl
    rw [eq,sq_pair,(diag_action _ _ _).1,(diag_action _ _ _).2,pair0,pair1]
    grind

/-!
## Missing the first coordinate

Testing an arbitrary rank-one approximation on a nonzero vector in
its kernel proves the lower bound independently of a singular value
theorem. Both norms attain this bound on the first coordinate line.
-/

theorem gain_from_energy (A : Mat K 2 2) : Upper A (energy A) := by
  intro x
  have h := cauchy (A 0) x
  have g := cauchy (A 1) x
  rw [sq_pair]
  change (dot (A 0) x)^2 + (dot (A 1) x)^2 ≤ (sq (A 0)+(sq (A 1)+0))*sq x
  grind

theorem kernel_test (Q : Mat K 2 1) (C : Mat K 1 2) (s v : K)
    (p : 1 ≤ s) (h : Upper (err (diag s 1) Q C) v) : 1 ≤ v := by
  have w : ∃ x : Vec K 2, 0 < sq x ∧ mv C x 0 = 0 := by
    by_cases e : C 0 1 = 0
    · refine ⟨pair 0 1,?_,?_⟩
      · rw [sq_pair,pair0,pair1]
        grind
      · change dot (C 0) (pair 0 1) = _
        rw [Ridge.two,pair0,pair1,e]
        grind
    · refine ⟨pair (C 0 1) (-(C 0 0)),?_,?_⟩
      · rw [sq_pair,pair0,pair1]
        have a := square (C 0 1)
        have b := square (C 0 0)
        have u : (C 0 1)^2 ≠ 0 := fun r => e (Fit.square_zero _ (by grind))
        grind
      · change dot (C 0) _ = _
        rw [Ridge.two,pair0,pair1]
        grind
  obtain ⟨x,pos,e⟩ := w
  have z := h x
  have q (i : Fin 2) : mv Q (mv C x) i = 0 := by
    change dot (Q i) _ = _
    rw [Ridge.one,e]
    grind
  rw [sq_pair,err,action,compose_apply] at z
  unfold sub at z
  rw [q,q,(diag_action _ _ _).1,(diag_action _ _ _).2] at z
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  have y := OrderedRing.mul_nonneg (show 0 ≤ s-1 by grind) (show 0 ≤ s+1 by grind)
  have d := OrderedRing.mul_nonneg y (square (x 0))
  rw [sq_pair] at z ⊢
  grind

theorem optimal_tail (s : K) (p : 1 ≤ s) :
    (∀ Q : Mat K 2 1, ∀ C : Mat K 1 2, 1 ≤ energy (err (diag s 1) Q C)) ∧
    energy (err (diag s 1) (column 1 0) (row s 0)) = 1 ∧
    Upper (err (diag s 1) (column 1 0) (row s 0)) 1 := by
  refine ⟨fun Q C => kernel_test Q C s _ p (gain_from_energy _),?_,?_⟩
  · rw [first_axis_frob]
    unfold row
    rw [pair0,pair1]
    grind
  · intro x
    rw [first_axis_error,sq_pair]
    unfold row
    rw [pair0,pair1]
    have := square (x 0)
    grind

end Ordered

theorem no_inverse (K : Type) [Field K] :
    ¬ ∃ H, Hits (column (1:K) 0) (column 0 1) H := by
  rintro ⟨H,h⟩
  have e := congrFun (h (fun _ => 1)) 0
  change dot (pair 1 0) (mv (column 0 1) (mv H (fun _ => 1))) = 1 at e
  rw [Ridge.two,pair0,pair1,eval_col,eval_col,pair0,pair1] at e
  grind

theorem second_axis (s : K) :
    let Q := column (0:K) 1
    compose (diag s 1) Q = Q ∧ Orthonormal Q ∧
      energy (lost (diag s 1) Q) = s^2 ∧
      ∀ x, sq (mv (lost (diag s 1) Q) x) = (s*x 0)^2 := by
  dsimp only
  have eq (x : Vec K 2) :
      sq (mv (lost (diag s 1) (column 0 1)) x) = (s*x 0)^2 := by
    rw [sq_pair,residual_action]
    unfold residual sub
    rw [eval_col,eval_col,pair0,pair1]
    have e : mv (tr (column 0 1)) (mv (diag s 1) x) 0 = x 1 := by
      change dot (pair 0 1) (mv (diag s 1) x) = _
      rw [Ridge.two,pair0,pair1,(diag_action _ _ _).2]
      grind
    rw [e,(diag_action _ _ _).1,(diag_action _ _ _).2]
    grind
  refine ⟨by rw [sampled_column,Semiring.mul_zero],unit_column _ _ (by grind),?_,eq⟩
  rw [frob_columns,eq,eq,pair0,pair0]
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem missed_gain (s v : K) :
    Upper (lost (diag s 1) (column 0 1)) v ↔ s^2 ≤ v := by
  have eq := (second_axis s).2.2.2
  constructor
  · intro h
    have e := h (pair 1 0)
    rw [eq,sq_pair,pair0,pair1] at e
    grind
  · intro h x
    have p := square s
    have a := OrderedRing.mul_le_mul_of_nonneg_right h (square (x 0))
    have b := OrderedRing.mul_nonneg (show 0 ≤ v by grind) (square (x 1))
    rw [eq,sq_pair]
    grind

theorem unbounded (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (B : Nat) (p : 0 < B) :
    let s := (B:K)+1
    let A := diag s 1
    let Ω := column (0:K) 1
    1 < s ∧ compose A Ω = Ω ∧ Orthonormal Ω ∧
      ¬ (∃ H, Hits (column (1:K) 0) Ω H) ∧
      (∀ Q : Mat K 2 1, ∀ C : Mat K 1 2, 1 ≤ energy (err A Q C)) ∧
      energy (err A (column 1 0) (row s 0)) = 1 ∧
      (B:K) < energy (lost A Ω) := by
  dsimp only
  have a : 0 < (B:K) := by
    cases B with
    | zero => omega
    | succ n =>
      rw [Semiring.natCast_succ]
      have := OrderedRing.natCast_nonneg (R := K) (a := n)
      grind
  obtain ⟨m,q,e,_⟩ := second_axis ((B:K)+1)
  obtain ⟨low,eq,_⟩ := optimal_tail ((B:K)+1) (by grind)
  refine ⟨by grind,m,q,no_inverse K,low,eq,?_⟩
  rw [e]
  have := square (B:K)
  grind

end Ordered
end C26.Range
