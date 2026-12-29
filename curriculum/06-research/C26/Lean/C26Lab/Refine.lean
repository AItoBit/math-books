import C26Lab.Transfer
import C26Lab.Leverage

set_option warningAsError true

namespace C26.Refine

open Std Lean.Grind C26.Fit
open C26.Transfer (compose compose_apply metric cancel_pos polar)
attribute [local instance] Semiring.natCast

/-!
# From a right factor to repeated correction

The factor and its inverse are data. All products are actions on
vectors, so the proofs apply to rectangular designs and preserve
the order of the triangular solves. The response is unrestricted.
-/

variable {K : Type} [Field K] {m n d : Nat}

def Inverse (R V : Mat K d d) : Prop :=
  (∀ y, mv R (mv V y) = y) ∧ (∀ x, mv V (mv R x) = x)

def gram (B : Mat K n d) (x : Vec K d) := mv (tr B) (mv B x)

def correction (B : Mat K n d) (b : Vec K n) (w : K) (y : Vec K d) :=
  mix 1 w y (mv (tr B) (sub b (mv B y)))

def action (B : Mat K n d) (w : K) (x : Vec K d) :=
  mix 1 (-w) x (gram B x)

theorem form (B : Mat K n d) (u v : Vec K d) :
    dot u (gram B v) = dot (mv B u) (mv B v) :=
  (dot_adj B u (mv B v)).symm

theorem coordinates [LE K] (A : Mat K n d) (R V : Mat K d d) (inv : Inverse R V)
    (b : Vec K n) (x : Vec K d) :
    mv (compose A V) (mv R x) = mv A x ∧
    loss (compose A V) b (mv R x) = loss A b x ∧
    (Minimizes (compose A V) b (mv R x) ↔ Minimizes A b x) := by
  have eq (u : Vec K d) : loss (compose A V) b (mv R u) = loss A b u := by
    unfold loss
    rw [compose_apply,inv.2]
  refine ⟨by rw [compose_apply,inv.2],eq x,?_,?_⟩
  · intro h u
    rw [← eq,← eq]
    exact h (mv R u)
  · intro h y
    rw [eq]
    have p := h (mv V y)
    rw [← eq (mv V y),inv.1] at p
    exact p

theorem sketch_identity (A : Mat K n d) (S : Mat K m n)
    (Q : Mat K m d) (R V : Mat K d d) (inv : Inverse R V)
    (fac : Factor (compose S A) Q R) (y : Vec K d) :
    mv S (mv (compose A V) y) = mv Q y := by
  rw [compose_apply,← compose_apply S A,fac,inv.1]

theorem triangular (t a b x y : K) :
    (x-t*y)+t*y = x ∧ a*(x-t*y)+b*y = a*x+(b-a*t)*y ∧
    t*a+(b-a*t) = b := by
  grind

theorem sampled_step (Q : Mat K m d) (orth : Orthonormal Q)
    (c : Vec K m) (y : Vec K d) :
    correction Q c 1 y = mv (tr Q) c := by
  unfold correction
  rw [mv_sub,orth]
  funext i
  unfold mix sub
  grind

theorem iterate_error (B : Mat K n d) (b : Vec K n) (y u : Vec K d)
    (w : K) (opt : Normal B b u) :
    sub (correction B b w y) u = action B w (sub y u) := by
  unfold Normal at opt
  rw [mv_sub] at opt
  unfold correction action gram
  rw [mv_sub,mv_sub B,mv_sub]
  funext i
  have z := congrFun opt i
  unfold mix sub at *
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem separate (u v : Vec K d) (h : ∀ z, dot z u = dot z v) : u = v := by
  apply (sq_sub_zero _ _).1
  unfold sq
  rw [dot_sub,h]
  grind

theorem adjoint (A : Mat K n d) (V : Mat K d d) (w : Vec K n) :
    mv (tr (compose A V)) w = mv (tr V) (mv (tr A) w) := by
  apply separate
  intro z
  rw [← dot_adj,compose_apply,dot_adj,dot_adj]

theorem adjoint_inverse (R V : Mat K d d) (h : Inverse R V) (z : Vec K d) :
    mv (tr R) (mv (tr V) z) = z ∧ mv (tr V) (mv (tr R) z) = z := by
  constructor
  · apply separate
    intro x
    rw [← dot_adj,← dot_adj,h.2]
  · apply separate
    intro x
    rw [← dot_adj,← dot_adj,h.1]

theorem original_step (A : Mat K n d) (R V : Mat K d d) (h : Inverse R V)
    (b : Vec K n) (x : Vec K d) (w : K) :
    mv V (correction (compose A V) b w (mv R x)) =
      mix 1 w x (mv V (mv (tr V) (mv (tr A) (sub b (mv A x))))) := by
  unfold correction
  rw [mv_mix,h.2,adjoint,compose_apply,h.2]

theorem inverse_gram (A : Mat K n d) (S : Mat K m n)
    (Q : Mat K m d) (R V : Mat K d d) (inv : Inverse R V)
    (fac : Factor (compose S A) Q R) (orth : Orthonormal Q) (x : Vec K d) :
    gram (compose S A) (mv V (mv (tr V) x)) = x := by
  apply separate
  intro z
  rw [form,fac,fac,Fit.isometry Q orth,inv.1,← dot_adj,inv.2]

theorem initialization (Q : Mat K m d) (orth : Orthonormal Q) (c : Vec K m) :
    Minimizes Q c (mv (tr Q) c) := by
  apply (normal_iff _ _ _).1
  unfold Normal
  rw [mv_sub,orth]
  funext i
  unfold sub
  grind

def Bounds (B : Mat K n d) (e : K) : Prop :=
  ∀ y, (1-e)*sq (mv B y) ≤ sq y ∧ sq y ≤ (1+e)*sq (mv B y)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem design (A : Mat K n d) (S : Mat K m n)
    (Q : Mat K m d) (R V : Mat K d d) (inv : Inverse R V)
    (fac : Factor (compose S A) Q R) (orth : Orthonormal Q)
    (e : K) (emb : Leverage.Embeds S A e) :
    Bounds (compose A V) e := by
  intro y
  have h := emb (mv V y)
  have t := sketch_identity A S Q R V inv fac y
  rw [compose_apply] at t
  have q : sq (mv Q y) = sq y := Fit.isometry Q orth y y
  rw [t,q] at h
  rw [compose_apply]
  exact h

theorem eigen (B : Mat K n d) (e : K) (emb : Bounds B e)
    (x : Vec K d) (p : 0 < sq x) (v : K) (eq : ∀ i, gram B x i = v*x i) :
    (1-e)*v ≤ 1 ∧ 1 ≤ (1+e)*v := by
  have q : sq (mv B x) = v * sq x := by
    unfold sq
    rw [← form]
    unfold dot
    rw [← total_scale]
    congr 1
    funext i
    rw [eq]
    grind
  obtain ⟨a,b⟩ := emb x
  rw [q] at a b
  exact ⟨cancel_pos _ _ _ p (by grind),cancel_pos _ _ _ p (by grind)⟩

theorem interval (e v : K) (pos : 0 ≤ e) (small : e < 1)
    (a : (1-e)*v ≤ 1) (b : 1 ≤ (1+e)*v) :
    1/(1+e) ≤ v ∧ v ≤ 1/(1-e) := by
  have p : 1/(1+e)*(1+e) = 1 := Field.div_mul_cancel (by grind)
  have q : 1/(1-e)*(1-e) = 1 := Field.div_mul_cancel (by grind)
  exact ⟨cancel_pos (1+e) _ _ (by grind) (by grind),
    cancel_pos (1-e) _ _ (by grind) (by grind)⟩

theorem target (e M : K) (he : e < 1) (p : 0 ≤ M) :
    (1+e)/(1-e) ≤ M ↔ e ≤ (M-1)/(M+1) := by
  have a : (1+e)/(1-e)*(1-e) = 1+e := Field.div_mul_cancel (by grind)
  have b : (M-1)/(M+1)*(M+1) = M-1 := Field.div_mul_cancel (by grind)
  constructor
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 1-e by grind)
    exact cancel_pos (M+1) _ _ (by grind) (by grind)
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ M+1 by grind)
    exact cancel_pos (1-e) _ _ (by grind) (by grind)

theorem condition (e t C : K) (small : e < 1) (p : 0 ≤ t) (q : 0 ≤ C)
    (ratio : C^2 = (1+e)/(1-e)) :
    C ≤ t ↔ e ≤ (t^2-1)/(t^2+1) := by
  rw [← target _ _ small (OrderedRing.sq_nonneg (a := t)),← ratio]
  constructor
  · intro u
    have := OrderedRing.mul_nonneg (show 0 ≤ t-C by grind) (show 0 ≤ t+C by grind)
    grind
  · intro u
    by_cases k : C ≤ t
    · exact k
    have := OrderedRing.mul_pos (show 0 < C-t by grind) (show 0 < C+t by grind)
    grind

theorem ratios (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    (1+(3:K)/5)/(1-3/5) = 4 ∧ (1+(1:K)/3)/(1-1/3) = 2 := by
  grind

theorem targets (M : Nat) :
    (5+3 ≤ M*(5-3) ↔ 4 ≤ M) ∧ (3+1 ≤ M*(3-1) ↔ 2 ≤ M) := by
  omega

theorem reuse (m : Nat) :
    (120+15*m < 39*m ↔ 6 ≤ m) ∧ (120+15*m = 39*m ↔ m=5) := by
  omega

/-!
## Balancing the endpoints of the spectral interval

We keep the radius and both signed errors in the statement. Bounding
just the two inward-facing errors already implies uniqueness, even on
a singleton interval.
-/

theorem balance (a c : K) (p : 0 < a) (q : a ≤ c) :
    let w := 2/(a+c)
    let r := (c-a)/(a+c)
    0 ≤ r ∧ 1-w*a = r ∧ 1-w*c = -r ∧
    (∀ v t : K, 1-v*a ≤ t → v*c-1 ≤ t → r ≤ t) ∧
    (∀ v : K, 1-v*a ≤ r → v*c-1 ≤ r → v = w) := by
  let w := 2/(a+c)
  let r := (c-a)/(a+c)
  have d : 0 < a+c := by grind
  have f : w*(a+c) = 2 := Field.div_mul_cancel (by grind)
  have g : r*(a+c) = c-a := Field.div_mul_cancel (by grind)
  have k : 0 < c := by grind
  have l : 1-w*a = r := by
    have u : 1/(a+c)*(a+c) = 1 := Field.div_mul_cancel (by grind)
    grind
  have j : 1-w*c = -r := by grind
  change 0 ≤ r ∧ 1-w*a = r ∧ 1-w*c = -r ∧ _
  refine ⟨cancel_pos (a+c) _ _ d (by grind),l,j,?_,?_⟩
  · intro v t lo hi
    have u := OrderedRing.mul_le_mul_of_nonneg_left lo (Std.le_of_lt k)
    have v := OrderedRing.mul_le_mul_of_nonneg_left hi (Std.le_of_lt p)
    apply cancel_pos (a+c) _ _ d
    grind
  · intro v lo hi
    have u := cancel_pos a w v p (by grind)
    have z := cancel_pos c v w k (by grind)
    grind

theorem endpoints (a c w r : K) (p : 0 ≤ w)
    (left : 1-w*a ≤ r) (right : w*c-1 ≤ r)
    (x : K) (lo : a ≤ x) (hi : x ≤ c) :
    -r ≤ 1-w*x ∧ 1-w*x ≤ r ∧ (1-w*x)^2 ≤ r^2 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left lo p
  have k := OrderedRing.mul_le_mul_of_nonneg_left hi p
  have t := OrderedRing.mul_nonneg (show 0 ≤ r-(1-w*x) by grind)
    (show 0 ≤ r+(1-w*x) by grind)
  grind

theorem parameters (e : K) (p : 0 ≤ e) (s : e < 1) :
    let a := 1/(1+e)
    let c := 1/(1-e)
    0 < a ∧ a ≤ c ∧ 2/(a+c) = 1-e^2 ∧ (c-a)/(a+c) = e ∧
      c/a = (1+e)/(1-e) := by
  let a := 1/(1+e)
  let c := 1/(1-e)
  have l : a*(1+e) = 1 := Field.div_mul_cancel (by grind)
  have h : c*(1-e) = 1 := Field.div_mul_cancel (by grind)
  have ap : 0 < a := by
    by_cases y : 0 < a
    · exact y
    have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
      (show a ≤ 0 by grind) (show 0 ≤ 1+e by grind)
    grind
  have ac : a ≤ c := by
    have := OrderedRing.mul_nonneg (Std.le_of_lt ap) p
    exact cancel_pos (1-e) _ _ (by grind) (by grind)
  have b : 0 < a+c := by grind
  have x : 2/(a+c)*(a+c) = 2 := Field.div_mul_cancel (by grind)
  have y : (c-a)/(a+c)*(a+c) = c-a := Field.div_mul_cancel (by grind)
  have t : c/a*a = c := Field.div_mul_cancel (by grind)
  have u : (1+e)/(1-e)*(1-e) = 1+e := Field.div_mul_cancel (by grind)
  change 0 < a ∧ a ≤ c ∧ 2/(a+c) = 1-e^2 ∧ (c-a)/(a+c) = e ∧
    c/a = (1+e)/(1-e)
  have z : (1-e^2)*(a+c) = 2 := by grind
  have q : e*(a+c) = c-a := by grind
  have inv : 1/(a+c)*(a+c) = 1 := Field.div_mul_cancel (by grind)
  grind

theorem undamped (e : K) (p : 0 ≤ e) (s : e < 1) :
    1 - 1/(1+e) = e/(1+e) ∧ 1 - 1/(1-e) = -(e/(1-e)) ∧
      0 ≤ e/(1+e) ∧ e/(1+e) ≤ e/(1-e) ∧ (e/(1-e) < 1 ↔ 2*e < 1) := by
  have a : 1/(1+e)*(1+e) = 1 := Field.div_mul_cancel (by grind)
  have c : 1/(1-e)*(1-e) = 1 := Field.div_mul_cancel (by grind)
  have l : e/(1+e)*(1+e) = e := Field.div_mul_cancel (by grind)
  have h : e/(1-e)*(1-e) = e := Field.div_mul_cancel (by grind)
  have t : 0 ≤ e/(1+e) := cancel_pos (1+e) _ _ (by grind) (by grind)
  have g := OrderedRing.mul_nonneg t p
  refine ⟨by grind,by grind,t,cancel_pos (1-e) _ _ (by grind) (by grind),?_,?_⟩
  · intro v
    have := OrderedRing.mul_lt_mul_of_pos_right v (show 0 < 1-e by grind)
    grind
  · intro v
    by_cases u : e/(1-e) < 1
    · exact u
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1 ≤ e/(1-e) by grind) (show 0 ≤ 1-e by grind)
    grind

theorem boundary (x h : K) (root : h^2 = 2) :
    let B := h
    let S := h/2
    S*B = 1 ∧ 2*(S*x)^2 = x^2 ∧ B^2 = 2 ∧
      x + B*(0-B*x) = -x ∧ (x+B*(0-B*x))^2 = x^2 := by
  dsimp only
  grind

/-!
## Contraction without choosing an eigenbasis

The action is T = I - wH, with H the Gram operator. Bounds on the
original quadratic form give two inequalities for the damped form.
Use them at Tv + tv and Tv - tv. Polarization then controls the
coordinate error directly, even when the distortion equals zero.
-/

theorem step_pos (e : K) (p : 0 ≤ e) (s : e < 1) :
    0 < 1-e^2 := by
  have := OrderedRing.mul_pos (show 0 < 1-e by grind) (show 0 < 1+e by grind)
  grind

theorem damped (B : Mat K n d) (e : K) (p : 0 ≤ e) (s : e < 1)
    (emb : Bounds B e) (x : Vec K d) :
    (1-e)*sq x ≤ (1-e^2)*sq (mv B x) ∧
    (1-e^2)*sq (mv B x) ≤ (1+e)*sq x := by
  have lo := OrderedRing.mul_le_mul_of_nonneg_left (emb x).2
    (show 0 ≤ 1-e by grind)
  have hi := OrderedRing.mul_le_mul_of_nonneg_left (emb x).1
    (show 0 ≤ 1+e by grind)
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem pairing (B : Mat K n d) (x : Vec K d) (w : K) :
    let u := action B w x
    sq u = dot u x - w*dot (mv B u) (mv B x) := by
  let u := action B w x
  change dot u (mix 1 (-w) x (gram B x)) = dot u x - w*dot (mv B u) (mv B x)
  rw [dot_mix,form]
  grind

theorem contracts (B : Mat K n d) (e : K) (p : 0 ≤ e) (s : e < 1)
    (emb : Bounds B e) (x : Vec K d) :
    sq (action B (1-e^2) x) ≤ e^2*sq x := by
  let u := action B (1-e^2) x
  have q : sq u = dot u x - (1-e^2)*dot (mv B u) (mv B x) :=
    pairing B x (1-e^2)
  change sq u ≤ e^2*sq x
  apply polar _ _ _ p
  intro t
  have a := (damped B e p s emb (mix 1 t u x)).1
  have b := (damped B e p s emb (mix 1 (-t) u x)).2
  rw [metric,mv_mix,metric] at a b
  have k : 4*t*sq u = 4*t*(dot u x - (1-e^2)*dot (mv B u) (mv B x)) := by rw [q]
  grind

/-!
## The weighted estimate

Write H for the Gram operator and P for 2H - I - wH².
Let slack(x) denote the quadratic reading of P at x. The previous
argument shows this reading is nonnegative. The identity

2HP = P + wHPH + P²

expresses the weighted reading as three manifestly nonnegative terms.
This proves contraction of predictions without computing a singular
value, a square root, or a spectral decomposition.
-/

def slack (B : Mat K n d) (w : K) (x : Vec K d) :=
  2*sq (mv B x) - sq x - w*sq (gram B x)

def remainder (B : Mat K n d) (w : K) (x : Vec K d) :=
  sub (mix 2 (-w) (gram B x) (gram B (gram B x))) x

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem initial_identity (B : Mat K n d) (w : K) (x : Vec K d) :
    (1-w)*sq x - sq (action B w x) = w*slack B w x := by
  unfold action slack
  rw [metric,form]
  change (1-w)*sq x - (sq x + 2*(-w)*sq (mv B x) + (-w)^2*sq (gram B x)) = _
  grind

theorem positive_slack (B : Mat K n d) (e : K) (p : 0 ≤ e)
    (s : e < 1) (emb : Bounds B e) (x : Vec K d) :
    0 ≤ slack B (1-e^2) x := by
  have t := contracts B e p s emb x
  have h := initial_identity B (1-e^2) x
  apply cancel_pos (1-e^2) _ _ (step_pos e p s)
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem square_identity (B : Mat K n d) (w : K) (x : Vec K d) :
    2*(2*sq (gram B x) - sq (mv B x) - w*sq (mv B (gram B x))) =
      slack B w x + w*slack B w (gram B x) + sq (remainder B w x) := by
  let v := gram B x
  let z := gram B v
  have f : dot x v = sq (mv B x) := form B x x
  have g : dot v z = sq (mv B v) := form B v v
  have h : dot x z = sq v := by
    change dot x (gram B v) = dot v (gram B x)
    rw [form,form,dot_swap]
  change 2*(2*sq v - sq (mv B x) - w*sq (mv B v)) =
    (2*sq (mv B x) - sq x - w*sq v) + w*(2*sq (mv B v) - sq v - w*sq z) +
    sq (sub (mix 2 (-w) v z) x)
  rw [expand,Leverage.combination,dot_swap (mix 2 (-w) v z) x,
    dot_mix,f,g,h]
  grind

theorem fitted (B : Mat K n d) (e : K) (p : 0 ≤ e)
    (s : e < 1) (emb : Bounds B e) (x : Vec K d) :
    sq (mv B (action B (1-e^2) x)) ≤ e^2*sq (mv B x) := by
  let w := 1-e^2
  have pos : 0 ≤ w := Std.le_of_lt (step_pos e p s)
  have h := positive_slack B e p s emb
  have a := h x
  have b := OrderedRing.mul_nonneg pos (h (gram B x))
  have c := sq_nonneg (remainder B w x)
  have d := square_identity B w x
  have k : 0 ≤ 2*sq (gram B x) - sq (mv B x) - w*sq (mv B (gram B x)) := by
    grind
  have t := OrderedRing.mul_nonneg pos k
  have u : dot (mv B x) (mv B (gram B x)) = sq (gram B x) := by
    rw [dot_swap,← form]
    rfl
  unfold action
  rw [mv_mix,metric,u]
  grind

theorem one_step (B : Mat K n d) (e : K) (p : 0 ≤ e)
    (s : e < 1) (emb : Bounds B e) (b : Vec K n) (u y : Vec K d)
    (opt : Minimizes B b u) :
    let z := correction B b (1-e^2) y
    sq (sub z u) ≤ e^2*sq (sub y u) ∧
    loss B b z - loss B b u ≤ e^2 * (loss B b y - loss B b u) := by
  have h := optimal_normal _ _ _ opt
  let z := correction B b (1-e^2) y
  have t : sub z u = action B (1-e^2) (sub y u) := iterate_error B b y u _ h
  constructor
  · change sq (sub z u) ≤ _
    rw [t]
    exact contracts B e p s emb _
  · change loss B b z - loss B b u ≤ _
    rw [excess _ _ _ z h,excess _ _ _ y h,← mv_sub,← mv_sub,t]
    have := fitted B e p s emb (sub y u)
    grind

/-!
## Accumulating the guarantee under the same event

Each recurrence below takes a universal deterministic one-step
inequality. No union bound appears in the iteration count.
-/

theorem geometric (x : Nat → K) (m E : K) (p : 0 ≤ m) (h : x 0 ≤ E)
    (step : ∀ k, m*x (k+1) ≤ x k) (k : Nat) : m^k*x k ≤ E := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.one_mul]; exact h
  | succ k ih =>
    have pow (k : Nat) : 0 ≤ m^k := by
      induction k with
      | zero => rw [Semiring.pow_zero]; grind
      | succ k ih =>
        rw [Semiring.pow_succ]
        exact OrderedRing.mul_nonneg ih p
    rw [Semiring.pow_succ,Semiring.mul_assoc]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left (step k) (pow k)) ih

theorem decay (x : Nat → K) (r : K) (p : 0 ≤ r)
    (step : ∀ k, x (k+1) ≤ r*x k) (k : Nat) :
    x k ≤ r^k * x 0 := by
  induction k with
  | zero =>
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact Std.le_refl _
  | succ k ih =>
    have := OrderedRing.mul_le_mul_of_nonneg_left ih p
    apply Std.le_trans (step k)
    rw [Semiring.pow_succ]
    grind

def sequence (B : Mat K n d) (b : Vec K n) (w : K) (y : Vec K d) :
    Nat → Vec K d
  | 0 => y
  | k+1 => correction B b w (sequence B b w y k)

theorem repeated (B : Mat K n d) (e : K) (p : 0 ≤ e)
    (s : e < 1) (emb : Bounds B e) (b : Vec K n) (u y : Vec K d)
    (opt : Minimizes B b u) (k : Nat) :
    let z := sequence B b (1-e^2) y k
    sq (sub z u) ≤ (e^2)^k*sq (sub y u) ∧
    loss B b z - loss B b u ≤ (e^2)^k*(loss B b y - loss B b u) := by
  let ys := sequence B b (1-e^2) y
  have a := OrderedRing.sq_nonneg (a := e)
  have one (j : Nat) := one_step B e p s emb b u (ys j) opt
  constructor
  · exact decay (fun j => sq (sub (ys j) u)) _ a (fun j => (one j).1) k
  · exact decay (fun j => loss B b (ys j)-loss B b u) _ a
      (fun j => (one j).2) k

theorem precision (k : Nat) :
    (1000000 ≤ 9^k ↔ 7 ≤ k) ∧ (1000000 ≤ 3^k ↔ 13 ≤ k) := by
  constructor
  · constructor
    · intro h
      by_cases v : 7 ≤ k
      · exact v
      have t := Nat.pow_le_pow_right (n := 9) (by decide) (show k ≤ 6 by omega)
      omega
    · intro h
      exact Nat.le_trans (by decide : 1000000 ≤ 9^7) (Nat.pow_le_pow_right (by decide) h)
  · constructor
    · intro h
      by_cases v : 13 ≤ k
      · exact v
      have t := Nat.pow_le_pow_right (n := 3) (by decide) (show k ≤ 12 by omega)
      omega
    · intro h
      exact Nat.le_trans (by decide : 1000000 ≤ 3^13) (Nat.pow_le_pow_right (by decide) h)

/-!
## The exact millionfold thresholds

The first result connects the cleared integer comparison to actual
ordered-field bounds. The second compares the square roots using
nonnegativity, without assuming that all field elements have roots.
This avoids rounding powers before comparing the two costs.
-/

theorem third (B : Mat K n d) (emb : Bounds B (1/3)) (b : Vec K n)
    (u y : Vec K d) (opt : Minimizes B b u) (k : Nat) :
    let z := sequence B b (8/9) y k
    9^k * (loss B b z - loss B b u) ≤ loss B b y - loss B b u ∧
    9^k * sq (sub (mv B z) (mv B u)) ≤ sq (sub (mv B y) (mv B u)) := by
  let ys := sequence B b (8/9) y
  let f := fun j => loss B b (ys j) - loss B b u
  have step (j : Nat) : 9*f (j+1) ≤ f j := by
    have t := (one_step B (1/3) (by grind) (by grind) emb b u (ys j) opt).2
    rw [show (1:K)-(1/3)^2 = 8/9 by grind] at t
    change f (j+1) ≤ (1/3)^2*f j at t
    grind
  have h : 9^k * (loss B b (ys k) - loss B b u) ≤ loss B b y - loss B b u :=
    geometric f 9 (f 0) (by grind) (Std.le_refl _) step k
  refine ⟨h,?_⟩
  have normal := optimal_normal B b u opt
  rw [excess _ _ _ (ys k) normal,excess _ _ _ y normal] at h
  change 9^k * sq (sub (mv B (ys k)) (mv B u)) ≤ _
  grind

theorem fitted_norm (k : Nat) (x y : K) (q : 0 ≤ y)
    (a : 9^k*x^2 ≤ y^2) : 3^k*x ≤ y := by
  have t : ((3:K)^k)^2 = 9^k := by
    clear a
    induction k with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ (3:K) k,Semiring.pow_succ (9:K) k]
      grind
  have z : (3^k*x)^2 = 9^k*x^2 := by
    rw [← t]
    grind
  have abs_le (r s : K) (p : 0 ≤ s) (t : r^2 ≤ s^2) : r ≤ s := by
    by_cases h : r ≤ s
    · exact h
    have := OrderedRing.mul_pos (show 0 < r-s by grind)
      (show 0 < r+s by grind)
    grind
  exact abs_le _ _ q (by rw [z]; exact a)

theorem million (B : Mat K n d) (emb : Bounds B (1/3)) (b : Vec K n)
    (u y : Vec K d) (opt : Minimizes B b u) (k : Nat) :
    let z := sequence B b (8/9) y k
    (7 ≤ k → 1000000 * (loss B b z - loss B b u) ≤ loss B b y - loss B b u) ∧
    (13 ≤ k → ∀ x t : K, 0 ≤ x → 0 ≤ t →
      x^2 = sq (sub (mv B z) (mv B u)) →
      t^2 = sq (sub (mv B y) (mv B u)) →
      1000000*x ≤ t) := by
  let z := sequence B b (8/9) y k
  obtain ⟨a,c⟩ := third B emb b u y opt k
  constructor
  · intro h
    have l := OrderedRing.mul_le_mul_of_nonneg_right
      (show (1000000:K) ≤ 9^k by
        have q := (precision k).1.mpr h
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le q
        have j := congrArg (fun v : Nat => (v:K)) ht
        simp only [Semiring.natCast_pow,Semiring.natCast_add] at j
        have := OrderedRing.natCast_nonneg (R := K) (a := t)
        grind)
      (show 0 ≤ loss B b z - loss B b u by have := opt z; grind)
    exact Std.le_trans l a
  · intro h x t p q g f
    have l := OrderedRing.mul_le_mul_of_nonneg_right
      (show (1000000:K) ≤ 3^k by
        have j := (precision k).2.mpr h
        obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le j
        have a := congrArg (fun j : Nat => (j:K)) hv
        simp only [Semiring.natCast_pow,Semiring.natCast_add] at a
        have := OrderedRing.natCast_nonneg (R := K) (a := v)
        grind) p
    apply Std.le_trans l
    exact fitted_norm k x t q (by rw [g,f]; exact c)

/-- Saturation at the lower endpoint. The positive scalar B takes
the role of the transformed one-column design. The condition
(1+e) B² = 1 fixes the endpoint without choosing a square root. -/
theorem extremal_scalar (e B x : K) (endpt : (1+e)*B^2 = 1) :
    let step := x + (1-e^2)*B*(0-B*x)
    step = e*x ∧ (B*step)^2 = e^2*(B*x)^2 := by
  have t : (1-e^2)*B^2 = 1-e := by grind
  dsimp only
  grind

theorem tight_third (B : K) (endpt : 4*B^2 = 3) (x : Nat → K)
    (step : ∀ j, x (j+1) = x j + (8/9)*B*(0-B*x j)) (k : Nat) :
    3^k*x k = x 0 ∧ 9^k*(B*x k)^2 = (B*x 0)^2 := by
  have h (j : Nat) : 3*x (j+1) = x j := by
    have u := (extremal_scalar (1/3) B (x j) (by grind)).1
    rw [show (1:K)-(1/3)^2 = 8/9 by grind,← step] at u
    grind
  induction k with
  | zero =>
    rw [Semiring.pow_zero,Semiring.pow_zero]
    grind
  | succ k ih =>
    have a := h k
    have t : 9*(B*x (k+1))^2 = (B*x k)^2 := by rw [← a]; grind
    rw [Semiring.pow_succ,Semiring.pow_succ,
      Semiring.mul_assoc,Semiring.mul_assoc,a,t]
    exact ih

/-!
## One fixed sketch for every right-hand side

The QR hypotheses and embedding event concern only the design. The
same hypotheses give all deterministic iteration bounds below, even
when a response is selected after seeing the factors.
-/

theorem common (A : Mat K n d) (S : Mat K m n)
    (Q : Mat K m d) (R V : Mat K d d) (inv : Inverse R V)
    (fac : Factor (compose S A) Q R) (orth : Orthonormal Q)
    (e : K) (p : 0 ≤ e) (s : e < 1) (emb : Leverage.Embeds S A e) :
    ∀ (b : Vec K n) (x : Vec K d), Minimizes A b x →
    ∀ (y : Vec K d) (k : Nat),
    let z := sequence (compose A V) b (1-e^2) y k
    loss A b (mv V z) - loss A b x ≤
      (e^2)^k * (loss A b (mv V y) - loss A b x) := by
  intro b x hx y k
  let B := compose A V
  have h : Bounds B e := design A S Q R V inv fac orth e emb
  have opt := (coordinates A R V inv b x).2.2.mpr hx
  have u := (repeated B e p s h b (mv R x) y opt k).2
  have same (z : Vec K d) : loss A b (mv V z) = loss B b z := by
    unfold B loss
    rw [compose_apply]
  dsimp only
  rw [same,same,← (coordinates A R V inv b x).2.1]
  exact u

/-!
## A range isometry that gives an arbitrarily biased start

Take the original column (1,0), response (0,1) and sketch row (1,t).
Every model vector keeps its norm. The same statement does not hold
on the span of the model and response.
-/

def column (K : Type) [Field K] : Mat K 2 1 :=
  fun i _ => if i.val = 0 then 1 else 0

def answer (K : Type) [Field K] : Vec K 2 :=
  fun i => if i.val = 0 then 0 else 1

def sketch (t : K) : Mat K 1 2 :=
  fun _ i => if i.val = 0 then 1 else t

def ident (K : Type) [Field K] : Mat K 1 1 := fun _ _ => 1

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem identity_action (x : Vec K 1) : mv (ident K) x = x := by
  funext i
  have t : i = 0 := by omega
  subst i
  change 1*x 0+0 = x 0
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem identity_orthogonal (K : Type) [Field K] :
    Orthonormal (ident K) := by
  intro x
  change mv (ident K) (mv (ident K) x) = x
  rw [identity_action,identity_action]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem sketch_values (t : K) (x : Vec K 1) :
    mv (sketch t) (mv (column K) x) = x ∧
    mv (sketch t) (answer K) = (fun _ => t) ∧
    loss (column K) (answer K) x = 1+(x 0)^2 := by
  constructor
  · funext i
    have h : i = 0 := by omega
    subst i
    change 1*(1*x 0+0) + (t*(0*x 0+0) + 0) = x 0
    grind
  constructor
  · funext i
    change 1*0 + (t*1 + 0) = t
    grind
  · let u := 1*x 0+0-0
    let v := 0*x 0+0-1
    change u*u + (v*v+0) = 1+(x 0)^2
    unfold u v
    grind

theorem no_response_control (t : K) :
    Leverage.Embeds (sketch t) (column K) 0 ∧
    Factor (compose (sketch t) (column K)) (ident K) (ident K) ∧
    Minimizes (column K) (answer K) (fun _ => 0) ∧
    let start := mv (tr (ident K)) (mv (sketch t) (answer K))
    loss (column K) (answer K) start = 1+t^2 ∧
    correction (ident K) (mv (sketch t) (answer K)) 1 start = start ∧
    correction (column K) (answer K) 1 start = fun _ => 0 := by
  constructor
  · intro x
    rw [(sketch_values t x).1]
    have e : sq (mv (column K) x) = sq x := by
      let u := 1*x 0+0
      let v := 0*x 0+0
      change u*u+(v*v+0) = x 0*x 0 + 0
      unfold u v
      grind
    rw [e]
    grind
  constructor
  · intro x
    rw [compose_apply,(sketch_values t x).1,identity_action,identity_action]
  constructor
  · intro x
    rw [(sketch_values t _).2.2,(sketch_values t x).2.2]
    have := OrderedRing.sq_nonneg (a := x 0)
    grind
  dsimp only
  rw [sampled_step _ (identity_orthogonal _)]
  have start : mv (tr (ident K)) (mv (sketch t) (answer K)) = fun _ => t := by
    change mv (ident K) _ = _
    rw [identity_action]
    exact (sketch_values t (fun _ => 0)).2.1
  rw [start,(sketch_values t _).2.2]
  refine ⟨rfl,rfl,?_⟩
  funext i
  change 1*t + 1*(1*(0-(1*t+0))+(0*(1-(0*t+0))+0)) = 0
  grind

/-!
## Sharp examples at the two numerical cutoffs

A nonnegative square root is characterized by its equation. The
boundary error example is valid for every number of repetitions.
-/

theorem square_root_unique (x y : K) (p : 0 ≤ x) (q : 0 ≤ y)
    (h : x^2 = y^2) : x = y := by
  by_cases l : x < y
  · have := OrderedRing.mul_pos (show 0 < y-x by grind) (show 0 < y+x by grind)
    grind
  by_cases r : y < x
  · have := OrderedRing.mul_pos (show 0 < x-y by grind) (show 0 < x+y by grind)
    grind
  grind

theorem two_designs (x y t : K) (p : 0 ≤ x) (q : 0 ≤ y) (r : 0 ≤ t)
    (u : x^2 = (1+3/5)/(1-3/5)) (v : y^2 = (1+1/3)/(1-1/3))
    (root : t^2 = 2) : x = 2 ∧ y = t ∧ y < x := by
  obtain ⟨a,b⟩ := ratios K
  have f := square_root_unique x 2 p (by grind) (by grind)
  have g := square_root_unique y t q r (by grind)
  by_cases h : y < x
  · exact ⟨f,g,h⟩
  have := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y+x by grind)
  grind

theorem undamped_interval (e : K) (p : 0 ≤ e) (s : e < 1)
    (v : K) (a : 1/(1+e) ≤ v) (c : v ≤ 1/(1-e)) :
    (1-v)^2 ≤ (e/(1-e))^2 ∧ (1-1/(1-e))^2 = (e/(1-e))^2 := by
  obtain ⟨l,j,_,k,_⟩ := undamped e p s
  have t := endpoints _ _ 1 (e/(1-e)) (by grind) (by grind) (by grind) v a c
  rw [Semiring.one_mul] at t
  exact ⟨t.2.2,by rw [j]; grind⟩

theorem oscillates (h : K) (root : h^2 = 2) (x : Nat → K)
    (run : ∀ k, x (k+1) = x k + h*(0-h*x k)) (k : Nat) :
    x (k+1) = -x k ∧ x k = (-1)^k*x 0 ∧ (x k)^2 = (x 0)^2 := by
  have step (j : Nat) : x (j+1) = -x j := by
    rw [run]
    grind
  refine ⟨step k,?_⟩
  induction k with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih =>
    rw [step,Semiring.pow_succ]
    grind

end C26.Refine
