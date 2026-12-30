import C26Lab.Range

set_option warningAsError true

namespace C26.Columns

open Std Lean.Grind C26.Fit
open C26.Transfer (compose compose_apply)
open C26.Projection (energy project by_action product_assoc identityMatrix identity_action)
open C26.Sensitivity (axis axis_image read_axis)
open C26.Range (transpose difference action pair pair0 pair1 square diag diag_action)

variable {K : Type} [Field K] {n d r k m : Nat}

/-!
# Chapter 39. The least positive completion

The inverse supplied to the algorithm need only be symmetric and
satisfy G H G = G. No rank test, singular value decomposition or
matrix square root is needed to prove minimality.
-/

def form (A : Mat K d d) (x : Vec K d) := dot x (mv A x)

def Positive [LE K] (A : Mat K d d) :=
  tr A = A ∧ ∀ x, 0 ≤ form A x

def Below [LE K] (A B : Mat K d d) := Positive (difference B A)

def middle (A : Mat K d d) (Ω : Mat K d r) :=
  compose (tr Ω) (compose A Ω)

def Valid (G H : Mat K r r) :=
  tr H = H ∧ compose G (compose H G) = G

def answer (Y : Mat K d r) (H : Mat K r r) :=
  compose Y (compose H (tr Y))

theorem symmetric_action (A : Mat K d d) (h : tr A = A) (x y : Vec K d) :
    dot x (mv A y) = dot y (mv A x) := by
  rw [dot_swap,dot_adj,h]

theorem form_sub (A B : Mat K d d) (x : Vec K d) :
    form (difference A B) x = form A x - form B x := by
  rw [form,action,dot_sub]
  rfl

theorem form_mix (A : Mat K d d) (h : tr A = A) (x y : Vec K d) (a b : K) :
    form A (mix a b x y) =
      a^2*form A x + 2*a*b*dot y (mv A x) + b^2*form A y := by
  unfold form
  rw [mv_mix,dot_mix,dot_swap,dot_mix,dot_swap (mix _ _ _ _),dot_mix,
    dot_swap (mv A x),dot_swap (mv A y),dot_swap (mv A x),dot_swap (mv A y),
    symmetric_action _ h x y]
  grind

theorem answer_symm (Y : Mat K d r) (H : Mat K r r) (h : tr H = H) :
    tr (answer Y H) = answer Y H := by
  rw [answer,transpose,transpose,h,product_assoc]
  rfl

theorem form_answer (A : Mat K d d) (Ω : Mat K d r) (H : Mat K r r)
    (x : Vec K d) :
    mv (answer (compose A Ω) H) x =
      mv A (mv Ω (mv H (mv (tr (compose A Ω)) x))) := by
  rw [answer,compose_apply,compose_apply,compose_apply]

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem null (A : Mat K d d) (p : Positive A) (x : Vec K d)
    (z : form A x = 0) : mv A x = fun _ => 0 := by
  funext i
  let y : Vec K d := axis i
  let a := dot y (mv A x)
  have q := p.2 (mix (form A y+1) (-a) x y)
  rw [form_mix _ p.1,z] at q
  have b : 0 < form A y+2 := by have := p.2 y; grind
  have e : a^2 = 0 := by
    by_cases w : a^2 = 0
    · exact w
    have nn := square a
    have m := OrderedRing.mul_pos (show 0 < a^2 by grind) b
    change 0 ≤ _ + 2*(form A y+1)*(-a)*a + _ at q
    grind
  have w := Fit.square_zero a (by grind)
  exact (read_axis i _).symm.trans w

theorem zero_diagonal (A : Mat K d d) (p : Positive A) (i : Fin d)
    (z : A i i = 0) : A i = fun _ => 0 := by
  have e : mv A (axis i) = A i := by
    calc
      _ = mv (tr A) (axis i) := by rw [p.1]
      _ = A i := axis_image A i
  rw [← e]
  apply null _ p
  rw [form,e,read_axis,z]

theorem ordered (A B : Mat K d d) (p : tr A = A) (q : tr B = B) :
    Below A B ↔ ∀ x, form A x ≤ form B x := by
  constructor
  · intro h x
    have e := h.2 x
    rw [form_sub] at e
    grind
  · intro h
    refine ⟨?_,fun x => ?_⟩
    · change difference (tr B) (tr A) = _
      rw [p,q]
    rw [form_sub]
    have := h x
    grind

theorem unique_minimum (A B : Mat K d d) (p : Below A B) (q : Below B A) :
    A = B := by
  apply by_action
  intro x
  have a := p.2 x
  have b := q.2 x
  rw [form_sub] at a b
  have e := null _ p x (by rw [form_sub]; grind)
  rw [action] at e
  funext i
  have w := congrFun e i
  unfold sub at w
  grind

theorem same_kernel (A : Mat K d d) (Ω : Mat K d r) (p : Positive A) (z : Vec K r) :
    mv (middle A Ω) z = (fun _ => 0) ↔ mv (compose A Ω) z = (fun _ => 0) := by
  rw [middle,compose_apply]
  constructor
  · intro h
    rw [compose_apply] at h ⊢
    apply null _ p
    rw [form,dot_adj,h,dot_zero]
  · intro h
    rw [h]
    funext i
    exact dot_zero _

theorem agreement (A : Mat K d d) (Ω : Mat K d r) (H : Mat K r r)
    (p : Positive A) (v : Valid (middle A Ω) H) :
    compose (answer (compose A Ω) H) Ω = compose A Ω := by
  let G := middle A Ω
  have h : compose (tr (compose A Ω)) Ω = G := by
    rw [transpose,p.1]
    exact (product_assoc _ _ _).symm
  apply by_action
  intro z
  have e : mv G (mv H (mv G z)) = mv G z := by
    rw [← compose_apply H,← compose_apply,show compose G (compose H G) = G from v.2]
  have w := (same_kernel A Ω p (sub (mv H (mv G z)) z)).mp
    (by rw [mv_sub,e]; funext i; unfold sub; grind)
  rw [mv_sub] at w
  rw [answer,compose_apply,compose_apply,compose_apply H,← compose_apply (tr _),h]
  funext i
  have b := congrFun w i
  unfold sub at b
  grind

theorem minimum (A : Mat K d d) (Ω : Mat K d r) (H : Mat K r r)
    (p : Positive A) (v : Valid (middle A Ω) H) :
    let N := answer (compose A Ω) H
    Positive N ∧ compose N Ω = compose A Ω ∧
      ∀ M, Positive M → compose M Ω = compose A Ω → Below N M := by
  dsimp only
  let Y := compose A Ω
  let N := answer Y H
  have eq : compose N Ω = Y := agreement _ _ _ p v
  have symm : tr N = N := answer_symm _ _ v.1
  have lift (x : Vec K d) :
      ∃ u, mv N x = mv Y u := ⟨mv H (mv (tr Y) x),by
    rw [show N = compose Y (compose H (tr Y)) from rfl,compose_apply,compose_apply H]⟩
  have same (u : Vec K r) : mv N (mv Ω u) = mv Y u := by
    rw [← compose_apply,eq]
  refine ⟨⟨symm,?_⟩,eq,?_⟩
  · intro x
    obtain ⟨u,e⟩ := lift x
    have h := p.2 (mv Ω u)
    change 0 ≤ form N x
    rw [form,← compose_apply,show compose A Ω = Y from rfl,← e,
        symmetric_action _ symm,same,← e] at h
    exact h
  · intro M pm ym
    apply (ordered _ _ symm pm.1).mpr
    intro x
    obtain ⟨u,e⟩ := lift x
    have h := pm.2 (sub x (mv Ω u))
    have m : mv M (mv Ω u) = mv N x := by
      rw [← compose_apply,ym,e]
    have t : dot (mv Ω u) (mv N x) = form N x := by
      rw [symmetric_action _ symm,same,← e]
      rfl
    rw [form,mv_sub,dot_sub,dot_swap,dot_sub,dot_swap (sub _ _),dot_sub,
        dot_swap (mv M x),dot_swap (mv M x),dot_swap (mv M _),dot_swap (mv M _),
        symmetric_action M pm.1 (mv Ω u) x,m,t] at h
    unfold form at *
    grind

end Ordered

def gram (W : Mat K n d) := compose (tr W) W

theorem gram_form (W : Mat K n d) (x : Vec K d) : form (gram W) x = sq (mv W x) := by
  rw [form,gram,compose_apply,← dot_adj]
  rfl

theorem gram_middle (W : Mat K n d) (Ω : Mat K d r) :
    middle (gram W) Ω = gram (compose W Ω) := by
  unfold middle gram
  rw [transpose,← product_assoc,← product_assoc]

theorem compressed (W : Mat K n d) (Ω : Mat K d r) (R : Mat K r k) :
    compose (compose (gram W) Ω) R = compose (gram W) (compose Ω R) ∧
    middle (gram W) (compose Ω R) = middle (middle (gram W) Ω) R := by
  rw [gram_middle,gram_middle,gram_middle,product_assoc,product_assoc]
  exact ⟨rfl,rfl⟩

theorem factor (Y : Mat K d r) (H : Mat K r r) (L : Mat K r k)
    (h : H = compose L (tr L)) :
    answer Y H = compose (compose Y L) (tr (compose Y L)) := by
  rw [h,answer,transpose,← product_assoc,product_assoc Y]

theorem gram_eigenpair (C : Mat K d k) (x : Vec K d) (y : Vec K k) (s : K)
    (l : mv C y = fun i => s*x i) (r : mv (tr C) x = fun i => s*y i) :
    mv (compose C (tr C)) x = fun i => s^2*x i := by
  rw [compose_apply,r]
  funext i
  have q := congrFun l i
  change dot (C i) y = s*x i at q
  change total _ (fun j => C i j * (s*y j)) = _
  rw [show (fun j => C i j * (s*y j)) = (fun j => s*(C i j*y j)) by funext j; grind,
    total_scale]
  change s*dot (C i) y = _
  rw [q]
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem gram_positive (W : Mat K n d) : Positive (gram W) := by
  refine ⟨by rw [gram,transpose];rfl,fun x => ?_⟩
  rw [gram_form]
  exact sq_nonneg _

theorem id_positive (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (n : Nat) : Positive (identityMatrix K n) := by
  refine ⟨?_,fun x => ?_⟩
  · funext i j
    simp only [tr,identityMatrix,axis,eq_comm]
  · rw [form,identity_action]
    exact sq_nonneg _

theorem projector (B : Mat K n r) (H : Mat K r r) (v : Valid (gram B) H) :
    let P := answer B H
    tr P = P ∧ compose P B = B ∧ compose P P = P ∧
    (∀ x, (∃ u, mv B u = x) ↔ mv P x = x) := by
  have u : compose (identityMatrix K n) B = B := by
    apply by_action
    intro x
    rw [compose_apply,identity_action]
  have w := agreement (identityMatrix K n) B H (id_positive K n) (by rw [middle,u]; exact v)
  rw [u] at w
  dsimp only
  refine ⟨answer_symm _ _ v.1,w,?_,?_⟩
  · rw [show compose (answer B H) (answer B H) =
        compose (answer B H) (compose B (compose H (tr B))) from rfl,product_assoc,w]
    rfl
  intro x
  constructor
  · rintro ⟨u,rfl⟩
    rw [← compose_apply,w]
  · intro e
    exact ⟨mv (compose H (tr B)) x,by rw [← compose_apply]; exact e⟩

theorem reduced (A : Mat K d d) (Ω : Mat K d r) (H : Mat K r r)
    (R : Mat K r k) (J : Mat K k k) (p : Positive A)
    (v : Valid (middle A Ω) H) (w : Valid (middle A (compose Ω R)) J) :
    Below (answer (compose A (compose Ω R)) J) (answer (compose A Ω) H) := by
  obtain ⟨q,e,_⟩ := minimum _ _ _ p v
  apply (minimum _ _ _ p w).2.2 _ q
  rw [product_assoc,e,product_assoc]

theorem redundant (A : Mat K d d) (Ω : Mat K d r) (H : Mat K r r)
    (R : Mat K r k) (D : Mat K k r) (J : Mat K k k) (p : Positive A)
    (v : Valid (middle A Ω) H) (w : Valid (middle A (compose Ω R)) J)
    (back : compose (compose Ω R) D = Ω) :
    answer (compose A (compose Ω R)) J = answer (compose A Ω) H := by
  apply unique_minimum _ _ (reduced _ _ _ _ _ p v w)
  have e := reduced A (compose Ω R) J D H p w (by rw [back];exact v)
  rw [back] at e
  exact e

end Ordered

/-!
## Plane examples

The completion criterion ranges over field elements. In particular
the feasibility test includes all intermediate diagonal values.
-/

def plane (a b c : K) : Mat K 2 2 :=
  fun i => if i = 0 then pair a b else pair b c

omit [Field K] in
theorem plane_symm (a b c : K) : tr (plane a b c) = plane a b c := by
  funext i j
  rcases (show i = 0 ∨ i = 1 from by omega) with e | e <;>
    rcases (show j = 0 ∨ j = 1 from by omega) with h | h <;> rw [e,h] <;> rfl

theorem plane_action (a b c : K) (x : Vec K 2) :
    mv (plane a b c) x 0 = a*x 0 + b*x 1 ∧
    mv (plane a b c) x 1 = b*x 0 + c*x 1 := by
  change dot (pair a b) x = _ ∧ dot (pair b c) x = _
  rw [Ridge.two,Ridge.two,pair0,pair1,pair0,pair1]
  exact ⟨rfl,rfl⟩

theorem plane_form (a b c : K) (x : Vec K 2) :
    form (plane a b c) x = a*(x 0)^2+2*b*x 0*x 1+c*(x 1)^2 := by
  rw [form,Ridge.two,(plane_action _ _ _ _).1,(plane_action _ _ _ _).2]
  grind

theorem plane_square (a b c : K) (x : Vec K 2) :
    a*form (plane a b c) x = (a*x 0+b*x 1)^2+(a*c-b^2)*(x 1)^2 := by
  rw [plane_form]
  grind

theorem symmetrize (x : Vec K 2) :
    let A := plane (1:K) 1 1
    let B := compose (diag (1:K) 0) A
    form A x = (x 0+x 1)^2 ∧
    form (Projection.plus B (tr B)) x = 2*(x 0)^2+2*x 0*x 1 := by
  dsimp only
  constructor
  · rw [plane_form]
    grind
  rw [form,Projection.action_plus,dot_mix,← dot_adj,dot_swap (mv _ _),compose_apply,
    Ridge.two,(diag_action _ _ _).1,(diag_action _ _ _).2,(plane_action _ _ _ _).1]
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem negative (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let A := plane (1:K) 1 1
    let B := compose (diag (1:K) 0) A
    let x := pair (1:K) (-2)
    Positive A ∧ form A x = 1 ∧ form (Projection.plus B (tr B)) x = -2 ∧
      ¬ Positive (Projection.plus B (tr B)) := by
  dsimp only
  obtain ⟨a,b⟩ := symmetrize (pair (1:K) (-2))
  rw [pair0,pair1] at a b
  refine ⟨⟨plane_symm _ _ _,?_⟩,by grind,by grind,?_⟩
  · intro x
    rw [(symmetrize _).1]
    exact square _
  · intro h
    have := h.2 (pair 1 (-2))
    grind

theorem completion (a b c : K) (p : 0 < a) :
    Positive (plane a b c) ↔ b^2 ≤ a*c := by
  constructor
  · intro h
    have z := OrderedRing.mul_nonneg (Std.le_of_lt p) (h.2 (pair (-b/a) 1))
    rw [plane_square,pair0,pair1,CommSemiring.mul_comm a (-b/a),Field.div_mul_cancel (by grind)] at z
    grind
  · intro h
    refine ⟨plane_symm _ _ _,fun x => ?_⟩
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
    rw [plane_square,Semiring.mul_zero]
    have s := square (a*x 0+b*x 1)
    have q := OrderedRing.mul_nonneg (show 0 ≤ a*c-b^2 by grind) (square (x 1))
    grind

theorem ray (c : K) :
    (Positive (plane 4 6 c) ↔ 9 ≤ c) ∧
    (Positive (plane 4 6 c) ∧ 4+c ≤ 17 ↔ 9 ≤ c ∧ c ≤ 13) := by
  rw [completion _ _ _ (by grind)]
  grind

theorem no_upper (b : K) : ∃ c, Positive (plane 4 6 c) ∧ b < c := by
  by_cases h : b < 9
  · exact ⟨9,(ray _).1.mpr (by grind),h⟩
  exact ⟨b+1,(ray _).1.mpr (by grind),by grind⟩

theorem zero_pivot (b c : K) :
    Positive (plane 0 b c) ↔ b = 0 ∧ 0 ≤ c := by
  constructor
  · intro h
    have w : b = 0 := congrFun (zero_diagonal _ h 0 rfl) 1
    have q := h.2 (pair 0 1)
    rw [plane_form,pair0,pair1] at q
    grind
  · rintro ⟨rfl,p⟩
    refine ⟨plane_symm _ _ _,fun x => ?_⟩
    rw [plane_form]
    have := OrderedRing.mul_nonneg p (square (x 1))
    grind

end Ordered

/-!
The first query and its repetition give explicit symmetric generalized
inverses of different sizes. The repeated block has no left inverse.
-/

def query (K : Type) [Field K] (m : Nat) : Mat K 2 m := fun i _ => pair 1 0 i

def data (K : Type) [Field K] (m : Nat) : Mat K 2 m := fun i _ => pair 4 6 i

theorem observations (c : K) (m : Nat) :
    compose (plane 4 6 c) (query K m) = data K m ∧
    middle (plane 4 6 c) (query K m) = fun _ _ => 4 := by
  have eq : compose (plane 4 6 c) (query K m) = data K m := by
    funext i j
    change dot (pair 1 0) (plane 4 6 c i) = pair 4 6 i
    rw [Ridge.two,pair0,pair1]
    rcases (show i = 0 ∨ i = 1 from by omega) with p|p
    · rw [p,show plane (4:K) 6 c 0 = pair 4 6 from rfl,pair0,pair1]
      grind
    · rw [p,show plane (4:K) 6 c 1 = pair 6 c from rfl,pair0,pair1,pair1]
      grind
  refine ⟨eq,?_⟩
  rw [middle,eq]
  funext i j
  change dot (pair 4 6) (pair 1 0) = 4
  rw [Ridge.two,pair0,pair1,pair0,pair1]
  grind

theorem duplicate (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let A := plane (4:K) 6 13
    let G := middle A (query K 2)
    let h : Mat K 1 1 := fun _ _ => 1/4
    let H : Mat K 2 2 := fun _ _ => 1/16
    Valid (middle A (query K 1)) h ∧ Valid G H ∧
    answer (compose A (query K 1)) h = plane 4 6 9 ∧
    answer (compose A (query K 2)) H = plane 4 6 9 ∧
    ¬ ∃ J, compose J G = identityMatrix K 2 := by
  dsimp only
  rw [(observations _ 1).2,(observations _ 2).2,(observations _ 1).1,(observations _ 2).1]
  have first : answer (data K 1) (fun _ _ => 1/4) = plane 4 6 9 := by
    funext i j
    simp only [answer,data,compose,tr,mv,Ridge.one]
    rcases (show i = 0 ∨ i = 1 from by omega) with p|p <;>
      rcases (show j = 0 ∨ j = 1 from by omega) with q|q <;>
        rw [p,q] <;> simp [pair,plane] <;> grind
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,first,?_,?_⟩
  · funext i j
    simp only [compose,tr,mv,Ridge.one]
    grind
  · funext i j
    simp only [compose,tr,mv,Ridge.two]
    grind
  · rw [← first]
    funext i j
    simp only [answer,data,compose,tr,mv,Ridge.two,Ridge.one]
    grind
  · rintro ⟨J,h⟩
    have a := congrFun (congrFun h 0) 0
    have b := congrFun (congrFun h 0) 1
    change dot (fun _ => 4) (J 0) = 1 at a
    change dot (fun _ => 4) (J 0) = 0 at b
    grind

/-!
# Chapter 40. An ordered truncation

For A = WᵀW the full answer is the Gram matrix of P W. A second
projector J with J P = J can retain any subspace. The deficit identity
therefore also holds for a rank chosen after seeing the sketch.
-/

def trace (A : Mat K n n) := total (List.finRange n) (fun i => A i i)

def Projector (P : Mat K n n) := tr P = P ∧ compose P P = P

theorem trace_gram (W : Mat K n d) : trace (gram W) = energy W := by
  rw [Projection.columns]
  unfold trace energy
  apply congrArg (total _)
  funext j
  rfl

theorem trace_sub (A B : Mat K n n) :
    trace (difference A B) = trace A - trace B := by
  unfold trace
  rw [← Projection.diff]
  rfl

theorem trace_product (A : Mat K n d) (B : Mat K d n) :
    trace (compose A B) = trace (compose B A) := by
  change total _ (fun i => total _ (fun j => B j i * A i j)) = _
  rw [exchange]
  apply congrArg (total _)
  funext j
  change _ = total _ (fun i => A i j * B j i)
  apply congrArg (total _)
  funext i
  grind

theorem projected_gram (W : Mat K n d) (P : Mat K n n) (h : Projector P) :
    gram (compose P W) = compose (tr W) (compose P W) := by
  rw [gram,transpose,h.1,← product_assoc,product_assoc P P,h.2]

theorem full_gram (W : Mat K n d) (Ω : Mat K d r) (H : Mat K r r)
    (h : Projector (answer (compose W Ω) H)) :
    answer (compose (gram W) Ω) H = gram (compose (answer (compose W Ω) H) W) := by
  rw [projected_gram _ _ h,gram,← product_assoc,answer,transpose,answer]
  simp only [product_assoc]
  rfl

theorem remainder_gram (W : Mat K n d) (P : Mat K n n) (h : Projector P) :
    difference (gram W) (gram (compose P W)) =
      gram (difference W (compose P W)) := by
  have td (A B : Mat K n d) : tr (difference A B) = difference (tr A) (tr B) := rfl
  apply by_action
  intro x
  have id (z : Vec K n) : mv P (mv P z) = mv P z := by rw [← compose_apply,h.2]
  rw [projected_gram _ _ h]
  simp only [gram,td,transpose,h.1,action,compose_apply,mv_sub,id]
  funext i
  unfold sub
  grind

theorem deficit (W : Mat K n d) (P : Mat K n n) (h : Projector P) :
    trace (gram W) - trace (gram (compose P W)) =
      energy (difference W (compose P W)) := by
  rw [← trace_sub,remainder_gram _ _ h,trace_gram]

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem truncation (W : Mat K n d) (Ω : Mat K d r) (H : Mat K r r)
    (v : Valid (middle (gram W) Ω) H) (J : Mat K n n) (h : Projector J)
    (inside : compose J (answer (compose W Ω) H) = J) :
    let A := gram W
    let N := answer (compose A Ω) H
    let R := gram (compose J W)
    Positive R ∧ Below R N ∧ Below N A ∧ Below R A ∧
    trace (difference A R) = energy (difference W (compose J W)) := by
  rw [gram_middle] at v
  obtain ⟨s,_,p,_⟩ := projector (compose W Ω) H v
  have a : Projector (answer (compose W Ω) H) := ⟨s,p⟩
  have step (U : Mat K n d) (P : Mat K n n) (q : Projector P) :
      Below (gram (compose P U)) (gram U) := by
    unfold Below
    rw [remainder_gram _ _ q]
    exact gram_positive _
  dsimp only
  rw [full_gram _ _ _ a]
  refine ⟨gram_positive _,?_,step _ _ a,step _ _ h,?_⟩
  · have eq := step (compose (answer (compose W Ω) H) W) J h
    rw [product_assoc J,inside] at eq
    exact eq
  · rw [trace_sub,deficit _ _ h]

end Ordered

/-!
## Spectral certificates

A list of singular values is certified by an orthonormal right
eigenbasis of the Gram matrix with the claimed squared eigenvalues.
The sum needs no choice of ordering.
-/

def Basis (U : Mat K d d) := Orthonormal U ∧ compose U (tr U) = identityMatrix K d

def Spectrum (A U : Mat K d d) (t : Vec K d) :=
  Basis U ∧ ∀ j i, mv A (tr U j) i = t j * tr U j i

def Singular [LE K] (A U : Mat K d d) (s : Vec K d) :=
  (∀ j, 0 ≤ s j) ∧ Spectrum (gram A) U (fun j => (s j)^2)

theorem column_sq (U : Mat K d d) (h : Orthonormal U) (j : Fin d) :
    sq (tr U j) = 1 := by
  rw [← show mv U (axis j) = tr U j from axis_image (tr U) j,
    sq,isometry _ h]
  exact Sensitivity.axis_sq K j

theorem eigen_form (A U : Mat K d d) (t : Vec K d)
    (e : Spectrum A U t) (j : Fin d) : form A (tr U j) = t j := by
  have h : mv A (tr U j) = fun i => t j * tr U j i := funext (e.2 j)
  rw [form,dot_swap,h,dot]
  simp only [Semiring.mul_assoc]
  rw [total_scale]
  change t j * sq (tr U j) = _
  rw [column_sq _ e.1.1,Semiring.mul_one]

theorem spectral_trace (A U : Mat K d d) (t : Vec K d) (e : Spectrum A U t) :
    trace A = total (List.finRange d) t := by
  have h : compose A (identityMatrix K d) = A := by
    apply by_action
    intro x
    rw [compose_apply,identity_action]
  calc
    _ = trace (compose (tr U) (compose A U)) := by
      rw [trace_product,← product_assoc,e.1.2,h]
    _ = _ := by
      unfold trace
      apply congrArg (total _)
      funext j
      change dot (tr (compose A U) j) (tr U j) = _
      rw [Projection.col_product,dot_swap]
      exact eigen_form _ _ _ e j

theorem gram_spectrum (A U : Mat K d d) (t : Vec K d)
    (s : tr A = A) (e : Spectrum A U t) :
    Spectrum (gram A) U (fun j => (t j)^2) := by
  refine ⟨e.1,?_⟩
  intro j i
  rw [gram,s,compose_apply,show mv A (tr U j) = fun i => t j * tr U j i from funext (e.2 j)]
  have h := e.2 j i
  change dot (A i) (tr U j) = _ at h
  change total _ (fun k => A i k * (t j * tr U j k)) = _
  rw [show (fun k => A i k * (t j * tr U j k)) =
      (fun k => t j*(A i k * tr U j k)) by funext k; grind,total_scale]
  change t j * dot (A i) (tr U j) = _
  rw [h]
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem trace_norm (A U : Mat K d d) (t : Vec K d) (p : Positive A)
    (e : Spectrum A U t) :
    Singular A U t ∧ total (List.finRange d) t = trace A := by
  refine ⟨⟨fun j => ?_,gram_spectrum _ _ _ p.1 e⟩,(spectral_trace _ _ _ e).symm⟩
  rw [← eigen_form A U t e j]
  exact p.2 _

theorem loss (W : Mat K n d) (J : Mat K n n) (h : Projector J)
    (U : Mat K d d) (t : Vec K d)
    (e : Spectrum (difference (gram W) (gram (compose J W))) U t) :
    Singular (difference (gram W) (gram (compose J W))) U t ∧
      total (List.finRange d) t = energy (difference W (compose J W)) := by
  have p : Positive (difference (gram W) (gram (compose J W))) := by
    rw [remainder_gram _ _ h]
    exact gram_positive _
  obtain ⟨s,a⟩ := trace_norm _ _ _ p e
  rw [trace_sub,deficit _ _ h] at a
  exact ⟨s,a⟩

theorem transfer {I : Type} (W : Mat K n d) (J : I → Mat K n n)
    (h : ∀ i, Projector (J i)) (U : I → Mat K d d) (t : I → Vec K d)
    (e : ∀ i, Spectrum (difference (gram W) (gram (compose (J i) W))) (U i) (t i))
    (expectation : (I → K) → K) (bound : K)
    (earlier : expectation (fun i => energy (difference W (compose (J i) W))) ≤ bound) :
    expectation (fun i => total (List.finRange d) (t i)) ≤ bound := by
  rw [show (fun i => total (List.finRange d) (t i)) =
      (fun i => energy (difference W (compose (J i) W))) from funext fun i =>
        (loss W (J i) (h i) (U i) (t i) (e i)).2]
  exact earlier

end Ordered

theorem diagonal (a b : K) :
    Spectrum (diag a b) (identityMatrix K 2) (pair a b) := by
  have e : tr (identityMatrix K 2) = identityMatrix K 2 := by
    funext i j
    simp only [tr,identityMatrix,axis,eq_comm]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    rw [e,identity_action,identity_action]
  · apply by_action
    intro x
    rw [compose_apply,e,identity_action,identity_action]
  · intro j i
    rw [e]
    rcases (show i = 0 ∨ i = 1 from by omega) with u | u <;>
      rcases (show j = 0 ∨ j = 1 from by omega) with v | v <;>
        rw [u,v] <;> simp [identityMatrix,axis,pair,Semiring.mul_zero,(diag_action _ _ _).1,(diag_action _ _ _).2]

theorem two_trace (a b : K) : trace (diag a b) = a+b := by
  change a+(b+0)=_
  grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem diagonal_positive (a b : K) (p : 0 < a) (q : 0 < b) :
    Positive (diag a b) := by
  have h : diag a b = plane a 0 b := rfl
  rw [h,completion _ _ _ p]
  have := OrderedRing.mul_pos p q
  grind

theorem wrong_order (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let A := diag (5:K) 1
    let B := diag (1:K) 5
    let D := difference A B
    let t := pair (4:K) 4
    Positive A ∧ Positive B ∧ trace A = 6 ∧ trace B = 6 ∧
    ¬ Below A B ∧ ¬ Below B A ∧ trace D = 0 ∧
    Singular D (identityMatrix K 2) t ∧ total (List.finRange 2) t = 8 := by
  dsimp only
  have f : difference (diag (5:K) 1) (diag 1 5) = diag 4 (-4) := by
    funext i j
    rcases (show i = 0 ∨ i = 1 from by omega) with u | u <;>
      rcases (show j = 0 ∨ j = 1 from by omega) with v | v <;>
        rw [u,v] <;> simp [difference,sub,diag,pair] <;> grind
  have g : tr (diag (4:K) (-4)) = diag 4 (-4) := plane_symm 4 0 (-4)
  have z (a b u v : K) : form (diag a b) (pair u v) = a*u^2+b*v^2 := by
    rw [form,Ridge.two,(diag_action _ _ _).1,(diag_action _ _ _).2,pair0,pair1]
    grind
  refine ⟨diagonal_positive _ _ (by grind) (by grind),
    diagonal_positive _ _ (by grind) (by grind),by rw [two_trace];grind,
    by rw [two_trace];grind,?_,?_,by rw [f,two_trace];grind,⟨?_,?_⟩,?_⟩
  · intro h
    have := h.2 (pair 1 0)
    rw [form_sub,z,z] at this
    grind
  · intro h
    have := h.2 (pair 0 1)
    rw [form_sub,z,z] at this
    grind
  · intro i
    unfold pair
    split <;> grind
  · rw [f,show (fun j => (pair (4:K) 4 j)^2) = (fun j => (pair (4:K) (-4) j)^2) by
        funext i; unfold pair; split <;> grind]
    exact gram_spectrum _ _ _ g (diagonal _ _)
  · change (4:K)+(4+0)=8
    grind

end Ordered

/-!
## Streaming and uncertainty

The stream may use negative weights. The final positivity assumption
is needed only when the trace is interpreted as a singular value sum.
-/

def update (A : Mat K d d) (a : K) (x : Vec K d) : Mat K d d :=
  fun i j => A i j + a * (x i * x j)

theorem update_trace (A : Mat K d d) (a : K) (x : Vec K d) :
    trace (update A a x) = trace A + a*sq x := by
  unfold trace update
  rw [total_add,total_scale]
  rfl

theorem signed_stream (xs : List (K × Vec K d)) (A : Mat K d d) :
    trace (xs.foldl (fun M z => update M z.1 z.2) A) =
      trace A + total xs (fun z => z.1*sq z.2) := by
  induction xs generalizing A with
  | nil => rw [List.foldl_nil,total];grind
  | cons z zs ih =>
    rw [List.foldl_cons,ih,update_trace,total]
    grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem monotone (A B : Mat K d d) (p : Below A B) :
    trace A ≤ trace B := by
  have h (js : List (Fin d)) :
      0 ≤ total js (fun i => difference B A i i) := by
    induction js with
    | nil => rw [total]; grind
    | cons j js ih =>
      have a := p.2 (axis j)
      rw [form,read_axis,
        show mv (difference B A) (axis j) = tr (difference B A) j from
          axis_image (tr (difference B A)) j] at a
      change 0 ≤ difference B A j j at a
      rw [total]
      grind
  have z : 0 ≤ trace (difference B A) := h _
  rw [trace_sub] at z
  grind

theorem budget (e m u l b : K) (hi : e ≤ u) (lo : l ≤ m) (q : u ≤ l+b) :
    e-m ≤ b := by grind

theorem robust (A B : Mat K d d) (p : Below B A)
    (u l b : K) (hi : trace A ≤ u) (lo : l ≤ trace B) (q : u ≤ l+b) :
    0 ≤ trace (difference A B) ∧ trace (difference A B) ≤ b := by
  rw [trace_sub]
  have h := monotone _ _ p
  exact ⟨by grind,budget _ _ _ _ _ hi lo q⟩

def Box (e m t : K) :=
  998 ≤ e ∧ e ≤ 1002 ∧ 967 ≤ m ∧ m ≤ 973 ∧ 7 ≤ t ∧ t ≤ 9

theorem rounding (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    (∀ e m t : K, Box e m t → e-m ≤ 35 ∧ e-(m+t) ≤ 28 ∧
      (∀ h, m+t ≤ h → e-h ≤ 30)) ∧
    (∃ e m t : K, Box e m t ∧ e-m = 35 ∧ 30 < e-m ∧ e-(m+t) = 28) ∧
    (∃ e m t : K, Box e m t ∧ e-m ≤ 30) := by
  refine ⟨?_,⟨1002,967,7,?_⟩,⟨998,973,9,?_⟩⟩
  · intro e m t h
    unfold Box at h
    grind
  · unfold Box
    grind
  · unfold Box
    grind

end Ordered

end C26.Columns
