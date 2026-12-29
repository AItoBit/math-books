import C26Lab.Sampling
import C26Lab.Transfer
import C26Lab.Sensitivity

set_option warningAsError true

namespace C26.Slope

open Std Lean.Grind C26.Fit C26.Sampling
attribute [local instance] Semiring.natCast

/-!
# Chapters 23 and 24. The slope and the displacement

Subtract the fitted value before sketching. In these coordinates the
right-hand side is the original residual e. Write A for the sketched
basis S U and b for S e. The tilt is the adjoint product Aᵀ b.
We can obtain the factor four without dividing by the residual,
forming an inverse or applying an eigenvalue theorem.
-/

variable {K I J : Type} [Field K] {n d k : Nat}

theorem scalar (G g h x : K) (stationary : G*h=g) :
    (G*x^2-2*g*x)-(G*h^2-2*g*h) = G*(x-h)^2 := by grind

theorem stationary (A : Mat K k d) (b : Vec K k) (h : Vec K d) :
    Normal A b h ↔ mv (tr A) (mv A h) = mv (tr A) b := by
  unfold Normal
  rw [mv_sub]
  constructor
  · intro q
    funext i
    have z := congrFun q i
    change mv (tr A) (mv A h) i - mv (tr A) b i = 0 at z
    grind
  · intro q
    rw [q]
    funext i
    unfold sub
    grind

theorem shift (A : Mat K k d) (y : Vec K d) (b : Vec K k) (h : Vec K d) :
    loss A (fun i => mv A y i + b i) (fun j => y j + h j) = loss A b h := by
  have e : mv A (fun j => y j + h j) =
      (fun i => mv A y i + mv A h i) := by
    have t := mv_mix A 1 1 y h
    unfold mix at t
    simpa only [Semiring.one_mul] using t
  unfold loss
  rw [e]
  apply congrArg sq
  funext i
  unfold sub
  grind

theorem pairing (A : Mat K k d) (b : Vec K k) (h : Vec K d)
    (q : Normal A b h) : sq (mv A h) = dot h (mv (tr A) b) := by
  rw [sq,dot_adj,(stationary A b h).mp q]

theorem true_loss (U : Mat K n d) (e : Vec K n) (h : Vec K d)
    (ortho : Orthonormal U) (fixed : mv (tr U) e = fun _ => 0) :
    loss U e h = sq e + sq h := by
  have z : dot (mv U h) e = 0 := by rw [dot_adj,fixed,dot_zero]
  rw [loss,pythagoras _ _ z]
  unfold sq
  rw [isometry U ortho]
  grind

def draw (u : I → J → K) (e p : I → K) (i : I) (j : J) :=
  u i j * e i / p i

theorem centered (xs : List I) (u : I → J → K) (e p : I → K)
    (nonzero : ∀ i ∈ xs, p i ≠ 0)
    (perp : ∀ j, total xs (fun i => u i j * e i) = 0) (j : J) :
    mean xs p (fun i => draw u e p i j) = 0 := by
  rw [← perp j]
  apply support_eq
  intro i hi
  unfold draw
  rw [CommSemiring.mul_comm, Field.div_mul_cancel (nonzero i hi)]

theorem contribution (ys : List J) (u : J → K) (e p : K) (hp : p ≠ 0) :
    p * energy ys (fun j => u j * e / p) = (energy ys u / p)*e^2 := by
  have eq (j : J) : (u j * e / p)^2 = (e/p)^2*(u j)^2 := by
    have t : u j*e/p*p = u j*e := Field.div_mul_cancel hp
    have v : e/p*p = e := Field.div_mul_cancel hp
    have := Field.mul_inv_cancel hp
    grind
  unfold energy
  rw [funext eq,total_scale]
  have v : e/p*p = e := Field.div_mul_cancel hp
  have h : total ys (fun j => (u j)^2) / p * p = total ys (fun j => (u j)^2) :=
    Field.div_mul_cancel hp
  have := Field.mul_inv_cancel hp
  grind

theorem moment (xs : List I) (ys : List J) (m : Nat)
    (u : I → J → K) (e p : I → K)
    (mass : total xs p = 1) (nonzero : ∀ i ∈ xs, p i ≠ 0)
    (perp : ∀ j, total xs (fun i => u i j * e i) = 0) :
    empirical xs p m ys (draw u e p) (fun _ => 0) =
      (m:K) * total xs (fun i => (energy ys (u i) / p i)*(e i)^2) := by
  rw [variance xs p mass m ys _ _ (centered xs u e p nonzero perp)]
  have zero : energy ys (fun _ => (0:K)) = 0 := by
    simp only [energy,show (0:K)^2 = 0 by grind,total_zero]
  rw [zero,show ∀ z : K, z-0=z from fun _ => by grind]
  apply congrArg (fun a => (m:K)*a)
  apply support_eq
  exact fun i hi => contribution ys (u i) (e i) (p i) (nonzero i hi)

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem two_blocks (u v a b B : K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : u ≤ B) (y : v ≤ B) : u*a + v*b ≤ B*(a+b) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right x ha
  have := OrderedRing.mul_le_mul_of_nonneg_right y hb
  grind

theorem weighted (xs : List I) (r e : I → K) (B : K)
    (cap : ∀ i ∈ xs, r i ≤ B) :
    total xs (fun i => r i * (e i)^2) ≤ B * energy xs e := by
  induction xs with
  | nil => simp only [energy,total,Semiring.mul_zero]; exact Std.le_refl _
  | cons i xs ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_right
      (cap i (by simp)) (OrderedRing.sq_nonneg (a := e i))
    have b := ih (fun j hj => cap j (List.mem_cons_of_mem _ hj))
    unfold energy at *
    rw [total,total]
    grind

theorem second_moment (xs : List I) (ys : List J) (m : Nat)
    (u : I → J → K) (e p : I → K) (B : K)
    (mass : total xs p = 1) (nonzero : ∀ i ∈ xs, p i ≠ 0)
    (perp : ∀ j, total xs (fun i => u i j * e i) = 0)
    (cap : ∀ i ∈ xs, energy ys (u i) / p i ≤ B) :
    empirical xs p m ys (draw u e p) (fun _ => 0) ≤
      (m:K) * (B * energy xs e) := by
  rw [moment xs ys m u e p mass nonzero perp]
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (weighted xs (fun i => energy ys (u i) / p i) e B cap)
    OrderedRing.natCast_nonneg

theorem scaled_moment (xs : List I) (ys : List J) (m : Nat) (hm : m > 0)
    (u : I → J → K) (e p : I → K) (B : K)
    (mass : total xs p = 1) (nonzero : ∀ i ∈ xs, p i ≠ 0)
    (perp : ∀ j, total xs (fun i => u i j * e i) = 0)
    (cap : ∀ i ∈ xs, energy ys (u i) / p i ≤ B) :
    empirical xs p m ys (draw u e p) (fun _ => 0) / (m:K)^2 ≤
      B / (m:K) * energy xs e := by
  have b := second_moment xs ys m u e p B mass nonzero perp cap
  have pos := Fourth.cast_positive K m hm
  have pos2 : 0 < (m:K)^2 := by
    rw [Semiring.pow_two]
    exact OrderedRing.mul_pos pos pos
  let t := empirical xs p m ys (draw u e p) (fun _ => 0)
  have u1 : t/(m:K)^2 * (m:K)^2 = t := Field.div_mul_cancel (by grind)
  have u2 : B/(m:K)*(m:K) = B := Field.div_mul_cancel (by grind)
  by_cases h : t/(m:K)^2 ≤ B/(m:K)*energy xs e
  · exact h
  have l := OrderedRing.mul_lt_mul_of_pos_right
    (show B/(m:K)*energy xs e < t/(m:K)^2 by grind) pos2
  change t ≤ _ at b
  have ee : B / (m:K)*energy xs e*(m:K)^2 = (m:K)*(B*energy xs e) := by
    calc
      _ = (m:K)*((B/(m:K)*(m:K))*energy xs e) := by grind
      _ = _ := by rw [u2]
  rw [ee,u1] at l
  exact False.elim ((Std.not_lt_of_ge b) l)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem leverage_exact (xs : List I) (ys : List J) (m : Nat)
    (u : I → J → K) (e p : I → K) (r : K)
    (mass : total xs p = 1) (nonzero : ∀ i ∈ xs, p i ≠ 0)
    (perp : ∀ j, total xs (fun i => u i j * e i) = 0)
    (equal : ∀ i ∈ xs, energy ys (u i) / p i = r) :
    empirical xs p m ys (draw u e p) (fun _ => 0) =
      (m:K) * (r * energy xs e) := by
  rw [moment xs ys m u e p mass nonzero perp]
  unfold energy
  rw [←total_scale xs r (fun i => (e i)^2)]
  apply congrArg (fun x => (m:K)*x)
  apply support_eq
  intro i hi
  unfold energy at equal
  rw [equal i hi]

theorem unique_fit (A : Mat K k d) (b : Vec K k)
    (lower : ∀ y, sq y ≤ 2*sq (mv A y))
    (x y : Vec K d) (lx : Minimizes A b x) (ly : Minimizes A b y) :
    x = y := by
  have a := Fit.excess A b x y (optimal_normal A b x lx)
  have t := lower (sub y x)
  rw [mv_sub] at t
  have := ly x
  have b0 := sq_nonneg (sub y x)
  have h : sub y x = fun _ => 0 := (sq_zero _).mp (by grind)
  funext i
  have z := congrFun h i
  change y i - x i = 0 at z
  grind

theorem displacement (h g : Vec K d) (s : sq h ≤ 2*dot h g) :
    sq h ≤ 4*sq g := by
  have t := sq_nonneg (mix 1 (-2) h g)
  rw [sq, dot_mix,dot_swap _ h,dot_mix,dot_swap (mix 1 (-2) h g) g,dot_mix,dot_swap g h] at t
  unfold sq at *
  grind

theorem certificate (U : Mat K n d) (S : Mat K k n) (e : Vec K n)
    (h : Vec K d) (tau : K) (ortho : Orthonormal U)
    (fixed : mv (tr U) e = fun _ => 0)
    (curve : ∀ y, sq y ≤ 2*sq (mv (Transfer.compose S U) y))
    (fit : Minimizes (Transfer.compose S U) (mv S e) h)
    (small : 4*sq (mv (tr (Transfer.compose S U)) (mv S e)) ≤ tau*sq e) :
    loss U e h ≤ (1+tau)*sq e ∧ (sq e = 0 → h = fun _ => 0) := by
  have t := curve h
  rw [pairing _ _ _ (optimal_normal _ _ _ fit)] at t
  have a := displacement _ _ t
  rw [true_loss U e h ortho fixed]
  constructor
  · grind
  · intro z
    have := sq_nonneg h
    apply (sq_zero h).mp
    grind

/-! Two rows with importance weights. Multiply the sampled loss by a
common positive factor. A and B are then the two residual weights. -/

def objective (A B u : K) := A*(u-1)^2 + B*(u+1)^2

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem gap (A B h x : K) (balance : (A+B)*h=A-B) :
    objective A B x - objective A B h = (A+B)*(x-h)^2 := by
  have := scalar _ _ _ x balance
  unfold objective
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem full_example (x h : K) (hx : 2*x^2=1) :
    (x*h - x)^2+(x*h+x)^2 = 1+h^2 ∧
    ((x*h - x)^2+(x*h+x)^2 = 1 ↔ h = 0) ∧
    (h = 1 ∨ h = -1 → (x*h - x)^2+(x*h+x)^2 = 2) := by
  have e : (x*h - x)^2+(x*h+x)^2 = 1+h^2 := by
    calc
      _ = (2*x^2)*(1+h^2) := by grind
      _ = _ := by rw [hx,Semiring.one_mul]
  have z : h^2 = 0 → h = 0 := by
    intro hz
    by_cases u : h = 0
    · exact u
    have := Field.mul_inv_cancel u
    grind
  grind

theorem best (A B h x : K) (pos : 0 < A+B) (balance : (A+B)*h=A-B) :
    objective A B h ≤ objective A B x ∧
    (objective A B h = objective A B x ↔ x = h) := by
  have e := gap _ _ _ x balance
  have w := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.sq_nonneg (a := x-h)) (Std.le_of_lt pos)
  constructor
  · grind
  constructor
  · intro same
    have a : (x-h)^2 = 0 := by
      have t := Field.mul_inv_cancel (show A+B ≠ 0 by grind)
      grind
    have := square_zero _ a
    grind
  · intro same
    rw [same]

theorem ratio (s k : K) (pos : 0 < s) (x : K) :
    let h := (2*k-s)/s
    objective k (s-k) h ≤ objective k (s-k) x ∧
    (objective k (s-k) h = objective k (s-k) x ↔ x = h) := by
  have e : (2*k-s)/s*s = 2*k-s := Field.div_mul_cancel (by grind)
  exact best _ _ _ _ (by grind) (by grind)

theorem balance (s k h : K) (pos : 0 < s) (fit : s*h=2*k-s) :
    h^2 ≤ 1/4 ↔ s ≤ 4*k ∧ 4*k ≤ 3*s := by
  have a : h^2 ≤ 1/4 ↔ -(1:K) ≤ 2*h ∧ 2*h ≤ 1 := by
    constructor
    · intro q
      have t := OrderedRing.sq_nonneg (a := 2*h-1)
      have u := OrderedRing.sq_nonneg (a := 2*h+1)
      grind
    · rintro ⟨l,u⟩
      have := OrderedRing.mul_nonneg (show 0 ≤ 1-2*h by grind)
        (show 0 ≤ 1+2*h by grind)
      grind
  rw [a]
  constructor
  · rintro ⟨lo,hi⟩
    have := OrderedRing.mul_le_mul_of_nonneg_left lo (Std.le_of_lt pos)
    have := OrderedRing.mul_le_mul_of_nonneg_left hi (Std.le_of_lt pos)
    grind
  · rintro ⟨lo,hi⟩
    constructor
    · by_cases l : -1 ≤ 2*h
      · exact l
      have := OrderedRing.mul_lt_mul_of_pos_left (show 2*h < -1 by grind) pos
      grind
    · by_cases u : 2*h ≤ 1
      · exact u
      have := OrderedRing.mul_lt_mul_of_pos_left (show 1 < 2*h by grind) pos
      grind

theorem pooled_objective (p q s k x : K) (a : 0 < p) (b : 0 < q) :
    2*p*q * (k*(x-1)^2/(2*p) + (s-k)*(x+1)^2/(2*q)) =
      objective (k*q) ((s-k)*p) x := by
  have u : k*(x-1)^2/(2*p)*(2*p) = k*(x-1)^2 := Field.div_mul_cancel (by grind)
  have v : (s-k)*(x+1)^2/(2*q)*(2*q) = (s-k)*(x+1)^2 := Field.div_mul_cancel (by grind)
  unfold objective
  grind

theorem biased (p q : K) (a : 0 < p) (b : 0 < q) (one : p+q=1) :
    let A := 1/(2*p)
    let B := 1/(2*q)
    p*A + q*B = 1 ∧ p*A - q*B = 0 ∧
    p*1 + q*(-1) = 2*p-1 ∧
    (p^2)*1 + (2*p*q)*(1-2*p) + q^2*(-1) = (2*p-1)*(1-2*p*q) := by
  have c : 1/(2*p)*(2*p)=1 := Field.div_mul_cancel (by grind)
  have d : 1/(2*q)*(2*q)=1 := Field.div_mul_cancel (by grind)
  dsimp only
  grind

theorem pooled (p q : K) (a : 0 < p) (b : 0 < q) (one : p+q=1) :
    (∀ x, objective (2*q) 0 1 ≤ objective (2*q) 0 x) ∧
    (∀ x, objective q p (1-2*p) ≤ objective q p x) ∧
    (∀ x, objective 0 (2*p) (-1) ≤ objective 0 (2*p) x) ∧
    p^2+2*p*q+q^2=1 := by
  refine ⟨fun x => (best _ _ _ x (by grind) (by grind)).1,
    fun x => (best _ _ _ x (by grind) (by grind)).1,
    fun x => (best _ _ _ x (by grind) (by grind)).1,by grind⟩

def words : List (Int × Int) := [(1,1),(1,-1),(-1,1),(-1,-1)]
def flipBoth (z : Int × Int) : Int × Int :=
  if z.1+z.2 < 0 then (-z.1,-z.2) else z

def answer (z : Int × Int) := (z.1+z.2) / 2

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem uniform :
    words.map answer = [1,0,0,-1] ∧
    (words.map (fun z => (answer z)^2)).sum = 2 ∧
    words.map (fun z => (z.1 + z.2) - 2*answer z) = [0,0,0,0] := by
  decide

theorem dependent :
    let w := words.map flipBoth
    w.map answer = [1,0,0,1] ∧
    (w.map Prod.fst).sum = 2 ∧ (w.map Prod.snd).sum = 2 ∧
    (w.filter (fun z => z.1 == 1)).length = 3 ∧
    (w.filter (fun z => z.2 == 1)).length = 3 ∧
    (w.filter (fun z => z == (1,1))).length = 2 ∧
    4*2 < 3*3 := by decide

/-! The event bounds use the same distribution on the draw history. -/

theorem log_budget (E : Tilt.Exponential K) :
    2000 < E.val 8 ∧ 100 * E.val (-8) < 1/20 := by
  have t := Sampling.exponential E
  have h := Tilt.iterateBound E 8 1 10 27 (by grind) (by grind) (by grind)
  rw [show ((8:Nat):K)*1=8 by grind] at h
  have e : 2000 < E.val 8 := by grind
  have i := E.add 8 (-8)
  rw [show (8:K)+ -8 = 0 by grind,E.zero] at i
  have := OrderedRing.mul_lt_mul_of_pos_right e (E.positive (-8))
  grind

theorem costs :
    12*50*(8:K) = 4800 ∧ 8*50 = 400000*((1:K)/100)*(1/10) ∧
    8*50 = 800000*((1:K)/200)*(1/10) ∧ (4800:K) < 400000 ∧
    (400000:K) < 800000 := by grind

theorem markov (xs : List I) (p f : I → K) (cut : K) (event : I → Bool)
    (pos : ∀ i ∈ xs, 0 ≤ p i) (energy : ∀ i ∈ xs, 0 ≤ f i)
    (high : ∀ i ∈ xs, event i = true → cut ≤ f i) :
    cut * mean xs p (fun i => if event i then 1 else 0) ≤ mean xs p f := by
  rw [← mean_scale]
  apply mean_le _ _ _ _ pos
  intro i hi
  cases e : event i
  · simpa only [Bool.false_eq_true,ite_false,Semiring.mul_zero] using energy i hi
  · simpa only [ite_true,Semiring.mul_one] using high i hi e

theorem tilt_risk (s B tau risk residual prob : K)
    (good : 0 < s*tau*residual)
    (moment : s*tau*residual*prob ≤ 4*B*residual)
    (cost : 8*B ≤ s*tau*risk) (pos : 0 ≤ residual) :
    prob ≤ risk/2 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right cost pos
  by_cases e : prob ≤ risk/2
  · exact e
  have := OrderedRing.mul_lt_mul_of_pos_left (show risk/2 < prob by grind) good
  grind

theorem joint (xs : List I) (p : I → K) (badG badTilt : I → Bool) (risk : K)
    (pos : ∀ i ∈ xs, 0 ≤ p i)
    (a : mean xs p (fun i => if badG i then 1 else 0) ≤ risk/2)
    (b : mean xs p (fun i => if badTilt i then 1 else 0) ≤ risk/2) :
    mean xs p (fun i => if badG i || badTilt i then 1 else 0) ≤ risk := by
  have step (x y : Bool) :
      (if x || y then (1:K) else 0) ≤
        (if x then 1 else 0) + (if y then 1 else 0) := by
    cases x <;> cases y <;> simp only [Bool.or_false,Bool.or_true,ite_true,Bool.false_eq_true,ite_false] <;> grind
  have c := mean_le xs p _ _ pos (fun i _ => step (badG i) (badTilt i))
  rw [mean_plus] at c
  exact Std.le_trans c (by grind)

/-! Retain a minimum only among eligible fits. An empty list of
eligible fits is a failure. -/

variable [DecidableLE K]

def select : List K → Option K
  | [] => none
  | x::xs => match select xs with
    | none => some x
    | some v => some (if x ≤ v then x else v)

theorem minimum (xs : List K) :
    (select xs = none ↔ xs = []) ∧
    ∀ y, select xs = some y → y ∈ xs ∧ ∀ z ∈ xs, y ≤ z := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select]
    cases e : select xs with
    | none =>
      have nil := ih.1.mp e
      subst xs
      simp only [Option.some.injEq, List.mem_singleton]
      grind
    | some y =>
      obtain ⟨mem,le⟩ := ih.2 y e
      split <;> simp only [Option.some.injEq, List.mem_cons] <;> grind

theorem success (xs : List K) (t : K) :
    (∃ y, select xs = some y ∧ y ≤ t) ↔ ∃ z ∈ xs, z ≤ t := by
  constructor
  · rintro ⟨y,e,yes⟩
    exact ⟨y, ((minimum xs).2 y e).1,yes⟩
  · rintro ⟨z,hz,yes⟩
    cases e : select xs with
    | none =>
      have := (minimum xs).1.mp e
      simp [this] at hz
    | some y =>
      exact ⟨y,rfl,Std.le_trans (((minimum xs).2 y e).2 z hz) yes⟩
end

def noneWin (f : I → K) : List I → K
  | [] => 1
  | i::is => f i * noneWin f is

theorem product_scale (xs : List I) (p : I → K) (n : Nat)
    (f : List I → K) (c : K) :
    productMean xs p n (fun w => c*f w) = c*productMean xs p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [productMean, productMean, ← mean_scale]
    apply congrArg (mean xs p)
    funext i
    exact ih (fun w => f (i::w))

theorem workers (xs : List I) (p f : I → K) (mass : total xs p = 1)
    (m : Nat) (c : K) :
    productMean xs p m (fun w => c + total w f) = c + (m:K)*mean xs p f := by
  induction m generalizing c with
  | zero => rw [productMean,total,Semiring.natCast_zero]; grind
  | succ m ih =>
    have step (i : I) : productMean xs p m (fun w => c+total (i::w) f) =
        (c+(m:K)*mean xs p f) + f i := by
      have a (w : List I) : c+total (i::w) f = c+f i+total w f := by rw [total]; grind
      rw [funext a,ih]
      grind
    rw [productMean]
    simp only [step]
    rw [mean_plus,mean_const xs p mass,Semiring.natCast_succ]
    grind

theorem repeat_law (xs : List I) (p f : I → K) (k : Nat) :
    productMean xs p k (noneWin f) = (mean xs p f)^k := by
  induction k with
  | zero => rw [productMean,noneWin,Semiring.pow_zero]
  | succ k ih =>
    rw [productMean,Semiring.pow_succ]
    have a (i : I) :
        productMean xs p k (fun w => noneWin f (i::w)) =
          (mean xs p f)^k * f i := by
      simp only [noneWin]
      rw [product_scale,ih]
      grind
    simp only [a]
    rw [mean_scale]

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem powers (q b : K) (l : 0 ≤ q) (u : q ≤ b) (k : Nat) :
    0 ≤ q^k ∧ q^k ≤ b^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; grind
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 l,
      Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left u ih.1)
        (OrderedRing.mul_le_mul_of_nonneg_right ih.2 (Std.le_trans l u))⟩

theorem shared_pilot (xs : List I) (p q : I → K) (bad : I → Bool) (k : Nat)
    (mass : total xs p = 1) (pos : ∀ i ∈ xs, 0 ≤ p i)
    (cap : ∀ i ∈ xs, 0 ≤ q i ∧ q i ≤ 1)
    (pilot : mean xs p (fun i => if bad i then 1 else 0) ≤ 1/1000)
    (trial : ∀ i ∈ xs, bad i = false → q i ≤ 1/4) :
    mean xs p (fun i => q i ^ k) ≤ 1/1000 + (1/4)^k := by
  have step (i : I) (hi : i ∈ xs) :
      q i ^ k ≤ (if bad i then (1:K) else 0) + (1/4)^k := by
    cases e : bad i
    · have b := (powers _ _ (cap i hi).1 (trial i hi e) k).2
      simp only [Bool.false_eq_true,ite_false]
      grind
    · have a := (powers _ _ (cap i hi).1 (cap i hi).2 k).2
      have b := (powers (1/4:K) 1 (by grind) (by grind) k).1
      have ones : (1:K)^k = 1 := by
        clear a b
        induction k with
        | zero => rw [Semiring.pow_zero]
        | succ k ih => rw [Semiring.pow_succ,ih,Semiring.mul_one]
      rw [ones] at a
      simp only [ite_true]
      grind
  have h := mean_le xs p _ _ pos step
  rw [mean_plus,mean_const xs p mass] at h
  grind

/-- Conditional independence allows distinct trial probabilities.
Bound their product, including the empty list, without equating the laws. -/
theorem unequal_trials (ys : List K) (b : K)
    (h : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ b) :
    0 ≤ noneWin id ys ∧ noneWin id ys ≤ b^ys.length := by
  induction ys with
  | nil => rw [noneWin,List.length_nil,Semiring.pow_zero]; grind
  | cons y ys ih =>
    have l := h y (by simp)
    have a := ih (fun z hz => h z (by simp [hz]))
    rw [noneWin,List.length_cons,Semiring.pow_succ,CommSemiring.mul_comm (id y)]
    exact ⟨OrderedRing.mul_nonneg a.1 l.1,
      Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left l.2 a.1)
        (OrderedRing.mul_le_mul_of_nonneg_right a.2 (Std.le_trans l.1 l.2))⟩

theorem five_trials (xs : List I) (p : I → K) (bad : I → Bool)
    (q : I → List K) (risk : I → K)
    (mass : total xs p = 1) (pos : ∀ i ∈ xs, 0 ≤ p i)
    (pilot : mean xs p (fun i => if bad i then 1 else 0) ≤ 1/1000)
    (bad_risk : ∀ i ∈ xs, bad i = true → risk i ≤ 1)
    (good : ∀ i ∈ xs, bad i = false →
      (q i).length = 5 ∧ (∀ y ∈ q i, 0 ≤ y ∧ y ≤ 1/4) ∧ risk i = noneWin id (q i)) :
    mean xs p risk < 2/1000 := by
  have bound (i : I) (hi : i ∈ xs) :
      risk i ≤ (if bad i then (1:K) else 0) + (1/4)^5 := by
    cases e : bad i
    · obtain ⟨len,cap,ind⟩ := good i hi e
      have a := (unequal_trials _ _ cap).2
      rw [len] at a
      simp only [Bool.false_eq_true,ite_false]
      grind
    · have a := bad_risk i hi e
      simp only [ite_true]
      grind
  have h := mean_le xs p _ _ pos bound
  rw [mean_plus,mean_const xs p mass] at h
  grind

theorem pilot_example :
    let one : K := 1/1000+(999/1000)*(1/4)
    let five : K := 1/1000+(999/1000)*(1/4)^5
    one = 1003/4000 ∧ five = 2023/1024000 ∧
      one^5 < 1/1000 ∧ 1/1000 < five ∧ five < 2/1000 := by
  dsimp only
  grind

theorem two_draw_example :
    let p : K := 3/4
    let q : K := 1/4
    (2*p-1) = 1/2 ∧ 1-2*p = -(1/2) ∧
    (2*p-1)*(1-2*p*q) = 5/16 ∧ (5:K)/16 < 1/2 := by
  dsimp only
  grind

theorem five : (1:K)/1000+(1/4)^5 < 2/1000 := by grind

end
end C26.Slope
