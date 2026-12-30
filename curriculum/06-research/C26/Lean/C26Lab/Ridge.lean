import C26Lab.Sensitivity
import C26Lab.Dimension

set_option warningAsError true

namespace C26.Ridge

open Std Lean.Grind C26.Fit

attribute [local instance] Semiring.natCast

/-!
# Chapter 27. Deterministic certificates

A recurrence for an error norm is a hypothesis on a particular
implementation. A bound on evaluation error is a second hypothesis.
We do not infer either one from the design matrix. We first propagate
a time-dependent budget, then see what a uniform ceiling implies.
-/

variable {K : Type} [Field K] {n d : Nat}

def memory (ρ : K) (noise : Nat → K) : Nat → K
  | 0 => 0
  | k+1 => ρ*memory ρ noise k + noise k

theorem sum_last (xs : List Nat) (j : Nat) (f : Nat → K) :
    total (xs ++ [j]) f = total xs f + f j := by
  induction xs <;> simp only [List.nil_append,List.cons_append,total, *] <;> grind

theorem agrees (xs : List Nat) (f g : Nat → K) (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    obtain ⟨e,k⟩ := List.forall_mem_cons.mp h
    rw [total,total,e,ih k]

theorem weighted_history (ρ : K) (ξ : Nat → K) (k : Nat) :
    memory ρ ξ k = total (List.range k) (fun i => ρ^(k-(i+1))*ξ i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [memory,ih,List.range_succ,sum_last,← total_scale]
    simp only [Nat.sub_self,Semiring.pow_zero,Semiring.one_mul]
    apply congrArg (· + ξ k)
    apply agrees
    intro i hi
    have a := List.mem_range.mp hi
    rw [show k+1-(i+1) = k-(i+1)+1 by omega,Semiring.pow_succ]
    grind

theorem geometric (ρ F : K) (k : Nat) :
    memory ρ (fun _ => (1-ρ)*F) k = (1-ρ^k)*F := by
  induction k with
  | zero => rw [memory,Semiring.pow_zero]; grind
  | succ k ih =>
    rw [memory,ih,Semiring.pow_succ]
    grind

def accumulate (h : Nat → K) : Nat → K
  | 0 => 0
  | k+1 => accumulate h k + h k

theorem drift (stored exactValue change h : Nat → K)
    (a : ∀ j, exactValue (j+1) = exactValue j - change j)
    (b : ∀ j, stored (j+1) = stored j - change j + h j) (k : Nat) :
    stored k - exactValue k = stored 0 - exactValue 0 + accumulate h k := by
  induction k with
  | zero => rw [accumulate]; grind
  | succ k ih =>
    rw [a,b,accumulate]
    grind

theorem constant_drift (c h : K) (k : Nat) :
    let exactValue : Nat → K := fun _ => c
    let stored : Nat → K := fun t => c + (t:K)*h
    stored 0 = exactValue 0 ∧ exactValue (k+1) = exactValue k ∧
      stored (k+1) = stored k + h ∧ stored k - exactValue k = (k:K)*h := by
  dsimp only
  rw [Semiring.natCast_zero,Semiring.natCast_succ]
  grind

section Order

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem later (c h : K) (pos : 0 < h) (k : Nat) :
    c + (k:K)*h < c + ((k+1:Nat):K)*h := by
  rw [Semiring.natCast_succ]
  grind

theorem propagate (ρ : K) (hr : 0 ≤ ρ) (v ξ : Nat → K)
    (step : ∀ j, v (j+1) ≤ ρ*v j + ξ j) (k : Nat) :
    v k ≤ ρ^k*v 0 + memory ρ ξ k := by
  induction k with
  | zero => rw [memory,Semiring.pow_zero]; grind
  | succ k ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_left ih hr
    have b := step k
    rw [Semiring.pow_succ,memory]
    grind

theorem plateau (ρ F : K) (hr : 0 ≤ ρ) (v ξ : Nat → K)
    (step : ∀ j, v (j+1) ≤ ρ*v j + ξ j)
    (ceiling : ∀ j, ξ j ≤ (1-ρ)*F) (k : Nat) :
    v k ≤ ρ^k*v 0 + (1-ρ^k)*F ∧
      (v k ≤ F → v (k+1) ≤ F) := by
  have a (j : Nat) : v (j+1) ≤ ρ*v j + (1-ρ)*F := by
    have := step j
    have := ceiling j
    grind
  have b := propagate ρ hr v (fun _ => (1-ρ)*F) a k
  rw [geometric] at b
  refine ⟨b,?_⟩
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_left h hr
  have := a k
  grind

theorem floor_level (ρ ξ : K) (hr : ρ < 1) :
    (1-ρ)*(ξ/(1-ρ)) = ξ := by
  rw [CommSemiring.mul_comm,Field.div_mul_cancel (by grind)]

def positive [DecidableLE K] (v : K) := if v ≤ 0 then 0 else v

theorem excess_contracts [DecidableLE K] (ρ v w F : K)
    (h : w ≤ ρ*v + (1-ρ)*F) (hr : 0 ≤ ρ) :
    positive (w-F) ≤ ρ*positive (v-F) := by
  unfold positive
  split <;> split
  · grind
  · have := OrderedRing.mul_nonneg hr (show 0 ≤ v-F by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left (show v-F ≤ 0 by grind) hr
    grind
  · grind

theorem third [DecidableLE K] (v w F : K) (h : 3*w ≤ v+2*F) :
    3*positive (w-F) ≤ positive (v-F) := by
  have := excess_contracts (1/3) v w F (by grind) (by grind)
  grind

/-!
## A gradient test without a chosen eigenbasis

Let x be a minimizer. At y the measured gradient should approximate
Bᵀ(b−By). The normal equations let us replace b by Bx inside this
expression. If z = x−y, then pairing the gradient with z gives the
squared prediction error, while pairing with the gradient itself gives
its squared norm. Two applications of Cauchy–Schwarz suffice.
-/

def grad (A : Mat K n d) (b : Vec K n) (y : Vec K d) :=
  mv (tr A) (sub b (mv A y))

theorem paired (A : Mat K n d) (b : Vec K n) (x y z : Vec K d)
    (h : Minimizes A b x) :
    dot z (grad A b y) = dot (mv A z) (mv A (sub x y)) := by
  have norm := optimal_normal A b x h
  have e := (all_directions A _).mp norm z
  rw [dot_sub] at e
  rw [grad,← dot_adj,mv_sub,dot_sub,dot_sub]
  grind

theorem spectrum (A : Mat K n d) (b : Vec K n) (x y : Vec K d)
    (h : Minimizes A b x) (a c : K)
    (bands : ∀ z, a*sq z ≤ sq (mv A z) ∧ sq (mv A z) ≤ c*sq z) :
    let D := sq (mv A (sub x y))
    a*D ≤ sq (grad A b y) ∧ sq (grad A b y) ≤ c*D := by
  let z := sub x y
  let g := grad A b y
  let D := sq (mv A z)
  have e : dot z g = D := paired A b x y z h
  have f : dot (mv A g) (mv A z) = sq g := (paired A b x y g h).symm
  have pos : 0 ≤ D := sq_nonneg _
  have pg := sq_nonneg g
  have pz := sq_nonneg z
  constructor
  · change a*D ≤ sq g
    by_cases hz : sq z = 0
    · rw [(sq_zero _).mp hz,dot_swap,dot_zero] at e
      grind
    have k := Sensitivity.cauchy z g
    rw [e] at k
    have q := OrderedRing.mul_le_mul_of_nonneg_right (bands z).1 pos
    change a*sq z*D ≤ D*D at q
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < sq z by grind)).mp
    grind
  · change sq g ≤ c*D
    have k := Sensitivity.cauchy (mv A g) (mv A z)
    rw [f] at k
    change (sq g)^2 ≤ sq (mv A g)*D at k
    have q := OrderedRing.mul_le_mul_of_nonneg_right (bands g).2 pos
    by_cases hg : sq g = 0
    · rw [(sq_zero _).mp hg,dot_zero] at e
      grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < sq g by grind)).mp
    grind

theorem squared_stop (g η a D : K)
    (spectral : a*D ≤ g^2) (lo : 1/2 ≤ a) (nonneg : 0 ≤ D)
    (pos : 0 ≤ g) (measured : g ≤ 3+η) :
    D ≤ 2*(3+η)^2 := by
  have q := OrderedRing.mul_le_mul_of_nonneg_right lo nonneg
  have u := OrderedRing.mul_le_mul_of_nonneg_right measured pos
  have v := OrderedRing.mul_le_mul_of_nonneg_left measured
    (show 0 ≤ 3+η by grind)
  grind

theorem safe_stop (g a D : K)
    (spectral : a*D ≤ g^2) (lo : 1/2 ≤ a) (nonneg : 0 ≤ D)
    (pos : 0 ≤ g) :
    (g ≤ 3+1 → D ≤ 32) ∧
    (g ≤ 3+1/2 → D ≤ 49/2 ∧ D ≤ 30) := by
  constructor
  · intro h
    have := squared_stop g 1 a D spectral lo nonneg pos h
    grind
  · intro h
    have := squared_stop g (1/2) a D spectral lo nonneg pos h
    grind

theorem relative (J O D U L : K) (h : J = O+D) (u : D ≤ U) (l : L ≤ J) :
    (101*U ≤ L → 100*D ≤ O) ∧ (0 ≤ D → U < L → 0 < O ∧ D/O ≤ U/(L-U)) := by
  refine ⟨by grind,?_⟩
  intro p q
  have lo : L-U ≤ O := by grind
  have po : 0 < O := by grind
  have pl : 0 < L-U := by grind
  refine ⟨po,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right po).mp
  rw [Field.div_mul_cancel (by grind)]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pl).mp
  rw [← Semiring.mul_assoc (L-U) (U/(L-U)),CommSemiring.mul_comm (L-U) (U/(L-U)),
    Field.div_mul_cancel (by grind)]
  have a := OrderedRing.mul_le_mul_of_nonneg_right lo p
  have b := OrderedRing.mul_le_mul_of_nonneg_left u (Std.le_of_lt po)
  grind

end Order

/-!
## A measurement bound and two indistinguishable readings

The two error bars in Exercise 27.2 refer to the norm of the
difference of two vectors, even if the measured gradient is not a
multiple of the true one. The next calculation derives both scalar
bounds directly from the squared measurement error.
-/

section Reading

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem from_square (a b : K) (lo : 0 ≤ b) (q : a^2 ≤ b^2) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have := OrderedRing.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
  grind

theorem reading (x y : Vec K n) (a b η : K) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (pe : 0 ≤ η) (u : sq x = a^2) (v : sq y = b^2)
    (err : sq (sub x y) ≤ η^2) :
    b-η ≤ a ∧ a ≤ b+η := by
  have h := Sensitivity.cauchy x y
  rw [u,v] at h
  have c := from_square (dot x y) (a*b) (OrderedRing.mul_nonneg pa pb) (by grind)
  rw [expand,u,v] at err
  have q := from_square (a-b) η pe (by grind)
  have r := from_square (b-a) η pe (by grind)
  grind

theorem certify [DecidableLE K] (A : Mat K n d) (b : Vec K n)
    (x y : Vec K d) (h : Minimizes A b x) (a c : K)
    (bands : ∀ z, a*sq z ≤ sq (mv A z) ∧ sq (mv A z) ≤ c*sq z)
    (estimated : Vec K d) (g m η : K) (pg : 0 ≤ g) (pm : 0 ≤ m)
    (pe : 0 ≤ η) (true_sq : sq (grad A b y) = g^2)
    (observed : sq estimated = m^2)
    (err : sq (sub (grad A b y) estimated) ≤ η^2) :
    let D := sq (mv A (sub x y))
    a*D ≤ (m+η)^2 ∧ (positive (m-η))^2 ≤ c*D := by
  obtain ⟨low,high⟩ := reading _ _ _ _ _ pg pm pe true_sq observed err
  obtain ⟨lo,hi⟩ := spectrum A b x y h a c bands
  rw [true_sq] at lo hi
  have z : 0 ≤ positive (m-η) ∧ positive (m-η) ≤ g := by
    unfold positive
    split <;> grind
  have a₁ := OrderedRing.mul_le_mul_of_nonneg_left high pg
  have a₂ := OrderedRing.mul_le_mul_of_nonneg_right high (show 0 ≤ m+η by grind)
  have b₁ := OrderedRing.mul_le_mul_of_nonneg_left z.2 z.1
  have b₂ := OrderedRing.mul_le_mul_of_nonneg_right z.2 pg
  dsimp only
  grind

/-- The design is a single column consisting of two halves.
Its Gram matrix is the scalar one half and the target is zero. -/
def testColumn (K : Type) [Field K] : Mat K 2 1 := fun _ _ => 1/2

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem one (x y : Vec K 1) : dot x y = x 0*y 0 := by
  change x 0*y 0 + 0 = _
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem two (x y : Vec K 2) : dot x y = x 0*y 0 + x 1*y 1 := by
  change x 0*y 0 + (x 1*y 1 + 0) = _
  grind

theorem trial (x : Vec K 1) :
    let B := testColumn K
    sq (mv B x) = (1/2)*sq x ∧
    grad B (fun _ => 0) x = fun _ => -(1/2)*x 0 := by
  dsimp only
  constructor
  · rw [sq,two,sq,one]
    simp only [mv,one,testColumn]
    grind
  · funext i
    simp only [grad,mv,two,sub,one,testColumn,tr]
    grind

theorem indistinguishable (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let B := testColumn K
    let b : Vec K 2 := fun _ => 0
    let estimate : Vec K 1 := fun _ => 3
    let u : Vec K 1 := fun _ => -8
    let v : Vec K 1 := fun _ => -7
    Minimizes B b (fun _ => 0) ∧
    sq (sub (grad B b u) estimate) = 1 ∧
    sq (sub (grad B b v) estimate) = (1/2)^2 ∧
    sq (mv B u) = 32 ∧ sq (mv B v) = 49/2 ∧
    (49:K)/2 ≤ 30 ∧ (30:K) < 32 := by
  dsimp only
  refine ⟨?_,?_⟩
  · apply (normal_iff _ _ _).mp
    funext j
    simp only [mv,two,sub,one,testColumn,tr]
    grind
  · rw [(trial _).2,(trial _).2,(trial _).1,(trial _).1]
    simp only [sq,one,sub]
    grind

/-- Strict distortion still leaves two outcomes on opposite sides of the
same stopping threshold. The sketch sends the design to the identity. -/
theorem strict_reading (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let A : Mat K 1 1 := fun _ _ => 5/7
    let S : Mat K 1 1 := fun _ _ => 7/5
    let b : Vec K 1 := fun _ => 0
    let ε : K := 24/25
    let h : K := 25/49
    let estimate : Vec K 1 := fun _ => 3
    let u : Vec K 1 := fun _ => -(196/25)
    let v : Vec K 1 := fun _ => -(343/50)
    0 < ε ∧ ε < 1 ∧ 1/2 < h ∧
    (∀ x, mv S (mv A x) = x ∧
      sq (mv S (mv A x)) = (1+ε)*sq (mv A x) ∧
      (1-ε)*sq (mv A x) ≤ sq (mv S (mv A x)) ∧
      sq (mv A x) = h*sq x ∧ grad A b x = fun _ => -h*x 0) ∧
    Minimizes A b (fun _ => 0) ∧
    grad A b u 0 = 4 ∧ grad A b v 0 = 7/2 ∧
    sq (sub (grad A b u) estimate) = 1 ∧
    sq (sub (grad A b v) estimate) = (1/2)^2 ∧
    sq (mv A u) = 784/25 ∧ sq (mv A v) = 2401/100 ∧
    (30:K) < 784/25 ∧ (2401:K)/100 < 30 := by
  dsimp only
  refine ⟨by grind,by grind,by grind,?_,?_,?_⟩
  · intro x
    have nonneg := sq_nonneg x
    simp only [sq,one,grad,mv] at nonneg ⊢
    refine ⟨?_,by grind,by grind,by grind,?_⟩
    · funext i
      simp only [mv,one]
      rw [show i = 0 from Subsingleton.elim _ _]
      grind
    · funext i
      simp only [mv,one,sub,tr]
      grind
  · apply (normal_iff _ _ _).mp
    funext i
    simp only [mv,sub,one,tr]
    grind
  · simp only [sq,one,grad,mv,sub,tr]
    grind

end Reading

/-!
# Chapter 28. The regularized normal matrix

The positive ridge term makes the normal matrix invertible even if
the original design has a kernel. We construct the inverse action
without an eigendecomposition. For a target b, append the column −b
to the operator and use the rectangular kernel theorem of Chapter 22.
The coefficient of this extra column cannot vanish, by positivity.
Rescaling then gives a solution. This works over any ordered field.
-/

def H (A : Mat K n d) (t : K) (x : Vec K d) :=
  mix 1 t (mv (tr A) (mv A x)) x

def cost (A : Mat K n d) (t : K) (x : Vec K d) :=
  sq (mv A x) + t * sq x

theorem linear (A : Mat K n d) (t a b : K) (x y : Vec K d) :
    H A t (mix a b x y) = mix a b (H A t x) (H A t y) := by
  unfold H
  rw [mv_mix,mv_mix]
  funext j
  unfold mix
  grind

theorem pair (A : Mat K n d) (t : K) (x y : Vec K d) :
    dot x (H A t y) = dot (mv A x) (mv A y) + t*dot x y := by
  rw [H,dot_mix,← dot_adj]
  grind

theorem form (A : Mat K n d) (t : K) (x : Vec K d) :
    dot x (H A t x) = cost A t x := pair _ _ _ _

theorem symmetric (A : Mat K n d) (t : K) (x y : Vec K d) :
    dot x (H A t y) = dot y (H A t x) := by
  rw [pair,pair,dot_swap (mv A x),dot_swap x y]

theorem expansion (A : Mat K n d) (t a b : K) (x y : Vec K d) :
    cost A t (mix a b x y) =
      a^2*cost A t x + b^2*cost A t y + 2*a*b*dot x (H A t y) := by
  unfold cost
  rw [mv_mix,Leverage.combination,Leverage.combination,pair]
  grind

def tail (w : Vec K (d+1)) : Vec K d := fun j => w j.succ

def append (A : Mat K n d) (t : K) (b : Vec K d) (w : Vec K (d+1)) :=
  fun j => H A t (tail w) j - w 0 * b j

theorem appended_linear (A : Mat K n d) (t : K) (b : Vec K d) :
    Dimension.Linear (append A t b) := by
  intro α β x y j
  unfold append
  rw [show tail (Dimension.mix α β x y) = mix α β (tail x) (tail y) by rfl,
    linear]
  unfold mix Dimension.mix
  grind

section Ordered

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem nonnegative (A : Mat K n d) (t : K) (pos : 0 ≤ t) (x : Vec K d) :
    0 ≤ cost A t x := by
  have a := sq_nonneg (mv A x)
  have b := OrderedRing.mul_nonneg pos (sq_nonneg x)
  unfold cost
  grind

theorem definite (A : Mat K n d) (t : K) (pos : 0 < t)
    (x : Vec K d) (nz : x ≠ fun _ => 0) : 0 < cost A t x := by
  have a := sq_nonneg (mv A x)
  have b := sq_nonneg x
  have z := sq_zero x
  have q := OrderedRing.mul_pos pos (show 0 < sq x by grind)
  unfold cost
  grind

theorem trivial_kernel (A : Mat K n d) (t : K) (pos : 0 < t)
    (x : Vec K d) (z : H A t x = fun _ => 0) : x = fun _ => 0 := by
  by_cases e : x = fun _ => 0
  · exact e
  have h := definite A t pos x e
  rw [← form,z,dot_zero] at h
  grind

/-- An injective Gram operator has full range. This includes zero penalty
if A has full column rank. -/
theorem solve_injective (A : Mat K n d) (t : K)
    (kernel : ∀ u, H A t u = (fun _ => 0) → u = fun _ => 0) (b : Vec K d) :
    ∃ x, H A t x = b := by
  obtain ⟨w,⟨i,wi⟩,eq⟩ :=
    Dimension.kernel _ (appended_linear A t b) (Nat.lt_succ_self d)
  have nonzero : w 0 ≠ 0 := by
    intro zero
    have z : H A t (tail w) = fun _ => 0 := by
      funext j
      have h := eq j
      unfold append at h
      rw [zero] at h
      grind
    have tail_zero := kernel _ z
    have ww (k : Fin (d+1)) : w k = 0 := by
      cases k using Fin.cases with
      | zero => exact zero
      | succ j => exact congrFun tail_zero j
    exact wi (ww i)
  refine ⟨mix (w 0)⁻¹ 0 (tail w) (tail w),?_⟩
  rw [linear]
  funext j
  have h := eq j
  unfold append at h
  unfold mix
  have e : H A t (tail w) j = w 0*b j := by grind
  rw [e,← Semiring.mul_assoc,CommSemiring.mul_comm ((w 0)⁻¹) (w 0),
    Field.mul_inv_cancel nonzero]
  grind

theorem solve (A : Mat K n d) (t : K) (pos : 0 < t) (b : Vec K d) :
    ∃ x, H A t x = b := solve_injective A t (trivial_kernel A t pos) b

/-- Chapter 23. Strictly positive energy away from zero suffices for
existence and uniqueness. No numerical lower bound or inverse is supplied. -/
theorem full_rank_fit (A : Mat K n d) (b : Vec K n)
    (pd : ∀ u, u ≠ (fun _ => 0) → 0 < sq (mv A u)) :
    ∃ x, Minimizes A b x ∧ ∀ y, Minimizes A b y → y = x := by
  have kernel (u : Vec K d) (z : H A 0 u = fun _ => 0) : u = fun _ => 0 := by
    by_cases e : u = fun _ => 0
    · exact e
    have a := form A 0 u
    rw [z,dot_zero,cost] at a
    have c := pd u e
    grind
  obtain ⟨x, hx⟩ := solve_injective A 0 kernel (mv (tr A) b)
  have opt : Minimizes A b x := by
    apply (normal_iff _ _ _).mp
    unfold Normal
    rw [mv_sub]
    funext i
    have q := congrFun hx i
    unfold H mix at q
    unfold sub
    grind
  refine ⟨x,opt,?_⟩
  intro y hy
  have eq := (solution_set A b x y opt).2.mp hy
  by_cases z : sub y x = fun _ => 0
  · exact (sq_sub_zero y x).mp ((sq_zero _).mpr z)
  have a := pd _ z
  have c := (sq_zero _).mpr eq
  grind

theorem unique (A : Mat K n d) (t : K) (pos : 0 < t)
    (x y : Vec K d) (e : H A t x = H A t y) : x = y := by
  have z : H A t (mix 1 (-1) x y) = fun _ => 0 := by
    rw [linear,e]
    funext i
    unfold mix
    grind
  have h := trivial_kernel A t pos _ z
  funext i
  have := congrFun h i
  unfold mix at this
  grind

/-- Weighted Cauchy–Schwarz from the nonnegative energy of one
carefully chosen coefficient. The first argument may be zero. -/
theorem weighted (A : Mat K n d) (t : K) (pos : 0 < t) (x y : Vec K d) :
    (dot x (H A t y))^2 ≤ cost A t x * cost A t y := by
  by_cases z : x = fun _ => 0
  · have zero : cost A t x = 0 := by
      rw [← form,dot_swap,z,dot_zero]
    rw [zero,dot_swap,z,dot_zero]
    grind
  have p := definite A t pos x z
  have a := nonnegative A t (Std.le_of_lt pos)
    (mix (-(dot x (H A t y))) (cost A t x) x y)
  rw [expansion] at a
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
  grind

def Bound (A : Mat K n d) (t : K) (i : Fin n) (q : K) :=
  ∀ x, (mv A x i)^2 ≤ q * cost A t x

/-- An inverse action suffices for evaluating the optimal score.
At a zero row the least nonnegative upper bound remains zero. -/
theorem sharp (A : Mat K n d) (t : K) (pos : 0 < t) (i : Fin n)
    (y : Vec K d) (sol : H A t y = A i) :
    0 ≤ dot (A i) y ∧ Bound A t i (dot (A i) y) ∧
    ∀ q, 0 ≤ q → Bound A t i q → dot (A i) y ≤ q := by
  have e : dot (A i) y = cost A t y := by rw [dot_swap,← sol,form]
  have lo := nonnegative A t (Std.le_of_lt pos) y
  refine ⟨by grind,?_,?_⟩
  · intro x
    have a := weighted A t pos x y
    rw [sol,dot_swap] at a
    rw [e,CommSemiring.mul_comm]
    exact a
  · intro q hq bd
    by_cases z : y = fun _ => 0
    · rw [z,dot_zero]
      exact hq
    have b := bd y
    rw [mv,e] at b
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (definite A t pos y z)).mp
    grind

theorem maximize (A : Mat K n d) (t : K) (pos : 0 < t) (i : Fin n)
    (row : A i ≠ (fun _ => 0)) :
    ∃ y, H A t y = A i ∧ 0 < cost A t y ∧
      (mv A y i)^2 / cost A t y = dot (A i) y ∧ Bound A t i (dot (A i) y) := by
  obtain ⟨y,sol⟩ := solve A t pos (A i)
  obtain ⟨_,bound,_⟩ := sharp _ _ pos _ _ sol
  have nz : y ≠ fun _ => 0 := by
    intro z
    have h := linear A t 0 0 y y
    rw [show mix 0 0 y y = y by rw [z]; funext j; unfold mix; grind,sol] at h
    exact row (by rw [h]; funext j; unfold mix; grind)
  have p := definite A t pos y nz
  refine ⟨y,sol,p,?_,bound⟩
  have e : dot (A i) y = cost A t y := by rw [dot_swap,← sol,form]
  rw [mv,e]
  have eq := Field.div_mul_cancel (x := (cost A t y)^2) (y := cost A t y) (by grind)
  have := Field.mul_inv_cancel (show cost A t y ≠ 0 by grind)
  grind

/-!
## Comparing parameters and isolating a row

An unregularized bound is enough at every positive parameter. For a
nonzero row the comparison is strict between any two distinct positive
parameters. The proof evaluates the smaller penalty at the maximizing
coefficient of the larger one.
-/

theorem weight (t a b : K) (pt : 0 ≤ t) (pa : 0 < a) (le : a ≤ b) :
    t/(t+b) ≤ t/(t+a) ∧
    (t/(t+b) = t/(t+a) ↔ t = 0 ∨ a = b) := by
  have x : 0 < t+a := by grind
  have y : 0 < t+b := by grind
  have e := Field.div_mul_cancel (x := t) (y := t+a) (by grind)
  have f := Field.div_mul_cancel (x := t) (y := t+b) (by grind)
  have u : t/(t+b) ≤ t/(t+a) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right y).mp
    rw [f]
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right x).mp
    rw [Semiring.mul_assoc,CommSemiring.mul_comm (t+b) (t+a),← Semiring.mul_assoc,e]
    have := OrderedRing.mul_le_mul_of_nonneg_left le pt
    grind
  refine ⟨u,?_⟩
  constructor
  · intro h
    rw [h] at f
    by_cases z : t = 0
    · exact Or.inl z
    right
    have nz : t/(t+a) ≠ 0 := by intro g; rw [g] at e; grind
    have := Field.mul_inv_cancel nz
    grind
  · rintro (z | z)
    · subst t
      grind
    · rw [z]

theorem increase (A : Mat K n d) (i : Fin n) (a b q : K)
    (le : a ≤ b) (nonneg : 0 ≤ q) (bd : Bound A a i q) : Bound A b i q := by
  intro x
  have u := OrderedRing.mul_le_mul_of_nonneg_right le (sq_nonneg x)
  have v := OrderedRing.mul_le_mul_of_nonneg_left
    (show cost A a x ≤ cost A b x by unfold cost; grind) nonneg
  exact Std.le_trans (bd x) v

theorem strict_score (A : Mat K n d) (i : Fin n) (a b : K)
    (pa : 0 < a) (lt : a < b) (row : A i ≠ (fun _ => 0))
    (x y : Vec K d) (hx : H A a x = A i) (hy : H A b y = A i) :
    dot (A i) y < dot (A i) x := by
  have pb : 0 < b := by grind
  have nz : y ≠ fun _ => 0 := by
    intro z
    have h := linear A b 0 0 y y
    rw [show mix 0 0 y y = y by rw [z]; funext j; unfold mix; grind,hy] at h
    exact row (by rw [h]; funext j; unfold mix; grind)
  have e : dot (A i) y = cost A b y := by rw [dot_swap,← hy,form]
  have p := definite A b pb y nz
  have pos : 0 < sq y := by
    have := sq_nonneg y
    have := sq_zero y
    grind
  have l : cost A a y < cost A b y := by
    have := OrderedRing.mul_lt_mul_of_pos_right lt pos
    unfold cost
    grind
  have bd := (sharp A a pa i x hx).2.1 y
  rw [mv,e] at bd
  by_cases v : dot (A i) y < dot (A i) x
  · exact v
  have w := OrderedRing.mul_le_mul_of_nonneg_right
    (show dot (A i) x ≤ cost A b y by grind) (nonnegative A a (Std.le_of_lt pa) y)
  have k := OrderedRing.mul_lt_mul_of_pos_left l p
  grind

theorem ceiling (h D c t l : K) (pt : 0 ≤ t) (pl : 0 < l)
    (a : h ≤ D) (b : h ≤ t*c) :
    h ≤ t/(t+l)*(D+l*c) := by
  have y : 0 < t+l := by grind
  have f := OrderedRing.mul_le_mul_of_nonneg_left a pt
  have g := OrderedRing.mul_le_mul_of_nonneg_left b (Std.le_of_lt pl)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left y).mp
  rw [← Semiring.mul_assoc (t+l),CommSemiring.mul_comm (t+l) (t/(t+l)),
      Field.div_mul_cancel (by grind)]
  grind

theorem local_bound (A : Mat K n d) (i : Fin n) (t : K) (pos : 0 < t) :
    Bound A t i (sq (A i)/(sq (A i)+t)) := by
  intro x
  have p (j : Fin n) (_ : j ∈ List.finRange n) :
      0 ≤ mv A x j * mv A x j := by
    have := OrderedRing.sq_nonneg (a := mv A x j)
    grind
  have l : (mv A x i)^2 ≤ sq (mv A x) := by
    rw [Semiring.pow_two]
    exact Leverage.belowTotal _ _ p i (List.mem_finRange i)
  exact ceiling _ _ _ _ _ (sq_nonneg (A i)) pos l (Sensitivity.cauchy (A i) x)

theorem below_one (A : Mat K n d) (i : Fin n) (t : K) (pos : 0 < t)
    (y : Vec K d) (sol : H A t y = A i) :
    dot (A i) y ≤ sq (A i)/(sq (A i)+t) ∧ dot (A i) y < 1 := by
  have s := sq_nonneg (A i)
  have p : 0 < sq (A i)+t := by grind
  have lo : 0 ≤ sq (A i)/(sq (A i)+t) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  have hi : sq (A i)/(sq (A i)+t) < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  have u := (sharp _ _ pos _ _ sol).2.2 _ lo (local_bound _ _ t pos)
  exact ⟨u,Std.lt_of_le_of_lt u hi⟩

/-!
## Two examples of a change in resolution

For a fitted vector with coordinates a*x, y, …, y, the squared
energy of the augmented vector is the sum of independent terms
(a²+t)x² and (m+t)y². The first score reads the first term and
the score of any ordinary observation reads a single y².
-/

def table (a m t x y : K) := (a*x)^2 + m*y^2 + t*(x^2+y^2)

theorem regions (a m t : K) (pm : 0 < m) (pt : 0 < t) :
    let r := a^2/(a^2+t)
    let u := 1/(m+t)
    (∀ x y : K, (a*x)^2 ≤ r * table a m t x y ∧
      y^2 ≤ u * table a m t x y) ∧
    0 < table a m t 1 0 ∧ (a*1)^2 = r * table a m t 1 0 ∧
    0 < table a m t 0 1 ∧ 1 = u * table a m t 0 1 := by
  have ns := OrderedRing.sq_nonneg (a := a)
  have p : 0 < a^2+t := by grind
  have q : 0 < m+t := by grind
  have d (x y : K) : table a m t x y = (a^2+t)*x^2+(m+t)*y^2 := by
    unfold table
    grind
  dsimp only
  rw [d 1 0,d 0 1,show (a^2+t)*1^2+(m+t)*0^2 = a^2+t by grind,
    show (a^2+t)*0^2+(m+t)*1^2 = m+t by grind,
    Field.div_mul_cancel (by grind), Field.div_mul_cancel (by grind)]
  refine ⟨?_,p,by grind,q,rfl⟩
  intro x y
  rw [d]
  have left := OrderedRing.mul_nonneg (Std.le_of_lt p)
    (OrderedRing.sq_nonneg (a := x))
  have right := OrderedRing.mul_nonneg (Std.le_of_lt q)
    (OrderedRing.sq_nonneg (a := y))
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
    rw [← Semiring.mul_assoc (a^2+t),CommSemiring.mul_comm (a^2+t) (a^2/(a^2+t)),
      Field.div_mul_cancel (by grind)]
    have := OrderedRing.mul_nonneg ns right
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left q).mp
    rw [← Semiring.mul_assoc (m+t),CommSemiring.mul_comm (m+t) (1/(m+t)),
      Field.div_mul_cancel (by grind)]
    grind

theorem uniform_pair (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let a : K := 1/10
    let t : K := 1
    let m : K := 100
    let r := a^2/(a^2+t)
    let u := 1/(m+t)
    r = 1/101 ∧ u = 1/101 ∧ r + m*u = 1 ∧
    a^2/(a^2+0) = 1 ∧ 1/(m+0) = 1/100 := by
  dsimp only
  grind

theorem copies (m : Nat) (t : K) (pt : 0 < t) :
    let r := 1/((m:K)+t)
    let p := t/((m:K)+t)
    (∀ x : K, r*((m:K)*x^2+t*x^2) = x^2 ∧
      p*((m:K)*x^2+t*x^2) = t*x^2) ∧
    total (List.finRange m) (fun _ => r) = (m:K)/((m:K)+t) ∧
    total (List.finRange m) (fun _ => r) + p = 1 := by
  dsimp only
  have p := OrderedRing.natCast_nonneg (R := K) (a := m)
  have z : (m:K)+t ≠ 0 := by grind
  rw [Sensitivity.const_sum,List.length_finRange]
  have a := Field.div_mul_cancel (x := (1:K)) z
  have b := Field.div_mul_cancel (x := t) z
  have c := Field.div_mul_cancel (x := (m:K)) z
  have inv := Field.mul_inv_cancel z
  refine ⟨?_,by grind,by grind⟩
  intro x
  rw [show (m:K)*x^2+t*x^2 = ((m:K)+t)*x^2 by grind,
    ← Semiring.mul_assoc, a, ← Semiring.mul_assoc (t/((m:K)+t)), b]
  grind

/-!
## The inverse as a map

The next definitions select the unique solution for each right-hand
side. The proofs of linearity and symmetry use uniqueness and the
pairing identity. Define a data score by solving on that row and a
penalty score by solving on a coordinate vector. One finite summation
exchange gives the conservation law in arbitrary dimension. No square
root of the penalty is needed for this law.
-/

noncomputable def inv (A : Mat K n d) (t : K) (p : 0 < t) (b : Vec K d) :=
  Classical.choose (solve A t p b)

theorem inverse (A : Mat K n d) (t : K) (p : 0 < t) (b : Vec K d) :
    H A t (inv A t p b) = b := Classical.choose_spec (solve A t p b)

theorem inv_linear (A : Mat K n d) (t : K) (p : 0 < t) (a b : K)
    (x y : Vec K d) :
    inv A t p (mix a b x y) = mix a b (inv A t p x) (inv A t p y) := by
  apply unique A t p
  rw [inverse,linear,inverse,inverse]

theorem inv_sym (A : Mat K n d) (t : K) (p : 0 < t) (x y : Vec K d) :
    dot x (inv A t p y) = dot y (inv A t p x) := by
  have e := symmetric A t (inv A t p y) (inv A t p x)
  rw [inverse,inverse,dot_swap _ x,dot_swap _ y] at e
  exact e

noncomputable def score (A : Mat K n d) (t : K) (p : 0 < t) (i : Fin n) :=
  dot (A i) (inv A t p (A i))

noncomputable def penalty (A : Mat K n d) (t : K) (p : 0 < t) (j : Fin d) :=
  t * inv A t p (Sensitivity.axis j) j

theorem exact_score (A : Mat K n d) (t : K) (p : 0 < t) (i : Fin n) :
    0 ≤ score A t p i ∧ score A t p i < 1 ∧
    Bound A t i (score A t p i) ∧
    (∀ q, 0 ≤ q → Bound A t i q → score A t p i ≤ q) := by
  obtain ⟨lo,bd,best⟩ := sharp A t p i _ (inverse A t p (A i))
  exact ⟨lo,(below_one A i t p _ (inverse A t p (A i))).2,bd,best⟩

theorem versus_ordinary (A : Mat K n d) (U : Mat K n r) (h : Orthonormal U)
    (range : ∀ x, ∃ y, mv A x = mv U y)
    (t : K) (p : 0 < t) (i : Fin n) : score A t p i ≤ sq (U i) := by
  apply (exact_score A t p i).2.2.2 _ (sq_nonneg _)
  apply increase A i 0 t _ (Std.le_of_lt p) (sq_nonneg _)
  intro x
  obtain ⟨y,e⟩ := range x
  rw [cost,e]
  have := Sensitivity.visible U h i y
  simpa only [Semiring.zero_mul,Semiring.add_zero] using this

theorem resolve (A : Mat K n d) (t : K) (p : 0 < t) (i : Fin n) (j : Fin d) :
    inv A t p (A i) j = mv A (inv A t p (Sensitivity.axis j)) i := by
  rw [← Sensitivity.read_axis j (inv A t p (A i)),inv_sym]
  rfl

theorem balance (A : Mat K n d) (t : K) (p : 0 < t) :
    total (List.finRange n) (score A t p) +
      total (List.finRange d) (penalty A t p) = (d:K) := by
  unfold score dot
  rw [exchange,← total_add]
  have e (j : Fin d) :
      total (List.finRange n) (fun i => A i j * inv A t p (A i) j)
        + penalty A t p j = 1 := by
    simp only [resolve A t p]
    have v := congrFun (inverse A t p (Sensitivity.axis j)) j
    rw [H,mix,Sensitivity.axis] at v
    change mv (tr A) (mv A (inv A t p (Sensitivity.axis j))) j +
      penalty A t p j = 1
    unfold penalty Sensitivity.axis
    simp only [ite_true,Semiring.one_mul] at v
    exact v
  rw [funext e,Sensitivity.const_sum,List.length_finRange,Semiring.mul_one]

/-!
## Projecting onto the augmented design

The upper and lower blocks of a vector have different dimensions.
Keep them as a pair to avoid padding or reindexing. With c²=t the
map x ↦ (Ax,cx) is injective. Its orthogonal projector fixes every
vector of this form and has exactly the two types of diagonal entries
whose sum was just computed.
-/

abbrev Blocks (K : Type) (n d : Nat) := Vec K n × Vec K d

def embed (A : Mat K n d) (c : K) (x : Vec K d) : Blocks K n d :=
  (mv A x,fun j => c*x j)

def adjoint (A : Mat K n d) (c : K) (u : Blocks K n d) :=
  mix 1 c (mv (tr A) u.1) u.2

def block_dot (u v : Blocks K n d) := dot u.1 v.1 + dot u.2 v.2

def block_mix (a b : K) (x y : Blocks K n d) : Blocks K n d :=
  (mix a b x.1 y.1, mix a b x.2 y.2)

noncomputable def project (A : Mat K n d) (c t : K) (p : 0 < t)
    (u : Blocks K n d) : Blocks K n d :=
  embed A c (inv A t p (adjoint A c u))

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem adjoint_rule (A : Mat K n d) (c : K) (x : Vec K d)
    (u : Blocks K n d) :
    block_dot (embed A c x) u = dot x (adjoint A c u) := by
  have e : (fun i => c*x i) = mix c 0 x x := by
    funext i
    unfold mix
    grind
  simp only [block_dot,embed,adjoint,dot_mix,dot_adj,e]
  rw [dot_swap (mix c 0 x x),dot_mix,dot_swap u.2 x]
  grind

theorem project_linear (A : Mat K n d) (c t : K) (p : 0 < t)
    (a b : K) (u v : Blocks K n d) :
    project A c t p (block_mix a b u v) =
      block_mix a b (project A c t p u) (project A c t p v) := by
  have e : adjoint A c (block_mix a b u v) =
      mix a b (adjoint A c u) (adjoint A c v) := by
    simp only [adjoint,block_mix,mv_mix]
    funext i
    unfold mix
    grind
  unfold project
  rw [e,inv_linear]
  simp only [embed,block_mix,mv_mix,Prod.mk.injEq,true_and]
  funext i
  unfold mix
  grind

theorem fixes (A : Mat K n d) (c t : K) (p : 0 < t)
    (root : c^2 = t) (x : Vec K d) :
    project A c t p (embed A c x) = embed A c x := by
  unfold project
  apply congrArg (embed A c)
  apply unique A t p
  rw [inverse]
  funext i
  simp only [adjoint,embed,H,mix]
  grind

theorem idempotent (A : Mat K n d) (c t : K) (p : 0 < t)
    (root : c^2 = t) (u : Blocks K n d) :
    project A c t p (project A c t p u) = project A c t p u :=
  fixes A c t p root _

theorem orthogonal (A : Mat K n d) (c t : K) (p : 0 < t)
    (u v : Blocks K n d) :
    block_dot (project A c t p u) v = block_dot u (project A c t p v) := by
  have swap (x y : Blocks K n d) : block_dot x y = block_dot y x := by
    rw [block_dot,block_dot,dot_swap x.1,dot_swap x.2]
  rw [swap u,project,project,adjoint_rule,adjoint_rule,dot_swap,inv_sym,dot_swap]

theorem first_block (A : Mat K n d) (c t : K) (p : 0 < t) (i : Fin n) :
    (project A c t p (Sensitivity.axis i,fun _ => 0)).1 i = score A t p i := by
  have e : adjoint A c (Sensitivity.axis i,fun _ => 0) = A i := by
    simp only [adjoint,Sensitivity.axis_image]
    funext j
    unfold mix
    grind
  rw [project,e]
  rfl

theorem second_block (A : Mat K n d) (c t : K) (p : 0 < t) (root : c^2 = t)
    (j : Fin d) :
    (project A c t p (fun _ => 0,Sensitivity.axis j)).2 j = penalty A t p j := by
  have e : adjoint A c (fun _ => 0,Sensitivity.axis j) =
      mix c 0 (Sensitivity.axis j) (Sensitivity.axis j) := by
    funext i
    simp only [adjoint,mv,mix,dot_zero]
    grind
  rw [project,e,inv_linear]
  simp only [embed,mix,penalty]
  grind

/-!
## A spectral description on a supplied basis

Only the left singular directions are needed. Assume the columns of
U span the range of A, are orthonormal and diagonalize AAᵀ with
positive eigenvalues w. We derive the filtered diagonal and the
ordinary squared row norm in these coordinates. Existence of such
a basis is a separate spectral theorem.
-/

def Spectral (A : Mat K n d) (U : Mat K n r) (w : Vec K r) : Prop :=
  Orthonormal U ∧
  (∀ x, ∃ y, mv A x = mv U y) ∧
  (∀ j, 0 < w j ∧ ∀ i,
    mv A (mv (tr A) (tr U j)) i = w j * U i j)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem restore (A : Mat K n d) (U : Mat K n r) (w : Vec K r)
    (basis : Spectral A U w) (z : Vec K d) :
    mv U (mv (tr U) (mv A z)) = mv A z := by
  obtain ⟨v,e⟩ := basis.2.1 z
  rw [e,basis.1]

theorem filter_entry (A : Mat K n d) (U : Mat K n r) (w : Vec K r)
    (basis : Spectral A U w) (t : K) (p : 0 < t)
    (j : Fin r) (i : Fin n) :
    mv (tr U) (mv A (inv A t p (A i))) j = (w j/(w j+t))*U i j := by
  let u := tr U j
  let v := mv (tr A) u
  let z := inv A t p (A i)
  have eig : mv A v = mix (w j) 0 u u := by
    funext k
    have e : mv A v k = w j*u k := (basis.2.2 j).2 k
    rw [e,mix]
    grind
  have e : H A t v = mix (w j+t) 0 v v := by
    rw [H,eig,mv_mix]
    funext k
    unfold mix v
    grind
  have y := symmetric A t v z
  rw [e,dot_mix,show H A t z = A i from inverse A t p _,dot_swap v (A i)] at y
  have q : dot (A i) v = w j*U i j := (basis.2.2 j).2 i
  have b : dot z v = dot u (mv A z) := by
    rw [dot_swap u,dot_adj]
  have pos : 0 < w j+t := by have := (basis.2.2 j).1; grind
  have a := Field.div_mul_cancel (x := w j) (y := w j+t) (by grind)
  have l : dot u (mv A z) * (w j+t) = (w j/(w j+t))*U i j * (w j+t) := by
    rw [Semiring.mul_assoc (w j/(w j+t)),CommSemiring.mul_comm (U i j),
      ← Semiring.mul_assoc,a]
    grind
  have invW := Field.mul_inv_cancel (show w j+t ≠ 0 by grind)
  change dot u (mv A z) = _
  grind

theorem filtered (A : Mat K n d) (U : Mat K n r) (w : Vec K r)
    (basis : Spectral A U w) (t : K) (p : 0 < t)
    (i : Fin n) :
    score A t p i = total (List.finRange r)
      (fun j => (w j/(w j+t))*(U i j)^2) := by
  change mv A (inv A t p (A i)) i = _
  rw [← restore A U w basis]
  change total _ (fun j => U i j * mv (tr U) (mv A (inv A t p (A i))) j) = _
  congr 1
  funext j
  rw [filter_entry A U w basis]
  grind

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem row_power (A : Mat K n d) (U : Mat K n r) (w : Vec K r)
    (basis : Spectral A U w) (i : Fin n) :
    sq (A i) = total (List.finRange r) (fun j => w j*(U i j)^2) := by
  change mv A (A i) i = _
  rw [← restore A U w basis]
  change total _ (fun j => U i j * mv (tr U) (mv A (A i)) j) = _
  congr 1
  funext j
  have e : dot (tr U j) (mv A (A i)) = w j * U i j := by
    rw [dot_swap,dot_adj]
    exact (basis.2.2 j).2 i
  change U i j * dot (tr U j) (mv A (A i)) = _
  rw [e]
  grind

/-!
## Resolution bounds with no limiting operations

For an interval [a,b] of positive squared singular values the relative
gap between the ordinary and regularized scores is at most t/a.
At the opposite end, the relative gap between the squared row length
and t times the regularized score is at most b/t. All comparisons are
stated with denominators cleared, so zero rows also satisfy them.
-/

theorem row_cap (A : Mat K n d) (t : K) (p : 0 < t) (i : Fin n) :
    t*score A t p i ≤ sq (A i) := by
  have h := (below_one A i t p _ (inverse A t p (A i))).1
  change score A t p i ≤ _ at h
  have lo := (exact_score A t p i).1
  have ns := sq_nonneg (A i)
  have l := OrderedRing.mul_nonneg lo ns
  have m := OrderedRing.mul_le_mul_of_nonneg_right h
    (show 0 ≤ sq (A i)+t by grind)
  rw [Field.div_mul_cancel (by grind)] at m
  grind

theorem resolution (A : Mat K n d) (U : Mat K n r) (w : Vec K r)
    (basis : Spectral A U w) (t : K) (p : 0 < t)
    (i : Fin n) (a b : K) (pa : 0 < a) (pb : 0 ≤ b)
    (interval : ∀ j, a ≤ w j ∧ w j ≤ b) :
    let q := score A t p i
    0 ≤ sq (U i)-q ∧ a*(sq (U i)-q) ≤ t*sq (U i) ∧
    0 ≤ sq (A i)-t*q ∧ t*(sq (A i)-t*q) ≤ b*sq (A i) := by
  have s := versus_ordinary A U basis.1 basis.2.1 t p i
  have y := row_cap A t p i
  have small : a*sq (U i) ≤ (a+t)*score A t p i := by
    rw [filtered A U w basis,sq,dot,← total_scale,← total_scale]
    apply Leverage.totalLe
    intro j _
    have m := (weight t a (w j) (Std.le_of_lt p) pa (interval j).1).1
    have h := (basis.2.2 j).1
    have e : w j/(w j+t) = 1-t/(t+w j) := by
      have f := Field.div_mul_cancel (x := w j) (y := w j+t) (by grind)
      have g := Field.div_mul_cancel (x := t) (y := t+w j) (by grind)
      have := Field.mul_inv_cancel (show t+w j ≠ 0 by grind)
      grind
    have k := OrderedRing.mul_le_mul_of_nonneg_right m (show 0 ≤ t+a by grind)
    rw [Field.div_mul_cancel (by grind)] at k
    have l : a ≤ (a+t)*(w j/(w j+t)) := by rw [e]; grind
    have := OrderedRing.mul_le_mul_of_nonneg_right l
      (OrderedRing.sq_nonneg (a := U i j))
    grind
  have large : sq (A i) ≤ (b+t)*score A t p i := by
    rw [filtered A U w basis,row_power A U w basis,← total_scale]
    apply Leverage.totalLe
    intro j _
    have h := (basis.2.2 j).1
    have u : 0 < w j/(w j+t) := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right
        (show 0 < w j+t by grind)).mp
      rw [Field.div_mul_cancel (by grind)]
      grind
    have k := OrderedRing.mul_le_mul_of_nonneg_left
      (show w j+t ≤ b+t by have := (interval j).2; grind) (Std.le_of_lt u)
    rw [Field.div_mul_cancel (by grind)] at k
    have := OrderedRing.mul_le_mul_of_nonneg_right k
      (OrderedRing.sq_nonneg (a := U i j))
    grind
  have low := OrderedRing.mul_le_mul_of_nonneg_left s (Std.le_of_lt p)
  have hi := OrderedRing.mul_le_mul_of_nonneg_left y pb
  have m := OrderedRing.mul_le_mul_of_nonneg_left large (Std.le_of_lt p)
  dsimp only
  grind

/-- A basis-free continuity estimate. A small increase in the
penalty has relative effect bounded by its relative size. -/
theorem variation (A : Mat K n d) (i : Fin n) (a b : K)
    (pa : 0 < a) (pb : 0 < b) (le : a ≤ b) :
    score A b pb i ≤ score A a pa i ∧
    b*(score A a pa i - score A b pb i) ≤ (b-a)*score A a pa i := by
  obtain ⟨loA,_,bdA,bestA⟩ := exact_score A a pa i
  obtain ⟨loB,_,bdB,bestB⟩ := exact_score A b pb i
  refine ⟨bestB _ loA (increase A i a b _ le loA bdA),?_⟩
  let q := score A b pb i
  have p : 0 ≤ b*q/a := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pa).mp
    rw [Field.div_mul_cancel (by grind)]
    have := OrderedRing.mul_nonneg (Std.le_of_lt pb) loB
    unfold q
    grind
  have bd : Bound A a i (b*q/a) := by
    intro x
    have e : a*cost A b x ≤ b*cost A a x := by
      have := OrderedRing.mul_le_mul_of_nonneg_right le (sq_nonneg (mv A x))
      unfold cost
      grind
    have k := OrderedRing.mul_le_mul_of_nonneg_left e loB
    have u := OrderedRing.mul_le_mul_of_nonneg_left (bdB x) (Std.le_of_lt pa)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pa).mp
    rw [← Semiring.mul_assoc a,CommSemiring.mul_comm a (b*q/a),
      Field.div_mul_cancel (by grind)]
    unfold q
    grind
  have high := OrderedRing.mul_le_mul_of_nonneg_right (bestA _ p bd) (Std.le_of_lt pa)
  rw [Field.div_mul_cancel (by grind)] at high
  unfold q at high
  grind

/-!
## The replicated column as an actual design

All m data rows are the scalar one. We evaluate the normal matrix
on a generic vector before computing the diagonal of the projector.
When m is zero only the penalty block remains.
-/

def replicas (K : Type) [Field K] (m : Nat) : Mat K m 1 := fun _ _ => 1

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem on_column (m : Nat) (t : K) (x : Vec K 1) (j : Fin 1) :
    H (replicas K m) t x j = ((m:K)+t)*x 0 := by
  have e : j = 0 := by omega
  subst j
  change 1 * dot (tr (replicas K m) 0) (mv (replicas K m) x) + t*x 0 = _
  have row (i : Fin m) : mv (replicas K m) x i = x 0 := by
    rw [mv,one]; unfold replicas; grind
  rw [dot]
  simp only [row,tr,replicas,Semiring.one_mul,Sensitivity.const_sum,List.length_finRange]
  grind

theorem all_copies (m : Nat) (t : K) (p : 0 < t) :
    let A := replicas K m
    (∀ i, score A t p i = 1/((m:K)+t)) ∧
      total (List.finRange m) (score A t p) = (m:K)/((m:K)+t) ∧
      penalty A t p 0 = t/((m:K)+t) := by
  let A := replicas K m
  have q := OrderedRing.natCast_nonneg (R := K) (a := m)
  have nz : (m:K)+t ≠ 0 := by grind
  have input (v : Vec K 1) (e : v 0 = 1) : inv A t p v 0 = 1/((m:K)+t) := by
    have a := on_column m t (inv A t p v) 0
    rw [show replicas K m = A by rfl, inverse,e] at a
    have k := Field.div_mul_cancel (x := (1:K)) nz
    have := Field.mul_inv_cancel nz
    grind
  have each (i : Fin m) : score A t p i = 1/((m:K)+t) := by
    rw [score,one,input _ rfl]
    unfold A replicas
    grind
  refine ⟨each,?_,?_⟩
  · change total _ (score A t p) = _
    rw [funext each]
    exact (copies m t p).2.1
  · change penalty A t p 0 = _
    rw [penalty,input _ (by simp [Sensitivity.axis])]
    have a := Field.div_mul_cancel (x := (1:K)) nz
    have b := Field.div_mul_cancel (x := t) nz
    have := Field.mul_inv_cancel nz
    grind

/-- When every other row is orthogonal to this one, the local bound
is attained. This also handles a zero row. -/
theorem attain_ceiling (A : Mat K n d) (i : Fin n) (t : K) (p : 0 < t)
    (off : ∀ j, j ≠ i → dot (A j) (A i) = 0) :
    score A t p i = sq (A i)/(sq (A i)+t) := by
  have e : mv A (A i) = mix (sq (A i)) 0 (Sensitivity.axis i)
      (Sensitivity.axis i) := by
    funext j
    unfold mv mix Sensitivity.axis
    by_cases eq : i = j
    · subst j; unfold sq; grind
    · rw [off j (Ne.symm eq)]
      grind
  have u : H A t (A i) = mix (sq (A i)+t) 0 (A i) (A i) := by
    rw [H,e,mv_mix,Sensitivity.axis_image]
    funext j
    unfold mix
    grind
  have v := symmetric A t (A i) (inv A t p (A i))
  rw [u,inverse,dot_mix,dot_swap (inv A t p (A i)),← sq] at v
  have z : sq (A i)+t ≠ 0 := by have := sq_nonneg (A i); grind
  have k := Field.div_mul_cancel (x := sq (A i)) z
  have := Field.mul_inv_cancel z
  unfold score
  grind

end Ordered
end C26.Ridge
