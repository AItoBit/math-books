import C26Lab.Projection
import C26Lab.Slope

set_option warningAsError true

namespace C26.Powers

open Std Lean.Grind C26.Fit C26.Transfer C26.Sampling
open C26.Projection (project row_loss)
attribute [local instance] Semiring.natCast

/-!
# Chapter 35. From a powered range back to the original matrix

Squared lengths, energy moments and maxima have distinct roles. The
Rayleigh comparison below is pointwise. The spectral comparison takes
a maximizing direction for the original matrix. Its powered analogue
is needed only as an upper bound on all unit directions.
-/

variable {K I : Type} [Field K] {m n d r k w : Nat}

theorem pair (x y : K) :
    (x+y)^2 + (x-y)^2 = 2*(x^2+y^2) := by grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem averaged (x y : K) :
    ((x+y)/2)^2 + ((x-y)/2)^2 = (x^2+y^2)/2 ∧
    ((x+y)/2)^2 ≤ (x^2+y^2)/2 := by
  have h := OrderedRing.sq_nonneg (a := x-y)
  grind

theorem nat_nn (j : Nat) : 0 ≤ (j:K) := by
  induction j with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ j ih => rw [Semiring.natCast_succ]; grind

theorem pow_nn (x : K) (hx : 0 ≤ x) (j : Nat) : 0 ≤ x^j :=
  (Slope.powers x x hx (by grind) j).1

theorem tangent (x y : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : Nat) :
    ((j:K)+1)*y^j*x ≤ x^(j+1) + (j:K)*y^(j+1) := by
  induction j with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero,Semiring.pow_one]; grind
  | succ j ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_left ih hx
    have b := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (show (0:K) ≤ (j:K)+1 by have := nat_nn (K := K) j; grind)
        (pow_nn y hy j)) (OrderedRing.sq_nonneg (a := x-y))
    rw [Semiring.natCast_succ]
    simp only [Semiring.pow_succ] at a ⊢
    grind

theorem mean_nn (xs : List I) (p f : I → K)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hf : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ mean xs p f := by
  unfold mean
  induction xs with
  | nil => rw [total]; grind
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp hp
    obtain ⟨c,d⟩ := List.forall_mem_cons.mp hf
    rw [total]
    have := OrderedRing.mul_nonneg a c
    have := ih b d
    grind

/-- The missing mass can be placed at zero. We need no extra atom. -/
theorem moment (xs : List I) (p f : I → K)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hf : ∀ i ∈ xs, 0 ≤ f i)
    (mass : total xs p ≤ 1) (j : Nat) :
    (mean xs p f)^(j+1) ≤ mean xs p (fun i => f i ^(j+1)) := by
  let y := mean xs p f
  have hy : 0 ≤ y := mean_nn xs p f hp hf
  have h := mean_le xs p (fun i => ((j:K)+1)*y^j*f i)
    (fun i => f i^(j+1)+(j:K)*y^(j+1)) hp
    (fun i hi => tangent _ y (hf i hi) hy j)
  have e (c : K) : mean xs p (fun _ => c) = c * total xs p := by
    unfold mean
    rw [← total_scale]
    apply congrArg (total xs)
    funext i
    grind
  rw [mean_scale,mean_plus,e] at h
  have small := OrderedRing.mul_le_mul_of_nonneg_left mass
    (OrderedRing.mul_nonneg (nat_nn (K := K) j) (pow_nn y hy (j+1)))
  change y^(j+1) ≤ _
  rw [show mean xs p f = y from rfl] at h
  simp only [Semiring.pow_succ] at h small ⊢
  grind

theorem power_order (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : Nat) :
    a^(j+1) ≤ b^(j+1) ↔ a ≤ b := by
  refine ⟨?_, fun h => (Slope.powers a b ha h (j+1)).2⟩
  intro h
  by_cases t : a ≤ b
  · exact t
  have ba : b < a := by grind
  have pos : 0 < a^j := by
    have a0 : 0 < a := by grind
    clear h
    induction j with
    | zero => rw [Semiring.pow_zero]; grind
    | succ j ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih a0
  have p := (Slope.powers b a hb (by grind) j).2
  have u := OrderedRing.mul_le_mul_of_nonneg_right p hb
  have v := OrderedRing.mul_pos pos (show 0 < a-b by grind)
  simp only [Semiring.pow_succ] at h
  grind

theorem rooted (xs : List I) (p f : I → K)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hf : ∀ i ∈ xs, 0 ≤ f i)
    (mass : total xs p = 1) (j : Nat)
    (a b s F : K) (a0 : 0 ≤ a) (b0 : 0 < b) (s0 : 0 ≤ s)
    (tail : mean xs p (fun i => f i^(j+1)) ≤ s^(j+1)*F)
    (test : b^(j+1)*F ≤ a^(j+1)) :
    b*mean xs p f ≤ s*a := by
  have h := moment xs p f hp hf (by grind) j
  have b1 : 0 ≤ b := by grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left
    (Std.le_trans h tail) (pow_nn b b1 (j+1))
  have n' := OrderedRing.mul_le_mul_of_nonneg_left test (pow_nn s s0 (j+1))
  apply (power_order _ _ (OrderedRing.mul_nonneg b1 (mean_nn xs p f hp hf))
    (OrderedRing.mul_nonneg s0 a0) j).mp
  rw [CommSemiring.mul_pow,CommSemiring.mul_pow]
  grind

theorem decreasing (xs : List I) (f : I → K)
    (valid : ∀ i ∈ xs, 0 ≤ f i ∧ f i ≤ 1) (j : Nat) :
    total xs (fun i => f i ^ (j+2)) ≤ total xs (fun i => f i ^ (j+1)) ∧
    total xs (fun i => f i ^ (j+1)) ≤ total xs f := by
  have step (i : I) (hi : i ∈ xs) (t : Nat) : f i^(t+1) ≤ f i^t := by
    rw [Semiring.pow_succ]
    have z := OrderedRing.mul_le_mul_of_nonneg_left (valid i hi).2
      (pow_nn _ (valid i hi).1 t)
    grind
  have whole (t : Nat) :
      total xs (fun i => f i ^ (t+1)) ≤ total xs (fun i => f i ^ t) := by
    clear valid
    induction xs with
    | nil => simp only [total]; grind
    | cons i xs ih =>
      rw [total,total]
      have a := step i (by simp) t
      have b := ih (fun j hj => step j (by simp [hj]))
      grind
  refine ⟨whole (j+1),?_⟩
  induction j with
  | zero => simp only [Nat.zero_add, Semiring.pow_one]; grind
  | succ j ih => exact Std.le_trans (whole (j+1)) ih
end

/-! Diagonalization is supplied, but the power identity is derived. -/

def diag (s t : Vec K r) : Vec K r := fun j => s j*t j

structure System (A : Mat K n d) (U : Mat K n r)
    (V : Mat K d r) (s : Vec K r) : Prop where
  left : Orthonormal U
  right : Orthonormal V
  toRight : ∀ z, mv (tr A) z = mv V (diag s (mv (tr U) z))
  toLeft : ∀ y, mv A (mv V y) = mv U (diag s y)

def passes (A : Mat K n d) (z : Vec K n) : Nat → Vec K d
  | 0 => mv (tr A) z
  | j+1 => mv (tr A) (mv A (passes A z j))

theorem directions (A : Mat K n d) (U : Mat K n r)
    (V : Mat K d r) (s : Vec K r) (sys : System A U V s) (z : Vec K n) (q : Nat) :
    passes A z q = mv V (fun i => s i ^ (2*q+1) * mv (tr U) z i) := by
  induction q with
  | zero =>
    rw [passes,sys.toRight]
    simp only [Nat.mul_zero, Nat.zero_add, Semiring.pow_one]
    rfl
  | succ q ih =>
    rw [passes,ih,sys.toLeft,sys.toRight,sys.left]
    apply congrArg (mv V)
    funext i
    unfold diag
    rw [show 2*(q+1)+1 = (2*q+1)+1+1 by omega,
      Semiring.pow_succ,Semiring.pow_succ]
    grind

theorem interchange (x : K) (t : Nat) : (x^2)^t = (x^t)^2 := by
  rw [show x^2 = x*x by grind,CommSemiring.mul_pow]
  grind

theorem reading (A : Mat K n d) (U : Mat K n r)
    (V : Mat K d r) (s : Vec K r) (sys : System A U V s) (z : Vec K n) (q : Nat) :
    sq (passes A z q) =
      mean (List.finRange r) (fun i => (mv (tr U) z i)^2)
        (fun i => (s i ^ 2) ^ (2*q+1)) := by
  rw [directions A U V s sys,sq,isometry V sys.right,dot,mean]
  apply congrArg (total _)
  funext i
  rw [interchange (s i)]
  grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem residual (P : Mat K n k) (h : Orthonormal P)
    (z : Vec K n) (u : sq z = 1) :
    sq (sub z (project P z)) ≤ 1 := by
  have a := row_loss P h z
  have b := sq_nonneg (mv (tr P) z)
  grind

theorem rayleigh (A : Mat K n d) (U : Mat K n r)
    (V : Mat K d r) (s : Vec K r) (sys : System A U V s)
    (z : Vec K n) (unit : sq z ≤ 1) (q : Nat) :
    sq (mv (tr A) z) ^ (2*q+1) ≤ sq (passes A z q) := by
  have p := row_loss U sys.left z
  have b := sq_nonneg (sub z (project U z))
  have mass : total (List.finRange r) (fun i => (mv (tr U) z i)^2) ≤ 1 := by
    have eq : total (List.finRange r) (fun i => (mv (tr U) z i)^2) =
        sq (mv (tr U) z) := by
      unfold sq dot
      apply congrArg (total _)
      funext i
      grind
    rw [eq]
    grind
  have h := reading A U V s sys z 0
  simp only [passes,Nat.mul_zero,Nat.zero_add,Semiring.pow_one] at h
  rw [h,reading A U V s sys z q]
  exact moment _ _ (fun i => s i ^ 2) (fun _ _ => OrderedRing.sq_nonneg)
    (fun _ _ => OrderedRing.sq_nonneg) mass (2*q)

theorem spectral (A : Mat K n d) (U : Mat K n r)
    (V : Mat K d r) (s : Vec K r) (sys : System A U V s)
    (P : Mat K n k) (h : Orthonormal P) (q : Nat) (a b : K)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (attained : ∃ z, sq z = 1 ∧ sq (mv (tr A) (sub z (project P z))) = a^2)
    (bound : ∀ z, sq z = 1 → sq (passes A (sub z (project P z)) q) ≤ b^2) :
    a ^ (2*q+1) ≤ b := by
  obtain ⟨z,u,t⟩ := attained
  have p := rayleigh A U V s sys _ (residual P h z u) q
  rw [t,interchange a] at p
  exact (power_order _ _ (pow_nn a a0 (2*q+1)) b0 1).mp
    (Std.le_trans p (bound z u))
end

theorem products (q : Nat) : 256 ≤ (2:Nat)^(4*q+2) ↔ 2 ≤ q := by
  by_cases h : q < 2
  · have a : q = 0 ∨ q = 1 := by omega
    rcases a with rfl|rfl <;> decide
  · have b : (2:Nat)^8 ≤ 2^(4*q+2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    change (2:Nat)^8 ≤ 2^(4*q+2) ↔ 2 ≤ q
    omega

theorem scale_warning :
    (2:Nat)*9+1 = 19 ∧ (8:Nat)^(2*9+1) = 2^57 ∧ (2:Nat)^57 = 16*2^53 ∧
      1*2^53 < 1*(8:Nat)^(2*9+1) := by decide

/-! Equal ranges pass through a matrix, even with different column counts.
The relation below permits deleting dependent columns between passes. -/

def Same (X : Mat K n w) (Y : Mat K n k) :=
  ∀ v, (∃ t, mv X t = v) ↔ ∃ u, mv Y u = v

theorem through (S : Mat K m n) (X : Mat K n w) (Y : Mat K n k)
    (h : Same X Y) : Same (compose S X) (compose S Y) := by
  intro z
  simp only [compose_apply]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := (h (mv X t)).mp ⟨t,rfl⟩
    exact ⟨u, by rw [hu]⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨t,ht⟩ := (h (mv Y u)).mpr ⟨u,rfl⟩
    exact ⟨t, by rw [ht]⟩

def block (A : Mat K n d) (W : Mat K d w) : Nat → Mat K n w
  | 0 => compose A W
  | q+1 => compose A (compose (tr A) (block A W q))

theorem next (A : Mat K n d) (W : Mat K d w) (q : Nat)
    (X : Mat K n k) (Y : Mat K d r) (Z : Mat K n m)
    (old : Same X (block A W q)) (pass1 : Same Y (compose (tr A) X))
    (pass2 : Same Z (compose A Y)) : Same Z (block A W (q+1)) := by
  have a := through (tr A) _ _ old
  have b : Same Y (compose (tr A) (block A W q)) :=
    fun v => (pass1 v).trans (a v)
  exact fun v => (pass2 v).trans (through A _ _ b v)

def work : Nat → Nat
  | 0 => 1
  | j+1 => work j + 2

theorem passes_count (q : Nat) : work q + 1 = 2*q + 2 := by
  induction q with
  | zero => decide
  | succ j ih => rw [work]; omega

theorem minimum_work (q : Nat) :
    (256 ≤ (2:Nat)^(4*q+2) ↔ 6 ≤ work q + 1) ∧ work 2 + 1 = 6 := by
  rw [products, passes_count]
  exact ⟨by omega,by decide⟩

/-!
# Chapter 36. Chebyshev filters without inverse trigonometric functions

The three-term recurrence defines the polynomial. Eliminate the even
steps and divide the formal odd expression by its initial variable.
The resulting quotient is a polynomial in the squared argument.
-/

def T (x : K) : Nat → K
  | 0 => 1
  | 1 => x
  | j+2 => 2*x*T x (j+1) - T x j

def D (s : K) : Nat → K
  | 0 => 1
  | 1 => 4*s-3
  | j+2 => (4*s-2)*D s (j+1) - D s j

theorem recT (x : K) (j : Nat) : T x (j+2) = 2*x*T x (j+1) - T x j := by rw [T]

theorem recD (x : K) (j : Nat) : D x (j+2) = (4*x-2)*D x (j+1)-D x j := by rw [D]

theorem endpoint (j : Nat) : T (1:K) j = 1 ∧ T (1:K) (j+1) = 1 := by
  induction j with
  | zero => simp only [T]; grind
  | succ j ih =>
    refine ⟨ih.2,?_⟩
    rw [T,ih.2,ih.1]
    grind

theorem parity (x : K) (j : Nat) :
    T (-x) j = (-1)^j*T x j ∧ T (-x) (j+1) = (-1)^(j+1)*T x (j+1) := by
  induction j with
  | zero => simp only [T,Semiring.pow_zero]; grind
  | succ j ih =>
    refine ⟨ih.2,?_⟩
    rw [T,recT x j,ih.2,ih.1]
    simp only [Semiring.pow_succ]
    grind

theorem skip (x : K) (j : Nat) :
    T x (j+4) = (4*x^2-2)*T x (j+2) - T x j := by
  rw [T,recT x (j+1),recT x j]
  grind

theorem odd (x : K) (q : Nat) :
    T x (2*q+1) = x * D (x^2) q := by
  suffices ∀ j : Nat, T x (2*j+1) = x*D (x^2) j ∧
      T x (2*(j+1)+1) = x*D (x^2) (j+1) from (this q).1
  intro j
  induction j with
  | zero =>
    change T x 1 = x*D (x^2) 0 ∧ T x 3 = x*D (x^2) 1
    simp only [T,D]
    grind
  | succ j ih =>
    refine ⟨ih.2,?_⟩
    rw [show 2*(j+2)+1 = 2*j+1+4 by omega, skip,
      show 2*j+1+2=2*(j+1)+1 by omega,ih.1,ih.2,recD]
    grind

theorem invariant (x : K) (j : Nat) :
    (T x (j+1) - x*T x j)^2 + (1-x^2)*(T x j)^2 = 1-x^2 := by
  induction j with
  | zero => simp only [T]; grind
  | succ j ih => rw [T]; grind

theorem five :
    T (2:K) 0 = 1 ∧ T (2:K) 1 = 2 ∧ T (2:K) 2 = 7 ∧
    T (2:K) 3 = 26 ∧ T (2:K) 4 = 97 ∧ T (2:K) 5 = 362 ∧
    (2:K)^5 = 32 ∧ T (1:K) 5 = 1 := by
  have p := (endpoint (K := K) 5).1
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,p⟩ <;> try simp only [T]
  all_goals grind

def storage (width count : Nat) := (List.replicate (count+1) width).sum

theorem storage_cost (width q : Nat) : storage width q = (q+1)*width := by
  have h (t : Nat) : (List.replicate t width).sum = t*width := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul]
      omega
  exact h _

theorem capacity (q : Nat) :
    (storage 24 q ≤ 192 ↔ q ≤ 7) ∧ 24 ≤ 192 := by
  rw [storage_cost]
  omega

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem bounded (x : K) (j : Nat) (l : -1 ≤ x) (u : x ≤ 1) :
    (T x j)^2 ≤ 1 := by
  by_cases a : x = 1
  · rw [a,(endpoint _).1]; grind
  by_cases b : x = -1
  · rw [b,(parity 1 j).1,(endpoint _).1]
    have one : ((-1:K)^j)^2 = 1 := by
      induction j with
      | zero => rw [Semiring.pow_zero]; grind
      | succ j ih => rw [Semiring.pow_succ]; grind
    grind
  have t := OrderedRing.mul_pos (show (0:K) < 1-x by grind) (show (0:K) < 1+x by grind)
  have d : 0 < 1-x^2 := by grind
  have h := invariant x j
  have m := OrderedRing.sq_nonneg (a := T x (j+1) - x*T x j)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left d).mp
  grind

theorem increasing (x y : K) (hx : 1 ≤ x) (h : x ≤ y) (j : Nat) :
    1 ≤ D x j ∧ D x j ≤ D y j ∧
      0 ≤ D x (j+1)-D x j ∧ D x (j+1)-D x j ≤ D y (j+1)-D y j := by
  induction j with
  | zero => simp only [D]; grind
  | succ j ih =>
    have c : D x (j+1) ≤ D y (j+1) := by grind
    have d : 0 ≤ D x (j+1) := by grind
    have i := OrderedRing.mul_nonneg (show 0 ≤ x-1 by grind) d
    have p := OrderedRing.mul_le_mul_of_nonneg_right
      (show x-1 ≤ y-1 by grind) d
    have t := OrderedRing.mul_le_mul_of_nonneg_left c (show 0 ≤ y-1 by grind)
    rw [recD x j, recD y j]
    grind

theorem ratio (x y : K) (hx : 1 ≤ x) (h : x ≤ y) (q : Nat) :
    0 < T x (2*q+1) ∧ x ≤ T x (2*q+1) ∧
    y * T x (2*q+1) ≤ x * T y (2*q+1) := by
  have x0 : 0 ≤ x := by grind
  have a := (Slope.powers 1 x (by grind) hx 2).2
  have b := (Slope.powers x y x0 h 2).2
  have c := increasing _ _ (show 1 ≤ x^2 by grind) b q
  have d := OrderedRing.mul_le_mul_of_nonneg_left c.1 x0
  have f := OrderedRing.mul_le_mul_of_nonneg_left c.2.1
    (OrderedRing.mul_nonneg x0 (show 0 ≤ y by grind))
  rw [odd,odd]
  grind
end

/-!
A quantitative exterior bound needs no differentiation and no series
expansion. The tangent and multiplication laws for the exponential
suffice. The key is to take quarter steps before invoking the tangent.
-/

theorem exterior (a b t : K) (sum : a+b = 2*t) (prod : a*b = 1) (j : Nat) :
    2*T t j = a^j + b^j ∧ 2*T t (j+1) = a^(j+1) + b^(j+1) := by
  induction j with
  | zero =>
    rw [Semiring.pow_zero,Semiring.pow_zero,Semiring.pow_one,Semiring.pow_one,T,T]
    grind
  | succ j ih =>
    refine ⟨ih.2,?_⟩
    rw [recT]
    have p := ih.2
    simp only [Semiring.pow_succ] at p ⊢
    grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem quarters (a b v : K) (prod : a*b = 1)
    (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (apos : 1 ≤ a) (btop : b ≤ 1) (low : 1-v/4 ≤ b) :
    2 ≤ a^4 + b^4 ∧ a^4 + b^4 ≤ 2*(1+v^2) := by
  have b0 : 0 ≤ b := by grind
  have a0 : 0 ≤ a := by grind
  have upper : a ≤ 4/3 := by
    have p := OrderedRing.mul_le_mul_of_nonneg_left (show (3:K)/4 ≤ b by grind) a0
    grind
  have t := OrderedRing.mul_le_mul_of_nonneg_right
    (show 1-b ≤ v/4 by grind) (show 0 ≤ a+1 by grind)
  have s := OrderedRing.mul_le_mul_of_nonneg_left
    (show a+1 ≤ 7/3 by grind) (show 0 ≤ v/4 by grind)
  have h : a-b ≤ 7*v/12 := by
    have f : (1-b)*(a+1) = a-b := by grind
    grind
  have p := OrderedRing.mul_le_mul_of_nonneg_left
    (show a+b ≤ 7/3 by grind) (show 0 ≤ a-b by grind)
  have q := OrderedRing.mul_le_mul_of_nonneg_right h (show (0:K) ≤ 7/3 by grind)
  have m : a^2-b^2 ≤ 49*v/36 := by
    have f : (a-b)*(a+b) = a^2-b^2 := by grind
    grind
  have n : 0 ≤ a^2-b^2 := by
    have t := (Slope.powers b a b0 (by grind) 2).2
    grind
  have r := (Slope.powers _ _ n m 2).2
  have nn := OrderedRing.sq_nonneg (a := a^2-b^2)
  have z := OrderedRing.sq_nonneg (a := v)
  have eq : (a^2-b^2)^2 = a^4+b^4-2 := by grind
  rw [eq] at nn r
  have isq : (49*v/36)^2 = (2401*v^2)/1296 := by grind
  rw [isq] at r
  clear prod v0 v1 apos btop low b0 a0 upper t s h p q m n eq isq
  grind

def ch (E : Tilt.Exponential K) (v : K) := (E.val v + E.val (-v))/2

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem exp_pair (E : Tilt.Exponential K) (v : K) :
    E.val v * E.val (-v) = 1 := by
  rw [← E.add,show v + -v = 0 by grind,E.zero]

theorem four (E : Tilt.Exponential K) (v : K) :
    (E.val (v/4))^4 = E.val v := by
  have eq : v = ((v/4+v/4)+(v/4+v/4)) := by grind
  conv => rhs; rw [eq,E.add,E.add]
  grind

theorem small (E : Tilt.Exponential K) (v : K) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    1 ≤ ch E v ∧ ch E v ≤ 1+v^2 := by
  have p := Tilt.monotone E 0 (v/4) (by grind)
  have q := Tilt.monotone E (-(v/4)) 0 (by grind)
  have u := E.tangent (-(v/4))
  rw [E.zero] at p q
  have a := quarters _ _ v (exp_pair E (v/4)) v0 v1 p q (by grind)
  rw [show -(v/4) = (-v)/4 by grind,four,four] at a
  unfold ch
  grind

theorem growth (E : Tilt.Exponential K) (v : K) (j : Nat) :
    E.val ((j:K)*v) ≤ 2*T (ch E v) j := by
  have h := (exterior (E.val v) (E.val (-v)) (ch E v)
    (by unfold ch; grind) (exp_pair E v) j).1
  have z := pow_nn _ (Std.le_of_lt (E.positive (-v))) j
  rw [← Sensitivity.exp_power,h]
  grind

theorem attenuation (E : Tilt.Exponential K) (x v : K)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) (cut : 1+v^2 ≤ x) (q : Nat) :
    0 < T x (2*q+1) ∧
      x ≤ 2*(1+v^2)*E.val (-((↑(2*q+1 : Nat):K)*v))*T x (2*q+1) := by
  let a := (↑(2*q+1 : Nat):K)*v
  obtain ⟨l,u⟩ := small E v v0 v1
  have r := ratio _ _ l (Std.le_trans u cut) q
  have pos := (ratio x x (by grind) (by grind) q).1
  have g : E.val a ≤ 2*T (ch E v) (2*q+1) := growth E v _
  have p := OrderedRing.mul_le_mul_of_nonneg_left g (show 0 ≤ x by grind)
  have s := OrderedRing.mul_le_mul_of_nonneg_right u (Std.le_of_lt pos)
  have t : x*E.val a ≤ 2*(1+v^2)*T x (2*q+1) := by grind
  have f := OrderedRing.mul_le_mul_of_nonneg_right t
    (Std.le_of_lt (E.positive (-a)))
  have eq := exp_pair E a
  refine ⟨pos,?_⟩
  change x ≤ 2*(1+v^2)*E.val (-a)*T x (2*q+1)
  grind

theorem ratio_bound (E : Tilt.Exponential K) (s v x : K)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) (s0 : 0 < s)
    (cut : (1+v^2)*s ≤ x) (q : Nat) :
    0 < T (x/s) (2*q+1) ∧
      x / T (x/s) (2*q+1) ≤ 2*(1+v^2)*s*E.val (-((↑(2*q+1 : Nat):K)*v)) := by
  have h : x/s*s = x := Field.div_mul_cancel (by grind)
  have g : 1+v^2 ≤ x/s := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right s0).mp
    rw [h]
    exact cut
  have a := attenuation E _ v v0 v1 g q
  refine ⟨a.1,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right a.1).mp
  rw [Field.div_mul_cancel (by grind)]
  have b := OrderedRing.mul_le_mul_of_nonneg_right a.2 (Std.le_of_lt s0)
  grind

theorem root (correction δ y : K)
    (t : correction ≤ δ) (d : 0 ≤ δ) (n : 0 ≤ y)
    (s : y^2 = 1+correction) : y ≤ 1+δ := by
  apply (power_order _ _ n (show 0 ≤ 1+δ by grind) 1).mp
  have a := OrderedRing.sq_nonneg (a := δ)
  grind

theorem fraction (a b c y : K)
    (a0 : 0 ≤ a) (b0 : 0 < b) (budget : b*c ≤ a)
    (n : 0 ≤ y) (s : y^2 = 1+c) :
    b*b+a*b ≤ (b+a)*(b+a) ∧ b*y ≤ b+a := by
  have h : a/b*b = a := Field.div_mul_cancel (by grind)
  have t : c ≤ a/b := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right b0).mp
    rw [h]
    grind
  have d : 0 ≤ a/b := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right b0).mp
    rw [h,Semiring.zero_mul]
    exact a0
  have z := OrderedRing.mul_le_mul_of_nonneg_right (root c (a/b) y t d n s)
    (Std.le_of_lt b0)
  have p := OrderedRing.mul_nonneg a0 (Std.le_of_lt b0)
  have q := OrderedRing.sq_nonneg (a := a)
  grind

end

/-! Membership in every subspace containing the stored blocks.
Precomposing such a subspace with the Gram map advances the history by
one. No rank or nonbreakdown condition is needed. -/

def gram (A : Mat K n d) (x : Vec K n) := mv A (mv (tr A) x)

def Krylov (A : Mat K n d) (W : Mat K d w) (q : Nat) (z : Vec K n) :=
  ∀ F : Vec K n → Prop,
    (∀ x y a b, F x → F y → F (mix a b x y)) →
    (∀ i, i ≤ q → ∀ y, F (mv (block A W i) y)) → F z

theorem advance {A : Mat K n d} {W : Mat K d w} {q : Nat} {x : Vec K n}
    (h : Krylov A W q x) : Krylov A W (q+1) (gram A x) := by
  intro F closed has
  apply h (fun y => F (gram A y))
  · intro y z a b u v
    unfold gram
    rw [mv_mix,mv_mix]
    exact closed _ _ _ _ u v
  · intro i hi y
    have a := has (i+1) (by omega) y
    rw [block,compose_apply,compose_apply] at a
    exact a

theorem keep {A : Mat K n d} {W : Mat K d w} {q : Nat} {x : Vec K n}
    (h : Krylov A W q x) : Krylov A W (q+1) x := by
  intro F closed has
  exact h F closed (fun i hi => has i (by omega))

theorem blend {A : Mat K n d} {W : Mat K d w} {q : Nat} {x y : Vec K n}
    (a b : K) (p : Krylov A W q x) (t : Krylov A W q y) :
    Krylov A W q (mix a b x y) :=
  fun F closed has => closed x y a b (p F closed has) (t F closed has)

theorem action (A : Mat K n d) (U : Mat K n r) (V : Mat K d r)
    (s : Vec K r) (sys : System A U V s) (y : Vec K d) :
    mv A y = mv U (diag s (mv (tr V) y)) := by
  funext i
  rw [← Sensitivity.read_axis i (mv A y), ← Sensitivity.read_axis i (mv U _),
    dot_swap, dot_adj, sys.toRight, dot_swap, dot_adj, dot_swap _ (mv U _), dot_adj]
  unfold dot diag
  apply congrArg (total _)
  funext j
  grind

theorem gram_action (A : Mat K n d) (U : Mat K n r) (V : Mat K d r)
    (s : Vec K r) (sys : System A U V s) (y : Vec K r) :
    gram A (mv U y) = mv U (fun i => (s i)^2 * y i) := by
  rw [gram,sys.toRight,sys.left,sys.toLeft]
  apply congrArg (mv U)
  funext j
  unfold diag
  grind

def filtered (U : Mat K n r) (s c : Vec K r) (t : K) (q : Nat) :=
  mv U (fun i => T (s i/t) (2*q+1) * c i)

theorem start (U : Mat K n r) (s c : Vec K r) (t : K) :
    filtered U s c t 0 =
      mix t⁻¹ 0 (mv U (diag s c)) (mv U (diag s c)) := by
  rw [filtered,← mv_mix]
  apply congrArg (mv U)
  funext i
  change T (s i/t) 1 * c i = _
  rw [T,Field.div_eq_mul_inv]
  unfold mix diag
  grind

theorem first (A : Mat K n d) (U : Mat K n r) (V : Mat K d r)
    (s : Vec K r) (sys : System A U V s) (c : Vec K r) (t : K) :
    filtered U s c t 1 =
      mix (4*t⁻¹*t⁻¹) (-3) (gram A (filtered U s c t 0)) (filtered U s c t 0) := by
  unfold filtered
  rw [gram_action _ _ _ _ sys,← mv_mix]
  apply congrArg (mv U)
  funext i
  unfold mix
  simp only [T,Field.div_eq_mul_inv]
  grind

theorem forward (A : Mat K n d) (U : Mat K n r) (V : Mat K d r)
    (s : Vec K r) (sys : System A U V s) (c : Vec K r) (t : K) (q : Nat) :
    filtered U s c t (q+2) =
      mix 1 (-1)
        (mix (4*t⁻¹*t⁻¹) (-2) (gram A (filtered U s c t (q+1))) (filtered U s c t (q+1)))
        (filtered U s c t q) := by
  unfold filtered
  rw [gram_action _ _ _ _ sys,← mv_mix,← mv_mix]
  apply congrArg (mv U)
  funext i
  unfold mix
  rw [show 2*(q+2)+1 = 2*q+1+4 by omega,skip,
    show 2*q+1+2 = 2*(q+1)+1 by omega,Field.div_eq_mul_inv]
  grind

theorem history (A : Mat K n d) (U : Mat K n r) (V : Mat K d r)
    (s : Vec K r) (sys : System A U V s) (W : Mat K d w)
    (y : Vec K w) (t : K) (q : Nat) :
    Krylov A W q (filtered U s (mv (tr V) (mv W y)) t q) := by
  let c := mv (tr V) (mv W y)
  have seed : Krylov A W 0 (mv U (diag s c)) := by
    intro F closed has
    have z := has 0 (by decide) y
    rw [block,compose_apply,action _ _ _ _ sys] at z
    exact z
  have init : Krylov A W 0 (filtered U s c t 0) := by
    rw [start]
    exact blend _ _ seed seed
  suffices ∀ i, Krylov A W i (filtered U s c t i) ∧
      Krylov A W (i+1) (filtered U s c t (i+1)) from (this q).1
  intro i
  induction i with
  | zero =>
    refine ⟨init,?_⟩
    rw [first _ _ _ _ sys]
    exact blend _ _ (advance init) (keep init)
  | succ j ih =>
    refine ⟨ih.2,?_⟩
    rw [forward _ _ _ _ sys]
    exact blend _ _ (blend _ _ (advance ih.2) (keep ih.2)) (keep (keep ih.1))

/-!
## From the ratio to an error bound for the entire projected operator

Use a Boolean mask for the large coordinates and a second mask for the
leading coordinates. Padding the right inverse with zero columns makes
the three blocks visible without permuting coordinates. The norm of the
map to the tail enters as an upper bound on squared lengths.
-/

def onSet (b : Fin r → Bool) (x : Vec K r) : Vec K r :=
  fun i => if b i then x i else 0

def offSet (b : Fin r → Bool) (x : Vec K r) : Vec K r :=
  fun i => if b i then 0 else x i

theorem split (b : Fin r → Bool) (x : Vec K r) :
    sq (onSet b x) + sq (offSet b x) = sq x := by
  unfold sq dot
  rw [← total_add]
  apply congrArg (total _)
  funext i
  unfold onSet offSet
  cases b i <;> simp <;> grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sum_le (xs : List I) (f g : I → K) (h : ∀ i, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    rw [total,total]
    have a := h i
    grind

theorem coordinate (x y : Vec K r) (b : K)
    (h : ∀ i, (x i)^2 ≤ b * (y i)^2) : sq x ≤ b * sq y := by
  unfold sq dot
  rw [← total_scale]
  apply sum_le
  intro i
  have a := h i
  grind

theorem mixed (x y : Vec K r) (c : K) :
    c * sq (sub x y) ≤ (1+c) * (c * sq x + sq y) := by
  unfold sq dot
  rw [← total_scale,← total_scale,← total_add,← total_scale]
  apply sum_le
  intro i
  unfold sub
  have h := OrderedRing.sq_nonneg (a := c*x i + y i)
  grind

theorem combined (x y : Vec K r) (L c a b : K)
    (lc : 0 ≤ L) (cc : 0 ≤ c) (b0 : 0 ≤ b) (ab : a+b ≤ 1)
    (direct : sq x ≤ L*a) (leakage : sq y ≤ c*L*b) :
    sq (sub x y) ≤ (1+c)*L := by
  by_cases h : c = 0
  · subst c
    have z := sq_nonneg y
    have t := (sq_zero y).mp (by grind)
    rw [t,show sub x (fun _ => 0) = x by funext i; unfold sub; grind]
    have m := OrderedRing.mul_le_mul_of_nonneg_left ab lc
    have nb := OrderedRing.mul_nonneg lc b0
    grind
  have p := OrderedRing.mul_le_mul_of_nonneg_left direct cc
  have t := OrderedRing.mul_le_mul_of_nonneg_left ab (OrderedRing.mul_nonneg cc lc)
  have u : c * sq x + sq y ≤ c*L := by grind
  have w := OrderedRing.mul_le_mul_of_nonneg_left u (show 0 ≤ 1+c by grind)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < c by grind)).mp
  have m := mixed x y c
  grind

theorem nearest (P : Mat K n k) (ortho : Orthonormal P)
    (z v : Vec K n) (inRange : ∃ y, mv P y = v) :
    sq (sub z (project P z)) ≤ sq (sub z v) := by
  obtain ⟨y,rfl⟩ := inRange
  have fac : Factor P P (Projection.identityMatrix K k) := by
    intro x
    rw [Projection.identity_action]
  have a := projection _ _ _ fac ortho z y
  rw [loss,Projection.identity_action] at a
  have b := sq_nonneg (sub y (mv (tr P) z))
  rw [expand (mv P y) z,dot_swap] at a
  rw [expand z (mv P y)]
  change sq (Fit.residual P z) ≤ _
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem range_of_history (A : Mat K n d) (W : Mat K d w)
    (P : Mat K n k) (q : Nat)
    (has : ∀ i, i ≤ q → ∀ y, ∃ a, mv P a = mv (block A W i) y)
    (x : Vec K n) (h : Krylov A W q x) : ∃ a, mv P a = x := by
  apply h (fun z => ∃ a, mv P a = z) _ has
  rintro u v a b ⟨s,rfl⟩ ⟨t,rfl⟩
  exact ⟨mix a b s t,mv_mix _ _ _ _ _⟩

end

def trial (large : Fin r → Bool) (s f a : Vec K r) : Vec K r :=
  fun i => if large i then s i / f i * a i else 0

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem cancellation (large lead : Fin r → Bool)
    (inc : ∀ i, large i → lead i)
    (s f a : Vec K r) (C : Vec K r → Vec K r) (L e M : K)
    (norm : sq a ≤ 1)
    (high : ∀ i, large i → f i ≠ 0 ∧ (s i / f i)^2 ≤ e^2*L^2)
    (low : ∀ i, large i = false → (s i)^2 ≤ L^2)
    (tail : ∀ i, lead i = false → (f i)^2 ≤ 1)
    (right : ∀ u, (∀ i, lead i = false → u i = 0) → ∀ i, lead i → C u i = u i)
    (op : ∀ u, sq (offSet lead (C u)) ≤ M^2 * sq u) :
    sq (sub (diag s a) (diag f (C (trial large s f a)))) ≤ (1+M^2*e^2)*L^2 := by
  let u := trial large s f a
  let x := diag s (offSet large a)
  let y := diag f (offSet lead (C u))
  have pad : ∀ i, lead i = false → u i = 0 := by
    intro i h
    have t : large i = false := by have j := inc i; grind
    simp only [u,trial,t,Bool.false_eq_true,ite_false]
  have eq : sub (diag s a) (diag f (C u)) = sub x y := by
    funext i
    unfold x y sub diag offSet
    cases h : lead i with
    | false =>
      have t : large i = false := by have j := inc i; grind
      simp only [t,Bool.false_eq_true,ite_false]
    | true =>
      rw [right u pad i h]
      unfold u trial
      cases t : large i with
      | false => simp only [Bool.false_eq_true,ite_false,ite_true]
      | true =>
        simp only [ite_true]
        have a1 : s i / f i * f i = s i := Field.div_mul_cancel (high i t).1
        grind
  have direct : sq x ≤ L^2 * sq (offSet large a) := by
    apply coordinate
    intro i
    unfold x diag offSet
    cases h : large i with
    | true => simp only [ite_true]; grind
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [CommSemiring.mul_pow]
      exact OrderedRing.mul_le_mul_of_nonneg_right (low i h) OrderedRing.sq_nonneg
  have load : sq u ≤ (e^2*L^2) * sq (onSet large a) := by
    apply coordinate
    intro i
    unfold u trial onSet
    cases h : large i with
    | false => simp only [Bool.false_eq_true,ite_false]; grind
    | true =>
      simp only [ite_true]
      rw [CommSemiring.mul_pow]
      exact OrderedRing.mul_le_mul_of_nonneg_right (high i h).2 OrderedRing.sq_nonneg
  have filteredNorm : sq y ≤ 1 * sq (offSet lead (C u)) := by
    apply coordinate
    intro i
    unfold y diag offSet
    cases h : lead i with
    | true => simp only [ite_true]; grind
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [CommSemiring.mul_pow]
      exact OrderedRing.mul_le_mul_of_nonneg_right (tail i h) OrderedRing.sq_nonneg
  have leak : sq y ≤ M^2*e^2*L^2 * sq (onSet large a) := by
    have p := OrderedRing.mul_le_mul_of_nonneg_left load
      (OrderedRing.sq_nonneg (a := M))
    have m := op u
    grind
  have totalNorm : sq (offSet large a) + sq (onSet large a) ≤ 1 := by
    have h := split large a
    grind
  change sq (sub (diag s a) (diag f (C u))) ≤ _
  rw [eq]
  exact combined x y _ _ _ _ OrderedRing.sq_nonneg
    (OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg)
    (sq_nonneg _) totalNorm direct leak
end

def coords (V : Mat K d r) (W : Mat K d w) (H : Mat K w r)
    (u : Vec K r) := mv (tr V) (mv W (mv H u))

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem scaled (x y : K) (x0 : 0 ≤ x) (p : 0 < y) : 0 ≤ x/y := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  rw [Field.div_mul_cancel (by grind),Semiring.zero_mul]
  exact x0

theorem projected (E : Tilt.Exponential K)
    (A : Mat K n d) (U : Mat K n r) (V : Mat K d r)
    (s : Vec K r) (sys : System A U V s) (W : Mat K d w)
    (H : Mat K w r) (P : Mat K n k) (ortho : Orthonormal P) (q : Nat)
    (has : ∀ i, i ≤ q → ∀ y, ∃ a, mv P a = mv (block A W i) y)
    (t v M : K) (t0 : 0 < t) (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (large lead : Fin r → Bool) (inc : ∀ i, large i → lead i)
    (nonneg : ∀ i, 0 ≤ s i)
    (high : ∀ i, large i → (1+v^2)*t ≤ s i)
    (low : ∀ i, large i = false → s i ≤ (1+v^2)*t)
    (tail : ∀ i, lead i = false → s i ≤ t)
    (right : ∀ u, (∀ i, lead i = false → u i = 0) →
      ∀ i, lead i → coords V W H u i = u i)
    (op : ∀ u, sq (offSet lead (coords V W H u)) ≤ M^2 * sq u)
    (z : Vec K d) (unit : sq z = 1) :
    sq (sub (mv A z) (project P (mv A z))) ≤
      (1+4*E.val (-2*(↑(2*q+1 : Nat):K)*v)*M^2)*((1+v^2)*t)^2 := by
  let L := (1+v^2)*t
  let a := mv (tr V) z
  let f := fun i => T (s i/t) (2*q+1)
  let u := trial large s f a
  let m := (↑(2*q+1 : Nat):K)*v
  let e := 2*E.val (-m)
  have top : ∀ i, large i → f i ≠ 0 ∧ (s i / f i)^2 ≤ e^2*L^2 := by
    intro i hi
    have r' := ratio_bound E t v (s i) v0 v1 t0 (high i hi) q
    have p : 0 < f i := r'.1
    have q' : s i / f i ≤ e*L := by
      have b : s i / f i ≤ 2*(1+v^2)*t*E.val (-m) := r'.2
      unfold e L
      grind
    refine ⟨by grind,?_⟩
    rw [← CommSemiring.mul_pow]
    exact (Slope.powers _ _ (scaled _ _ (nonneg i) p) q' 2).2
  have bottom : ∀ i, lead i = false → (f i)^2 ≤ 1 := by
    intro i hi
    have p := scaled _ _ (nonneg i) t0
    apply bounded _ _ (by grind)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right t0).mp
    rw [Field.div_mul_cancel (by grind),Semiring.one_mul]
    exact tail i hi
  have norm : sq a ≤ 1 := by
    have h := row_loss V sys.right z
    have p := sq_nonneg (sub z (project V z))
    unfold a
    grind
  have estimate := cancellation large lead inc s f a (coords V W H) L e M norm top
    (fun i hi => (Slope.powers _ _ (nonneg i) (low i hi) 2).2) bottom right op
  have inRange := range_of_history A W P q has _ (history A U V s sys W (mv H u) t q)
  have near := nearest P ortho (mv A z) _ inRange
  apply Std.le_trans near
  change sq (sub (mv A z) (mv U (diag f (coords V W H u)))) ≤ _
  rw [action _ _ _ _ sys,← mv_sub,sq,isometry U sys.left]
  have eq : E.val (-2*(↑(2*q+1 : Nat):K)*v) = E.val (-m)*E.val (-m) := by
    rw [← E.add]
    unfold m
    congr 1
    grind
  have factor : 1+4*E.val (-2*(↑(2*q+1 : Nat):K)*v)*M^2 = 1+M^2*e^2 := by
    rw [eq]
    unfold e
    grind
  rw [factor]
  exact estimate

theorem quotient_example :
    D (4:K) 0 = 1 ∧ D (4:K) 1 = 13 ∧ D (4:K) 2 = 181 ∧
      D (4:K) 1 - D (4:K) 0 = 12 ∧ D (4:K) 2 - D (4:K) 1 = 168 ∧
      2 / T (2:K) 5 = 1 / 181 ∧ (2:K) / 2^5 = 1/16 ∧ (1:K)/181 < 1/16 := by
  obtain ⟨_,_,_,_,_,h,_,_⟩ := five (K := K)
  rw [h]
  simp only [D]
  grind

end
end C26.Powers
