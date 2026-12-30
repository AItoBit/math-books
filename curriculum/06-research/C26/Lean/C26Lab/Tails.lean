import C26Lab.Projection
import C26Lab.Ridge

set_option warningAsError true
namespace C26.Tails

open Std Lean.Grind C26.Fit
open C26.Sensitivity (const_sum axis axis_sq axis_image read_axis)
attribute [local instance] Semiring.natCast

variable {K Ω I : Type} [Field K] {m n d k : Nat}

/-! A single signed test. Fold the leading sign into the input coordinate a.
The other signs stay in the vector z. All formulas use squared norms. -/

def trial (L : K) (z : Vec K m) (a : K) (x : Vec K m) (b : K) :=
  L^2*(a-b)^2 + sq (sub x (mix b 0 z z))

def coefficient (L : K) (z : Vec K m) (a : K) (x : Vec K m) :=
  (L^2*a + dot z x)/(L^2+sq z)

def tilt (L : K) (z : Vec K m) (a : K) (x : Vec K m) :=
  trial L z a x (coefficient L z a x)

theorem sign_length (z : Vec K m) (signs : ∀ i, (z i)^2 = 1) :
    sq z = (m:K) := by
  have eq : (fun i => z i * z i) = fun _ => (1:K) := by
    funext i
    have := signs i
    grind
  rw [sq,dot,eq,const_sum,List.length_finRange,Semiring.mul_one]

theorem trial_form (L : K) (z : Vec K m) (a : K) (x : Vec K m) (b : K) :
    trial L z a x b = L^2*a^2 + sq x - 2*b*(L^2*a+dot z x) +
      (L^2+sq z)*b^2 := by
  rw [trial,expand,Leverage.combination,dot_mix,dot_swap x z]
  grind

theorem least_trial (L : K) (z : Vec K m) (a : K) (x : Vec K m)
    (nz : L^2+sq z ≠ 0) (q : K) :
    trial L z a x q = tilt L z a x +
      (L^2+sq z)*(q-coefficient L z a x)^2 := by
  rw [tilt,trial_form,trial_form]
  have e : coefficient L z a x * (L^2+sq z) = L^2*a+dot z x :=
    Field.div_mul_cancel nz
  grind

theorem deficit (L : K) (z : Vec K m) (a : K) (x : Vec K m)
    (nz : L^2+sq z ≠ 0) :
    L^2*(sq z+1)*(a^2+sq x) - (L^2+sq z)*tilt L z a x =
      L^2*(a+dot z x)^2 + (L^2-1)*(sq z*sq x-(dot z x)^2) := by
  rw [tilt,trial_form]
  have e : coefficient L z a x * (L^2+sq z) = L^2*a+dot z x :=
    Field.div_mul_cancel nz
  grind

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem exact_tilt (L : K) (z : Vec K m) (hL : 1 < L)
    (pos : 0 < sq z) :
    let r := L^2*(sq z+1)/(L^2+sq z)
    (∀ a x, tilt L z a x ≤ r*(a^2+sq x)) ∧
    0 < (-sq z)^2+sq z ∧ tilt L z (-sq z) z = r*((-sq z)^2+sq z) ∧
    (∀ x, dot z x = 0 → tilt L z 0 x = sq x) := by
  dsimp only
  have ls : 1 < L^2 := by
    have := OrderedRing.mul_pos (show 0 < L-1 by grind) (show 0 < L+1 by grind)
    grind
  have pd : 0 < L^2+sq z := by grind
  have nz : L^2+sq z ≠ 0 := by grind
  have r := Field.div_mul_cancel (x := L^2*(sq z+1)) nz
  refine ⟨?_,?_,?_,?_⟩
  · intro a x
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pd).mp
    rw [Semiring.mul_assoc _ (a^2+sq x),CommSemiring.mul_comm (a^2+sq x),← Semiring.mul_assoc,r]
    have := deficit L z a x nz
    have := OrderedRing.mul_nonneg (show 0 ≤ L^2-1 by grind)
      (show 0 ≤ sq z*sq x-(dot z x)^2 by have := Sensitivity.cauchy z x; grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ L^2 by grind)
      (OrderedRing.sq_nonneg (a := a+dot z x))
    grind
  · have := OrderedRing.sq_nonneg (a := -sq z)
    grind
  · have h := deficit L z (-sq z) z nz
    rw [show dot z z = sq z from rfl] at h
    have := Field.mul_inv_cancel nz
    grind
  · intro x hx
    have := least_trial L z 0 x nz 0
    have e : coefficient L z 0 x = 0 := by
      unfold coefficient
      rw [hx,Semiring.mul_zero,Semiring.add_zero,Field.div_eq_mul_inv,Semiring.zero_mul]
    rw [trial_form,e,hx] at this
    grind

theorem approach (A t ε : K) (p : 1 < A) (pt : 0 < t) (pe : 0 < ε)
    (threshold : t*(t+1) ≤ ε*A) :
    1 < A*(t+1)/(A+t) ∧
    t+1-A*(t+1)/(A+t) = t*(t+1)/(A+t) ∧
    t+1-A*(t+1)/(A+t) < ε := by
  have d : 0 < A+t := by grind
  have r := Field.div_mul_cancel (x := A*(t+1)) (y := A+t) (by grind)
  have u := Field.div_mul_cancel (x := t*(t+1)) (y := A+t) (by grind)
  refine ⟨?_,?_,?_⟩
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right d).mp
    rw [r]
    have := OrderedRing.mul_pos (show 0 < A-1 by grind) pt
    grind
  · have := Field.mul_inv_cancel (show A+t ≠ 0 by grind)
    grind
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right d).mp
    have := OrderedRing.mul_pos pe pt
    grind

theorem diagnostics (err corr : K) (ne : 0 ≤ err) (nc : 0 ≤ corr)
    (ratio : err^2 * (100^2+99) = 100^2*(99+1))
    (angle : corr^2 * (100^2+99) = 100^2) :
    9 < err ∧ 99/100 < corr := by
  rw [show (100:K)^2 = 10000 by grind] at angle
  have eq : (99:K)/100*100 = 99 := Field.div_mul_cancel (by grind)
  constructor
  · by_cases h : 9 < err
    · exact h
    have := OrderedRing.mul_nonneg (show 0 ≤ 9-err by grind) (show 0 ≤ 9+err by grind)
    grind
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show (0:K) < 100 by grind)).mp
    rw [eq]
    by_cases h : 99 < corr*100
    · exact h
    have := OrderedRing.mul_nonneg (show 0 ≤ 99-corr*100 by grind)
      (show 0 ≤ 99+corr*100 by grind)
    grind

/-! The leading block is already captured. Work on the tail in any
orthonormal coordinates, allowing an arbitrary retained frame Q. -/

theorem split_frame (Q : Mat K m k) (orth : Orthonormal Q) (x : Vec K m) :
    sq (residual Q x) = sq x - sq (mv (tr Q) x) := by
  have h := isometry Q orth (mv (tr Q) x) (mv (tr Q) x)
  rw [residual,expand,dot_swap x,dot_adj]
  unfold sq
  grind

theorem flat_spectral (Q : Mat K m k) (orth : Orthonormal Q) (a : K) (lt : k < m) :
    (∀ x, a^2*sq (residual Q x) ≤ a^2*sq x) ∧
    ∃ y, 0 < sq y ∧ a^2*sq (residual Q y) = a^2*sq y := by
  refine ⟨?_,?_⟩
  · intro x
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (OrderedRing.sq_nonneg (a := a))
    rw [split_frame Q orth]
    have := sq_nonneg (mv (tr Q) x)
    grind
  · have lin : Dimension.Linear (mv (tr Q)) := by
      intro b c x y j
      exact congrFun (mv_mix (tr Q) b c x y) j
    obtain ⟨y,⟨i,yi⟩,hy⟩ := Dimension.kernel (mv (tr Q)) lin lt
    have e : sq (mv (tr Q) y) = 0 := (sq_zero _).mpr (funext hy)
    have ny : sq y ≠ 0 := by
      intro z
      exact yi (congrFun ((sq_zero _).mp z) i)
    refine ⟨y,by have := sq_nonneg y; grind,?_⟩
    rw [split_frame Q orth,e]
    grind

theorem flat_frobenius (Q : Mat K m k) (orth : Orthonormal Q) (a : K) :
    total (List.finRange m) (fun i => a^2*sq (residual Q (axis i))) =
      ((m:K)-(k:K))*a^2 := by
  have e (i : Fin m) : sq (residual Q (axis i)) = 1 - sq (Q i) := by
    rw [split_frame Q orth,axis_sq,axis_image]
  simp only [e]
  rw [total_scale,Projection.diff _ (fun _ => (1:K)) (fun i => sq (Q i)),
    const_sum,List.length_finRange,Sensitivity.diagonal_sum Q orth]
  grind

end Order

/-! Full row rank is an explicit deterministic assumption. The row residual
is constructed from the solution of the Gram system, in reverse order. -/

def FullRows (W : Mat K k n) :=
  ∀ u, mv (tr W) u = (fun _ => 0) → u = fun _ => 0

def Column (W : Mat K k n) (j : Fin k) (h : Vec K n) :=
  mv W h = axis j ∧ ∃ u, mv (tr W) u = h

def Removed (W : Mat K k n) (j : Fin k) (w : Vec K n) :=
  (∃ β, β j = 0 ∧ w = sub (W j) (mv (tr W) β)) ∧
  (∀ i, j ≠ i → dot (W i) w = 0)

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem gram_column (W : Mat K k n) (rank : FullRows W) (j : Fin k) :
    ∃ h, Column W j h := by
  have kernel (u : Vec K k) (eq : Ridge.H (tr W) 0 u = fun _ => 0) :
      u = fun _ => 0 := by
    have c := Ridge.form (tr W) 0 u
    rw [eq,dot_zero,Ridge.cost,Semiring.zero_mul,Semiring.add_zero] at c
    exact rank _ ((sq_zero _).mp c.symm)
  obtain ⟨u,hu⟩ := Ridge.solve_injective (tr W) 0 kernel (axis j)
  refine ⟨mv (tr W) u,?_,u,rfl⟩
  unfold Ridge.H mix at hu
  simp only [Semiring.one_mul,Semiring.zero_mul,Semiring.add_zero] at hu
  exact hu

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem dot_column (W : Mat K k n) (j : Fin k) (u : Vec K k)
    (y : Vec K n) (eq : mv W y = axis j) :
    dot (mv (tr W) u) y = u j := by
  rw [dot_adj,show tr (tr W) = W from rfl,eq,dot_swap,read_axis]

theorem unique_minimum (W : Mat K k n) (j : Fin k)
    (h : Vec K n) (col : Column W j h) (y : Vec K n) (hy : mv W y = axis j) :
    sq y = sq h + sq (sub y h) ∧ sq h ≤ sq y ∧ (sq y = sq h ↔ y = h) := by
  obtain ⟨eq,u,rfl⟩ := col
  have e : sq (mv (tr W) u) = u j := dot_column W j u _ eq
  have f := expand y (mv (tr W) u)
  rw [dot_swap y,dot_column W j u _ hy] at f
  have := sq_nonneg (sub y (mv (tr W) u))
  have := sq_sub_zero y (mv (tr W) u)
  grind

theorem removed_reciprocal (W : Mat K k n) (j : Fin k)
    (h : Vec K n) (col : Column W j h) :
    ∃ w, Removed W j w ∧ 0 < sq w ∧ sq h = 1/sq w ∧
      h = mix (1/sq w) 0 w w := by
  obtain ⟨eq,u,rep⟩ := col
  have diag : sq h = u j := by
    have e := dot_column W j u h eq
    rw [rep] at e
    exact e
  have nz : sq h ≠ 0 := by
    intro z
    have p : dot (W j) h = 1 := by
      change mv W h j = 1
      rw [eq]
      simp [axis]
    rw [(sq_zero _).mp z,dot_zero] at p
    exact Field.zero_ne_one p
  let c := (sq h)⁻¹
  have one : sq h * c = 1 := Field.mul_inv_cancel nz
  let w := mix c 0 h h
  have prod : sq w * sq h = 1 := by
    unfold w
    rw [Leverage.combination]
    grind
  have nw : sq w ≠ 0 := by grind
  have reci : sq h = 1/sq w := by
    have := Field.mul_inv_cancel nw
    grind
  refine ⟨w,⟨?_,?_⟩,by have := sq_nonneg w; grind,reci,?_⟩
  · refine ⟨sub (axis j) (mix c 0 u u),?_,?_⟩
    · simp only [sub,axis,ite_true,mix]
      grind
    · rw [mv_sub,mv_mix,rep,axis_image]
      funext i
      unfold w sub
      grind
  · intro i hi
    have e : dot (W i) h = 0 := by
      change mv W h i = 0
      rw [eq]
      simp [axis,hi]
    rw [show w = mix c 0 h h from rfl,dot_mix,e]
    grind
  · rw [← reci]
    funext i
    unfold w mix
    grind

end Order

/-! A partial expectation relation. A value is used only when its
existence is supplied or follows by closure. No assumption that every
function has a finite expectation enters the argument. -/

structure Mean (Ω K : Type) [Field K] where
  reads : (Ω → K) → K → Prop
  const : ∀ a, reads (fun _ => a) a
  plus : ∀ {f g a b}, reads f a → reads g b → reads (fun ω => f ω + g ω) (a+b)
  scale : ∀ c {f a}, reads f a → reads (fun ω => c*f ω) (c*a)

theorem sum_mean (E : Mean Ω K) (xs : List I) (f : I → Ω → K)
    (g : I → K) (each : ∀ i, E.reads (f i) (g i)) :
    E.reads (fun ω => total xs (fun i => f i ω)) (total xs g) := by
  induction xs with
  | nil => exact E.const 0
  | cons i xs ih => exact E.plus (each i) ih

def Isotropic (E : Mean Ω K) (z : Ω → Vec K n) :=
  ∀ i j, E.reads (fun ω => z ω i*z ω j) (axis i j)

theorem first_pair (E : Mean Ω K) (z : Ω → Vec K n) (iso : Isotropic E z)
    (x : Vec K n) (i : Fin n) :
    E.reads (fun ω => z ω i*dot x (z ω)) (x i) := by
  have h := sum_mean E (List.finRange n) (fun j ω => x j*(z ω i*z ω j))
    (fun j => x j*axis i j) (fun j => E.scale (x j) (iso i j))
  have e (ω : Ω) :
      total (List.finRange n) (fun j => x j*(z ω i*z ω j)) = z ω i*dot x (z ω) := by
    rw [dot,← total_scale]
    congr 1
    funext j
    grind
  have b : total (List.finRange n) (fun j => x j*axis i j) = x i := by
    change dot x (axis i) = _
    rw [dot_swap,read_axis]
  simp only [e,b] at h
  exact h

theorem second_pair (E : Mean Ω K) (z : Ω → Vec K n) (iso : Isotropic E z)
    (x : Vec K n) :
    E.reads (fun ω => (dot x (z ω))^2) (sq x) := by
  have h := sum_mean E (List.finRange n) (fun i ω => x i*(z ω i*dot x (z ω)))
    (fun i => x i*x i) (fun i => E.scale (x i) (first_pair E z iso x i))
  have e (ω : Ω) :
      total (List.finRange n) (fun i => x i*(z ω i*dot x (z ω))) = (dot x (z ω))^2 := by
    rw [show (dot x (z ω))^2 = dot x (z ω)*dot x (z ω) by grind]
    conv => rhs; rhs; unfold dot
    rw [← total_scale]
    congr 1
    funext i
    grind
  simp only [e] at h
  exact h

def leakage (s : Vec K m) (Z : Mat K m n) (H : Mat K n k) : Mat K m k :=
  fun i j => s i * dot (tr H j) (Z i)

theorem conditional_energy (E : Mean Ω K) (Z : Ω → Mat K m n)
    (iso : ∀ i, Isotropic E (fun ω => Z ω i)) (s : Vec K m) (H : Mat K n k) :
    E.reads (fun ω => Projection.energy (leakage s (Z ω) H))
      (sq s * Projection.energy H) := by
  have row (i : Fin m) : E.reads (fun ω => sq (leakage s (Z ω) H i))
      (Projection.energy H * (s i*s i)) := by
    have h := sum_mean E (List.finRange k)
      (fun j ω => s i^2 * (dot (tr H j) (Z ω i))^2)
      (fun j => s i^2*sq (tr H j))
      (fun j => E.scale (s i^2) (second_pair E _ (iso i) (tr H j)))
    rw [total_scale] at h
    have e (j : Fin k) (ω : Ω) :
        s i^2 * (dot (tr H j) (Z ω i))^2 =
        leakage s (Z ω) H i j * leakage s (Z ω) H i j := by
      unfold leakage
      grind
    simp only [e] at h
    rw [Projection.columns H,CommSemiring.mul_comm,show s i*s i = s i^2 by grind]
    exact h
  have h := sum_mean E (List.finRange m)
    (fun i ω => sq (leakage s (Z ω) H i)) (fun i => Projection.energy H*(s i*s i)) row
  rw [total_scale,CommSemiring.mul_comm] at h
  exact h

/-! The analytic input needed for a column can be given in the form of
the recurrence obtained by integrating the density derivative. -/

def RadialLaw (E : Mean Ω K) (w : Ω → Vec K n) (ν : K) :=
  ∃ r, E.reads (fun ω => 1/sq (w ω)) r ∧ (ν-2)*r = 1

theorem inverse_energy (E : Mean Ω K) (H : Ω → Mat K n k)
    (w : Fin k → Ω → Vec K n) (p : K) (nz : p-1 ≠ 0)
    (recip : ∀ j ω, sq (tr (H ω) j) = 1/sq (w j ω))
    (law : ∀ j, RadialLaw E (w j) (p+1)) :
    E.reads (fun ω => Projection.energy (H ω)) ((k:K)/(p-1)) := by
  have one (j : Fin k) :
      E.reads (fun ω => sq (tr (H ω) j)) (1/(p-1)) := by
    obtain ⟨r,hr,eq⟩ := law j
    have q : r = 1/(p-1) := by
      have := Field.mul_inv_cancel nz
      grind
    rw [q] at hr
    simp only [recip]
    exact hr
  have h := sum_mean E (List.finRange k) (fun j ω => sq (tr (H ω) j))
    (fun _ => 1/(p-1)) one
  rw [const_sum,List.length_finRange,show (k:K)*(1/(p-1)) = (k:K)/(p-1) by grind] at h
  have e : (fun ω => Projection.energy (H ω)) =
      (fun ω => Projection.energy (tr (H ω))) := funext (fun ω => Projection.columns (H ω))
  rw [e]
  exact h

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Positive (E : Mean Ω K) :=
  ∀ {f g : Ω → K} {a b}, E.reads f a → E.reads g b → (∀ ω, f ω ≤ g ω) → a ≤ b

/-! A lower mass bound on dyadic shells gives a test for divergence.
Suppose the reciprocal has value at least 2^j on shell j, whose mass
is at least c/2^j. Only domination of finite sums is required. -/

theorem shell_obstruction (E : Mean Ω K) (mono : Positive E)
    (f : Ω → K) (test : Nat → Ω → K) (c : K) (pc : 0 < c)
    (shell : ∀ j, ∃ a, E.reads (test j) a ∧ c ≤ a)
    (below : ∀ n ω, total (List.range n) (fun j => test j ω) ≤ f ω)
    (growth : ∀ B : K, ∃ n : Nat, B < (n:K)) :
    ¬ ∃ b, E.reads f b := by
  rintro ⟨b,hb⟩
  obtain ⟨n,hn⟩ := growth (b/c)
  have large := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pc).mpr hn
  rw [Field.div_mul_cancel (by grind)] at large
  have acc (xs : List Nat) :
      ∃ a, E.reads (fun ω => total xs (fun j => test j ω)) a ∧ (xs.length:K)*c ≤ a := by
    induction xs with
    | nil =>
      refine ⟨0,E.const 0,?_⟩
      rw [List.length_nil,Semiring.natCast_zero]
      grind
    | cons j xs ih =>
      obtain ⟨a,ha,la⟩ := shell j
      obtain ⟨r,hr,lr⟩ := ih
      refine ⟨a+r,E.plus ha hr,?_⟩
      rw [List.length_cons,Semiring.natCast_succ]
      grind
  obtain ⟨r,hr,lr⟩ := acc (List.range n)
  rw [List.length_range] at lr
  have := mono hr hb (below n)
  grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem average_error {Ξ : Type} (F : Mean Ξ K) (E : Mean Ω K)
    (mf : Positive F) (me : Positive E)
    (H : Ξ → Mat K n k) (Z : Ξ → Ω → Mat K m n)
    (iso : ∀ ξ i, Isotropic E (fun ω => Z ξ ω i))
    (s : Vec K m) (base factor : K)
    (inv : F.reads (fun ξ => Projection.energy (H ξ)) factor)
    (R : Ξ → Ω → K) (r : Ξ → K) (a : K)
    (conditional : ∀ ξ, E.reads (R ξ) (r ξ)) (tower : F.reads r a)
    (pointwise : ∀ ξ ω, R ξ ω ≤ base + Projection.energy (leakage s (Z ξ ω) (H ξ))) :
    a ≤ base + sq s * factor := by
  apply mf tower (F.plus (F.const base) (F.scale (sq s) inv))
  intro ξ
  exact me (conditional ξ) (E.plus (E.const base)
    (conditional_energy E (Z ξ) (iso ξ) s (H ξ))) (pointwise ξ)

theorem width (m k p : K) (pm : 0 < m) (pp : 1 < p) :
    1+k/(p-1) ≤ 1+1/m ↔ m*k+1 ≤ p := by
  have d : 0 < p-1 := by grind
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right d,
      ← Field.IsOrdered.mul_le_mul_iff_of_pos_right pm]
  have e : (1+k/(p-1))*(p-1)*m = (p-1+k)*m := by
    have := Field.div_mul_cancel (x := k) (y := p-1) (by grind)
    grind
  have f : (1+1/m)*(p-1)*m = (m+1)*(p-1) := by
    have := Field.div_mul_cancel (x := (1:K)) (y := m) (by grind)
    grind
  rw [e,f]
  grind

theorem mean_square (E : Mean Ω K) (mono : Positive E)
    (x : Ω → K) (a b : K) (hx : E.reads x a)
    (hx2 : E.reads (fun ω => x ω^2) b) : a^2 ≤ b := by
  have h := E.plus hx2 (E.scale (-2*a) hx)
  have c := mono (E.const (-(a^2))) h (by
    intro ω
    have := OrderedRing.sq_nonneg (a := x ω-a)
    grind)
  grind

theorem two_scales (E : Mean Ω K) (mono : Positive E)
    (x : Ω → K) (a b t : K) (pt : 0 ≤ t)
    (hx : E.reads x a) (hx2 : E.reads (fun ω => x ω^2) b)
    (bound : 9*b ≤ 21*t^2) : 5*a ≤ 8*t ∧ (8:K)*9 < 21*5 := by
  have := mean_square E mono x a b hx hx2
  have := OrderedRing.sq_nonneg (a := t)
  refine ⟨Ridge.from_square _ _ (by grind) ?_,by grind⟩
  grind

def flag [DecidableLT K] (u x : K) : K := if u < x then 1 else 0

theorem markov [DecidableLT K] (E : Mean Ω K) (mono : Positive E)
    (x : Ω → K) (a u q : K) (pu : 0 < u) (nx : ∀ ω, 0 ≤ x ω)
    (hx : E.reads x a) (bound : a ≤ u)
    (prob : E.reads (fun ω => flag (5*u) (x ω)) q) :
    0 ≤ q ∧ 5*q ≤ 1 := by
  constructor
  · exact mono (E.const 0) prob (by intro ω; unfold flag; split <;> grind)
  · have t := mono (E.scale (5*u) prob) hx (by
      intro ω
      have := nx ω
      unfold flag
      split <;> grind)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pu).mp
    grind

theorem four_trials (a b c d all : K)
    (ha : 0 ≤ a ∧ 5*a ≤ 1) (hb : 0 ≤ b ∧ 5*b ≤ 1)
    (hc : 0 ≤ c ∧ 5*c ≤ 1) (hd : 0 ≤ d ∧ 5*d ≤ 1)
    (independent : all = a*b*c*d) : 625*all ≤ 1 := by
  have mul (x y : K) (hx : x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : x*y ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hx hy.1
    grind
  have e := mul (5*a) (5*b) ha.2 (by grind)
  have f := mul _ (5*c) e (by grind)
  have g := mul _ (5*d) f (by grind)
  rw [independent]
  grind

end Order

/-! Combine the column construction with the analytic input, on a
space of full-rank samples (for example, after deleting a null set). -/

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem mean_minimum (E : Mean Ω K) (W : Ω → Mat K k n)
    (rank : ∀ ω, FullRows (W ω)) (p : K) (hp : 1 < p)
    (radial : ∀ j w, (∀ ω, Removed (W ω) j (w ω)) → RadialLaw E w (p+1)) :
    ∃ H : Ω → Mat K n k, (∀ ω j, Column (W ω) j (tr (H ω) j)) ∧
      E.reads (fun ω => Projection.energy (H ω)) ((k:K)/(p-1)) := by
  let cols := fun ω j => Classical.choose (gram_column (W ω) (rank ω) j)
  let H := fun ω => tr (cols ω)
  have col (ω : Ω) (j : Fin k) : Column (W ω) j (tr (H ω) j) :=
    Classical.choose_spec (gram_column (W ω) (rank ω) j)
  let aux := fun j ω => removed_reciprocal (W ω) j _ (col ω j)
  let w := fun j ω => Classical.choose (aux j ω)
  refine ⟨H,col,inverse_energy E H w p (by grind) ?_ ?_⟩
  · intro j ω
    exact (Classical.choose_spec (aux j ω)).2.2.1
  · intro j
    exact radial j (w j) (fun ω => (Classical.choose_spec (aux j ω)).1)

/-! The top tail energy S is counted separately from the remaining
squared singular values xs. -/

def Decay [LE K] : K → List K → Prop
  | _, [] => True
  | s, x::xs => 4*x ≤ s ∧ Decay x xs

theorem stable_range (S : K) (xs : List K) (pos : 0 < S)
    (bounds : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ S) :
    1 ≤ (S+total xs id)/S ∧ (S+total xs id)/S ≤ (xs.length:K)+1 := by
  have e : 0 ≤ total xs id ∧ total xs id ≤ (xs.length:K)*S := by
    induction xs with
    | nil => rw [total,List.length_nil,Semiring.natCast_zero]; grind
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp bounds
      have := ih b
      rw [total,id,List.length_cons,Semiring.natCast_succ]
      grind
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp <;>
    rw [Field.div_mul_cancel (by grind)] <;> grind

theorem geometric (S : K) (xs : List K) (pos : 0 < S) (decay : Decay S xs)
    (nn : ∀ x ∈ xs, 0 ≤ x) :
    3*((S+total xs id)/S) ≤ 4 := by
  have aux (s : K) (ys : List K) (p : 0 ≤ s) (d : Decay s ys)
      (h : ∀ x ∈ ys, 0 ≤ x) : 3*total ys id ≤ s := by
    induction ys generalizing s with
    | nil => rw [total]; grind
    | cons x ys ih =>
      obtain ⟨px,hy⟩ := List.forall_mem_cons.mp h
      rw [Decay] at d
      have := ih x px d.2 hy
      rw [total,id]
      grind
  have := aux S xs (Std.le_of_lt pos) decay nn
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  rw [Semiring.mul_assoc,Field.div_mul_cancel (by grind)]
  grind

end Order

theorem flat_rank (S : K) (m : Nat) (nz : S ≠ 0) :
    total (List.finRange m) (fun _ => S)/S = (m:K) := by
  rw [const_sum,List.length_finRange]
  have := Field.mul_inv_cancel nz
  grind

theorem savings (S T k p : K) (ns : S ≠ 0) (np : p-1 ≠ 0) :
    S+T*(k/(p-1)) = S*(1+k*(T/S)/(p-1)) ∧
    (T+T*(k/(p-1)))*(p-1) = (S+T*(k/(p-1)))*(p-1)+(p-1)*(T-S) ∧
    (T+T*(k/(p-1)))*(p-1) = (p-1+k)*T := by
  have := Field.mul_inv_cancel ns
  have := Field.mul_inv_cancel np
  grind


/-! Reinsert the sign of the leading coordinate, then solve the
orthogonal projection problem for the actual sampled line. -/

theorem fold_sign (s u L b : K) (hs : s^2 = 1) (z x : Vec K m) :
    (L*u-b*(L*s))^2 + sq (sub x (mix b 0 z z)) = trial L z (s*u) x b ∧
    (s*u)^2 = u^2 ∧ s*(s*u) = u := by
  rw [trial]
  grind

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem projected_line (s u L : K) (hs : s^2 = 1) (z x : Vec K m)
    (nz : 0 < L^2+sq z) :
    let loss := fun b => (L*u-b*(L*s))^2 + sq (sub x (mix b 0 z z))
    (∀ b, tilt L z (s*u) x ≤ loss b) ∧
    loss (coefficient L z (s*u) x) = tilt L z (s*u) x := by
  dsimp only
  constructor
  · intro b
    rw [(fold_sign s u L b hs z x).1,least_trial L z _ x (by grind)]
    have := OrderedRing.mul_nonneg (Std.le_of_lt nz)
      (OrderedRing.sq_nonneg (a := b-coefficient L z (s*u) x))
    grind
  · exact (fold_sign s u L _ hs z x).1

theorem matrix_minimum (W : Mat K k n) (H V : Mat K n k)
    (cols : ∀ j, Column W j (tr H j))
    (other : ∀ j, mv W (tr V j) = axis j) :
    Projection.energy H ≤ Projection.energy V ∧
      (Projection.energy H = Projection.energy V ↔ H = V) := by
  have step (xs : List (Fin k)) :
      total xs (fun j => sq (tr H j)) ≤ total xs (fun j => sq (tr V j)) ∧
      (total xs (fun j => sq (tr H j)) = total xs (fun j => sq (tr V j)) →
        ∀ j ∈ xs, tr H j = tr V j) := by
    induction xs with
    | nil => simp only [total,List.not_mem_nil]; grind
    | cons j xs ih =>
      have c := unique_minimum W j _ (cols j) _ (other j)
      rw [total,total]
      refine ⟨by grind,?_⟩
      intro eq
      intro i hi
      rcases List.mem_cons.mp hi with e | m
      · subst i
        grind
      · exact ih.2 (by grind) i m
  constructor
  · rw [Projection.columns H,Projection.columns V]
    exact (step _).1
  · constructor
    · intro h
      rw [Projection.columns H,Projection.columns V] at h
      have f := (step _).2 h
      funext i j
      exact congrFun (f j (List.mem_finRange j)) i
    · intro h
      rw [h]

end Order

end C26.Tails
