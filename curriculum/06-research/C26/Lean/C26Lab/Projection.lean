import C26Lab.Sensitivity
import C26Lab.Sampling
import C26Lab.Transfer

set_option warningAsError true

namespace C26.Projection

open Std Lean.Grind C26.Fit
open C26.Sensitivity (const_sum axis axis_sq axis_image read_axis)
attribute [local instance] Semiring.natCast

/-!
# Chapter 29. The scale and the normalized rows

The variables t are squared singular values. Rather than counting
values above a cutoff, we sum each fraction and use separate estimates
on two lists. Permutation of the list does not affect a sum. Only the
later extremal cost argument requires ordering the two parts.

For the connection to a matrix, work in supplied right singular
coordinates. The column energies of the normalized matrix are then
t/(t+λ). We assume these column data, without invoking an existence
result for a singular value decomposition.
-/

variable {K I J : Type} [Field K] {m n d k : Nat}

theorem joined (xs ys : List I) (f : I → K) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => rw [List.nil_append,total]; grind
  | cons i xs ih =>
    rw [List.cons_append,total,total,ih]
    grind

theorem reindex (xs ys : List I) (f : I → K) (p : xs.Perm ys) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [total,total,h]
  | swap => simp only [total]; grind
  | trans _ _ h k' => exact h.trans k'

theorem mapped (xs : List I) (f : I → J) (g : J → K) :
    total (xs.map f) g = total xs (fun i => g (f i)) := by
  induction xs <;> simp only [List.map_cons,List.map_nil,total, *]

theorem diff (xs : List I) (f g : I → K) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs <;> simp only [total] <;> grind

def energy (A : Mat K n d) := total (List.finRange n) (fun i => sq (A i))

theorem columns (A : Mat K n d) : energy A = energy (tr A) :=
  exchange (List.finRange n) (List.finRange d) (fun i j => A i j * A i j)

def part (l t : K) := t / (t+l)
def effective (l : K) (ts : List K) := total ts (part l)
def traceList (ts : List K) := total ts id

theorem data_scores (A : Mat K n d) (t : Fin d → K) (l : K)
    (h : ∀ j, sq (tr A j) = part l (t j)) :
    energy A = effective l ((List.finRange d).map t) := by
  rw [columns,energy,effective,mapped]
  simp only [h]

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem one_value (t l : K) (t0 : 0 ≤ t) (l0 : 0 < l) :
    0 ≤ part l t ∧ part l t ≤ 1 ∧ l*part l t ≤ t := by
  have pos : 0 < t+l := by grind
  have e : part l t*(t+l) = t := Field.div_mul_cancel (by grind)
  have sq := OrderedRing.sq_nonneg (a := t)
  refine ⟨?_,?_,?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
    rw [Semiring.zero_mul,e]
    exact t0
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
    rw [Semiring.one_mul,e]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
    rw [Semiring.mul_assoc,e]
    grind

theorem rank_energy (ts : List K) (l : K) (l0 : 0 < l)
    (nn : ∀ t ∈ ts, 0 ≤ t) :
    0 ≤ effective l ts ∧ effective l ts ≤ (ts.length:K) ∧
    l*effective l ts ≤ traceList ts := by
  unfold effective traceList
  induction ts with
  | nil => simp only [total,List.length_nil,Semiring.natCast_zero]; grind
  | cons t ts ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp nn
    have := ih b
    have := one_value t l a l0
    rw [total,total,List.length_cons,Semiring.natCast_succ]
    simp only [id]
    grind

theorem positive_rank [DecidableLT K] (ts : List K) (l : K) (l0 : 0 < l)
    (nn : ∀ t ∈ ts, 0 ≤ t) :
    effective l ts ≤ ((ts.filter (fun t => decide (0 < t))).length:K) := by
  unfold effective
  induction ts with
  | nil => simp only [total,List.filter_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons t ts ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp nn
    have h := ih b
    rw [total,List.filter_cons]
    by_cases u : 0 < t
    · simp only [decide_eq_true u,ite_true,List.length_cons,Semiring.natCast_succ]
      have := one_value t l a l0
      grind
    · simp only [decide_eq_false u,Bool.false_eq_true,ite_false]
      have z : t = 0 := by grind
      rw [z,part,Field.div_eq_mul_inv,Semiring.zero_mul]
      grind

theorem head_tail (us vs : List K) (l : K) (l0 : 0 < l)
    (hu : ∀ t ∈ us, 0 ≤ t) (hv : ∀ t ∈ vs, 0 ≤ t) :
    effective l (us ++ vs) ≤ (us.length:K) + traceList vs / l := by
  have a := (rank_energy us l l0 hu).2.1
  have b := (rank_energy vs l l0 hv).2.2
  have c : effective l vs ≤ traceList vs / l := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right l0).mp
    rw [Field.div_mul_cancel (by grind),CommSemiring.mul_comm]
    exact b
  have d : effective l (us ++ vs) = effective l us + effective l vs := joined _ _ _
  grind

theorem scaled (us vs : List K) (E c : K) (h : 0 < us.length) (e : 0 < E)
    (tail : traceList vs ≤ c*E)
    (hu : ∀ t ∈ us, 0 ≤ t) (hv : ∀ t ∈ vs, 0 ≤ t) :
    effective (E/us.length) (us ++ vs) ≤ (1+c)*(us.length:K) := by
  have a := Fourth.cast_positive K _ h
  have b : E/us.length*(us.length:K) = E := Field.div_mul_cancel (by grind)
  have q := Tilt.positive (E/us.length) (us.length:K) (by rw [b]; exact e) a
  have estimate := head_tail us vs _ q hu hv
  have last : traceList vs / (E/us.length) ≤ c*(us.length:K) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right q).mp
    rw [Field.div_mul_cancel (by grind),Semiring.mul_assoc,CommSemiring.mul_comm _ (E/us.length),b]
    exact tail
  grind

theorem coarse (us vs : List K) (E : K) (h : 0 < us.length) (e : 0 < E)
    (tail : traceList vs ≤ 2*E)
    (hu : ∀ t ∈ us, 0 ≤ t) (hv : ∀ t ∈ vs, 0 ≤ t) :
    effective (E/us.length) (us ++ vs) ≤ 3*(us.length:K) := by
  have := scaled us vs E 2 h e tail hu hv
  grind

theorem exact_scale (us vs : List K) (h : 0 < us.length) (e : 0 < traceList vs)
    (hu : ∀ t ∈ us, 0 ≤ t) (hv : ∀ t ∈ vs, 0 ≤ t) :
    effective (traceList vs/us.length) (us ++ vs) ≤ 2*(us.length:K) := by
  have := scaled us vs (traceList vs) 1 h e (by grind) hu hv
  grind

/-!
## Paying for a fixed penalty in every summand

Use the positive-score support as the list of labels. Each row is
represented in normalized coordinates. The identity between data and
penalty energies is the input supplied by changing coordinates. The
matrix concentration theorem remains an external result.
-/

def score (v : I → Vec K d) (i : I) := sq (v i)
def rate (v : I → Vec K d) (D : K) (i : I) := score v i / D
def data (xs : List I) (v : I → Vec K d) (x : Vec K d) :=
  total xs (fun i => (dot (v i) x)^2)

def sample (v : I → Vec K d) (D : K) (L : Vec K d → K) (i : I) (x : Vec K d) :=
  (dot (v i) x)^2 / rate v D i + L x

theorem normalizer (xs : List I) (v : I → Vec K d) (D : K)
    (hD : 0 < D) (sum : total xs (score v) = D) :
    total xs (rate v D) = 1 := by
  have e : rate v D = fun i => D⁻¹*score v i := by
    funext i
    rw [rate,Field.div_eq_mul_inv,CommSemiring.mul_comm]
  rw [e,total_scale,sum,CommSemiring.mul_comm,Field.mul_inv_cancel (by grind)]

theorem rate_pos (v : I → Vec K d) (D : K) (hD : 0 < D) (i : I)
    (active : 0 < score v i) :
    0 < rate v D i ∧ rate v D i * D = score v i := by
  have e : rate v D i * D = score v i := Field.div_mul_cancel (by grind)
  exact ⟨Tilt.positive _ _ (by rw [e]; exact active) hD,e⟩

theorem isotropic (xs : List I) (v : I → Vec K d) (D : K)
    (L : Vec K d → K) (hD : 0 < D) (sum : total xs (score v) = D)
    (active : ∀ i ∈ xs, 0 < score v i)
    (norm : ∀ x, data xs v x + L x = sq x) (x : Vec K d) :
    Sampling.mean xs (rate v D) (fun i => sample v D L i x) = sq x := by
  unfold sample
  rw [Sampling.mean_plus,Sampling.mean_const _ _ (normalizer _ _ _ hD sum),← norm x]
  apply congrArg (· + L x)
  apply Sampling.support_eq
  intro i hi
  have hp := (rate_pos v D hD i (active i hi)).1
  rw [CommSemiring.mul_comm,Field.div_mul_cancel (by grind)]

theorem bounded (v : I → Vec K d) (D : K) (L : Vec K d → K)
    (hD : 0 < D) (i : I) (active : 0 < score v i)
    (bound : ∀ x, 0 ≤ L x ∧ L x ≤ sq x) (x : Vec K d) :
    0 ≤ sample v D L i x ∧ sample v D L i x ≤ (D+1)*sq x := by
  obtain ⟨p,ratio⟩ := rate_pos v D hD i active
  have c := Sensitivity.cauchy (v i) x
  change _ ≤ score v i * sq x at c
  let f := (dot (v i) x)^2 / rate v D i
  have t : f * rate v D i = (dot (v i) x)^2 := Field.div_mul_cancel (by grind)
  have lo : 0 ≤ f := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    rw [t,Semiring.zero_mul]
    exact OrderedRing.sq_nonneg
  have hi : f ≤ D*sq x := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    rw [t,CommSemiring.mul_comm _ (rate v D i),← Semiring.mul_assoc,ratio]
    exact c
  have a := bound x
  change 0 ≤ f+L x ∧ f+L x ≤ _
  grind

theorem vanishing (xs : List I) (v : I → Vec K d)
    (h : total xs (score v) = 0) : ∀ i ∈ xs, v i = (fun _ => 0) := by
  intro i hi
  have lo := sq_nonneg (v i)
  have upper := Leverage.belowTotal xs (score v) (fun j _ => sq_nonneg (v j)) i hi
  rw [h,score] at upper
  exact (sq_zero _).mp (by grind)

/-!
## The exact error region

Band e f g means that g is between (1−e)f and (1+e)f. The penalty
in both arguments is the same. No sign assumption is needed to
establish the equivalence.
-/
open Transfer (Band)

theorem discrepancy (f g p e : K) :
    Band e (f+p) (g+p) ↔ g-f ≤ e*(f+p) ∧ f-g ≤ e*(f+p) := by
  unfold Band
  grind

theorem quarter (f g p : K) :
    Band (1/4) (f+p) (g+p) ↔ 4*(g-f) ≤ f+p ∧ 4*(f-g) ≤ f+p := by
  rw [discrepancy]
  grind

theorem hidden (f p : K) (hf : 0 ≤ f) :
    Band (1/4) (f+p) (0+p) ↔ 3*f ≤ p := by
  rw [quarter]
  grind

theorem path (f g q : I → K) (a b e : K) (h : a ≤ b) (ee : 0 ≤ e)
    (penalty : ∀ i, 0 ≤ q i)
    (start : ∀ i, Band e (f i+a*q i) (g i+a*q i)) :
    ∀ i, Band e (f i+b*q i) (g i+b*q i) := by
  intro i
  have x := (discrepancy _ _ _ _).mp (start i)
  have inc := OrderedRing.mul_le_mul_of_nonneg_right h (penalty i)
  have := OrderedRing.mul_le_mul_of_nonneg_left inc ee
  rw [discrepancy]
  grind

theorem forward_only (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    Band (1/4) ((1:K)+3) (0+3) ∧ ¬Band (1/4) ((1:K)+2) (0+2) := by
  rw [hidden 1 3 (by grind),hidden 1 2 (by grind)]
  grind

end

/-!
# Chapter 30. The benchmark from orthonormal coordinates

A candidate is a matrix U with k orthonormal columns. Applying its
projector means multiplying a vector by the transpose and then by
U. We represent A(I−P) row by row. Its squared Frobenius norm plus
the energy of AU recovers the total energy exactly.

Work in a supplied right eigenbasis for the benchmark. The hypothesis
Diagonal says that the Gram operator is diagonal in these coordinates.
It is an equality of linear actions for every input. The argument
therefore applies to tied and zero eigenvalues as well. No uniqueness
claim is needed.
-/

open Transfer (compose compose_apply Band)

def project (U : Mat K d k) (x : Vec K d) := mv U (mv (tr U) x)
def residualRows (A : Mat K n d) (U : Mat K d k) : Mat K n d :=
  fun i => sub (A i) (project U (A i))

def cost (A : Mat K n d) (U : Mat K d k) := energy (residualRows A U)
def captured (A : Mat K n d) (U : Mat K d k) := energy (compose A U)

theorem idempotent (U : Mat K d k) (h : Orthonormal U) (x : Vec K d) :
    project U (project U x) = project U x := by
  unfold project
  rw [h]

theorem symmetric (U : Mat K d k) (x y : Vec K d) :
    dot (project U x) y = dot x (project U y) := by
  unfold project
  rw [dot_adj,dot_swap x,dot_adj,dot_swap]
  rfl

theorem residual_action (A : Mat K n d) (U : Mat K d k) (x : Vec K d) :
    mv (residualRows A U) x = mv A (sub x (project U x)) := by
  funext i
  unfold mv residualRows
  rw [dot_swap,dot_sub,dot_sub,dot_swap x,dot_swap x,symmetric]

theorem row_loss (U : Mat K d k) (h : Orthonormal U) (x : Vec K d) :
    sq (sub x (project U x)) + sq (mv (tr U) x) = sq x := by
  have a : sq (project U x) = sq (mv (tr U) x) := isometry U h _ _
  have b : dot x (project U x) = sq (mv (tr U) x) := by
    rw [dot_swap,project,dot_adj]
    rfl
  rw [expand,a,b]
  grind

theorem cost_identity (A : Mat K n d) (U : Mat K d k) (h : Orthonormal U) :
    cost A U + captured A U = energy A := by
  unfold cost captured energy
  rw [← total_add]
  apply congrArg (total _)
  funext i
  exact row_loss U h (A i)

def Diagonal (A : Mat K n d) (t : Fin d → K) :=
  ∀ x : Vec K d, mv (tr A) (mv A x) = fun j => t j * x j

theorem diagonal_energy (A : Mat K n d) (t : Fin d → K) (h : Diagonal A t)
    (x : Vec K d) :
    sq (mv A x) = total (List.finRange d) (fun j => t j * (x j * x j)) := by
  rw [sq,dot_adj,h,dot]
  apply congrArg (total _)
  funext j
  grind

theorem total_energy (A : Mat K n d) (t : Fin d → K) (h : Diagonal A t) :
    energy A = total (List.finRange d) t := by
  rw [columns,energy]
  apply congrArg (total _)
  funext j
  have a : mv A (axis j) = tr A j := axis_image (tr A) j
  rw [← a,sq,dot_adj,h,read_axis]
  simp only [axis,ite_true,Semiring.mul_one]

theorem capture (A : Mat K n d) (U : Mat K d k) (t : Fin d → K)
    (h : Diagonal A t) :
    captured A U = total (List.finRange d) (fun j => t j * sq (U j)) := by
  have col (i : Fin k) : tr (compose A U) i = mv A (tr U i) := by
    have eq := compose_apply A U (axis i)
    rw [show mv (compose A U) (axis i) = tr (compose A U) i
      from axis_image (tr (compose A U)) i,
      show mv U (axis i) = tr U i from axis_image (tr U) i] at eq
    exact eq
  rw [captured,columns,energy]
  simp only [col,diagonal_energy A t h]
  rw [exchange (List.finRange k) (List.finRange d)
    (fun i j => t j * (tr U i j * tr U i j))]
  apply congrArg (total _)
  funext i
  exact total_scale _ (t i) (fun j => U i j * U i j)

/-!
The threshold c separates the two lists. The loss of weight from the
head pays for exactly the same mass in the tail. Priced at c these
two bills agree. The actual head bill is at least that large and the
actual tail bill is at most that large. This proof avoids iteration
over a continuum of possible weights.
-/

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem exchange_gain (a b x y h : K) (ab : b ≤ a) (p : 0 ≤ h) :
    a*(x+h)+b*(y-h) - (a*x+b*y) = h*(a-b) ∧
    a*x+b*y ≤ a*(x+h)+b*(y-h) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left ab p
  grind

theorem frontier (us vs : List I) (t w : I → K) (c : K)
    (hu : ∀ i ∈ us, c ≤ t i ∧ w i ≤ 1)
    (hv : ∀ i ∈ vs, t i ≤ c ∧ 0 ≤ w i)
    (mass : total (us ++ vs) w = (us.length:K)) :
    total (us ++ vs) (fun i => t i*w i) ≤ total us t := by
  have head : total us (fun i => t i*w i - t i) ≤
      total us (fun i => c*(w i - 1)) := by
    apply Leverage.totalLe
    intro i hi
    obtain ⟨a,b⟩ := hu i hi
    have := OrderedRing.mul_nonneg (show 0 ≤ t i-c by grind) (show 0 ≤ 1-w i by grind)
    grind
  have tail : total vs (fun i => t i*w i) ≤ total vs (fun i => c*w i) :=
    Leverage.totalLe _ _ _ (fun i hi =>
      OrderedRing.mul_le_mul_of_nonneg_right (hv i hi).1 (hv i hi).2)
  rw [diff,total_scale,diff,const_sum,Semiring.mul_one] at head
  rw [total_scale] at tail
  rw [joined] at mass ⊢
  have eq := congrArg (fun a => c*a) mass
  grind

theorem minimum_cost (A : Mat K n d) (U : Mat K d k) (t : Fin d → K)
    (spec : Diagonal A t) (orth : Orthonormal U)
    (us vs : List (Fin d)) (cut : K) (size : us.length = k)
    (order : (us ++ vs).Perm (List.finRange d))
    (head : ∀ i ∈ us, cut ≤ t i) (tail : ∀ i ∈ vs, t i ≤ cut) :
    total vs t ≤ cost A U := by
  have weight := Sensitivity.diagonal_sum U orth
  have a := frontier us vs t (fun i => sq (U i)) cut
    (fun i hi => ⟨head i hi,(Sensitivity.cap U orth i).2.2⟩)
    (fun i hi => ⟨tail i hi,sq_nonneg _⟩)
    (by rw [reindex _ _ _ order,size,weight])
  rw [reindex _ _ _ order,← capture A U t spec] at a
  have e := cost_identity A U orth
  rw [total_energy A t spec,← reindex _ _ _ order,joined] at e
  grind

end

/-!
## An attaining frame

Enumerate the selected axes by an injection f. The construction
selects their span and loses exactly the sum over the remaining axes.
Combining it with minimum_cost identifies an optimizer. The threshold
may be attained at indices on either side of the cut.
-/

def selector (K : Type) [Field K] (f : Fin k → Fin d) : Mat K d k :=
  fun i j => axis (f j) i

theorem selected_column (f : Fin k → Fin d) (x : Vec K k)
    (inj : ∀ i j, f i = f j → i = j) (j : Fin k) :
    mv (selector K f) x (f j) = x j := by
  have e : selector K f (f j) = axis j := by
    funext i
    simp only [selector,axis]
    split <;> split <;> grind
  rw [mv,e,read_axis]

theorem frame (K : Type) [Field K] (f : Fin k → Fin d)
    (inj : ∀ i j, f i = f j → i = j) :
    Orthonormal (selector K f) := by
  intro x
  funext i
  change dot (axis (f i)) (mv (selector K f) x) = x i
  rw [read_axis,selected_column f x inj]

theorem attains (A : Mat K n d) (t : Fin d → K) (spec : Diagonal A t)
    (f : Fin k → Fin d) (inj : ∀ i j, f i = f j → i = j)
    (vs : List (Fin d))
    (order : ((List.finRange k).map f ++ vs).Perm (List.finRange d)) :
    cost A (selector K f) = total vs t := by
  let U := selector K f
  have a (j : Fin k) : sq (tr (compose A U) j) = t (f j) := by
    have e : mv U (axis j) = axis (f j) := axis_image (tr U) j
    have h := compose_apply A U (axis j)
    rw [show mv (compose A U) (axis j) = tr (compose A U) j
      from axis_image (tr (compose A U)) j, e] at h
    rw [h,sq,dot_adj,spec,read_axis]
    simp only [axis,ite_true,Semiring.mul_one]
  have b : captured A U = total ((List.finRange k).map f) t := by
    rw [captured,columns,energy,mapped]
    simp only [a]
  have result := cost_identity A U (frame _ f inj)
  rw [b,total_energy A t spec,← reindex _ _ _ order,joined] at result
  change cost A U = _
  grind

/-!
## Matrix arithmetic for the three-term test

The matrix inner product is a finite sum over columns. This choice
makes it possible to move a left factor across the inner product with
one adjoint calculation per column. The right projector can be moved
past the left product. Consequently the mixed term is paired with a
projected copy of the same certificate matrix for every candidate.
-/

variable {r : Nat}

def inner (A B : Mat K n d) :=
  total (List.finRange d) (fun j => dot (tr A j) (tr B j))

def blend (a b : K) (A B : Mat K n d) : Mat K n d :=
  fun i => mix a b (A i) (B i)

def plus (A B : Mat K n d) := blend 1 1 A B

theorem tr_blend (a b : K) (A B : Mat K n d) (j : Fin d) :
    tr (blend a b A B) j = mix a b (tr A j) (tr B j) := rfl

theorem quadratic (a b : K) (A B : Mat K n d) :
    energy (blend a b A B) =
      a^2*energy A + b^2*energy B + 2*a*b*inner A B := by
  rw [columns,columns A,columns B]
  unfold energy inner
  simp only [tr_blend,Leverage.combination]
  rw [total_add,total_add,total_scale,total_scale,total_scale]

theorem split (A B : Mat K n d) :
    energy (plus A B) = energy A + energy B + 2*inner A B := by
  rw [plus,quadratic]
  grind

theorem by_action (A B : Mat K n d) (h : ∀ x, mv A x = mv B x) : A = B := by
  funext i j
  have e := h (axis j)
  rw [show mv A (axis j) = tr A j from axis_image (tr A) j,
      show mv B (axis j) = tr B j from axis_image (tr B) j] at e
  exact congrFun e i

theorem action_plus (A B : Mat K n d) (x : Vec K d) :
    mv (plus A B) x = mix 1 1 (mv A x) (mv B x) := by
  funext i
  change dot (mix 1 1 (A i) (B i)) x = 1 * dot (A i) x + 1 * dot (B i) x
  rw [dot_swap,dot_mix,dot_swap x,dot_swap x]

theorem product_plus (S : Mat K m n) (A B : Mat K n d) :
    compose S (plus A B) = plus (compose S A) (compose S B) := by
  apply by_action
  intro x
  rw [compose_apply,action_plus,mv_mix,action_plus,compose_apply,compose_apply]

theorem product_assoc (S : Mat K m n) (Q : Mat K n r) (V : Mat K r d) :
    compose S (compose Q V) = compose (compose S Q) V := by
  apply by_action
  intro x
  rw [compose_apply,compose_apply,compose_apply,compose_apply]

theorem residual_plus (A B : Mat K n d) (U : Mat K d k) :
    residualRows (plus A B) U = plus (residualRows A U) (residualRows B U) := by
  apply by_action
  intro x
  rw [residual_action,action_plus,action_plus,residual_action,residual_action]

theorem product_residual (S : Mat K m n) (A : Mat K n d) (U : Mat K d k) :
    residualRows (compose S A) U = compose S (residualRows A U) := by
  apply by_action
  intro x
  rw [residual_action,compose_apply,compose_apply,residual_action]

theorem col_product (S : Mat K m n) (A : Mat K n d) (j : Fin d) :
    tr (compose S A) j = mv S (tr A j) := by
  have h := compose_apply S A (axis j)
  rw [show mv (compose S A) (axis j) = tr (compose S A) j
      from axis_image (tr (compose S A)) j,
      show mv A (axis j) = tr A j from axis_image (tr A) j] at h
  exact h

theorem adjoint (Q : Mat K n r) (V : Mat K r d) (E : Mat K n d) :
    inner (compose Q V) E = inner V (compose (tr Q) E) := by
  unfold inner
  simp only [col_product,dot_adj Q]

theorem preserve (Q : Mat K n r) (V : Mat K r d) (ortho : Orthonormal Q) :
    energy (compose Q V) = energy V := by
  rw [columns,columns V]
  unfold energy sq
  simp only [col_product,isometry Q ortho]

theorem shift (Q : Mat K n r) (V : Mat K r d) (E : Mat K n d) (U : Mat K d k) :
    inner (residualRows (compose Q V) U) (residualRows E U) =
      inner (residualRows V U) (residualRows (compose (tr Q) E) U) := by
  rw [product_residual,adjoint,product_residual]

theorem vanished (Q : Mat K n r) (V : Mat K r d) (E : Mat K n d) (U : Mat K d k)
    (h : ∀ x, mv (tr Q) (mv E x) = fun _ => 0) :
    inner (residualRows (compose Q V) U) (residualRows E U) = 0 := by
  have z (j : Fin d) : tr (residualRows (compose (tr Q) E) U) j = fun _ => 0 := by
    rw [← show mv (residualRows (compose (tr Q) E) U) (axis j) =
      tr (residualRows (compose (tr Q) E) U) j
      from axis_image (tr (residualRows (compose (tr Q) E) U)) j,
      residual_action,compose_apply,h]
  rw [shift]
  unfold inner
  simp only [z,dot_zero,total_zero]

theorem cost_plus (A B : Mat K n d) (U : Mat K d k) :
    cost (plus A B) U = cost A U + cost B U +
      2*inner (residualRows A U) (residualRows B U) := by
  rw [cost,residual_plus,split]
  rfl

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem nonnegative (A : Mat K n d) : 0 ≤ energy A := by
  have t := Leverage.totalLe (List.finRange n) (fun _ => 0)
    (fun i => sq (A i)) (fun i _ => sq_nonneg _)
  rw [total_zero] at t
  exact t

theorem contraction (A : Mat K n d) (U : Mat K d k) (orth : Orthonormal U) :
    0 ≤ cost A U ∧ cost A U ≤ energy A := by
  have h := cost_identity A U orth
  have z : 0 ≤ captured A U := nonnegative _
  exact ⟨nonnegative _,by grind⟩

/-- Sum over the columns of U. Each has unit length. The allowance
can depend on the data energy, with a fixed additive charge per column. -/
theorem sum_charges (A : Mat K n d) (B : Mat K m d) (U : Mat K d k)
    (orth : Orthonormal U) (a b : K)
    (h : ∀ x, sq x = 1 →
      sq (mv B x)-sq (mv A x) ≤ a*sq (mv A x)+b ∧
      sq (mv A x)-sq (mv B x) ≤ a*sq (mv A x)+b) :
    captured B U - captured A U ≤ a*captured A U + (k:K)*b ∧
    captured A U - captured B U ≤ a*captured A U + (k:K)*b := by
  have u (j : Fin k) : sq (tr U j) = 1 := by
    rw [← show mv U (axis j) = tr U j from axis_image (tr U) j,
      sq,isometry U orth]
    exact axis_sq K j
  let f := fun j => sq (mv A (tr U j))
  let g := fun j => sq (mv B (tr U j))
  have e : captured A U = total (List.finRange k) f := by
    rw [captured,columns,energy]
    simp only [col_product,f]
  have e' : captured B U = total (List.finRange k) g := by
    rw [captured,columns,energy]
    simp only [col_product,g]
  have bound : a*captured A U + (k:K)*b =
      total (List.finRange k) (fun j => a*f j + b) := by
    rw [total_add,total_scale,const_sum,List.length_finRange,e]
  rw [bound,e,e',← diff,← diff]
  exact ⟨Leverage.totalLe _ _ _ (fun j _ => (h _ (u j)).1),
    Leverage.totalLe _ _ _ (fun j _ => (h _ (u j)).2)⟩

theorem tail_correction (E : Mat K n d) (S : Mat K m n) (U : Mat K d k)
    (orth : Orthonormal U) (a T : K) (pos : 0 < k)
    (h : ∀ x, sq x = 1 →
      sq (mv S (mv E x))-sq (mv E x) ≤ a*T/k ∧
      sq (mv E x)-sq (mv S (mv E x)) ≤ a*T/k) :
    let c := energy E - energy (compose S E)
    cost (compose S E) U + c - cost E U ≤ a*T ∧
    cost E U - (cost (compose S E) U + c) ≤ a*T := by
  have z := sum_charges E (compose S E) U orth 0 (a*T/k) (by
    intro x hx
    rw [compose_apply,Semiring.zero_mul]
    have := h x hx
    grind)
  have p := Fourth.cast_positive K _ pos
  have e := Field.div_mul_cancel (x := a*T) (show (k:K) ≠ 0 by grind)
  rw [CommSemiring.mul_comm (k:K),e] at z
  have := cost_identity E U orth
  have := cost_identity (compose S E) U orth
  dsimp only
  grind

/-- Expanding two nonnegative matrix energies gives the mixed estimate
without taking square roots. -/
theorem mixed (A B : Mat K n d) (a T : K) (pos : 0 < a)
    (h : energy B ≤ a^2*T) :
    2*inner A B ≤ a*(energy A+T) ∧ -2*inner A B ≤ a*(energy A+T) := by
  have x := nonnegative (blend a 1 A B)
  have y := nonnegative (blend a (-1) A B)
  rw [quadratic] at x y
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp <;> grind

theorem mixed_cost (S : Mat K m n) (Q : Mat K n r) (V : Mat K r d) (E : Mat K n d)
    (U : Mat K d k) (orth : Orthonormal U) (basis : Orthonormal Q)
    (a T : K) (pos : 0 < a)
    (h : energy (compose (tr (compose S Q)) (compose S E)) ≤ a^2*T) :
    let D := inner (residualRows (compose S (compose Q V)) U)
      (residualRows (compose S E) U)
    2*D ≤ a*(cost (compose Q V) U+T) ∧ -2*D ≤ a*(cost (compose Q V) U+T) := by
  have c : cost (compose Q V) U = energy (residualRows V U) := by
    rw [cost,product_residual,preserve Q _ basis]
  dsimp only
  rw [product_assoc,shift,c]
  exact mixed _ _ _ _ pos (Std.le_trans (contraction _ _ orth).2 h)

/-!
## A simultaneous certificate and the cost of a search

The leading singular component is QV and E is the tail.
Orthogonality of the column spaces is stated as the vanishing action
of the transpose of Q on the entire range of E. T is a lower bound
on the true cost of every candidate. The preceding benchmark supplies
such a lower bound when a diagonalization is provided.

One and the same correction works for every frame. In particular the
frame eventually used by a search need not be fixed before S is drawn.
-/

theorem vanishing_energy (A : Mat K n d) (h : energy A = 0) :
    A = fun _ _ => 0 := by
  funext i
  have a := Leverage.belowTotal (List.finRange n) (fun j => sq (A j))
    (fun j _ => sq_nonneg _) i (List.mem_finRange i)
  change sq (A i) ≤ energy A at a
  have b := sq_nonneg (A i)
  exact (sq_zero _).mp (by grind)

theorem assemble (H L F G M T c a : K) (ha : 0 ≤ a) (lo : 0 ≤ L)
    (minimum : T ≤ H+L) (head : Band a H F)
    (tail : G+c-L ≤ a*T ∧ L-(G+c) ≤ a*T)
    (cross : 2*M ≤ a*(H+T) ∧ -2*M ≤ a*(H+T)) :
    Band (4*a) (H+L) (F+G+2*M+c) := by
  have x := OrderedRing.mul_le_mul_of_nonneg_left minimum ha
  have z := OrderedRing.mul_nonneg ha lo
  unfold Band at *
  grind

theorem uniform (S : Mat K m n) (Q : Mat K n r) (V : Mat K r d) (E : Mat K n d)
    (basis : Orthonormal Q) (perp : ∀ x, mv (tr Q) (mv E x) = fun _ => 0)
    (a T : K) (pos : 0 ≤ a) (rank : 0 < k)
    (minimum : ∀ U : Mat K d k, Orthonormal U → T ≤ cost (plus (compose Q V) E) U)
    (lead : ∀ U : Mat K d k, Orthonormal U →
      Band a (cost (compose Q V) U) (cost (compose S (compose Q V)) U))
    (tail : ∀ x, sq x = 1 →
      sq (mv S (mv E x))-sq (mv E x) ≤ a*T/k ∧
      sq (mv E x)-sq (mv S (mv E x)) ≤ a*T/k)
    (cross : energy (compose (tr (compose S Q)) (compose S E)) ≤ a^2*T) :
    let A := plus (compose Q V) E
    let c := energy E - energy (compose S E)
    ∀ U : Mat K d k, Orthonormal U →
      Band (4*a) (cost A U) (cost (compose S A) U+c) := by
  intro A c U orth
  have original : cost A U = cost (compose Q V) U + cost E U := by
    rw [show A = plus (compose Q V) E from rfl,cost_plus,vanished Q V E U perp]
    grind
  have lower := minimum U orth
  change T ≤ cost A U at lower
  rw [original] at lower ⊢
  rw [show A = plus (compose Q V) E from rfl,product_plus,cost_plus]
  apply assemble _ _ _ _ _ _ _ _ pos (contraction E U orth).1 lower (lead U orth)
    (tail_correction E S U orth a T rank tail)
  by_cases z : 0 < a
  · exact mixed_cost S Q V E U orth basis a T z cross
  · have zero : a = 0 := by grind
    have e := nonnegative (compose (tr (compose S Q)) (compose S E))
    have h := vanishing_energy (compose (tr (compose S Q)) (compose S E)) (by grind)
    have empty : ∀ x, mv (tr (compose S Q)) (mv (compose S E) x) = fun _ => 0 := by
      intro x
      rw [← compose_apply,h]
      funext i
      rw [mv,dot_swap,dot_zero]
    rw [product_assoc,vanished _ _ _ _ empty,zero]
    grind

theorem selection (f g t u c eta e : K)
    (candidate : Band e f (g+c)) (other : Band e t (u+c))
    (search : g ≤ u+eta) :
    (1-e)*f ≤ (1+e)*t + eta := by
  unfold Band at *
  grind

theorem tenth (f g t u c eta : K)
    (candidate : Band (1/10) f (g+c)) (other : Band (1/10) t (u+c))
    (search : g ≤ u+eta) :
    9*f ≤ 11*t + 10*eta := by
  have := selection f g t u c eta (1/10) candidate other search
  grind

theorem comparison (A : Mat K n d) (S : Mat K m n) (c eta : K)
    (certificate : ∀ U : Mat K d k, Orthonormal U →
      Band (1/10) (cost A U) (cost (compose S A) U+c))
    (U W : Mat K d k) (u : Orthonormal U) (w : Orthonormal W)
    (search : cost (compose S A) U ≤ cost (compose S A) W + eta) :
    9*cost A U ≤ 11*cost A W + 10*eta :=
  tenth _ _ _ _ _ _ (certificate U u) (certificate W w) search

/-- Exact threshold for a common correction. At equality the first
upper endpoint meets the second lower endpoint. -/
theorem trap (e : K) :
    (∃ c, Band e 1 (2+c) ∧ Band e 100 (1+c)) ↔ 100 ≤ 101*e := by
  unfold Band
  constructor
  · rintro ⟨c,a,b⟩
    grind
  · intro h
    exact ⟨e-1,by grind,by grind⟩

theorem separate (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    (2:K) + (-1) = 1 ∧ (1:K)+99 = 100 ∧ (1:K) < 2 ∧ (1:K) < 100 ∧
    ¬ ∃ c : K, Band (1/10) 1 (2+c) ∧ Band (1/10) 100 (1+c) := by
  rw [trap]
  grind

end

/-!
## Exercise 30.2. A whole family with the same defect

Take a diagonal matrix with one large entry m and m remaining entries
equal to one. The matrix is defined on Fin (m+1). For rank one, the
first axis is optimal, the tail has energy m, and both raw estimates
are m+1 times this optimum for the prescribed choice of penalty.
-/

def high (K : Type) [Field K] (m : Nat) (j : Fin (m+1)) : K :=
  if j = 0 then (m:K) else 1

def spike (K : Type) [Field K] (m : Nat) : Mat K (m+1) (m+1) :=
  fun i j => high K m i * axis i j

def values (K : Type) [Field K] (m : Nat) (j : Fin (m+1)) : K :=
  (high K m j)^2

def first (m : Nat) : Fin 1 → Fin (m+1) := fun _ => 0

theorem spike_action (m : Nat) (x : Vec K (m+1)) (i : Fin (m+1)) :
    mv (spike K m) x i = high K m i*x i := by
  change total (List.finRange (m+1)) (fun j => high K m i * axis i j * x j) = _
  simp only [Semiring.mul_assoc]
  rw [total_scale]
  change high K m i * dot (axis i) x = _
  rw [read_axis]

theorem spike_symmetric (K : Type) [Field K] (m : Nat) :
    tr (spike K m) = spike K m := by
  funext i j
  by_cases e : i = j
  · subst j; rfl
  · simp only [tr,spike,axis,ite_eq_right e,ite_eq_right (Ne.symm e),Semiring.mul_zero]

theorem spike_gram (K : Type) [Field K] (m : Nat) :
    Diagonal (spike K m) (values K m) := by
  intro x
  funext i
  rw [spike_symmetric,spike_action,spike_action]
  unfold values
  grind

theorem remainder_value (K : Type) [Field K] (m : Nat) :
    total ((List.finRange m).map Fin.succ) (values K m) = (m:K) := by
  rw [mapped]
  have h (i : Fin m) : values K m i.succ = 1 := by
    rw [values,high,ite_eq_right (Fin.succ_ne_zero i)]
    grind
  simp only [h]
  rw [const_sum,List.length_finRange,Semiring.mul_one]

theorem first_injective (m : Nat) (i j : Fin 1) (_e : first m i = first m j) :
    i = j := by omega

theorem first_list (m : Nat) : (List.finRange 1).map (first m) = [0] := by rfl

theorem spike_result (K : Type) [Field K] (m : Nat) :
    let A := spike K m
    let U := selector K (first m)
    Orthonormal U ∧ cost A U = (m:K) ∧ captured A U = (m:K)^2 := by
  let A := spike K m
  let U := selector K (first m)
  have orth : Orthonormal U := frame K (first m) (first_injective m)
  have a : cost A U = (m:K) := by
    have p : ((List.finRange 1).map (first m) ++
        (List.finRange m).map Fin.succ).Perm (List.finRange (m+1)) := by
      rw [first_list,List.finRange_succ]
      exact List.Perm.refl _
    rw [show cost A U = _ from attains A (values K m) (spike_gram K m)
      (first m) (first_injective m) _ p,remainder_value]
  have h := cost_identity A U orth
  rw [a,total_energy A (values K m) (spike_gram _ _),List.finRange_succ,
      total,remainder_value] at h
  have e : values K m 0 = (m:K)^2 := by rw [values,high,ite_eq_left rfl]
  rw [e] at h
  exact ⟨orth,a,show captured A U = _ by grind⟩

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem spike_optimal (m : Nat) (p : 0 < m)
    (U : Mat K (m+1) 1) (orth : Orthonormal U) :
    (m:K) ≤ cost (spike K m) U := by
  have pos : (1:K) ≤ (m:K) := by
    cases m with
    | zero => omega
    | succ m =>
      rw [Semiring.natCast_succ]
      have := OrderedRing.natCast_nonneg (R := K) (a := m)
      grind
  have head : ∀ i ∈ [(0:Fin (m+1))], 1 ≤ values K m i := by
    intro i hi
    have a := OrderedRing.mul_le_mul_of_nonneg_left pos (show 0 ≤ (m:K) by grind)
    rw [List.mem_singleton] at hi
    rw [hi,values,high,ite_eq_left rfl]
    grind
  have rem : ∀ i ∈ (List.finRange m).map Fin.succ, values K m i ≤ 1 := by
    rw [List.forall_mem_map]
    intro i _
    rw [values,high,ite_eq_right (Fin.succ_ne_zero i)]
    grind
  have perm : ([(0:Fin (m+1))] ++ (List.finRange m).map Fin.succ).Perm
      (List.finRange (m+1)) := by rw [List.finRange_succ]; exact List.Perm.refl _
  have h := minimum_cost _ U _ (spike_gram K m) orth _ _ 1 rfl perm head rem
  rw [remainder_value] at h
  exact h

end

theorem bills (K : Type) [Field K] (m : Nat) :
    let A := spike K m
    let U := selector K (first m)
    let T := cost A U
    let l := T
    T+l*(m:K) = ((m:K)+1)*T ∧ captured A U+l*1 = ((m:K)+1)*T := by
  obtain ⟨_,a,b⟩ := spike_result K m
  dsimp only
  rw [a,b]
  grind

theorem hundred (K : Type) [Field K] :
    let A := spike K 100
    let U := selector K (first 100)
    let T := cost A U
    T = 100 ∧ captured A U = 10000 ∧ T+T*100 = 101*T ∧
      captured A U+T*1 = 101*T := by
  obtain ⟨_,a,b⟩ := spike_result K 100
  dsimp only
  rw [a,b]
  grind

/-!
## Coordinate changes and the two estimates

A right factor W carries normalized vectors back to the original
input coordinates. Its rows do not have to be orthonormal. A
supplied right inverse allows any original input to be tested. This
form also separates coordinate transport from the probabilistic event.

Complementary orthonormal frames convert an upper bound for compressed
columns into a bound on the candidate cost. No inequality is used in
this conversion.
-/

theorem in_coordinates (A : Mat K n d) (W : Mat K d d) (x : Vec K d) :
    data (List.finRange n) (compose A W) x = sq (mv A (mv W x)) := by
  rw [← compose_apply,data,sq,dot]
  apply congrArg (total _)
  funext i
  rw [Semiring.pow_two]
  rfl

theorem normalized_rows (A : Mat K n d) (W : Mat K d d) (l : K)
    (h : ∀ y, sq (mv A (mv W y)) + l*sq (mv W y) = sq y) (y : Vec K d) :
    data (List.finRange n) (compose A W) y + l*sq (mv W y) = sq y := by
  rw [in_coordinates,h]

theorem complement_cost (A : Mat K n d) (U : Mat K d k) (W : Mat K d r)
    (orth : Orthonormal W) (comp : ∀ x, sub x (project U x) = project W x) :
    cost A U = captured A W := by
  unfold cost captured energy
  apply congrArg (total _)
  funext i
  change sq (sub (A i) (project U (A i))) = sq (mv (tr W) (A i))
  rw [comp]
  exact isometry W orth _ _

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem half_mass (l : K) (p : 0 < l) : part l l = 1/2 := by
  have x : 0 < l+l := by grind
  have h : part l l*(l+l) = l := Field.div_mul_cancel (by grind)
  have inv := Field.mul_inv_cancel (show l+l ≠ 0 by grind)
  have a := congrArg (fun v => v * (l+l)⁻¹) h
  grind

theorem threshold_file (l : K) (p : 0 < l) :
    effective l (List.replicate 100 l) = 50 := by
  have h (n : Nat) : effective l (List.replicate n l) = (n:K)*(1/2) := by
    unfold effective
    induction n with
    | zero => simp only [List.replicate_zero,total,Semiring.natCast_zero,Semiring.zero_mul]
    | succ n ih =>
      rw [List.replicate_succ,total,ih,half_mass l p,Semiring.natCast_succ]
      grind
  rw [h]
  grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem transport (A : Mat K n d) (B : Mat K m d) (W R : Mat K d d)
    (inv : ∀ x, mv W (mv R x) = x) (l e : K)
    (h : ∀ y, Band e
      (sq (mv (compose A W) y) + l * sq (mv W y))
      (sq (mv (compose B W) y) + l * sq (mv W y))) :
    ∀ x, Band e (sq (mv A x)+l*sq x) (sq (mv B x)+l*sq x) := by
  intro x
  have t := h (mv R x)
  rw [compose_apply,compose_apply,inv] at t
  exact t

theorem unit_charges (A : Mat K n d) (B : Mat K m d) (l e : K)
    (h : ∀ x, Band e (sq (mv A x)+l*sq x) (sq (mv B x)+l*sq x))
    (x : Vec K d) (u : sq x = 1) :
    sq (mv B x) - sq (mv A x) ≤ e*sq (mv A x) + e*l ∧
    sq (mv A x) - sq (mv B x) ≤ e*sq (mv A x) + e*l := by
  have t := (discrepancy _ _ _ _).mp (h x)
  rw [u] at t
  grind

theorem two_estimates (A : Mat K n d) (B : Mat K m d)
    (U : Mat K d k) (W : Mat K d r) (u : Orthonormal U)
    (w : Orthonormal W) (comp : ∀ x, sub x (project U x) = project W x)
    (l e : K) (h : ∀ x, Band e (sq (mv A x)+l*sq x) (sq (mv B x)+l*sq x)) :
    let residualBill := e * (cost A U + l*r)
    let rangeBill := e * (captured A U + l*k)
    (cost B U - cost A U ≤ residualBill ∧ cost A U - cost B U ≤ residualBill) ∧
    (captured B U - captured A U ≤ rangeBill ∧ captured A U - captured B U ≤ rangeBill) := by
  have a := sum_charges A B U u e (e*l) (unit_charges A B l e h)
  have b := sum_charges A B W w e (e*l) (unit_charges A B l e h)
  dsimp only
  rw [complement_cost A U W w comp,complement_cost B U W w comp]
  grind

theorem zero_draw (f p e : K) (hf : 0 ≤ f) (h : 0 < e) :
    Band e (f+p) (0+p) ↔ f/e-f ≤ p := by
  have c : (f/e-f)*e ≤ p*e ↔ f/e-f ≤ p :=
    Field.IsOrdered.mul_le_mul_iff_of_pos_right h
  rw [discrepancy,← c]
  have u := Field.div_mul_cancel (x := f) (show e ≠ 0 by grind)
  grind

theorem sharp_path (f : K) (hf : 0 < f) (e : K) (he : 0 < e) :
    Band e (f+(f/e-f)) (0+(f/e-f)) ∧
      ∀ p, p < f/e-f → ¬Band e (f+p) (0+p) := by
  constructor
  · rw [zero_draw _ _ _ (Std.le_of_lt hf) he]
    exact Std.le_refl _
  · intro p smaller
    rw [zero_draw _ _ _ (Std.le_of_lt hf) he]
    grind

theorem inexact (S : Mat K m n) (Q : Mat K n r) (V : Mat K r d) (E : Mat K n d)
    (basis : Orthonormal Q) (perp : ∀ x, mv (tr Q) (mv E x) = fun _ => 0)
    (T eta : K) (rank : 0 < k)
    (minimum : ∀ U : Mat K d k, Orthonormal U → T ≤ cost (plus (compose Q V) E) U)
    (lead : ∀ U : Mat K d k, Orthonormal U →
      Band (1/40) (cost (compose Q V) U) (cost (compose S (compose Q V)) U))
    (tail : ∀ x, sq x = 1 →
      sq (mv S (mv E x))-sq (mv E x) ≤ (1/40)*T/k ∧
      sq (mv E x)-sq (mv S (mv E x)) ≤ (1/40)*T/k)
    (cross : energy (compose (tr (compose S Q)) (compose S E)) ≤ (1/40)^2*T)
    (U W : Mat K d k) (u : Orthonormal U) (w : Orthonormal W) :
    let A := plus (compose Q V) E
    cost A W = T →
    cost (compose S A) U ≤ cost (compose S A) W + eta →
    9*cost A U ≤ 11*T+10*eta := by
  intro A optimum search
  have b := uniform S Q V E basis perp (1/40) T (by grind) rank minimum lead tail cross
  dsimp only at b
  rw [show (4:K)*(1/40) = 1/10 by grind] at b
  have z := comparison A S _ eta b U W u w search
  rw [optimum] at z
  exact z

end

/-!
## Two checks of scale

The first test includes division by the sample count. The comparison
uses nonnegative quadratic forms on all vectors rather than only
testing coordinates. The second test uses the identity sketch. Its
actual cost error vanishes even when both upper estimates are large.
-/

def identityMatrix (K : Type) [Field K] (d : Nat) : Mat K d d := fun i => axis i

theorem identity_action (x : Vec K d) : mv (identityMatrix K d) x = x := by
  funext i
  exact read_axis i x

theorem identity_data (A : Mat K n d) : compose (identityMatrix K n) A = A := by
  apply by_action
  intro x
  rw [compose_apply,identity_action]

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem same_sketch (A : Mat K n d) (l e : K) (hl : 0 ≤ l) (he : 0 ≤ e) :
    (∀ x, Band e (sq (mv A x)+l*sq x)
      (sq (mv (compose (identityMatrix K n) A) x)+l*sq x)) ∧
    ∀ U : Mat K d k, cost (compose (identityMatrix K n) A) U - cost A U = 0 := by
  rw [identity_data]
  constructor
  · intro x
    have p := OrderedRing.mul_nonneg hl (sq_nonneg x)
    have z := sq_nonneg (mv A x)
    have := OrderedRing.mul_nonneg he (show 0 ≤ sq (mv A x)+l*sq x by grind)
    rw [discrepancy]
    grind
  · intro U
    grind

theorem summands (xs : List I) (v : I → Vec K d) (D : K) (L : Vec K d → K)
    (positive : 0 < D) (sum : total xs (score v) = D)
    (active : ∀ i ∈ xs, 0 < score v i)
    (norm : ∀ x, data xs v x + L x = sq x)
    (penalty : ∀ x, 0 ≤ L x ∧ L x ≤ sq x) (s : Nat) (hs : 0 < s)
    (x : Vec K d) :
    let X := fun i => sample v D L i x / (s:K)
    (s:K)*Sampling.mean xs (rate v D) X = sq x ∧
    ∀ i ∈ xs, 0 ≤ X i ∧ X i ≤ ((D+1)/(s:K))*sq x := by
  have h := Fourth.cast_positive K s hs
  have ne : (s:K) ≠ 0 := by grind
  intro X
  constructor
  · rw [← Sampling.mean_scale]
    have eq : (fun i => (s:K)*X i) = (fun i => sample v D L i x) := by
      funext i
      unfold X
      rw [CommSemiring.mul_comm,Field.div_mul_cancel ne]
    rw [eq]
    exact isotropic xs v D L positive sum active norm x
  · intro i hi
    obtain ⟨a,b⟩ := bounded v D L positive i (active i hi) penalty x
    have t : X i * s = sample v D L i x := Field.div_mul_cancel ne
    constructor
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right h).mp
      rw [t,Semiring.zero_mul]
      exact a
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right h).mp
      rw [t,show (D+1)/(s:K)*sq x*s = (D+1)/(s:K)*s*sq x by grind,
        Field.div_mul_cancel ne]
      exact b

end

end C26.Projection
