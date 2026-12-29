import Std

/-!
# Finite-horizon certificates for first-order methods

The common argument of Chapters 20, 21 and 25 is a one-step comparison
with a fixed benchmark. We prove a weighted telescope, a rational
threshold test for the weighted mean and best iterate, a last-iterate
variant, and explicit horizon bounds with nonuniform oracle errors.

The analytic input is a per-step inequality. We derive it both from
the two distinct charges of a mirror step and from scalar projected
subgradient data. In the latter case we assume only a supporting
inequality and the squared-distance comparison defining the projection
estimate. All quantities are integers, so the theorem can be applied
to rational certificates after selecting consistent units and clearing
denominators. No claim about real differentiation is encoded here.
-/

set_option warningAsError true

namespace C31.Formalization

/-- Sum over the first n observations, including position zero. -/
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

theorem total_add (f g : Nat → Int) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_scale (a : Int) (f : Nat → Int) (n : Nat) :
    total (fun i => a*f i) n = a * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih, Int.mul_add]

theorem total_const (a : Int) (n : Nat) :
    total (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem total_mono (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) : total f n ≤ total g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have t := ih (fun i hi => h i (by omega))
    rw [total,total]
    exact Int.add_le_add t (h n (by omega))

theorem total_strict (f g : Nat → Int) (n : Nat) (pos : 0 < n)
    (h : ∀ i, i < n → f i < g i) : total f n < total g n := by
  cases n with
  | zero => omega
  | succ n =>
    have t := total_mono f g n (fun i hi =>
      Int.le_of_lt (h i (by omega)))
    have a := h n (by omega)
    rw [total,total]
    omega

/-- A trace records the gap at the point used in the comparison.
The potential can be a squared distance or twice a Bregman divergence.
The energy bounds the squared dual norm in a mirror comparison.
The defect is a signed payment already in the scaled units of the step. -/
structure Trace where
  gap : Nat → Int
  potential : Nat → Int
  step : Nat → Int
  energy : Nat → Int
  defect : Nat → Int

def charge (r : Trace) (i : Nat) :=
  r.step i * r.step i * r.energy i + r.defect i

def mass (r : Trace) (n : Nat) := total r.step n

def payment (r : Trace) (n : Nat) :=
  total (fun i => r.step i * r.gap i) n

def budget (r : Trace) (n : Nat) :=
  r.potential 0 + total (charge r) n

/-- Only observations before n have to satisfy the comparison.
Nonnegativity is required of the terminal potential alone. -/
structure Valid (r : Trace) (n : Nat) : Prop where
  positive : ∀ i, i < n → 0 < r.step i
  terminal : 0 ≤ r.potential n
  comparison : ∀ i, i < n →
    2*(r.step i * r.gap i) + r.potential (i+1) ≤
      r.potential i + charge r i

/-- A sufficient local certificate for a mirror step.
The two signed comparisons split the linearization at the new point.
The displacement charge is canceled only after combining them. -/
theorem of_mirror (r : Trace) (n : Nat)
    (new shift travel : Nat → Int)
    (pos : ∀ i, i < n → 0 < r.step i)
    (term : 0 ≤ r.potential n)
    (support : ∀ i, i < n →
      2*(r.step i * r.gap i) ≤ new i + shift i)
    (model : ∀ i, i < n →
      new i + r.potential (i+1) + travel i ≤ r.potential i)
    (dual : ∀ i, i < n → shift i ≤ travel i + charge r i) :
    Valid r n := by
  refine ⟨pos,term,?_⟩
  intro i hi
  have a := support i hi
  have b := model i hi
  have c := dual i hi
  omega

/-- A scalar projected subgradient step with a possible squared-distance
error e. Here t is the step, g a subgradient, z a comparator, and d the
objective gap supported by the linearization at x. -/
theorem projected_step (x p z t g d e : Int)
    (pos : 0 ≤ t) (support : d ≤ g*(x-z))
    (proj : (p-z)*(p-z) ≤ (x-t*g-z)*(x-t*g-z)+e) :
    2*(t*d)+(p-z)*(p-z) ≤ (x-z)*(x-z)+(t*t*(g*g)+e) := by
  have b := Int.mul_le_mul_of_nonneg_left support pos
  rw [← Int.mul_assoc] at b
  rw [show x-t*g-z = (x-z)-t*g by omega,
    Int.sub_mul (x-z) (t*g),Int.mul_sub (x-z),Int.mul_sub (t*g),
    Int.mul_comm (x-z) (t*g),
    show t*g*(t*g) = t*t*(g*g) by ac_rfl] at proj
  omega

def projected (x g step gap defect : Nat → Int) (z : Int) :
    Trace where
  gap := gap
  potential := fun i => (x i-z)*(x i-z)
  step := step
  energy := fun i => g i*g i
  defect := defect

theorem of_projection (x g step gap defect : Nat → Int)
    (z : Int) (n : Nat)
    (pos : ∀ i, i < n → 0 < step i)
    (support : ∀ i, i < n → gap i ≤ g i*(x i-z))
    (proj : ∀ i, i < n →
      (x (i+1)-z)*(x (i+1)-z) ≤
        (x i-step i*g i-z)*(x i-step i*g i-z)+defect i) :
    Valid (projected x g step gap defect z) n := by
  refine ⟨pos,?_,?_⟩
  · change 0 ≤ (x n-z)*(x n-z)
    by_cases h : 0 ≤ x n-z
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  · intro i hi
    exact projected_step _ _ _ _ _ _ _
      (Int.le_of_lt (pos i hi)) (support i hi) (proj i hi)

/-- Retain the terminal potential, so the inequality can be reused
without an unnecessary loss when concatenating horizons. -/
theorem telescope (r : Trace) (n : Nat)
    (h : ∀ i, i < n →
      2*(r.step i * r.gap i) + r.potential (i+1) ≤
        r.potential i + charge r i) :
    2*payment r n + r.potential n ≤ budget r n := by
  unfold payment budget
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have b := ih (fun i hi => h i (by omega))
    have a := h n (by omega)
    simp only [total]
    omega

variable {r : Trace} {n : Nat}

theorem Valid.mean (h : Valid r n) :
    2*payment r n ≤ budget r n := by
  have a := telescope r n h.comparison
  have b := h.terminal
  omega

theorem Valid.mass_pos (h : Valid r n) (hn : 0 < n) :
    0 < mass r n := by
  have t := total_strict (fun _ => 0) r.step n hn h.positive
  rw [total_const,Int.mul_zero] at t
  exact t

/-- Express a weighted mean guarantee against a rational a/b without
integer division, which would truncate the result. -/
theorem Valid.threshold (h : Valid r n) (a b : Int) (hb : 0 < b)
    (cap : b*budget r n ≤ 2*(a*mass r n)) :
    b*payment r n ≤ a*mass r n := by
  have t := Int.mul_le_mul_of_nonneg_left h.mean (Int.le_of_lt hb)
  rw [show b*(2*payment r n) = 2*(b*payment r n) by ac_rfl] at t
  omega

/-- A certified candidate exists among the actual oracle points. -/
theorem Valid.best (h : Valid r n) (hn : 0 < n)
    (a b : Int) (hb : 0 < b)
    (cap : b*budget r n ≤ 2*(a*mass r n)) :
    ∃ i, i < n ∧ b*r.gap i ≤ a := by
  apply Classical.byContradiction
  intro bad
  have t : total (fun i => a*r.step i) n <
      total (fun i => b*(r.step i*r.gap i)) n := by
    apply total_strict _ _ _ hn
    intro i hi
    have l : a < b*r.gap i := by
      apply Classical.byContradiction
      intro e
      exact bad ⟨i,hi,by omega⟩
    rw [show b*(r.step i*r.gap i) = b*r.gap i*r.step i by ac_rfl]
    exact Int.mul_lt_mul_of_pos_right l (h.positive i hi)
  rw [total_scale,total_scale] at t
  exact (Int.not_lt.mpr (h.threshold a b hb cap)) t

/-- Monotone objectives allow the terminal comparison point to replace
the weighted mean. This extra hypothesis is essential for subgradients. -/
theorem Valid.last (h : Valid r n) (hn : 0 < n)
    (a b : Int) (hb : 0 < b)
    (cap : b*budget r n ≤ 2*(a*mass r n))
    (decreasing : ∀ i, i < n → r.gap (n-1) ≤ r.gap i) :
    b*r.gap (n-1) ≤ a := by
  obtain ⟨i,hi,e⟩ := h.best hn a b hb cap
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (decreasing i hi) (Int.le_of_lt hb)) e

/-- A uniform upper bound on the actual charges gives an explicit
iteration test, even if steps and errors vary across the horizon. -/
theorem Valid.horizon (h : Valid r n) (hn : 0 < n)
    (a b s C : Int) (ha : 0 ≤ a) (hb : 0 < b)
    (lo : ∀ i, i < n → s ≤ r.step i)
    (upper : ∀ i, i < n → charge r i ≤ C)
    (count : b*r.potential 0 ≤ (2*(a*s)-b*C)*n) :
    ∃ i, i < n ∧ b*r.gap i ≤ a := by
  have l := total_mono (fun _ => s) r.step n lo
  have u := total_mono (charge r) (fun _ => C) n upper
  rw [total_const] at l u
  have m := Int.mul_le_mul_of_nonneg_left l ha
  have t := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt hb)
  rw [Int.sub_mul, Int.mul_assoc 2,
      show a*s*(n : Int) = a*(n*s) by ac_rfl,
      show b*C*(n : Int) = b*(n*C) by ac_rfl] at count
  apply h.best hn a b hb
  unfold budget mass
  rw [Int.mul_add]
  omega

/-- A noiseless proximal comparison is recovered by taking the
charge to be zero and requiring a uniform step lower bound. -/
theorem Valid.proximal (h : Valid r n) (s : Int)
    (lower : ∀ i, i < n → s ≤ r.step i)
    (free : ∀ i, i < n → charge r i ≤ 0)
    (ordered : ∀ i, i < n → r.gap (n-1) ≤ r.gap i)
    (pos : 0 ≤ r.gap (n-1)) :
    2*((n*s)*r.gap (n-1)) ≤ r.potential 0 := by
  have l : total (fun _ => s*r.gap (n-1)) n ≤ payment r n := by
    apply total_mono
    intro i hi
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (lower i hi) pos) (Int.mul_le_mul_of_nonneg_left
      (ordered i hi) (Int.le_of_lt (h.positive i hi)))
  rw [total_const, ← Int.mul_assoc] at l
  have u := total_mono (charge r) (fun _ => 0) n free
  rw [total_const,Int.mul_zero] at u
  have t := h.mean
  unfold budget at t
  omega

/-- Project onto the nonnegative half-line while minimizing the
linear objective x. The steps 1,2,1,2 continue after the boundary
is reached. The optimum is zero and the gradient is always one. -/
def toyStep (i : Nat) : Int := if i%2 = 0 then 1 else 2

def toyPoint (i : Nat) : Int :=
  if i = 0 then 4 else if i = 1 then 3 else if i = 2 then 1 else 0

def toy : Trace :=
  projected toyPoint (fun _ => 1) toyStep toyPoint (fun _ => 0) 0

theorem toy_valid : Valid toy 4 := by
  apply of_projection
  · intro i _
    unfold toyStep
    split <;> decide
  · intro i _
    simp
  · intro i hi
    have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases c with e | e | e | e <;> subst i <;> decide

/-- The weighted gap is 11/6. The computed certificate 26/12 proves
a gap of at most 13/6 at one of the points without choosing it. -/
theorem toy_budget :
    mass toy 4 = 6 ∧ payment toy 4 = 11 ∧ budget toy 4 = 26 := by
  decide

theorem toy_witness : ∃ i, i < 4 ∧ 6*toy.gap i ≤ 13 := by
  exact toy_valid.best (by decide) 13 6 (by decide) (by decide)

end C31.Formalization
