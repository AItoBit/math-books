import Std

set_option warningAsError true

namespace C26.Fit

open Lean.Grind

/-!
# Chapter 2. The choice of a coordinate system

The quickest way to lose track of the least squares problem is to
confuse the coordinates of a point with the point itself. In this
development a vector in the observation space has n entries. Coefficients
have d entries. The coordinates of a prediction in a supplied orthonormal
basis have r entries. None of these numbers must be positive.

We use a linearly ordered field for the minimization arguments. This
covers real arithmetic without assuming every scalar admits a square
root. When using a factorization, we require its concrete algebraic
properties as data. We do not claim an orthonormal basis construction
over an arbitrary ordered field.
-/

abbrev Vec (K : Type) (n : Nat) := Fin n → K
abbrev Mat (K : Type) (n d : Nat) := Fin n → Fin d → K

variable {K : Type} [Field K] {n d r : Nat}

def total {I : Type} (xs : List I) (f : I → K) : K :=
  match xs with
  | [] => 0
  | i :: ys => f i + total ys f

def dot (x y : Vec K n) :=
  total (List.finRange n) (fun i => x i * y i)

def sq (x : Vec K n) := dot x x

def sub (x y : Vec K n) := fun i => x i - y i

def mix (a b : K) (x y : Vec K n) :=
  fun i => a*x i + b*y i

def mv (A : Mat K n d) (x : Vec K d) : Vec K n :=
  fun i => dot (A i) x

def tr (A : Mat K n d) : Mat K d n :=
  fun i j => A j i

def loss (A : Mat K n d) (b : Vec K n) (x : Vec K d) :=
  sq (sub (mv A x) b)

/-!
## How finite sums interact

A matrix identity will be used in both directions. To move a matrix
across the inner product one must exchange the two finite summations.
The proof below moves a single row past the inner sum and then proceeds
through the remaining rows. Nothing is assumed about the entries.
-/

section
variable {I J : Type}

theorem total_zero (xs : List I) :
    total xs (fun _ => (0 : K)) = 0 := by
  induction xs <;> simp only [total] <;> grind

theorem total_add (xs : List I) (f g : I → K) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs <;> simp only [total] <;> grind

theorem total_scale (xs : List I) (a : K) (f : I → K) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs <;> simp only [total] <;> grind

theorem exchange (xs : List I) (ys : List J) (f : I → J → K) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [total,total_zero]
  | cons i xs ih =>
    simp only [total]
    rw [ih,total_add]

end

theorem dot_swap (x y : Vec K n) : dot x y = dot y x := by
  unfold dot
  congr 1
  funext i
  grind

theorem dot_mix (x y z : Vec K n) (a b : K) :
    dot x (mix a b y z) = a * dot x y + b * dot x z := by
  unfold dot mix
  rw [← total_scale, ← total_scale, ← total_add]
  congr 1
  funext i
  grind

theorem dot_sub (x y z : Vec K n) :
    dot x (sub y z) = dot x y - dot x z := by
  have e : sub y z = mix 1 (-1) y z := by
    funext i
    unfold sub mix
    grind
  rw [e,dot_mix]
  grind

theorem dot_adj (A : Mat K n d) (u : Vec K d) (v : Vec K n) :
    dot (mv A u) v = dot u (mv (tr A) v) := by
  rw [dot_swap (mv A u) v]
  unfold dot mv tr
  simp only [dot, ← total_scale]
  rw [exchange]
  congr 1
  funext i
  congr 1
  funext j
  grind

theorem mv_sub (A : Mat K n d) (x y : Vec K d) :
    mv A (sub x y) = sub (mv A x) (mv A y) := by
  funext i
  exact dot_sub (A i) x y

theorem mv_mix (A : Mat K n d) (a b : K) (x y : Vec K d) :
    mv A (mix a b x y) = mix a b (mv A x) (mv A y) := by
  funext i
  exact dot_mix (A i) x y a b

/-!
## Lemma 2.1. The cross term

In two dimensions a direct expansion exhibits the factor of two.
In arbitrary dimension bilinearity gives the same cancellation.
The general version will account for an entire residual vector.
-/

theorem plane (a b u v : K) (h : a*u+b*v = 0) :
    (a-u)^2 + (b-v)^2 = a^2+b^2+(u^2+v^2) := by
  grind

theorem expand (x y : Vec K n) :
    sq (sub x y) = sq x + sq y - 2 * dot x y := by
  unfold sq
  rw [dot_sub, dot_swap (sub x y) x, dot_sub,
    dot_swap (sub x y) y, dot_sub, dot_swap y x]
  grind

theorem pythagoras (x y : Vec K n) (h : dot x y = 0) :
    sq (sub x y) = sq x + sq y := by
  rw [expand,h]
  grind

/-!
## Orthogonal coordinates and the residual

Assume A factors as Q followed on the right by R. Rather than form
a separate matrix product we read that equation on every coefficient
vector. Orthonormality is the identity Q transpose times Q acting on
an arbitrary coordinate vector. Surjectivity of R will be needed to
attain the bound, but not for the identity itself.
-/

def Orthonormal (Q : Mat K n r) :=
  ∀ y, mv (tr Q) (mv Q y) = y

def Factor (A : Mat K n d) (Q : Mat K n r) (R : Mat K r d) :=
  ∀ x, mv A x = mv Q (mv R x)

def Onto (R : Mat K r d) :=
  ∀ y, ∃ x, mv R x = y

def residual (Q : Mat K n r) (b : Vec K n) :=
  sub b (mv Q (mv (tr Q) b))

theorem isometry (Q : Mat K n r) (h : Orthonormal Q)
    (x y : Vec K r) :
    dot (mv Q x) (mv Q y) = dot x y := by
  rw [dot_adj, h]

theorem perpendicular (Q : Mat K n r) (h : Orthonormal Q)
    (b : Vec K n) :
    mv (tr Q) (residual Q b) = (fun _ => 0) := by
  unfold residual
  rw [mv_sub, h]
  funext i
  unfold sub
  grind

theorem dot_zero (x : Vec K n) : dot x (fun _ => 0) = 0 := by
  unfold dot
  simp only [Semiring.mul_zero,total_zero]

theorem projection (A : Mat K n d) (Q : Mat K n r)
    (R : Mat K r d) (fac : Factor A Q R)
    (ortho : Orthonormal Q) (b : Vec K n) (x : Vec K d) :
    loss A b x =
      sq (sub (mv R x) (mv (tr Q) b)) + sq (residual Q b) := by
  let z := sub (mv R x) (mv (tr Q) b)
  have row : sub (mv A x) b = sub (mv Q z) (residual Q b) := by
    unfold z residual
    rw [fac,mv_sub]
    funext i
    unfold sub
    grind
  have h : dot (mv Q z) (residual Q b) = 0 := by
    rw [dot_adj, perpendicular Q ortho, dot_zero]
  have e : sq (mv Q z) = sq z := isometry Q ortho z z
  unfold loss
  rw [row,pythagoras _ _ h,e]

/-!
## Nonnegativity and attainment

A finite sum of squares is nonnegative. If the sum is zero, every
coordinate vanishes. We prove this on coordinate lists first so that
the empty coordinate space requires no separate convention.
-/

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

theorem square_zero (a : K) (h : a^2 = 0) : a = 0 := by
  by_cases e : a = 0
  · exact e
  · have := Field.mul_inv_cancel e
    grind

theorem squares (x : Vec K n) (xs : List (Fin n)) :
    0 ≤ total xs (fun i => x i * x i) ∧
    (total xs (fun i => x i * x i) = 0 →
      ∀ i ∈ xs, x i = 0) := by
  induction xs with
  | nil =>
    simp only [total]
    exact ⟨by grind,by simp⟩
  | cons i xs ih =>
    simp only [total,List.forall_mem_cons]
    have a := OrderedRing.sq_nonneg (a := x i)
    obtain ⟨b,c⟩ := ih
    constructor
    · grind
    · intro h
      exact ⟨square_zero (x i) (by grind), c (by grind)⟩

theorem sq_nonneg (x : Vec K n) : 0 ≤ sq x :=
  (squares x (List.finRange n)).1

theorem sq_zero (x : Vec K n) :
    sq x = 0 ↔ x = (fun _ => 0) := by
  constructor
  · intro h
    funext i
    exact (squares x (List.finRange n)).2 h i (List.mem_finRange i)
  · intro h
    rw [h]
    exact dot_zero _

theorem sq_sub_zero (x y : Vec K n) :
    sq (sub x y) = 0 ↔ x = y := by
  rw [sq_zero]
  constructor
  · intro e
    funext i
    have h := congrFun e i
    unfold sub at h
    grind
  · intro e
    subst y
    funext i
    unfold sub
    grind

def Minimizes (A : Mat K n d) (b : Vec K n) (x : Vec K d) :=
  ∀ u, loss A b x ≤ loss A b u

/-!
The factor R is onto. Choose a preimage of the data coordinates.
At that point the first square in the identity disappears, while
at any other coefficient it is nonnegative. Equality forces exactly
the same coordinates. Thus the prediction is unique even when the
coefficient is not.
-/

theorem minimum (A : Mat K n d) (Q : Mat K n r) (R : Mat K r d)
    (fac : Factor A Q R) (ortho : Orthonormal Q) (onto : Onto R)
    (b : Vec K n) :
    (∃ x, Minimizes A b x ∧ loss A b x = sq (residual Q b)) ∧
    (∀ u, Minimizes A b u ↔ mv R u = mv (tr Q) b) := by
  obtain ⟨x,hx⟩ := onto (mv (tr Q) b)
  have p := projection A Q R fac ortho b
  have low (u : Vec K d) : sq (residual Q b) ≤ loss A b u := by
    rw [p]
    have := sq_nonneg (sub (mv R u) (mv (tr Q) b))
    grind
  have exact_fit (u : Vec K d) :
      loss A b u = sq (residual Q b) ↔ mv R u = mv (tr Q) b := by
    rw [p, ← sq_sub_zero]
    grind
  have ex := (exact_fit x).2 hx
  constructor
  · refine ⟨x,?_,ex⟩
    intro u
    rw [ex]
    exact low u
  · intro u
    constructor
    · intro hu
      apply (exact_fit u).1
      have := hu x
      have := low u
      grind
    · intro hu v
      rw [(exact_fit u).2 hu]
      exact low v

theorem prediction (A : Mat K n d) (Q : Mat K n r) (R : Mat K r d)
    (fac : Factor A Q R) (ortho : Orthonormal Q) (onto : Onto R)
    (b : Vec K n) (x : Vec K d) (h : Minimizes A b x) :
    mv A x = mv Q (mv (tr Q) b) ∧ loss A b x = sq (residual Q b) := by
  have u := ((minimum A Q R fac ortho onto b).2 x).1 h
  rw [fac,u,projection A Q R fac ortho,u,
    (sq_sub_zero _ _).2 rfl]
  grind

/-!
## Normal equations without a rank hypothesis

Write v for the residual Ax minus b. If the normal equation holds,
the residual is perpendicular to every possible change A times h.
Conversely, to verify the normal equation it suffices to use A transpose
times v as h. The inner product becomes its squared length.

To see why optimality forces perpendicularity, inspect one line through
a minimizer x. The trial coefficient is x minus t times h. The change
in loss is a times t squared minus twice c times t, where a is the
squared length of Ah and c its pairing with v. At positive a choose
t equal to c over a and clear its denominator. If a vanishes, Ah is
zero and c vanishes directly. This proof avoids both differentiation
and division by the Gram matrix.
-/

def Normal (A : Mat K n d) (b : Vec K n) (x : Vec K d) :=
  mv (tr A) (sub (mv A x) b) = (fun _ => 0)

theorem all_directions (A : Mat K n d) (v : Vec K n) :
    mv (tr A) v = (fun _ => 0) ↔
      ∀ h, dot (mv A h) v = 0 := by
  constructor
  · intro e h
    rw [dot_adj,e,dot_zero]
  · intro h
    have z := h (mv (tr A) v)
    rw [dot_adj] at z
    exact (sq_zero _).1 z

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem line (A : Mat K n d) (b : Vec K n) (x h : Vec K d) (t : K) :
    loss A b (mix 1 (-t) x h) =
      loss A b x + t^2 * sq (mv A h) -
        2*t * dot (mv A h) (sub (mv A x) b) := by
  let v := sub (mv A x) b
  let w := mv A h
  have e : sub (mv A (mix 1 (-t) x h)) b = mix 1 (-t) v w := by
    rw [mv_mix]
    funext i
    unfold v w sub mix
    grind
  unfold loss
  rw [e]
  change sq (mix 1 (-t) v w) = sq v + t^2 * sq w - 2*t * dot w v
  unfold sq
  rw [dot_mix, dot_swap (mix 1 (-t) v w) v, dot_mix,
    dot_swap (mix 1 (-t) v w) w, dot_mix, dot_swap v w]
  grind

theorem stationary (a c : K) (ha : 0 < a)
    (h : ∀ t, 0 ≤ t^2 * a - 2*t*c) : c = 0 := by
  have p := h (c/a)
  have q := OrderedRing.mul_le_mul_of_nonneg_left p
    (show 0 ≤ a by grind)
  have e := Field.div_mul_cancel (x := c) (y := a) (by grind)
  have := OrderedRing.sq_nonneg (a := c)
  have cancel (t : K) (g : t*a = c) :
      a * (t^2 * a - 2*t*c) = -(c^2) := by
    rw [← g]
    grind
  rw [cancel _ e,Semiring.mul_zero] at q
  apply square_zero
  grind

theorem optimal_normal (A : Mat K n d) (b : Vec K n) (x : Vec K d)
    (optimal : Minimizes A b x) : Normal A b x := by
  apply (all_directions A _).2
  intro h
  have p := sq_nonneg (mv A h)
  by_cases z : sq (mv A h) = 0
  · rw [(sq_zero _).1 z,dot_swap,dot_zero]
  · apply stationary (sq (mv A h)) _ (by grind)
    intro t
    have := optimal (mix 1 (-t) x h)
    rw [line] at this
    grind

theorem excess (A : Mat K n d) (b : Vec K n) (x u : Vec K d)
    (h : Normal A b x) :
    loss A b u = loss A b x + sq (sub (mv A u) (mv A x)) := by
  have e : mix 1 (-1) x (sub x u) = u := by
    funext i
    unfold mix sub
    grind
  have cross := (all_directions A _).1 h (sub x u)
  have k := line A b x (sub x u) 1
  rw [e,cross,mv_sub,expand,dot_swap (mv A x) (mv A u)] at k
  rw [expand]
  grind

theorem normal_iff (A : Mat K n d) (b : Vec K n) (x : Vec K d) :
    Normal A b x ↔ Minimizes A b x := by
  constructor
  · intro h u
    rw [excess A b x u h]
    have := sq_nonneg (sub (mv A u) (mv A x))
    grind
  · exact optimal_normal A b x

/-!
All minimizers give the same fitted vector. Subtracting any two optimal
coefficient vectors therefore produces a kernel vector. Conversely every
coefficient with the same prediction is optimal. This gives a description
of the entire solution set without presuming a choice of basis.
-/

theorem solution_set (A : Mat K n d) (b : Vec K n) (x u : Vec K d)
    (h : Minimizes A b x) :
    (Minimizes A b u ↔ mv A u = mv A x) ∧
    (Minimizes A b u ↔ mv A (sub u x) = (fun _ => 0)) := by
  have t : Minimizes A b u ↔ mv A u = mv A x := by
    constructor
    · intro hu
      have p := excess A b x u (optimal_normal _ _ _ h)
      have q := hu x
      have := sq_nonneg (sub (mv A u) (mv A x))
      apply (sq_sub_zero _ _).1
      grind
    · intro eq y
      unfold loss
      rw [eq]
      exact h y
  exact ⟨t, by rw [mv_sub, ← sq_zero, sq_sub_zero]; exact t⟩

/-!
## Proposition 2.2. A two-row design over the scalar field

Take the direction (3,4) and its perpendicular (−4,3). The four
relations for the two normalized directions give their squared lengths,
their pairing and the reconstruction of arbitrary data from the two
inner products. This last equality establishes spanning. The two
coordinates of a linear combination can be recovered by the same inner
products, so the representation is unique.
-/

def along (p q : K) := 3*p + 4*q
def across (p q : K) := -4*p + 3*q

def two (x p q : K) := (3*x-p)^2 + (4*x-q)^2
def estimate (p q : K) := along p q / 25
def floorLoss (p q : K) := (across p q)^2 / 25

theorem basis (p q : K) :
    let a : K := 3/5
    let b : K := 4/5
    let u := a*p + b*q
    let v := -b*p + a*q
    (a^2 + b^2 = 1) ∧ ((-b)^2 + a^2 = 1) ∧
    (a*(-b) + b*a = 0) ∧
    (a*u - b*v = p ∧ b*u + a*v = q) ∧
    ∀ s t, a*s - b*t = p → b*s + a*t = q → s = u ∧ t = v := by
  dsimp only
  have e : (3/5 : K)^2 + (4/5 : K)^2 = 1 := by grind
  refine ⟨e,by grind,by grind,?_,?_⟩
  · constructor <;> grind
  · intro s t x y
    rw [← x, ← y]
    constructor <;> grind

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem resolved (x p q : K) :
    along (3*x-p) (4*x-q) = 25*x - 3*p - 4*q ∧
    across (3*x-p) (4*x-q) = 4*p - 3*q ∧
    25 * two x p q = (25*x - 3*p - 4*q)^2 + (4*p - 3*q)^2 := by
  unfold along across two
  grind

/-!
After dividing the objective identity by twenty-five, the coefficient
gap is an ordinary nonnegative square times twenty-five. It vanishes
only at the stated coefficient. In particular the remaining term is the
minimum squared residual over all coefficients in K.
-/

theorem coefficient_gap (x p q : K) :
    two x p q = 25 * (x - estimate p q)^2 + floorLoss p q := by
  have h := (resolved x p q).2.2
  unfold estimate floorLoss along across
  grind

theorem coefficient_optimum (p q : K) :
    two (estimate p q) p q = floorLoss p q ∧
    ∀ x, floorLoss p q ≤ two x p q ∧
      (two x p q = floorLoss p q ↔ x = estimate p q) := by
  constructor
  · rw [coefficient_gap]
    grind
  · intro x
    rw [coefficient_gap]
    have := OrderedRing.sq_nonneg (a := x - estimate p q)
    refine ⟨by grind,?_,?_⟩
    · intro h
      have := square_zero (x-estimate p q) (by grind)
      grind
    · intro h
      rw [h]
      grind

/-!
## Exercise 2.3. An exact coefficient and a nonzero residual

The along numerator is fifty. At coefficient two, the fitted vector
is (6,8), so data minus fit is (−4,3). Its pairing with (3,4)
vanishes. The squared residual is twenty-five at the unique optimum
and fifty at coefficient three. The latter incurs exactly twenty-five
units of avoidable loss.
-/

theorem example_values :
    along (2:K) 11 = 50 ∧ across (2:K) 11 = 25 ∧
    estimate (2:K) 11 = 2 ∧ floorLoss (2:K) 11 = 25 ∧
    two (2:K) 2 11 = 25 ∧ two (3:K) 2 11 = 50 ∧
    two (3:K) 2 11 - two 2 2 11 = 25 := by
  unfold estimate floorLoss two along across
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem example_triangle :
    3*(2:K) = 6 ∧ 4*(2:K) = 8 ∧
    2-3*(2:K) = -4 ∧ 11-4*(2:K) = 3 ∧
    along (2-3*(2:K)) (11-4*2) = 0 := by
  unfold along
  grind

theorem example_optimum (x : K) :
    25 ≤ two x 2 11 ∧ (two x 2 11 = 25 ↔ x = 2) := by
  have h := (coefficient_optimum (2:K) 11).2 x
  obtain ⟨_,_,a,b,_⟩ := example_values (K := K)
  rw [a,b] at h
  exact h

/-!
## Exercise 2.4. Duplicate columns

An apparent second unknown enters only through the sum. At every
optimal pair its sum is two. The squared coefficient norm then exceeds
two by precisely half the squared difference. Since the balanced pair
is feasible, it attains this lower bound and is the unique shortest
solution. Using squared length avoids the need for square roots.
-/

def duplicate (x y : K) :=
  (3*x + 3*y - 2)^2 + (4*x + 4*y - 11)^2

def BestPair (x y : K) := ∀ u v, duplicate x y ≤ duplicate u v

def Shortest (x y : K) :=
  BestPair x y ∧ ∀ u v, BestPair u v → x^2 + y^2 ≤ u^2 + v^2

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem duplicate_sum (x y : K) :
    duplicate x y = two (x+y) 2 11 ∧
    2*(x^2+y^2) = (x+y)^2 + (x-y)^2 := by
  unfold duplicate two
  grind

theorem all_pairs (x y : K) :
    BestPair x y ↔ x+y = 2 := by
  obtain ⟨a,b⟩ := example_optimum (x+y)
  constructor
  · intro h
    have k := h 1 1
    rw [(duplicate_sum x y).1,(duplicate_sum 1 1).1] at k
    have j : two (1+1:K) 2 11 = 25 :=
      (example_optimum (1+1:K)).2.mpr (by grind)
    exact b.mp (by grind)
  · intro h u v
    rw [(duplicate_sum x y).1, (duplicate_sum u v).1, b.mpr h]
    exact (example_optimum (u+v)).1

theorem length_gap (x y : K) (h : BestPair x y) :
    duplicate x y = 25 ∧
    2*(x^2+y^2) = 4 + (x-y)^2 ∧
    2 ≤ x^2+y^2 ∧ (x^2+y^2 = 2 ↔ x = 1 ∧ y = 1) := by
  have s := (all_pairs x y).mp h
  obtain ⟨a,b⟩ := duplicate_sum x y
  rw [s] at b
  have u := OrderedRing.sq_nonneg (a := x-y)
  rw [a, (example_optimum (x+y)).2.mpr s]
  refine ⟨rfl, by grind, by grind, ?_, ?_⟩
  · intro e
    have := square_zero (x-y) (by grind)
    grind
  · rintro ⟨rfl,rfl⟩
    grind

theorem shortest_pair (x y : K) :
    Shortest x y ↔ x = 1 ∧ y = 1 := by
  have best : BestPair (1:K) 1 := (all_pairs _ _).2 (by grind)
  constructor
  · rintro ⟨p,h⟩
    have u := h 1 1 best
    obtain ⟨_,_,l,e⟩ := length_gap x y p
    exact e.mp (by grind)
  · rintro ⟨rfl,rfl⟩
    refine ⟨best,?_⟩
    intro u v h
    have := (length_gap u v h).2.2.1
    grind

end C26.Fit
