import C26Lab.Fit

set_option warningAsError true

namespace C26.Transfer

open Lean.Grind C26.Fit

/-!
# Chapters 6 and 7. What a sketch must preserve

The residual depends on the minimizer selected after the sketch is
drawn. Thus a guarantee on one candidate residual is not yet enough.
Here a single embedding event concerns the matrix A and the response b.
Its quantifiers range over all coefficient vectors x and all multiples
of b. The same event will be used for the ordinary transfer estimate
and for a sharper estimate using the normal equations.

We work over a linearly ordered field, including real scalars. All
losses are squared lengths. Chapter 2 supplies the finite matrix
operations and a rank-independent characterization of minimizers.
-/

variable {K : Type} [Field K] {n d k : Nat}

def compose (S : Mat K k n) (A : Mat K n d) : Mat K k d :=
  fun i => mv (tr A) (S i)

theorem compose_apply (S : Mat K k n) (A : Mat K n d)
    (x : Vec K d) : mv (compose S A) x = mv S (mv A x) := by
  funext i
  change dot (mv (tr A) (S i)) x = dot (S i) (mv A x)
  rw [dot_swap, ← dot_adj, dot_swap]

theorem compressed_loss (S : Mat K k n) (A : Mat K n d)
    (b : Vec K n) (x : Vec K d) :
    loss (compose S A) (mv S b) x =
      sq (mv S (sub (mv A x) b)) := by
  unfold loss
  rw [compose_apply,mv_sub]

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

def Band (e f g : K) := (1-e)*f ≤ g ∧ g ≤ (1+e)*f

def Embeds (S : Mat K k n) (A : Mat K n d) (b : Vec K n) (e : K) :=
  ∀ (x : Vec K d) (t : K),
    let z := mix 1 t (mv A x) b
    Band e (sq z) (sq (mv S z))

omit [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem residual_band (S : Mat K k n) (A : Mat K n d)
    (b : Vec K n) (e : K) (h : Embeds S A b e) (x : Vec K d) :
    Band e (loss A b x) (loss (compose S A) (mv S b) x) := by
  have t := h x (-1)
  have row : mix 1 (-1) (mv A x) b = sub (mv A x) b := by
    funext i
    unfold mix sub
    grind
  dsimp only at t
  rw [row] at t
  rw [compressed_loss]
  exact t

/-!
## Theorem 6.1. A chain of three inequalities

With denominator q the losses at the two candidates are f and u,
and the corresponding compressed losses are g and v. Only two sides
of the two bands are needed. The cleared form uses nonnegative q.
The book's natural-number version has that condition automatically.
-/

theorem cleared (p q f g u v : K) (hq : 0 ≤ q)
    (h : (q-p)*f ≤ q*g ∧ q*g ≤ (q+p)*f)
    (j : (q-p)*u ≤ q*v ∧ q*v ≤ (q+p)*u)
    (better : v ≤ g) :
    (q-p)*u ≤ (q+p)*f := by
  have := OrderedRing.mul_le_mul_of_nonneg_left better hq
  grind

theorem exact_transfer (S : Mat K k n) (A : Mat K n d) (b : Vec K n)
    (e : K) (h : Embeds S A b e) (u : Vec K d)
    (opt : Minimizes (compose S A) (mv S b) u) (x : Vec K d) :
    (1-e)*loss A b u ≤ (1+e)*loss A b x := by
  have := (residual_band S A b e h u).1
  have := (residual_band S A b e h x).2
  have := opt x
  grind

theorem cancel_pos (a x y : K) (ha : 0 < a) (h : a*x ≤ a*y) :
    x ≤ y := by
  by_cases bad : y < x
  · have := OrderedRing.mul_lt_mul_of_pos_left bad ha
    grind
  · grind

theorem comparison (S : Mat K k n) (A : Mat K n d) (b : Vec K n)
    (e : K) (h : Embeds S A b e) (lt : e < 1) (u : Vec K d)
    (opt : Minimizes (compose S A) (mv S b) u) (x : Vec K d) :
    loss A b u ≤ (1+e)/(1-e) * loss A b x := by
  have p : 0 < 1-e := by grind
  have q := Field.div_mul_cancel (x := 1+e) (y := 1-e) (by grind)
  have t := exact_transfer S A b e h u opt x
  apply cancel_pos (1-e) _ _ p
  have eq : (1-e)*((1+e)/(1-e)*loss A b x) =
      (1+e)*loss A b x := by
    have f : (1-e)*((1+e)/(1-e)) = 1+e := by grind
    rw [← Semiring.mul_assoc,f]
  rw [eq]
  exact t

/-!
## Exercise 6.2. Squared loss versus residual length

For the comparison factor to be at most the square of eleven tenths
one must have 100 times the numerator at most 121 times the denominator.
The equivalence below includes equality at the cutoff. To pass back to
lengths, a forbidden strict inequality would persist upon squaring two
nonnegative numbers.

If an original exact fit exists, no ratio is needed at all. The lower
factor is positive and the optimal original loss vanishes. The same
reasoning on the columns alone gives equality of the null spaces. If
the system is consistent, subtract one exact solution from an arbitrary
candidate and use that null-space result.
-/

theorem cutoff (e : K) (lt : e < 1) :
    (1+e)/(1-e) ≤ (11/10 : K)^2 ↔ e ≤ 21/221 := by
  have h : 0 < 1-e := by grind
  have t : (1-e)*((1+e)/(1-e)) = 1+e := by grind
  constructor
  · intro b
    have := OrderedRing.mul_le_mul_of_nonneg_left b
      (show 0 ≤ 1-e by grind)
    rw [t] at this
    grind
  · intro b
    apply cancel_pos (1-e) _ _ h
    rw [t]
    grind

theorem norm_target (r s : K) (hs : 0 ≤ s)
    (h : r^2 ≤ (11/10 : K)^2*s^2) : r ≤ (11/10 : K)*s := by
  by_cases b : (11/10 : K)*s < r
  · have a : 0 < r - (11/10 : K)*s := by grind
    have c : 0 < r + (11/10 : K)*s := by grind
    have p := OrderedRing.mul_pos a c
    have q : (r - (11/10 : K)*s)*(r + (11/10 : K)*s) =
        r^2 - (11/10 : K)^2*s^2 := by grind
    rw [q] at p
    grind
  · grind

theorem ten_percent (S : Mat K k n) (A : Mat K n d)
    (b : Vec K n) (e : K) (h : Embeds S A b e) (he : e ≤ 21/221)
    (u : Vec K d) (opt : Minimizes (compose S A) (mv S b) u)
    (x : Vec K d) (r s : K) (hs : 0 ≤ s)
    (hr : r^2 = loss A b u) (ht : s^2 = loss A b x) :
    r ≤ (11/10 : K)*s := by
  have lt : e < 1 := by grind
  have t := comparison S A b e h lt u opt x
  have p := OrderedRing.mul_le_mul_of_nonneg_right
    ((cutoff e lt).2 he) (OrderedRing.sq_nonneg (a := s))
  rw [ht] at p
  apply norm_target r s hs
  rw [hr,ht]
  grind

theorem recover (S : Mat K k n) (A : Mat K n d)
    (b : Vec K n) (e : K) (h : Embeds S A b e) (lt : e < 1)
    (u : Vec K d) (opt : Minimizes (compose S A) (mv S b) u)
    (x : Vec K d) (hx : mv A x = b) : mv A u = b := by
  have z : loss A b x = 0 := (sq_sub_zero _ _).2 hx
  have t := exact_transfer S A b e h u opt x
  rw [z,Semiring.mul_zero] at t
  have p : loss A b u ≤ 0 := by
    apply cancel_pos (1-e) _ _ (by grind)
    rw [Semiring.mul_zero]
    exact t
  have a : 0 ≤ loss A b u := sq_nonneg _
  exact (sq_sub_zero _ _).1 (show loss A b u = 0 by grind)

def OnColumns (S : Mat K k n) (A : Mat K n d) :=
  ∀ x, mv S (mv A x) = (fun _ => 0) → mv A x = (fun _ => 0)

theorem columns (S : Mat K k n) (A : Mat K n d) (b : Vec K n)
    (e : K) (h : Embeds S A b e) (lt : e < 1) : OnColumns S A := by
  intro x z
  have t := h x 0
  have f : mix 1 0 (mv A x) b = mv A x := by
    funext i
    unfold mix
    grind
  dsimp only at t
  rw [f] at t
  have p := t.1
  rw [(sq_zero _).2 z] at p
  have a : sq (mv A x) ≤ 0 := by
    apply cancel_pos (1-e) _ _ (by grind)
    rw [Semiring.mul_zero]
    exact p
  have := sq_nonneg (mv A x)
  exact (sq_zero _).1 (by grind)

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem kernel (S : Mat K k n) (A : Mat K n d)
    (inj : OnColumns S A) (x : Vec K d) :
    mv (compose S A) x = (fun _ => 0) ↔ mv A x = (fun _ => 0) := by
  rw [compose_apply]
  constructor
  · exact inj x
  · intro e
    rw [e]
    funext i
    exact dot_zero _

theorem consistent (S : Mat K k n) (A : Mat K n d)
    (inj : OnColumns S A) (b : Vec K n) (x : Vec K d)
    (fit : mv A x = b) (u : Vec K d) :
    mv (compose S A) u = mv S b ↔ mv A u = b := by
  have h := kernel S A inj (sub u x)
  rw [mv_sub,mv_sub,compose_apply S A x,fit] at h
  rw [← sq_zero, ← sq_zero,sq_sub_zero,sq_sub_zero] at h
  exact h

/-!
## Example 6.3. Why the response matters

Use the first coordinate vector as the design and the second as the
response. The row (1,M) preserves the entire design axis. Its unique
best coefficient M can be arbitrarily bad on the original problem.
In particular, choosing M equal to one more than a natural budget
exceeds that budget. Both minimizers are exhibited explicitly.
-/

def row (M x y : K) := x + M*y
def original (x : K) := x^2 + 1
def sketched (M x : K) := row M x (-1) ^ 2

theorem bad_response (M x : K) :
    row M x 0 = x ∧ original (0:K) = 1 ∧ 1 ≤ original x ∧
    (original x = 1 ↔ x = 0) ∧
    sketched M M = 0 ∧ 0 ≤ sketched M x ∧
    (sketched M x = 0 ↔ x = M) ∧ original M = 1 + M^2 := by
  have a := OrderedRing.sq_nonneg (a := x)
  have b := OrderedRing.sq_nonneg (a := row M x (-1))
  unfold original sketched row at *
  refine ⟨by grind, by grind, by grind, ⟨?_,?_⟩,
    by grind, b, ⟨?_,?_⟩, by grind⟩
  · intro h
    exact square_zero _ (by grind)
  · intro h
    rw [h]
    grind
  · intro h
    have := square_zero _ h
    grind
  · intro h
    rw [h]
    grind

theorem exceeds (B : K) (h : 0 ≤ B) :
    row (B+1) (B+1) (-1) = 0 ∧ B < original (B+1) := by
  have := OrderedRing.sq_nonneg (a := B)
  unfold original row
  grind

theorem integer_budget (B : Nat) (x : Int) :
    x + ((B : Int)+1)*0 = x ∧
    ((B : Int)+1) + ((B : Int)+1)*(-1) = 0 ∧
    B < (B+1)^2 + 1 := by
  refine ⟨by grind,by grind,?_⟩
  rw [Nat.pow_two,Nat.mul_add,Nat.mul_one]
  omega

/-!
## Exercise 6.4. What remains after an approximate solve

An upper bound on a compressed minimum follows by evaluating the
compressed objective at the original comparison point. Multiplying it
by a nonnegative solver factor and adding the tolerance proves the
joint estimate. For the given numbers an allowed real loss f must
satisfy 4f at most 300 plus five times the additive tolerance. To see
why the cutoff cannot be improved, test the very endpoint of this
interval. It is nonnegative when the tolerance is nonnegative.
-/

theorem approximate (S : Mat K k n) (A : Mat K n d) (b : Vec K n)
    (e : K) (h : Embeds S A b e) (u x : Vec K d)
    (tau eta lower : K) (t : 0 ≤ tau)
    (l : lower ≤ loss (compose S A) (mv S b) x)
    (hsol : loss (compose S A) (mv S b) u ≤ (1+tau)*lower + eta) :
    (1-e)*loss A b u ≤ (1+tau)*(1+e)*loss A b x + eta := by
  have f := (residual_band S A b e h u).1
  have g := (residual_band S A b e h x).2
  have p := OrderedRing.mul_le_mul_of_nonneg_left
    (show lower ≤ (1+e)*loss A b x by grind)
    (show 0 ≤ 1+tau by grind)
  rw [Semiring.mul_assoc]
  grind

theorem tolerance (eta : K) (h : 0 ≤ eta) :
    (∀ f : K, 0 ≤ f → (1-1/5)*f ≤ (1+1/5)*50 + eta → f ≤ 80) ↔
    eta ≤ 4 := by
  constructor
  · intro p
    have := p ((300+5*eta)/4) (by grind) (by grind)
    grind
  · intro a f _ l
    grind

theorem integer_tolerance (eta : Nat) :
    (6*50 + 5*eta ≤ 4*80 ↔ eta ≤ 4) ∧
    4*80 < 6*50 + 5*5 := by omega

/-!
## Theorem 7.1. A second-order budget from the same event

Write u for the prediction difference and v for the residual of the
returned fit, using design minus response. In the original space
their inner product is the squared length of u. After sketching their
inner product is zero. Instead of introducing square roots, test the
embedding on u plus t times v and u minus t times v. They have equal
compressed energies, so the lower band of the first is at most the
upper band of the second. Writing U and V for the two original
energies, cancellation gives twice t times U at most e times the
quantity U plus t squared times V.

At positive distortion choose t equal to e and cancel the common
positive factor. At zero distortion take t equal to one instead.
Either choice gives U at most e squared times V. The original
projection identity then gives the stated budget. This proof makes
no uniqueness or full-rank assumption on the two minimizers.
-/

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem metric (u v : Vec K n) (t : K) :
    sq (mix 1 t u v) = sq u + 2*t*dot u v + t^2*sq v := by
  unfold sq
  rw [dot_mix, dot_swap (mix 1 t u v) u, dot_mix,
    dot_swap (mix 1 t u v) v, dot_mix, dot_swap v u]
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem pairing (A : Mat K n d) (b : Vec K n) (x u : Vec K d)
    (perp : ∀ h, dot (mv A h) (sub (mv A x) b) = 0) :
    dot (mv A (sub u x)) (sub (mv A u) b) = sq (mv A (sub u x)) := by
  have h := perp (sub u x)
  rw [dot_sub] at h
  rw [dot_sub]
  unfold sq
  rw [mv_sub A u x, dot_sub]
  rw [mv_sub] at h
  grind

theorem polar (e U V : K) (he : 0 ≤ e)
    (h : ∀ t : K, (1-e)*(U + 2*t*U + t^2*V) ≤
                  (1+e)*(U + 2*(-t)*U + (-t)^2*V)) :
    U ≤ e^2*V := by
  by_cases z : e = 0
  · subst e
    have := h 1
    grind
  · have p := h e
    apply cancel_pos e _ _ (by grind)
    grind

theorem sharp_transfer (S : Mat K k n) (A : Mat K n d)
    (b : Vec K n) (e : K) (he : 0 ≤ e) (h : Embeds S A b e)
    (x u : Vec K d) (hx : Minimizes A b x)
    (hu : Minimizes (compose S A) (mv S b) u) :
    sq (sub (mv A u) (mv A x)) ≤ e^2 * loss A b u ∧
    (1-e^2)*loss A b u ≤ loss A b x := by
  let w := mv A (sub u x)
  let v := sub (mv A u) b
  have p : dot w v = sq w :=
    pairing A b x u ((all_directions A _).1 (optimal_normal _ _ _ hx))
  have q : dot (mv S w) (mv S v) = 0 := by
    have z := (all_directions (compose S A) _).1
      (optimal_normal _ _ _ hu) (sub u x)
    rw [compose_apply,compose_apply, ← mv_sub] at z
    exact z
  have inside (t : K) : Band e (sq (mix 1 t w v))
      (sq (mv S (mix 1 t w v))) := by
    let c := mix 1 t (sub u x) u
    have eq : mix 1 (-t) (mv A c) b = mix 1 t w v := by
      unfold c w v
      rw [mv_mix]
      funext i
      unfold mix sub
      grind
    have k := h c (-t)
    dsimp only at k
    rw [eq] at k
    exact k
  have key : sq w ≤ e^2*sq v := by
    apply polar e _ _ he
    intro t
    have l := (inside t).1
    have r := (inside (-t)).2
    rw [metric,mv_mix,metric,p,q] at l r
    grind
  unfold w v at key
  rw [mv_sub] at key
  change sq (sub (mv A u) (mv A x)) ≤ e^2*loss A b u at key
  have j := excess A b x u (optimal_normal A b x hx)
  exact ⟨key, by grind⟩

theorem budget (p q U E : K) (h : q^2*U ≤ p^2*(U+E)) :
    (q^2-p^2)*(U+E) ≤ q^2*E := by
  grind

theorem ratio (e U E : K) (he : 0 ≤ e) (lt : e < 1)
    (h : U ≤ e^2*(U+E)) :
    U ≤ e^2*E/(1-e^2) ∧ U+E ≤ E/(1-e^2) := by
  have p : 0 < 1-e^2 := by
    have := OrderedRing.mul_pos (show 0 < 1-e by grind)
      (show 0 < 1+e by grind)
    grind
  have a : (1-e^2)*(e^2*E/(1-e^2)) = e^2*E := by grind
  have b : (1-e^2)*(E/(1-e^2)) = E := by grind
  constructor <;> apply cancel_pos _ _ _ p
  · rw [a]
    grind
  · rw [b]
    grind

/-!
## Exercise 7.2. The cost of discarding the angle

The same target loss determines two different inequalities for e.
Their sharp boundaries are most convenient in terms of e squared for
the improved result and e itself for the old one. We quote the inverse
squared distortions exactly, before rounding sketch dimensions.
-/

theorem precision (e : K) (he : 0 ≤ e) (lt : e < 1) :
    (1/(1-e^2) ≤ 101/100 ↔ 101*e^2 ≤ 1) ∧
    ((1+e)/(1-e) ≤ 101/100 ↔ 201*e ≤ 1) := by
  have p : 0 < 1-e^2 := by
    have := OrderedRing.mul_pos (show 0 < 1-e by grind)
      (show 0 < 1+e by grind)
    grind
  have a : (1-e^2)*(1/(1-e^2)) = 1 := by grind
  have b : (1-e)*((1+e)/(1-e)) = 1+e := by grind
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1-e^2 by grind)
    rw [a] at this
    grind
  · intro h
    apply cancel_pos _ _ _ p
    rw [a]
    grind
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1-e by grind)
    rw [b] at this
    grind
  · intro h
    apply cancel_pos (1-e) _ _ (by grind)
    rw [b]
    grind

theorem sizes (e : K) (h : 101*e^2 = 1) :
    1/e^2 = 101 ∧ 1/(1/201:K)^2 = 40401 ∧
    (40401:K) = 400*101+1 := by
  have t : e^2 ≠ 0 := by grind
  have u := Field.mul_inv_cancel t
  grind

/-!
## Exercises in attainment. From a triple to an actual sketch

Let a, b, c be positive and satisfy the Pythagorean relation. We start
with the unnormalized Gram matrix. Subtracting c squared from both
diagonal entries leaves a symmetric perturbation D. Applying D twice
scales both coordinates by a squared times c squared. At the triple
three, four, five, its entries are minus nine, twelve, twelve and nine.
This proves the metric identity of Proposition 7.3 independently of
the choice of factorization.

Write G for the normalized matrix and S for a triangular factor.
Applied to (x,y), S returns the pair with first coordinate (bx+ay)/c
and second coordinate y. It uses no extra square roots. Its squared
length is the quadratic form of G. The two eigenvectors of G exhibited
below are nonzero because b is positive.
-/

def perturb (a b x y : K) :=
  (-a^2*x + a*b*y, a*b*x + a^2*y)

def gram (a b c x y : K) :=
  ((b^2*x + a*b*y)/c^2, (a*b*x + (c^2+a^2)*y)/c^2)

def energy (a b c x y : K) :=
  ((b*x+a*y)/c)^2 + y^2

def Eigen (a b c t : K) :=
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ gram a b c x y = (t*x, t*y)

structure Triple (a b c : K) : Prop where
  left : 0 < a
  right : 0 < b
  hyp : 0 < c
  relation : a^2 + b^2 = c^2

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem extremal_metric (x y : K) :
    (-9*x+12*y)^2 + (12*x+9*y)^2 = 225*(x^2+y^2) ∧
    -9*(-9*x+12*y)+12*(12*x+9*y) = 225*x ∧
    12*(-9*x+12*y)+9*(12*x+9*y) = 225*y := by
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K] in
theorem perturbation (a b c x y : K) (h : a^2 + b^2 = c^2) :
    let z := perturb a b x y
    perturb a b z.1 z.2 = (a^2*c^2*x,a^2*c^2*y) ∧
    z.1^2 + z.2^2 = a^2*c^2*(x^2+y^2) := by
  dsimp only [perturb]
  rw [← h,Prod.mk.injEq]
  grind

theorem hypotenuse (a b c : K) (h : Triple a b c) :
    a < c ∧ 0 < c^2 ∧ 0 < b^2 ∧ 0 < a/c ∧ a/c < 1 := by
  obtain ⟨p,q,r,s⟩ := h
  have b2 : 0 < b^2 := by
    have := OrderedRing.mul_pos q q
    grind
  have c2 : 0 < c^2 := by
    have := OrderedRing.mul_pos r r
    grind
  have lt : a < c := by
    by_cases z : c ≤ a
    · have := OrderedRing.mul_nonneg
        (show 0 ≤ a-c by grind) (show 0 ≤ a+c by grind)
      grind
    · grind
  have e : (a/c)*c = a := Field.div_mul_cancel (by grind)
  refine ⟨lt,c2,b2,?_,?_⟩
  · by_cases z : a/c ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right z
        (show 0 ≤ c by grind)
      grind
    · grind
  · by_cases z : 1 ≤ a/c
    · have := OrderedRing.mul_le_mul_of_nonneg_right z
        (show 0 ≤ c by grind)
      grind
    · grind

theorem scaled_gram (a b c x y : K) (h : Triple a b c) :
    c^2*(gram a b c x y).1 = c^2*x + (perturb a b x y).1 ∧
    c^2*(gram a b c x y).2 = c^2*y + (perturb a b x y).2 := by
  have hc := (hypotenuse a b c h).2.1
  have mul (z : K) : c^2*(z/c^2) = z := by grind
  dsimp only [gram,perturb]
  rw [mul,mul,← h.relation]
  grind

theorem factor_energy (a b c x y : K) (h : Triple a b c) :
    c^2*energy a b c x y = (b*x+a*y)^2 + c^2*y^2 ∧
    energy a b c x y =
      x*(gram a b c x y).1 + y*(gram a b c x y).2 := by
  have hc := h.hyp
  have hn := (hypotenuse a b c h).2.1
  have mul (z : K) : c^2*(z/c^2) = z := by grind
  have f : c*((b*x+a*y)/c) = b*x+a*y := by grind
  have eq : c^2*energy a b c x y = (b*x+a*y)^2 + c^2*y^2 := by
    unfold energy
    have k := congrArg (fun v => v^2) f
    grind
  refine ⟨eq,?_⟩
  dsimp only [gram]
  have p := mul (b^2*x+a*b*y)
  have q := mul (a*b*x+(c^2+a^2)*y)
  have cancel (u v : K) (e : c^2*u = c^2*v) : u = v := by
    have := Field.mul_inv_cancel (show c^2 ≠ 0 by grind)
    grind
  apply cancel
  rw [eq]
  grind

theorem eigenvectors (a b c : K) (h : Triple a b c) :
    Eigen a b c (1+a/c) ∧ Eigen a b c (1-a/c) := by
  have hc := h.hyp
  have hb := h.right
  have hn := (hypotenuse a b c h).2.1
  have e : c^2 * (a/c) = a*c := by grind
  have cancel (u v : K) (f : c^2*u = c^2*v) : u = v := by
    have := Field.mul_inv_cancel (show c^2 ≠ 0 by grind)
    grind
  constructor
  · refine ⟨b,a+c,Or.inl (by grind),?_⟩
    obtain ⟨p,q⟩ := scaled_gram a b c b (a+c) h
    dsimp only [perturb] at p q
    have s := h.relation
    apply Prod.ext <;> apply cancel <;> dsimp only <;> grind
  · refine ⟨b,a-c,Or.inl (by grind),?_⟩
    obtain ⟨p,q⟩ := scaled_gram a b c b (a-c) h
    dsimp only [perturb] at p q
    have s := h.relation
    apply Prod.ext <;> apply cancel <;> dsimp only <;> grind

/-!
### A certificate of the two sides of the band

No spectral theorem is needed. Multiply each slack in the embedding
inequalities by (c+a)c².
The lower slack becomes a times the square of (bx + (c+a)y).
The upper slack becomes a times the square of ((c+a)x − by).
The proof exposes the squares before cancelling the positive factor.
-/

theorem all_plane (a b c x y : K) (h : Triple a b c) :
    Band (a/c) (x^2+y^2) (energy a b c x y) := by
  have ha := h.left
  have hc := h.hyp
  have h2 := (hypotenuse a b c h).2.1
  have pos := OrderedRing.mul_pos (show 0 < c+a by grind) h2
  have t := (factor_energy a b c x y h).1
  have e : c^2 * (a/c) = a*c := by grind
  have s := h.relation
  have u := OrderedRing.mul_nonneg (show 0 ≤ a by grind)
    (OrderedRing.sq_nonneg (a := b*x + (c+a)*y))
  have v := OrderedRing.mul_nonneg (show 0 ≤ a by grind)
    (OrderedRing.sq_nonneg (a := (c+a)*x - b*y))
  constructor
  · apply cancel_pos _ _ _ pos
    have l : (c+a)*c^2*energy a b c x y -
        (c+a)*c^2*((1-a/c)*(x^2+y^2)) =
        a*(b*x + (c+a)*y)^2 := by grind
    grind
  · apply cancel_pos _ _ _ pos
    have l : (c+a)*c^2*((1+a/c)*(x^2+y^2)) -
        (c+a)*c^2*energy a b c x y =
        a*((c+a)*x - b*y)^2 := by grind
    grind

theorem definite (a b c x y : K) (h : Triple a b c)
    (z : x ≠ 0 ∨ y ≠ 0) : 0 < energy a b c x y := by
  have p := (hypotenuse a b c h).2.2.2.2
  have u := OrderedRing.sq_nonneg (a := x)
  have v := OrderedRing.sq_nonneg (a := y)
  have l : 0 < x^2+y^2 := by
    by_cases w : x^2+y^2 ≤ 0
    · have := square_zero x (by grind)
      have := square_zero y (by grind)
      grind
    · grind
  have := OrderedRing.mul_pos (show 0 < 1-a/c by grind) l
  have := (all_plane a b c x y h).1
  grind

/-!
## Exercise 7.4. Fit first, then evaluate

The only adjustable coordinate of the compressed residual is
(bx−a)/c. Its square vanishes exactly at x equal to a/b, and the
second coordinate remains minus one. Thus the best compressed loss is
one. The comparison with the original minimum depends on the original
loss at this very same coefficient. It attains the sharp factor.

The two equations for the coefficient and the eigenvectors both use
the normalized Gram matrix above. Clearing c squared from the first
normal equation leaves b squared times x equal to ab.
-/

theorem family_fit (a b c x : K) (h : Triple a b c) :
    energy a b c (a/b) (-1) = 1 ∧
    1 ≤ energy a b c x (-1) ∧
    ((∀ z, energy a b c x (-1) ≤ energy a b c z (-1)) ↔ x = a/b) ∧
    ((gram a b c x (-1)).1 = 0 ↔ b^2*x = a*b) ∧
    (b^2*x = a*b ↔ x = a/b) := by
  have q := h.right
  have r := h.hyp
  have b0 : b ≠ 0 := by grind
  have c0 : c^2 ≠ 0 := by
    have := (hypotenuse a b c h).2.1
    grind
  have bx : b*(a/b) = a := by grind
  have att : energy a b c (a/b) (-1) = 1 := by
    unfold energy
    rw [bx]
    grind
  have low (z : K) : 1 ≤ energy a b c z (-1) := by
    have := OrderedRing.sq_nonneg (a := (b*z+a*(-1))/c)
    unfold energy
    grind
  have eq : b^2*x = a*b ↔ x = a/b := by
    have := Field.mul_inv_cancel b0
    constructor
    · intro e
      grind
    · intro e
      rw [e]
      grind
  refine ⟨att,low x,⟨?_,?_⟩,?_,eq⟩
  · intro best
    have p := best (a/b)
    rw [att] at p
    unfold energy at p
    rw [show (-1:K)^2 = 1 by grind] at p
    have aux : ∀ y : K, y^2 + 1 ≤ 1 → y = 0 := by
      clear best low eq p att
      intro y hy
      have := OrderedRing.sq_nonneg (a := y)
      exact square_zero y (by grind)
    have z := aux _ p
    have u := Field.div_mul_cancel (x := b*x+a*(-1)) (y := c)
      (by grind)
    have := Field.mul_inv_cancel b0
    grind
  · rintro rfl z
    rw [att]
    exact low z
  · dsimp only [gram]
    have := Field.div_mul_cancel (x := b^2*x+a*b*(-1)) c0
    grind

theorem family_ratio (a b c : K) (h : Triple a b c) :
    original (0:K) = 1 ∧
    (∀ x : K, 1 ≤ original x) ∧
    original (a/b) = c^2/b^2 ∧
    original (a/b) = 1/(1-(a/c)^2) := by
  have p := h.relation
  have b0 : b ≠ 0 := Preorder.ne_of_gt h.right
  have c0 : c ≠ 0 := Preorder.ne_of_gt h.hyp
  have q := Field.mul_inv_cancel b0
  have r := Field.mul_inv_cancel c0
  have b2 : b^2 ≠ 0 := Preorder.ne_of_gt (hypotenuse a b c h).2.2.1
  have u : b^2*original (a/b) = c^2 := by
    unfold original
    grind
  have z : 1-(a/c)^2 ≠ 0 := by
    have w : c^2*(1-(a/c)^2) = b^2 := by grind
    intro v
    rw [v] at w
    grind
  refine ⟨by unfold original; grind,?_,?_,?_⟩
  · intro x
    exact (bad_response 0 x).2.2.1
  · have := Field.mul_inv_cancel b2
    grind
  · have := Field.mul_inv_cancel z
    have w : (1-(a/c)^2)*original (a/b) = 1 := by
      have f : c^2*(1-(a/c)^2) = b^2 := by grind
      have eq : c^2*((1-(a/c)^2)*original (a/b)) = c^2 := by
        rw [← Semiring.mul_assoc,f,u]
      grind
    grind

/-!
For the numerical example, the Gram matrix has trace two. The
two displayed eigenvalues are two fifths and eight fifths. A
factor can be chosen symmetric over the reals. Indeed if t is
a square root of ten, take t over fifty times the symmetric matrix
with rows (12,4) and (4,18). The last calculation checks this square
root directly. The triangular realization works independently of t.
-/

theorem triple345 : Triple (3:K) 4 5 :=
  ⟨by grind,by grind,by grind,by grind⟩

theorem numeric_gram (x y : K) :
    gram 3 4 5 x y = ((16*x+12*y)/25,(12*x+34*y)/25) ∧
    (gram (3:K) 4 5 1 0).1 + (gram 3 4 5 0 1).2 = 2 ∧
    Eigen (3:K) 4 5 (2/5) ∧ Eigen (3:K) 4 5 (8/5) ∧
    Band (3/5) (x^2+y^2) (energy 3 4 5 x y) := by
  obtain ⟨p,q⟩ := eigenvectors _ _ _ (triple345 (K := K))
  rw [show (1:K)+3/5 = 8/5 by grind] at p
  rw [show (1:K)-3/5 = 2/5 by grind] at q
  refine ⟨?_,?_,q,p,all_plane _ _ _ x y triple345⟩
  · simp only [gram,Prod.mk.injEq]
    grind
  · dsimp only [gram]
    grind

theorem numeric_fit (x : K) :
    ((gram 3 4 5 x (-1)).1 = 0 ↔ 16*x = 12) ∧
    ((∀ z, energy 3 4 5 x (-1) ≤ energy 3 4 5 z (-1)) ↔ x = 3/4) ∧
    original (3/4:K) = 25/16 ∧
    (1:K)/(1-(3/5)^2) = 25/16 := by
  have t := family_fit 3 4 5 x triple345
  refine ⟨?_,t.2.2.1,?_,?_⟩
  · rw [t.2.2.2.1]
    grind
  · unfold original
    grind
  · grind

theorem sharpness (L : K)
    (uniform : ∀ a b c : K, Triple a b c → a/c = 3/5 →
      (∀ x y, Band (3/5) (x^2+y^2) (energy a b c x y)) →
      ∀ u, (∀ z, energy a b c u (-1) ≤ energy a b c z (-1)) →
        original u ≤ L*original 0) : 25/16 ≤ L := by
  have t := numeric_fit (3/4:K)
  have p := uniform 3 4 5 triple345 rfl
    (fun x y => (numeric_gram x y).2.2.2.2) _ (t.2.1.mpr rfl)
  rw [t.2.2.1,(family_ratio (3:K) 4 5 triple345).1] at p
  grind

def rootMap (t x y : K) :=
  (t*(12*x+4*y)/50, t*(4*x+18*y)/50)

theorem real_root (t x y : K) (h : t^2 = 10) :
    let z := rootMap t x y
    rootMap t z.1 z.2 = gram 3 4 5 x y ∧
    z.1^2 + z.2^2 = energy 3 4 5 x y := by
  dsimp only [rootMap,gram,energy]
  rw [Prod.mk.injEq]
  grind

end C26.Transfer
