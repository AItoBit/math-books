import C26Lab.Fit
import C26Lab.Fourth
import C26Lab.Tilt

set_option warningAsError true

namespace C26.Sampling

open Std Lean.Grind C26.Fit
attribute [local instance] Semiring.natCast

/-!
# Chapter 19. Independent rows in a finite model

A list xs indexes the supported rows. One draw attaches mass p i to
each occurrence of i. Multiple draws use the product law. We accumulate
a signed error separately for each matrix entry and then sum the
squares. Entries within a matrix can have arbitrary dependence.

The sum of squared errors of the sample average is represented by
dividing the loss of the unnormalized sum by the squared sample count.
The distinct labels of a Gram entry may be represented as an ordered
pair. We neither identify symmetric entries nor discard one triangle.
-/

variable {K I J : Type} [Field K]

def mean (xs : List I) (p f : I → K) : K :=
  total xs (fun i => p i * f i)

theorem mean_plus (xs : List I) (p f g : I → K) :
    mean xs p (fun i => f i + g i) = mean xs p f + mean xs p g := by
  unfold mean
  rw [← total_add]
  apply congrArg (total xs)
  funext i
  grind

theorem mean_const (xs : List I) (p : I → K) (mass : total xs p = 1)
    (c : K) : mean xs p (fun _ => c) = c := by
  unfold mean
  rw [show (fun i => p i*c) = (fun i => c*p i) from funext (fun _ => by grind)]
  rw [total_scale,mass,Semiring.mul_one]

theorem mean_scale (xs : List I) (p f : I → K) (c : K) :
    mean xs p (fun i => c*f i) = c * mean xs p f := by
  unfold mean
  rw [← total_scale]
  apply congrArg (total xs)
  funext i
  grind

theorem mean_total (xs : List I) (p : I → K) (ys : List J)
    (f : I → J → K) :
    mean xs p (fun i => total ys (f i)) =
      total ys (fun j => mean xs p (fun i => f i j)) := by
  unfold mean
  simp only [← total_scale]
  rw [exchange]

theorem center (xs : List I) (p f : I → K) (mass : total xs p = 1)
    (v c : K) (avg : mean xs p f = v) :
    mean xs p (fun i => (c + (f i - v))^2) =
      c^2 + (mean xs p (fun i => (f i)^2) - v^2) := by
  have h (i : I) : (c + (f i - v))^2 =
      (f i)^2 + (2*(c-v)*f i + (c-v)^2) := by grind
  simp only [h]
  rw [mean_plus,mean_plus,mean_scale,mean_const xs p mass,avg]
  grind

def productMean (xs : List I) (p : I → K) : Nat → (List I → K) → K
  | 0, f => f []
  | m+1, f => mean xs p (fun i => productMean xs p m (fun is => f (i::is)))

theorem product_plus (xs : List I) (p : I → K) (m : Nat) (f g : List I → K) :
    productMean xs p m (fun is => f is + g is) =
      productMean xs p m f + productMean xs p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [productMean]
    rw [← mean_plus]
    apply congrArg (mean xs p)
    funext i
    exact ih (fun is => f (i::is)) (fun is => g (i::is))

theorem product_zero (xs : List I) (p : I → K) (m : Nat) :
    productMean xs p m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [productMean,ih,mean,Semiring.mul_zero,total_zero]

theorem product_total (xs : List I) (p : I → K) (m : Nat)
    (ys : List J) (f : List I → J → K) :
    productMean xs p m (fun is => total ys (f is)) =
      total ys (fun j => productMean xs p m (fun is => f is j)) := by
  induction ys with
  | nil => exact product_zero xs p m
  | cons j ys ih =>
    simp only [total]
    rw [product_plus xs p m (fun is => f is j) (fun is => total ys (f is)),ih]

def err (f : I → K) (v : K) (w : List I) := total w (fun i => f i - v)

theorem independent (xs : List I) (p f : I → K) (v : K)
    (mass : total xs p = 1) (avg : mean xs p f = v) (m : Nat) (c : K) :
    productMean xs p m (fun w => (c + err f v w)^2) =
      c^2 + (m:K) * (mean xs p (fun i => (f i)^2) - v^2) := by
  induction m generalizing c with
  | zero => simp only [productMean,err,total,Semiring.natCast_zero]; grind
  | succ m ih =>
    have step (i : I) (w : List I) :
        c + err f v (i::w) = (c + (f i - v)) + err f v w := by
      simp only [err,total]
      grind
    simp only [productMean,step,ih]
    rw [mean_plus,mean_const xs p mass,center xs p f mass v c avg,Semiring.natCast_succ]
    grind

def energy (ys : List J) (f : J → K) : K := total ys (fun j => (f j)^2)

def empirical (xs : List I) (p : I → K) (m : Nat) (ys : List J)
    (z : I → J → K) (v : J → K) : K :=
  productMean xs p m (fun w => energy ys (fun j => err (fun i => z i j) (v j) w))

theorem variance (xs : List I) (p : I → K) (mass : total xs p = 1)
    (m : Nat) (ys : List J) (z : I → J → K) (v : J → K)
    (avg : ∀ j, mean xs p (fun i => z i j) = v j) :
    empirical xs p m ys z v =
      (m:K) * (mean xs p (fun i => energy ys (z i)) - energy ys v) := by
  have each (j : J) := independent xs p (fun i => z i j) (v j) mass (avg j) m 0
  simp only [show ∀ x : K, 0+x=x from fun _ => by grind,show (0:K)^2 = 0 by grind] at each
  unfold empirical energy
  rw [product_total xs p m ys (fun w j => (err (fun i => z i j) (v j) w)^2),
      mean_total xs p ys (fun i j => (z i j)^2)]
  simp only [each]
  rw [total_scale]
  induction ys <;> simp only [total] <;> grind

/-!
The Cartesian list retains ordered pairs. The length of the coordinate
list is immaterial to the factorization of a rank-one squared norm.
-/

def cells (ys : List J) := ys.flatMap (fun a => ys.map (fun b => (a,b)))

theorem cell_total (ys : List J) (f : J × J → K) :
    total (cells ys) f = total ys (fun a => total ys (fun b => f (a,b))) := by
  have block (a : J) (us : List J) (zs : List (J × J)) :
      total ((us.map (fun b => (a,b))) ++ zs) f =
        total us (fun b => f (a,b)) + total zs f := by
    induction us <;> simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      total, *] <;> grind
  have rect (us : List J) :
      total (us.flatMap (fun a => ys.map (fun b => (a,b)))) f =
        total us (fun a => total ys (fun b => f (a,b))) := by
    induction us <;> simp only [List.flatMap_cons,List.flatMap_nil,total, *]
  exact rect ys

theorem outer (ys : List J) (u : J → K) (p : K) (hp : p ≠ 0) :
    p * energy (cells ys) (fun z => u z.1 * u z.2 / p) =
      (energy ys u)^2 / p := by
  have e (a b : J) : (u a * u b / p)^2 =
      ((p⁻¹)^2 * (u a)^2) * (u b)^2 := by
    rw [Field.div_eq_mul_inv]
    grind
  unfold energy
  rw [cell_total]
  have rect (a : J) : total ys (fun b => (u a*u b/p)^2) =
      ((p⁻¹)^2 * total ys (fun j => (u j)^2)) * (u a)^2 := by
    simp only [e]
    rw [total_scale]
    grind
  simp only [rect]
  rw [total_scale]
  have h := Field.mul_inv_cancel hp
  rw [Field.div_eq_mul_inv]
  grind

theorem imbalance (a b p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (t : p+q ≠ 0) :
    p*q*(a^2/(p/(p+q)) + b^2/(q/(p+q)) - (a+b)^2) = (a*q-b*p)^2 := by
  have cp : p/(p+q)*(p+q) = p := Field.div_mul_cancel t
  have cq : q/(p+q)*(p+q) = q := Field.div_mul_cancel t
  have u : p/(p+q) ≠ 0 := by intro h; rw [h,Semiring.zero_mul] at cp; grind
  have w : q/(p+q) ≠ 0 := by intro h; rw [h,Semiring.zero_mul] at cq; grind
  have A := Field.div_mul_cancel (x := a^2) u
  have B := Field.div_mul_cancel (x := b^2) w
  have a' : p * (a^2/(p/(p+q))) = a^2*(p+q) := by
    calc
      _ = p/(p+q)*(p+q)*(a^2/(p/(p+q))) := by rw [cp]
      _ = _ := by grind
  have b' : q * (b^2/(q/(p+q))) = b^2*(p+q) := by
    calc
      _ = q/(p+q)*(p+q)*(b^2/(q/(p+q))) := by rw [cq]
      _ = _ := by grind
  grind


/-!
## Optimal sampling and the point of strictness

The diagonal target may be any matrix, flattened as a function of an
ordered pair, with squared norm r. Specifying the matrix of means is a
convenient way of giving the orthonormal column equations.
-/

theorem support_eq (xs : List I) (f g : I → K)
    (same : ∀ i ∈ xs, f i = g i) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at same
    rw [total,total,same.1,ih same.2]

def rowMatrix (u : I → J → K) (p : I → K) (i : I) (z : J × J) :=
  u i z.1 * u i z.2 / p i

theorem gram_mean (xs : List I) (u : I → J → K) (p : I → K)
    (support : ∀ i ∈ xs, p i ≠ 0) (z : J × J) :
    mean xs p (fun i => rowMatrix u p i z) =
      total xs (fun i => u i z.1 * u i z.2) := by
  apply support_eq
  intro i hi
  unfold rowMatrix
  rw [CommSemiring.mul_comm,Field.div_mul_cancel (support i hi)]

theorem gram_loss (xs : List I) (ys : List J) (m : Nat) (u : I → J → K)
    (p : I → K) (v : J × J → K) (mass : total xs p = 1)
    (support : ∀ i ∈ xs, p i ≠ 0)
    (columns : ∀ z : J × J, total xs (fun i => u i z.1 * u i z.2) = v z) :
    empirical xs p m (cells ys) (rowMatrix u p) v =
      (m:K)*(total xs (fun i => (energy ys (u i))^2 / p i) - energy (cells ys) v) := by
  rw [variance xs p mass m (cells ys) (rowMatrix u p) v
    (fun z => (gram_mean xs u p support z).trans (columns z))]
  have e : mean xs p (fun i => energy (cells ys) (rowMatrix u p i)) =
      total xs (fun i => (energy ys (u i))^2 / p i) :=
    support_eq _ _ _ (fun i hi => outer ys (u i) _ (support i hi))
  rw [e]

def excess (r p a : K) := (a-r*p)^2/p

theorem excess_sum (xs : List I) (p a : I → K) (r : K)
    (support : ∀ i ∈ xs, p i ≠ 0) :
    total xs (fun i => excess r (p i) (a i)) =
      total xs (fun i => (a i)^2 / p i) - 2*r*total xs a + r^2*total xs p := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at support
    have inv := Field.mul_inv_cancel support.1
    simp only [total,ih support.2]
    unfold excess
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind

section
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem equally_likely (a b : K) :
    let v := (a+b)/2
    4*(((a-v)^2 + (b-v)^2)/2) = (a-b)^2 := by grind

theorem strict (p a r : K) (h : 0 < p) :
    0 ≤ excess r p a ∧ (excess r p a = 0 ↔ a = r*p) := by
  have lo := OrderedRing.sq_nonneg (a := a-r*p)
  have u : excess r p a * p = (a-r*p)^2 := Field.div_mul_cancel (by grind)
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right h).mp
    grind
  constructor
  · intro hz
    rw [hz,Semiring.zero_mul] at u
    by_cases l : a < r*p
    · have := OrderedRing.mul_pos (show 0 < r*p-a by grind) (show 0 < r*p-a by grind)
      grind
    by_cases g : r*p < a
    · have := OrderedRing.mul_pos (show 0 < a-r*p by grind) (show 0 < a-r*p by grind)
      grind
    grind
  · intro hz
    unfold excess
    rw [Field.div_eq_mul_inv]
    grind

theorem exact_law (xs : List I) (p a : I → K) (r : K)
    (pos : ∀ i ∈ xs, 0 < p i) :
    0 ≤ total xs (fun i => excess r (p i) (a i)) ∧
    (total xs (fun i => excess r (p i) (a i)) = 0 ↔ ∀ i ∈ xs, a i = r*p i) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at pos
    have := ih pos.2
    have head := strict _ (a i) r pos.1
    rw [total,List.forall_mem_cons]
    grind

theorem optimal (xs : List I) (p a : I → K) (r : K)
    (pos : ∀ i ∈ xs, 0 < p i) (mass : total xs p = 1) (scores : total xs a = r) :
    let M := total xs (fun i => (a i)^2 / p i)
    r^2 ≤ M ∧ (M = r^2 ↔ ∀ i ∈ xs, a i = r*p i) := by
  have z := excess_sum xs p a r (fun i hi => by have := pos i hi; grind)
  rw [mass,scores] at z
  have t := exact_law xs p a r pos
  rw [z] at t
  dsimp only
  grind

theorem rank_one (xs : List I) (p a : I → K)
    (pos : ∀ i ∈ xs, 0 < p i) (law : ∀ i ∈ xs, a i = p i)
    (w : List I) (supported : ∀ i ∈ w, i ∈ xs) :
    err (fun i => a i / p i) 1 w = 0 := by
  rw [err, ← total_zero w]
  apply support_eq
  intro i hi
  have t := pos i (supported i hi)
  rw [law i (supported i hi),Field.div_eq_mul_inv,
      Field.mul_inv_cancel (show p i ≠ 0 by grind)]
  grind

theorem rank_two (xs : List I) (ys : List J) (m : Nat) (hm : 0 < m)
    (u : I → J → K) (p : I → K) (v : J × J → K)
    (pos : ∀ i ∈ xs, 0 < p i) (mass : total xs p = 1)
    (columns : ∀ z : J × J, total xs (fun i => u i z.1 * u i z.2) = v z)
    (rank : energy (cells ys) v = 2)
    (scores : total xs (fun i => energy ys (u i)) = 2) :
    let M := empirical xs p m (cells ys) (rowMatrix u p) v / (m:K)^2
    0 < M ∧ (2:K) / m ≤ M ∧
      (M = 2 / m ↔ ∀ i ∈ xs, energy ys (u i) = 2*p i) := by
  have eq := gram_loss xs ys m u p v mass (fun i hi => by have := pos i hi; grind) columns
  rw [rank] at eq
  let M := empirical xs p m (cells ys) (rowMatrix u p) v / (m:K)^2
  have h := optimal xs p (fun i => energy ys (u i)) 2 pos mass scores
  have mp := Fourth.cast_positive K m hm
  have sp := OrderedRing.mul_pos mp mp
  have clearM : M * (m:K)^2 = empirical xs p m (cells ys) (rowMatrix u p) v :=
    Field.div_mul_cancel (by grind)
  have inv := Field.mul_inv_cancel (show (m:K) ≠ 0 by grind)
  have mul : M * m = total xs (fun i => (energy ys (u i))^2 / p i) - 2 := by
    have c := congrArg (fun x => x * (m:K)⁻¹) (clearM.trans eq)
    grind
  have cmp : (2:K)/m * m = 2 := Field.div_mul_cancel (by grind)
  change 0 < M ∧ (2:K)/m ≤ M ∧ _
  have l : (2:K)/m ≤ M := (Field.IsOrdered.mul_le_mul_iff_of_pos_right mp).mp (by grind)
  have g := Tilt.positive (2/(m:K)) (m:K) (by grind) mp
  refine ⟨Std.lt_of_lt_of_le g l,l,?_⟩
  change M = 2/(m:K) ↔ _
  have e : M = 2/(m:K) ↔ M*(m:K) = 2 := by
    constructor
    · intro a; rw [a,cmp]
    · intro a
      have b := congrArg (fun x => x * (m:K)⁻¹) a
      rw [Field.div_eq_mul_inv]
      grind
  rw [e,mul]
  grind


/-!
A positive expected square also rules out zero expected unsquared
error for a nonnegative statistic. This implication requires a
justification because an error with both signs could have mean zero.
We prove it by transporting the zero set through all the finite sums.
-/

theorem separated (xs : List I) (p f g : I → K)
    (hp : ∀ i ∈ xs, 0 < p i)
    (h : ∀ i ∈ xs, 0 ≤ f i ∧ (f i = 0 → g i = 0)) :
    0 ≤ mean xs p f ∧ (mean xs p f = 0 → mean xs p g = 0) := by
  induction xs with
  | nil => simp [mean,total]
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at hp h
    obtain ⟨l,t⟩ := ih hp.2 h.2
    have u := OrderedRing.mul_nonneg (Std.le_of_lt hp.1) h.1.1
    have v : mean (i::xs) p f = p i*f i + mean xs p f := rfl
    have w : mean (i::xs) p g = p i*g i + mean xs p g := rfl
    constructor
    · grind
    intro e
    have x : f i = 0 := by
      by_cases a : 0 < f i
      · have := OrderedRing.mul_pos hp.1 a
        grind
      · grind
    have z := h.1.2 x
    have y := t (by grind)
    grind

theorem propagation (xs : List I) (p : I → K) (hp : ∀ i ∈ xs, 0 < p i)
    (m : Nat) (f g : List I → K) (h : ∀ w, 0 ≤ f w ∧ (f w = 0 → g w = 0)) :
    0 ≤ productMean xs p m f ∧
      (productMean xs p m f = 0 → productMean xs p m g = 0) := by
  induction m generalizing f g with
  | zero => exact h []
  | succ m ih =>
    rw [productMean,productMean]
    apply separated _ _ _ _ hp
    intro i hi
    exact ih (fun w => f (i::w)) (fun w => g (i::w)) (fun w => h (i::w))

/-- Supply any nonnegative measurement whose squared value times
the squared sample count gives the energy of the error sum. -/
theorem norm_positive (xs : List I) (ys : List J) (m : Nat)
    (p : I → K) (z : I → J → K) (v : J → K)
    (hp : ∀ i ∈ xs, 0 < p i)
    (pos : 0 < empirical xs p m ys z v / (m:K)^2)
    (norm : List I → K) (nn : ∀ w, 0 ≤ norm w)
    (rep : ∀ w, (m:K)^2 * (norm w)^2 =
      energy ys (fun j => err (fun i => z i j) (v j) w)) :
    0 < productMean xs p m norm := by
  let g := fun w => energy ys (fun j => err (fun i => z i j) (v j) w)
  have h := propagation xs p hp m norm g (fun w => ⟨nn w,by
    intro zero
    unfold g
    rw [← rep,zero]
    grind⟩)
  by_cases t : productMean xs p m norm = 0
  · have z0 : empirical xs p m ys z v = 0 := h.2 t
    rw [z0,Field.div_eq_mul_inv,Semiring.zero_mul] at pos
    exact False.elim (Std.lt_irrefl pos)
  · grind

/-!
## Exercise 19.4. What the elementary estimate buys

The nonnegative charge paid on each outcome need only dominate the
threshold times the indicator of failure. It may be the squared
Frobenius norm even when the failure event tests the operator norm.
-/

theorem mean_le (xs : List I) (p f g : I → K)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (h : ∀ i ∈ xs, f i ≤ g i) :
    mean xs p f ≤ mean xs p g := by
  unfold mean
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at hp h
    have := OrderedRing.mul_le_mul_of_nonneg_left h.1 hp.1
    have := ih hp.2 h.2
    rw [total,total]
    grind

theorem markov (xs : List I) (p f : I → K) (e : K) (bad : I → Bool)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (nn : ∀ i ∈ xs, 0 ≤ f i)
    (charge : ∀ i ∈ xs, bad i = true → e^2 ≤ f i) :
    e^2 * mean xs p (fun i => if bad i then 1 else 0) ≤ mean xs p f := by
  rw [← mean_scale]
  apply mean_le xs p _ f hp
  intro i hi
  split
  · rw [Semiring.mul_one]
    exact charge i hi (by assumption)
  · rw [Semiring.mul_zero]
    exact nn i hi

theorem markov_budget (s : K) (pos : 0 < s) :
    ((100:K)*(100-1)/(s*(1/4)^2) ≤ 1/100 ↔ 15840000 ≤ s) := by
  have d := OrderedRing.mul_pos pos (show (0:K) < (1/4)^2 by grind)
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right d,
      Field.div_mul_cancel (by grind)]
  grind

/-!
# Chapter 20. Separating a tail estimate from its use

Matrix Chernoff and the integration of the derivative bounds are
external inputs. The algebra below handles the rational functions,
the positive denominators and the final budget including its rounding.
-/

theorem derivative (x : K) (hx : 0 ≤ x) :
    0 < (1+x)*(2+x)^2 ∧
    (1/(1+x) - 4/(2+x)^2) * ((1+x)*(2+x)^2) = x^2 ∧
    4/(2+x)^2 ≤ 1/(1+x) := by
  have a : 0 < 1+x := by grind
  have b := OrderedRing.mul_pos (show 0 < 2+x by grind) (show 0 < 2+x by grind)
  have sqpos : 0 < (2+x)^2 := by rw [Semiring.pow_two]; exact b
  have pos := OrderedRing.mul_pos a sqpos
  have f := Field.div_mul_cancel (x := (1:K)) (show 1+x ≠ 0 by grind)
  have g := Field.div_mul_cancel (x := (4:K)) (show (2+x)^2 ≠ 0 by intro h; rw [h] at sqpos; exact Std.lt_irrefl sqpos)
  have sq := OrderedRing.sq_nonneg (a := x)
  have e : (1/(1+x) - 4/(2+x)^2) * ((1+x)*(2+x)^2) = x^2 := by grind
  refine ⟨pos,e,?_⟩
  have z : (0:K) ≤ 1/(1+x) - 4/(2+x)^2 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
    rw [e,Semiring.zero_mul]
    exact sq
  grind

theorem slope (x : K) (l : 0 ≤ x) (u : x ≤ 1) :
    2*x/3 ≤ 2*x/(2+x) := by
  have t := OrderedRing.mul_le_mul_of_nonneg_left u l
  have p : 0 < 2+x := by grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  rw [Field.div_mul_cancel (by grind)]
  grind

theorem leverage_rule (l r : K) (hl : 0 < l) (hr : 0 < r) :
    l / (l/r) = r := by
  have k := Field.div_mul_cancel (x := l) (show r ≠ 0 by grind)
  have h : l/r ≠ 0 := by intro z; rw [z,Semiring.zero_mul] at k; grind
  have q := Field.mul_inv_cancel h
  rw [Field.div_eq_mul_inv]
  calc
    _ = (l/r*r)*(l/r)⁻¹ := by rw [k]
    _ = _ := by grind

theorem uniform_rule (xs : List I) (a : I → K) (n r mu : K)
    (nPos : 0 < n) (bound : ∀ i ∈ xs, n*a i ≤ mu*r)
    (attain : ∃ j ∈ xs, n*a j = mu*r) :
    (∀ i ∈ xs, a i/(1/n) ≤ mu*r) ∧ ∃ j ∈ xs, a j/(1/n) = mu*r := by
  have k := Field.div_mul_cancel (x := (1:K)) (show n ≠ 0 by grind)
  have inv := Field.mul_inv_cancel (show (1:K)/n ≠ 0 by grind)
  have eq (x : K) : x/(1/n) = n*x := by
    have t := congrArg (fun z => z*n) inv
    rw [Field.div_eq_mul_inv]
    grind
  simp only [eq]
  exact ⟨bound,attain⟩

theorem coverage_rule (p l beta r : K) (hp : 0 < p) (hb : 0 < beta) (hr : 0 < r)
    (h : beta*l/r ≤ p) : l/p ≤ r/beta := by
  have u := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hr)
  rw [Field.div_mul_cancel (by grind)] at u
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
  rw [Field.div_mul_cancel (by grind)]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hb).mp
  have := Field.div_mul_cancel (x := r) (show beta ≠ 0 by grind)
  grind

/-- The two supplied exponents already include the scale of the
summands. The marginal bounds can describe dependent events. -/
theorem both_tails (E : Tilt.Exponential K) (r D lo hi lower upper risk : K)
    (rank : 0 ≤ r) (a : D ≤ lo) (b : D ≤ hi)
    (hlo : lower ≤ r * E.val (-lo)) (hhi : upper ≤ r * E.val (-hi))
    (union : risk ≤ lower + upper) :
    risk ≤ 2*r*E.val (-D) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (Tilt.monotone E (-lo) (-D) (by grind)) rank
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (Tilt.monotone E (-hi) (-D) (by grind)) rank
  grind

/-- An alternative to evaluating a series or logarithm numerically.
Take one hundred small positive tangent steps. -/
theorem exponential (E : Tilt.Exponential K) : 27 < 10 * E.val 1 := by
  have t := E.tangent (1/100)
  have b := Tilt.iterateBound E 100 (1/100) 100 101 (by grind) (by grind) (by grind)
  rw [show ((100:Nat):K)*(1/100) = 1 by grind] at b
  by_cases h : 27 < 10 * E.val 1
  · exact h
  have c := OrderedRing.mul_le_mul_of_nonneg_left
    (show 10*E.val 1 ≤ 27 by grind) (show (0:K) ≤ 100^100 by grind)
  grind

theorem ten (E : Tilt.Exponential K) : 20000 < E.val 10 := by
  have f := exponential E
  have z := Tilt.iterateBound E 10 1 10 27 (by grind) (by grind) (by grind)
  rw [show ((10:Nat):K)*1 = 10 by grind] at z
  grind

theorem leverage_budget (E : Tilt.Exponential K) (risk : K)
    (h : risk ≤ 2*100*E.val (-(48000*(1/4)^2/(3*100)))) :
    risk < 1/100 ∧ (48000:K)*330 = 15840000 := by
  rw [show (48000:K)*(1/4)^2/(3*100) = 10 by grind] at h
  have step := OrderedRing.mul_lt_mul_of_pos_right (ten E) (E.positive (-10))
  have inv := E.add 10 (-10)
  rw [show (10:K) + -10 = 0 by grind,E.zero] at inv
  grind

/-- Conditional risk is a function of the first pass. The estimate
on the good histories can be supplied by a fresh independent draw.
On other histories we never charge more than one. -/
theorem two_pass (xs : List I) (p fail : I → K) (bad : I → Bool) (d : K)
    (pos : ∀ i ∈ xs, 0 ≤ p i) (mass : total xs p = 1) (hd : 0 ≤ d)
    (first : mean xs p (fun i => if bad i then 1 else 0) ≤ d/3)
    (risk : ∀ i ∈ xs, fail i ≤ 1)
    (second : ∀ i ∈ xs, bad i = false → fail i ≤ 2*d/3) :
    mean xs p fail ≤ d := by
  have h := mean_le xs p fail (fun i => (if bad i then 1 else 0) + 2*d/3) pos (by
    intro i hi
    cases e : bad i
    · have := second i hi e
      simp only [Bool.false_eq_true,ite_false]
      grind
    · have := risk i hi
      simp only [ite_true]
      grind)
  rw [mean_plus,mean_const xs p mass] at h
  grind

end
end C26.Sampling
