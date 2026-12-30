import Std

set_option warningAsError true

namespace C26.Scale

open Lean.Grind

/-!
# Scale, rounding and invisible coefficients

These proofs use an arbitrary linearly ordered field K. In particular
they apply in real arithmetic. Squared distances keep all comparisons in
that field. The grid model rounds each finished Gram entry once to the
nearest multiple of the grid spacing. No assumption is made about a
machine's intermediate operations.
-/

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-!
## Lemma 3.1. What makes prediction informative?

Suppose s is a positive lower bound for the squared gain of a prediction
map in the directions being considered. A ceiling t on prediction error
P also bounds s times the coefficient error E. If E reached k, multiplying
by s would force P to reach sk. The strict comparison is essential.
-/

theorem predict (P E s t : K) (hs : 0 < s)
    (lo : s * E ≤ P) (hi : P ≤ t) :
    s * E ≤ t ∧ ∀ k : K, P < s * k → E < k := by
  refine ⟨by grind, ?_⟩
  intro k strict
  by_cases h : k ≤ E
  · have := OrderedRing.mul_le_mul_of_nonneg_left h
      (show 0 ≤ s by grind)
    grind
  · grind

/-!
To see where the lower estimate comes from, supply the active singular
coordinates as pairs (σ,x). Here x is a coefficient difference in a
right singular direction and σ is its singular value. The squared change
of the prediction in that direction is (σx)². The argument below begins
in these coordinates and does not assert existence of a decomposition.
When σ² is at least s, its product with the nonnegative x² dominates sx².
Add these inequalities over the list, including the empty case.
-/

def coeffEnergy : List (K × K) → K
  | [] => 0
  | (_,x) :: rest => x^2 + coeffEnergy rest

def predEnergy : List (K × K) → K
  | [] => 0
  | (σ,x) :: rest => (σ*x)^2 + predEnergy rest

theorem activeScale (s : K) (xs : List (K × K))
    (h : ∀ p ∈ xs, s ≤ p.1^2) :
    s * coeffEnergy xs ≤ predEnergy xs := by
  induction xs with
  | nil => rw [coeffEnergy, predEnergy]; grind
  | cons p xs ih =>
    obtain ⟨σ,x⟩ := p
    simp only [List.forall_mem_cons] at h
    have a := OrderedRing.mul_le_mul_of_nonneg_right h.1
      (OrderedRing.sq_nonneg (a := x))
    have b := ih h.2
    rw [coeffEnergy,predEnergy]
    grind

/-!
## Exercise 3.2. Which grid point wins?

The Gram matrix stores all four inner products. The two columns in this
example are (1,0) and (1,t), so three entries equal one and the last is
1+t². We compute those four entries from the columns and compute the
determinant from the entries.
-/

structure Table (K : Type) where
  aa : K
  ab : K
  ba : K
  bb : K

def gram (a b c d : K) : Table K :=
  ⟨a*a + b*b, a*c + b*d, c*a + d*b, c*c + d*d⟩

def det (G : Table K) : K := G.aa * G.bb - G.ab * G.ba

def file (t : K) := gram 1 0 1 t

def flat : Table K := ⟨1,1,1,1⟩

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K] in
theorem exactFile (t : K) :
    file t = (⟨1,1,1,1+t^2⟩ : Table K) ∧ det (file t) = t^2 := by
  unfold file gram det
  constructor
  · congr 1 <;> grind
  · dsimp only
    grind

/-!
For a positive integer M, grid points are j/M for every integer j.
We measure distances in grid units, so x has coordinate Mx. Squared
distance to the jth grid point in these units is M² times the squared
distance in the original units. This common positive factor leaves all
comparisons unchanged. The nearest point predicate quantifies over every
competing index and does not impose a tie convention.
-/

attribute [local instance] Semiring.natCast Ring.intCast

def Nearest (M : Int) (x z : K) : Prop :=
  ∃ j : Int, z = (j:K) / (M:K) ∧
    ∀ i : Int, ((M:K)*x - j)^2 ≤ ((M:K)*x - i)^2

theorem gridUnits (M : Int) (h : 0 < M) (x : K) (j : Int) :
    0 < (M:K)*(M:K) ∧
    (x - (j:K)/(M:K))^2 * ((M:K)*(M:K)) =
      ((M:K)*x-(j:K))^2 := by
  have p : 0 < (M:K) := OrderedRing.pos_intCast_of_pos _ h
  refine ⟨OrderedRing.mul_pos p p,?_⟩
  have t := Field.div_mul_cancel (x := (j:K)) (show (M:K) ≠ 0 by grind)
  have k : (x - (j:K)/(M:K))*(M:K) = (M:K)*x - j := by grind
  rw [← k]
  grind

theorem gridGap (i j : Int) (h : i < j) : (i:K)+1 ≤ (j:K) := by
  have p : 0 ≤ j - i - 1 := by omega
  have e : 0 ≤ ((j-i-1:Int):K) := OrderedRing.nonneg_intCast_of_nonneg _ p
  rw [Ring.intCast_sub, Ring.intCast_sub] at e
  grind

/-!
If X lies strictly within half a grid unit of M, then M is closer than
every different index. For an index j above M the difference of squared
distances factors as (j−M)(j+M−2X). Both factors are positive since
j is at least one full unit above M. For an index below M, reverse both
signs. This proves strict separation on the whole grid.
-/

theorem nearer (M j : Int) (X : K) (l : 2*(M:K)-1 < 2*X)
    (u : 2*X < 2*(M:K)+1) (h : j ≠ M) :
    (X-(M:K))^2 < (X-(j:K))^2 := by
  by_cases q : M < j
  · have g := gridGap (K:=K) M j q
    have p : 0 < (j:K)-(M:K) := by grind
    have r : 0 < (j:K)+(M:K)-2*X := by grind
    have := OrderedRing.mul_pos p r
    grind
  · have g := gridGap (K:=K) j M (by omega)
    have p : 0 < (M:K)-(j:K) := by grind
    have r : 0 < 2*X-(j:K)-(M:K) := by grind
    have := OrderedRing.mul_pos p r
    grind

theorem nearestOne (M : Int) (h : 0 < M) (x z : K)
    (a : 1 ≤ x) (b : 2*(M:K)*(x-1) < 1) :
    Nearest M x z ↔ z = 1 := by
  have p : 0 < (M:K) := OrderedRing.pos_intCast_of_pos M h
  have w := OrderedRing.mul_le_mul_of_nonneg_left a
    (show 0 ≤ (M:K) by grind)
  have strict (j : Int) (hj : j ≠ M) :=
    nearer M j ((M:K)*x) (by grind) (by grind) hj
  have one : (M:K)/(M:K) = 1 := by
    rw [Field.div_eq_mul_inv,Field.mul_inv_cancel (by grind)]
  constructor
  · rintro ⟨j,rfl,t⟩
    by_cases e : j = M
    · rw [e,one]
    · have := t M
      have := strict j e
      grind
  · intro hz
    refine ⟨M, hz.trans one.symm, ?_⟩
    intro i
    by_cases e : i = M
    · rw [e]
      grind
    · have := strict i e
      grind

/-!
Apply the nearest point test to all four entries. For the first three
the distance to one is zero. For the fourth the distance in grid units
is M times t². The strict half-unit condition proves both existence and
uniqueness of the all-ones rounded matrix.
-/

def Rounds (M : Int) (G H : Table K) : Prop :=
  Nearest M G.aa H.aa ∧ Nearest M G.ab H.ab ∧
  Nearest M G.ba H.ba ∧ Nearest M G.bb H.bb

theorem gramRounds (M : Int) (h : 0 < M) (t : K)
    (small : 2*(M:K)*t^2 < 1) (H : Table K) :
    Rounds M (file t) H ↔ H = flat := by
  have sq := OrderedRing.sq_nonneg (a := t)
  have a (z : K) := nearestOne M h 1 z (by grind) (by grind)
  have b (z : K) := nearestOne M h (1+t^2) z (by grind) (by grind)
  rw [(exactFile t).1]
  cases H
  unfold Rounds flat
  dsimp only
  rw [a,a,a,b]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl
  · intro u
    cases u
    exact ⟨rfl,rfl,rfl,rfl⟩

/-!
At spacing one hundredth the input t itself is the first positive grid
point. Its square contributes only one hundredth of a grid step to the
last entry. The exact determinant is one ten-thousandth. Every legal
rounding gives the all-ones matrix, whose determinant is zero.
-/

theorem hundredth :
    let t := (1:K)/100
    Nearest 100 t t ∧ det (file t) = 1/10000 ∧
    (∀ H, Rounds 100 (file t) H ↔ H = flat) ∧ det (flat (K:=K)) = 0 := by
  have m : ((100:Int):K) = 100 := by grind
  have n : ((1:Int):K) = 1 := by grind
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨1, by rw [m,n], ?_⟩
    intro i
    rw [m,n]
    have := OrderedRing.sq_nonneg (a := (100:K)*(1/100)-(i:K))
    grind
  · rw [(exactFile _).2]
    grind
  · intro H
    apply gramRounds _ (by decide)
    rw [m]
    grind
  · unfold det flat
    dsimp only
    grind

/-!
## Proposition 3.3. Area survives squaring

For two columns the signed area is ad−bc. Multiplying the diagonal
entries of the Gram matrix produces four terms. Subtracting the product
of the two cross entries removes two of these terms and supplies the
mixed term −2abcd. The remaining expression is the square of the area,
so reversing the order of the columns cannot restore lost area.
-/

def area (a b c d : K) := a*d - b*c

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K] in
theorem gramArea (a b c d : K) :
    det (gram a b c d) = (area a b c d)^2 := by
  unfold det gram area
  dsimp only
  grind

/-!
## Exercise 3.4. The same prediction at any separation

For the row (1,1) the prediction is the sum of the two coefficients.
Along the line through (k,−k) this sum is zero. Thus every observation y
gives the same residual and the same squared loss as at the origin.
The squared separation is 2k². Given any nonnegative requested distance
R, take k equal to R+1. Comparing squared lengths avoids extracting a
square root. Even the first coordinate alone exceeds the request.
-/

def prediction (p : K × K) := p.1 + p.2

def residual (p : K × K) (y : K) := prediction p - y

def loss (p : K × K) (y : K) := (residual p y)^2

def distSq (p q : K × K) := (p.1-q.1)^2 + (p.2-q.2)^2

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K] in
theorem nullLine (k : K) :
    prediction (k,-k) = prediction (0,0) ∧
    distSq (0,0) (k,-k) = 2*k^2 ∧
    ∀ y, residual (k,-k) y = residual (0,0) y ∧
         loss (k,-k) y = loss (0,0) y := by
  have p : prediction (k,-k) = prediction (0,0) := by
    unfold prediction
    dsimp only
    grind
  refine ⟨p,?_,?_⟩
  · unfold distSq
    dsimp only
    grind
  · intro y
    unfold loss residual
    rw [p]
    exact ⟨rfl,rfl⟩

theorem separated (R : K) (h : 0 ≤ R) :
    ∃ p q : K × K, R^2 < distSq p q ∧ prediction p = prediction q ∧
      ∀ y, residual p y = residual q y ∧ loss p y = loss q y := by
  obtain ⟨a,b,c⟩ := nullLine (R+1)
  refine ⟨(0,0),(R+1,-(R+1)),?_,a.symm,?_⟩
  · rw [b]
    have := OrderedRing.sq_nonneg (a := R)
    grind
  · intro y
    exact ⟨(c y).1.symm,(c y).2.symm⟩

end C26.Scale
