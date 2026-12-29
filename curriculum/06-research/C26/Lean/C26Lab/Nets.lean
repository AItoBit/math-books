import C26Lab.Locations
import C26Lab.Energy

set_option warningAsError true

namespace C26.Nets

open Std Lean.Grind C26.StdKernel C26.Trace C26.Risk C26.Tilt
attribute [local instance] Semiring.natCast

/-!
# Chapter 12. From a packing certificate to a uniform test

Take X to be the unit sphere, with distance at most the given radius
as its proximity relation. A volume comparison gives a bound on every
finite separated list. The next argument uses that bound to obtain a
cover. It does not assume a maximum-cardinality packing exists.

The relation need not be decidable. The existence argument does not
supply an algorithm for choosing exact real sphere points.
-/

variable {X : Type}

def Separated (near : X → X → Prop) (ys : List X) :=
  ys.Pairwise (fun a b => ¬ near a b)

def Covers (near : X → X → Prop) (ys : List X) :=
  ∀ x, ∃ y ∈ ys, near x y

theorem extend (near : X → X → Prop) (N : Nat)
    (cap : ∀ zs, Separated near zs → zs.length ≤ N)
    (fuel : Nat) (xs : List X) (ok : Separated near xs)
    (room : N < xs.length + fuel) :
    ∃ ys, Separated near ys ∧ Covers near ys ∧ ys.length ≤ N := by
  induction fuel generalizing xs with
  | zero =>
    have := cap xs ok
    omega
  | succ k ih =>
    by_cases h : Covers near xs
    · exact ⟨xs,ok,h,cap xs ok⟩
    unfold Covers at h
    obtain ⟨x,hx⟩ := Classical.not_forall.mp h
    apply ih (x::xs)
    · exact List.pairwise_cons.mpr ⟨fun y hy e => hx ⟨y,hy,e⟩,ok⟩
    · rw [List.length_cons]
      omega

theorem packing (near : X → X → Prop) (t r : Nat) (ht : 0 < t)
    (volume : ∀ xs, Separated near xs → xs.length*t^r ≤ (9*t)^r) :
    ∃ ys, Separated near ys ∧ Covers near ys ∧ ys.length ≤ 9^r := by
  apply extend near (9^r) _ (9^r+1) [] (by exact List.Pairwise.nil)
  · simp
  · exact fun zs h => cfPacking _ _ _ ht (volume zs h)

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K] {n : Nat}

def delta (x y : Vec K n) : Vec K n := fun i => x i - y i

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem split_error (A : Matrix K n) (x y : Vec K n) :
    probe A x - probe A y =
    cross A (delta x y) x + cross A y (delta x y) := by
  have e : plus (delta x y) y = x := by
    funext i
    unfold plus delta
    grind
  have a := cross_add_left A (delta x y) y x
  have b := cross_add_right A y (delta x y) y
  rw [e] at a b
  unfold probe
  grind

theorem absorb (a b D t E : K) (h : 2*a < b)
    (s : b*D ≤ b*t+2*a*D) (u : b*t ≤ (b-2*a)*E) : D ≤ E := by
  by_cases l : D ≤ E
  · exact l
  have := OrderedRing.mul_lt_mul_of_pos_left (show E < D by grind)
    (show 0 < b-2*a by grind)
  grind

def band (t v : K) : Prop := -t ≤ v ∧ v ≤ t

/-- The norm is attained on a sphere vector. The two local bounds
are consequences of a bilinear norm bound on a near pair. The net
and the maximizing point are quantified separately. -/
theorem capture (A : Matrix K n) (u : X → Vec K n)
    (near : X → X → Prop) (ys : List X) (cover : Covers near ys)
    (D t rho E : K) (small : 2*rho < 1) (target : t ≤ (1-2*rho)*E)
    (attains : ∃ x, probe A (u x) = D ∨ probe A (u x) = -D)
    (localBounds : ∀ x y, near x y →
      band (rho*D) (cross A (delta (u x) (u y)) (u x)) ∧
      band (rho*D) (cross A (u y) (delta (u x) (u y))))
    (tests : ∀ y ∈ ys, band t (probe A (u y))) : D ≤ E := by
  obtain ⟨x,hx⟩ := attains
  obtain ⟨y,hy,k⟩ := cover x
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := localBounds x y k
  obtain ⟨f,g⟩ := tests y hy
  have h := split_error A (u x) (u y)
  apply absorb rho 1 D t E small <;> grind

theorem quarter (D t E : K)
    (s : D ≤ t + 2*(1/4)*D) (u : t = E/2) : D ≤ E := by
  apply absorb (1/4) 1 D t E <;> grind

/-!
For the application, charge each fixed net direction the failure
budget from the Gaussian calculation. This step uses no independence
across the probes. The exponent is 5287/128 at distortion one half.
-/

theorem row_count (m : Nat) :
    128*59*7 ≤ 10*m ↔ 5287 ≤ m := by omega

theorem response {Ω : Type} (p : Law Ω K) (E : Exponential K)
    (tests : List X) (size : tests.length ≤ 9^13)
    (bad : X → Ω → Bool)
    (onePoint : ∀ x ∈ tests, p.read (fun w => Locations.one (bad x w)) ≤
      2*E.val (-(5287/128))) :
    64*p.read (Locations.someFail tests bad) ≤ 1 := by
  have h := Locations.union p bad tests _ onePoint
  have k := iterateBound E 59 (7/10) 1 2 (by grind) (by grind)
    (by have := seven_tenths E; grind)
  have m := monotone E (((59:Nat):K)*(7/10)) (5287/128) (by grind)
  have inv := E.add (5287/128) (-(5287/128))
  rw [show (5287:K)/128 + -(5287/128) = 0 by grind,E.zero] at inv
  have z : 2^59 ≤ E.val (5287/128) := by grind
  have b := OrderedRing.mul_le_mul_of_nonneg_right z
    (Std.le_of_lt (E.positive (-(5287/128))))
  have count : (tests.length:K) ≤ ((9^13:Nat):K) :=
    (Energy.cast_order K _ _).mpr size
  have v := OrderedRing.mul_le_mul_of_nonneg_right count
    (Std.le_of_lt (E.positive (-(5287/128))))
  have := E.positive (-(5287/128))
  grind

/-- The logarithm laws are required only on positive integers. -/
theorem tradeoff (L : Nat → K)
    (inc : ∀ a b, 0 < a → a < b → L a < L b)
    (power : ∀ a m : Nat, 0 < a → L (a^m) = (m:K)*L a) :
    (16/9)*L 17 < 4*L 9 ∧ (16:K)/9 < 4 := by
  have h := inc (17^4) (9^9) (by decide) cfNetChoice.1
  rw [power 17 4 (by decide),power 9 9 (by decide)] at h
  grind

end
end C26.Nets
