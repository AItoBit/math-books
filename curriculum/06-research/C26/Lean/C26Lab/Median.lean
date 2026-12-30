import C26Lab.Fit

set_option warningAsError true

namespace C26.Median

open Std Lean.Grind C26.Fit

/-!
# The middle observation

Chapter 9 has three logically separate issues. A union estimate fixes
a block count. Order puts at least half the estimates on one side of
an inaccurate middle reading. Stacking rows need not turn a median of
squared readings into a single squared reading.
-/

/-- Write the number of blocks as 2h+1. Each step from h to h+1
doubles the reciprocal of the quoted failure bound. -/
theorem reciprocal (h : Nat) :
    8^(h+1) = 2^(2*h+1) * 2^(h+2) := by
  rw [← Nat.pow_add]
  have e : 2*h+1+(h+2) = 3*(h+1) := by omega
  rw [e,Nat.pow_mul]

theorem cheapest (h : Nat) :
    2^(2*h+1) * 1024 ≤ 8^(h+1) ↔ 17 ≤ 2*h+1 := by
  rw [reciprocal]
  have t : 0 < 2^(2*h+1) := Nat.pow_pos (by decide)
  rw [Nat.mul_le_mul_left_iff t]
  change 2^10 ≤ 2^(h+2) ↔ _
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

theorem sizes (h : Nat) (ok : 2^(2*h+1)*1024 ≤ 8^(h+1)) :
    4352 ≤ (2*h+1)*256 ∧ 17*256 < 2*16*1024 := by
  have := (cheapest h).mp ok
  omega

section
variable {A : Type} [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [DecidableLE A] [DecidableLT A]

def inside (lo hi x : A) := decide (lo ≤ x ∧ x ≤ hi)

/-- Split a sorted input at its actual middle element. An entry in
the prefix cannot exceed the middle, and a suffix entry cannot be
smaller. The good entries can occupy only the opposite side. -/
theorem robustness (xs ys : List A) (m lo hi : A) (h : Nat)
    (x : xs.length = h) (y : ys.length = h)
    (order : (xs ++ m::ys).Pairwise (· ≤ ·)) :
    let all := xs ++ m::ys
    (m < lo →
      h+1 ≤ (all.filter (fun a => decide (a < lo))).length ∧
      (all.filter (inside lo hi)).length ≤ h) ∧
    (hi < m →
      h+1 ≤ (all.filter (fun a => decide (hi < a))).length ∧
      (all.filter (inside lo hi)).length ≤ h) := by
  obtain ⟨_,b,c⟩ := List.pairwise_append.mp order
  have left (a : A) (ha : a ∈ xs) : a ≤ m :=
    c a ha m (by simp)
  have right := (List.pairwise_cons.mp b).1
  dsimp only
  constructor
  · intro bad
    have l (a : A) (ha : a ∈ xs) : a < lo :=
      Std.lt_of_le_of_lt (left a ha) bad
    have take : xs.filter (fun a => decide (a < lo)) = xs :=
      List.filter_eq_self.mpr (fun a ha => decide_eq_true (l a ha))
    have drop : xs.filter (inside lo hi) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have := l a ha
      simp [inside]
      grind
    have out : inside lo hi m = false := by
      simp [inside]
      grind
    rw [List.filter_append,take,List.filter_cons,
      ite_eq_left (decide_eq_true bad),List.length_append,
      List.filter_append,drop,List.filter_cons_of_neg
        (by simp [out] : ¬inside lo hi m = true),List.nil_append]
    have := List.length_filter_le (inside lo hi) ys
    simp only [List.length_cons]
    omega
  · intro bad
    have r (a : A) (ha : a ∈ ys) : hi < a :=
      Std.lt_of_lt_of_le bad (right a ha)
    have take : ys.filter (fun a => decide (hi < a)) = ys :=
      List.filter_eq_self.mpr (fun a ha => decide_eq_true (r a ha))
    have drop : ys.filter (inside lo hi) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have := r a ha
      simp [inside]
      grind
    have out : inside lo hi m = false := by
      simp [inside]
      grind
    rw [List.filter_append,List.filter_cons,take,
      ite_eq_left (decide_eq_true bad),List.length_append,
      List.filter_append,List.filter_cons_of_neg
        (by simp [out] : ¬inside lo hi m = true),drop,
      List.append_nil]
    have := List.length_filter_le (inside lo hi) xs
    simp only [List.length_cons]
    omega

end

/-!
## A certificate that no fixed linear sketch works

The images of the axes are two arbitrary output vectors. A linear
operator on the plane takes (x,y) to their linear combination with
coefficients x and y. The next identity holds in every output dimension.
The median at the four test inputs violates it.
-/

variable {K : Type} [Field K] {n : Nat}

theorem parallelogram (u v : Vec K n) :
    sq (mix 1 1 u v) + sq (mix 1 (-1) u v) =
      2*(sq (mix 1 0 u v) + sq (mix 0 1 u v)) := by
  have formula (a b : K) :
      sq (mix a b u v) = a^2*sq u + b^2*sq v +
        a*b*(dot u v + dot v u) := by
    unfold sq
    rw [dot_mix,dot_swap (mix a b u v) u,dot_mix,
      dot_swap (mix a b u v) v,dot_mix]
    grind
  rw [formula,formula,formula,formula]
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def middle (x y z : K) :=
  if x ≤ y then
    if z ≤ x then x else if y ≤ z then y else z
  else
    if z ≤ y then y else if x ≤ z then x else z

def reading (x y : K) := middle (x^2) (y^2) ((x+y)^2)

theorem obstruction (u v : Vec K n) :
    ¬ (∀ x y, sq (mix x y u v) = reading x y) := by
  intro h
  have p := parallelogram u v
  rw [h,h,h,h] at p
  have a : reading (1:K) 0 = 1 := by unfold reading middle; grind
  have b : reading (0:K) 1 = 1 := by unfold reading middle; grind
  have c : reading (1:K) 1 = 1 := by unfold reading middle; grind
  have d : reading (1:K) (-1) = 1 := by unfold reading middle; grind
  rw [a,b,c,d] at p
  grind

end C26.Median
