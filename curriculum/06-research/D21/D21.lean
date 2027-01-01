import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D21

attribute [local simp] Int.neg_mul Int.mul_neg Int.neg_neg

/-!
# Higher-Order Fourier Analysis

Research study draft · 2026

Boolean Fourier analysis begins with characters on a cube.
These functions turn multiplicative structure into linear
coefficient calculations. This draft proves elementary character
sums on finite cubes. Higher-order uniformity norms, inverse
theorems and applications remain to be developed.

The Lean 4.36.0 code uses Std and integer-valued unnormalized
sums. Bit lists represent coordinates in a fixed order.
-/

/-!
# 1. Signs on a cube

A character indexed by a mask is negative when an odd number of
selected coordinates are true. The recursive definition multiplies
by minus one for each selected true bit.

Exercise 1. The mask `[true,false]` is negative at `[true,true]`.
-/
def walsh : List Bool → List Bool → Int
  | [], _ => 1
  | _ :: _, [] => 1
  | a :: as, b :: bs => if a && b then -(walsh as bs) else walsh as bs

theorem exercise_sign : walsh [true, false] [true, true] = -1 := by decide

theorem walsh_nil (xs : List Bool) : walsh [] xs = 1 := rfl

theorem walsh_zero (mask : List Bool) :
    walsh mask (List.replicate mask.length false) = 1 := by
  induction mask with
  | nil => rfl
  | cons a as ih => cases a <;> simpa [walsh, List.replicate_succ] using ih

/-!
# 2. Unit magnitude

Every character value is either one or minus one. Its square is
one, including when a coordinate is missing. For the usual cube
interpretation, masks and points have equal lengths.

Exercise 2. A character squared at any point is one.
-/
theorem walsh_square (mask point : List Bool) :
    walsh mask point * walsh mask point = 1 := by
  induction mask generalizing point with
  | nil => simp [walsh]
  | cons a as ih =>
    cases point with
    | nil => simp [walsh]
    | cons b bs =>
      have ht := ih bs
      cases a <;> cases b <;> simp [walsh, ht]

theorem exercise_square : walsh [true, true] [true, false] ^ 2 = 1 := by decide

/-!
# 3. Summing the cube

The unnormalized sum over an n-dimensional cube has two halves
according to the first bit. The recursive sum avoids storing
all cube points explicitly.

Exercise 3. A constant one function sums to eight on the
three-dimensional cube.
-/
def cubeSum : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | n + 1, f => cubeSum n (fun xs => f (false :: xs) + f (true :: xs))

theorem exercise_cube : cubeSum 3 (fun _ => 1) = 8 := by decide

theorem cube_zero (n : Nat) : cubeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cubeSum n (fun _ => 0 + 0) = 0
    simpa using ih

/-!
# 4. Linearity

Summation distributes over addition. This is the finite analogue
of linearity of the integral used to define Fourier coefficients.

Exercise 4. The sum of two constant one functions on a one-cube is four.
-/
theorem cube_add (n : Nat) (f g : List Bool → Int) :
    cubeSum n (fun xs => f xs + g xs) = cubeSum n f + cubeSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change cubeSum n (fun xs => (f (false :: xs) + g (false :: xs)) +
      (f (true :: xs) + g (true :: xs))) = _
    have he : (fun xs => (f (false :: xs) + g (false :: xs)) +
        (f (true :: xs) + g (true :: xs))) =
        (fun xs => (f (false :: xs) + f (true :: xs)) +
          (g (false :: xs) + g (true :: xs))) := by
      funext xs
      omega
    rw [he, ih] <;> rfl

theorem exercise_linear : cubeSum 1 (fun _ => 1 + 1) = 4 := by decide

/-!
# 5. The constant character

The empty mask represents the constant character. More generally
the all-false mask has value one at every point. Summing the
constant one function counts cube vertices.

Exercise 5. The constant character on a two-cube sums to four.
-/
theorem cube_one (n : Nat) : cubeSum n (fun _ => 1) = (2 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cubeSum n (fun _ => 1 + 1) = _
    have h := cube_add n (fun _ => 1) (fun _ => 1)
    rw [h, ih, Int.pow_succ]
    omega

theorem exercise_one : cubeSum 2 (fun _ => 1) = 4 := by decide

/-!
# 6. Cancellation

A nonconstant character has sum zero. If its first mask bit is
true, the two halves cancel point by point. Otherwise the proof
reduces to the remaining mask.

Exercise 6. The character selecting the first of two bits sums to zero.
-/
theorem walsh_sum_zero (mask : List Bool) (h : true ∈ mask) :
    cubeSum mask.length (walsh mask) = 0 := by
  induction mask with
  | nil => simp at h
  | cons a as ih =>
    cases a with
    | true =>
      change cubeSum as.length (fun xs => walsh as xs + -(walsh as xs)) = 0
      have he : (fun xs => walsh as xs + -(walsh as xs)) = (fun _ => (0 : Int)) := by
        funext xs
        omega
      rw [he, cube_zero]
    | false =>
      have ht : true ∈ as := by simpa using h
      change cubeSum as.length (fun xs => walsh as xs + walsh as xs) = 0
      rw [cube_add, ih ht]
      rfl

theorem exercise_cancel : cubeSum 2 (walsh [true, false]) = 0 :=
  walsh_sum_zero [true, false] (by decide)

/-!
# 7. Pointwise products

Multiplying two characters corresponds to adding their masks
coordinatewise modulo two. The operation below truncates when
one list ends, so the usual character identity requires equal
mask and point lengths.

Exercise 7. Two identical masks cancel under exclusive or.
-/
def xorMask : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a != b) :: xorMask as bs
  | _, _ => []

theorem exercise_xor : xorMask [true, false] [true, true] = [false, true] := by decide

theorem walsh_xor (a b x : List Bool) (ha : a.length = x.length)
    (hb : b.length = x.length) :
    walsh (xorMask a b) x = walsh a x * walsh b x := by
  induction x generalizing a b with
  | nil =>
    have ha' : a = [] := List.length_eq_zero_iff.mp ha
    have hb' : b = [] := List.length_eq_zero_iff.mp hb
    subst a
    subst b
    rfl
  | cons c xs ih =>
    cases a with
    | nil => simp at ha
    | cons d ds =>
      cases b with
      | nil => simp at hb
      | cons e es =>
        have hd : ds.length = xs.length := Nat.succ.inj ha
        have he : es.length = xs.length := Nat.succ.inj hb
        have hi := ih ds es hd he
        cases c <;> cases d <;> cases e <;> simp [xorMask, walsh, hi]

theorem xor_length (a b : List Bool) (h : a.length = b.length) :
    (xorMask a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [xorMask]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have ht : xs.length = ys.length := Nat.succ.inj h
      simp [xorMask, ih ys ht]

theorem walsh_xor_any (a b x : List Bool) (h : a.length = b.length) :
    walsh (xorMask a b) x = walsh a x * walsh b x := by
  induction x generalizing a b with
  | nil => cases a <;> cases b <;> simp [walsh, xorMask]
  | cons c xs ih =>
    cases a with
    | nil =>
      have hb : b = [] := List.length_eq_zero_iff.mp h.symm
      subst b
      rfl
    | cons d ds =>
      cases b with
      | nil => simp at h
      | cons e es =>
        have ht : ds.length = es.length := Nat.succ.inj h
        have hi := ih ds es ht
        cases c <;> cases d <;> cases e <;> simp [xorMask, walsh, hi]

/-!
# 8. Orthogonality

Distinct masks produce orthogonal characters under the uniform
sum. A differing coordinate survives in their exclusive-or,
and its sum vanishes. The theorem below states the cancellation
in terms of a nonzero exclusive-or mask.

Exercise 8. The characters `[true,false]` and `[false,true]` have
zero inner product.
-/
def inner (n : Nat) (f g : List Bool → Int) : Int :=
  cubeSum n (fun xs => f xs * g xs)

theorem inner_walsh (a b : List Bool) (hl : a.length = b.length)
    (hz : true ∈ xorMask a b) :
    inner a.length (walsh a) (walsh b) = 0 := by
  unfold inner
  have he : (fun xs => walsh a xs * walsh b xs) =
      (fun xs => walsh (xorMask a b) xs) := by
    funext xs
    -- The cube sum only evaluates equal-length points. Extend the
    -- identity below to arbitrary points by truncation.
    exact (walsh_xor_any a b xs hl).symm
  rw [he]
  have hx : (xorMask a b).length = a.length := xor_length a b hl
  rw [← hx]
  exact walsh_sum_zero _ hz

/-!
# 9. Orthogonality in examples

An inner product adds the products of character values at all
points. For different masks those products cancel. The following
examples illustrate the identity without normalization.

Exercise 9. Two different one-bit characters have inner product zero.
-/
theorem exercise_inner : inner 1 (walsh [true]) (walsh [false]) = 0 := by decide

/-!
# 10. Normalization

The self-inner-product is the size of the cube. Dividing by
that size gives the usual normalized inner product. The proof
uses the pointwise square identity.

Exercise 10. A two-bit character has self-inner-product four.
-/
theorem cube_congr (n : Nat) (f g : List Bool → Int)
    (h : ∀ xs, xs.length = n → f xs = g xs) : cubeSum n f = cubeSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    change cubeSum n (fun xs => f (false :: xs) + f (true :: xs)) =
      cubeSum n (fun xs => g (false :: xs) + g (true :: xs))
    apply ih
    intro xs hx
    rw [h (false :: xs) (by simp [hx]), h (true :: xs) (by simp [hx])]

theorem self_inner (mask : List Bool) :
    inner mask.length (walsh mask) (walsh mask) = (2 : Int) ^ mask.length := by
  unfold inner
  have he : (fun xs => walsh mask xs * walsh mask xs) = (fun _ => (1 : Int)) := by
    funext xs
    exact walsh_square mask xs
  rw [he, cube_one]

theorem exercise_self : inner 2 (walsh [true, false]) (walsh [true, false]) = 4 := by decide

/-!
# 11. Scope

Character orthogonality is the starting point for Fourier
expansion. An inverse theorem for a higher-order norm needs
substantially more structure than the finite identities here.
-/

end D21
