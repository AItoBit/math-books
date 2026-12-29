import Std

set_option warningAsError true

namespace C26.Trace

open Lean.Grind

/-!
# Exercise 46.4. What a quadratic probe can see

Imagine recording the readings of a black box on every input vector.
Would these data determine a nonsymmetric matrix? There are two parts to
the answer. Transposing the matrix leaves each reading unchanged. Conversely,
experiments with one or two active coordinates recover every entry of its
symmetric part. The diagonal can therefore be summed without identifying
the original matrix. The last section shows why a single random reading
can have that same sum as its mean.

We work over a commutative ring R. To form midpoints we take an element h
with h + h = 1. For real matrices one takes h equal to one half.
No order, completeness, or finite precision hypothesis is needed for the
algebraic identities. Dimensions include zero. The sums run over Fin n,
so each coordinate occurs exactly once.
-/

variable {R : Type} [CommRing R] {n : Nat}

abbrev Vec (R : Type) (n : Nat) := Fin n → R
abbrev Matrix (R : Type) (n : Nat) := Fin n → Fin n → R

def total {I : Type} (xs : List I) (f : I → R) : R :=
  match xs with
  | [] => 0
  | i :: ys => f i + total ys f

def sum (f : Fin n → R) := total (List.finRange n) f

section
variable {I J : Type}

theorem total_zero (xs : List I) :
    total xs (fun _ => (0 : R)) = 0 := by
  induction xs <;> simp only [total] <;> grind

theorem total_mix (xs : List I) (a b : R) (f g : I → R) :
    total xs (fun i => a * f i + b * g i) =
      a * total xs f + b * total xs g := by
  induction xs <;> simp only [total] <;> grind

theorem total_exchange (xs : List I) (ys : List J)
    (f : I → J → R) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons i xs ih =>
    rw [total, ih]
    have t := total_mix ys (1 : R) 1 (f i)
      (fun j => total xs (fun k => f k j))
    simp only [Semiring.one_mul] at t
    exact t.symm

end

theorem sum_mix (a b : R) (f g : Fin n → R) :
    sum (fun i => a * f i + b * g i) =
      a * sum f + b * sum g := total_mix _ a b f g

theorem sum_exchange (f : Fin n → Fin n → R) :
    sum (fun i => sum (f i)) =
      sum (fun j => sum (fun i => f i j)) :=
  total_exchange _ _ f

theorem sum_scale (a : R) (f : Fin n → R) :
    sum (fun i => a * f i) = a * sum f := by
  have t := sum_mix a 0 f f
  simpa only [Semiring.zero_mul, Semiring.add_zero] using t

def unit (i : Fin n) : Vec R n :=
  fun j => if i = j then 1 else 0

theorem total_unit (i : Fin n) (xs : List (Fin n))
    (hs : xs.Nodup) (f : Fin n → R) :
    total xs (fun j => unit i j * f j) =
      if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hs
    rw [total, ih ht]
    by_cases e : i = x
    · subst i
      simp [unit,hx,Semiring.add_zero,Semiring.one_mul]
    · simp [unit,e,Semiring.zero_mul]
      grind

theorem sum_unit (i : Fin n) (f : Fin n → R) :
    sum (fun j => unit i j * f j) = f i := by
  unfold sum
  rw [total_unit _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, ite_true]

/-!
## One matrix, two inputs

A cross reading uses a test vector x and a possibly different vector y.
This distinction lets us state transposition as an exchange of roles.
The row and column sums can be interchanged because both are finite.
-/

def cross (A : Matrix R n) (x y : Vec R n) :=
  sum fun i => sum fun j => A i j * (x i * y j)

def probe (A : Matrix R n) (x : Vec R n) := cross A x x

def tr (A : Matrix R n) := sum fun i => A i i

def transpose (A : Matrix R n) : Matrix R n := fun i j => A j i

def symmetricPart (h : R) (A : Matrix R n) : Matrix R n :=
  fun i j => h * (A i j + A j i)

def skewPart (h : R) (A : Matrix R n) : Matrix R n :=
  fun i j => h * (A i j - A j i)

theorem cross_transpose (A : Matrix R n) (x y : Vec R n) :
    cross (transpose A) x y = cross A y x := by
  unfold cross transpose
  rw [sum_exchange]
  apply congrArg sum
  funext i
  apply congrArg sum
  funext j
  grind

theorem probe_transpose (A : Matrix R n) (z : Vec R n) :
    probe (transpose A) z = probe A z := cross_transpose A z z

theorem cross_matrix (a b : R) (A B : Matrix R n)
    (x y : Vec R n) :
    cross (fun i j => a * A i j + b * B i j) x y =
      a * cross A x y + b * cross B x y := by
  unfold cross
  rw [← sum_mix]
  apply congrArg sum
  funext i
  dsimp only
  rw [← sum_mix]
  apply congrArg sum
  funext j
  grind

theorem half_twice (h : R) (half : h + h = 1) (a : R) :
    h * (a + a) = a := by
  calc
    _ = (h + h) * a := by grind
    _ = a := by rw [half, Semiring.one_mul]

theorem decompose (h : R) (half : h + h = 1) (A : Matrix R n) :
    A = (fun i j => symmetricPart h A i j + skewPart h A i j) ∧
    transpose (symmetricPart h A) = symmetricPart h A ∧
    transpose (skewPart h A) = (fun i j => -skewPart h A i j) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;>
    simp only [transpose, symmetricPart, skewPart] <;> grind

theorem probe_sym (h : R) (half : h + h = 1)
    (A : Matrix R n) (z : Vec R n) :
    probe (symmetricPart h A) z = probe A z := by
  have m : symmetricPart h A =
      (fun i j => h * A i j + h * transpose A i j) := by
    funext i j
    unfold symmetricPart transpose
    grind
  unfold probe
  rw [m, cross_matrix, cross_transpose]
  have := half_twice h half (cross A z z)
  grind

theorem probe_skew (h : R) (A : Matrix R n) (z : Vec R n) :
    probe (skewPart h A) z = 0 := by
  have m : skewPart h A =
      (fun i j => h * A i j + (-h) * transpose A i j) := by
    funext i j
    unfold skewPart transpose
    grind
  unfold probe
  rw [m, cross_matrix, cross_transpose]
  grind

/-!
## What survives on the diagonal

If B is skew, each diagonal entry equals its own negative. Its double
vanishes. Multiplication by h therefore kills the entry itself. In contrast,
symmetrizing a matrix preserves each diagonal entry separately.
-/

theorem skew_vanishes (h : R) (half : h + h = 1)
    (B : Matrix R n) (hs : ∀ i j, B j i = -B i j) :
    (∀ i, B i i = 0) ∧ tr B = 0 ∧ ∀ z, probe B z = 0 := by
  have d (i : Fin n) : B i i = 0 := by
    have t : B i i + B i i = 0 := by
      calc
        _ = B i i + -B i i := congrArg (B i i + ·) (hs i i)
        _ = 0 := by grind
    rw [← half_twice h half (B i i), t, Semiring.mul_zero]
  have e : symmetricPart h B = (fun _ _ => 0) := by
    funext i j
    unfold symmetricPart
    rw [hs i j]
    grind
  refine ⟨d, ?_, ?_⟩
  · unfold tr sum
    simp only [d]
    exact total_zero _
  · intro z
    rw [← probe_sym h half B, e]
    unfold probe cross sum
    simp only [Semiring.zero_mul, total_zero]

theorem diagonal_sym (h : R) (half : h + h = 1)
    (A : Matrix R n) (i : Fin n) :
    symmetricPart h A i i = A i i := half_twice h half _

theorem trace_sym (h : R) (half : h + h = 1) (A : Matrix R n) :
    tr (symmetricPart h A) = tr A := by
  unfold tr
  simp only [diagonal_sym h half]

/-!
## Reconstructing the visible part

Apply the instrument to the sum of two coordinate vectors. Subtract the
two single-coordinate measurements. The four terms in the expanded
expression leave a pair of transposed entries whose sum we can halve.
The test also works when the indices coincide.
-/

def plus (x y : Vec R n) : Vec R n := fun i => x i + y i

theorem sum_add (f g : Fin n → R) :
    sum (fun i => f i + g i) = sum f + sum g := by
  have t := sum_mix (1 : R) 1 f g
  simpa only [Semiring.one_mul] using t

theorem cross_add_left (A : Matrix R n) (x y z : Vec R n) :
    cross A (plus x y) z = cross A x z + cross A y z := by
  unfold cross plus
  rw [← sum_add]
  apply congrArg sum
  funext i
  rw [← sum_add]
  apply congrArg sum
  funext j
  grind

theorem cross_add_right (A : Matrix R n) (x y z : Vec R n) :
    cross A x (plus y z) = cross A x y + cross A x z := by
  rw [← cross_transpose, cross_add_left,
    cross_transpose, cross_transpose]

theorem cross_units (A : Matrix R n) (i j : Fin n) :
    cross A (unit i) (unit j) = A i j := by
  have row (k : Fin n) :
      sum (fun l => A k l * (unit i k * unit j l)) =
      unit i k * A k j := by
    calc
      _ = sum (fun l => unit j l * (unit i k * A k l)) := by
        apply congrArg sum
        funext l
        grind
      _ = _ := sum_unit j (fun l => unit i k * A k l)
  unfold cross
  simp only [row]
  exact sum_unit i (fun k => A k j)

theorem recover_entry (h : R) (A : Matrix R n) (i j : Fin n) :
    symmetricPart h A i j =
      h * (probe A (plus (unit i) (unit j)) -
        probe A (unit i) - probe A (unit j)) := by
  unfold symmetricPart probe
  rw [cross_add_left, cross_add_right, cross_add_right]
  simp only [cross_units]
  grind

theorem visible_iff (h : R) (half : h + h = 1)
    (A B : Matrix R n) :
    (∀ z, probe A z = probe B z) ↔
      symmetricPart h A = symmetricPart h B := by
  constructor
  · intro eq
    funext i j
    rw [recover_entry, recover_entry, eq, eq, eq]
  · intro e z
    rw [← probe_sym h half A, e, probe_sym h half B]

theorem trace_from_readings (A : Matrix R n) :
    sum (fun i => probe A (unit i)) = tr A := by
  unfold tr probe
  simp only [cross_units]

/-!
## A single random measurement

Let E read a scalar observable of a vector. Moving a finite sum through E
only needs additivity and a zero rule. One more linearity rule moves the
coefficient Aᵢⱼ out of a reading. The remaining observable is the product
of coordinates i and j. Its second moment, without centering, is the only
information about the law used in the trace calculation.

The theorem below gives a sufficient condition on these second moments.
We next construct a law meeting these hypotheses by independent fair
coordinate flips. No symmetry of A is used in either argument.
-/

abbrev Reader (R : Type) (n : Nat) := (Vec R n → R) → R

structure Linear (E : Reader R n) : Prop where
  zero : E (fun _ => 0) = 0
  add : ∀ f g, E (fun z => f z + g z) = E f + E g
  scale : ∀ a f, E (fun z => a * f z) = a * E f

theorem read_total (E : Reader R n) (linear : Linear E)
    (xs : List (Fin n)) (f : Fin n → Vec R n → R) :
    E (fun z => total xs (fun i => f i z)) =
      total xs (fun i => E (f i)) := by
  induction xs with
  | nil => exact linear.zero
  | cons i xs ih =>
    simp only [total]
    rw [linear.add, ih]

theorem read_sum (E : Reader R n) (linear : Linear E)
    (f : Fin n → Vec R n → R) :
    E (fun z => sum (fun i => f i z)) =
      sum (fun i => E (f i)) := read_total E linear _ f

theorem expected_probe (E : Reader R n) (linear : Linear E)
    (A : Matrix R n) :
    E (fun z => probe A z) =
      sum (fun i => sum (fun j =>
        A i j * E (fun z => z i * z j))) := by
  unfold probe cross
  rw [read_sum E linear
    (fun i z => sum (fun j => A i j * (z i * z j)))]
  apply congrArg sum
  funext i
  rw [read_sum E linear
    (fun j z => A i j * (z i * z j))]
  apply congrArg sum
  funext j
  exact linear.scale (A i j) (fun z => z i * z j)

theorem isotropic_trace (E : Reader R n) (linear : Linear E)
    (moments : ∀ i j, E (fun z => z i * z j) = unit i j)
    (A : Matrix R n) :
    E (fun z => probe A z) = tr A := by
  rw [expected_probe E linear]
  unfold tr
  apply congrArg sum
  funext i
  calc
    _ = sum (fun j => unit i j * A i j) := by
      apply congrArg sum
      funext j
      rw [moments]
      grind
    _ = _ := sum_unit i (A i)

/-!
## Construct the law

Start at the all-ones vector and go through the coordinates once. At each
coordinate use the average of the two continuations, keeping the sign or
reversing it. Each branch receives one half of the incoming weight.
The recursion is the definition of the finite experiment, so it makes no
assumption about an external generator.

A diagonal product survives every flip. A mixed product cancels when
either of its two coordinates is flipped. The proof keeps the unprocessed
list and the starting vector arbitrary, which permits both branches to use
the same induction hypothesis.
-/

def flip (k : Fin n) (z : Vec R n) : Vec R n :=
  fun i => if k = i then -z i else z i

def trial (h : R) : List (Fin n) → Vec R n → Reader R n
  | [], z, f => f z
  | k :: xs, z, f =>
      h * (trial h xs z f + trial h xs (flip k z) f)

theorem trial_linear (h : R) (xs : List (Fin n)) (z : Vec R n) :
    Linear (trial h xs z) := by
  induction xs generalizing z with
  | nil =>
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons k xs ih =>
    have a := ih z
    have b := ih (flip k z)
    constructor
    · rw [trial, a.zero, b.zero]
      grind
    · intro f g
      rw [trial, a.add, b.add, trial, trial]
      grind
    · intro c f
      rw [trial, a.scale, b.scale, trial]
      grind

theorem trial_one (h : R) (half : h + h = 1)
    (xs : List (Fin n)) (z : Vec R n) :
    trial h xs z (fun _ => 1) = 1 := by
  induction xs generalizing z with
  | nil => rfl
  | cons k xs ih =>
    rw [trial, ih, ih]
    exact half_twice h half 1

theorem trial_pair (h : R) (half : h + h = 1)
    (xs : List (Fin n)) (z : Vec R n) (i j : Fin n) :
    trial h xs z (fun v => v i * v j) =
      if i ≠ j ∧ (i ∈ xs ∨ j ∈ xs) then 0 else z i * z j := by
  induction xs generalizing z with
  | nil => simp [trial]
  | cons k xs ih =>
    rw [trial, ih, ih]
    have same := half_twice h half (z i * z j)
    simp only [List.mem_cons, flip]
    grind

def signs (h : R) : Reader R n :=
  trial h (List.finRange n) (fun _ => 1)

theorem sign_moments (h : R) (half : h + h = 1) (i j : Fin n) :
    signs h (fun z => z i * z j) = unit i j := by
  unfold signs
  rw [trial_pair h half]
  by_cases e : i = j <;> simp [unit, e, List.mem_finRange,
    Semiring.one_mul]

theorem sign_trace (h : R) (half : h + h = 1) (A : Matrix R n) :
    signs h (fun z => probe A z) = tr A :=
  isotropic_trace (signs h) (trial_linear _ _ _)
    (sign_moments h half) A

end C26.Trace
