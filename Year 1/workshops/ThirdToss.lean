import MathBooks.Calculus

namespace Workshop.ThirdToss

/-!
## On which toss does the first repeat occur?

For Exercise 13.14, imagine that all three tosses are written down before
we look at the results. Read from left to right and stop at the first pair
of equal neighbors. Which slips cause us to stop on the third toss?

Write true for heads and false for tails. A slip qualifies precisely when
its first two entries differ and its last two agree. If the first entry
is heads, the other two must be tails. Starting with tails forces two
heads. Checking the eight possibilities proves the equivalence.
-/

def stops (a b c : Bool) : Bool := (a != b) && (b == c)

theorem strings (a b c : Bool) :
    stops a b c = true ↔
      (a = true ∧ b = false ∧ c = false) ∨ (a = false ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-!
### A probability on the eight slips

Assign probability p to heads on every branch, independently of previous
outcomes. For an event E, a one at a leaf means that the slip belongs to E.
A zero means it does not. Replace each pair of leaves by the weighted
average of its two values. Repeating this three times adds precisely the
weights of the qualifying slips. This is the independent product model.
-/

def average (p : ℝ) (f : Bool → ℝ) : ℝ := p * f true + (1 - p) * f false

def probability (p : ℝ) (E : Bool → Bool → Bool → Bool) : ℝ :=
  average p fun a => average p fun b => average p fun c => if E a b c then 1 else 0

/-!
A weighted average of nonnegative values is nonnegative, since each weight
is nonnegative. Apply this observation three times. For the certain event,
averaging two ones always gives one.
-/

theorem model (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∀ E, 0 ≤ probability p E) ∧ probability p (fun _ _ _ => true) = 1 := by
  have nonneg (f : Bool → ℝ) (hf : ∀ b, 0 ≤ f b) : 0 ≤ average p f :=
    add_nonneg (mul_nonneg hp (hf true)) (mul_nonneg (sub_nonneg.mpr hu) (hf false))
  constructor
  · intro E
    apply nonneg
    intro a
    apply nonneg
    intro b
    apply nonneg
    intro c
    split <;> norm_num
  · simp [probability, average] <;> ring

/-!
### From slips to a polynomial

The HTT leaf contributes p(1 − p)² and THH contributes (1 − p)p². Each
other leaf contributes zero. Factoring gives p(1 − p).
-/

theorem eventMass (p : ℝ) :
    probability p stops = (1-p)^2*p + p^2*(1-p) := by
  simp [probability, average, stops] <;> ring

/-!
### Determine all equality cases

The bounds follow from the polynomial result on page 184. A zero product
requires p = 0 or p = 1, and both work. For the maximum, subtract the
probability from one quarter to obtain (p − 1/2)². This square vanishes
exactly at p = 1/2. Thus the endpoints are the only minimizers and the
fair coin is the unique maximizer.
-/

theorem extrema (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ probability p stops ∧ probability p stops ≤ 1/4 ∧
    (probability p stops = 0 ↔ p = 0 ∨ p = 1) ∧
    (probability p stops = 1/4 ↔ p = 1/2) := by
  rw [eventMass]
  have h := Course.C13.sharpStopping p hp hu
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [show (1-p)^2*p + p^2*(1-p) = p*(1-p) by ring, mul_eq_zero, sub_eq_zero, eq_comm (a := 1)]
  · constructor
    · intro he
      have hz : (p - 1/2)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · rintro rfl
      norm_num

end Workshop.ThirdToss
