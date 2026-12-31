import Std

namespace MathBooks.SignalProcessing

/-!
# Signal Processing · Discrete filters and sampling

Undergraduate, year four. December 2026 study edition for Lean 4.36.0.

A discrete signal assigns a rational amplitude to each integer index.
Integer indices let us write delays independently of any truncation or
edge convention. The chapters derive properties of elementary filters
and give a precise example of information lost by subsampling.
-/
abbrev Signal := Int → Rat

def delay (s : Signal) (n : Int) : Signal := fun t => s (t - n)

def twoTap (a b : Rat) (s : Signal) : Signal :=
  fun t => a * s t + b * s (t - 1)

/-!
## 1. Linearity and time invariance

A filter is linear when it preserves linear combinations. It is
time invariant when filtering and delaying commute. The two-tap filter
takes a weighted sum of the present and previous values.

**C6.1.1. Superposition.** Expand the filter of a linear combination.
There are four products. Regroup those containing the first signal
and those containing the second signal, and factor their coefficients.
-/
theorem twoTap_superposition (a b x y : Rat) (s r : Signal) (t : Int) :
    twoTap a b (fun n => x * s n + y * r n) t =
      x * twoTap a b s t + y * twoTap a b r t := by
  unfold twoTap
  grind

/-!
**Exercise C6.1.E1.** Delay a signal by n before and after the filter.
Hint. Compare the argument of the second tap. Solution. The delayed
previous sample has index (t − 1) − n in the first calculation and
(t − n) − 1 in the second. These integers are equal.
-/
theorem twoTap_commutes_delay (a b : Rat) (s : Signal) (n t : Int) :
    twoTap a b (delay s n) t = delay (twoTap a b s) n t := by
  unfold twoTap delay
  have indices : t - 1 - n = t - n - 1 := by omega
  rw [indices]

/-!
## 2. Cascading two filters

Cascading a filter with weights (a, b) after one with weights (c, d)
extends the dependence to three adjacent samples. To derive the new
coefficients, collect the contributions at each index: one contribution
at t, two at t − 1, and one at t − 2.
-/

/-!
**C6.2.1. Cascade identity.** At time t, the outer first tap contributes
ac and ad. Its second tap contributes bc and bd one sample later. The
middle contributions therefore add. Lean first aligns the indices and
then checks the polynomial identity.
-/
theorem cascade_coefficients (a b c d : Rat) (s : Signal) (t : Int) :
    twoTap a b (twoTap c d s) t =
      (a * c) * s t + (a * d + b * c) * s (t - 1) + (b * d) * s (t - 2) := by
  unfold twoTap
  have index : t - 1 - 1 = t - 2 := by omega
  rw [index]
  grind

/-!
**Exercise C6.2.E1.** Choose taps (1, −1) and apply them to a constant
signal. Solution. The present value and its negative sum to zero.
Thus the first-difference filter removes a constant offset.
-/
theorem first_difference_constant (value : Rat) (t : Int) :
    twoTap 1 (-1) (fun _ => value) t = 0 := by
  unfold twoTap
  grind

/-!
## 3. Subsampling and ambiguity

Keeping only even samples gives the sequence k ↦ s(2k). To see why
reconstruction requires prior information, compare the zero signal with
one taking value one on odd indices and zero on even indices.
-/
def evenSamples (s : Signal) : Signal := fun k => s (2 * k)

def oddPulseTrain : Signal := fun t => if t % 2 = 0 then 0 else 1

/-!
**C6.3.1. Equal measurements.** Every sampling index 2k has remainder
zero modulo two, even when k is negative. At such indices the pulse
train and the zero signal have the same value.
-/
theorem equal_even_samples : evenSamples oddPulseTrain = evenSamples (fun _ => 0) := by
  funext k
  unfold evenSamples oddPulseTrain
  have even : (2 * k) % 2 = 0 := by omega
  simp [even]

/-!
**Exercise C6.3.E1.** Give an index witnessing that the signals differ.
Solution. Use index one. The pulse train is one there and the zero
signal is zero. Therefore even-index sampling is not injective on the
unrestricted space of signals.
-/
theorem oddPulseTrain_ne_zero : oddPulseTrain ≠ (fun _ => 0) := by
  intro same
  have atOne := congrFun same 1
  simp [oddPulseTrain] at atOne

end MathBooks.SignalProcessing
