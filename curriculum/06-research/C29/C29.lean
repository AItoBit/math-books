import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

noncomputable section
namespace C29
open Matrix
open scoped BigOperators Matrix

/-!
# Theory of Deep Learning

## What can we guarantee about a trained network?

Suppose two models agree on the training set. One has a hundred times as many parameters. One converged more quickly. One will be deployed on sequences longer than any used in training. Which of these facts should change our prediction about their behavior tomorrow?

This book separates four questions. What functions can the architecture represent? Which solutions can an update rule find? How much evidence supports moving from training data to a population? Which invariants survive the reuse of a layer on a different input?

We study these questions through finite models that can be analyzed exactly. A small counterexample can invalidate a general explanation. A constructive bound can identify where an assumption first becomes useful. Both kinds of result will matter when the examples grow from a single rectifier to a model with many interacting positions.

## How to study this book

The prerequisite is C12, Mathematics of Machine Learning. We use finite-dimensional linear algebra, real inequalities, functions and induction. Probability calculations specify their finite models explicitly. No previous proof-assistant experience is required for the mathematical text.

Each chapter begins with a research connection and a reading list of its five results. Each result then occupies two pages. Read the mathematical argument first. On the next page, compare the Lean type with the hypotheses you used. The fifth result in each chapter is an exercise with a solution. Try it before reading past the problem.

The four parts can also be studied as seminars. For the interaction of depth with training start with the folding construction, then compare it with the product of trainable weights. For prediction beyond the training set, start with the distinction between fitting and selecting an interpolant.

## Scope of the formalization

Each of the 160 theorem proofs and 40 exercise solutions has a named Lean proof in this volume. The module contains the definitions as they enter the argument. The proof index links each declaration to its mathematical statement and the pages on which the argument and code appear.

Chapter openings and reading notes provide research context. References identify external work and do not import its conclusions as verified results. Interpretations, questions for further study and guidance on implementation are outside the proof count. In particular a finite calculation about one architecture does not assert how an arbitrary trained model will behave.

A kernel checks the formal statements. Comparing those statements with the words on the preceding page is a separate mathematical task. Inspect the domains, sums and side conditions first. They are often the most instructive part of a proof.

## Representation

How does a small set of gates become a construction with a quantitative guarantee? Keep a record of the interval where each identity is valid, then check that every intermediate signal stays inside its promised range.

## Training dynamics

The update rule carries information that a list of minimizers cannot reveal. Follow a perturbation through a layer, follow sensitivity backward, and then track which coefficients move when the loss changes.

## Learning guarantees

A training sample, a distribution and a fitted predictor enter different quantifiers. In each argument identify when the predictor is fixed and what information is available at that moment.

## Sequence models

A signal now shares its representation with other positions. Track what the layer preserves exactly, what the weights can amplify and where a normalization choice enters the proof.

## A reader’s guide to Lean

A theorem starts with its name. Parameters inside braces are often inferred from later arguments. A colon introduces the type. In a theorem the part after the last parameter describes what must be proved. The proof begins after the assignment sign.

The tactic intro brings a quantified variable or a hypothesis into scope. The tactic rw replaces equals by equals. The tactic apply reduces a goal to the hypotheses of a known result. A calc block makes the chain of equalities or inequalities visible. The ring tactic proves polynomial identities, while linarith combines linear inequalities. Each successful tactic contributes to a proof term checked by the kernel.

When a proof uses an earlier result, read its type as an interface. Check which of its parameters are inferred and which must be supplied. The accompanying checks file gives the elaborated statements.

## The shared environment

The complete module starts with these imports and settings. Definitions and lemmas persist in book order. To replay an argument, retain its earlier dependencies and any local section variables. The accompanying source project records the toolchain and dependency revisions.

The audit queries every named result for its transitive axioms. Its permitted foundations are propositional extensionality, classical choice and quotient soundness. These are foundational assumptions of the library. No additional mathematical axioms are introduced.
-/

/-!
# 1. The algebra of a rectifier

A signal may need to pass unchanged through a layer that discards every negative input. How many channels should we allocate to that signal? Questions of this sort arise whenever a theoretical construction specifies a shortcut that an implementation must carry through several nonlinear layers. We start by giving each elementary operation a precise scalar meaning. Affine combinations may have signed coefficients, and a rectifier acts on one real number. Later chapters count the resulting gates and compare architectures. For a broader view of the geometry behind these identities, see Balestriero and Baraniuk's [Mad Max](https://arxiv.org/abs/1805.06576). Here we will build explicit formulas with all endpoint conventions fixed.
-/

/-!
## 1.1 Carrying a signed signal

An affine readout can subtract two channel values. This suggests sending a signal and its negative through parallel copies of the same gate. Write $`R(x)=\max(x,0)` for the rectified linear unit, abbreviated ReLU.

**Theorem.** For every real input the two-channel construction has exact signed output

$$`R(x)-R(-x)=x.`

**Proof.** If $`x\le 0`, then the first channel returns zero while the second returns $`-x`, so subtraction recovers $`x`. In the other case $`0\le x`, the first channel returns $`x` and the second returns zero. Both calculations include the origin and prescribe the same answer there. The identity therefore requires no convention about a derivative at the gate's switching point.
-/

def aRelu (x : ℝ) : ℝ := max x 0

theorem aWire (x : ℝ) :
    aRelu x - aRelu (-x) = x := by
  unfold aRelu
  rcases le_total x 0 with h | h
  · rw [max_eq_right h,
      max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,
      max_eq_right (neg_nonpos.mpr h)]
    ring

/-!
The maximum takes its left argument when that argument is greater or equal. In the negative-input branch, the lemma giving nonnegativity of the negated input is exactly what the second rewrite needs. The two final ring steps check the signs after subtraction.
-/

/-!
## 1.2 A comparison gate

Suppose a unit should return the larger of two scores. Route the second score directly to the output and ask the nonlinear channel to correct it only when the first score exceeds it. The sign of their difference tells us which route is active.

**Theorem.** For any two real scores $`x,y` one has

$$`y+R(x-y)=\max(x,y).`

**Proof.** In the region $`x\le y`, the input to the rectifier is nonpositive. The correction vanishes and the maximum equals $`y`. In the region $`y\le x`, the correction is $`x-y`. Adding it to $`y` gives $`x`, the larger score there. Along the common boundary either calculation returns the tied score.
-/

theorem aCompare (x y : ℝ) :
    y + aRelu (x-y) = max x y := by
  unfold aRelu
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),
      max_eq_right h]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),
      max_eq_left h]
    ring

/-!
Each branch rewrites two different maxima. The first rewrite uses an inequality on a difference. The second uses the original comparison of scores. Keeping both rewrites explicit records that the switching thresholds coincide.
-/

/-!
## 1.3 The gain of a single channel

A unit with a switching point might look dangerous when two close signals arrive on opposite sides of that point. The useful quantity for comparing them is the change in output relative to the change in input.

**Theorem.** If $`x\le y`, then

$$`0\le R(y)-R(x)\le y-x.`

**Proof.** When $`y\le0`, both outputs vanish. When $`x\ge0`, the difference equals the full increment $`y-x`. The remaining arrangement is $`x\le0\le y`. Its output increment is $`y`, which is nonnegative and bounded above by $`y-x` since subtracting the nonpositive $`x` can only increase $`y`. These three arrangements include positions exactly at the switch and exhaust all ordered pairs.
-/

theorem aGain (x y : ℝ) (h : x ≤ y) :
    0 ≤ aRelu y - aRelu x ∧
    aRelu y - aRelu x ≤ y-x := by
  unfold aRelu
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy,
      max_eq_right (h.trans hy)]
    constructor <;> linarith
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hy, max_eq_right hx]
    constructor <;> linarith
  · rw [max_eq_left hy, max_eq_left hx]
    constructor <;> linarith

/-!
The first comparison handles the entire inactive region in one branch. Only the branch with nonnegative upper endpoint needs a second comparison. Splitting the conjunction at the end leaves linear real inequalities for the solver.
-/

/-!
## 1.4 Moving scale across a gate

A hidden channel often has an adjustable gain both before and after activation. To understand whether the placement of a gain matters, fix its sign. We allow the incoming score to include a bias, so scaling the score means scaling that bias as well.

**Theorem.** For $`c\ge0` and any real $`x`,

$$`R(cx)=cR(x).`

**Proof.** If $`x\le0`, the product of the nonnegative gain and this nonpositive signal is nonpositive. Both rectified values vanish, and multiplying zero by $`c` leaves zero. If $`x\ge0`, both signals are nonnegative. Each rectifier returns its argument, so both sides reduce to $`cx`. This includes a gain of zero, without needing to divide by the gain.
-/

theorem aScale (c x : ℝ) (hc : 0 ≤ c) :
    aRelu (c*x) = c*aRelu x := by
  unfold aRelu
  rcases le_total x 0 with h | h
  · have p : c*x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc h
    rw [max_eq_right p, max_eq_right h,
      mul_zero]
  · have p : 0 ≤ c*x := mul_nonneg hc h
    rw [max_eq_left p, max_eq_left h]

/-!
The nonlinearity is discharged by sign lemmas before doing any algebra. In particular, the proof keeps the sign hypothesis on the scalar visible at both uses of multiplication. The second branch ends by reflexivity after rewriting.
-/

/-!
## 1.5 Capping the response

**Exercise.** A channel must reproduce the input between two thresholds $`l\le u` and saturate at the nearest threshold outside this interval. Show that a signed combination of two rectifiers implements this specification for every real input.

**Solution.** Place one hinge at each threshold. Start at $`l`, increase with the lower hinge, and subtract the upper hinge. We claim

$$`l+R(x-l)-R(x-u)=\min(u,\max(x,l)).`

Below $`l` both hinge arguments are nonpositive and the right side is $`l`. Above $`l` the first two terms give $`x`. If $`x\le u` no further subtraction occurs, and if $`u\le x` the subtraction leaves $`u`. These cases also cover coincident thresholds.
-/

theorem aCap (l u x : ℝ) (h : l ≤ u) :
    l + aRelu (x-l) - aRelu (x-u) =
      min u (max x l) := by
  rw [aCompare]
  unfold aRelu
  rcases le_total x l with hx | hx
  · rw [max_eq_right hx, min_eq_right h,
      max_eq_right (sub_nonpos.mpr (hx.trans h))]
    ring
  rw [max_eq_left hx]
  rcases le_total x u with hu | hu
  · rw [max_eq_right (sub_nonpos.mpr hu),
      min_eq_right hu]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hu),
      min_eq_left hu]
    ring

/-!
The formal solution calls the earlier comparison gate for its first two terms. The two minima in the final case split are settled by the upper-threshold comparison. Equal thresholds require no special code.
-/

/-!
# 2. A calculus of shallow splines

Consider a one-dimensional detector whose response changes slope when the signal crosses a threshold. How should we record a bank of such detectors, especially when two of them fire at the same threshold? We will keep the full list, since duplicate units still cost parameters. Each pair $`(t,c)` contributes $`cR(x-t)`, with knot $`t` and signed readout coefficient $`c`. The width is the list length. We allow an additional affine background $`b+mx` at the output. The comparison with approximation theory in [A comparison of deep networks with ReLU activation function and linear spline-type methods](https://arxiv.org/abs/1804.02253) motivates examining exactly which features this elementary architecture can place on a line.
-/

/-!
## 2.1 Combining banks of units

Use $`S(P,x)` for the sum of hinge contributions over a finite list $`P`, with the empty sum equal to zero. A useful operation in constructing a model is to leave one bank intact while connecting another bank in parallel.

**Theorem.** If $`P` and $`Q` are two lists and $`P\mathbin{+\!+}Q` denotes concatenation, then

$$`S(P\mathbin{+\!+}Q,x)=S(P,x)+S(Q,x).`

**Proof.** Induct on the first list. An empty first list contributes zero and leaves the second bank unchanged. For a nonempty first list, remove its leading pair, extracting the same hinge on both sides. Apply the inductive statement to the remaining concatenation and regroup the three resulting summands by associativity.
-/

def aBank : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | p :: P, x =>
    p.2 * aRelu (x-p.1) + aBank P x

theorem aAppend (P Q : List (ℝ × ℝ)) (x : ℝ) :
    aBank (P ++ Q) x =
      aBank P x + aBank Q x := by
  induction P with
  | nil => simp [aBank]
  | cons p P ih =>
    simp only [List.cons_append, aBank, ih]
    ring

/-!
The recursive definition folds a list from the first pair onward. Concatenation unfolds in precisely the same direction. Using the first list as the induction variable ensures that the induction hypothesis matches the exposed tail.
-/

/-!
## 2.2 Before the first switch

In fitting data from left to right we would like new units to leave earlier fitted values untouched. A condition involving only the knot locations can guarantee that behavior, independently of the signs and magnitudes of the readout weights.

**Theorem.** Fix a real input $`x`. If $`x\le t` for every pair $`(t,c)` in $`P`, then $`S(P,x)=0`.

**Proof.** The empty bank returns zero by definition. For a nonempty bank write its first pair as $`(t,c)`. The hypothesis gives $`x-t\le0`, so its contribution is $`c` times zero. Every pair of the tail still obeys the hypothesis. Induction therefore makes the remaining sum zero, proving the assertion also when several thresholds equal $`x`.
-/

theorem aBefore (P : List (ℝ × ℝ)) (x : ℝ)
    (h : ∀ p ∈ P, x ≤ p.1) :
    aBank P x = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq =>
      h q (List.mem_cons_of_mem p hq))
    rw [aBank, ht, aRelu,
      max_eq_right (sub_nonpos.mpr hp)]
    ring

/-!
The membership proof for the first pair extracts its threshold inequality. Membership in the tail implies membership in the original list, so the function supplied to the induction hypothesis simply transports that evidence.
-/

/-!
## 2.3 Beyond the final switch

The tail behavior of a shallow network matters when a test point lies outside the observed input range. Rather than differentiating at possible knots, compare values at two inputs already beyond every threshold. Write $`C(P)` for the sum of the readout coefficients.

**Theorem.** If every knot of $`P` is at most both $`x` and $`y`, then

$$`S(P,y)-S(P,x)=C(P)(y-x).`

**Proof.** For the empty list the difference and the coefficient sum vanish. For the leading pair $`(t,c)` both rectifiers act as identity maps. Its difference is $`c(y-t)-c(x-t)=c(y-x)`. The tail contributes its own coefficient sum times $`y-x` by induction. Add these two formulas and factor the common increment.
-/

def aMass : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: P => p.2 + aMass P

theorem aAfter (P : List (ℝ × ℝ)) (x y : ℝ)
    (h : ∀ p ∈ P, p.1 ≤ x ∧ p.1 ≤ y) :
    aBank P y - aBank P x = aMass P * (y-x) := by
  induction P with
  | nil => simp [aBank, aMass]
  | cons p P ih =>
    obtain ⟨hx, hy⟩ := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq =>
      h q (List.mem_cons_of_mem p hq))
    rw [aBank, aBank, aMass]
    unfold aRelu
    rw [max_eq_left (sub_nonneg.mpr hx),
      max_eq_left (sub_nonneg.mpr hy)]
    linarith

/-!
The proof does not order the two evaluation points. Instead it extracts both comparisons with the same knot. Linear arithmetic treats the expanded products as terms and uses the difference identity already established for the tail.
-/

/-!
## 2.4 A test for an empty gap

An interval can fail to contain a knot even if both endpoints are themselves knots. We need a test insensitive to those boundary cases. Use the midpoint value together with the two endpoint values.

**Theorem.** Suppose $`l\le r` and each knot $`t` satisfies $`t\le l` or $`r\le t`. For $`m=(l+r)/2`,

$$`S(P,l)+S(P,r)=2S(P,m).`

**Proof.** The empty bank satisfies the equation. Consider the leading knot. If $`t\le l`, all three rectifier arguments are nonnegative, so the three values contributed are those of $`c(x-t)` and satisfy the midpoint equation. If $`r\le t`, all three contributions vanish. In each case add the midpoint equation for the remaining bank, given by induction.
-/

theorem aMid (P : List (ℝ × ℝ)) (l r : ℝ)
    (lr : l ≤ r)
    (h : ∀ p ∈ P, p.1 ≤ l ∨ r ≤ p.1) :
    aBank P l + aBank P r =
      2*aBank P ((l+r)/2) := by
  induction P with
  | nil => simp [aBank]
  | cons p P ih =>
    have ht := ih (fun q hq =>
      h q (List.mem_cons_of_mem p hq))
    rw [aBank, aBank, aBank]
    unfold aRelu
    rcases h p (List.mem_cons_self ..) with a|a
    · rw [max_eq_left (show 0 ≤ l-p.1 by linarith),
        max_eq_left (show 0 ≤ r-p.1 by linarith),
        max_eq_left (show 0 ≤ (l+r)/2-p.1 by
          linarith)]
      linarith
    · rw [max_eq_right (show l-p.1 ≤ 0 by linarith),
        max_eq_right (show r-p.1 ≤ 0 by linarith),
        max_eq_right (show (l+r)/2-p.1 ≤ 0 by
          linarith)]
      linarith

/-!
Each of the three expansions exposes exactly the head unit at one input. The head comparison controls all three signs. The induction hypothesis remains in bank notation, avoiding any expansion of the tail inside the arithmetic solver.
-/

/-!
## 2.5 Turning a hinge around

**Exercise.** Some hidden units activate to the left of a knot. Given a slope parameter $`w\ge0`, a coefficient $`c` and a threshold $`t`, rewrite $`cR(w(t-x))` using one right-facing hinge and an affine correction. Make the formula meaningful also at $`w=0`.

**Solution.** First pull the nonnegative gain $`w` outside the rectifier. Use the signed signal identity with argument $`x-t` to write $`R(t-x)=R(x-t)-(x-t)`. Substitution gives

$$`cR(w(t-x))=cwR(x-t)+cw(t-x).`

The first term is a right-facing hinge with coefficient $`cw`. The second is the required affine correction. Direct multiplication by $`w` handles zero gain without choosing any reciprocal parameter.
-/

theorem aReverse (c w t x : ℝ) (hw : 0 ≤ w) :
    c*aRelu (w*(t-x)) =
      c*w*aRelu (x-t) + c*w*(t-x) := by
  have h := aWire (x-t)
  rw [neg_sub] at h
  have he : aRelu (t-x) =
      aRelu (x-t) - (x-t) := by
    linarith
  rw [aScale w (t-x) hw, he]
  ring

/-!
Here the subtraction identity for negated differences aligns the signed signal lemma with the opposing hinge. Solving for that hinge before multiplying by signed coefficients lets the final ring calculation avoid any ordering assumptions on the readout.
-/

/-!
# 3. Interpolating a finite sample

Can a shallow network fit arbitrary labels using a deterministic construction? The distinction between fitting and prediction is central to [Understanding deep learning requires rethinking generalization](https://arxiv.org/abs/1611.03530). Our version takes distinct scalar inputs, already sorted, and gives a sequential fitting rule. At each step we evaluate the function built so far at the next input. We then use a hinge at the previous input to repair the residual. This chapter accounts for every gate introduced and every label fitted. It leaves the behavior between observations open for investigation. For a wider range of memorization problems, see [Small ReLU networks are powerful memorizers](https://arxiv.org/abs/1810.07770).
-/

/-!
## 3.1 Protecting the previous samples

Let $`f` be the current predictor, $`t` the last fitted input, and $`(u,v)` the next observation. Introduce a one-step update $`P` by

$$`P(x)=f(x)+\frac{v-f(u)}{u-t}R(x-t).`

When $`u=t` we define the coefficient of the hinge to be zero.

**Theorem.** For every $`x\le t`, the prediction after the update equals $`f(x)`.

**Proof.** The argument $`x-t` of the added hinge is nonpositive, so its activation is zero. Its coefficient is a fixed scalar once $`f,t,u,v` are given. Multiplication by zero kills that contribution regardless of its magnitude or sign. The remaining summand is exactly $`f(x)`. In using this update for fitting we will take $`u>t`. The preservation argument itself only needs the comparison involving the evaluation point.
-/

def aPatch (f : ℝ → ℝ) (t u v x : ℝ) : ℝ :=
  f x + (v-f u)/(u-t) * aRelu (x-t)

theorem aProtected (f : ℝ → ℝ) (t u v x : ℝ)
    (hx : x ≤ t) :
    aPatch f t u v x = f x := by
  have hs : x-t ≤ 0 := sub_nonpos.mpr hx
  have hr : aRelu (x-t) = 0 :=
    max_eq_right hs
  rw [aPatch, hr, mul_zero, add_zero]

/-!
Lean uses total division for real numbers, so the preservation lemma can quantify over every proposed next site. The subsequent fitting lemma explicitly requires a strictly later site, avoiding any dependence on division by zero in the construction.
-/

/-!
## 3.2 Repairing one residual

The coefficient of the new hinge should account for both the residual and the spacing of the observations. This is why the construction uses the current prediction at $`u` before assigning the next weight.

**Theorem.** If $`t<u`, then the one-step update satisfies $`P(u)=v` for every prescribed real target $`v`.

**Proof.** At $`u` the hinge sees the strictly positive argument $`u-t` and returns that argument unchanged. The added term becomes the residual $`v-f(u)` divided by $`u-t` and multiplied by precisely the same nonzero number. Cancellation leaves the residual. Adding it to the old prediction $`f(u)` gives the target $`v`. No restriction on the regularity of the old predictor was used.
-/

theorem aRepaired (f : ℝ → ℝ) (t u v : ℝ)
    (hu : t < u) :
    aPatch f t u v u = v := by
  have h : 0 < u-t := sub_pos.mpr hu
  have hr : aRelu (u-t) = u-t :=
    max_eq_left h.le
  rw [aPatch, hr]
  have hd : u-t ≠ 0 := ne_of_gt h
  rw [div_mul_cancel₀ _ hd]
  ring

/-!
The strict order has two uses. Its weak form selects the active branch, while the nonzero difference permits cancellation in the field. Keeping the two consequences separate avoids accidentally applying the argument to repeated sites.
-/

/-!
## 3.3 Preserving an entire prefix

For a list of observations $`D`, say that $`D` is ordered after $`t` if the first site exceeds $`t` and the tail is ordered after that first site. The empty list qualifies. Let $`F(f,t,D)` repeatedly apply the patch, advancing the threshold to each newly fitted site.

**Theorem.** If $`D` is ordered after $`t` and $`x\le t`, then $`F(f,t,D)(x)=f(x)`.

**Proof.** With no observations the statement is immediate. Otherwise write the first site as $`u`. We have $`x\le t<u`, so the tail's updates preserve the patched value at $`x` by induction with threshold $`u`. The first patch preserved $`f(x)` by the one-step protection result. Combining the two equalities proves the assertion.
-/

def aOrdered (t : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | p :: D => t < p.1 ∧ aOrdered p.1 D

def aTrain (f : ℝ → ℝ) (t : ℝ) :
    List (ℝ × ℝ) → ℝ → ℝ
  | [] => f
  | p :: D =>
    aTrain (aPatch f t p.1 p.2) p.1 D

theorem aPrefix (f : ℝ → ℝ) (t x : ℝ)
    (D : List (ℝ × ℝ)) (ord : aOrdered t D)
    (h : x ≤ t) : aTrain f t D x = f x := by
  induction D generalizing f t with
  | nil => rfl
  | cons p D ih =>
    rw [aOrdered] at ord
    rw [aTrain, ih _ p.1 ord.2 (h.trans ord.1.le)]
    exact aProtected f t p.1 p.2 x h

/-!
The induction must allow both the threshold and the predictor to change. The evaluation point stays fixed. The recursive order predicate supplies the comparison needed to move this same point into the protected region of the tail.
-/

/-!
## 3.4 Fitting every label

We can now state exact interpolation without selecting a particular number of training examples. The initial predictor may even encode another task on the protected part of the line. The conclusion concerns the output after the entire list has been processed.

**Theorem.** Let $`D` be ordered after $`t`. For every $`(x,y)` in $`D`,

$$`F(f,t,D)(x)=y.`

**Proof.** Use induction on $`D`. There is no member in the empty case. For a leading pair $`(u,v)` the first update gives value $`v` at $`u`. The prefix result for the remaining observations, with threshold and evaluation point both $`u`, preserves that value. Every observation in the tail is fitted by the induction hypothesis starting with the updated function and threshold $`u`.
-/

theorem aInterpolate (f : ℝ → ℝ) (t : ℝ)
    (D : List (ℝ × ℝ)) (ord : aOrdered t D)
    (p : ℝ × ℝ) (hp : p ∈ D) :
    aTrain f t D p.1 = p.2 := by
  induction D generalizing f t with
  | nil => simp at hp
  | cons q D ih =>
    rw [aOrdered] at ord
    rw [aTrain]
    rcases List.mem_cons.mp hp with h | h
    · subst p
      rw [aPrefix _ q.1 q.1 D ord.2 le_rfl]
      exact aRepaired f t q.1 q.2 ord.1
    · exact ih _ q.1 ord.2 h

/-!
The observation being queried is fixed during induction. Its membership proof splits into equality with the head and membership in the tail. The first case invokes preservation at the moving boundary, including the boundary itself.
-/

/-!
## 3.5 Auditing the width

**Exercise.** The update evaluates a previous predictor while choosing the new weight. Could repeated evaluation require a growing tree of nested subnetworks at prediction time? Prove an exact representation of the final function by the original predictor plus a single bank of length $`|D|`.

**Solution.** For the empty training list take an empty bank. For a first pair $`(u,v)` let $`c=(v-f(u))/(u-t)`, evaluated once during construction. Apply induction to the tail starting from the patched predictor, obtaining a list $`P`. Prepend $`(t,c)` to $`P`. Its length is one plus the tail length. Expanding the patch and regrouping gives the original predictor plus the enlarged bank at every input. This proves the representation, counting even zero coefficients.
-/

theorem aWidth (f : ℝ → ℝ) (t : ℝ)
    (D : List (ℝ × ℝ)) :
    ∃ P : List (ℝ × ℝ), P.length = D.length ∧
      ∀ x, aTrain f t D x = f x + aBank P x := by
  induction D generalizing f t with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro x
    simp [aTrain, aBank]
  | cons p D ih =>
    obtain ⟨P, hP, h⟩ :=
      ih (aPatch f t p.1 p.2) p.1
    refine ⟨(t, (p.2-f p.1)/(p.1-t)) :: P, ?_, ?_⟩
    · simp [hP]
    · intro x
      rw [aTrain, h x, aPatch, aBank]
      exact add_assoc _ _ _

/-!
The existential list precedes the universal evaluation point in the conclusion. This order requires one set of weights that works for all inputs. The inductive construction identifies those weights before introducing the variable for prediction.
-/

/-!
# 4. What one hidden layer must spend

Interpolation at isolated observations leaves a more demanding question. How much width is compulsory if a predictor must track an entire oscillatory curve? Telgarsky's [Benefits of depth in neural networks](https://arxiv.org/abs/1602.04485) develops a crossing argument for depth separation. We will use a related counting idea with a different error criterion, uniform error strictly below one half on a line segment. The resource to be counted is a threshold strictly inside an interval. This qualification lets adjacent intervals share endpoints freely. Our competing predictors consist of a finite hinge bank with an arbitrary affine background. We count all bank entries, without assuming that a representation has already been simplified.
-/

/-!
## 4.1 Counting interior thresholds

Write $`N(P,l,r)` for the number of pairs $`(t,c)` in $`P` with $`l<t<r`, counted with multiplicity. Only the knot coordinate participates in this count. It is useful to have an upper bound even when a list has repeated pairs or coefficients that vanish.

**Theorem.** For all real endpoints and every finite bank,

$$`N(P,l,r)\le |P|.`

**Proof.** In the empty case both quantities are zero. Prepending a pair increases the length by one. If the new threshold satisfies both strict inequalities, the count increases by one as well. If the test fails, the count stays unchanged. Either possibility preserves the inequality for the tail supplied by induction.
-/

def aCount (l r : ℝ) : List (ℝ × ℝ) → ℕ
  | [] => 0
  | p :: P => aCount l r P +
      if l < p.1 ∧ p.1 < r then 1 else 0

theorem aBudget (l r : ℝ) (P : List (ℝ × ℝ)) :
    aCount l r P ≤ P.length := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    rw [aCount, List.length_cons]
    split <;> omega

/-!
The split concerns the real comparison inside the contribution of one pair. After the split the prover for natural number arithmetic sees only the count for the previous list, its length and either zero or one.
-/

/-!
## 4.2 Disjoint charges at a cut

A lower bound obtained on a long interval will need to add the costs on its two halves. Missing a threshold at the shared endpoint is harmless. Charging that same threshold twice could invalidate the bound.

**Theorem.** If $`l\le m\le r`, then

$$`N(P,l,m)+N(P,m,r)\le N(P,l,r).`

**Proof.** Induct on the list, starting from equality for the empty bank. A new knot in the open left interval is below $`m`, so it cannot be in the open right interval. It lies inside the parent interval. A knot in the right interval likewise belongs to the parent. With neither test satisfied, only the parent count can increase. Add these comparisons to the induction hypothesis.
-/

theorem aSplit (P : List (ℝ × ℝ)) (l m r : ℝ)
    (lm : l ≤ m) (mr : m ≤ r) :
    aCount l m P + aCount m r P ≤ aCount l r P := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    rw [aCount, aCount, aCount]
    by_cases h : l < p.1 ∧ p.1 < m
    · have g : ¬ (m < p.1 ∧ p.1 < r) :=
        fun u => (not_lt.mpr h.2.le) u.1
      have q := And.intro h.1 (h.2.trans_le mr)
      rw [ite_eq_left h, ite_eq_right g, ite_eq_left q]
      omega
    rw [ite_eq_right h]
    by_cases g : m < p.1 ∧ p.1 < r
    · have q := And.intro (lm.trans_lt g.1) g.2
      rw [ite_eq_left g, ite_eq_left q]
      omega
    rw [ite_eq_right g]
    split <;> omega

/-!
The proof separates real-order implications from arithmetic on the count. In the left case transitivity includes the left interval in the parent and strict inequality excludes simultaneous membership on the right. The final split allows either parent contribution.
-/

/-!
## 4.3 Certifying an empty region

To use the midpoint test we must convert a numerical condition on a list into a statement about each member. The conversion will let our lower bound refer only to the integer count, without choosing indices for individual knots.

**Theorem.** If $`N(P,l,r)=0`, then every pair $`(t,c)` in $`P` satisfies $`t\le l` or $`r\le t`.

**Proof.** The assertion is vacuous for the empty list. A leading knot strictly inside would increase a nonnegative count by one and contradict zero. Thus it fails at least one strict comparison, giving the desired alternative. Its contribution is zero, so the tail has zero count as well. The induction hypothesis applies to every pair in that tail.
-/

theorem aClear (P : List (ℝ × ℝ)) (l r : ℝ)
    (h : aCount l r P = 0) :
    ∀ p ∈ P, p.1 ≤ l ∨ r ≤ p.1 := by
  induction P with
  | nil => simp
  | cons q P ih =>
    rw [aCount] at h
    by_cases g : l < q.1 ∧ q.1 < r
    · rw [ite_eq_left g] at h
      omega
    rw [ite_eq_right g, Nat.add_zero] at h
    intro p hp
    rcases List.mem_cons.mp hp with a | a
    · subst p
      rcases le_or_gt q.1 l with b | b
      · exact Or.inl b
      · exact Or.inr (le_of_not_gt (fun c =>
          g ⟨b, c⟩))
    · exact ih h p a

/-!
The head test is decidable in Lean's order on the reals. In the negative branch the proof separates a failed lower comparison from the remaining possibility by a further order comparison, with no appeal to a sorted list.
-/

/-!
## 4.4 One excursion consumes a knot

Let $`A(x)=b+mx+S(P,x)` include the affine background. On an interval $`[l,r]`, set $`u=(l+r)/2`. Suppose a classifier using threshold $`1/2` labels both endpoints low and the midpoint high.

**Theorem.** For $`l\le r`, if $`A(l)<1/2`, $`A(r)<1/2` and $`A(u)>1/2`, then $`1\le N(P,l,r)`.

**Proof.** Suppose the count were zero. The empty-region certificate puts every knot on or outside the endpoints. The bank then satisfies the midpoint equation. Adding the affine background preserves that equation because $`l+r=2u`. The two endpoint values sum to less than one, while twice the midpoint value exceeds one. This contradicts the equation and forces a positive count.
-/

def aModel (P : List (ℝ × ℝ)) (b m x : ℝ) :=
  b + m*x + aBank P x

theorem aCharge (P : List (ℝ × ℝ)) (b m l r : ℝ)
    (lr : l ≤ r)
    (hl : aModel P b m l < 1/2)
    (hr : aModel P b m r < 1/2)
    (hu : 1/2 < aModel P b m ((l+r)/2)) :
    1 ≤ aCount l r P := by
  by_contra h
  have hz : aCount l r P = 0 := by omega
  have hm := aMid P l r lr (aClear P l r hz)
  unfold aModel at hl hr hu
  linarith

/-!
Only the contradiction on the count uses arithmetic on natural numbers. The rest of the proof combines the real inequalities with the midpoint equality. The affine coefficients remain arbitrary throughout, so the comparison includes free linear skip connections.
-/

/-!
## 4.5 The accuracy needed to force a switch

**Exercise.** Let $`f` vanish at $`l,r` and satisfy $`f((l+r)/2)=1` with $`l\le r`. Suppose $`|A(x)-f(x)|<1/2` for every $`x` in the interval. Deduce a lower bound on the number of interior knots of the model.

**Solution.** The midpoint lies in the interval by the ordering of the endpoints. Apply the approximation hypothesis separately there and at the endpoints. At both endpoints the upper side of the absolute error inequality gives $`A<1/2`. At the midpoint the lower side gives $`A>1/2` since the target is one. The excursion result now forces at least one interior knot. The strict error bound is used on both sides of the comparison.
-/

theorem aPeakCost (P : List (ℝ × ℝ))
    (b m l r : ℝ) (f : ℝ → ℝ) (lr : l ≤ r)
    (hl : f l = 0) (hr : f r = 0)
    (hu : f ((l+r)/2) = 1)
    (h : ∀ x, l ≤ x → x ≤ r →
      |aModel P b m x - f x| < 1/2) :
    1 ≤ aCount l r P := by
  have L := (abs_lt.mp (h l le_rfl lr)).2
  have R := (abs_lt.mp (h r lr le_rfl)).2
  have U := (abs_lt.mp
    (h ((l+r)/2) (by linarith) (by linarith))).1
  apply aCharge P b m l r lr
  · linarith
  · linarith
  · linarith

/-!
The absolute value comparison yields two inequalities. The projection selecting the second one is used at each endpoint, while the first one is used at the midpoint. This mirrors the opposite directions in which error can hide the excursion.
-/

/-!
# 5. A network that folds a line

A shallow model can buy another knot by adding a channel. A deep model can feed an earlier bend into the next layer, so a single threshold there may affect widely separated parts of the original input axis. The folding perspective appears in [On the Number of Linear Regions of Deep Neural Networks](https://arxiv.org/abs/1402.1869). We examine a scalar fold closely related to the triangle map in Telgarsky's construction. The domain of interest is the unit interval. Its image must stay in that interval if the same formulas are to be used at arbitrary depth. Outside the interval we simply keep the values prescribed by the circuit.
-/

/-!
## 5.1 The rising branch

Use two channels with thresholds zero and one half. Their output weights are two and minus four. Denote the resulting scalar function by

$$`T(x)=2R(x)-4R(x-1/2).`

**Theorem.** For $`0\le x\le1/2` the output is $`T(x)=2x`.

**Proof.** In this range the first rectifier receives a nonnegative input, so its contribution after rescaling is $`2x`. The second receives an input at most zero. It therefore contributes zero even with the negative outgoing weight. Subtracting that contribution gives the stated formula. The upper inequality is weak, so this branch also determines the value at the switching point. The lower inequality permits the first channel to sit exactly at its threshold.
-/

def aTent (x : ℝ) : ℝ :=
  2*aRelu x - 4*aRelu (x-1/2)

theorem aRising (x : ℝ)
    (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    aTent x = 2*x := by
  have h : x-1/2 ≤ 0 := sub_nonpos.mpr hi
  unfold aTent aRelu
  rw [max_eq_left lo, max_eq_right h]
  ring

/-!
The definition keeps the two gates visible. It does not select an interval by a separate conditional. The formal branch argument derives each gate's activation status from an endpoint inequality before simplifying the affine readout.
-/

/-!
## 5.2 The falling branch

The second weight is chosen to reverse the slope at the switch. To see its precise effect we must keep the bias inside the second channel when multiplying by the output coefficient.

**Theorem.** Whenever $`x\ge1/2`, the two-channel output satisfies

$$`T(x)=2(1-x).`

**Proof.** The first input is nonnegative because $`x\ge1/2>0`. The second input $`x-1/2` is also nonnegative. Thus the readout is $`2x-4(x-1/2)`. Distributing the factor four and collecting terms yields $`2-2x`, the stated formula. Nothing in these sign checks requires $`x\le1`. This matters when deciding which hypotheses to place on subsequent uses of the descending branch.
-/

theorem aFalling (x : ℝ) (hi : 1/2 ≤ x) :
    aTent x = 2*(1-x) := by
  have h₁ : 0 ≤ x := by
    linarith
  have h₂ : 0 ≤ x-1/2 := by
    exact sub_nonneg.mpr hi
  unfold aTent aRelu
  rw [max_eq_left h₁]
  rw [max_eq_left h₂]
  ring

/-!
The input bound alone yields both signs, but by different arguments. One is a transitive order comparison with zero, while the other is the subtraction form of the hypothesis. The final polynomial identity uses no inequalities.
-/

/-!
## 5.3 Keeping the state admissible

A circuit designer may wish to connect copies of this fold without additional normalization between layers. We need a guarantee that neither branch sends the signal outside the region on which the next fold is intended to operate.

**Theorem.** If $`0\le x\le1`, then $`0\le T(x)\le1`.

**Proof.** Compare $`x` with $`1/2`. In the lower half the rising formula applies. Multiplying the bounds $`0\le x\le1/2` by two puts its value between zero and one. In the upper half the falling formula applies, and $`1/2\le x\le1` puts $`1-x` between zero and $`1/2`. Doubling again gives the required interval. At the shared endpoint either proof applies.
-/

theorem aTentRange (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ aTent x ∧ aTent x ≤ 1 := by
  obtain ⟨lo, hi⟩ := h
  rcases le_total x (1/2) with a | a
  · rw [aRising x lo a]
    constructor <;> linarith
  · rw [aFalling x a]
    constructor <;> linarith

/-!
The hypothesis and conclusion use the same conjunction of interval comparisons, so the output evidence can feed directly into another application. The branch lemmas rewrite both occurrences of the tent expression at once.
-/

/-!
## 5.4 Forgetting the orientation

An interval of the input line might be mapped onto the unit interval in either direction before another fold is applied. If the fold gives the same value to mirror positions, we can analyze both cases together.

**Theorem.** For $`0\le x\le1`,

$$`T(1-x)=T(x).`

**Proof.** When $`x\le1/2`, the point $`1-x` lies on the falling branch. Its value is $`2(1-(1-x))=2x`, agreeing with the rising branch at $`x`. When $`x\ge1/2`, the point $`1-x` is nonnegative and at most $`1/2`. Its rising value $`2(1-x)` agrees with the falling value at $`x`. This covers both orientations of a traversal of the unit interval.
-/

theorem aMirror (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    aTent (1-x) = aTent x := by
  obtain ⟨lo, hi⟩ := h
  rcases le_total x (1/2) with a | a
  · rw [aFalling (1-x) (by linarith),
      aRising x lo a]
    ring
  · have hl : 0 ≤ 1-x := by linarith
    have hu : 1-x ≤ 1/2 := by linarith
    rw [aRising (1-x) hl hu, aFalling x a]

/-!
In the second branch the rewritten expressions coincide literally. The first branch contains a double subtraction and needs a normalization step. Both use the orientation comparison to select branches for two different inputs.
-/

/-!
## 5.5 Stacking without clipping

**Exercise.** Define $`F_0(x)=x` and $`F_{k+1}(x)=F_k(T(x))`. Show that $`F_k` takes every input in the unit interval to another point of that interval, for every natural number $`k`.

**Solution.** Induct on the number of folds. With zero folds the output is the input, so both endpoint bounds are given. For the successor case, apply the one-fold range result to the original input. Now use induction on the shorter stack with $`T(x)` as its new input. The range guarantee just proved supplies precisely the premise needed at this changed input. Substituting the recursive definition gives the result for the full stack.
-/

def aFold : ℕ → ℝ → ℝ
  | 0, x => x
  | k+1, x => aFold k (aTent x)

theorem aFoldRange (k : ℕ) (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ aFold k x ∧ aFold k x ≤ 1 := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [aFold]
    exact ih (aTent x) (aTentRange x h)

/-!
The recursion places the newest fold at the input end. Generalizing the signal in the induction step permits evaluation of the shorter stack at the changed input. The evidence for its range travels alongside that input.
-/

/-!
# 6. Exponential width from repeated folds

We now compare a stack of folds with one bank of hinges. The target will be explicit at every depth, and the comparison will allow arbitrary real parameters in the bank. Inspired by the oscillations in [Benefits of depth in neural networks](https://arxiv.org/abs/1602.04485), we track a traversal of the unit interval rather than listing all turning points of the final function. Parameterize $`[l,r]` by $`p_{l,r}(t)=l+(r-l)t`. Call $`f` a traversal on this interval if at each parameter $`0\le t\le1` its value at $`p_{l,r}(t)` equals either $`t` or $`1-t`. The choice may even depend on the parameter. This slightly weaker condition makes the induction particularly flexible.
-/

/-!
## 6.1 Erasing a direction choice

A traversal enters the next fold with a possible reversal. The following identity removes all such choices from the output, which lets us work solely with the relative position of an input in its current interval.

**Theorem.** For a traversal $`f` on $`[l,r]` and $`0\le t\le1`,

$$`T(f(p_{l,r}(t)))=T(t).`

**Proof.** At this particular $`t`, the definition of traversal gives two possibilities. In the first the input to the outer fold is $`t` itself, giving equality immediately. In the second the input is $`1-t`. The mirror identity for a single fold equates its output with $`T(t)` because the parameter lies in the unit interval. Either case gives the claimed identity.
-/

def aPath (l r t : ℝ) := l + (r-l)*t

def aGlide (f : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ t : ℝ, (0 ≤ t ∧ t ≤ 1) →
    f (aPath l r t) = t ∨ f (aPath l r t) = 1-t

theorem aErase (f : ℝ → ℝ) (l r t : ℝ)
    (h : aGlide f l r) (u : 0 ≤ t ∧ t ≤ 1) :
    aTent (f (aPath l r t)) = aTent t := by
  rcases h t u with a | a
  · rw [a]
  · rw [a, aMirror t u]

/-!
The disjunction occurs inside the universal quantifier in the definition of traversal. The proof requests it only at the chosen parameter. This placement avoids a global choice between two possible orientations on the whole interval.
-/

/-!
## 6.2 Producing two traversals

Let $`u=(l+r)/2`. Each half interval comes with its own relative coordinate. We need to relate the relative coordinates on the halves to the one used in the parent interval.

**Theorem.** If $`f` is a traversal on $`[l,r]`, then $`T\circ f` is a traversal on each of $`[l,u]` and $`[u,r]`.

**Proof.** Substituting $`u` shows that the left parameter $`t` corresponds to $`t/2` in the parent. The orientation identity followed by the rising formula gives $`T(t/2)=t`. The right parameter $`t` corresponds to $`(1+t)/2`. The same orientation identity and the falling formula give $`2(1-(1+t)/2)=1-t`. Both formulas hold for the full unit parameter interval and give the required alternatives.
-/

theorem aHalves (f : ℝ → ℝ) (l r : ℝ)
    (h : aGlide f l r) :
    aGlide (fun x => aTent (f x)) l ((l+r)/2) ∧
    aGlide (fun x => aTent (f x)) ((l+r)/2) r := by
  constructor
  · intro t ht
    obtain ⟨lo, hi⟩ := ht
    left
    have hp : aPath l ((l+r)/2) t =
        aPath l r (t/2) := by unfold aPath; ring
    change aTent (f (aPath l ((l+r)/2) t)) = t
    rw [hp, aErase f l r (t/2) h (by
      constructor <;> linarith),
      aRising (t/2) (by linarith) (by linarith)]
    ring
  · intro t ht
    obtain ⟨lo, hi⟩ := ht
    right
    have hp : aPath ((l+r)/2) r t =
        aPath l r ((1+t)/2) := by unfold aPath; ring
    change aTent (f (aPath ((l+r)/2) r t)) = 1-t
    rw [hp, aErase f l r ((1+t)/2) h (by
      constructor <;> linarith),
      aFalling ((1+t)/2) (by linarith)]
    ring

/-!
The left branch proves the first alternative of the traversal predicate, and the right branch proves the second. Each coordinate conversion is a polynomial identity in the endpoints and parameter. The remaining bounds concern only the parameter.
-/

/-!
## 6.3 Charging the final fold

Suppose a preceding part of the network already traverses the unit interval. Adding a final fold should make an excursion detectable by the shallow model's count, regardless of how that earlier traversal was implemented.

**Theorem.** Let $`f` traverse $`[l,r]` with $`l\le r`. If $`|A(x)-T(f(x))|<1/2` on the interval, then $`N(P,l,r)\ge1`.

**Proof.** At parameters zero, one and one half, orientation erasure gives the three target values $`T(0)`, $`T(1)` and $`T(1/2)`. The rising and falling formulas evaluate these to zero, zero and one, respectively. The corresponding inputs are the two endpoints and their midpoint by the affine parameterization. The peak cost estimate from the shallow counting argument therefore applies.
-/

theorem aLastFold (P : List (ℝ × ℝ)) (b m l r : ℝ)
    (f : ℝ → ℝ) (lr : l ≤ r) (g : aGlide f l r)
    (h : ∀ x, l ≤ x → x ≤ r →
      |aModel P b m x - aTent (f x)| < 1/2) :
    1 ≤ aCount l r P := by
  apply aPeakCost P b m l r
    (fun x => aTent (f x)) lr _ _ _ h
  · have e := aErase f l r 0 g (by norm_num)
    rw [aRising 0 (by norm_num) (by norm_num)] at e
    simpa [aPath] using e
  · have e := aErase f l r 1 g (by norm_num)
    rw [aFalling 1 (by norm_num)] at e
    have a : aPath l r 1 = r := by
      unfold aPath; ring
    rw [a] at e
    simpa using e
  · have e := aErase f l r (1/2) g (by norm_num)
    rw [aRising (1/2) (by norm_num) le_rfl] at e
    have a : aPath l r (1/2) = (l+r)/2 := by
      unfold aPath; ring
    rw [a] at e
    linarith

/-!
The three evaluations appear as separate obligations of the earlier peak lemma. Their order follows the lemma's endpoint arguments and then its midpoint argument. The final calculation changes only the parameterization and numerical constants.
-/

/-!
## 6.4 Doubling the lower bound

Write $`F_k` for a stack of $`k` folds. A lower bound on the number of thresholds strictly inside a region is more useful for induction than a lower bound on the total bank length.

**Theorem.** Let $`f` traverse $`[l,r]`, $`l\le r`. If $`A` approximates $`F_{k+1}\circ f` with pointwise error strictly below $`1/2` throughout that interval, then

$$`N(P,l,r)\ge 2^k.`

**Proof.** At $`k=0` this is the final-fold estimate. At the successor step put the first fold into the traversal. The two halves now have traversals for the remaining stack. Restrict the error hypothesis to each half and apply induction. Each half costs at least $`2^k` knots. The split inequality adds their costs inside the parent, giving $`2^{k+1}`.
-/

theorem aFoldCost (P : List (ℝ × ℝ)) (b m : ℝ)
    (k : ℕ) (l r : ℝ) (f : ℝ → ℝ)
    (lr : l ≤ r) (g : aGlide f l r)
    (h : ∀ x, l ≤ x → x ≤ r →
      |aModel P b m x - aFold (k+1) (f x)| < 1/2) :
    2^k ≤ aCount l r P := by
  induction k generalizing l r f with
  | zero => exact aLastFold P b m l r f lr g h
  | succ k ih =>
    let u := (l+r)/2
    have a : l ≤ u := by unfold u; linarith
    have d : u ≤ r := by unfold u; linarith
    obtain ⟨gL, gR⟩ := aHalves f l r g
    have L := ih l u _ a gL
      (fun x hx hy => h x hx (hy.trans d))
    have R := ih u r _ d gR
      (fun x hx hy => h x (a.trans hx) hy)
    have S := aSplit P l u r a d
    rw [pow_succ]
    omega

/-!
The induction generalizes the endpoints and incoming function while keeping the entire competing bank fixed. The definition of the fold reduces the longer stack to the shorter one with a transformed input, so both restrictions use the original error evidence.
-/

/-!
## 6.5 A width lower bound on the unit interval

**Exercise.** Let a bank of width $`w` with any affine background satisfy $`|A(x)-F_{k+1}(x)|<1/2` for every $`0\le x\le1`. Show that its width obeys $`w\ge2^k`.

**Solution.** Take the incoming function to be the identity on $`[0,1]`. Its value at relative position $`t` is $`0+(1-0)t=t`, so it meets the traversal condition by the first alternative for every parameter. The preceding result therefore requires at least $`2^k` thresholds strictly inside the unit interval. This count is bounded above by the length of the full list of units, including any units outside that interval or those with zero coefficient. The two bounds give the desired inequality.
-/

theorem aSeparation (P : List (ℝ × ℝ))
    (b m : ℝ) (k : ℕ)
    (h : ∀ x, 0 ≤ x → x ≤ 1 →
      |aModel P b m x - aFold (k+1) x| < 1/2) :
    2^k ≤ P.length := by
  have g : aGlide (fun x => x) 0 1 := by
    intro t _
    left
    simp [aPath]
  have hc := aFoldCost P b m k 0 1
    (fun x => x) zero_le_one g h
  exact hc.trans (aBudget 0 1 P)

/-!
The conclusion quantifies over every list and both affine coefficients. The only approximation premise is the pointwise strict inequality, with no derivative or parameter bound on the competing predictor. The exponential is taken in natural numbers.
-/

/-!
# 7. Representations and their cost

A functional formula alone does not specify how many nonlinear channels an implementation uses. To compare the preceding lower bound with an upper bound we now give the target a concrete representation in the same vocabulary as the competitor. Each stage consists of a bank followed by its scalar linear readout. That scalar feeds the next bank. Count one rectifier for each listed pair, and count stages separately. Biases and linear readouts are free in this convention. Other choices of cost are possible, especially when common subexpressions may be shared. The distinction between width and depth in [On the Number of Linear Regions of Deep Neural Networks](https://arxiv.org/abs/1402.1869) is a useful backdrop for interpreting the comparison.
-/

/-!
## 7.1 Semantics of serial composition

For a list $`L` of banks, write $`E(L,x)` for its output at $`x`, processing the first bank first. An empty list of stages returns its input. Distinguish joining stages in series from the earlier operation of joining individual channels in parallel.

**Theorem.** Concatenating two stage lists $`L,M` implements

$$`E(L\mathbin{+\!+}M,x)=E(M,E(L,x)).`

**Proof.** Induct on $`L` for arbitrary input. For the empty list both sides are $`E(M,x)`. With leading bank $`P`, apply that bank first on both sides. The input to the remaining stack is now $`S(P,x)`. The induction hypothesis for the tail, evaluated at this changed input, gives the desired equality.
-/

abbrev aStage := List (ℝ × ℝ)

def aEval : List aStage → ℝ → ℝ
  | [], x => x
  | P :: L, x => aEval L (aBank P x)

theorem aSerial (L M : List aStage) (x : ℝ) :
    aEval (L ++ M) x = aEval M (aEval L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons P L ih =>
    rw [List.cons_append, aEval, aEval]
    exact ih (aBank P x)

/-!
The type abbreviation marks the distinction between a list of channels and a list of banks. The inductive call evaluates the remaining stages in the original order. Reversing the order would change the composition in the statement.
-/

/-!
## 7.2 Encoding a single fold

A channel in our representation is specified by its threshold first and its outgoing weight second. To make the cost accounting literal we need to encode both channels of the fold in one list rather than counting them from the appearance of its formula.

**Theorem.** The bank $`B=[(0,2),(1/2,-4)]` satisfies $`S(B,x)=T(x)` for every real $`x`.

**Proof.** Expanding the leading pair gives $`2R(x-0)` and leaves one pair. Expanding that pair adds $`(-4)R(x-1/2)` to the empty sum. The first argument is $`x`, and adding the negative multiple is subtraction of the positive multiple. This is exactly the defining expression for the fold. No branch restrictions were used.
-/

def aCell : aStage :=
  [(0, 2), (1/2, -4)]

theorem aCellEval (x : ℝ) :
    aBank aCell x = aTent x := by
  unfold aCell
  change 2*aRelu (x-0) +
    (-4*aRelu (x-1/2) + 0) = aTent x
  rw [sub_zero]
  unfold aTent
  ring

/-!
The change of goal unfolds the bank recursion and the two pair projections by definitional equality. Leaving the rectifier opaque during the last step makes the proof independent of how its internal maximum is simplified.
-/

/-!
## 7.3 Unrolling a repeated block

Write $`L_k` for the list with $`k` copies of $`B`. Each occurrence represents an evaluation of that stage, even when all occurrences share the same parameter values. Our goal is agreement on every input, including inputs outside the interval used for the approximation lower bound.

**Theorem.** For each natural number $`k` and every real $`x`,

$$`E(L_k,x)=F_k(x).`

**Proof.** At depth zero the two definitions return $`x`. At the next depth the leading bank acts on $`x`. The one-stage calculation identifies the intermediate scalar as $`T(x)`. By induction, the remaining list outputs $`F_k(T(x))`, which is precisely the recursive formula for $`F_{k+1}(x)`.
-/

def aTower : ℕ → List aStage
  | 0 => []
  | k+1 => aCell :: aTower k

theorem aTowerEval (k : ℕ) (x : ℝ) :
    aEval (aTower k) x = aFold k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [aTower, aEval, aCellEval, aFold]
    exact ih (aTent x)

/-!
The two recursions agree after applying the local realization theorem for the first stage. Generalization over the input makes the induction hypothesis available at the intermediate output, which is essential when reasoning about repeated blocks.
-/

/-!
## 7.4 Measuring the architecture

Let $`C(L)` be the total number of listed channels over all stages. This counts executions of rectifiers in a forward evaluation. The same two numerical parameters reused at another stage must still be charged at that stage.

**Theorem.** The repeated architecture $`L_k` has $`k` stages, $`2k` rectifiers in total and exactly two rectifiers in every stage.

**Proof.** For the empty stack the first two counts are zero and the condition on members is vacuous. At the successor step the new bank contributes one stage and two rectifiers. Add these increments to the previous counts. For the width condition, a member is either the newly inserted pair of channels or an old stage, whose width is two by induction.
-/

def aGates : List aStage → ℕ
  | [] => 0
  | P :: L => P.length + aGates L

theorem aTowerSize (k : ℕ) :
    (aTower k).length = k ∧
    aGates (aTower k) = 2*k ∧
    ∀ P ∈ aTower k, P.length = 2 := by
  induction k with
  | zero => simp [aTower, aGates]
  | succ k ih =>
    obtain ⟨d, c, w⟩ := ih
    rw [aTower, List.length_cons, d, aGates, c]
    refine ⟨rfl, ?_, ?_⟩
    · change 2 + 2*k = 2*(k+1)
      omega
    · intro P hp
      rcases List.mem_cons.mp hp with h | h
      · subst P
        rfl
      · exact w P h

/-!
The width clause is quantified over the actual list of stages. This keeps it separate from the total channel count. Definitional reduction supplies the length of the inserted block directly from its two list entries.
-/

/-!
## 7.5 When depth saves gates

**Exercise.** Suppose $`k\ge4`. Show that any one-bank predictor with affine background approximating the output of $`L_{k+1}` to pointwise error strictly below one half on the unit interval uses more rectifiers than $`L_{k+1}`.

**Solution.** By the realization formula, the target is $`F_{k+1}`. The separation theorem requires at least $`2^k` channels. The stack uses $`2(k+1)`. To compare these integers start at $`k=4`, where ten is below sixteen. At a successor step the exponential doubles and the stack count increases by two. Twice the previous stack count already dominates the new one for $`k\ge4`. Doubling the strict inequality therefore preserves it, proving the comparison.
-/

theorem aSaving (P : aStage) (b m : ℝ)
    (k : ℕ) (hk : 4 ≤ k)
    (h : ∀ x, 0 ≤ x → x ≤ 1 →
      |aModel P b m x - aEval (aTower (k+1)) x|
        < 1/2) :
    aGates (aTower (k+1)) < P.length := by
  have hpow : 2*(k+1) < 2^k := by
    clear h
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have low := aSeparation P b m k (by
    intro x lo hi
    rw [← aTowerEval]
    exact h x lo hi)
  rw [(aTowerSize (k+1)).2.1]
  exact lt_of_lt_of_le hpow low

/-!
The integer comparison is proved inside the main theorem, starting induction at four. The target equality is rewritten in reverse so the given error premise applies directly. Finally the exact architecture count and the shallow lower bound meet at the same exponent.
-/

/-!
# 8. Approximating a square

The same fold that makes a difficult target for a shallow network can also supply corrections to an easy target. We turn to the smooth function $`x^2` on the unit interval. The construction follows the approximation strategy developed by Yarotsky in [Error bounds for approximations with deep ReLU networks](https://arxiv.org/abs/1610.01145). We use recursive affine combinations of previously computed signals, allowing their use by later readouts. This convention permits shortcuts. It should be distinguished from the preceding scalar stack, where a stage saw only its immediate predecessor. Our goal is a pointwise remainder formula that explains the rate of uniform approximation and identifies a witness to sharpness at every depth.
-/

/-!
## 8.1 The defect of a chord

At depth zero use the straight line joining the two endpoint values of the square. To refine this approximation, first understand the error of that line. Write $`q(x)=x-x^2`.

**Theorem.** For $`0\le x\le1`, the chord defect satisfies

$$`0\le q(x)\le 1/4.`

**Proof.** For the lower bound factor the defect as $`x(1-x)`. Both factors are nonnegative on the stated interval, so their product is nonnegative. For the upper bound complete the square. The difference $`1/4-q(x)` equals $`(x-1/2)^2`, which is nonnegative for every real input. Combining the two inequalities controls the size and the sign of the initial approximation error.
-/

def aGap (x : ℝ) := x - x^2

theorem aGapBounds (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ aGap x ∧ aGap x ≤ 1/4 := by
  unfold aGap
  constructor
  · have e := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    linarith
  · have e := sq_nonneg (x-1/2)
    linarith

/-!
The two bounds use different positivity certificates. Linear arithmetic expands the products in the supplied inequalities and combines their coefficients. It does not have to discover the factorization of the defect or choose the center of the square.
-/

/-!
## 8.2 A refinement identity

We want to express the initial error in terms of the output of one fold and a smaller copy of the same error. This will turn a single approximation step into a recursive procedure.

**Theorem.** For every $`x` in the unit interval,

$$`4q(x)=T(x)+q(T(x)).`

**Proof.** The right side is $`2T(x)-T(x)^2`. For $`x\le1/2` the fold gives $`2x`, making this expression $`4x-4x^2`. For $`x\ge1/2` it gives $`2(1-x)`, yielding $`4(1-x)-4(1-x)^2`. Expanding the square in the latter expression again gives $`4x-4x^2`. Thus either affine branch produces the same polynomial, equal to four times the chord defect.
-/

theorem aRefine (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) :
    4*aGap x = aTent x + aGap (aTent x) := by
  unfold aGap
  rcases le_total x (1/2) with hx | hx
  · have e := aRising x h.1 hx
    rw [e]
    ring
  · have e := aFalling x hx
    rw [e]
    ring

/-!
The proof first exposes both copies of the quadratic defect. Rewriting the tent by the appropriate affine expression changes every occurrence, including the one inside a square. Both branches then reduce to polynomial normalization.
-/

/-!
## 8.3 An exact remainder at every depth

Start with $`Q_0(x)=x`. Compute $`t=T(x)` once and define $`Q_{k+1}(x)=x-(2t-Q_k(t))/4`. This circuit uses a fold, a recursive call and an affine readout with access to the earlier signals.

**Theorem.** On the unit interval,

$$`Q_k(x)-x^2=(1/4)^k q(F_k(x)).`

**Proof.** At zero depth the claimed difference is the chord defect. Subtract $`x^2` in the recursive formula. The refinement identity gives $`4(x-x^2)=2t-t^2`, so the new difference equals $`(Q_k(t)-t^2)/4`. The fold stays in the unit interval, permitting induction at $`t`. Multiply the resulting remainder by one quarter and use $`F_k(t)=F_{k+1}(x)` to finish.
-/

def aSq : ℕ → ℝ → ℝ
  | 0, x => x
  | k+1, x =>
    x - (2*aTent x - aSq k (aTent x))/4

theorem aRemainder (k : ℕ) (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    aSq k x - x^2 = (1/4:ℝ)^k * aGap (aFold k x) := by
  induction k generalizing x with
  | zero => simp [aSq, aGap, aFold]
  | succ k ih =>
    have g := aRefine x h
    unfold aGap at g
    rw [aSq, aFold, pow_succ (1/4:ℝ) k]
    have e := ih (aTent x) (aTentRange x h)
    linarith

/-!
The identity is organized so the induction hypothesis has the entire previous error on its left side. The refinement identity supplies the other polynomial relation needed after the power of one quarter has been expanded once.
-/

/-!
## 8.4 A one-sided uniform guarantee

The exact remainder makes it possible to bound the square approximation without taking derivatives at any of its internal switches. In particular the sign of the error is available for combining two approximations later.

**Theorem.** For every natural number $`k` and every $`x` in the unit interval,

$$`0\le Q_k(x)-x^2\le (1/4)^{k+1}.`

**Proof.** The stack range result puts $`F_k(x)` in the unit interval. There the defect lies between zero and one quarter. Multiply these bounds by the nonnegative factor $`(1/4)^k`. The lower endpoint stays zero and the upper becomes $`(1/4)^{k+1}`. The expression in between is precisely the difference between the recursive output and the square by the remainder theorem.
-/

theorem aSqError (k : ℕ) (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ aSq k x - x^2 ∧
    aSq k x - x^2 ≤ (1/4:ℝ)^(k+1) := by
  have u := aFoldRange k x h
  have e := aGapBounds (aFold k x) u
  have p : 0 ≤ (1/4:ℝ)^k :=
    pow_nonneg (by norm_num) k
  rw [aRemainder k x h, pow_succ]
  exact ⟨mul_nonneg p e.1,
    mul_le_mul_of_nonneg_left e.2 p⟩

/-!
The power is explicitly typed over the reals. Its nonnegativity certificate is used in both the product sign argument and the monotone multiplication argument. No supremum or limiting operation enters this uniform estimate.
-/

/-!
## 8.5 Finding the worst input

**Exercise.** For each depth $`k`, find an input in the unit interval attaining the upper error bound. Use the direction of the recursion to construct an input for the next depth from the previous witness.

**Solution.** Maintain the stronger property $`F_k(x)=1/2`. At depth zero choose $`x=1/2`. Given a witness $`x` in the unit interval, take $`x/2` for the next depth. This lies on the rising branch, so the first fold sends it to $`x`. The remaining $`k` folds therefore return one half. At any witness the defect after folding is $`q(1/2)=1/4`. The exact remainder now equals $`(1/4)^{k+1}`, as required.
-/

theorem aSharp (k : ℕ) :
    ∃ x : ℝ, (0 ≤ x ∧ x ≤ 1) ∧
      aSq k x - x^2 = (1/4:ℝ)^(k+1) := by
  have key : ∃ x : ℝ, (0 ≤ x ∧ x ≤ 1) ∧
      aFold k x = 1/2 := by
    induction k with
    | zero => exact ⟨1/2, by norm_num, rfl⟩
    | succ k ih =>
      obtain ⟨x, ⟨lo, hi⟩, e⟩ := ih
      refine ⟨x/2, by constructor <;> linarith, ?_⟩
      rw [aFold, aRising (x/2) (by linarith)
        (by linarith), show 2*(x/2) = x by ring]
      exact e
  obtain ⟨x, h, e⟩ := key
  refine ⟨x, h, ?_⟩
  rw [aRemainder k x h, e, pow_succ]
  unfold aGap
  ring

/-!
The inner induction constructs the witness using only the folds. The outer calculation invokes the square circuit once that witness is fixed. This separates the geometric task of reaching a value from the numerical evaluation of its defect.
-/

/-!
# 9. A multiplier built from two squares

Products let a model create interactions between two signals. A rectified network with affine readouts has no multiplication gate, so an arithmetic construction must explain the error introduced when two computed features interact. Yarotsky's [Error bounds for approximations with deep ReLU networks](https://arxiv.org/abs/1610.01145) develops multiplication through approximate squaring. Here we take signals between zero and one and use two calls to the square circuit at the same depth. Our analysis tracks their signed errors separately before subtracting them. We will also require exact vanishing on the axes. An inactive input can then be handled as a special structural case in a larger computation.
-/

/-!
## 9.1 Preparing two bounded coordinates

For inputs $`x,y` in the unit interval we will use the mean and half the absolute difference. The second coordinate can be produced by two opposite rectifiers on the difference of the signals.

**Theorem.** Define $`d=(R(x-y)+R(y-x))/2`. Then $`d=|x-y|/2` and $`0\le d\le1/2`.

**Proof.** If $`x\le y`, the first hinge vanishes and the second returns $`y-x`, the absolute difference. This difference is at most one because $`y\le1` and $`x\ge0`. If $`y\le x`, only the first hinge can contribute, returning $`x-y`. The same argument with the endpoint bounds exchanged again gives a difference between zero and one. Divide by two in each case.
-/

def aDiff (x y : ℝ) :=
  (aRelu (x-y) + aRelu (y-x))/2

theorem aDiffRange (x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    aDiff x y = |x-y|/2 ∧
    0 ≤ aDiff x y ∧ aDiff x y ≤ 1/2 := by
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  unfold aDiff aRelu
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨by ring, by linarith, by linarith⟩
  · rw [max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨by ring, by linarith, by linarith⟩

/-!
The first component of the conclusion connects the circuit to a convenient mathematical description. The next two components allow a call to the square approximation lemma. Each comparison branch returns all three witnesses together.
-/

/-!
## 9.2 Recovering the interaction

The mean $`s=(x+y)/2` mixes both inputs, as does the magnitude coordinate $`d` from the preceding construction. To isolate their interaction we want the contributions involving just one input squared to cancel.

**Theorem.** For inputs in the unit interval,

$$`s^2-d^2=xy.`

**Proof.** Replace $`d` by the established absolute difference divided by two. Its square equals $`(x-y)^2/4` because squaring removes the sign. The squared mean is $`(x+y)^2/4`. Expanding the first numerator produces $`x^2-2xy+y^2` and expanding the second produces $`x^2+2xy+y^2`. Subtract the former from the latter. The two pure square terms cancel and the remaining numerator is $`4xy`. Division by four gives the interaction.
-/

theorem aPolar (x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    ((x+y)/2)^2 - (aDiff x y)^2 = x*y := by
  have hd := (aDiffRange x y hx hy).1
  have hs : (aDiff x y)^2 = (x-y)^2/4 := by
    rw [hd, div_pow, sq_abs]
    ring
  rw [hs]
  ring

/-!
The proof first establishes a separate squared identity for the magnitude coordinate. Moving the power through division exposes the exact expression to which the absolute square lemma applies. Polynomial normalization then handles both cancellations.
-/

/-!
## 9.3 Subtracting one-sided errors

Define the multiplication circuit by $`M_k(x,y)=Q_k(s)-Q_k(d)`. A direct triangle inequality could charge the full maximum error for each square. Instead use the direction of both errors.

**Theorem.** If $`x,y` are in the unit interval, then

$$`|M_k(x,y)-xy|\le (1/4)^{k+1}.`

**Proof.** The mean belongs to the unit interval by averaging its endpoint bounds. The magnitude coordinate belongs to the same interval by its range result. At each coordinate the square error therefore lies between zero and $`\epsilon=(1/4)^{k+1}`. By the interaction identity the multiplication error is the first error minus the second. Its largest possible value is at most $`\epsilon`, and its smallest is at least $`-\epsilon`. This gives the claimed absolute bound.
-/

def aProduct (k : ℕ) (x y : ℝ) :=
  aSq k ((x+y)/2) - aSq k (aDiff x y)

theorem aProductError (k : ℕ) (x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |aProduct k x y - x*y| ≤ (1/4:ℝ)^(k+1) := by
  obtain ⟨d₁, d₂⟩ := (aDiffRange x y hx hy).2
  have hh := aPolar x y hx hy
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  obtain ⟨s₁, s₂⟩ := aSqError k ((x+y)/2)
    (by constructor <;> linarith)
  obtain ⟨e₁, e₂⟩ := aSqError k (aDiff x y)
    ⟨d₁, by linarith⟩
  unfold aProduct
  apply abs_le.mpr
  constructor <;> linarith

/-!
The two square error estimates retain separate lower and upper bounds. After expanding the multiplier, the proof supplies both sides of the absolute value comparison from these four inequalities and the exact polarization identity.
-/

/-!
## 9.4 Exact zero on the axes

A product used to switch a component off should ideally return exactly zero when the controlling signal vanishes. A uniform approximation theorem alone would leave room for a small residual at such inputs.

**Theorem.** For each $`x` in the unit interval and any depth,

$$`M_k(x,0)=M_k(0,x)=0.`

**Proof.** When the second input is zero, the mean becomes $`x/2` and the magnitude coordinate becomes $`|x|/2=x/2`. The two square circuits therefore receive identical inputs. Their outputs cancel exactly. When the first input is zero, the mean is again $`x/2` and the magnitude coordinate is $`|-x|/2=x/2`. The same cancellation gives zero independently of the actual square approximation error.
-/

theorem aProductZero (k : ℕ) (x : ℝ)
    (h : 0 ≤ x ∧ x ≤ 1) :
    aProduct k x 0 = 0 ∧ aProduct k 0 x = 0 := by
  have z : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 :=
    ⟨le_rfl, zero_le_one⟩
  have a := (aDiffRange x 0 h z).1
  have b := (aDiffRange 0 x z h).1
  rw [sub_zero, abs_of_nonneg h.1] at a
  rw [zero_sub, abs_neg, abs_of_nonneg h.1] at b
  unfold aProduct
  rw [add_zero, zero_add, a, b]
  exact ⟨sub_self _, sub_self _⟩

/-!
The two calls to the difference-coordinate result are made in opposite argument order. Both are normalized to the same expression before opening the multiplier. There is no need to unfold the square circuit or estimate its value.
-/

/-!
## 9.5 Changing the dynamic range

**Exercise.** For a positive bound $`B`, design a circuit approximating $`xy` on the square $`[0,B]^2`. Give an absolute error guarantee in terms of $`B` and the depth parameter, taking account of the scaling applied at the output.

**Solution.** Send $`x/B` and $`y/B` into the unit multiplier. These inputs belong to the unit interval since division by positive $`B` preserves order. Multiply the result by $`B^2`. The exact interaction of the normalized inputs, multiplied by the same factor, is $`xy` by cancellation. Thus the absolute error equals the original normalized error times the nonnegative number $`B^2`. Applying the unit bound gives a guarantee of $`B^2(1/4)^{k+1}`.
-/

theorem aRescale (k : ℕ) (x y B : ℝ)
    (h : 0 < B)
    (hx : 0 ≤ x ∧ x ≤ B) (hy : 0 ≤ y ∧ y ≤ B) :
    |B^2*aProduct k (x/B) (y/B) - x*y| ≤
      B^2*(1/4:ℝ)^(k+1) := by
  have u := aProductError k (x/B) (y/B)
    ⟨div_nonneg hx.1 h.le, (div_le_one h).mpr hx.2⟩
    ⟨div_nonneg hy.1 h.le, (div_le_one h).mpr hy.2⟩
  have e : B^2 * (x/B * (y/B)) = x*y := by
    field_simp
  have p := mul_le_mul_of_nonneg_left u (sq_nonneg B)
  rw [← abs_of_nonneg (sq_nonneg B), ← abs_mul] at p
  rw [abs_of_nonneg (sq_nonneg B), mul_sub, e] at p
  exact p

/-!
Positivity permits the division comparisons and supplies the nonzero denominator needed for cancellation. The proof moves the scale inside the absolute value to compare the output with the unscaled target in the same units.
-/

/-!
# 10. Composing approximate arithmetic

A long product of features tests a weakness of local error bounds. Each multiplier expects inputs in the unit interval. An intermediate output even slightly above one might invalidate the next application of the estimate. We will place a saturation circuit after every multiplication and prove an invariant that permits induction through an arbitrary finite list of signals. Approximate arithmetic is one route to the wider approximation questions in [Optimal approximation of continuous functions by very deep ReLU networks](https://arxiv.org/abs/1802.03620). We focus on the interaction of domain control and accumulated error for this particular product architecture, keeping the depth of each multiplier as a free parameter.
-/

/-!
## 10.1 Repairing an intermediate output

Let $`C(z)=0+R(z-0)-R(z-1)` be the two-hinge cap from the first chapter. A useful repair must keep the next signal admissible while controlling its distance to the exact quantity being represented.

**Theorem.** If $`0\le y\le1`, then for every real $`z` one has $`0\le C(z)\le1` and

$$`|C(z)-y|\le|z-y|.`

**Proof.** Use the minimum and maximum formula for the cap. Below zero the cap is zero, so the distance becomes $`y`, at most $`y-z`. Between zero and one the cap is the input and the distances coincide. Above one the cap is one and the distance becomes $`1-y`, at most $`z-y`. In all three cases the capped value belongs to the required interval.
-/

def aClip (z : ℝ) := 0+aRelu (z-0)-aRelu (z-1)

theorem aRepair (z y : ℝ) (h : 0 ≤ y ∧ y ≤ 1) :
    (0 ≤ aClip z ∧ aClip z ≤ 1) ∧
    |aClip z - y| ≤ |z-y| := by
  obtain ⟨a, b⟩ := h
  unfold aClip
  rw [aCap 0 1 z zero_le_one]
  rcases le_total z 0 with l | l
  · rw [max_eq_right l, min_eq_right zero_le_one,
      abs_of_nonpos (sub_nonpos.mpr a),
      abs_of_nonpos (sub_nonpos.mpr (l.trans a))]
    exact ⟨⟨le_rfl, zero_le_one⟩, by linarith⟩
  rw [max_eq_left l]
  rcases le_total z 1 with u | u
  · rw [min_eq_right u]
    exact ⟨⟨l, u⟩, le_rfl⟩
  rw [min_eq_left u, abs_of_nonneg (sub_nonneg.mpr b),
    abs_of_nonneg (sub_nonneg.mpr (b.trans u))]
  exact ⟨⟨zero_le_one, le_rfl⟩, by linarith⟩

/-!
The comparison target is the exact quantity expected downstream. Its interval evidence controls the sign inside each absolute value. The conclusion returns both admissibility and accuracy so subsequent arguments can request only the component they need.
-/

/-!
## 10.2 Propagation through one multiplication

A new signal $`x` is known exactly, but the accumulated product $`y` is represented by the approximate value $`v`. Assume that $`x,y,v` all lie in the unit interval. Put $`\epsilon_k=(1/4)^{k+1}`.

**Theorem.** The repaired update obeys

$$`|C(M_k(x,v))-xy|\le\epsilon_k+|v-y|.`

**Proof.** The target $`xy` belongs to the unit interval, so capping cannot enlarge the error. Insert the intermediate product $`xv` in the triangle inequality. The discrepancy from the computed multiplier to $`xv` costs at most $`\epsilon_k` by the unit multiplier theorem. The other discrepancy is $`|x(v-y)|=x|v-y|`. This is at most $`|v-y|` since the new signal lies between zero and one. Adding yields the estimate.
-/

theorem aStep (k : ℕ) (x v y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    |aClip (aProduct k x v) - x*y| ≤
      (1/4:ℝ)^(k+1) + |v-y| := by
  have u : 0 ≤ x*y ∧ x*y ≤ 1 := by
    refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
    have p := mul_le_mul_of_nonneg_left hy.2 hx.1
    linarith [hx.2]
  have e := (aRepair (aProduct k x v) (x*y) u).2
  refine e.trans ((abs_sub_le _ (x*v) _).trans ?_)
  apply add_le_add (aProductError k x v hx hv)
  rw [← mul_sub, abs_mul, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hx.2

/-!
The comparison first removes clipping using its distance guarantee. The middle product in the triangle inequality makes the local approximation lemma match literally. Only the remaining propagated discrepancy requires factoring the common signal.
-/

/-!
## 10.3 A range invariant for arbitrary lists

For a list $`D` of signals, write $`P(D)` for its exact product and $`V_k(D)` for its computed value. Start both at one on the empty list. For a leading signal $`x`, multiply the tail product by $`x` in the exact version and use the repaired update on the computed tail in the other.

**Theorem.** If every member of $`D` lies in the unit interval, then so do both $`P(D)` and $`V_k(D)`.

**Proof.** The empty values equal one. At a nonempty list, induction bounds the exact tail product. Multiplying this nonnegative quantity by the leading signal keeps it nonnegative and at most one. For the computed output use the range clause of the repair theorem, with the exact product as comparison point.
-/

def aExact : List ℝ → ℝ
  | [] => 1
  | x :: D => x*aExact D

def aApprox (k : ℕ) : List ℝ → ℝ
  | [] => 1
  | x :: D => aClip (aProduct k x (aApprox k D))

theorem aInvariant (k : ℕ) (D : List ℝ)
    (h : ∀ x ∈ D, 0 ≤ x ∧ x ≤ 1) :
    (0 ≤ aExact D ∧ aExact D ≤ 1) ∧
    (0 ≤ aApprox k D ∧ aApprox k D ≤ 1) := by
  induction D with
  | nil => simp [aExact, aApprox]
  | cons x D ih =>
    have u := h x (List.mem_cons_self ..)
    have v := (ih (fun y hy =>
      h y (List.mem_cons_of_mem x hy))).1
    have b : 0 ≤ x*aExact D ∧ x*aExact D ≤ 1 :=
      ⟨mul_nonneg u.1 v.1,
       (mul_le_of_le_one_right u.1 v.2).trans u.2⟩
    rw [aExact, aApprox]
    exact ⟨b, (aRepair _ _ b).1⟩

/-!
The range argument uses the tail information for the exact product and the cap for the computed product. The approximation estimate is absent from this proof. Its prerequisites will be provided by the invariant just established.
-/

/-!
## 10.4 A uniform error for any arity

We now have all the hypotheses needed to apply the one-step error estimate throughout a product. The bound depends on the number of signals and the number of folds used inside each square approximation.

**Theorem.** For every finite list $`D` of signals in the unit interval,

$$`|V_k(D)-P(D)|\le |D|(1/4)^{k+1}.`

**Proof.** The empty list has zero error because both outputs are one. For a leading signal and remaining tail, apply the invariant to the tail. Both its exact and computed outputs are admissible, as is the leading signal. The repaired update thus incurs at most one additional $`\epsilon_k` beyond the tail error. By induction that tail error is bounded by the tail length times $`\epsilon_k`. Adding one local error gives the asserted length factor.
-/

theorem aMany (k : ℕ) (D : List ℝ)
    (h : ∀ x ∈ D, 0 ≤ x ∧ x ≤ 1) :
    |aApprox k D - aExact D| ≤
      (D.length : ℝ)*(1/4:ℝ)^(k+1) := by
  induction D with
  | nil => simp [aApprox, aExact]
  | cons x D ih =>
    have hx := h x (List.mem_cons_self ..)
    have hd : ∀ y ∈ D, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    obtain ⟨a, b⟩ := aInvariant k D hd
    have step := aStep k x _ _ hx b a
    rw [aApprox, aExact, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    linarith [ih hd]

/-!
List length lives in the natural numbers, while approximation error is a real number. The two coercion rewrites express the successor length in the same domain as the one-step inequality before the final comparison.
-/

/-!
## 10.5 Suppressing a whole product

**Exercise.** Prove that a zero anywhere in a list of admissible signals forces the computed product to equal zero exactly, independently of depth or the position of that zero.

**Solution.** Use induction on the list. The empty case is impossible. If the first signal vanishes, the computed tail lies in the unit interval by the invariant. The multiplier vanishes on this axis. If instead a zero occurs in the tail, induction makes the computed tail zero. The leading signal is admissible, so the other axis identity gives a zero multiplier output. In either case the remaining cap sends zero to zero, by its minimum and maximum representation. This proves the exact claim without accumulating an error tolerance.
-/

theorem aSilent (k : ℕ) (D : List ℝ)
    (h : ∀ x ∈ D, 0 ≤ x ∧ x ≤ 1)
    (z : 0 ∈ D) : aApprox k D = 0 := by
  have clip : aClip 0 = 0 := by
    unfold aClip
    rw [aCap 0 1 0 zero_le_one, max_self,
      min_eq_right zero_le_one]
  induction D with
  | nil => simp at z
  | cons x D ih =>
    have hx := h x (List.mem_cons_self ..)
    have hd : ∀ y ∈ D, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [aApprox]
    rcases List.mem_cons.mp z with e | e
    · subst x
      have u := (aInvariant k D hd).2
      rw [(aProductZero k _ u).2, clip]
    · rw [ih hd e, (aProductZero k x hx).1, clip]

/-!
Membership locates the zero either at the head or inside the tail. The two cases need opposite components of the axis theorem. Both then close using a single proof of the cap's value at zero.
-/

/-!
# 11. Backpropagation as a pairing

When a loss has one scalar output and a million inputs, which quantities should the training code carry backward? Begin with the simpler task of evaluating an output sensitivity on a specified perturbation. The pairing of those two vectors will be our invariant as the site of evaluation moves through a network.

Baydin and colleagues explore a different choice of information in [Gradients without Backpropagation](https://arxiv.org/abs/2202.08587). For our comparison of forward and reverse computation we work with exact finite sums. We make no distributional assumption on the weights. Each layer acts on perturbations through a supplied matrix. Later we will produce such matrices from explicit expansions and allow parameter changes to enter at every layer.
-/

/-!
## 11.1 The transpose arrives

**Theorem.** For a real rectangular layer $`A`, input increment $`x` and output sensitivity $`y`, the scalar response satisfies

$$`\langle Ax,y\rangle=\langle x,A^\top y\rangle.`

We use the ordinary unweighted Euclidean pairing. In particular, a loss that averages over examples should already carry its normalization in the sensitivity.

**Proof.** Expand each output component as a sum over input coordinates. Distribute its product with the matching sensitivity. Exchange the two finite sums. For each fixed input coordinate $`j`, factor out $`x_j`. The remaining sum runs over outputs with coefficients $`A_{ij}`, precisely the $`j`th component of the reverse signal. There is no inverse matrix in this argument. It applies even to a layer that discards most of its inputs.
-/

def bDot {n : ℕ} (x y : Fin n → ℝ) :=
  ∑ j, x j * y j

def bMv {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin m) :=
  ∑ j, A i j * x j

theorem bAdj {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bDot (bMv A x) y =
      bDot x (bMv (fun j i => A i j) y) := by
  unfold bDot bMv
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The order of arguments in the function representing the transpose specifies which index is summed out. The two applications of sum congruence reduce equality to the contribution of one edge with both indices fixed.
-/

/-!
## 11.2 Pulling through a coordinate gate

**Theorem.** Suppose the perturbation reaching output $`i` is multiplied by a prescribed gain $`g_i` after the linear map. The reverse computation multiplies the sensitivity by $`g_i` before applying the transposed layer. The gains may depend on a previously evaluated input but are held fixed in this statement.

**Proof.** Each contribution to the final pairing has the form $`(g_i(Ax)_i)y_i`. Move the gain from the forward factor to the backward factor by associativity and commutativity of real multiplication. Summing over outputs gives the pairing of $`Ax` with the vector $`i\mapsto g_i y_i`. The previous theorem moves the linear layer to the other side. This order matters because the gain vector has one coordinate per output.
-/

theorem bGate {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (g y : Fin m → ℝ) :
    bDot (fun i => g i * bMv A x i) y =
      bDot x (bMv (fun j i => A i j)
        (fun i => g i * y i)) := by
  rw [← bAdj]
  unfold bDot
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The first rewrite matches the entire backward pairing with the right side of the adjoint identity. This leaves a pointwise algebraic check. No rule for choosing gains at a nondifferentiable activation is assumed here.
-/

/-!
## 11.3 The weight signal

**Theorem.** Hold the incoming activation $`x` fixed and change the layer weights by the array $`D`. The response of the output to this change, paired with $`y`, is the entrywise pairing of $`D` with the outer product $`yx^\top`.

$$`\langle Dx,y\rangle=\sum_i\sum_j D_{ij}y_ix_j.`

**Proof.** Work first in a single output row. Its contribution is the sum of $`D_{ij}x_j` over the row multiplied by $`y_i`. Distribute this multiplier and reorder each term so that the parameter perturbation multiplies $`y_ix_j`. The coefficient now depends only on the stored input and the returning signal. Sum over all rows to complete the equality. This is a convenient representation for computing a weight response without expanding the whole network.
-/

theorem bOuter {m n : ℕ}
    (D : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bDot (bMv D x) y =
      ∑ i, ∑ j, D i j * (y i * x j) := by
  unfold bDot bMv
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-!
The proof follows rows instead of exchanging indices. In this representation each inner summand records the contribution of a single weight. This convention will also let us sum responses when parameters are shared.
-/

/-!
## 11.4 One reverse pass for arbitrary depth

**Theorem.** Consider a finite list of square layers of the same width, evaluated from head to tail. Define the reverse pass by recursively passing the output sensitivity back through the tail, then through the transpose of the head. Pairing the final forward output with the sensitivity gives exactly the pairing of the original input with that reverse pass.

**Proof.** Induct over lists with the input free to vary. For the empty list both passes return their arguments. Given a first matrix $`A`, apply the tail identity at the input $`Ax`. This moves the evaluation site directly behind $`A`. Apply the adjoint identity once to bring the site back to the beginning. The recursive order enforces reversal even when the layers do not commute.
-/

def bFwd {n : ℕ} :
    List (Fin n → Fin n → ℝ) →
    (Fin n → ℝ) → (Fin n → ℝ)
  | [], x => x
  | A :: L, x => bFwd L (bMv A x)

def bRev {n : ℕ} :
    List (Fin n → Fin n → ℝ) →
    (Fin n → ℝ) → (Fin n → ℝ)
  | [], y => y
  | A :: L, y =>
    bMv (fun j i => A i j) (bRev L y)

theorem bChain {n : ℕ}
    (L : List (Fin n → Fin n → ℝ))
    (x y : Fin n → ℝ) :
    bDot (bFwd L x) y = bDot x (bRev L y) := by
  induction L generalizing x with
  | nil => rfl
  | cons A L ih =>
    rw [bFwd, bRev, ih, bAdj]

/-!
Generalizing the input allows induction to use a new activation produced by the head layer. The reverse function is evaluated on the same sensitivity throughout the recursion. The empty list is included by definition.
-/

/-!
## 11.5 A shared branch

**Exercise.** Two branches with a common input perturbation $`x` have layer matrices $`A,B` of equal output width. Their outputs are added before being paired with $`y`. Show that the input sensitivity is the sum of the two transposed responses. Explain where the addition enters the proof.

**Solution.** Distribute $`y_i` across the sum of the two output changes. Linearity of finite summation splits the scalar score into two independent pairings. Apply the transpose rule separately to each. Both resulting expressions pair the same $`x` with a reverse signal. Recombine their coordinate sums using distributivity in the opposite direction. Thus one should add the two arriving signals at the shared input, preserving both contributions even if the branch weights agree.
-/

theorem bMerge {m n : ℕ}
    (A B : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bDot (fun i => bMv A x i + bMv B x i) y =
      bDot x (fun j =>
        bMv (fun k i => A i k) y j +
        bMv (fun k i => B i k) y j) := by
  calc
    _ = bDot (bMv A x) y +
        bDot (bMv B x) y := by
      simp only [bDot, add_mul,
        Finset.sum_add_distrib]
    _ = _ := by
      rw [bAdj, bAdj B]
      simp only [bDot, mul_add,
        Finset.sum_add_distrib]

/-!
The intermediate line preserves the two pairings as whole expressions so the adjoint theorem can match them. Only after both rewrites do we expand the pairing on the input space and recombine the sums.
-/

/-!
# 12. The terms that backpropagation omits

A directional response lives inside a finite parameter change. How can one certify exactly which part the linear calculation captures? We examine a chain with scalar states, unequal weights and additive offsets. A common perturbation parameter will change all weights at once. Keeping the same parameter through the network is important when interpreting powers of the step size.

The deep linear models studied by Saxe, McClelland and Ganguli in [Exact solutions to the nonlinear dynamics of learning in deep linear neural networks](https://arxiv.org/abs/1312.6120) motivate our interest in products of trainable coefficients. Here we work directly with polynomials. The remainder will be specified recursively, with an exact identity at every depth.
-/

/-!
## 12.1 A rule for multiplying perturbations

**Theorem.** Suppose a scalar input after perturbation has representation $`x+t u+t^2r` and a layer weight changes from $`w` to $`w+td`. With unchanged offset $`a`, the new state has constant term $`wx+a`, linear response $`wu+dx` and remainder after factoring out $`t^2` equal to $`wr+du+tdr`.

**Proof.** Distribute the unperturbed coefficient across the three input terms. Distribute the changed part $`td` across the same terms. The product with $`x` joins the linear coefficient, while the product with $`tu` already has two factors of $`t`. Collect the remaining terms into the stated remainder. The calculation keeps the mixed interaction of the incoming signal change with the weight change and also the higher order product with $`r`.
-/

def bJet (x u r t : ℝ) := x + t*u + t^2*r

theorem bJetStep (x u r t w d a : ℝ) :
    (w + t*d) * bJet x u r t + a =
      bJet (w*x + a) (w*u + d*x)
        (w*r + d*u + t*d*r) t := by
  unfold bJet
  calc
    _ = w*x + a + t*(w*u+d*x) +
        (t^2*w*r + t^2*d*u + t^3*d*r) := by ring
    _ = _ := by ring

/-!
The helper names an evaluation with three coefficients. The last argument is the common perturbation size. Keeping the remainder coefficient explicit makes the same statement usable with a different value at each layer.
-/

/-!
## 12.2 Tracking all layers at once

**Theorem.** Index layers by $`k` starting at zero. Suppose $`x,u,r` evolve by the three coefficients of the preceding rule. The perturbed state $`p` starts at the same input, with zero initial response and remainder, and evolves by the perturbed affine rule. At every depth $`k`,

$$`p_k=x_k+t u_k+t^2r_k.`

**Proof.** At depth zero only the fixed input remains. Suppose the identity holds at the incoming state of layer $`k`. Insert its three terms into the exact affine update for $`p`. The multiplication rule yields the next three coefficients. Replace them by the defining updates for $`x,u,r`. This completes induction. The same step size is used at all layers, but the perturbation directions $`d_k` are arbitrary.
-/

theorem bJetDepth (x u r p w d a : ℕ → ℝ)
    (t : ℝ) (h : p 0 = x 0)
    (hu : u 0 = 0) (hr : r 0 = 0)
    (X : ∀ k, x (k+1) = w k*x k + a k)
    (U : ∀ k, u (k+1) = w k*u k + d k*x k)
    (R : ∀ k, r (k+1) =
      w k*r k + d k*u k + t*d k*r k)
    (P : ∀ k, p (k+1) =
      (w k + t*d k)*p k + a k) :
    ∀ k, p k = bJet (x k) (u k) (r k) t := by
  intro k
  induction k with
  | zero => simp [h, hu, hr, bJet]
  | succ k ih =>
    rw [P, ih, bJetStep, X, U, R]

/-!
The theorem accepts any sequences satisfying the four recurrences. The only induction variable is depth. This formulation keeps the algebra independent of how a training implementation caches intermediate states.
-/

/-!
## 12.3 Recovering the response backward

**Theorem.** Suppose $`u_0=0` and $`u_{k+1}=w_ku_k+d_kx_k`. Take reverse coefficients obeying $`v_k=w_kv_{k+1}`. For a depth $`N` the response paired with the terminal sensitivity satisfies

$$`u_Nv_N=\sum_{k<N}d_k x_k v_{k+1}.`

**Proof.** Multiply the forward response update by $`v_{k+1}`. The carried term $`w_ku_kv_{k+1}` is exactly $`u_kv_k` by the reverse relation. Subtraction isolates $`d_kx_kv_{k+1}` as the increment of the paired quantity. Summing over all layers cancels the intermediate pairings. The initial pairing vanishes by hypothesis. Each surviving summand now has the form of a local weight response, with a stored input from one side and a returning sensitivity from the other.
-/

theorem bBackSum (x u v w d : ℕ → ℝ)
    (start : u 0 = 0)
    (step : ∀ k, u (k+1) = w k*u k + d k*x k)
    (N : ℕ)
    (back : ∀ k, k < N → v k = w k*v (k+1)) :
    u N*v N =
      ∑ k ∈ Finset.range N, d k*x k*v (k+1) := by
  induction N with
  | zero => simp [start]
  | succ k ih =>
    have p := ih (fun j hj =>
      back j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ, ← p, step]
    rw [back k (Nat.lt_succ_self k)]
    ring

/-!
The reverse equations are required only below the chosen horizon. The proof restricts them to the shorter prefix for induction, then reads the final pair of neighboring coefficients to close the last summand.
-/

/-!
## 12.4 A nonlinear gate with an exact remainder

**Theorem.** For the square activation and incoming representation $`x+tu+t^2r`, the response coefficient is $`2xu`. The exact remainder after factoring out $`t^2` is $`2xr+(u+tr)^2`.

**Proof.** First express the input as $`x+t(u+tr)`. The difference between its square and the old square is the product of the change $`t(u+tr)` and the sum $`2x+t(u+tr)`. Separate the term $`2txu`. The part of the product involving $`r` in the first factor and $`2x` in the second gives $`2t^2xr`. The two copies of the change multiply to $`t^2(u+tr)^2`. These are precisely the two pieces of the claimed remainder, one inherited and one introduced by the gate.
-/

theorem bJetSquare (x u r t : ℝ) :
    (bJet x u r t)^2 =
      bJet (x^2) (2*x*u)
        (2*x*r + (u+t*r)^2) t := by
  have he : bJet x u r t = x + t*(u+t*r) := by
    unfold bJet
    ring
  rw [he]
  unfold bJet
  ring

/-!
The first algebraic rearrangement makes the full displacement visible before squaring. The second expansion checks the exact remainder, including its dependence on the perturbation size. Both steps are polynomial identities.
-/

/-!
## 12.5 Reading a centered difference

**Exercise.** Suppose the positive and negative perturbations produce $`p=x+tu+t^2r` and $`q=x-tu+t^2s`. Derive the exact error when estimating the common response $`u` by a centered difference at nonzero $`t`. Keep the two remainder coefficients distinct.

**Solution.** Subtract the negative reading from the positive one. The shared baseline cancels, while the linear terms reinforce one another. The remaining difference has the common factor $`t^2`. Hence

$$`\frac{p-q}{2t}-u=\frac{t(r-s)}2.`

The relevant remainder information is the difference between the two coefficients. A finite difference diagnostic should therefore compare both evaluations using the same input and unchanged baseline. The identity requires no bound on either coefficient and gives the signed error rather than an estimate of its magnitude.
-/

theorem bCentered (p q x u t r s : ℝ)
    (ht : t ≠ 0) (hp : p = bJet x u r t)
    (hq : q = bJet x u s (-t)) :
    (p-q)/(2*t) - u = t*(r-s)/2 := by
  rw [hp, hq]
  unfold bJet
  have h : 2*t ≠ 0 := mul_ne_zero
    (by norm_num) ht
  field_simp
  ring

/-!
The proof supplies a nonvanishing denominator from the nonzero step. Only after expanding both evaluations does it clear divisions, leaving a polynomial comparison. The negative argument is passed to the same evaluation helper.
-/

/-!
# 13. Least squares in parameter coordinates

A network linearized at a reference point presents a fixed feature matrix to the optimizer. To understand what that model predicts we need the exact finite step of training, including its curvature cost. The tangent-kernel perspective of Jacot, Gabriel and Hongler in [Neural Tangent Kernel](https://arxiv.org/abs/1806.07572) supplies a research setting for this calculation.

We write $`A` for the feature matrix, with one row per training response. The columns are parameter coordinates. All norms in this chapter are Euclidean and the loss is half the sum of squared residuals. We keep the training set finite and the feature matrix arbitrary. No normalization by sample size is implicit in the step length.
-/

/-!
## 13.1 Moving in a prescribed direction

**Theorem.** For a current parameter vector $`w`, arbitrary direction $`v` and scalar $`t`, the feature response to $`w+tv` is $`Aw+tAv` at every example. In particular the response direction uses the same feature matrix as the old prediction.

**Proof.** Fix a row $`i`. Each coordinate in the input contributes $`A_{ij}(w_j+t v_j)`. Distribute the coefficient, then move the common step size to the outside of the second product. Sum over parameter indices. The first terms give precisely the existing prediction. The second terms have a scalar factor independent of the summation index. Pull it out to obtain $`t(Av)_i`. This calculation identifies the actual displacement in prediction space that will enter the squared loss expansion.
-/

theorem bLine {m n : ℕ}
    (A : Fin m → Fin n → ℝ)
    (w v : Fin n → ℝ) (t : ℝ) (i : Fin m) :
    bMv A (fun j => w j + t * v j) i =
      bMv A w i + t * bMv A v i := by
  unfold bMv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-!
Everything is stated for an arbitrary output index. Reversing sum distributivity on the right aligns the two arrays of contributions. Congruence then reduces the identity to real arithmetic at one input coordinate.
-/

/-!
## 13.2 Energy of a displaced residual

**Theorem.** Define $`Q(x)=\langle x,x\rangle`. For any residual $`r` and proposed prediction change $`tv` one has

$$`Q(r+tv)=Q(r)+2t\langle v,r\rangle+t^2Q(v).`

The pairing in the middle term uses the sign convention of predictions minus labels.

**Proof.** Expand the square separately at each example $`i`. Its constant contribution is $`r_i^2`. The two mixed products both equal $`t v_i r_i`, and the last contribution is $`t^2v_i^2`. Summing the three groups over the examples and pulling out the shared scalar multipliers gives the formula. The linear part records alignment with the residual. The cost of a step of either sign is carried by the square of the prediction change.
-/

def bQ {n : ℕ} (x : Fin n → ℝ) := bDot x x

theorem bEnergy {n : ℕ} (r v : Fin n → ℝ)
    (t : ℝ) :
    bQ (fun i => r i + t*v i) =
      bQ r + 2*t*bDot v r + t^2*bQ v := by
  unfold bQ bDot
  simp only [Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The energy helper uses the pairing already introduced for backpropagation. Expanding scalar multiples of sums and gathering additions prepares a single application of sum congruence. The final algebra includes signed step sizes.
-/

/-!
## 13.3 The gradient certificate

**Theorem.** Define $`g=A^\top r` and use the loss $`Q(r)/2`. For an arbitrary change $`tv` in parameter coordinates, the displaced loss is

$$`Q(r)/2+t\langle v,g\rangle+t^2Q(Av)/2.`

Thus $`g` represents the coefficient of the first power of the step in every direction, our gradient certificate for this quadratic model.

**Proof.** The actual change in the prediction is $`tAv` by the row calculation. Subtracting fixed labels leaves the same change in the residual. Use the energy identity with direction $`Av`, then divide by two. The cross term contains $`\langle Av,r\rangle`. Apply the transpose rule to move $`A` to the residual and obtain the same $`g` regardless of the direction chosen.
-/

def bGrad {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (r : Fin m → ℝ) :=
  bMv (fun j i => A i j) r

theorem bQuadratic {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (v : Fin n → ℝ) (t : ℝ) :
    bQ (fun i => r i + t * bMv A v i) / 2 =
      bQ r / 2 + t * bDot v (bGrad A r) +
      t^2 * bQ (bMv A v) / 2 := by
  rw [bEnergy, bAdj]
  unfold bGrad
  ring

/-!
The formal target takes the output displacement from the preceding row formula as its starting point. The energy expansion and adjoint identity are invoked by name. The normalization of the loss is handled last.
-/

/-!
## 13.4 Stability of a gradient step

**Theorem.** For a nonnegative step $`h` put $`g=A^\top r`. Assume the directional curvature satisfies $`hQ(Ag)\le Q(g)`. Then the updated residual obeys

$$`Q(r-hAg)\le Q(r)-hQ(g).`

The test involves the current gradient alone. It can be checked without estimating curvature in directions that the step never visits.

**Proof.** Expand the updated energy with signed step $`-h`. The adjoint identity gives $`\langle Ag,r\rangle=\langle g,g\rangle`. The energy is therefore $`Q(r)-2hQ(g)+h^2Q(Ag)`. Multiplying the assumed directional bound by $`h` preserves the inequality, since the step is nonnegative. The quadratic charge consumes at most one of the two copies of the linear improvement. Collect the remaining terms to obtain the stated descent.
-/

theorem bDrop {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (g : Fin n → ℝ) (hg : bGrad A r = g)
    (h : ℝ) (hh : 0 ≤ h)
    (hc : h * bQ (bMv A g) ≤ bQ g) :
    bQ (fun i => r i + (-h)*bMv A g i) ≤
      bQ r - h*bQ g := by
  have he : bDot (bMv A g) r = bQ g := by
    rw [bAdj]
    change bDot g (bGrad A r) = bQ g
    exact congrArg (bDot g) hg
  rw [bEnergy, he]
  linarith [mul_le_mul_of_nonneg_left hc hh]

/-!
The proof treats the gradient as a named argument with its defining equation. The adjoint pairing is isolated before the arithmetic. The only comparison involving products uses multiplication by the explicitly nonnegative step.
-/

/-!
## 13.5 An exact line search

**Exercise.** For a proposed direction $`v` in residual space, let a scalar $`s` satisfy the line equation $`\langle v,r\rangle+sQ(v)=0`. Show that the energy paid by using any other step $`t` exceeds the energy at $`s` by exactly $`(t-s)^2Q(v)`. Do not divide by the energy of the direction.

**Solution.** Expand both energies by the displacement theorem. Their constant terms cancel. Substitute $`\langle v,r\rangle=-sQ(v)` into the difference. The factor multiplying $`Q(v)` is then $`t^2-s^2-2s(t-s)`. Combining its middle terms produces the complete square. Because no division was used, the same equality covers a zero direction whenever the line equation holds. The expression measures error in the step size on the scale of the actual prediction change.
-/

theorem bLineSearch {n : ℕ} (r v : Fin n → ℝ)
    (s t : ℝ) (hs : bDot v r + s*bQ v = 0) :
    bQ (fun i => r i + t*v i) -
    bQ (fun i => r i + s*v i) =
      (t-s)^2 * bQ v := by
  have h : bDot v r = -(s*bQ v) := by
    linarith
  rw [bEnergy, bEnergy, h]
  ring

/-!
The scalar line equation is used only to rewrite the cross term. Making that substitution before simplification avoids assumptions on whether the direction is nonzero. Both displacements use the same energy lemma.
-/

/-!
# 14. Rates from a finite training record

Suppose an optimization experiment logs the excess objective and the squared gradient at each iteration. Which checks would turn those numbers into a convergence argument? This chapter separates progress along one trajectory from global conditions on a loss landscape. Every certificate has a finite horizon so that an early exit from the region of reliable estimates is explicit.

Karimi, Nutini and Schmidt study a general route to rates in [Linear Convergence of Gradient and Proximal-Gradient Methods Under the Polyak-Łojasiewicz Condition](https://arxiv.org/abs/1608.04636). We use the same idea of bounding the gradient from below in terms of the remaining error. Our assumptions will be numerical inequalities of stated sign and duration.
-/

/-!
## 14.1 The total cost of gradients

**Theorem.** Let $`E_k` be the recorded energy, $`G_k` the squared gradient and $`h` a common step. If $`E_{k+1}\le E_k-hG_k` for every $`k<N`, then

$$`E_N+h\sum_{k<N}G_k\le E_0.`

The premise is available for least squares from the directional curvature test when the energy is the squared residual.

**Proof.** At horizon zero the sum is empty and the two endpoint energies agree. Assume the statement for a prefix of length $`N`. To cover one further step, split the last summand from the longer sum. Pair its charge $`hG_N` with the final energy. The one-step bound replaces their sum by at most $`E_N`. The prefix inequality applies to the terms left over. This proves the assertion by induction.
-/

theorem bBudget (E G : ℕ → ℝ) (h : ℝ)
    (N : ℕ) (drop : ∀ k, k < N →
      E (k+1) ≤ E k - h*G k) :
    E N + h * (∑ k ∈ Finset.range N, G k)
      ≤ E 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have p := ih (fun k hk =>
      drop k (Nat.lt_succ_of_lt hk))
    have q := drop N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ]
    linarith

/-!
The step premise depends on the induction horizon. In the successor case the shorter premise is obtained by weakening the strict index bound. The remaining endpoint comparison is a scalar inequality after distributing the last charge.
-/

/-!
## 14.2 A small gradient somewhere

**Theorem.** Under the same descent premises take a threshold $`a` with $`E_0<hNa`, assume $`h\ge0` and $`E_N\ge0`. There exists an index $`k<N` with $`G_k<a`. This conclusion concerns at least one recorded gradient. It leaves open which iteration first crossed the threshold.

**Proof.** Suppose every recorded value is at least $`a`. Sum these bounds over the first $`N` indices. The constant sum equals $`Na`. Multiply by the nonnegative step and add the nonnegative final energy. The budget theorem bounds the resulting quantity above by $`E_0`, contradicting the strict hypothesis. The use of a strict threshold avoids selecting a minimizer or dividing by $`N`. Even the empty record is governed by the same premises.
-/

theorem bSmall (E G : ℕ → ℝ) (h a : ℝ)
    (N : ℕ) (hh : 0 ≤ h) (he : 0 ≤ E N)
    (lt : E 0 < h * N * a)
    (drop : ∀ k, k < N →
      E (k+1) ≤ E k - h*G k) :
    ∃ k, k < N ∧ G k < a := by
  by_contra hn
  have s : ∑ _k ∈ Finset.range N, a ≤
      ∑ k ∈ Finset.range N, G k := by
    apply Finset.sum_le_sum
    intro i hi
    exact le_of_not_gt (fun p =>
      hn ⟨i, Finset.mem_range.mp hi, p⟩)
  simp only [Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at s
  linarith [bBudget E G h N drop,
    mul_le_mul_of_nonneg_left s hh]

/-!
The contradiction hypothesis is applied to an explicit candidate index and two witnesses. Conversion from membership in the summation range supplies its time bound. The sum of a constant introduces the real cast of the horizon.
-/

/-!
## 14.3 A geometric rate under gradient dominance

**Theorem.** In addition to descent, suppose $`G_k\ge\mu E_k` for $`k<N`. For $`h\ge0` and $`1-h\mu\ge0`,

$$`E_N\le(1-h\mu)^N E_0.`

This normalization of gradient dominance uses squared residual energy. The factor would have to be interpreted with the chosen energy units when comparing different loss conventions.

**Proof.** Multiply gradient dominance by the step. Subtracting the larger charge from the current energy gives the smaller upper bound. Thus $`E_{k+1}\le(1-h\mu)E_k`. At zero iterations the claimed estimate is equality. At a successor horizon multiply the preceding estimate by the nonnegative contraction factor and apply the one-step bound. Combining the additional factor with the previous power proves the geometric estimate for the full record.
-/

theorem bRate (E G : ℕ → ℝ) (h μ : ℝ)
    (hh : 0 ≤ h) (hq : 0 ≤ 1 - h*μ)
    (N : ℕ) (H : ∀ k, k < N →
      E (k+1) ≤ E k - h*G k ∧ μ*E k ≤ G k) :
    E N ≤ (1 - h*μ)^N * E 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have p := ih (fun k hk =>
      H k (Nat.lt_succ_of_lt hk))
    obtain ⟨d, g⟩ := H N (Nat.lt_succ_self N)
    calc
      _ ≤ (1-h*μ)*E N := by
        linarith [mul_le_mul_of_nonneg_left g hh]
      _ ≤ _ := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left p hq

/-!
A conjunction keeps the two inequalities aligned at each time. The proof uses the sign of the step and the sign of the factor in different comparisons. Neither sign is inferred from a presumed rate.
-/

/-!
## 14.4 A finite perturbation floor

**Theorem.** Let the observed errors obey $`E_{k+1}\le q E_k+d` through a horizon $`N`, where $`q\ge0`. Choose a reference level $`a` satisfying $`qa+d\le a`. Then

$$`E_N\le a+q^N(E_0-a).`

The reference level can account for an additive allowance from an approximate update. The statement needs only an inequality at that level, avoiding division by $`1-q`.

**Proof.** Subtract $`a` from both sides of one step. The condition on $`a` bounds the new centered energy by $`q(E_k-a)`. At the initial time the claimed estimate is equality. For a longer record multiply the prefix estimate by $`q`, preserving order. Substitute the one-step inequality and absorb the offset using $`qa+d\le a`. The remaining power has exponent increased by one.
-/

theorem bFloor (E : ℕ → ℝ) (q d a : ℝ)
    (hq : 0 ≤ q) (ha : q*a + d ≤ a)
    (N : ℕ) (H : ∀ k, k < N →
      E (k+1) ≤ q*E k + d) :
    E N ≤ a + q^N * (E 0 - a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have p := ih (fun k hk =>
      H k (Nat.lt_succ_of_lt hk))
    have s := mul_le_mul_of_nonneg_left p hq
    have t := H N (Nat.lt_succ_self N)
    rw [pow_succ]
    linarith

/-!
The comparison level appears in the hypotheses and in the initial deviation. The final arithmetic step combines three inequalities, one already multiplied by the nonnegative factor to avoid any implicit sign assumptions on the deviation.
-/

/-!
## 14.5 Reversing a slow descent

**Exercise.** Suppose a strictly positive energy obeys $`E_{k+1}\le E_k-cE_k^2` for $`k<N` and $`c\ge0`. Prove $`1/E_N\ge1/E_0+Nc`. Work with reciprocals and state where strict positivity is needed.

**Solution.** Descent implies $`E_{k+1}\le E_k` because the removed term is nonnegative. Hence $`c E_k E_{k+1}\le c E_k^2\le E_k-E_{k+1}`. Divide by the positive product $`E_k E_{k+1}`. The result is a gain of at least $`c` in the reciprocal at every step. Adding the gains by induction starting at the initial reciprocal proves the assertion. Positivity permits both the comparison of products and the clearing of denominators in the reciprocal inequality. The proof uses positivity only through index $`N`, although we assume it for the whole sequence.
-/

theorem bInverse (E : ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (pos : ∀ i, 0 < E i)
    (N : ℕ) (H : ∀ k, k < N →
      E (k+1) ≤ E k - c*(E k)^2) :
    1 / E 0 + N*c ≤ 1 / E N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have p := ih (fun k hk =>
      H k (Nat.lt_succ_of_lt hk))
    have s := H N (Nat.lt_succ_self N)
    have h := pos N
    have j := pos (N+1)
    have a : E (N+1) ≤ E N := by
      linarith [mul_nonneg hc (sq_nonneg (E N))]
    have t : 1/E N + c ≤ 1/E (N+1) := by
      field_simp
      linarith [mul_le_mul_of_nonneg_left a
        (mul_nonneg hc h.le)]
    rw [Nat.cast_succ]
    linarith

/-!
The sequence is assumed positive at every index, and the proof uses the two neighboring instances at each step. Clearing denominators produces the product comparison. The final cast rewrite accounts for one more gain in the real sum.
-/

/-!
# 15. Which interpolant survives training?

An underdetermined training problem can have many parameter vectors with precisely the same predictions. To distinguish among them, inspect the directions that the optimizer cannot change. Gunasekar and colleagues study how parameterization affects selection in [Implicit Regularization in Matrix Factorization](https://arxiv.org/abs/1705.09280). We first settle the linear case, where a geometric invariant can be read directly from the update.

The feature matrix $`A` is fixed. Each step is allowed its own step size and its own output signal. The question is conditional on reaching the desired predictions. This lets us identify a selection rule without assuming a uniform lower bound on the spectrum or a prescribed duration of training.
-/

/-!
## 15.1 Invisible parameter directions

**Theorem.** Let a parameter vector $`u` be invisible to the training features, meaning $`(Au)_i=0` for every example $`i`. Then the paired response of $`u` with any reverse signal $`A^\top r` vanishes, even when $`r` is chosen from the current predictions.

$$`\langle u,A^\top r\rangle=0.`

**Proof.** Apply the adjoint formula in the direction that moves the features onto $`u`. The resulting scalar is a sum over training examples of $`(Au)_i r_i`. Each first factor is zero by the invisibility hypothesis. The sum is therefore zero. The argument treats the realized signal as an arbitrary vector. It imposes no probabilistic independence between that signal and the features, a distinction that matters when using gradients computed from the same data.
-/

theorem bNull {m n : ℕ}
    (A : Fin m → Fin n → ℝ)
    (u : Fin n → ℝ) (r : Fin m → ℝ)
    (hu : ∀ i, bMv A u i = 0) :
    bDot u (bGrad A r) = 0 := by
  calc
    _ = bDot (bMv A u) r := (bAdj A u r).symm
    _ = 0 := by
      unfold bDot
      apply Finset.sum_eq_zero
      intro i _
      rw [hu, zero_mul]

/-!
The adjoint equality is used in reverse. The local hypothesis already specifies each component of the forward action, so there is no need to unfold matrix multiplication or choose a basis for the null space.
-/

/-!
## 15.2 An invariant over training time

**Theorem.** Suppose the parameter sequence $`w_k` obeys

$$`w_{k+1}=w_k-h_kA^\top r_k.`

For any invisible direction $`u`, the scalar $`\langle u,w_N\rangle` equals its initial value at every horizon $`N`. In particular, the step size is free to depend on the observations or past training history.

**Proof.** At zero iterations the equality is immediate. For one more step insert the update into the second argument of the pairing. Distribute across the difference, sum the two contributions separately and pull the step size outside the second sum. The second term vanishes by the invisible-direction theorem. The remaining term is the pairing before the step. Applying the induction hypothesis gives its initial value. The argument uses the same features at each step.
-/

theorem bPersist {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ)
    (w : ℕ → Fin n → ℝ) (r : ℕ → Fin m → ℝ)
    (h : ℕ → ℝ) (hu : ∀ i, bMv A u i = 0)
    (H : ∀ k j, w (k+1) j =
      w k j - h k * bGrad A (r k) j)
    (N : ℕ) : bDot u (w N) = bDot u (w 0) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    calc
      _ = bDot u (w k) -
          h k * bDot u (bGrad A (r k)) := by
        unfold bDot
        rw [Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [H]
        ring
      _ = _ := by rw [bNull A u _ hu, mul_zero,
        sub_zero, ih]

/-!
The trajectory is given in coordinates so the weight update can be rewritten under a finite sum after congruence. The conclusion does not involve the sequence of output signals, although the proof uses each signal in the null pairing.
-/

/-!
## 15.3 Interpolants differ invisibly

**Theorem.** If two parameter vectors $`v,w` produce identical predictions on all the training examples, the coordinatewise difference $`v-w` is invisible to those features. The premise specifies equality only at the sampled outputs. It imposes no constraint on the action of other feature rows.

**Proof.** At an arbitrary training example $`i` expand the action of $`A` on $`v-w`. Distribute each entry $`A_{ij}` across the difference of its two parameter coordinates. Separate the resulting row sum into the difference of two sums. These are precisely the two predictions at $`i`. Their equality by hypothesis gives zero. Since the example was arbitrary, the entire difference lies in the class of directions covered by the training invariant.
-/

theorem bSame {m n : ℕ}
    (A : Fin m → Fin n → ℝ)
    (v w : Fin n → ℝ)
    (H : ∀ i, bMv A v i = bMv A w i)
    (i : Fin m) :
    bMv A (fun j => v j - w j) i = 0 := by
  calc
    _ = bMv A v i - bMv A w i := by
      simp only [bMv, mul_sub, Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr (H i)

/-!
The calculation identifies a usable null vector from two feasible parameter choices. Componentwise equality avoids any need to compare functions by extensionality. The proof finishes by converting an equality into a vanishing difference.
-/

/-!
## 15.4 A Pythagorean certificate of selection

**Theorem.** Suppose the trajectory of the invariant theorem starts at the zero vector. If $`v` has the same predictions as $`w_N`, then

$$`Q(v)=Q(w_N)+Q(v-w_N).`

The last summand measures precisely the excess squared parameter length of that competitor over the training output.

**Proof.** Set $`u=v-w_N`. This is invisible by the equality of predictions. Its pairing with $`w_N` equals its pairing with the zero initialization, hence vanishes. At each coordinate expand $`v_j^2` as $`w_{N,j}^2+u_j^2+2u_j w_{N,j}`. Sum over the parameter coordinates and use the vanishing pairing to remove the mixed term. The calculation is valid at the actual finite horizon, regardless of how the matching predictions were obtained.
-/

theorem bSelect {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (v : Fin n → ℝ)
    (w : ℕ → Fin n → ℝ) (r : ℕ → Fin m → ℝ)
    (h : ℕ → ℝ) (N : ℕ)
    (start : ∀ j, w 0 j = 0)
    (H : ∀ k j, w (k+1) j =
      w k j - h k * bGrad A (r k) j)
    (fit : ∀ i, bMv A v i = bMv A (w N) i) :
    bQ v = bQ (w N) + bQ (fun j => v j-w N j) := by
  let u := fun j => v j - w N j
  have p := bPersist A u w r h
    (bSame A v (w N) fit) H N
  have z : bDot u (w N) = 0 := by
    rw [p]
    simp [bDot, start]
  have e := bEnergy (w N) u 1
  have eq : (fun i => w N i + 1*u i) = v := by
    funext i
    unfold u
    ring
  rw [eq, z] at e
  simpa using e

/-!
Invisibility and persistence are invoked with the particular competitor picked at the final horizon. Function extensionality rewrites the displaced parameter vector as the competitor itself. The general energy expansion then provides the quantitative certificate.
-/

/-!
## 15.5 Uniqueness without a rank assumption

**Exercise.** Suppose parameter vectors $`u,v` satisfy $`Q(v)=Q(u)+Q(v-u)` and $`Q(v)\le Q(u)`. Show that they coincide, even if the prediction matrix has repeated or zero columns.

**Solution.** The two scalar premises force the squared energy of the difference to be nonpositive. Fix any index $`j`. The square $`(v_j-u_j)^2` is bounded above by that energy because all terms of the sum are nonnegative. It is also nonnegative itself, so it must vanish. A real number with square zero is zero. Thus $`v_j=u_j` at the chosen index. Coordinatewise equality proves equality of the vectors. Applied to the preceding certificate this rules out a distinct competitor of equal or smaller length.
-/

theorem bUnique {n : ℕ} (u v : Fin n → ℝ)
    (H : bQ v = bQ u + bQ (fun i => v i-u i))
    (h : bQ v ≤ bQ u) : v = u := by
  have p : bQ (fun i => v i-u i) ≤ 0 := by
    linarith
  funext j
  have s : (v j-u j)*(v j-u j) ≤
      bQ (fun i => v i-u i) := by
    unfold bQ bDot
    exact Finset.single_le_sum
      (f := fun i => (v i-u i)*(v i-u i))
      (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  have z := le_antisymm (s.trans p)
    (mul_self_nonneg (v j-u j))
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).elim id id)

/-!
The argument bounds one squared coordinate by the full sum without requiring a nonempty index type. The final nonlinear arithmetic step uses positivity of a real square together with its nonpositive upper bound.
-/

/-!
# 16. A kernel seen from the training set

The predictions themselves give a second coordinate system for the training trajectory. A feature matrix transports an output residual into the parameter space and immediately back. The round trip is the kernel action. We will work with that action even when there are more parameter coordinates than examples.

In [On Lazy Training in Differentiable Programming](https://arxiv.org/abs/1812.07956), Chizat, Oyallon and Bach investigate the role of scaling in the accuracy of linearized training. Our finite analysis separates an exact calculation at fixed features from an error bound that can be used when those features move. The central diagnostic is the action of the discrepancy on residuals actually encountered during training.
-/

/-!
## 16.1 Reading the round trip by rows

**Theorem.** For a real feature matrix $`A` define $`K r=A(A^\top r)`. Each output coordinate is a weighted sum of the residuals with weights given by the inner products of feature rows,

$$`(Kr)_i=\sum_j\langle A_i,A_j\rangle r_j.`

The index $`j` ranges over training examples, while each row pairing sums over parameter coordinates.

**Proof.** Expand the forward action on the reverse signal. For each parameter $`k`, the term from example $`j` contributes $`A_{ik}A_{jk}r_j`. Exchange the sums over parameters and examples. With $`j` fixed, the residual factor is common to every parameter. Pull it outside the inner sum. The two feature coordinates left inside that sum form the desired row pairing. This identifies the exact coefficient for interaction between two training examples.
-/

def bK {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (r : Fin m → ℝ) := bMv A (bGrad A r)

theorem bRows {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (i : Fin m) :
    bK A r i = ∑ j, bDot (A i) (A j)*r j := by
  unfold bK bGrad bMv bDot
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-!
The definition of the kernel uses two applications of the matrix action with opposite index order. The proof exposes the two nested sums and swaps their order before comparing products with the same indices.
-/

/-!
## 16.2 Symmetry as a transfer principle

**Theorem.** If $`u` is an eigenvector of the kernel with eigenvalue $`\lambda`, then for every output residual $`r` one has

$$`\langle u,Kr\rangle=\lambda\langle u,r\rangle.`

We require only the coordinate equations for $`u`, allowing the statement to be used without a normalized eigenbasis.

**Proof.** Expand the kernel action by feature rows. The contribution from each pair $`i,j` is $`u_i\langle A_i,A_j\rangle r_j`. The real pairing of the two rows is symmetric by termwise multiplication. Exchange the output indices in the double sum to obtain $`\langle Ku,r\rangle`. Substitute the given coordinate equations $`(Ku)_j=\lambda u_j` and take the scalar out of the sum. The result moves the entire kernel action onto one fixed probe.
-/

theorem bMode {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (u r : Fin m → ℝ)
    (c : ℝ) (eig : ∀ i, bK A u i = c*u i) :
    bDot u (bK A r) = c*bDot u r := by
  calc
    _ = bDot (bK A u) r := by
      unfold bDot
      simp only [bRows, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have s : bDot (A j) (A i) =
          bDot (A i) (A j) := by
        simp only [bDot, mul_comm]
      rw [s]
      ring
    _ = _ := by
      simp only [bDot, eig, Finset.mul_sum,
        mul_assoc]

/-!
The row expansion is used in both directions of comparison. After exchanging the two outer summations, the helper equality establishes symmetry of the feature pairing. The spectral equation enters only after the whole kernel has moved.
-/

/-!
## 16.3 Positive energy without diagonalizing

**Theorem.** Kernel energy is nonnegative for every residual $`r`,

$$`0\le\langle Kr,r\rangle.`

This is the positivity test in output coordinates. It is useful when the training dynamics are written using only predictions, because the estimate makes no reference to a chosen parameter initialization.

**Proof.** Substitute the round trip $`Kr=A(A^\top r)`. Apply the adjoint identity to the outer feature action. Both slots of the remaining pairing contain $`A^\top r`. Expand in parameter coordinates. Every term is the product of a real number with itself, hence nonnegative. Summation preserves the inequality. The proof checks positivity directly from the factorization, without a condition on how many feature rows are distinct or how many parameter directions are visible to the training set.
-/

theorem bPositive {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ) :
    0 ≤ bDot (bK A r) r := by
  unfold bK
  rw [bAdj]
  change 0 ≤ bDot (bGrad A r) (bGrad A r)
  unfold bDot
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg _

/-!
The change of goal after applying the adjoint identity merely names the transposed action already present on the right. The closing step is positivity of a finite sum of real squares, without requiring strict positivity.
-/

/-!
## 16.4 A filter at every horizon

**Theorem.** Fix features $`A` and an output probe with $`Ku=\lambda u`. Suppose $`r_{k+1}=r_k-hKr_k` with constant step $`h`. Its component along the probe at any iteration satisfies

$$`\langle u,r_N\rangle=(1-h\lambda)^N\langle u,r_0\rangle.`

The formula retains the sign of each multiplier, so it can record oscillation as well as attenuation.

**Proof.** Expand the pairing with a single update. The first term is the old pairing. The second is $`-h` times the pairing with the kernel response. By the transfer principle this is $`-h\lambda` times the old component. Thus one iteration multiplies the component by $`1-h\lambda`. At horizon zero the factor is one. Applying this multiplication to the preceding power completes induction.
-/

theorem bFilter {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (u : Fin m → ℝ)
    (r : ℕ → Fin m → ℝ) (h c : ℝ)
    (eig : ∀ i, bK A u i = c*u i)
    (H : ∀ k i, r (k+1) i =
      r k i - h*bK A (r k) i) (N : ℕ) :
    bDot u (r N) =
      (1-h*c)^N * bDot u (r 0) := by
  induction N with
  | zero => simp
  | succ k ih =>
    calc
      _ = bDot u (r k) - h*bDot u (bK A (r k)) := by
        unfold bDot
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [H]
        ring
      _ = _ := by
        rw [bMode A u _ c eig, ih, pow_succ]
        ring

/-!
The proof uses induction directly on the component, so no vector power operation is required. The eigenvector equation is fixed throughout. Each step invokes the transfer principle with the residual at the current time.
-/

/-!
## 16.5 How much motion can be tolerated?

**Exercise.** A reference component follows $`s_{k+1}=q s_k` with $`-1\le q\le1`. A measured component follows $`p_{k+1}=q p_k+e_k`. They agree initially. Show that their absolute discrepancy at horizon $`N` is bounded by the accumulated absolute disturbances, allowing the errors to depend on the measured trajectory.

**Solution.** Subtraction gives a recurrence for the signed discrepancy with multiplier $`q` and additive disturbance $`e_k`. Its absolute value after one step is at most $`|q|` times the old absolute value plus $`|e_k|` by the triangle inequality. The multiplier has modulus at most one, so the old bound can be carried forward without enlargement. Start with the empty sum and append one error at a time by induction.
-/

theorem bMotion (s p e : ℕ → ℝ) (q : ℝ)
    (hq : |q| ≤ 1) (h : p 0 = s 0)
    (S : ∀ k, s (k+1) = q*s k)
    (P : ∀ k, p (k+1) = q*p k + e k) (N : ℕ) :
    |p N-s N| ≤ ∑ i ∈ Finset.range N, |e i| := by
  induction N with
  | zero => simp [h]
  | succ k ih =>
    rw [P, S, Finset.sum_range_succ]
    have a : q*p k + e k - q*s k =
        q*(p k-s k) + e k := by ring
    rw [a]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    have b := mul_le_mul_of_nonneg_right
      hq (abs_nonneg (p k-s k))
    rw [one_mul] at b
    exact add_le_add (b.trans ih) le_rfl

/-!
Here the formal premise is the equivalent absolute bound on the multiplier. The proof compares the signed recurrences before taking absolute values, keeping any cancellation between the shared parts of the two updates.
-/

/-!
# 17. Two moving layers

The first example beyond fixed features will be a scalar predictor $`f(a,b)=\langle a,b\rangle` trained against a target $`y`. Think of $`b` as a column of incoming weights applied to the constant input one, and of $`a` as a readout. Its hidden width is unrestricted. With the residual convention $`e=f-y`, the simultaneous training rule takes a scalar $`s=he` and replaces the factors by $`a-sb` and $`b-sa`.

The comparison between kernel and changing-feature behavior in [Kernel and Rich Regimes in Overparametrized Models](https://arxiv.org/abs/1906.05827) suggests looking for a diagnostic visible at finite width. We shall follow both the prediction and its local sensitivity through the same update.
-/

/-!
## 17.1 The two-factor response

**Theorem.** Displace $`a,b` in directions $`u,v` by a common amount $`t`. Then the new prediction equals

$$`f+t(\langle u,b\rangle+\langle a,v\rangle)+t^2\langle u,v\rangle.`

The formula separates the two single-layer changes from the interaction between them. Here $`f` denotes the original prediction.

**Proof.** At each hidden unit expand $`(a_i+tu_i)(b_i+tv_i)`. The constant term is the original unit contribution. One occurrence of the step can come from either factor, leaving $`u_i b_i` or $`a_i v_i` as its coefficient. Taking the step from both factors contributes $`t^2u_iv_i`. Add these four contributions over hidden units and move common scalars outside the sums. Each remaining sum is precisely the corresponding pairing.
-/

theorem bBilinear {n : ℕ}
    (a b u v : Fin n → ℝ) (t : ℝ) :
    bDot (fun i => a i + t*u i)
         (fun i => b i + t*v i) =
      bDot a b + t*(bDot u b + bDot a v) +
      t^2*bDot u v := by
  unfold bDot
  rw [← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The manipulation first joins the two first-order sums, then distributes the scalar weights. The last applications of sum distributivity combine the weighted groups. The width appears only as the common index type of these sums.
-/

/-!
## 17.2 The error of freezing features

**Theorem.** Set $`K=Q(a)+Q(b)`. Under the simultaneous update with scalar $`s`, the new prediction $`f^+` satisfies

$$`f^+=f-sK+s^2 f.`

Thus the discrepancy from the linearized prediction $`f-sK` is exactly the last term, with a sign determined by the original prediction.

**Proof.** In the two-factor response use direction $`b` for the first factor and $`a` for the second. Take signed step $`-s`. The linear coefficient is the sum of the two squared energies, which is $`K`. The quadratic coefficient is $`\langle b,a\rangle`. Each summand of this pairing equals the corresponding term of $`\langle a,b\rangle` by real commutativity. Finally $`(-s)^2=s^2`. Combining terms produces the exact discrepancy for the simultaneous rule.
-/

def bMix {n : ℕ} (a b : Fin n → ℝ)
    (s : ℝ) := fun i => a i + (-s)*b i

def bScale {n : ℕ} (a b : Fin n → ℝ) :=
  bQ a + bQ b

theorem bMixScore {n : ℕ}
    (a b : Fin n → ℝ) (s : ℝ) :
    bDot (bMix a b s) (bMix b a s) =
      bDot a b - s*bScale a b + s^2*bDot a b := by
  unfold bMix
  rw [bBilinear]
  have h : bDot b a = bDot a b := by
    simp only [bDot, mul_comm]
  rw [h]
  unfold bScale bQ
  ring

/-!
The update is defined with a signed multiplier so it matches the existing perturbation identity directly. The symmetry rewrite turns the cross coefficient back into the original prediction before collecting powers of the step.
-/

/-!
## 17.3 The sensitivity also trains

**Theorem.** For the same simultaneous rule, the sum of the squared lengths of the new factors satisfies

$$`K^+=(1+s^2)K-4sf.`

This identity keeps the motion of the sensitivity on the same footing as the motion of the predictor. Both are evaluated at a single training step with no small-step assumption.

**Proof.** Apply the energy expansion to $`a-sb`. Its carried energy is $`Q(a)`, the linear term is $`-2s\langle b,a\rangle`, and the quadratic cost is $`s^2Q(b)`. Exchange the roles of the two factors to expand the other energy. Their mixed pairings agree by commutativity of multiplication within each coordinate. Adding the two expansions yields the coefficient $`-4s` on the old prediction, while the remaining terms combine into $`(1+s^2)K`.
-/

theorem bMovingScale {n : ℕ}
    (a b : Fin n → ℝ) (s : ℝ) :
    bScale (bMix a b s) (bMix b a s) =
      (1+s^2)*bScale a b - 4*s*bDot a b := by
  unfold bScale bMix
  have h : bDot b a = bDot a b := by
    simp only [bDot, mul_comm]
  rw [bEnergy a b (-s), bEnergy b a (-s)]
  rw [h]
  ring

/-!
The same single-vector energy theorem is instantiated twice with the same signed step. Naming the two inputs explicitly keeps the two quadratic costs in the correct slots. Symmetry is used before the last scalar calculation.
-/

/-!
## 17.4 What balance retains

**Theorem.** Define the layer imbalance as $`D=Q(a)-Q(b)`. For every simultaneous step,

$$`D^+=(1-s^2)D.`

This makes the effect of a discrete step visible even when a first-order calculation of the difference would cancel the two contributions. The equality does not require an assumption about the sign of the residual.

**Proof.** Write the energy formulas for $`a-sb` and $`b-sa`. The two linear terms are equal because their pairings differ only in the order of the real factors. Subtraction cancels them. The constant terms leave $`Q(a)-Q(b)`. The two quadratic terms occur in the opposite order, contributing $`s^2(Q(b)-Q(a))`. Factor their common difference to obtain the multiplier in the assertion.
-/

def bBalance {n : ℕ} (a b : Fin n → ℝ) :=
  bQ a - bQ b

theorem bImbalance {n : ℕ}
    (a b : Fin n → ℝ) (s : ℝ) :
    bBalance (bMix a b s) (bMix b a s) =
      (1-s^2)*bBalance a b := by
  unfold bBalance bMix
  have h : bDot b a = bDot a b := by
    simp only [bDot, mul_comm]
  rw [bEnergy a b (-s), bEnergy b a (-s)]
  rw [h]
  ring

/-!
The difference is kept signed so the expansion requires no case split. The helper for imbalance fixes an ordering of the layers. Both applications of the energy theorem preserve that ordering in the subtraction.
-/

/-!
## 17.5 Training at a critical multiplier

**Exercise.** For a sequence of simultaneous steps with possibly different scalars $`s_k`, prove the exact imbalance after $`N` steps as a product of the step multipliers. The expression should still be valid when some step has $`s_k^2=1`.

**Solution.** Let $`D_k` be the imbalance at index $`k`. At time zero the empty product is one. Suppose $`D_k` is the initial imbalance multiplied by the product of factors for indices below $`k`. The one-step formula multiplies this value by $`1-s_k^2`. Commutativity places that factor at the end of the product, exactly as required by the definition of a product over the next range. Induction proves the statement. This argument uses no ratio of consecutive imbalances, so a zero multiplier causes no exceptional case.
-/

theorem bBalancePath {n : ℕ}
    (a b : ℕ → Fin n → ℝ) (s : ℕ → ℝ)
    (A : ∀ k, a (k+1) = bMix (a k) (b k) (s k))
    (B : ∀ k, b (k+1) = bMix (b k) (a k) (s k))
    (N : ℕ) :
    bBalance (a N) (b N) =
      bBalance (a 0) (b 0) *
        ∏ k ∈ Finset.range N, (1-(s k)^2) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [A, B, bImbalance, ih,
      Finset.prod_range_succ]
    ring

/-!
The induction substitutes both weight recurrences before invoking the one-step result. The empty product and the rule for appending the last factor are the only facts about finite products required for this proof.
-/

/-!
# 18. A basin with a certified rate

Train two scalar factors against target one. Their prediction is the product $`ab`. The update of Chapter 17 becomes $`a^+=a-h(ab-1)b`, with the second rule obtained by exchanging the factors. How much can be said about the entire trajectory, as opposed to a single favorable step?

Du, Hu and Lee investigate balance in [Algorithmic Regularization in Learning Deep Homogeneous Models](https://arxiv.org/abs/1806.00900). Here we distinguish equal factors from opposite factors of equal magnitude. We analyze the diagonal exactly, including a time-uniform step size and a rate depending on initialization. The opposite diagonal then supplies a diagnostic for what a statement purely about layer norms might miss.
-/

/-!
## 18.1 The diagonal evolves autonomously

**Theorem.** Assume $`a_0=b_0` and both sequences follow the simultaneous scalar update at step $`h`. For every $`k`, one has $`a_k=b_k` and

$$`a_{k+1}=a_k+h a_k(1-a_k^2).`

This identifies a closed one-dimensional recurrence for the common parameter, including the effect of training both factors at each iteration.

**Proof.** At the initial index equality is given. If the two current values agree, the right sides of their update formulas agree by substitution. This propagates equality to the next index and proves it at all times by induction. Now specialize the first update at the requested time using the established equality. Replace the product by the square of the common parameter and distribute the negative sign to obtain the displayed recurrence.
-/

def bDiag (h x : ℝ) := x + h*x*(1-x^2)

theorem bDiagonal (a b : ℕ → ℝ) (h : ℝ)
    (h0 : a 0 = b 0)
    (A : ∀ i, a (i+1) =
      a i - h*(a i*b i-1)*b i)
    (B : ∀ i, b (i+1) =
      b i - h*(a i*b i-1)*a i) (k : ℕ) :
    a k = b k ∧ a (k+1) = bDiag h (a k) := by
  have p : a k = b k := by
    induction k with
    | zero => exact h0
    | succ k ih => rw [A, B, ih]
  refine ⟨p, ?_⟩
  rw [A, ← p]
  unfold bDiag
  ring

/-!
The invariant is proved first inside the theorem. Only its value at the terminal index is used to derive the scalar recurrence. The proof keeps the prediction target fixed at one throughout both updates.
-/

/-!
## 18.2 Preventing an overshoot

**Theorem.** If $`0\le x\le1` and $`0\le h\le1/2`, the next diagonal value $`x^+=x+hx(1-x^2)` lies in $`[x,1]`. This gives an explicit interval of safe step sizes across the entire unit interval of starting values.

**Proof.** The increment factors as $`hx(1-x)(1+x)` with four nonnegative factors. Thus $`x^+\ge x`. To control the upper endpoint, write the new gap as

$$`1-x^+=(1-x)(1-hx(1+x)).`

Since $`x\le1` and $`1+x\le2`, the product $`hx(1+x)` is at most one. Both factors of the gap are therefore nonnegative, proving $`x^+\le1`. The factored gap handles the endpoint $`x=1` directly without canceling a factor that could vanish there.
-/

theorem bSafe (h x : ℝ) (p : 0 ≤ h)
    (q : h ≤ 1/2) (u : 0 ≤ x) (v : x ≤ 1) :
    x ≤ bDiag h x ∧ bDiag h x ≤ 1 := by
  have r : 0 ≤ 1-x := by linarith
  have s : 0 ≤ 1+x := by linarith
  have t : h*x ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left v p]
  have z : h*x*(1+x) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right t s]
  unfold bDiag
  constructor
  · linarith [mul_nonneg (mul_nonneg p u)
      (mul_nonneg r s)]
  · linarith [mul_nonneg r (sub_nonneg.mpr z)]

/-!
The two endpoint inequalities are proved separately. Each nonlinear comparison is supplied as a previously formed product of nonnegative quantities. The arithmetic tactic then rearranges the expanded products into the required bounds.
-/

/-!
## 18.3 Staying above the initial signal

**Theorem.** Let $`x` follow the diagonal recurrence at a constant step $`0\le h\le1/2`. If $`0\le x_0\le1`, then $`x_0\le x_N\le1` for every finite horizon. This time-uniform lower bound will supply a single contraction coefficient valid along the whole path.

**Proof.** Induct over the horizon. At time zero the lower bound is equality and the upper bound is the premise on the initial signal. Given the two bounds at index $`k`, transitivity with $`x_0\ge0` places $`x_k` in the unit interval. Apply the safe-step theorem at this point. The new value lies between $`x_k` and one. Transitivity of the lower comparisons gives the original lower bound once again. This closes the induction without estimating a sum of step errors.
-/

theorem bBasin (x : ℕ → ℝ) (h : ℝ)
    (p : 0 ≤ h) (q : h ≤ 1/2)
    (u : 0 ≤ x 0) (v : x 0 ≤ 1)
    (H : ∀ i, x (i+1) = bDiag h (x i))
    (N : ℕ) : x 0 ≤ x N ∧ x N ≤ 1 := by
  induction N with
  | zero => exact ⟨le_rfl, v⟩
  | succ k ih =>
    have s := bSafe h (x k) p q
      (u.trans ih.1) ih.2
    rw [H]
    exact ⟨ih.1.trans s.1, s.2⟩

/-!
The induction hypothesis packages a lower and an upper bound. The successor proof uses the former twice, first to enter the domain of the single-step theorem and then to recover the same lower endpoint.
-/

/-!
## 18.4 Initialization enters the exponent

**Theorem.** Under the preceding hypotheses the diagonal training path satisfies

$$`1-x_N\le(1-hx_0)^N(1-x_0).`

The estimate tracks the gap in the parameter itself. The initial scale appears inside the multiplier, so a very weak signal receives a correspondingly weak rate certificate.

**Proof.** The safe interval implies $`x_k+x_k^2\ge x_0` and $`1-x_k\ge0`. Multiplying the first comparison by $`h(1-x_k)` preserves order. In the exact gap factorization this gives $`1-x_{k+1}\le(1-hx_0)(1-x_k)`. The common multiplier is nonnegative by the upper bounds on the step and initial value. Use induction to multiply the prefix estimate by that factor. The base case uses the zeroth power and the successor case adds exactly one power.
-/

theorem bSignal (x : ℕ → ℝ) (h : ℝ)
    (p : 0 ≤ h) (q : h ≤ 1/2)
    (u : 0 ≤ x 0) (v : x 0 ≤ 1)
    (H : ∀ i, x (i+1) = bDiag h (x i))
    (N : ℕ) :
    1-x N ≤ (1-h*x 0)^N * (1-x 0) := by
  have t : 0 ≤ 1-h*x 0 := by
    linarith [mul_le_mul_of_nonneg_left v p]
  induction N with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b⟩ := bBasin x h p q u v H k
    have c : x 0 ≤ x k + (x k)^2 := by
      linarith [sq_nonneg (x k)]
    have d := mul_le_mul_of_nonneg_left c
      (mul_nonneg p (sub_nonneg.mpr b))
    rw [H, pow_succ]
    unfold bDiag
    linarith [mul_le_mul_of_nonneg_left ih t]

/-!
The proof calls the earlier basin result at the current iteration. It forms a weighted lower bound on the sensitivity, then uses the nonnegative multiplier to extend the inductive gap estimate. All powers remain indexed by natural numbers.
-/

/-!
## 18.5 Equal lengths and the wrong sign

**Exercise.** Start instead with $`b_0=-a_0` and retain the simultaneous update at any real step size. Show that the squared prediction error against target one is at least one throughout training. No assumption on the magnitudes of the factors is needed.

**Solution.** Suppose $`b_k=-a_k`. Insert that equality in both updates. The second updated value becomes the negative of the first because the same product residual multiplies two factors of opposite sign. Induction from initialization therefore maintains $`b_k=-a_k` for all indices. At the requested horizon the prediction is $`-a_N^2`. Its squared error against one is $`1+2a_N^2+a_N^4`. The two terms added to one are nonnegative squares, proving the bound. This trajectory has the prescribed equality of magnitudes at every step.
-/

theorem bWrongSign (a b : ℕ → ℝ) (h : ℝ)
    (h0 : b 0 = -a 0)
    (A : ∀ i, a (i+1) =
      a i - h*(a i*b i-1)*b i)
    (B : ∀ i, b (i+1) =
      b i - h*(a i*b i-1)*a i) (N : ℕ) :
    1 ≤ (a N*b N-1)^2 := by
  have p : b N = -a N := by
    induction N with
    | zero => exact h0
    | succ k ih =>
      rw [A, B, ih]
      ring
  rw [p]
  linarith [sq_nonneg (a N), sq_nonneg ((a N)^2)]

/-!
The proof first isolates a signed invariant. The closing comparison uses the square of the coordinate and the square of that square. This avoids relying on interval estimates developed for the other diagonal.
-/

/-!
# 19. Depth as a product of trainable weights

In a scalar network without offsets, depth controls how many factors must cooperate to produce a prediction. Consider a list of independent real parameters and the scalar product they represent. We will compare the response to scaling the entire list with its sensitivity to changing each parameter separately. The notation keeps repeated numerical values at distinct parameter sites.

The distinction between a prediction and the parameterization that produces it is central in [Implicit Bias of Gradient Descent on Linear Convolutional Networks](https://arxiv.org/abs/1806.00468) by Gunasekar and colleagues. We investigate a finite algebraic aspect of that distinction. Our proof tracks both the degree of homogeneity and the individual first-order coefficients of an arbitrary scalar chain.
-/

/-!
## 19.1 Homogeneity without dividing by a weight

**Theorem.** Write $`P(L)` for the product of all weights in a list $`L`, with the empty list representing gain one. If every site is scaled by $`c`, the prediction becomes $`c^{|L|}P(L)`, including when some weight or the scaling factor vanishes.

**Proof.** At depth zero both products are one and the exponent is zero. For a list with first weight $`a` and tail $`T`, the scaled first weight contributes $`ca`. Apply the induction hypothesis to the tail to get $`c^{|T|}P(T)`. Rearrange the real factors. One additional copy of $`c` raises the exponent by one, and $`aP(T)` is the product of the original list. This establishes the formula without any cancellation by a parameter.
-/

def bProduct : List ℝ → ℝ
  | [] => 1
  | a :: L => a * bProduct L

theorem bHomogeneous (L : List ℝ) (c : ℝ) :
    bProduct (L.map (fun a => c*a)) =
      c^L.length * bProduct L := by
  induction L with
  | nil => simp [bProduct]
  | cons a L ih =>
    rw [List.map_cons, bProduct, ih,
      List.length_cons, pow_succ, bProduct]
    ring

/-!
The recursive product is kept separate from the standard library product to expose exactly one layer per rewrite. Mapping a scalar multiplication preserves the order of parameter sites, including repeated values.
-/

/-!
## 19.2 One coefficient per parameter

**Theorem.** Define the response list $`C` recursively. The empty chain has no coefficients. For $`a` followed by $`T`, put $`P(T)` first, followed by $`a` times every coefficient of $`C(T)`. The length of $`C(L)` is $`|L|`, and its product with the corresponding weights, summed over sites, equals $`|L|P(L)`.

**Proof.** Use a recursive pairing that multiplies corresponding heads and continues on both tails. Mapping multiplication by $`a` onto one side multiplies the whole pairing by $`a`, by distributivity and induction. For the full list, the first contribution is $`aP(T)`. The tail contributes $`a|T|P(T)` by induction. Addition gives the asserted degree factor. The length statement follows by adjoining the head and preserving length under mapping.
-/

def bCoeff : List ℝ → List ℝ
  | [] => []
  | a :: L =>
    bProduct L :: (bCoeff L).map (fun x => a*x)

def bPair : List ℝ → List ℝ → ℝ
  | a :: L, b :: M => a*b + bPair L M
  | _, _ => 0

theorem bEuler (L : List ℝ) :
    (bCoeff L).length = L.length ∧
    bPair L (bCoeff L) = L.length * bProduct L := by
  have f (a : ℝ) (X Y : List ℝ) :
      bPair X (Y.map (fun t => a*t)) =
        a*bPair X Y := by
    induction X generalizing Y with
    | nil => simp [bPair]
    | cons x X ih =>
      cases Y with
      | nil => simp [bPair]
      | cons y Y =>
        rw [List.map_cons, bPair, bPair, ih]
        ring
  induction L with
  | nil => simp [bCoeff, bPair]
  | cons a L ih =>
    constructor
    · rw [bCoeff, List.length_cons, List.length_map,
        ih.1, List.length_cons]
    · rw [bCoeff, bPair, f, ih.2, List.length_cons,
        Nat.cast_succ, bProduct]
      ring

/-!
The local proof of the mapping rule allows different list lengths. The outer induction then uses equal lengths for the actual weights and coefficients. The two goals track alignment and the weighted sum simultaneously.
-/

/-!
## 19.3 A finite change at any site

**Theorem.** For a list with prefix $`L`, distinguished weight $`a` and suffix $`R`, replacing $`a` by $`a+t` changes the product by exactly

$$`t P(L)P(R).`

The coefficient depends on both sides of the selected site. In particular the formula remains meaningful for a site initialized at zero, where a rule based on division by its value would be unusable.

**Proof.** Induct on the prefix. With no preceding weights the change is $`(a+t)P(R)-aP(R)=tP(R)`. For a nonempty prefix with first weight $`b`, both the new and old predictions carry the same leading factor. Factor it out of their difference. The shorter-prefix identity supplies the remaining change. Multiplication by $`b` restores precisely the full prefix product in the formula.
-/

theorem bOneSite (L R : List ℝ) (a t : ℝ) :
    bProduct (L ++ ((a+t) :: R)) -
    bProduct (L ++ (a :: R)) =
      t * bProduct L * bProduct R := by
  induction L with
  | nil =>
    rw [List.nil_append, List.nil_append,
      bProduct, bProduct, bProduct]
    ring
  | cons b L ih =>
    rw [List.cons_append, List.cons_append,
      bProduct, bProduct, ← mul_sub, ih, bProduct]
    ring

/-!
Appending the distinguished site and suffix to a variable prefix makes induction follow the path to the changed weight. The factor common to two predictions is removed by distributivity, which is valid even at zero.
-/

/-!
## 19.4 Sensitivity at an equal initialization

**Theorem.** A list of $`k+1` independent weights all initialized at the number $`a` has response list consisting of $`k+1` copies of $`a^k`. Here equality of values does not tie the parameters. A change at one selected site holds the other sites fixed.

**Proof.** First observe by induction that a list of $`k` copies of $`a` has product $`a^k`, starting with the empty product. For one weight the coefficient list contains only one. To extend a chain, the new leading coefficient is the product of the entire old chain. The remaining coefficients are the previous ones multiplied by $`a`. By induction that multiplication advances each old power by one, making all coefficients equal to the new leading value.
-/

theorem bEqualSites (k : ℕ) (a : ℝ) :
    bCoeff (List.replicate (k+1) a) =
      List.replicate (k+1) (a^k) := by
  have h (j : ℕ) :
      bProduct (List.replicate j a) = a^j := by
    induction j with
    | zero => simp [bProduct]
    | succ j ih =>
      rw [List.replicate_succ, bProduct,
        ih, pow_succ']
  induction k with
  | zero => simp [bCoeff, bProduct]
  | succ k ih =>
    rw [List.replicate_succ, bCoeff, h, ih,
      List.map_replicate, ← pow_succ']
    rw [← List.replicate_succ]

/-!
The initialization uses a list of independent slots filled with the same real number. Replication preserves that distinction in the coefficient list. A supplementary product identity supplies the new head at each induction step.
-/

/-!
## 19.5 A stationary chain at positive loss

**Exercise.** Put two zero weights at the front of an otherwise arbitrary chain. Show that its response list vanishes at every site, while its squared prediction error against target one equals one. Express the vanishing claim without indexing into the tail.

**Solution.** The first coefficient is the product of the remaining chain. Its leading zero makes that product zero. Every later coefficient is obtained by scaling a shorter response list by the outer zero, so they all vanish regardless of their previous values. Mapping multiplication by zero over a list gives a repeated zero of the same length, by induction. Use the length formula for the shorter response list to count the sites. Finally the original prediction itself has a leading zero, giving squared error one.
-/

theorem bDead (L : List ℝ) :
    bCoeff (0 :: 0 :: L) =
      List.replicate (L.length+2) 0 ∧
    (bProduct (0 :: 0 :: L) - 1)^2 = 1 := by
  have h (X : List ℝ) :
      X.map (fun x => 0*x) =
        List.replicate X.length 0 := by
    induction X with
    | nil => rfl
    | cons x X ih =>
      rw [List.map_cons, zero_mul, ih,
        List.length_cons, List.replicate_succ]
  constructor
  · rw [bCoeff, h, (bEuler (0 :: L)).1,
      List.length_cons, bProduct, zero_mul]
    rw [← List.replicate_succ]
  · norm_num [bProduct]

/-!
The proof obtains a whole list of zeros, including the length information needed for alignment with the original chain. The loss is evaluated independently of any optimization rule. Only the target value one is specialized.
-/

/-!
# 20. A margin controls the number of mistakes

Which statements about classification can be certified without following the entire parameter path to a limit? The directional convergence studied by Soudry and colleagues in [The Implicit Bias of Gradient Descent on Separable Data](https://arxiv.org/abs/1710.10345) provides one research perspective on this question. Here we prove a finite mistake bound for additive perceptron updates.

Fold the binary label into each feature vector so that a correct strict classification has positive score. Index the data stream by mistakes alone, counting ties as mistakes. With $`w_0=0`, write $`x_k` for the signed example of mistake $`k` and $`w_{k+1}=w_k+x_k`. We track progress toward a fixed separator and growth of the squared parameter length.
-/

/-!
## 20.1 The cost of one mistake

**Theorem.** Suppose a signed example $`x` has nonpositive score $`\langle x,w\rangle` and $`Q(x)\le B`. The additive update satisfies

$$`Q(w+x)\le Q(w)+B.`

The cost $`B` concerns the example energy, independent of the dimension. The nonpositive score hypothesis includes a tie at the boundary, including the initial score of a zero classifier.

**Proof.** Apply the exact displacement formula for energy with direction $`x` and scalar step one. It gives $`Q(w)+2\langle x,w\rangle+Q(x)`. The middle term is nonpositive on a mistake. Omitting it can therefore only increase the resulting expression. The remaining example energy is bounded above by $`B`. Substitution proves the estimate, preserving the original energy as the quantity carried from one update to the next.
-/

theorem bMistake {n : ℕ}
    (w x : Fin n → ℝ) (B : ℝ)
    (score : bDot x w ≤ 0) (size : bQ x ≤ B) :
    bQ (fun j => w j + x j) ≤ bQ w + B := by
  have h := bEnergy w x 1
  have e : (fun j => w j + 1*x j) =
      (fun j => w j + x j) := by
    funext j
    rw [one_mul]
  rw [e] at h
  linarith

/-!
The pointwise identity removes multiplication by the unit step from the vector expression. The remaining inequality is a direct combination of the energy formula, the score condition and the assumed bound on the example.
-/

/-!
## 20.2 Total length after many mistakes

**Theorem.** Suppose the first $`N` updates start at zero and each uses a mistaken signed example of energy at most $`B`. Then $`Q(w_N)\le NB`. The bound applies to the selected examples in the order encountered, with repetitions allowed.

**Proof.** At zero updates the squared length of the zero vector is the sum of zero terms in every coordinate, equal to zero. For the next horizon, the prefix of length $`N` inherits both the mistake condition and the example bound. Apply the induction hypothesis to that prefix. Use the one-step cost for the final update to add at most $`B`. The resulting upper bound $`NB+B` equals $`(N+1)B`. This proves the assertion without requiring randomness or independence in the sequence of chosen examples.
-/

theorem bMistakeCost {n : ℕ}
    (w x : ℕ → Fin n → ℝ) (B : ℝ)
    (start : ∀ j, w 0 j = 0)
    (step : ∀ i, w (i+1) =
      fun j => w i j + x i j)
    (N : ℕ) (H : ∀ k, k < N →
      bDot (x k) (w k) ≤ 0 ∧ bQ (x k) ≤ B) :
    bQ (w N) ≤ N*B := by
  induction N with
  | zero => simp [bQ, bDot, start]
  | succ k ih =>
    have p := ih (fun j hj =>
      H j (Nat.lt_succ_of_lt hj))
    obtain ⟨s,t⟩ := H k (Nat.lt_succ_self k)
    have a := bMistake (w k) (x k) B s t
    rw [step, Nat.cast_succ]
    linarith

/-!
The record supplies its time restrictions as a single conjunction. The proof extracts the two premises of the one-step theorem at the final index after using the shorter restriction for the induction hypothesis.
-/

/-!
## 20.3 Progress toward a separator

**Theorem.** Let $`u` be a comparator satisfying $`\langle x_k,u\rangle\ge\gamma` for each recorded example $`k<N`. Then the additive trajectory from zero obeys

$$`\langle w_N,u\rangle\ge N\gamma.`

We have separated the comparator condition from the mistake condition. This progress inequality is valid for a sequence of additive updates determined in any manner, provided the stated margin comparisons hold.

**Proof.** The initial pairing is zero by the initial vector. At each update expand the pairing of the sum $`w_k+x_k` with $`u`. Distributing over the coordinates and then splitting the finite sum gives the previous pairing plus $`\langle x_k,u\rangle`. The comparator supplies at least $`\gamma` in the second term. Induction on the number of additions yields the required lower bound.
-/

theorem bProgress {n : ℕ}
    (w x : ℕ → Fin n → ℝ) (u : Fin n → ℝ)
    (g : ℝ) (start : ∀ j, w 0 j = 0)
    (step : ∀ i, w (i+1) =
      fun j => w i j + x i j)
    (N : ℕ) (H : ∀ k, k < N → g ≤ bDot (x k) u) :
    N*g ≤ bDot (w N) u := by
  induction N with
  | zero => simp [bDot, start]
  | succ k ih =>
    have p := ih (fun j hj =>
      H j (Nat.lt_succ_of_lt hj))
    have h : bDot (w (k+1)) u =
        bDot (w k) u + bDot (x k) u := by
      rw [step]
      simp only [bDot, add_mul, Finset.sum_add_distrib]
    rw [h, Nat.cast_succ]
    linarith [H k (Nat.lt_succ_self k)]

/-!
The time restriction concerns only the margin supplied by the comparator. The update is recorded as an equality of vectors, and the proof distributes the pairing after substituting that equality.
-/

/-!
## 20.4 A finite mistake bound

**Theorem.** Suppose $`N>0` mistakes occur with signed examples of squared length at most $`B`. Let $`u` have $`Q(u)=1` and achieve margin at least $`\gamma\ge0` on all these examples. The additive trajectory from zero satisfies

$$`N\gamma^2\le B.`

The inequality is deliberately stated without dividing by the margin. Its informative regime is a strictly positive margin.

**Proof.** Progress bounds $`\langle w_N,u\rangle` below by the nonnegative number $`N\gamma`. Square that inequality. The finite Cauchy–Schwarz inequality bounds the squared pairing above by $`Q(w_N)Q(u)=Q(w_N)`. By the mistake cost this is at most $`NB`. We obtain $`N^2\gamma^2\le NB`. Since the number of mistakes is positive, cancellation of one factor of $`N` preserves order and proves the claim.
-/

theorem bMargin {n : ℕ}
    (w x : ℕ → Fin n → ℝ) (u : Fin n → ℝ)
    (B g : ℝ) (hg : 0 ≤ g) (hu : bQ u = 1)
    (start : ∀ j, w 0 j = 0)
    (step : ∀ i, w (i+1) =
      fun j => w i j + x i j)
    (N : ℕ) (p : 0 < (N : ℝ))
    (H : ∀ k, k < N →
      bDot (x k) (w k) ≤ 0 ∧ bQ (x k) ≤ B)
    (M : ∀ k, k < N → g ≤ bDot (x k) u) :
    N*g^2 ≤ B := by
  have c := bMistakeCost w x B start step N H
  have a := bProgress w x u g start step N M
  have r : bDot (w N) u ^ 2 ≤ bQ (w N)*bQ u := by
    simpa only [bDot, bQ, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (w N) u
  rw [hu, mul_one] at r
  have t := pow_le_pow_left₀ (mul_nonneg p.le hg) a 2
  apply le_of_mul_le_mul_left _ p
  linarith

/-!
The two inductive estimates are independent inputs to the final comparison. Squaring the progress inequality explicitly uses the sign of its lower endpoint. Cauchy–Schwarz is applied to the full finite coordinate set.
-/

/-!
## 20.5 A witness against positive margin

**Exercise.** Suppose there are nonnegative coefficients $`a_i` summing to one for a finite collection of signed feature rows $`A_i`, and the weighted sum of rows is zero. Show that no comparator has strictly positive common margin on those rows. Prove the upper bound $`\gamma\le0` whenever all scores are at least $`\gamma`.

**Solution.** Multiply each score inequality by the corresponding nonnegative coefficient and add. On the lower side the weights sum to one, leaving $`\gamma`. The upper side is the pairing of the weight vector with $`Au`. Transfer the feature matrix to the weights. The resulting parameter vector is zero by the assumed relation among rows. Hence the upper side vanishes. The witness rules out the positive-margin premise before any trajectory has been generated.
-/

theorem bWitness {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ)
    (a : Fin m → ℝ) (g : ℝ)
    (pos : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    (zero : ∀ j, bGrad A a j = 0)
    (margin : ∀ i, g ≤ bMv A u i) : g ≤ 0 := by
  calc
    g = ∑ i, g*a i := by
      rw [← Finset.mul_sum, mass, mul_one]
    _ ≤ bDot (bMv A u) a := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (margin i) (pos i)
    _ = 0 := by
      rw [bAdj]
      change bDot u (bGrad A a) = 0
      simp [bDot, zero]

/-!
This argument uses normalized weights directly and never divides by an individual coefficient. The final transfer is the same adjoint identity used in backpropagation. Here its purpose is to verify a certificate of infeasibility.
-/

/-!
# 21. Risk on a finite probability space

A network's performance on its training inputs is visible to the optimizer. What permits an inference about an unseen example? The experiments in [Understanding deep learning requires rethinking generalization](https://arxiv.org/abs/1611.03530) motivate separating a learning rule's ability to fit labels from its ability to predict. In this part we work on finite spaces so that every average can be traced to individual outcomes. Depending on the chapter, an outcome might represent one labeled example, an entire training run or a choice of predictor in an ensemble. The distinction will matter whenever a predictor depends on the same data being used to estimate its risk.
-/

/-!
## 21.1 Pointwise comparisons survive averaging

Let $`\Omega` be a finite set. A law $`w` assigns nonnegative weights summing to one. For a real observable $`f` write

$$`E_w f=\sum_{i\in\Omega}w_i f(i).`

In particular, averaging a predictor's loss on a labeled example gives its risk under that example law.

**Theorem.** For any nonnegative weights, if $`f(i)\le g(i)` at every outcome, then $`E_w f\le E_w g`.

**Proof.** Fix one outcome $`i`. Multiplication by its weight preserves the inequality because that weight is nonnegative. This gives $`w_i f(i)\le w_i g(i)` even when the weight is zero. Sum these inequalities over the finite outcome space. The resulting expressions on the two sides are exactly the defined averages.
-/

section CFinite

variable {Ω I H : Type}
variable [Fintype Ω] [Fintype I] [Fintype H]

def cLaw (w : Ω → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def cMean (w f : Ω → ℝ) := ∑ i, w i * f i

theorem cMono (w f g : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    cMean w f ≤ cMean w g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-!
The law predicate records two independent pieces of evidence. Only its first component is needed for monotonicity. In later applications this separation allows unnormalized weights to be used for comparisons before a separate normalization argument.
-/

/-!
## 21.2 Calibrating a loss scale

Suppose a loss is being converted from one set of units to another by a fixed affine rule. The constant term in that rule must be counted exactly once after averaging a full probability law.

**Theorem.** For any law $`w`, observable $`f` and real constants $`a,b`,

$$`E_w(af+b)=aE_w f+b.`

**Proof.** Expand each contribution as $`w_i(af(i)+b)=a(w_if(i))+bw_i`. Sum the first and second terms separately and take the two constants outside their sums. The first sum now gives $`aE_w f`. The second is $`b` times the total weight, equal to $`b` by normalization. Adding gives the identity for either sign of the scale factor.
-/

theorem cAffine (w f : Ω → ℝ) (hw : cLaw w)
    (a b : ℝ) :
    cMean w (fun i => a*f i+b) =
      a*cMean w f + b := by
  have e (i : Ω) :
      w i * (a*f i+b) = a*(w i*f i) + b*w i := by
    ring
  unfold cMean
  simp only [e, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hw.2, mul_one]

/-!
The first equality is a local distributive calculation, independent of the law. The sum rewrites collect terms only after this calculation. The final line displays the exact point where normalization enters the proof.
-/

/-!
## 21.3 Moving a finite sum through risk

For a family $`X_i` of observables indexed by a finite set $`I`, consider the aggregate measured in one training run. Its average can often be found more easily by analyzing one index at a time.

**Theorem.** For arbitrary real weights,

$$`E_w\left(\sum_{i\in I}X_i\right)=\sum_{i\in I}E_w X_i.`

**Proof.** At outcome $`s`, distribute $`w_s` across the inner sum over indices. This gives a double sum of $`w_s X_i(s)` with $`s` as the outer variable. Reorder this finite rectangle of terms so the index $`i` comes first. Each inner sum is now exactly $`E_w X_i`. The calculation requires no relation of independence among the observables.
-/

theorem cSum (w : Ω → ℝ) (X : I → Ω → ℝ) :
    cMean w (fun s => ∑ i, X i s) =
      ∑ i, cMean w (X i) := by
  change (∑ s, w s * ∑ i, X i s) =
    ∑ i, ∑ s, w s * X i s
  calc
    _ = ∑ s, ∑ i, w s * X i s := by
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ s, w s * X i s := by
      rw [Finset.sum_comm]

/-!
The displayed sums in the intermediate goal expose both index types. Finite sum commutation acts only after multiplication has been distributed, so each entry in the rectangle already carries its outcome weight.
-/

/-!
## 21.4 Comparing two predictors on paired data

When two trained predictors are evaluated on the same test set, it is natural to record the loss difference separately on each example. Paired evaluation keeps a common law on the two lists of outcomes.

**Theorem.** For real observables $`f,g` on the same finite space and any weights,

$$`E_w(f-g)=E_w f-E_w g.`

**Proof.** At each outcome multiply the difference by its weight. By distributivity this equals the first weighted loss minus the second weighted loss. Taking the finite sum and collecting the positive and negative terms separately gives the two averages in the displayed order. The identity is valid even if the individual losses have opposite signs or are strongly dependent across the pair.
-/

theorem cDiff (w f g : Ω → ℝ) :
    cMean w (fun i => f i - g i) =
      cMean w f - cMean w g := by
  unfold cMean
  have e (i : Ω) :
      w i * (f i-g i) =
        w i*f i - w i*g i :=
    mul_sub _ _ _
  simp only [e]
  rw [Finset.sum_sub_distrib]

/-!
Writing the local identity with an explicit index ensures that the same weight multiplies both values. The distribution of the subtraction through the sum is the only operation needed after the pointwise equality.
-/

/-!
## 21.5 A second moment certificate

**Exercise.** Let $`d` be a signed prediction error and $`t>0`. Define $`B_t(d)` as the weight of outcomes with $`|d|\ge t`. Show that $`t^2B_t(d)\le E_w(d^2)` for nonnegative weights.

**Solution.** Write the event as an indicator whose value is one on a violation and zero elsewhere. At a violation, squaring $`t\le|d|` gives $`t^2\le d^2`. Outside the event the squared threshold times the indicator is zero and is still bounded by $`d^2`. Multiply by the nonnegative weights and sum, bringing the constant threshold factor outside the event average. This proves the certificate while including equality at the threshold among the violations.
-/

def cBad (w d : Ω → ℝ) (t : ℝ) :=
  cMean w (fun s => if t ≤ |d s| then 1 else 0)

theorem cSecond (w d : Ω → ℝ) (hw : ∀ s, 0 ≤ w s)
    (t : ℝ) (ht : 0 < t) :
    t^2*cBad w d t ≤ cMean w (fun s => (d s)^2) := by
  unfold cBad cMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw s)
  dsimp only
  split
  · rename_i h
    have e := pow_le_pow_left₀ ht.le h 2
    rw [sq_abs] at e
    rw [mul_one]
    exact e
  · rw [mul_zero]
    exact sq_nonneg _

/-!
The inequality is kept in multiplied form. This avoids introducing a reciprocal tolerance when later combining certificates. The squaring lemma requires the smaller side to be nonnegative, which follows from positive tolerance.
-/

/-!
# 22. The price of estimating one risk

Imagine freezing a network before a test set is revealed. Repeated observations may share a source of randomness, as happens when multiple crops are taken from the same image. What property of the resulting loss vector is actually needed for a second moment argument? The empirical discussion in [Exploring Generalization in Deep Learning](https://arxiv.org/abs/1706.08947) motivates measuring a predictor outside its training sample. We will derive a finite bound from explicit pairwise hypotheses and keep the number of evaluations visible. Each outcome $`s` represents an entire run, and $`X_i(s)` denotes the loss at its $`i`th observation. The index set $`I` is finite with size $`n`.
-/

/-!
## 22.1 Bounding the noise of one observation

Assume $`0\le X\le1` everywhere and let its average loss be $`\mu=E_w X`. We seek a bound independent of the network's unknown true risk.

**Theorem.** Under a probability law $`w`,

$$`E_w[(X-\mu)^2]\le 1/4.`

**Proof.** Since $`X(1-X)\ge0`, we have $`X^2\le X` pointwise. Expand the centered square and replace $`X^2` by its upper bound. This gives $`(X-\mu)^2\le(1-2\mu)X+\mu^2`. Monotonicity and the affine averaging identity bound its average by $`(1-2\mu)\mu+\mu^2=\mu-\mu^2`. The difference between one quarter and this final quantity is $`(\mu-1/2)^2`, which is nonnegative. The argument makes no assumptions on the shape of the loss distribution within its range.
-/

theorem cUnitVariance (w X : Ω → ℝ) (hw : cLaw w)
    (μ : ℝ) (hμ : cMean w X = μ)
    (h : ∀ s, 0 ≤ X s ∧ X s ≤ 1) :
    cMean w (fun s => (X s-μ)^2) ≤ 1/4 := by
  have e := cMono w (fun s => (X s-μ)^2)
    (fun s => (1-2*μ)*X s + μ^2) hw.1 (by
      intro s
      have p := mul_nonneg (h s).1
        (sub_nonneg.mpr (h s).2)
      linarith)
  rw [cAffine w X hw, hμ] at e
  linarith [sq_nonneg (μ-1/2)]

/-!
The auxiliary observable is affine in the random quantity even though its coefficients involve the mean. Supplying the mean as a separate scalar makes the final replacement explicit and keeps the sign of the slope unrestricted.
-/

/-!
## 22.2 A double sum of correlations

Let $`D_i` be errors measured relative to a reference value. Before imposing any independence or centering condition we can see the complete set of interactions appearing in the squared error of their sum.

**Theorem.** For any finite error vector and real weights,

$$`E_w[(\sum_i D_i)^2]=\sum_i\sum_j E_w[D_i D_j].`

**Proof.** At each outcome write the square as the product of the sum with itself. Distribute the first sum over the second factor and then distribute the inner multiplication over the second sum. The resulting ordered double sum includes both orders of each distinct pair. Pass each finite sum through the average, first the outer index and then the inner one. This gives the asserted expansion.
-/

theorem cPairs (w : Ω → ℝ) (D : I → Ω → ℝ) :
    cMean w (fun s => (∑ i, D i s)^2) =
      ∑ i, ∑ j, cMean w (fun s => D i s*D j s) := by
  have e (s : Ω) : (∑ i, D i s)^2 =
      ∑ i, ∑ j, D i s * D j s := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [e]
  rw [cSum w (fun i s => ∑ j, D i s * D j s)]
  apply Finset.sum_congr rfl
  intro i _
  exact cSum w (fun j s => D i s * D j s)

/-!
The order of distribution in the pointwise equality fixes which index is outermost. The two uses of the averaging lemma then follow that order, with a separate sum congruence to operate inside the outer index.
-/

/-!
## 22.3 Removing the cross terms

Suppose $`E_w[D_iD_j]=0` whenever $`i\ne j`. This orthogonality is the precise off-diagonal condition we will use. Let $`v` bound each $`E_w[D_i^2]` from above.

**Theorem.** With $`n=|I|`, the aggregate obeys

$$`E_w[(\sum_i D_i)^2]\le nv.`

**Proof.** Expand the square using the ordered correlation formula. Fix a row $`i` of that double sum. Every term with column $`j\ne i` vanishes by the hypothesis. The only remaining term, in column $`i`, is the average of $`D_i^2` and is at most $`v`. Summing this bound over the $`n` rows gives the claimed result. The diagonal argument does not require identical distributions of the errors.
-/

theorem cAggregate (w : Ω → ℝ) (D : I → Ω → ℝ)
    (v : ℝ)
    (diag : ∀ i, cMean w (fun s => (D i s)^2) ≤ v)
    (off : ∀ i j, i ≠ j →
      cMean w (fun s => D i s*D j s) = 0) :
    cMean w (fun s => (∑ i, D i s)^2) ≤
      (Fintype.card I : ℝ)*v := by
  classical
  rw [cPairs]
  calc
    _ ≤ ∑ _i : I, v := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_eq_single i]
      · simpa only [pow_two] using diag i
      · intro j _ h
        exact off i j (Ne.symm h)
      · simp
    _ = _ := by simp

/-!
The finite sum lemma requests a proof that every other column vanishes and a proof handling absence of the selected index. Absence is impossible for the universal finite set. The inequality on indices arrives in reversed order.
-/

/-!
## 22.4 Dividing by the sample size

For a prescribed positive real $`n` equal to the cardinality of the observation set, define the normalized discrepancy $`Z(s)=\sum_i D_i(s)/n`. We want an explicit bound in units of the average loss.

**Theorem.** Under the diagonal bound $`v` and off-diagonal orthogonality from the preceding result, and for a law $`w`,

$$`E_w[Z^2]\le v/n.`

**Proof.** Squaring the normalized sum places $`n^2` in the denominator. This positive constant is common to all outcomes, so the weighted average of the scaled squares is the aggregate second moment divided by $`n^2`. Its numerator is bounded by $`nv`. Divide by the positive denominator and cancel one factor $`n`, obtaining $`v/n`.
-/

def cAverage (D : I → Ω → ℝ) (n : ℝ) (s : Ω) :=
  (∑ i, D i s)/n

theorem cMeanError (w : Ω → ℝ) (D : I → Ω → ℝ)
    (n v : ℝ) (hn : 0 < n)
    (size : (Fintype.card I : ℝ) = n)
    (diag : ∀ i, cMean w (fun s => (D i s)^2) ≤ v)
    (off : ∀ i j, i ≠ j →
      cMean w (fun s => D i s*D j s) = 0) :
    cMean w (fun s => (cAverage D n s)^2) ≤ v/n := by
  have e := cAggregate w D v diag off
  rw [size] at e
  unfold cAverage cMean
  simp only [div_pow, ← mul_div_assoc,
    ← Finset.sum_div]
  calc
    _ ≤ n*v/n^2 := div_le_div_of_nonneg_right e
      (sq_nonneg _)
    _ = v/n := by field_simp

/-!
The formal argument derives the scaling by moving a constant denominator outside a finite sum. It does not require any additional property of the weights once the diagonal and off-diagonal hypotheses have already been supplied.
-/

/-!
## 22.5 A fixed predictor on a test set

**Exercise.** Suppose all $`X_i` lie in $`[0,1]`, with common mean $`\mu`. Let $`D_i=X_i-\mu` and assume distinct centered losses have zero average product. Show for $`t>0` and $`n=|I|>0` that

$$`t^2 B_t(Z)\le \frac{1}{4n},\qquad Z=\frac{\sum_i D_i}{n}.`

**Solution.** Apply the unit variance bound to each loss separately. This supplies the common diagonal bound $`1/4`. The centered product assumption supplies the off-diagonal identities, so the normalized second moment is at most $`(1/4)/n`. The second moment certificate now bounds the threshold squared times the probability of a violation by this same quantity. Combining the two denominator factors gives the stated form.
-/

theorem cFixed (w : Ω → ℝ) (X : I → Ω → ℝ)
    (hw : cLaw w) (n μ t : ℝ)
    (hn : 0 < n) (ht : 0 < t)
    (size : (Fintype.card I : ℝ) = n)
    (span : ∀ i s, 0 ≤ X i s ∧ X i s ≤ 1)
    (mean : ∀ i, cMean w (X i) = μ)
    (off : ∀ i j, i ≠ j →
      cMean w (fun s => (X i s-μ)*(X j s-μ)) = 0) :
    t^2*cBad w
      (cAverage (fun i s => X i s-μ) n) t ≤
        1/(4*n) := by
  let D := fun i s => X i s-μ
  have e := cMeanError w D n (1/4) hn size
    (fun i => cUnitVariance w (X i) hw μ
      (mean i) (span i)) off
  refine (cSecond w (cAverage D n) hw.1 t ht).trans ?_
  exact e.trans_eq (by field_simp)

/-!
The theorem explicitly quantifies over a finite family of observations on one common space. Its off-diagonal hypothesis concerns their joint behavior on that space. The proof uses no probabilistic independence library or unstated sampling assumption.
-/

/-!
# 23. Selection after seeing the data

The test-set calculation concerned a fixed predictor. A training procedure can inspect the entire sample before returning its network, perhaps after comparing many architectures or stopping times. A study of the limits of uniform arguments appears in [Uniform convergence may be unable to explain generalization in deep learning](https://arxiv.org/abs/1902.04742). We will quantify the cost for a finite candidate set $`H`. In this chapter the underlying outcome $`s` includes everything the selector observes. For candidate $`h`, let $`D_h(s)` be its discrepancy, possibly the difference between observed and population risk. We allow arbitrary dependence across candidates and any rule for choosing among them.
-/

/-!
## 23.1 Paying for a selected discrepancy

Let $`a(s)` choose a candidate in $`H` for each possible training run. To describe the price of that freedom, form an envelope from the squared discrepancies of all candidates on the same run.

**Theorem.** With nonnegative weights,

$$`E_w[D_{a(s)}(s)^2]\le\sum_{h\in H}E_w[D_h^2].`

**Proof.** Fix one outcome $`s`. The sum of squares over $`H` includes the square at $`a(s)` and all the other summands are nonnegative. Hence the selected square is bounded by this sum pointwise. Average the inequality by monotonicity and move the finite sum through the expectation. Selection may change with $`s` because the first comparison was made separately on every run.
-/

theorem cEnvelope (w : Ω → ℝ) (D : H → Ω → ℝ)
    (a : Ω → H) (hw : ∀ s, 0 ≤ w s) :
    cMean w (fun s => (D (a s) s)^2) ≤
      ∑ h, cMean w (fun s => (D h s)^2) := by
  rw [← cSum w (fun h s => (D h s)^2)]
  apply cMono _ _ _ hw
  intro s
  exact Finset.single_le_sum
    (f := fun h => (D h s)^2)
    (fun h _ => sq_nonneg (D h s))
    (Finset.mem_univ (a s))

/-!
The selected index is introduced only after the outcome has been fixed. Membership in the universal candidate set supplies the single term needed for the comparison. The proof never interchanges a data-dependent index with an expectation.
-/

/-!
## 23.2 A finite selection bound

Assume we have a common second moment bound $`q` for every fixed candidate. The selected candidate need not obey that same bound. We can nevertheless control how often its discrepancy exceeds a prescribed level.

**Theorem.** For any selector $`a`, any $`t>0` and nonnegative weights,

$$`t^2 B_t(D_{a(s)}(s))\le |H|q.`

**Proof.** Apply the second moment certificate to the single observable that takes the selected discrepancy at each outcome. Its second moment is bounded by the sum of the individual second moments by the envelope theorem. Replace each of the $`|H|` terms by $`q` using the hypothesis for that fixed candidate. The sum of these equal upper bounds gives the required factor.
-/

theorem cSelection (w : Ω → ℝ) (D : H → Ω → ℝ)
    (a : Ω → H) (hw : ∀ s, 0 ≤ w s)
    (q t : ℝ) (ht : 0 < t)
    (e : ∀ h, cMean w (fun s => (D h s)^2) ≤ q) :
    t^2*cBad w (fun s => D (a s) s) t ≤
      (Fintype.card H : ℝ)*q := by
  refine (cSecond w _ hw t ht).trans ?_
  refine (cEnvelope w D a hw).trans ?_
  calc
    _ ≤ ∑ _h : H, q :=
      Finset.sum_le_sum (fun h _ => e h)
    _ = _ := by simp

/-!
The selected discrepancy appears inside a single event. Bounding that event directly avoids any assumption that the selector maximizes a discrepancy. In particular the quantification includes choices made for reasons unrelated to validation loss.
-/

/-!
## 23.3 Comparing empirical and population tasks

Let $`A(h)` denote observed risk on one sample and $`R(h)` population risk. A training procedure achieves an empirical comparison up to tolerance $`\eta` if $`A(a)\le A(b)+\eta` against a chosen competitor $`b`.

**Theorem.** Under this comparison, if $`|A(a)-R(a)|<t` and $`|A(b)-R(b)|<t`, then

$$`R(a)-R(b)<2t+\eta.`

**Proof.** Insert the two empirical risks between the population risks. The discrepancy from $`R(a)` to $`A(a)` is strictly below $`t` by the lower side of the first absolute bound. The empirical difference is at most $`\eta`. The return from $`A(b)` to $`R(b)` costs strictly below $`t` by the upper side of the second bound. Adding gives the claim.
-/

omit [Fintype H] in
theorem cCompare (A R : H → ℝ) (a b : H)
    (t η : ℝ) (fit : A a ≤ A b + η)
    (ha : |A a-R a| < t)
    (hb : |A b-R b| < t) :
    R a-R b < 2*t+η := by
  have l := (abs_lt.mp ha).1
  have u := (abs_lt.mp hb).2
  calc
    R a-R b = (R a-A a) + (A a-A b) +
      (A b-R b) := by ring
    _ < 2*t+η := by linarith

/-!
Only two directions of the absolute error estimates are used. Displaying the telescoping calculation before calling linear arithmetic identifies the contribution from each predictor and the distinct contribution from optimization.
-/

/-!
## 23.4 A risk bound for approximate training

Allow both candidates $`a(s),b(s)` to depend on the outcome. Suppose $`A_s(a(s))\le A_s(b(s))+\eta` always, and each fixed discrepancy $`A_s(h)-R(h)` has second moment at most $`q`.

**Theorem.** Under a law $`w` and $`t>0`, the mass of runs with $`R(a(s))-R(b(s))\ge2t+\eta`, multiplied by $`t^2`, is at most $`|H|q`.

**Proof.** Construct a selector that returns $`a(s)` when its discrepancy has magnitude at least $`t`, and otherwise returns $`b(s)`. On a run violating the population guarantee, the two discrepancies cannot both be below $`t` by the comparison result. Hence the constructed selector always has a large discrepancy on those runs. Bound the event by the selector's event and use the finite selection theorem.
-/

theorem cERM (w : Ω → ℝ) (hw : cLaw w)
    (A : Ω → H → ℝ) (R : H → ℝ) (a b : Ω → H)
    (η q t : ℝ) (ht : 0 < t)
    (fit : ∀ s, A s (a s) ≤ A s (b s)+η)
    (e : ∀ h, cMean w (fun s => (A s h-R h)^2) ≤ q) :
    t^2*cMean w (fun s =>
      if 2*t+η ≤ R (a s)-R (b s) then 1 else 0) ≤
        (Fintype.card H : ℝ)*q := by
  let D := fun h s => A s h-R h
  let p := fun s =>
    if t ≤ |D (a s) s| then a s else b s
  refine le_trans ?_ (cSelection w D p hw.1 q t ht e)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  unfold cBad
  apply cMono _ _ _ hw.1
  intro s
  dsimp only [p]
  split
  · rename_i v
    split
    · exact le_rfl
    · rename_i z
      have h : t ≤ |D (b s) s| := le_of_not_gt
        (fun u => (not_lt.mpr v) (cCompare _ _ _ _
          t η (fit s) (lt_of_not_ge z) u))
      rw [ite_eq_left h]
  · split
    · exact zero_le_one
    · split <;> norm_num

/-!
The intermediate selector converts two possible causes of failure into one observable. It is used only in the proof. Its value in the second branch is certified by contradiction with the deterministic comparison.
-/

/-!
## 23.5 A tight example for selection

**Exercise.** Take $`H=\Omega` with decidable equality and let $`D_h(s)` be one when $`h=s` and zero otherwise. For an arbitrary law, show that the second moment of each fixed discrepancy is $`w_h`, while selecting $`h=s` gives second moment one.

**Solution.** A fixed discrepancy is an indicator, so its square remains the same indicator. In its weighted sum all terms except the outcome $`h` vanish. The term at $`h` contributes its weight $`w_h`. For the selector that returns the observed outcome, the indicator compares each label with itself. Every term is then one before weighting. The sum is the entire probability mass, equal to one by normalization.
-/

theorem cAdaptiveExample [DecidableEq Ω]
    (w : Ω → ℝ) (hw : cLaw w)
    (D : Ω → Ω → ℝ)
    (hD : ∀ i s, D i s = if i = s then 1 else 0) :
    (∀ i, cMean w (fun s => (D i s)^2) = w i) ∧
    cMean w (fun s => (D s s)^2) = 1 := by
  constructor
  · intro i
    unfold cMean
    rw [Finset.sum_eq_single i]
    · simp [hD]
    · intro s _ hs
      simp [hD, Ne.symm hs]
    · simp
  · simpa [cMean, hD] using hw.2

/-!
The example keeps the outcome probabilities arbitrary. The equality test replaces any need for an enumeration of the finite space. Its two uses illustrate the different quantifiers in evaluating a fixed rule and a data-dependent choice.
-/

/-!
# 24. Margins that survive compression

A neural classifier often produces a real score before making a discrete prediction. For a labeled example absorb the label into the score so positive values favor the truth. What happens to classification when a weight matrix is quantized or a readout is sparsified? [A PAC-Bayesian Approach to Spectrally-Normalized Margin Bounds for Neural Networks](https://arxiv.org/abs/1707.09564) studies network perturbations and margins. Our aim here is a deterministic transfer principle that can be combined with a separate statistical certificate. We will distinguish errors in score from errors in classification and specify exactly how much extra margin a second comparison may cost.
-/

/-!
## 24.1 An error convention at ties

For a signed score $`z`, let $`L_t(z)` be one if $`z\le t` and zero otherwise. Define the margin risk $`R_w(f,t)=E_w[L_t(f)]`. This counts a zero score as an error at threshold zero.

**Theorem.** For nonnegative weights, $`t\le u` implies

$$`R_w(f,t)\le R_w(f,u).`

**Proof.** At an outcome where the score is at most $`t`, the score is also at most $`u`. Both indicators equal one there. If the score exceeds $`t`, the first indicator is zero and the second is either zero or one. This comparison holds at every point, including a score equal to either threshold. Monotonicity of the weighted average gives the stated inequality.
-/

def cLoss (t z : ℝ) : ℝ := if z ≤ t then 1 else 0

def cRisk (w f : Ω → ℝ) (t : ℝ) :=
  cMean w (fun s => cLoss t (f s))

theorem cRiskMono (w f : Ω → ℝ) (hw : ∀ s, 0 ≤ w s)
    (t u : ℝ) (h : t ≤ u) :
    cRisk w f t ≤ cRisk w f u := by
  apply cMono _ _ _ hw
  intro s
  unfold cLoss
  by_cases a : f s ≤ t
  · rw [ite_eq_left a, ite_eq_left (a.trans h)]
  rw [ite_eq_right a]
  split <;> norm_num

/-!
The threshold and score occupy different argument positions in the indicator. Keeping the comparison weak makes membership at a tie explicit. Only the monotonicity lemma for the outer weighted average requires a condition on the weights.
-/

/-!
## 24.2 Paying once for a perturbation

Suppose two score functions $`f,g` differ by at most $`\delta` on every example. A classifier using $`g` may cross a threshold even when the original score $`f` was above it. We can cover every such event by moving the original threshold.

**Theorem.** For nonnegative weights and any threshold $`t`,

$$`R_w(g,t)\le R_w(f,t+\delta).`

**Proof.** If $`g(s)\le t`, the upper side of the bound on $`|f(s)-g(s)|` gives $`f(s)\le g(s)+\delta\le t+\delta`. The indicator on the right therefore equals one whenever the one on the left does. If the left indicator is zero the comparison is automatic. Average this pointwise bound with the given weights.
-/

theorem cTransfer (w f g : Ω → ℝ)
    (hw : ∀ s, 0 ≤ w s) (t δ : ℝ)
    (near : ∀ s, |f s-g s| ≤ δ) :
    cRisk w g t ≤ cRisk w f (t+δ) := by
  apply cMono _ _ _ hw
  intro s
  unfold cLoss
  by_cases h : g s ≤ t
  · have e := (abs_le.mp (near s)).2
    have u : f s ≤ t+δ := by linarith
    rw [ite_eq_left h, ite_eq_left u]
  rw [ite_eq_right h]
  split <;> norm_num

/-!
The absolute bound has two directions, but only the upper bound for the original minus perturbed score is needed here. The proof takes the direction required by the threshold inclusion before applying linear arithmetic.
-/

/-!
## 24.3 A certificate from the last layer

Suppose two classifiers differ only in the coefficients $`a,b` of a linear readout. The labeled feature vector $`x` is shared. Write $`\langle a,x\rangle=\sum_i a_ix_i`.

**Theorem.** If $`\delta\ge0` and

$$`(\sum_i(a_i-b_i)^2)(\sum_i x_i^2)\le\delta^2,`

then $`|\langle a,x\rangle-\langle b,x\rangle|\le\delta`.

**Proof.** Bring the difference inside the finite sum and factor each term as $`(a_i-b_i)x_i`. The finite Cauchy–Schwarz inequality bounds the square of this sum by the stated product. It is therefore at most $`\delta^2`. The square of the absolute difference is the same. Both the absolute difference and the tolerance are nonnegative, so the squared comparison implies the original one.
-/

def cRead (a x : I → ℝ) := ∑ i, a i * x i

theorem cReadError (a b x : I → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : (∑ i, (a i-b i)^2) *
      (∑ i, (x i)^2) ≤ δ^2) :
    |cRead a x-cRead b x| ≤ δ := by
  have e : cRead a x-cRead b x =
      ∑ i, (a i-b i)*x i := by
    simp only [cRead, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  have h := (Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun i => a i-b i) x).trans budget
  apply abs_le.mpr
  constructor <;> nlinarith

/-!
Cauchy–Schwarz is invoked from the finite ordered algebra library on the full coordinate set. The squared budget avoids square roots in the implementation. The two final inequalities are the signed version of the desired absolute bound.
-/

/-!
## 24.4 From a compressed certificate to the original

Let $`w` be a population law and $`p` an empirical law on the same example space. Suppose $`g` is a compressed version of $`f` with pointwise score error at most $`\delta`. A statistical argument for the smaller model supplies $`R_w(g,\delta)\le R_p(g,\delta)+e`.

**Theorem.** The original predictor then satisfies

$$`R_w(f,0)\le R_p(f,2\delta)+e.`

**Proof.** Apply perturbation transfer with the roles exchanged to compare the population errors of $`f` at zero and $`g` at $`\delta`. The compressed certificate replaces the latter by its empirical counterpart plus $`e`. Now apply transfer under the empirical law in the original direction. The new threshold is $`\delta+\delta=2\delta`, giving the result.
-/

theorem cBridge (w p f g : Ω → ℝ)
    (hw : cLaw w) (hp : cLaw p) (δ e : ℝ)
    (near : ∀ s, |f s-g s| ≤ δ)
    (cert : cRisk w g δ ≤ cRisk p g δ + e) :
    cRisk w f 0 ≤ cRisk p f (2*δ) + e := by
  have rev (s : Ω) : |g s-f s| ≤ δ := by
    rw [abs_sub_comm]
    exact near s
  have a := cTransfer w g f hw.1 0 δ rev
  have b := cTransfer p f g hp.1 δ δ near
  rw [zero_add] at a
  rw [← two_mul] at b
  linarith

/-!
The compressed-model inequality is an explicit premise, so the proof separates the statistical certificate from the deterministic transfer. Reversing the score comparison for the population step uses symmetry of the absolute difference.
-/

/-!
## 24.5 Failure away from the training support

**Exercise.** Use two outcomes with population weight concentrated on the second and empirical weight concentrated on the first. Give an original and a compressed predictor agreeing on the first, with a perfect compressed certificate at threshold zero and an original population error of one.

**Solution.** Assign original scores one and minus one to the first and second outcomes, respectively. Let the compressed predictor return one on both. The observed scores agree exactly. Under either law the compressed score is strictly positive, so both compressed risks vanish. The empirical law also sees no original error. But the population law sees only the second outcome, whose original score is negative. It assigns error one to the original classifier.
-/

theorem cBlindSpot :
    ∃ w p f g : Fin 2 → ℝ, cLaw w ∧ cLaw p ∧
      f 0 = g 0 ∧ cRisk w g 0 = 0 ∧
      cRisk p g 0 = 0 ∧ cRisk p f 0 = 0 ∧
      cRisk w f 0 = 1 := by
  let w : Fin 2 → ℝ := ![0, 1]
  let p : Fin 2 → ℝ := ![1, 0]
  let f : Fin 2 → ℝ := ![1, -1]
  let g : Fin 2 → ℝ := ![1, 1]
  refine ⟨w, p, f, g, ?_, ?_, ?_⟩
  · constructor
    · intro i; fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_succ]
  · constructor
    · intro i; fin_cases i <;> norm_num [p]
    · norm_num [p, Fin.sum_univ_succ]
  · norm_num [cRisk, cMean, cLoss, w, p, f, g,
      Fin.sum_univ_succ]

/-!
The existential witnesses are explicit vectors on two points. Enumeration checks nonnegativity for each law, and finite sum reduction checks the normalization and four risks. The example makes the missing off-sample control visible in the scores themselves.
-/

/-!
# 25. Independent trials as a recursive experiment

The previous moment assumptions described an experiment through properties of its observations. Now we construct the sampling law itself, allowing an exact calculation of the chance that a predictor makes no observed errors. The role of such calculations in finite descriptions is discussed in [Compression Implies Generalization](https://arxiv.org/abs/2106.07989). Our experiment repeatedly draws one labeled example from a fixed finite law, with replacement. Rather than putting a probability on all possible lengths at once, we specify a number $`n` and compute the expectation of a function of the resulting list. The order of draws remains visible, which will be useful when we replace a training point later.
-/

/-!
## 25.1 The empty sample and the next draw

For a real statistic $`F` of a list, set $`D_0F=F([])`. Define $`D_{n+1}F` by averaging $`D_n(L\mapsto F(x::L))` over the new head $`x` with law $`w`. The symbol $`::` places one example before a list.

**Theorem.** For a probability law and constant statistic $`F(L)=c`, we have $`D_nF=c` for every sample size.

**Proof.** At size zero evaluation on the empty list returns $`c`. For the successor case fix the head. The statistic on the tail is still constant with value $`c`, so the induction hypothesis gives $`c` for its average. Averaging over the head now produces $`c` times total weight one. This proves the claim for the longer experiment.
-/

def cDraw (w : Ω → ℝ) :
    ℕ → (List Ω → ℝ) → ℝ
  | 0, F => F []
  | n+1, F =>
    cMean w (fun x => cDraw w n (fun L => F (x::L)))

theorem cDrawConst (w : Ω → ℝ) (hw : cLaw w)
    (n : ℕ) (c : ℝ) :
    cDraw w n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cDraw]
    simp only [ih, cMean, ← Finset.sum_mul, hw.2,
      one_mul]

/-!
The zero-sample convention evaluates the statistic exactly once, on a specific list. The induction step first replaces the inner experiment and then collects the remaining constant factor from the average over the head.
-/

/-!
## 25.2 Ordering two sample statistics

Suppose two procedures assign costs $`F(L)` and $`G(L)` to the same list. A deterministic guarantee comparing the two procedures should imply a corresponding comparison of their expected costs.

**Theorem.** With nonnegative weights, if $`F(L)\le G(L)` for every list, then $`D_nF\le D_nG`.

**Proof.** At zero draws use the given comparison on the empty list. At the next size, fix a head $`x`. For every remaining list $`L` the hypothesis applies to $`x::L`. By induction the corresponding two tail averages are ordered at this head. Apply monotonicity of the single-draw weighted average to those comparisons over all choices of $`x`. This is the required comparison of the two longer experiments.
-/

theorem cDrawMono (w : Ω → ℝ) (hw : ∀ s, 0 ≤ w s)
    (n : ℕ) (F G : List Ω → ℝ)
    (h : ∀ L, F L ≤ G L) :
    cDraw w n F ≤ cDraw w n G := by
  induction n generalizing F G with
  | zero => exact h []
  | succ n ih =>
    rw [cDraw, cDraw]
    apply cMono _ _ _ hw
    intro x
    apply ih
    intro L
    exact h (x::L)

/-!
The induction generalizes both statistics because fixing the head changes their arguments. The pointwise premise is stronger than a comparison only on lists of length $`n`, and all the uses below supply it directly.
-/

/-!
## 25.3 Carrying a common multiplier

A weight attached to an event may be independent of an entire remaining sample, even when it depends on a draw already observed. In that situation we can pull it outside the remaining expectation.

**Theorem.** For any real constant $`a`, weights $`w` and sample statistic $`F`,

$$`D_n(L\mapsto aF(L))=aD_nF.`

**Proof.** The empty-list evaluation satisfies the identity immediately. For one extra draw hold the head fixed and apply the induction hypothesis to the tail statistic. This puts the factor $`a` in front of the tail average. In the outer sum commute $`a` with the head weight and then distribute it outside the sum. The expression left after factoring is precisely the original longer expectation.
-/

theorem cDrawScale (w : Ω → ℝ) (n : ℕ)
    (a : ℝ) (F : List Ω → ℝ) :
    cDraw w n (fun L => a*F L) = a*cDraw w n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [cDraw, cDraw]
    unfold cMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    rw [ih (fun L => F (x::L))]
    ring

/-!
The scalar stays fixed as the induction varies the statistic. In the successor step the finite sum congruence leaves a single head weight and a single inner expectation, exactly the factors required by commutativity.
-/

/-!
## 25.4 Summing a book of candidates

For a fixed list of candidate predictors we may want to count how many satisfy a test on a random sample. Write $`F_i` for the real statistic associated with candidate $`i`, allowing indicators as a special case.

**Theorem.** For any finite index set,

$$`D_n\left(\sum_i F_i\right)=\sum_i D_nF_i.`

**Proof.** Evaluation at an empty list commutes with summation. At size $`n+1`, fix the head $`x`. Applying the induction hypothesis to the statistics $`L\mapsto F_i(x::L)` moves the sum outside each tail average. Now the single-draw expectation over $`x` averages a finite sum. Pass that sum through the average as well. Each remaining term is the recursive definition of $`D_{n+1}F_i`.
-/

theorem cDrawSum (w : Ω → ℝ) (n : ℕ)
    (F : I → List Ω → ℝ) :
    cDraw w n (fun L => ∑ i, F i L) =
      ∑ i, cDraw w n (F i) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [cDraw]
    have step (x : Ω) :=
      ih (fun i L => F i (x::L))
    simp only [step]
    exact cSum w (fun i x =>
      cDraw w n (fun L => F i (x::L)))

/-!
The local step specializes the induction hypothesis simultaneously for all candidate indices at a fixed head. The final mean identity supplies the outer commutation. The larger sample expectations on the right unfold by definition.
-/

/-!
## 25.5 Passing every observed example

**Exercise.** For a fixed score $`f` and threshold $`t`, define $`P_f(L)` by multiplying $`1-L_t(f(x))` over all observations $`x` in $`L`, starting from one on the empty list. Compute its expectation exactly under independent draws.

**Solution.** Write $`r=R_w(f,t)`. We claim $`D_nP_f=(1-r)^n`. This holds for zero observations by the empty-product convention. At a new head $`x`, pull its factor out of the expectation over the remaining list. By induction the remaining expectation is $`(1-r)^n`. The average of the head factor is the total weight one minus $`r`. Multiplying gives $`(1-r)^{n+1}`. The recursion uses the same draw law for every head independently of the preceding values.
-/

def cPass (f : Ω → ℝ) (t : ℝ) : List Ω → ℝ
  | [] => 1
  | x::L => (1-cLoss t (f x))*cPass f t L

theorem cClean (w f : Ω → ℝ) (hw : cLaw w)
    (t : ℝ) (n : ℕ) :
    cDraw w n (cPass f t) =
      (1-cRisk w f t)^n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    rw [cDraw, pow_succ]
    simp only [cPass, cDrawScale, ih]
    unfold cMean
    simp only [← mul_assoc, ← Finset.sum_mul]
    have e : (∑ x, w x * (1-cLoss t (f x))) =
        1-cRisk w f t := by
      simp only [mul_sub, mul_one,
        Finset.sum_sub_distrib, hw.2, cRisk, cMean]
    rw [e, mul_comm]

/-!
The pass indicator is defined multiplicatively. This organization lets the scale lemma remove the head factor from the tail expectation. The proof of the one-step mean uses both distributivity and the unit mass of the example law.
-/

/-!
# 26. Generalization from a finite description

A learning procedure may inspect a sample and return a network described by a short message. What must be fixed before the data arrive? Here each possible message $`h` belongs to a finite set $`H` and specifies a predetermined score function $`f_h`. The encoder may depend arbitrarily on the observed list. The distinction between choosing a message and choosing its meaning is essential in compression arguments. For deep-network motivation see [Stronger generalization bounds for deep nets via a compression approach](https://arxiv.org/abs/1802.05296). We derive a finite risk guarantee for messages that pass every observed margin test, including a version with different budgets for different messages.
-/

/-!
## 26.1 The risk is a probability

To bound the power of a passing probability we must know its base is nonnegative. We first check the range using the exact convention on ties in the margin loss.

**Theorem.** For any law $`w`, real threshold $`t` and score $`f`,

$$`0\le R_w(f,t)\le1.`

**Proof.** At each outcome the indicator is either zero or one, so it lies in the unit interval. Its product with the corresponding weight is nonnegative. Also, that product is at most the weight, since multiplying by the indicator either removes the weight or preserves it. Sum the lower bound over all outcomes to get nonnegativity. Sum the upper bound and use normalization of the weights to obtain the upper bound one.
-/

theorem cRiskRange (w f : Ω → ℝ) (hw : cLaw w)
    (t : ℝ) :
    0 ≤ cRisk w f t ∧ cRisk w f t ≤ 1 := by
  have h (s : Ω) :
      0 ≤ cLoss t (f s) ∧ cLoss t (f s) ≤ 1 := by
    unfold cLoss
    split <;> norm_num
  constructor
  · exact Finset.sum_nonneg (fun s _ =>
      mul_nonneg (hw.1 s) (h s).1)
  · refine le_trans ?_ hw.2.le
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_of_le_one_right (hw.1 s) (h s).2

/-!
The local interval statement is shared by the two finite sum inequalities. In the upper comparison the right side is first replaced by the total weight via the law's normalization component, aligning the summation domains.
-/

/-!
## 26.2 An alarm attached to a message

Fix a tolerance $`e`. For a given message ring an alarm when its population margin risk is at least $`e` and it passes every observed example. Define $`B_f(L)` as the pass product if the risk test holds and zero otherwise.

**Theorem.** On every list $`L`, this alarm takes a value in $`\{0,1\}`.

**Proof.** The empty pass product equals one. Inductively, appending a new observation at the front multiplies the previous product by one minus an indicator. When the observation fails, this factor is zero and the new product vanishes. When it passes, the factor is one and the old value is retained. Thus the product is binary. Applying the risk test either retains that value or returns zero.
-/

def cAlarm (w f : Ω → ℝ) (t e : ℝ) (L : List Ω) :=
  if e ≤ cRisk w f t then cPass f t L else 0

theorem cBinary (w f : Ω → ℝ) (t e : ℝ)
    (L : List Ω) :
    cAlarm w f t e L = 0 ∨ cAlarm w f t e L = 1 := by
  have hp : cPass f t L = 0 ∨ cPass f t L = 1 := by
    induction L with
    | nil => exact Or.inr rfl
    | cons x L ih =>
      rw [cPass]
      unfold cLoss
      split
      · left
        ring
      · rw [sub_zero, one_mul]
        exact ih
  unfold cAlarm
  split
  · exact hp
  · exact Or.inl rfl

/-!
The induction acts on the product before opening the population test. This keeps the decision about true risk independent of changes in list length and simplifies the step to a calculation with one indicator.
-/

/-!
## 26.3 The danger of a fixed message

Take any $`e\le1`, typically in the unit interval, and let the score be fixed before drawing the sample. We can bound the expectation of its alarm without knowing the actual population risk.

**Theorem.** Under $`n` independent draws,

$$`D_n B_f\le(1-e)^n.`

**Proof.** Write $`r=R_w(f,t)`. If $`r\ge e`, the alarm is the pass product, whose expectation is $`(1-r)^n` by the independent trial calculation. Since $`r\le1`, the base $`1-r` is nonnegative and at most $`1-e`. Raising to the same natural power preserves this comparison. If $`r<e`, the alarm vanishes identically. Its average is zero, which is bounded by the nonnegative power on the right.
-/

theorem cFixedAlarm (w f : Ω → ℝ) (hw : cLaw w)
    (t e : ℝ) (he : e ≤ 1) (n : ℕ) :
    cDraw w n (cAlarm w f t e) ≤ (1-e)^n := by
  by_cases h : e ≤ cRisk w f t
  · have eq : cAlarm w f t e = cPass f t := by
      funext L
      exact ite_eq_left h
    rw [eq, cClean w f hw]
    exact pow_le_pow_left₀
      (sub_nonneg.mpr (cRiskRange w f hw t).2)
      (by linarith) n
  · have eq : cAlarm w f t e = fun _ => 0 := by
      funext L
      exact ite_eq_right h
    rw [eq, cDrawConst w hw]
    exact pow_nonneg (sub_nonneg.mpr he) _

/-!
The upper bound on the tolerance suffices for this argument. The formal statement therefore also covers negative tolerances. The function equalities identify entire list statistics before invoking either the constant or the independent-pass expectation.
-/

/-!
## 26.4 Choosing a code from the sample

Assign a tolerance $`e_h\le1` to each message before observing any data. Let $`a(L)` be an arbitrary encoder. We need a guarantee even though the message that is finally tested depends on the training sample.

**Theorem.** The selected alarm satisfies

$$`D_n(B_{f_{a(L)}}(L))\le\sum_h(1-e_h)^n,`

where each alarm uses its own tolerance.

**Proof.** On any list all the alarms are nonnegative because their values are binary. The selected alarm is one of these terms, hence is dominated by their sum. Use monotonicity of the list expectation, then move the finite sum outside. Each fixed message expectation is bounded by its own power using the preceding theorem. Summing the bounds proves the result.
-/

theorem cBook (w : Ω → ℝ) (hw : cLaw w)
    (f : H → Ω → ℝ) (a : List Ω → H)
    (e : H → ℝ) (he : ∀ h, e h ≤ 1)
    (t : ℝ) (n : ℕ) :
    cDraw w n (fun L =>
      cAlarm w (f (a L)) t (e (a L)) L) ≤
        ∑ h, (1-e h)^n := by
  let B := fun h => cAlarm w (f h) t (e h)
  calc
    _ ≤ cDraw w n (fun L => ∑ h, B h L) := by
      apply cDrawMono _ hw.1
      intro L
      apply Finset.single_le_sum (f := fun h => B h L)
        _ (Finset.mem_univ (a L))
      intro i _
      rcases cBinary w (f i) t (e i) L with h | h
      · exact h.ge
      · exact zero_le_one.trans h.ge
    _ = ∑ h, cDraw w n (B h) := cDrawSum w n B
    _ ≤ _ := Finset.sum_le_sum (fun i _ =>
      cFixedAlarm w (f i) hw t (e i) (he i) n)

/-!
The local function packages each message's score and tolerance before any list is introduced. The proof then uses the encoder only to select a summand. No range restriction on the encoder beyond membership in the candidate type is needed.
-/

/-!
## 26.5 Spending a confidence budget

**Exercise.** Suppose messages receive prior weights $`p_h` forming a probability law. For a desired failure budget $`\delta`, choose tolerances $`e_h\le1` satisfying $`(1-e_h)^n\le\delta p_h`. Prove that the selected alarm has expectation at most $`\delta` for any encoder.

**Solution.** Apply the finite codebook inequality with these message-dependent tolerances. The total cost is at most the sum of $`\delta p_h` by the assumed allocation for each message. Factor out $`\delta` and use the normalization of the prior weights. The product is then $`\delta` times one, giving the promised budget. The argument requires that the messages and the assigned tolerances be specified before the sample over which the bound averages.
-/

theorem cAllocate (w : Ω → ℝ) (hw : cLaw w)
    (f : H → Ω → ℝ) (a : List Ω → H)
    (p e : H → ℝ) (hp : cLaw p) (he : ∀ h, e h ≤ 1)
    (t δ : ℝ) (n : ℕ)
    (pay : ∀ h, (1-e h)^n ≤ δ*p h) :
    cDraw w n (fun L =>
      cAlarm w (f (a L)) t (e (a L)) L) ≤ δ := by
  refine (cBook w hw f a e he t n).trans ?_
  calc
    _ ≤ ∑ h, δ*p h :=
      Finset.sum_le_sum (fun h _ => pay h)
    _ = δ := by rw [← Finset.mul_sum, hp.2, mul_one]

/-!
The prior and the example law live on different domains. Their normalization facts have the same logical shape but serve different roles. The final sum uses only the prior normalization, after the example law has already entered the codebook theorem.
-/

/-!
# 27. Generalization by replacing an example

Another way to control what training learns is to ask how much a prediction changes if we replace one example while leaving the rest of the sample fixed. This idea underlies the analysis of learning algorithms in [Train faster, generalize better](https://arxiv.org/abs/1509.01240). Our learning rule $`F` takes a list of examples and returns a function giving the loss on any evaluation example. The rule can process the list in order. We will prove an expected generalization estimate by comparing a training example with an independent replacement. The sign of the gap is population risk minus observed loss, so positive values correspond to optimistic training performance.
-/

/-!
## 27.1 Separating two sources of error

To analyze the total discrepancy on a list, we want to separate the term for the first observation from the contribution of the remaining observations. Both terms can use the predictor trained on the entire list.

**Theorem.** For any two sample statistics $`A,B`,

$$`D_n(A+B)=D_nA+D_nB.`

**Proof.** With zero draws evaluate both terms on the empty list. At the next size, fix the first example and use induction to separate the two conditional averages over the rest of the list. Each resulting term is multiplied by the same head weight. Distribute this weight over addition and split the finite sum into two sums. These are exactly the two individual expectations at size $`n+1`.
-/

theorem cDrawAdd (w : Ω → ℝ) (n : ℕ)
    (A B : List Ω → ℝ) :
    cDraw w n (fun L => A L + B L) =
      cDraw w n A + cDraw w n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    rw [cDraw, cDraw, cDraw]
    have e (x : Ω) :=
      ih (fun L => A (x::L)) (fun L => B (x::L))
    simp only [e, cMean, mul_add,
      Finset.sum_add_distrib]

/-!
The two conditional statistics share a head, so no independence between the statistics is assumed. The induction allows their arguments to change together and leaves distributivity over a single finite sum as the final step.
-/

/-!
## 27.2 Moving a fresh example past the sample

Let $`U(x,L)` be any function of a fresh example and a list. Sometimes it is easier to analyze the fresh example with the list fixed. At other times it is easier to keep the fresh value constant during induction.

**Theorem.** For our independently sampled list,

$$`D_n(L\mapsto E_x U(x,L))=E_x[D_n(U(x,\cdot))],`

where $`x` also has weights $`w`.

**Proof.** Expand the expectation over $`x` on the left as a finite sum with coefficients $`w_x`. Commute that finite sum with the list average. For each fixed $`x`, the weight is constant over the remaining sample, so pull it outside the list average. Collecting the weighted terms gives the expectation on the right.
-/

theorem cExchange (w : Ω → ℝ) (n : ℕ)
    (U : Ω → List Ω → ℝ) :
    cDraw w n (fun L =>
      cMean w (fun x => U x L)) =
      cMean w (fun x => cDraw w n (U x)) := by
  unfold cMean
  rw [cDrawSum w n (fun x L => w x * U x L)]
  apply Finset.sum_congr rfl
  intro x _
  exact cDrawScale w n (w x) (U x)

/-!
The type of the fresh example equals the type of a list element. The proof keeps their roles separate by fixing the example before invoking the scale identity on the distribution of the list.
-/

/-!
## 27.3 Swapping the evaluation point

Fix the rest of the training list and let $`U(x,y)` denote the loss on $`y` when the first example was $`x`. Suppose $`U(x,y)\le U(y,y)+\beta` for all $`x,y`.

**Theorem.** Under a law $`w` for both draws,

$$`E_x[E_y U(x,y)-U(x,x)]\le\beta.`

**Proof.** At each fixed $`x`, average the assumed comparison over $`y`. The right side becomes the constant $`m+\beta`, where $`m=E_y U(y,y)`. Subtract the observed loss $`U(x,x)` from both sides. On averaging over $`x`, its mean is also $`m` because both draws have the same law. Consequently the two occurrences of $`m` cancel, leaving $`\beta`. The comparison only needed the replacement at the evaluation example itself.
-/

theorem cHead (w : Ω → ℝ) (hw : cLaw w)
    (U : Ω → Ω → ℝ) (β : ℝ)
    (h : ∀ x y, U x y ≤ U y y + β) :
    cMean w (fun x => cMean w (U x) - U x x) ≤ β := by
  let d := fun x => U x x
  have p (x : Ω) : cMean w (U x) ≤ cMean w d + β := by
    have e := cMono w (U x) (fun y => 1*d y+β)
      hw.1 (by intro y; simpa [d] using h x y)
    rw [cAffine w d hw, one_mul] at e
    exact e
  rw [cDiff w (fun x => cMean w (U x)) d]
  have u := cMono w (fun x => cMean w (U x))
    (fun x => 0*d x+(cMean w d+β)) hw.1
    (by intro x; simpa using p x)
  rw [cAffine w d hw] at u
  linarith

/-!
The diagonal function records the loss when training and evaluation use the identical value. The calibration lemma with scale one adds the stability budget, and with scale zero averages the resulting constant over the first draw.
-/

/-!
## 27.4 A rule with a fixed prefix

Call the learner stable with budget $`\beta` when replacing $`x` by $`y` between any fixed prefix $`P` and tail $`L` changes each evaluation loss by at most $`\beta` in absolute value. For induction we need to treat a fixed training head as part of the learning rule itself.

**Theorem.** Let $`G(f,L)` sum the differences $`E_w f-f(x)` over the list. Suppose every stable rule has expected total gap at most $`n\beta` for $`n` draws. The same bound holds for the tail sum after averaging a new head, using any stable rule trained on the enlarged sample.

**Proof.** Fix the head $`z`. The rule sending $`L` to $`F(z::L)` is stable, since a replacement after prefix $`P` becomes one after $`z::P` for $`F`. Apply the assumed tail bound at each head. Averaging the common upper bound preserves it by normalization.
-/

def cStable (F : List Ω → Ω → ℝ) (β : ℝ) : Prop :=
  ∀ (P : List Ω) (x y : Ω) (L : List Ω) (s : Ω),
    |F (P ++ (x::L)) s - F (P ++ (y::L)) s| ≤ β

def cTotal (w f : Ω → ℝ) : List Ω → ℝ
  | [] => 0
  | x::L => (cMean w f-f x) + cTotal w f L

theorem cTail (w : Ω → ℝ) (hw : cLaw w)
    (F : List Ω → Ω → ℝ) (β : ℝ)
    (h : cStable F β) (n : ℕ)
    (ih : ∀ A, cStable A β →
      cDraw w n (fun L => cTotal w (A L) L) ≤ n*β) :
    cMean w (fun x => cDraw w n
      (fun L => cTotal w (F (x::L)) L)) ≤ n*β := by
  let v := fun x => cDraw w n
    (fun L => cTotal w (F (x::L)) L)
  have a (x : Ω) : v x ≤ n*β :=
    ih (fun L => F (x::L))
      (fun P y z L s => h (x::P) y z L s)
  have e := cMono w v (fun x => 0*w x+n*β)
    hw.1 (by intro x; simpa using a x)
  rw [cAffine w w hw, zero_mul, zero_add] at e
  exact e

/-!
The prefix is given as a list. Concatenating a list beginning with a fixed element reduces by definition to placing that element before the concatenated tail. The induction premise thus applies directly to the prefixed learner.
-/

/-!
## 27.5 An expected gap for any sample size

**Exercise.** Define $`G(f,L)` as the sum over the list of $`E_w f-f(x)`, with repetitions counted. Show for a learner stable with budget $`\beta` that $`D_n(L\mapsto G(F(L),L))\le n\beta`.

**Solution.** The empty sum vanishes. For a new head split the statistic into that head's term and the tail sum. Exchange the head and tail averages for the first term. For each fixed tail the replacement bound at the evaluation point gives a head average at most $`\beta` by the swapping argument. For the second term, hold the head fixed. The prefixed learner remains stable, so induction bounds the tail average by $`n\beta`. Average both bounds and add them to obtain $`(n+1)\beta`.
-/

theorem cGap (w : Ω → ℝ) (hw : cLaw w)
    (F : List Ω → Ω → ℝ) (β : ℝ)
    (h : cStable F β) (n : ℕ) :
    cDraw w n (fun L => cTotal w (F L) L) ≤ n*β := by
  induction n generalizing F with
  | zero => simp [cDraw, cTotal]
  | succ n ih =>
    let U := fun x L => cMean w (F (x::L))-F (x::L) x
    let V := fun x L => cTotal w (F (x::L)) L
    have a : cMean w (fun x => cDraw w n (U x)) ≤ β := by
      rw [← cExchange]
      refine le_trans ?_ (cDrawConst w hw n β).le
      apply cDrawMono _ hw.1
      intro L
      apply cHead w hw (fun x => F (x::L))
      intro x y
      have e : F (x::L) y - F (y::L) y ≤ β :=
        (abs_le.mp (h [] x y L y)).2
      linarith
    have b := cTail w hw F β h n ih
    rw [cDraw]
    simp only [cTotal, cDrawAdd]
    have eq : cMean w (fun x => cDraw w n (U x) +
        cDraw w n (V x)) =
        cMean w (fun x => cDraw w n (U x)) +
        cMean w (fun x => cDraw w n (V x)) := by
      simp only [cMean, mul_add, Finset.sum_add_distrib]
    change cMean w (fun x => cDraw w n (U x) +
      cDraw w n (V x)) ≤ _
    rw [eq, Nat.cast_succ]
    change cMean w (fun x => cDraw w n (V x)) ≤ _ at b
    linarith

/-!
The statement uses a cumulative gap so the empty sample needs no division convention. The induction generalizes the learner to permit a different fixed prefix in each recursive call. The bound is one-sided and concerns expectation over training lists.
-/

/-!
# 28. Stability of a sequential readout

Consider one scalar readout trained on a stream of bounded targets. Each step mixes the previous prediction with the latest target. The update is simple enough that we can track a replacement through every subsequent step, without using a distance bound that treats all positions alike. The stability perspective of [Train faster, generalize better](https://arxiv.org/abs/1509.01240) motivates tracing how two training histories diverge and then contract under common updates. We take absolute error as the evaluation loss. The examples may be outputs of another fixed system, such as a previously trained feature extractor. Only the readout's own training is included in the analysis.
-/

/-!
## 28.1 Splitting a training history

Let $`y(x)` be the target and let the update with rate $`a` send $`u` to $`(1-a)u+ay(x)`. Denote by $`S(u,L)` the state after processing the list $`L` in order from initial value $`u`.

**Theorem.** For all initial values, rates and lists,

$$`S(u,P\mathbin{+\!+}L)=S(S(u,P),L).`

**Proof.** With an empty prefix both sides process $`L` from the given state. With a nonempty prefix, remove its first example and perform the same update on both sides. The remaining prefix is shorter and the new initial value is the updated state. Apply the induction hypothesis at that state. This proves the decomposition without requiring a restriction on the learning rate.
-/

def cRun (y : Ω → ℝ) (a : ℝ) :
    ℝ → List Ω → ℝ
  | u, [] => u
  | u, x::L => cRun y a ((1-a)*u + a*y x) L

omit [Fintype Ω] in
theorem cJoin (y : Ω → ℝ) (a u : ℝ) (P L : List Ω) :
    cRun y a u (P ++ L) =
      cRun y a (cRun y a u P) L := by
  induction P generalizing u with
  | nil => rfl
  | cons x P ih =>
    rw [List.cons_append, cRun, cRun]
    exact ih ((1-a)*u + a*y x)

/-!
The run is defined by recursion on the remaining list even though the numerical state appears first. Changing that state is essential in the inductive call. Finiteness of the whole example space is unnecessary for this deterministic identity.
-/

/-!
## 28.2 Running a common suffix

Two training histories may arrive at the same next observation with different states. The subsequent examples are identical. Our goal is an exact formula for how much of the initial difference survives.

**Theorem.** For states $`u,v` and a common list $`L`,

$$`S(u,L)-S(v,L)=(1-a)^{|L|}(u-v).`

**Proof.** With no updates the factor is one. At the first example of a nonempty list the two updates add the same term $`ay(x)`. Subtraction cancels it and multiplies the state difference by $`1-a`. By induction, processing the tail multiplies this new difference by $`(1-a)` raised to the tail length. The product of the two factors is the stated power for the full list.
-/

omit [Fintype Ω] in
theorem cSuffix (y : Ω → ℝ) (a u v : ℝ)
    (L : List Ω) :
    cRun y a u L - cRun y a v L =
      (1-a)^L.length * (u-v) := by
  induction L generalizing u v with
  | nil => simp [cRun]
  | cons x L ih =>
    rw [cRun, cRun, List.length_cons]
    rw [ih, pow_succ]
    ring

/-!
The two initial states are generalized together. This permits the induction hypothesis to apply immediately after both updates. The cancellation of the target contribution and the regrouping of the factors are checked in one polynomial calculation.
-/

/-!
## 28.3 The influence of one position

Fix a common prefix $`P` and tail $`L`. The two histories differ only at the example between them. Denote by $`\Delta` the final state for the history with example $`x` minus the final state for the history with replacement $`z`.

**Theorem.** For any initial value,

$$`\Delta=(1-a)^{|L|}a(y(x)-y(z)).`

**Proof.** Use the history splitting identity twice to process the common prefix first. Both runs now have the same state. At the differing position their updates have identical contributions from this state, leaving difference $`a(y(x)-y(z))`. Apply the common suffix identity to the two new states. It multiplies that difference by the factor corresponding to the remaining number of examples.
-/

omit [Fintype Ω] in
theorem cInfluence (y : Ω → ℝ) (a u : ℝ)
    (P L : List Ω) (x z : Ω) :
    cRun y a u (P ++ (x::L)) -
    cRun y a u (P ++ (z::L)) =
      (1-a)^L.length * a * (y x-y z) := by
  rw [cJoin, cJoin]
  rw [cRun, cRun]
  rw [cSuffix]
  ring

/-!
The order of rewriting matters. First expose the identical state produced by the prefix, then process the changed examples, and only then apply the suffix identity. The output expression contains the tail length but no particular tail values.
-/

/-!
## 28.4 From state variation to loss variation

Take targets in the unit interval and a fixed rate $`0\le a\le1`. For initial state $`u`, the learner returns the evaluation function $`s\mapsto|S(u,D)-y(s)|` after observing $`D`.

**Theorem.** This learner is stable with replacement budget $`a`.

**Proof.** The reverse triangle inequality bounds the difference of the absolute losses in magnitude by the absolute difference of the two states. The influence identity factors that state discrepancy into a suffix power, the rate and a target difference. The power lies between zero and one because its base does, including the empty suffix. The absolute target difference is at most one. Multiplying these bounds leaves at most the rate, uniformly over positions and evaluation examples.
-/

def cOnline (y : Ω → ℝ) (a u : ℝ) (L : List Ω)
    (s : Ω) := |cRun y a u L - y s|

omit [Fintype Ω] in
theorem cOnlineStable (y : Ω → ℝ) (a u : ℝ)
    (span : ∀ s, 0 ≤ y s ∧ y s ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) :
    cStable (cOnline y a u) a := by
  intro P x z L s
  unfold cOnline
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, cInfluence,
    abs_mul, abs_mul]
  have lo : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hi : (1-a)^L.length ≤ 1 :=
    pow_le_one₀ lo (sub_le_self _ ha.1)
  have b : |y x-y z| ≤ 1 := by
    obtain ⟨l, r⟩ := span x
    obtain ⟨p, q⟩ := span z
    apply abs_le.mpr
    constructor <;> linarith
  rw [abs_of_nonneg (pow_nonneg lo _),
    abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg lo _) ha.1) b).trans
      (mul_le_of_le_one_left ha.1 hi)

/-!
The sign of the rate allows removal of its absolute value. The power comparison allows the same step for the suffix factor. The last two inequalities discard the two factors bounded by one in succession.
-/

/-!
## 28.5 Tuning a rate to the horizon

**Exercise.** Plan to train for a positive number $`n` of observations and set the rate to $`1/n` before the first update. Under independent sampling from a finite law and unit-interval targets, bound the expected total population-minus-training loss by one.

**Solution.** Positivity of the integer sample size gives $`n\ge1` in the reals, so its reciprocal is positive and at most one. The sequential learner thus satisfies the stability condition at budget $`1/n`. Keep that same rate fixed in all prefix and replacement comparisons. The expected cumulative gap theorem bounds the discrepancy by $`n` times this budget. Since the horizon is positive, the product equals one, proving the desired bound.
-/

theorem cPlanned (w y : Ω → ℝ) (hw : cLaw w)
    (span : ∀ s, 0 ≤ y s ∧ y s ≤ 1)
    (u : ℝ) (n : ℕ) (hn : 0 < n) :
    cDraw w n (fun L =>
      cTotal w (cOnline y (1/n) u L) L) ≤ 1 := by
  have one : (1:ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from hn)
  have pos : (0:ℝ) < n := by linarith
  have rate : 0 ≤ (1:ℝ)/n ∧ (1:ℝ)/n ≤ 1 :=
    ⟨div_nonneg zero_le_one pos.le,
      (div_le_one pos).mpr one⟩
  have st := cOnlineStable y _ u span rate
  refine (cGap w hw _ _ st n).trans ?_
  exact le_of_eq (by field_simp)

/-!
The number of draws appears twice, once as a natural recursion count and once as a real denominator. The rate is an external parameter of the learner even when an intermediate statement in the proof considers a shorter list.
-/

/-!
# 29. Voting and diversity

An ensemble may assign a high average score to the correct label but still fail often if the margin varies strongly across examples. The first and second moments of the vote can distinguish these effects. [Risk Bounds for the Majority Vote](https://arxiv.org/abs/1503.08329) develops this approach in a PAC-Bayesian setting. Here we give a direct finite population calculation. Each voter supplies a real score with the label already absorbed. A vote is correct exactly when its averaged score is positive. We will allow nonuniform weights on voters and examples, keeping the two probability laws separate and treating the trained ensemble as fixed throughout this chapter.
-/

/-!
## 29.1 Two ways to average a margin

Let $`p` be the voter weights and $`w` the example weights. Let $`m_h(s)` be voter $`h`'s signed score at example $`s`. Define the ensemble margin as $`M(s)=\sum_h p_hm_h(s)`.

**Theorem.** The mean ensemble margin is the voter-weighted average of individual mean margins,

$$`E_w M=\sum_h p_h E_w m_h.`

**Proof.** Expand the outer average over examples and distribute each example weight through the voter sum. Reorder the two finite sums so voters index the outer one. At each voter commute the two scalar weights in every term and factor out $`p_h`. The inner sum is now the example-weighted average of that voter's own score. Summing the resulting terms gives the identity.
-/

def cVote (p : H → ℝ) (m : H → Ω → ℝ) (s : Ω) :=
  cMean p (fun h => m h s)

theorem cVoteMean (w : Ω → ℝ) (p : H → ℝ)
    (m : H → Ω → ℝ) :
    cMean w (cVote p m) =
      ∑ h, p h * cMean w (m h) := by
  unfold cVote cMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-!
Voters and examples may have unrelated index types. The two nested congruence steps verify the identity term by term after exchanging those indices. Positivity and normalization are unnecessary for this first moment calculation.
-/

/-!
## 29.2 Measuring disagreement through the square

To understand the second margin moment, draw two voters independently with the same weights. Their scores are evaluated on a common example. Each ordered pair therefore contributes the average product of its two scores on that example space.

**Theorem.** The exact second moment is

$$`E_w M^2=\sum_{h,j}p_hp_j E_w[m_hm_j].`

**Proof.** Regard $`p_hm_h(s)` as the contribution indexed by $`h` to a sum at each example. Apply the ordered pair expansion to the square of that sum. For each pair, the product of its two voter weights is constant across examples. Commute these weights with the example weight and pull them outside the inner average. This gives the stated formula including diagonal pairs where the two voters coincide.
-/

theorem cVoteSquare (w : Ω → ℝ) (p : H → ℝ)
    (m : H → Ω → ℝ) :
    cMean w (fun s => (cVote p m s)^2) =
      ∑ h, ∑ j, p h*p j *
        cMean w (fun s => m h s*m j s) := by
  refine (cPairs w (fun h s => p h*m h s)).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro j _
  unfold cMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-!
The proof uses the same correlation expansion as the sampling variance argument. Here the indexed quantities already contain voter weights. The inner multiplication by the example weight remains inside the expectation until the last comparison.
-/

/-!
## 29.3 A quadratic upper bound on mistakes

To turn the two moments into a risk bound, we seek a polynomial that dominates the mistake indicator and can be averaged exactly. Let $`a,b` be nonnegative real numbers, to be chosen using population quantities.

**Theorem.** For any real margin $`z`,

$$`a^2L_0(z)\le (a-bz)^2.`

**Proof.** If $`z\le0`, the indicator is one. Because $`b\ge0`, we have $`bz\le0` and therefore $`a-bz\ge a\ge0`. Squaring preserves this order. If the margin is positive, the indicator is zero, and the right side remains nonnegative because it is a square. The first case includes the tie, where the two sides agree.
-/

theorem cTilt (a b z : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    a^2*cLoss 0 z ≤ (a-b*z)^2 := by
  unfold cLoss
  split
  · rename_i h
    rw [mul_one]
    have e := mul_nonpos_of_nonneg_of_nonpos hb h
    exact pow_le_pow_left₀ ha (by linarith) 2
  · rw [mul_zero]
    exact sq_nonneg _

/-!
The inequality is deliberately multiplied by the squared coefficient. This choice keeps every expression polynomial even if a coefficient vanishes. The only monotonicity of powers needed is on nonnegative arguments.
-/

/-!
## 29.4 A second moment bound for a vote

For the margin $`M` let $`\mu=E_w M>0` and $`s=E_w M^2>0`. The second moment is a convenient scale for the quadratic envelope.

**Theorem.** The probability of a nonpositive margin satisfies

$$`s R_w(M,0)\le s-\mu^2.`

**Proof.** Apply the pointwise quadratic bound with $`a=s` and $`b=\mu`. Averaging the left side gives $`s^2R_w(M,0)`. The average of the right side is $`s^2-2s\mu E_w M+\mu^2E_w M^2`. Substituting the two moment values reduces this to $`s^2-s\mu^2`. Both sides now contain a common positive factor $`s`. Cancel it to obtain the bound. No assumptions about independent errors across voters enter this calculation.
-/

theorem cCantelli (w M : Ω → ℝ) (hw : cLaw w)
    (μ s : ℝ) (hm : cMean w M = μ)
    (hs : cMean w (fun i => (M i)^2) = s)
    (pm : 0 < μ) (ps : 0 < s) :
    s*cRisk w M 0 ≤ s-μ^2 := by
  have h := cMono w (fun i => s^2*cLoss 0 (M i))
    (fun i => (s-μ*M i)^2) hw.1
    (fun i => cTilt s μ (M i) ps.le pm.le)
  have e (i : Ω) :
      w i * (s-μ*M i)^2 =
        s^2*w i - (2*s*μ)*(w i*M i) +
        μ^2*(w i*(M i)^2) := by ring
  have l (i : Ω) : w i * (s^2*cLoss 0 (M i)) =
      s^2*(w i*cLoss 0 (M i)) := by ring
  unfold cMean at h hm hs
  simp only [e, l, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum,
    hw.2, hm, hs] at h
  apply le_of_mul_le_mul_left _ ps
  unfold cRisk cMean
  linarith

/-!
The local equalities distribute weighted quadratic terms into exactly the three sums with known values. Positivity of the second moment enters at cancellation. The first moment's positivity supplies the sign required by the pointwise comparison.
-/

/-!
## 29.5 Binary voters and disagreement

**Exercise.** Suppose a binary ensemble has positive mean margin $`\mu`, and a disagreement measurement $`d` satisfies $`E_w M^2=1-2d>0`. Show that its risk is at most $`1-\mu^2/(1-2d)`. State explicitly which inputs this calculation needs.

**Solution.** Use the supplied relation between disagreement and the second moment to set $`s=1-2d` in the second moment theorem. Its hypotheses require normalized nonnegative example weights, the stated first moment and both positivity assumptions. The output is $`(1-2d)R_w(M,0)\le1-2d-\mu^2`. Move the risk contribution to the right and divide by $`1-2d`, which is positive. Rearranging gives the desired upper bound. The disagreement identity enters as a premise of this exercise.
-/

theorem cDisagreement (w M : Ω → ℝ) (hw : cLaw w)
    (μ d : ℝ) (hm : cMean w M = μ)
    (hd : cMean w (fun i => (M i)^2) = 1-2*d)
    (pos : 0 < μ) (p : 0 < 1-2*d) :
    cRisk w M 0 ≤ 1-μ^2/(1-2*d) := by
  have h := cCantelli w M hw μ _ hm hd pos p
  have e : μ^2/(1-2*d) ≤ 1-cRisk w M 0 := by
    apply (div_le_iff₀ p).mpr
    linarith
  linarith

/-!
The formal conclusion applies whenever the moment identity has been independently checked. The division comparison records the strict positivity of its denominator. It avoids any convention for the case of a vanishing second moment.
-/

/-!
# 30. A change in deployment law

All the earlier certificates specify which law supplies the examples. What if the distribution at deployment changes? The distinction between changing input frequencies and changing label behavior is studied in [General and Estimable Learning Bound Unifying Covariate and Concept Shifts](https://arxiv.org/abs/2506.12829). We close with finite guarantees that compare full laws on labeled examples directly. Throughout this chapter let $`w` denote a source law and $`p` a deployment law on the same example space. A fixed loss function may be evaluated under either law. Our first comparison will use a pointwise relation between the weights. The second permits even examples with positive deployment weight that never occur under the source.
-/

/-!
## 30.1 Reweighting a loss

Suppose a nonnegative function $`r` gives the relative frequency of every example by the relation $`p_i=w_i r_i`. This is the form of a density ratio that avoids division by a possibly vanishing source probability.

**Theorem.** Whenever the weight relation holds, the deployment average of any loss $`f` equals a source average,

$$`E_p f=E_w(rf).`

**Proof.** Expand the deployment average over examples. Replace each deployment weight $`p_i` by the specified product $`w_i r_i`. The resulting summand is $`(w_i r_i)f(i)`. Regroup the factors as $`w_i(r_i f(i))`. The sum of the regrouped terms is exactly the source average of the reweighted loss. No cancellation by a source probability is needed.
-/

theorem cReweight (w p r f : Ω → ℝ)
    (ratio : ∀ i, p i = w i*r i) :
    cMean p f = cMean w (fun i => r i*f i) := by
  unfold cMean
  apply Finset.sum_congr rfl
  intro i _
  change p i*f i = w i*(r i*f i)
  rw [ratio i]
  exact mul_assoc _ _ _

/-!
The proof uses only the multiplicative relation between weights. The statement therefore generalizes the probability interpretation to arbitrary scalar weights satisfying that relation. The change of goal exposes the product before applying associativity.
-/

/-!
## 30.2 A relative guarantee

Suppose that, for a constant $`B`, the deployment law satisfies $`p_i\le B w_i` at every example. This formulation avoids reconstructing a ratio function from noisy frequency data.

**Theorem.** For every nonnegative loss $`f`,

$$`E_p f\le B E_w f.`

**Proof.** At each example, multiply $`p_i\le Bw_i` by the nonnegative number $`f(i)`. This gives $`p_i f(i)\le B w_i f(i)`. The sum of the left sides is the deployment average. On the right, regroup the factors to place $`B` outside the weighted loss and sum across examples. The resulting bound is $`B` times the source average. The sign condition on the loss is used in the pointwise multiplication step.
-/

theorem cRelative (w p f : Ω → ℝ) (B : ℝ)
    (order : ∀ i, p i ≤ B*w i)
    (pos : ∀ i, 0 ≤ f i) :
    cMean p f ≤ B*cMean w f := by
  unfold cMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (order i) (pos i)

/-!
The proof expands the right-hand side into a sum before the pointwise argument. This produces the coefficient placement expected by the comparison of weights. Strict positivity of the source probabilities is unnecessary.
-/

/-!
## 30.3 An additive guarantee under arbitrary shift

For laws $`w,p` define their total variation distance by $`V(w,p)=\frac12\sum_i|p_i-w_i|`. In contrast with the relative comparison, its hypotheses allow the two laws to put mass on different sets.

**Theorem.** For any loss taking values in the unit interval,

$$`E_p f-E_w f\le V(w,p).`

**Proof.** Put $`d_i=p_i-w_i`. When $`d_i\ge0`, the upper bound on $`f(i)` gives $`2d_if(i)\le2d_i`. When $`d_i\le0`, nonnegativity gives $`2d_if(i)\le0`. Thus in both cases the bound is $`|d_i|+d_i`. Sum the inequalities. The sum of the signed differences vanishes because both laws have total mass one. Divide by two to finish.
-/

def cTV (w p : Ω → ℝ) :=
  (∑ i, |p i-w i|)/2

theorem cShift (w p f : Ω → ℝ)
    (hw : cLaw w) (hp : cLaw p)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    cMean p f - cMean w f ≤ cTV w p := by
  have b (i : Ω) :
      2*(p i*f i-w i*f i) ≤
        |p i-w i| + (p i-w i) := by
    rcases le_total (p i-w i) 0 with e | e
    · rw [abs_of_nonpos e]
      linarith [mul_nonpos_of_nonpos_of_nonneg e
        (h i).1]
    · rw [abs_of_nonneg e]
      linarith [mul_le_mul_of_nonneg_left (h i).2 e]
  have u := Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => b i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hw.2, hp.2] at u
  unfold cMean cTV
  linarith

/-!
The signed correction in the pointwise upper bound is important for the factor one half. It disappears only after summation and normalization. The finite sum rewrites separately expose the weighted loss difference and the signed mass difference.
-/

/-!
## 30.4 Which loss witnesses the shift?

Could a smaller constant replace the total variation distance for every loss taking values in the unit interval? We can construct a witness using only the two laws, independently of any training procedure.

**Theorem.** For any two probability laws there exists a loss $`f` in the unit interval with $`E_p f-E_w f=V(w,p)`.

**Proof.** Let $`f(i)=1` when $`p_i\ge w_i`, and let it be zero otherwise. This is an admissible binary loss. For nonnegative $`d_i=p_i-w_i` its contribution to twice the difference is $`2d_i`. For negative $`d_i` it is zero. Both values equal $`|d_i|+d_i`. Summing and using the zero sum of the signed differences proves equality.
-/

theorem cWitness (w p : Ω → ℝ)
    (hw : cLaw w) (hp : cLaw p) :
    ∃ f : Ω → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      cMean p f - cMean w f = cTV w p := by
  let f := fun i => if w i ≤ p i then (1:ℝ) else 0
  refine ⟨f, ?_, ?_⟩
  · intro i
    unfold f
    split <;> norm_num
  have b (i : Ω) :
      2*(p i*f i-w i*f i) =
        |p i-w i| + (p i-w i) := by
    unfold f
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_nonpos (sub_nonpos.mpr
        (lt_of_not_ge h).le)]
      ring
  have u := Finset.sum_congr
    (s₁ := Finset.univ) rfl (fun i _ => b i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hw.2, hp.2] at u
  unfold cMean cTV
  linarith

/-!
The witness is existential over all bounded losses. It need not be a loss realizable by a particular network family. This scope matters when interpreting sharpness for a restricted prediction task.
-/

/-!
## 30.5 Closing the transfer argument

**Exercise.** Suppose a compressed score $`g` is within $`\delta` of the original score $`f` everywhere. Under source law $`w` and empirical law $`q`, you have $`R_w(g,\delta)\le R_q(g,\delta)+e`. Bound the original error under any deployment law $`p`.

**Solution.** The deterministic compression bridge bounds $`R_w(f,0)` by $`R_q(f,2\delta)+e`. The threshold-zero mistake indicator of $`f` lies in the unit interval, so the additive shift inequality bounds its deployment risk by its source risk plus total variation. Combine these comparisons to obtain

$$`R_p(f,0)\le R_q(f,2\delta)+e+V(w,p).`

The two model comparisons affect the empirical threshold, while the law comparison contributes an additive term to the risk guarantee.
-/

theorem cDeploy (w p q f g : Ω → ℝ)
    (hw : cLaw w) (hp : cLaw p) (hq : cLaw q)
    (δ e : ℝ) (near : ∀ i, |f i-g i| ≤ δ)
    (cert : cRisk w g δ ≤ cRisk q g δ + e) :
    cRisk p f 0 ≤ cRisk q f (2*δ) + e + cTV w p := by
  have b := cBridge w q f g hw hq δ e near cert
  have a : cRisk p f 0 - cRisk w f 0 ≤ cTV w p := by
    apply cShift w p (fun i => cLoss 0 (f i)) hw hp
    intro i
    unfold cLoss
    split <;> norm_num
  linarith

end CFinite

/-!
All three laws are named in the proof. The empirical law enters the compressed certificate, the source law connects the model comparison with the distribution comparison, and the deployment law appears in the final application of the shift estimate.
-/

/-!
# 31. Reading an attention row

Imagine following one value coordinate through a single attention head. Its sources are the positions admitted by the query. Each source contributes a scalar value, and the scoring mechanism assigns a nonnegative weight to that source. How much of the resulting prediction can be explained without knowing how the scores were produced?

The attention mechanism of Vaswani and colleagues in [Attention Is All You Need](https://arxiv.org/abs/1706.03762) provides the architectural setting. We study weights after any score transformation and before normalization. A masked location can therefore be represented by an exact zero. Throughout this part a row may be chosen using the very data that it reads, unless a comparison explicitly fixes that row.
-/

/-!
## 31.1 A probability row from scores

**Theorem.** Let $`s` be a vector of nonnegative scores with positive total $`S`. Define $`p_j=s_j/S`. Then every $`p_j` is nonnegative and the sum of the normalized row is one. These two requirements will be packaged together as the probability-row condition.

**Proof.** The quotient of a nonnegative numerator by the strictly positive total has nonnegative sign. To check the second condition, sum the quotient over all coordinates. The denominator is identical for every coordinate, hence the sum equals the sum of numerators divided by $`S`. The numerator sum is $`S` itself. Positivity guarantees this number is nonzero, giving the desired unit quotient. The total-mass hypothesis is the place to check whether a proposed mask has erased every available source.
-/

def dRow {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1

def dNormalize {n : ℕ} (s : Fin n → ℝ)
    (j : Fin n) := s j / (∑ i, s i)

theorem dMass {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ j, 0 ≤ s j) (h : 0 < ∑ j, s j) :
    dRow (dNormalize s) := by
  constructor
  · intro j
    exact div_nonneg (hs j) h.le
  · unfold dNormalize
    rw [← Finset.sum_div, div_self h.ne']

/-!
Both hypotheses are exposed as independent inputs. The second proof uses the reversed finite sum division rule, then the nonzero consequence of the strict total bound. No particular score function is built into the type of a row.
-/

/-!
## 31.2 A common change of units

**Theorem.** Multiplying every score by the same positive scalar leaves each normalized weight unchanged when the original total is positive. In particular, a single scale factor may be chosen separately for each query while its source weights are being calculated.

**Proof.** Write the new denominator as a sum of scaled scores. Pull the common factor $`c` outside the finite sum to obtain $`cS`. The numerator for coordinate $`j` is $`cs_j`. Both the original total and the multiplier are nonzero, so multiplying the proposed equality by the two denominators is reversible. After clearing denominators the two expressions are the same product in a different order. This reasoning uses one common multiplier across the entire source row, including any sources assigned zero weight.
-/

theorem dUnits {n : ℕ} (s : Fin n → ℝ)
    (c : ℝ) (hc : 0 < c) (hs : 0 < ∑ j, s j)
    (j : Fin n) :
    dNormalize (fun i => c*s i) j =
      dNormalize s j := by
  unfold dNormalize
  rw [← Finset.mul_sum]
  apply (div_eq_div_iff (mul_pos hc hs).ne'
    hs.ne').mpr
  ring

/-!
The common scale is extracted before the denominator comparison. The two positivity premises justify the cross multiplication separately, making explicit which totals are used in the algebra. Individual numerators may vanish.
-/

/-!
## 31.3 The range of a read

**Theorem.** Write $`R(p,x)=\sum_j p_jx_j` for the value returned by a row. If $`p` is a probability row and every source value lies in $`[a,b]`, then the read also belongs to $`[a,b]`. Neither endpoint needs to coincide with a source value.

**Proof.** For each coordinate multiply $`a\le x_j\le b` by $`p_j`. Nonnegativity preserves the order of both inequalities. Add the lower bounds over the sources, and then add the upper bounds. The resulting lower expression is $`a` times the sum of all row weights, and the upper expression is $`b` times that same sum. The unit total removes both factors. The middle sum is precisely the value read by the head.
-/

def dRead {n : ℕ} (p x : Fin n → ℝ) :=
  ∑ j, p j * x j

theorem dInterval {n : ℕ} (p x : Fin n → ℝ)
    (a b : ℝ) (hp : dRow p)
    (hx : ∀ j, a ≤ x j ∧ x j ≤ b) :
    a ≤ dRead p x ∧ dRead p x ≤ b := by
  have l := Finset.sum_le_sum
    (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hx j).1 (hp.1 j))
  have u := Finset.sum_le_sum
    (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hx j).2 (hp.1 j))
  rw [← Finset.sum_mul, hp.2, one_mul] at l
  rw [← Finset.sum_mul, hp.2, one_mul] at u
  exact ⟨l, u⟩

/-!
The interval is supplied pointwise as a conjunction. Lower and upper comparisons are summed independently because the constant products appear on different sides. The definition of the read then matches both middle expressions.
-/

/-!
## 31.4 When values are perturbed

**Theorem.** Hold a probability row $`p` fixed. If $`|x_j-y_j|\le d` at every coordinate, then

$$`|R(p,x)-R(p,y)|\le d.`

This is the part of a perturbation estimate that controls the value channel. If the perturbation also changes the weights, another comparison will be needed for that motion.

**Proof.** Combine the two reads into a sum of terms $`p_j(x_j-y_j)`. The absolute value of this sum is at most the sum of absolute values. Since $`p_j\ge0`, each absolute value is $`p_j|x_j-y_j|`. Bound it by $`p_jd` using the coordinate hypothesis. Summation leaves $`d` times the total weight, which is one. All estimates use the same row in the two reads.
-/

theorem dValues {n : ℕ} (p x y : Fin n → ℝ)
    (d : ℝ) (hp : dRow p)
    (h : ∀ j, |x j-y j| ≤ d) :
    |dRead p x - dRead p y| ≤ d := by
  unfold dRead
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ j, p j*d := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul,
        abs_of_nonneg (hp.1 j)]
      exact mul_le_mul_of_nonneg_left
        (h j) (hp.1 j)
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

/-!
The triangle inequality is applied to a single finite sum. Distributivity is used in reverse to expose the shared nonnegative factor before taking absolute values. Only the last equality uses unit total mass.
-/

/-!
## 31.5 A bound on changing attention

**Exercise.** Suppose two weight rows $`p,q` both have unit sum. Given a center $`c` with $`|x_j-c|\le r` at all sources, prove

$$`|R(p,x)-R(q,x)|\le r\sum_j|p_j-q_j|.`

Use only the mass equations, allowing signed rows in this comparison.

**Solution.** Subtract $`c` from every source. This removes the same scalar from the two reads because each row sums to one. Their difference therefore equals $`\sum_j(p_j-q_j)(x_j-c)`. Take the absolute value of the sum and bound it by the sum of the absolute products. Each product is at most $`|p_j-q_j|r`. Taking $`r` out of the resulting sum gives the claim. Centering makes the bound sensitive to the spread around a common reference value.
-/

theorem dWeights {n : ℕ} (p q x : Fin n → ℝ)
    (c r : ℝ) (hp : ∑ j, p j = 1)
    (hq : ∑ j, q j = 1)
    (h : ∀ j, |x j-c| ≤ r) :
    |dRead p x - dRead q x| ≤
      r * ∑ j, |p j-q j| := by
  have e : dRead p x - dRead q x =
      ∑ j, (p j-q j)*(x j-c) := by
    unfold dRead
    simp only [sub_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul,
      hp, hq]
    ring
  rw [e, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, mul_comm r]
  exact mul_le_mul_of_nonneg_left
    (h j) (abs_nonneg _)

/-!
The equality at the start of the proof is where both mass assumptions are used. The later inequality depends only on the centered data and the absolute differences of the rows. No sign assumptions on the rows are required.
-/

/-!
# 32. Composing attention paths

A row in the final layer of a sequence model points at intermediate representations. Tracing a scalar value back to its original sources requires a rule for composing those links. Abnar and Zuidema investigate this question empirically in [Quantifying Attention Flow in Transformers](https://arxiv.org/abs/2005.00928).

Our model for this chapter has scalar values transported along specified rows. The transport weights may vary across layers. We ask about realized values with those weights in place. Effects of changing the inputs on the choice of the weights themselves would require a separate sensitivity calculation. This distinction is especially important when reading path coefficients as explanations of a prediction.
-/

/-!
## 32.1 Combining two reads

**Theorem.** Suppose an outer row $`p` reads intermediate values, and the intermediate value at $`i` is $`R(A_i,x)`. Define the composite row by

$$`C_j=\sum_i p_i A_{ij}.`

Then the final read is $`R(C,x)`. The number of intermediate locations may differ from the number of original sources.

**Proof.** Expand the outer read as a sum over intermediate positions. At each such position insert the definition of its read, a sum over original sources. Distribute the outer coefficient across that sum. Exchange the two finite summations. For a fixed original source $`j`, factor out its value $`x_j`. Its total multiplier is now the sum over all paths through a single intermediate position, exactly $`C_j`.
-/

def dRoute {m n : ℕ} (p : Fin m → ℝ)
    (A : Fin m → Fin n → ℝ) (j : Fin n) :=
  ∑ i, p i * A i j

theorem dCombine {m n : ℕ} (p : Fin m → ℝ)
    (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    dRead p (fun i => dRead (A i) x) =
      dRead (dRoute p A) x := by
  unfold dRead dRoute
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-!
The outer vector and intermediate table carry separate dimensions. The expansion has one finite sum for each of them. After exchanging the order of the sums, associativity aligns the two products.
-/

/-!
## 32.2 Conservation under composition

**Theorem.** If $`p` and each $`A_i` are probability rows, their composite row $`C` is also a probability row. The composition therefore preserves both requirements used to bound the range of scalar values.

**Proof.** Each coordinate $`C_j` is a sum of products $`p_i A_{ij}` of nonnegative real numbers. Every product is nonnegative, hence so is the sum. For the total mass, sum over the original source index $`j` and exchange the two summations. For fixed $`i` the coefficient $`p_i` can be pulled outside the sum over $`j`. What remains is the mass of $`A_i`, equal to one. We are left with just the sum of $`p_i` over intermediate locations. This too is one by assumption.
-/

theorem dRouteRow {m n : ℕ}
    (p : Fin m → ℝ) (A : Fin m → Fin n → ℝ)
    (hp : dRow p) (ha : ∀ i, dRow (A i)) :
    dRow (dRoute p A) := by
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hp.1 i) ((ha i).1 j))
  · unfold dRoute
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, (ha i).2, mul_one]
      _ = 1 := hp.2

/-!
The two parts of the probability-row condition are used independently. Component positivity is inherited from every path. The mass equation uses the intermediate normalization first and the outer normalization at the very end.
-/

/-!
## 32.3 A persistent causal mask

**Theorem.** Index positions by the same ordered finite set. Suppose the final read at position $`t` assigns zero weight to all intermediate positions after $`t`. Suppose also that every intermediate row $`i` assigns zero weight to all sources after $`i`. The composite read at $`t` assigns zero weight to every source $`j>t`.

**Proof.** Fix such a source $`j`. Consider the summand of its coefficient passing through $`i`. If $`i>t`, the first weight $`p_i` is zero by the outer mask. Otherwise $`i\le t<j`, so the second weight $`A_{ij}` is zero by the intermediate mask. In both cases the product vanishes. Summing these zero contributions proves the claim, independently of the signs of permitted weights.
-/

theorem dCausal {n : ℕ} (p : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (t : Fin n)
    (hp : ∀ i, t < i → p i = 0)
    (ha : ∀ i j, i < j → A i j = 0)
    (j : Fin n) (hj : t < j) :
    dRoute p A j = 0 := by
  unfold dRoute
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : t < i
  · rw [hp i h, zero_mul]
  · have u := lt_of_le_of_lt (le_of_not_gt h) hj
    rw [ha i j u, mul_zero]

/-!
The order comparison is made at each intermediate index separately. The two branches identify a zero factor on different sides of the edge product. No cancellation among paths is required to enforce the mask.
-/

/-!
## 32.4 The path followed by a deep read

**Theorem.** Let $`x_{k+1,i}=R(A_{k,i},x_k)` for an arbitrary sequence of square weight tables. Define the effective row recursively by starting from the final read $`p` and routing it through the last table, then through each earlier one in reverse order. Reading $`x_N` with $`p` equals reading $`x_0` with this effective row.

**Proof.** At depth zero there is no routing and the equality is immediate. Suppose the result holds for $`N` layers and every final row. Replace $`x_{N+1}` by its update. The composition identity moves the read through table $`A_N`, producing the row $`C` on $`x_N`. Invoke the induction hypothesis with $`C`. This executes exactly the remaining recursion.
-/

def dPath {n : ℕ}
    (A : ℕ → Fin n → Fin n → ℝ) :
    ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, p => p
  | k+1, p => dPath A k (dRoute p (A k))

theorem dDeepRead {n : ℕ}
    (A : ℕ → Fin n → Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (H : ∀ k, x (k+1) =
      fun i => dRead (A k i) (x k))
    (N : ℕ) (p : Fin n → ℝ) :
    dRead p (x N) = dRead (dPath A N p) (x 0) := by
  induction N generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [H, dCombine, ih, dPath]

/-!
The recursion counts how many tables remain. The proof generalizes the final row because an application of the two-layer identity changes it. The input sequence and the realized table sequence stay fixed during induction.
-/

/-!
## 32.5 Two paths that cancel

**Exercise.** Supposing the outer row may have signed weights, let it put $`a` and $`-a` on two identical intermediate rows. Prove that every component of the composite row vanishes and that the final scalar is zero for every input. Give an argument that works for an arbitrary number of original sources.

**Solution.** Let $`r` be the common intermediate row. The two terms contributing to source $`j` are $`ar_j` and $`-ar_j`. Their sum is zero. Thus the composite row vanishes coordinatewise, regardless of whether the row $`r` itself is normalized. The composition formula then turns the final output into a sum of products of source values with zero coefficients, which is zero. This exercise isolates the cancellation possible in a signed readout after attention.
-/

theorem dCancel {n : ℕ} (a : ℝ)
    (r x : Fin n → ℝ) (p : Fin 2 → ℝ)
    (h : p 0 = a) (g : p 1 = -a) :
    (∀ j, dRoute p (fun _ => r) j = 0) ∧
    dRead p (fun _ => dRead r x) = 0 := by
  have z (j : Fin n) :
      dRoute p (fun _ => r) j = 0 := by
    unfold dRoute
    rw [Fin.sum_univ_two, h, g]
    ring
  refine ⟨z, ?_⟩
  rw [dCombine p (fun _ => r) x]
  unfold dRead
  apply Finset.sum_eq_zero
  intro j _
  rw [z, zero_mul]

/-!
Only the intermediate width is specialized to two. The cancellation is checked for an arbitrary source index before entering the final sum. The argument keeps the two source arrays identical by construction.
-/

/-!
# 33. Mixing and the loss of token differences

A head may preserve the range of input values and still progressively erase distinctions between tokens. What hypothesis would force this to happen at a measurable rate? Dong, Cordonnier and Loukas study a much richer mechanism in [Attention is Not All You Need](https://arxiv.org/abs/2103.03404). The finite model here supplies an explicit overlap certificate for a scalar channel.

We measure spread by all ordered differences $`x_i-x_j`. A bound on these differences needs neither a selected maximum nor a selected minimum. This makes the calculation convenient when the location of the largest value changes at every step. Our contraction estimate will tolerate rows chosen in response to the current state.
-/

/-!
## 33.1 From pairwise bounds to one read

**Theorem.** Suppose $`x_i-x_j\le D` at every ordered pair of source indices and $`p` is a probability row. Then for each fixed $`j`,

$$`R(p,x)-x_j\le D.`

The reference coordinate can be chosen after evaluating the head. It need not carry positive probability in the read.

**Proof.** For a fixed reference $`j` rewrite $`x_j` as the sum of $`p_i x_j` over all $`i`, using the unit mass of the row. Subtract inside the sum. Each resulting term is $`p_i(x_i-x_j)`. The spread bound and nonnegativity imply that this is at most $`p_iD`. Summing the bounds and using the unit total again gives $`D`. This compares a weighted response directly against an original value.
-/

theorem dOneSpread {n : ℕ} (p x : Fin n → ℝ)
    (D : ℝ) (hp : dRow p)
    (h : ∀ i j, x i - x j ≤ D) (j : Fin n) :
    dRead p x - x j ≤ D := by
  have s := Finset.sum_le_sum
    (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (h i j) (hp.1 i))
  simp only [mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp.2, one_mul] at s
  exact s

/-!
The formal proof begins with the termwise inequality, then sums it and simplifies the resulting expression. Pulling a fixed second factor out of the finite sum handles the reference value and the spread bound.
-/

/-!
## 33.2 Comparing two rows

**Theorem.** If $`p` and $`q` are probability rows on a common source vector whose ordered differences are at most $`D`, their ordered response difference is at most $`D`. No relation between the two rows is assumed beyond their normalization and sign conditions.

**Proof.** The previous comparison shows that $`R(p,x)-x_j\le D` for each $`j`. Multiply by the weight $`q_j`, which preserves order. Summation over the reference index produces $`R(p,x)` times the total of $`q` minus the read $`R(q,x)`. The right side is $`D` times the same total. That total equals one by assumption. Thus $`R(p,x)-R(q,x)\le D`. The two successive averages use different rows without ever identifying the locations receiving large weights in either.
-/

theorem dTwoSpread {n : ℕ}
    (p q x : Fin n → ℝ) (D : ℝ)
    (hp : dRow p) (hq : dRow q)
    (h : ∀ i j, x i - x j ≤ D) :
    dRead p x - dRead q x ≤ D := by
  have u := dOneSpread p x D hp h
  have s := Finset.sum_le_sum
    (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (u j) (hq.1 j))
  simp only [mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hq.2, one_mul] at s
  exact s

/-!
The first read is left as a scalar while summing over the second row. The only additional hypotheses used after the initial comparison are the sign and total mass of that second row.
-/

/-!
## 33.3 Removing a common component

**Theorem.** Suppose two output rows have the forms $`c+\alpha p` and $`c+\alpha q`, where $`p,q` are probability rows and $`\alpha\ge0`. If all ordered differences of the input are at most $`D`, the ordered difference between the two reads is at most $`\alpha D`. The common part $`c` is allowed to depend on this pair of queries.

**Proof.** Subtract the two reads before taking a bound. At each source the contributions involving $`c_j` cancel. The remaining difference at that source is $`\alpha(p_j x_j-q_j x_j)`. Sum and remove the common factor $`\alpha`. The preceding two-row estimate bounds the resulting difference of reads by $`D`. Multiplication by the nonnegative factor gives the bound. It guarantees contraction when $`0\le\alpha<1`.
-/

theorem dCommon {n : ℕ}
    (p q c x : Fin n → ℝ) (a D : ℝ)
    (ha : 0 ≤ a) (hp : dRow p) (hq : dRow q)
    (h : ∀ i j, x i - x j ≤ D) :
    dRead (fun i => c i + a*p i) x -
    dRead (fun i => c i + a*q i) x ≤ a*D := by
  calc
    _ = a*(dRead p x - dRead q x) := by
      unfold dRead
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (dTwoSpread p q x D hp hq h) ha

/-!
The proof deliberately leaves the common part unrestricted. It disappears by an exact cancellation inside each summand. The scalar comparison afterward depends only on the residual probability rows and their shared nonnegative coefficient.
-/

/-!
## 33.4 A depth-dependent certificate

**Theorem.** Suppose layer $`k` returns at each token $`i` the read with row $`c_k+\alpha p_{k,i}` on the preceding state. The rows $`p_{k,i}` are probability rows, and the same $`\alpha\ge0` is used throughout. If all initial ordered differences are at most $`D`, at depth $`N` they are at most $`\alpha^N D`.

**Proof.** At depth zero the factor equals one. Assume the difference bound for all pairs at depth $`k`. Choose any pair of queries in the next layer. Their specified common component permits the preceding spread estimate at the current bound $`\alpha^kD`. This gives the new upper bound $`\alpha(\alpha^kD)`. Combine the factors to obtain $`\alpha^{k+1}D`. The pair was arbitrary, so the induction continues at the new depth.
-/

theorem dMixDepth {n : ℕ}
    (x c : ℕ → Fin n → ℝ)
    (p : ℕ → Fin n → Fin n → ℝ) (a D : ℝ)
    (ha : 0 ≤ a) (hp : ∀ k i, dRow (p k i))
    (H : ∀ k i, x (k+1) i =
      dRead (fun j => c k j + a*p k i j) (x k))
    (h : ∀ i j, x 0 i-x 0 j ≤ D) (N : ℕ) :
    ∀ i j, x N i-x N j ≤ a^N*D := by
  induction N with
  | zero => simpa using h
  | succ k ih =>
    intro i j
    rw [H, H, pow_succ', mul_assoc]
    exact dCommon (p k i) (p k j) (c k)
      (x k) a _ ha (hp k i) (hp k j) ih

/-!
The pair of indices is quantified inside the induction conclusion. Consequently the induction hypothesis controls every source pair needed for the next two reads. The layer tables can vary with time while the scalar bound stays common.
-/

/-!
## 33.5 A sharp two-token test

**Exercise.** Two tokens have values $`u_k,v_k`. At each step both receive the same arbitrary scalar $`b_k` plus $`\alpha` times their respective old value. Compute $`u_N-v_N` exactly. What happens to the contributions from the common scalar at earlier times?

**Solution.** At one step the common scalar appears with coefficient one in each output. Subtraction gives $`u_{k+1}-v_{k+1}=\alpha(u_k-v_k)`. The entire contribution of the current common scalar cancels. Apply induction with initial difference $`u_0-v_0`. The empty power at time zero is one, and multiplication by the next $`\alpha` raises the exponent by one. Thus the difference is exactly $`\alpha^N(u_0-v_0)`. None of the common contributions, even those chosen from past token values, survive in this difference.
-/

theorem dSharp (u v b : ℕ → ℝ) (a : ℝ)
    (U : ∀ k, u (k+1) = b k + a*u k)
    (V : ∀ k, v (k+1) = b k + a*v k)
    (N : ℕ) :
    u N-v N = a^N*(u 0-v 0) := by
  induction N with
  | zero => simp
  | succ k ih =>
    calc
      _ = a*(u k-v k) := by rw [U, V]; ring
      _ = _ := by rw [ih, pow_succ', mul_assoc]

/-!
The statement assumes the realized sequences of common contributions and token values directly. Their difference obeys an exact identity, allowing arbitrary real coefficients without requiring the sign comparisons of the previous bounds.
-/

/-!
# 34. Stability of residual channels

A skip connection delivers the old state alongside a learned increment. This is the structural idea behind [Deep Residual Learning for Image Recognition](https://arxiv.org/abs/1512.03385) by He and colleagues. What protects the incoming state from being erased by that increment? Scaling and depth enter together, and the answer depends on the size of differences across the branch.

We examine scalar blocks $`T(x)=x+hF(x)` under an explicit sensitivity hypothesis on the learned branch. The branch may be different in each block. By retaining both sides of a distance comparison we will obtain certificates for amplification and for distinguishability. Finally we examine the accumulated effect of small local implementation errors.
-/

/-!
## 34.1 An upper bound for a residual step

**Theorem.** Suppose $`|F(x)-F(y)|\le L|x-y|` for a given pair of inputs. Then the residual block with signed scale $`h` satisfies

$$`|T(x)-T(y)|\le(1+|h|L)|x-y|.`

This pairwise statement is suitable for a trajectory comparison even when one has information only about the pairs of inputs actually visited.

**Proof.** Expand the output difference and rearrange it as $`(x-y)+h(F(x)-F(y))`. Apply the triangle inequality. The modulus of the second term is $`|h|` times the branch difference in absolute value. Multiply the premise by the nonnegative number $`|h|` and use it to bound that contribution. The old difference contributes one further copy of $`|x-y|`. Factoring out that distance gives the result.
-/

def dSkip (F : ℝ → ℝ) (h x : ℝ) := x + h*F x

theorem dUpper (F : ℝ → ℝ) (h x y L : ℝ)
    (H : |F x-F y| ≤ L* |x-y|) :
    |dSkip F h x-dSkip F h y| ≤
      (1+|h| * L)* |x-y| := by
  have e : dSkip F h x-dSkip F h y =
      (x-y)+h*(F x-F y) := by
    unfold dSkip
    ring
  rw [e]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left H
    (abs_nonneg h)]

/-!
The scale is allowed either sign, so the proof places its absolute value outside the learned difference first. The final comparison receives the product inequality with the correct nonnegative multiplier already established.
-/

/-!
## 34.2 A lower bound for the same step

**Theorem.** Under the same pairwise hypothesis the output distance also satisfies

$$`(1-|h|L)|x-y|\le |T(x)-T(y)|.`

The estimate addresses cancellation by the learned branch. Its left side is most informative in the regime $`|h|L<1`, when the scalar coefficient is strictly positive.

**Proof.** Recover the old difference by taking the new difference and adding $`h(F(y)-F(x))`. By the triangle inequality the old distance is at most the new distance plus $`|h|` times the branch distance. Reversing the two arguments of an absolute difference leaves it unchanged. Apply the assumed upper bound to the branch distance. Move that contribution to the left and factor out $`|x-y|`. This yields the stated lower comparison with no need to construct an inverse block.
-/

theorem dLower (F : ℝ → ℝ) (h x y L : ℝ)
    (H : |F x-F y| ≤ L* |x-y|) :
    (1-|h| * L)* |x-y| ≤
      |dSkip F h x-dSkip F h y| := by
  have t := abs_add_le
    (dSkip F h x-dSkip F h y) (h*(F y-F x))
  have e : dSkip F h x-dSkip F h y +
      h*(F y-F x) = x-y := by
    unfold dSkip
    ring
  rw [e, abs_mul, abs_sub_comm (F y)] at t
  linarith [mul_le_mul_of_nonneg_left H
    (abs_nonneg h)]

/-!
The triangle inequality is instantiated on the recovered displacement. The local equality makes the left side reduce to the original distance. A symmetry rewrite aligns the branch distance with the premise before the arithmetic comparison.
-/

/-!
## 34.3 No collision at arbitrary depth

**Theorem.** Let two trajectories begin at distinct inputs and follow the same residual blocks. At every stage suppose the branch differences satisfy the upper hypothesis with coefficient $`L_k`, and $`|h_k|L_k<1`. Then the two states remain distinct at every finite horizon.

**Proof.** Start with the given separation. If the two current states are distinct, their absolute difference is strictly positive. The factor $`1-|h_k|L_k` is also strictly positive. Multiply the two quantities. The lower bound on a residual step makes the new distance at least this positive product. Hence the new states are distinct. Induct over the depth. This conclusion addresses exact collisions. It uses no uniform lower bound on the gap between $`|h_k|L_k` and one.
-/

theorem dNoCollision (F : ℕ → ℝ → ℝ)
    (x y h L : ℕ → ℝ) (init : x 0 ≠ y 0)
    (X : ∀ k, x (k+1) = dSkip (F k) (h k) (x k))
    (Y : ∀ k, y (k+1) = dSkip (F k) (h k) (y k))
    (p : ∀ k, |h k| * L k < 1)
    (H : ∀ k, |F k (x k)-F k (y k)| ≤
      L k* |x k-y k|) (N : ℕ) : x N ≠ y N := by
  induction N with
  | zero => exact init
  | succ k ih =>
    have a := mul_pos (sub_pos.mpr (p k))
      (abs_pos.mpr (sub_ne_zero.mpr ih))
    have b := dLower (F k) (h k) (x k) (y k)
      (L k) (H k)
    rw [X, Y]
    exact sub_ne_zero.mp (abs_pos.mp (a.trans_le b))

/-!
The induction hypothesis is a disequality of real numbers. The proof converts it to strict positivity of an absolute difference, applies the lower comparison and then converts the result back to disequality.
-/

/-!
## 34.4 An error added to the update

**Theorem.** Suppose the first input uses the exact residual rule and the second uses the same block with an additive error $`e` in the output. Under the branch hypothesis for $`x,y` the distance after this step is bounded by

$$`(1+|h|L)|x-y|+|e|.`

This estimate separates drift inherited from earlier discrepancies from the new perturbation injected at the current block.

**Proof.** Write the actual difference as $`T(x)-T(y)` plus the term $`-e`. The triangle inequality bounds its modulus by the distance of the two exact outputs plus the modulus of the error. Apply the previous upper bound to the exact difference at the current pair. The signs of the error and the residual multiplier never enter the final comparison.
-/

theorem dLocalError (F : ℝ → ℝ) (h x y L e : ℝ)
    (H : |F x-F y| ≤ L* |x-y|) :
    |dSkip F h x - (dSkip F h y + e)| ≤
      (1+|h| * L)* |x-y| + |e| := by
  have t := abs_add_le
    (dSkip F h x-dSkip F h y) (-e)
  have a : dSkip F h x - (dSkip F h y + e) =
      dSkip F h x-dSkip F h y + (-e) := by ring
  rw [abs_neg] at t
  rw [a]
  exact t.trans (add_le_add
    (dUpper F h x y L H) le_rfl)

/-!
The sign convention is encoded in the second output, where the error is added. Negating that error within the difference is justified before applying the upper comparison to the unperturbed pair.
-/

/-!
## 34.5 A finite accumulation formula

**Exercise.** Let $`D_k` be a distance record with $`D_0=0` and $`D_{k+1}\le qD_k+d` for a fixed $`q\ge0`. Show that $`D_N` is at most $`d` times the sum of $`q^j` over $`0\le j<N`. The formula must cover $`q=1` without a separate definition.

**Solution.** For zero iterations both sides vanish. For one more step substitute the prefix estimate in the recurrence, using nonnegativity of $`q`. This advances the power of every earlier contribution by one. The new charge supplies the term with exponent zero. These terms together form the geometric sum with one more term. Induction proves the bound. Retaining the sum avoids a denominator that could vanish precisely in the neutral case.
-/

theorem dAccum (D : ℕ → ℝ) (q d : ℝ)
    (init : D 0 = 0) (hq : 0 ≤ q)
    (H : ∀ k, D (k+1) ≤ q*D k + d)
    (N : ℕ) :
    D N ≤ d * ∑ i ∈ Finset.range N, q^i := by
  induction N with
  | zero => simp [init]
  | succ k ih =>
    have p := mul_le_mul_of_nonneg_left ih hq
    rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith [H k]

/-!
The successor formula for the sum is used in the version that removes the first term and shifts all the remaining indices. Pulling the common factor outside the shifted sum makes the inductive comparison apply directly.
-/

/-!
# 35. Centering inside a token

Attention averages across positions. Normalization often computes statistics across coordinates of a single position. Confusing those axes would mix unrelated observations and obscure which information is removed. Ba, Kiros and Hinton introduce the architecture in [Layer Normalization](https://arxiv.org/abs/1607.06450).

For one token $`x` with $`n` coordinates write $`m` for a supplied arithmetic mean. We specify it by the equation $`\sum x_i=nm`, so there is no implicit division by a dimension in the proofs. The calculations concern the channel before any learned output scaling or shift. Our aim is to understand centering as removal of a constant component and to quantify the energy carried away by that removal.
-/

/-!
## 35.1 The centered sum

**Theorem.** Suppose $`\sum_i x_i=nm` and define $`C_m(x)_i=x_i-m`. Then the sum of the centered coordinates is zero. The subscript keeps the centering value visible, so the same notation can be used later with a candidate center supplied by another token.

**Proof.** Sum the coordinate differences over the finite set of channels. Distributivity of subtraction across the sum gives the original total minus a sum of $`n` copies of $`m`. The latter equals the real number $`n` times $`m` by counting the channels. Replace the original total by the same expression using the mean equation. Their difference is exactly zero. The calculation makes explicit the algebraic condition on the chosen center that removes the constant component.
-/

def dCenter {n : ℕ} (x : Fin n → ℝ) (m : ℝ)
    (i : Fin n) := x i - m

theorem dCentered {n : ℕ} (x : Fin n → ℝ)
    (m : ℝ) (h : ∑ i, x i = n*m) :
    ∑ i, dCenter x m i = 0 := by
  unfold dCenter
  rw [Finset.sum_sub_distrib, h,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_self]

/-!
The channel count is represented by a finite ordinal. Rewriting the constant sum produces repeated addition, which is converted into multiplication by the real cast of the natural dimension before cancellation.
-/

/-!
## 35.2 Changing the origin of every channel

**Theorem.** If $`m` satisfies the mean equation for $`x`, then $`m+b` satisfies it for the shifted token $`i\mapsto x_i+b`. The centered token is identical before and after this common shift, for every real value of $`b`.

**Proof.** Expand the total of the shifted coordinates. It equals the old total plus $`n` copies of the shift. By the original mean equation this is $`nm+nb=n(m+b)`, proving the first claim. Fix a channel. Subtracting the shifted center from its shifted value gives $`x_i+b-(m+b)=x_i-m`. The two centered vectors therefore coincide at every coordinate. This calculation treats the change of reference in the statistics and the change in the input together.
-/

theorem dShift {n : ℕ} (x : Fin n → ℝ)
    (m b : ℝ) (h : ∑ i, x i = n*m) :
    (∑ i, (x i+b)) = n*(m+b) ∧
    dCenter (fun i => x i+b) (m+b) =
      dCenter x m := by
  constructor
  · rw [Finset.sum_add_distrib, h,
      Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · funext i
    unfold dCenter
    ring

/-!
The conjunction contains the transformed mean equation and the vector identity. The latter is proved by function extensionality. This keeps equality of the transformed statistics separate from equality of individual centered values.
-/

/-!
## 35.3 The price of another center

**Theorem.** Write $`V(x)=\sum_i x_i^2` for the unnormalized energy of a token. If $`m` is the arithmetic mean and $`b` any alternative center, then

$$`V(C_b(x))=V(C_m(x))+n(m-b)^2.`

The comparison measures the entire cost of replacing the token mean by a different scalar. There is no probabilistic assumption on how the alternative is selected.

**Proof.** In each channel write $`x_i-b=(x_i-m)+(m-b)`. Expand the square of that sum. The first group contributes the centered energy. The mixed group sums to twice the common displacement times the sum of centered coordinates. That sum is zero by the first result of this chapter. The last group contributes $`n` identical squared displacements, giving the identity.
-/

def dEnergy {n : ℕ} (x : Fin n → ℝ) :=
  ∑ i, (x i)^2

theorem dPrice {n : ℕ} (x : Fin n → ℝ)
    (m b : ℝ) (h : ∑ i, x i = n*m) :
    dEnergy (dCenter x b) =
      dEnergy (dCenter x m) + n*(m-b)^2 := by
  have e (i : Fin n) :
      (dCenter x b i)^2 =
      (dCenter x m i)^2 +
        2*(m-b)*dCenter x m i + (m-b)^2 := by
    unfold dCenter
    ring
  unfold dEnergy
  simp only [e, Finset.sum_add_distrib,
    ← Finset.mul_sum, dCentered x m h,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    mul_zero, add_zero]

/-!
The auxiliary polynomial identity is oriented to place the constant multiplier to the left of each centered coordinate. This lets the finite summation rule expose the centered sum directly. The last term is evaluated by counting channels.
-/

/-!
## 35.4 Centering contracts differences

**Theorem.** Suppose $`m,l` are means of tokens $`x,y` of the same width. Then the energy of their centered difference is bounded by the energy of the original difference,

$$`V(C_m(x)-C_l(y))\le V(x-y).`

This comparison allows each token to supply its own centering statistic.

**Proof.** The token $`z=x-y` has coordinate sum $`nm-nl=n(m-l)` by subtracting the mean equations. Its centered value at $`m-l` coincides with the difference of the two centered tokens by rearranging each component. Apply the price identity to $`z` with alternative center zero. The raw energy exceeds the centered energy by $`n(m-l)^2`, a nonnegative quantity because dimension and squares are nonnegative. Discard this quantity to obtain the inequality.
-/

theorem dCenterBound {n : ℕ}
    (x y : Fin n → ℝ) (m l : ℝ)
    (hx : ∑ i, x i = n*m) (hy : ∑ i, y i = n*l) :
    dEnergy (fun i =>
      dCenter x m i - dCenter y l i) ≤
    dEnergy (fun i => x i - y i) := by
  let z := fun i => x i-y i
  have h : ∑ i, z i = n*(m-l) := by
    unfold z
    rw [Finset.sum_sub_distrib, hx, hy]
    ring
  have e : (fun i => dCenter x m i -
      dCenter y l i) = dCenter z (m-l) := by
    funext i
    unfold dCenter z
    ring
  have p := dPrice z (m-l) 0 h
  have b : dCenter z 0 = z := by
    funext i
    simp [dCenter]
  rw [b, sub_zero] at p
  rw [e]
  change _ ≤ dEnergy z
  rw [p]
  exact le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))

/-!
The comparison is reduced to one token by taking the coordinate difference first. The final step combines an exact energy decomposition with nonnegativity of the discarded square, avoiding square roots or a norm instance.
-/

/-!
## 35.5 Two expressions for variance

**Exercise.** For a token $`x` with mean $`m`, show that the ordered sum of all squared pairwise differences equals $`2nV(C_m(x))`. Keep pairs with identical indices in the sum.

**Solution.** For each fixed reference coordinate $`x_j`, the sum over $`i` of $`(x_i-x_j)^2` equals the energy of the token centered at $`x_j`. Apply the price identity with this choice of alternative center. The inner sum becomes $`V(C_m(x))+n(m-x_j)^2`. Summing over $`j` gives $`n` copies of the first energy. Reversing the subtraction in the square of the second term does not affect its value, so its sum is another $`n` copies of the same energy. Combining them proves the stated expression.
-/

theorem dPairs {n : ℕ} (x : Fin n → ℝ)
    (m : ℝ) (h : ∑ i, x i = n*m) :
    (∑ j, ∑ i, (x i-x j)^2) =
      2*n*dEnergy (dCenter x m) := by
  have t (j : Fin n) :
      (∑ i, (x i-x j)^2) =
      dEnergy (dCenter x m) +
        n*(dCenter x m j)^2 := by
    have u : (m-x j)^2 = (dCenter x m j)^2 := by
      unfold dCenter
      ring
    rw [← u]
    exact dPrice x m (x j) h
  simp only [t, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold dEnergy
  ring

/-!
The reference coordinate serves as a separate center for each inner sum. The outer sum has one constant term and one term with a common scalar multiplier. Both reduce to the same energy after expansion.
-/

/-!
# 36. How normalization limits sensitivity

The denominator in a normalization layer often contains a positive offset. What can be proved about the sensitivity of this operation when the denominator is computed from the same data being rescaled? Zhang and Sennrich investigate a related architecture in [Root Mean Square Layer Normalization](https://arxiv.org/abs/1910.07467).

We use the units of total energy. Each token $`x` comes with a positive divisor $`s` satisfying $`s^2=V(x)+e`, where $`e` denotes the offset in these units. This formulation separates the algebraic estimate from any particular algorithm for computing a square root. We first analyze the radial step alone and then combine it with the preceding centering estimate.
-/

/-!
## 36.1 Energy after rescaling

**Theorem.** Let $`s>0` satisfy $`s^2=V(x)+e`. Define $`U_s(x)_i=x_i/s`. Then

$$`V(U_s(x))=1-e/s^2.`

The offset appears as a deficit relative to unit energy. Tracking it explicitly allows the same expression to be used whether the incoming token has been centered or arrives directly from a residual layer.

**Proof.** Each squared normalized coordinate equals $`x_i^2/s^2`. The squared divisor is independent of the channel, so the sum equals $`V(x)/s^2`. The defining equation for the divisor gives $`V(x)=s^2-e`. Substitute and distribute the division. Since $`s` is positive, the ratio of its square to itself equals one. Subtracting the remaining offset term gives the claimed value.
-/

def dRad {n : ℕ} (x : Fin n → ℝ) (s : ℝ)
    (i : Fin n) := x i / s

theorem dRadEnergy {n : ℕ}
    (x : Fin n → ℝ) (s e : ℝ)
    (hs : 0 < s) (H : s^2 = dEnergy x + e) :
    dEnergy (dRad x s) = 1-e/s^2 := by
  have p : dEnergy (dRad x s) = dEnergy x / s^2 := by
    unfold dEnergy dRad
    simp only [div_pow, Finset.sum_div]
  rw [p, show dEnergy x = s^2-e by linarith,
    sub_div, div_self (pow_ne_zero 2 hs.ne')]

/-!
The helper divides every coordinate by the supplied scalar. The first equality uses only finite sums and powers of a quotient. The divisor relation and its sign enter when converting the raw energy into a closed expression.
-/

/-!
## 36.2 Canceling the cross term

**Theorem.** For positive $`s,t` write $`D=V(x-y)` and $`B=V(U_s(x)-U_t(y))`. Before imposing any relation between the divisors and energies one has

$$`D-st B=(1-t/s)V(x)+(1-s/t)V(y).`

This cancellation isolates just two radial terms. There is no need to estimate a separate correlation between the tokens.

**Proof.** Expand the contribution of each coordinate on the left. The mixed term of the raw square is $`-2x_i y_i`. In the normalized square the corresponding term has denominator $`st`. Multiplication by $`st` restores the raw term, so subtraction cancels it. The two remaining squared coordinates have coefficients $`1-t/s` and $`1-s/t`. These coefficients are constant across channels and can be pulled outside the sums.
-/

def dDist {n : ℕ} (x y : Fin n → ℝ) :=
  dEnergy (fun i => x i-y i)

theorem dCross {n : ℕ} (x y : Fin n → ℝ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    dDist x y - s*t*dDist (dRad x s) (dRad y t) =
      (1-t/s)*dEnergy x + (1-s/t)*dEnergy y := by
  unfold dDist dEnergy dRad
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-!
The distance helper contains a squared energy throughout. The three scalar multipliers are distributed before grouping the sums. The coordinate identity uses only the two nonzero divisors derived from positivity.
-/

/-!
## 36.3 A nonnegative radial surplus

**Theorem.** If both divisors use the same nonnegative offset $`e`, with $`s^2=V(x)+e` and $`t^2=V(y)+e`, then the normalized squared distance $`B` and original distance $`D` satisfy $`st B\le D` for $`s,t>0`.

**Proof.** In the cancellation formula substitute $`s^2-e` and $`t^2-e` for the two raw energies. Rearrange the resulting expression over the common denominator $`st`. This gives

$$`D-st B=(s-t)^2(1+e/(st)).`

The first factor is a real square. In the second, $`st` is positive and $`e` is nonnegative. Hence the right side is nonnegative. The inequality follows by moving the normalized distance term to the other side. The common choice of offset is used in collecting the last factor.
-/

theorem dSurplus {n : ℕ} (x y : Fin n → ℝ)
    (s t e : ℝ) (hs : 0 < s) (ht : 0 < t)
    (he : 0 ≤ e) (X : s^2 = dEnergy x + e)
    (Y : t^2 = dEnergy y + e) :
    s*t*dDist (dRad x s) (dRad y t) ≤ dDist x y := by
  apply sub_nonneg.mp
  rw [dCross x y s t hs ht]
  have p : dEnergy x = s^2-e := by linarith
  have q : dEnergy y = t^2-e := by linarith
  rw [p, q]
  have a : (1-t/s)*(s^2-e) + (1-s/t)*(t^2-e) =
      (s-t)^2*(1+e/(s*t)) := by
    field_simp
    ring
  rw [a]
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg zero_le_one
      (div_nonneg he (mul_pos hs ht).le))

/-!
The cross term lemma rewrites the distance comparison into an inequality of scalars. The proof then factors that expression before using order properties. This makes the dependence on the common offset explicit.
-/

/-!
## 36.4 A uniform bound away from zero

**Theorem.** Under the preceding normalization assumptions the squared distance satisfies

$$`e V(U_s(x)-U_t(y))\le V(x-y).`

For a positive offset this provides a single comparison independent of the incoming energies and the number of coordinates. The multiplied form also makes sense for offset zero.

**Proof.** Both raw energies are nonnegative sums of squares, so $`s^2\ge e` and $`t^2\ge e`. If $`s\le t`, multiplication by $`s` gives $`st\ge s^2`. Otherwise multiplication by $`t` gives $`st\ge t^2`. Either way $`st\ge e`. Multiply by the nonnegative squared distance of the normalized pair. The resulting upper expression is bounded by the raw distance using the surplus theorem. Combining the inequalities proves the assertion.
-/

theorem dStableRad {n : ℕ} (x y : Fin n → ℝ)
    (s t e : ℝ) (hs : 0 < s) (ht : 0 < t)
    (he : 0 ≤ e) (X : s^2 = dEnergy x + e)
    (Y : t^2 = dEnergy y + e) :
    e*dDist (dRad x s) (dRad y t) ≤ dDist x y := by
  have pos (v : Fin n → ℝ) : 0 ≤ dEnergy v :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have p : e ≤ s*t := by
    rcases le_total s t with h|h
    · linarith [pos x,
        mul_le_mul_of_nonneg_left h hs.le]
    · linarith [pos y,
        mul_le_mul_of_nonneg_right h ht.le]
  apply le_trans _ (dSurplus x y s t e hs ht he X Y)
  exact mul_le_mul_of_nonneg_right p (pos _)

/-!
A single local nonnegativity lemma covers three energies, including that of the normalized difference. Ordering the divisors lets the proof compare their product with a squared divisor without invoking any square-root monotonicity theorem.
-/

/-!
## 36.5 Returning to a centered layer

**Exercise.** Let $`m,l` be the means of $`x,y`. Write $`u=C_m(x)` and $`v=C_l(y)`. Given positive divisors with $`s^2=V(u)+e` and $`t^2=V(v)+e` for the same $`e\ge0`, bound the normalized squared distance after centering by the original input distance. Keep the offset on the left as a multiplier.

**Solution.** The uniform radial estimate is valid for every input vector. Apply it to the two centered vectors with the given divisor equations. The left side is $`e V(U_s(u)-U_t(v))` and the upper bound is $`V(u-v)`. By the contraction property of centering this last energy is at most $`V(x-y)`. Transitivity gives the desired comparison. The two tokens need neither a common mean nor a common divisor.
-/

theorem dLayerBound {n : ℕ}
    (x y : Fin n → ℝ) (m l s t e : ℝ)
    (hx : ∑ i, x i = n*m) (hy : ∑ i, y i = n*l)
    (hs : 0 < s) (ht : 0 < t) (he : 0 ≤ e)
    (X : s^2 = dEnergy (dCenter x m) + e)
    (Y : t^2 = dEnergy (dCenter y l) + e) :
    e * dDist (dRad (dCenter x m) s)
      (dRad (dCenter y l) t) ≤ dDist x y := by
  have p := dStableRad (dCenter x m)
    (dCenter y l) s t e hs ht he X Y
  exact p.trans (dCenterBound x y m l hx hy)

/-!
The intermediate squared distance is the same expression in both previously verified results. The formal proof specializes the radial estimate first, then uses transitivity with the centering comparison. The mean equations are needed only in the second step.
-/

/-!
# 37. Attention in blocks

Consider a long context whose source values cannot all reside in the fastest memory at once. Can a query be processed in pieces without changing the real-number expression for its output? Dao and colleagues address the computational setting in [FlashAttention](https://arxiv.org/abs/2205.14135). The mathematical task here is to find a representation of the partial answer that survives a change of scale.

We keep one scalar value channel and already transformed scores. Arithmetic is exact throughout. The proofs account for block boundaries and rescaling, leaving hardware performance and the rounding behavior of floating-point exponentials outside the model. A central issue is how to combine summaries when only the accumulated mass and weighted total remain available.
-/

/-!
## 37.1 Sufficient statistics for a read

**Theorem.** Let $`s_j` be the unnormalized scores for one query, with positive sum. Write $`M=\sum_j s_j` and $`B=\sum_j s_j x_j`. The read using the normalized row of Chapter 31 equals $`B/M`. Thus these two totals supply an exact scalar output without storing the individual normalized weights.

**Proof.** Replace each normalized entry in the read by $`s_j/M`. Multiplication by $`x_j` yields the quotient $`(s_jx_j)/M`. Here the same total occurs for every $`j`, so the finite sum of quotients equals the quotient of the sum by $`M`. The sum in the numerator is exactly $`B`. Positivity of the total allows us equivalently to check the identity after multiplication by $`M`.
-/

theorem dTotals {n : ℕ} (s x : Fin n → ℝ)
    (h : 0 < ∑ i, s i) :
    dRead (dNormalize s) x =
      dRead s x / (∑ i, s i) := by
  apply (eq_div_iff h.ne').mpr
  unfold dRead dNormalize
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-!
The unnormalized total is represented by the same read function as the final answer. After clearing the common denominator the proof works coordinate by coordinate, with the strict positivity hypothesis available to the field simplifier.
-/

/-!
## 37.2 Two blocks with independent scales

**Theorem.** Suppose two blocks have masses $`M,N` and weighted totals $`B,C`. They are stored using positive multipliers $`a,b`, respectively. To combine them at a new positive scale $`t`, multiply the stored pairs by $`t/a` and $`t/b` before addition. If $`M+N>0`, the ratio of combined weighted total to mass is $`(B+C)/(M+N)`.

**Proof.** Expand the numerator as $`(t/a)(aB)+(t/b)(bC)`. Cancel the two original scales, leaving $`t(B+C)`. The same calculation in the denominator gives $`t(M+N)`. The combined denominator is positive by the assumptions, so the common factor $`t` cancels from the ratio. Neither original block needs to be normalized on its own, which is useful when a whole block is masked.
-/

theorem dRescale (M N B C a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h : 0 < M+N) :
    (t/a*(a*B) + t/b*(b*C)) /
    (t/a*(a*M) + t/b*(b*N)) =
      (B+C)/(M+N) := by
  have f (x y : ℝ) :
      t/a*(a*x) + t/b*(b*y) = t*(x+y) := by
    field_simp
  rw [f, f]
  apply (div_eq_div_iff (mul_pos ht h).ne' h.ne').mpr
  ring

/-!
The local equality deals with a generic pair of block totals. Using it twice aligns the scales of numerator and denominator before cancellation. The original scales occur only inside that equality.
-/

/-!
## 37.3 A running change of representation

**Theorem.** Let $`x_k` be a stream of real contributions and let $`a_k>0` be arbitrary scales. Start with $`z_0=0` and use the recurrence

$$`z_{k+1}=(a_{k+1}/a_k)z_k+a_{k+1}x_k.`

Then $`z_N=a_N\sum_{k<N}x_k`. Contributions may represent either mass or weighted values. The choice of scales can change at every step.

**Proof.** The empty total is zero. For the next index substitute the prefix identity for $`z_k`. Its current factor $`a_k` cancels the denominator in the transport term. What remains is the prefix total times $`a_{k+1}`. The new contribution carries the same factor. Factor it out and append $`x_k` to the previous finite sum. The resulting expression is the desired representation at the successor horizon.
-/

theorem dRunning (x a z : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (init : z 0 = 0)
    (H : ∀ k, z (k+1) =
      a (k+1)/a k*z k + a (k+1)*x k)
    (N : ℕ) :
    z N = a N * ∑ k ∈ Finset.range N, x k := by
  induction N with
  | zero => simp [init]
  | succ k ih =>
    rw [H, ih, Finset.sum_range_succ]
    have h := ha k
    field_simp

/-!
The running identity concerns a single accumulator, allowing it to be applied to several channels with the same sequence of scales. Only the scale at the preceding index needs to be canceled during induction.
-/

/-!
## 37.4 The final ratio at arbitrary length

**Theorem.** Run two accumulators by the preceding recurrence, using identical positive scales. Feed the first the terms $`s_kx_k` and the second the terms $`s_k`. Whenever the total score at horizon $`N` is positive, the ratio of their states is exactly the normalized weighted sum for that prefix.

**Proof.** The running identity gives numerator state $`a_N\sum_{k<N}s_kx_k` and denominator state $`a_N\sum_{k<N}s_k`. The realized scale $`a_N` is common, even if the intervening scales changed in response to data. The denominator state is strictly positive as a product of positive numbers. Cross multiplication reduces the desired ratio equality to commutation of that final scale with the accumulated sums. Thus no sequence of intermediate renormalizations survives in the final ratio.
-/

theorem dOnline (x s a u v : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hu : u 0 = 0)
    (hv : v 0 = 0)
    (U : ∀ k, u (k+1) =
      a (k+1)/a k*u k + a (k+1)*(s k*x k))
    (V : ∀ k, v (k+1) =
      a (k+1)/a k*v k + a (k+1)*s k)
    (N : ℕ) (p : 0 < ∑ i ∈ Finset.range N, s i) :
    u N/v N =
      (∑ i ∈ Finset.range N, s i*x i) /
      (∑ i ∈ Finset.range N, s i) := by
  rw [dRunning (fun k => s k*x k) a u ha hu U N,
    dRunning s a v ha hv V N]
  apply (div_eq_div_iff (mul_pos (ha N) p).ne'
    p.ne').mpr
  ring

/-!
The two applications of the running identity are instantiated with different contribution sequences and the same scale sequence. The positive total is required only at the requested horizon, leaving earlier zero-mass prefixes admissible.
-/

/-!
## 37.5 Can two block averages be averaged?

**Exercise.** Two nonempty blocks have positive masses $`m,n` and normalized answers $`x,y`. Characterize exactly when their equally weighted average gives the correct combined answer. Preserve the possibility that the block answers happen to agree.

**Solution.** The combined weighted answer is $`(mx+ny)/(m+n)`. Compare it with $`(x+y)/2`. Multiplying through by the positive denominators makes the equality equivalent to $`2(mx+ny)=(m+n)(x+y)`. Bring all terms to one side and factor. The resulting equation is $`(m-n)(x-y)=0`. A product of real numbers is zero precisely when at least one factor vanishes. Therefore equality holds precisely for equal masses or equal answers. The calculation also shows why preserving the mass is essential for arbitrary subsequent merges.
-/

theorem dAverages (m n x y : ℝ)
    (hm : 0 < m) (hn : 0 < n) :
    (m*x+n*y)/(m+n) = (x+y)/2 ↔
      m = n ∨ x = y := by
  rw [div_eq_div_iff (add_pos hm hn).ne'
    (by norm_num : (2 : ℝ) ≠ 0)]
  have e : (m*x+n*y)*2 - (x+y)*(m+n) =
      (m-n)*(x-y) := by ring
  rw [← sub_eq_zero, e, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-!
This is an equivalence, so clearing denominators uses both nonzero proofs. A polynomial identity converts the comparison to a product of two differences, after which the real zero-product rule gives both alternatives.
-/

/-!
# 38. A state for linear attention

Can a prefix be compressed before the next query is known? A weighted total formed from one query generally needs the query itself. In [Transformers are RNNs](https://arxiv.org/abs/2006.16236), Katharopoulos and colleagues exploit factorizations of the attention score to move computation ahead of the query.

Our scores have the form of a finite pairing between a query feature vector and a key feature vector. We investigate exactly which state suffices for scalar values. The distinction between sequence length and feature dimension will be explicit. The argument concerns exact factorization in the stated feature space, leaving open the accuracy of any approximation used to obtain those features.
-/

/-!
## 38.1 Move the query past the sum

**Theorem.** For $`m` key vectors $`K_i` in $`n` feature coordinates, scalar values $`v_i` and query $`q`, put $`z_j=\sum_i v_i K_{ij}`. Then

$$`R(q,z)=\sum_i v_i R(q,K_i).`

Here the read notation denotes the ordinary pairing even when the features have signs. The stored vector $`z` is determined before the query is supplied.

**Proof.** Expand the read on $`z` as a sum over feature coordinates. Insert the value-weighted key sum and distribute the query coordinate. Exchange the feature and position sums. For a fixed position $`i`, move the value factor $`v_i` to the outside. The remaining feature sum is $`R(q,K_i)`, proving the desired identity without a normalization assumption.
-/

theorem dFeatures {m n : ℕ}
    (K : Fin m → Fin n → ℝ)
    (q : Fin n → ℝ) (v : Fin m → ℝ) :
    dRead q (dRoute v K) =
      ∑ i, v i * dRead q (K i) := by
  unfold dRead dRoute
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-!
The earlier routing operation is reused to form a feature summary from the values and key table. The two sums have different index types, enforcing the distinction between position coordinates and feature coordinates.
-/

/-!
## 38.2 The denominator has its own state

**Theorem.** Let $`s_i=R(q,K_i)` and suppose $`\sum_i s_i>0`. Alongside the vector $`z` from the previous theorem store $`b_j=\sum_i K_{ij}`. The normalized answer at query $`q` equals

$$`R(q,z)/R(q,b).`

These states use the same feature coordinates, and neither contains any of the query coefficients.

**Proof.** The total-score formula expresses the desired answer as the quotient of $`\sum_i s_i v_i` and $`\sum_i s_i`. Commute the factors of each numerator term and apply the previous theorem to obtain $`R(q,z)`. Apply the same identity with all values equal to one. The resulting read is the denominator since the factors of one disappear. The positive total ensures the quotient has the intended normalization.
-/

theorem dTwoStates {m n : ℕ}
    (K : Fin m → Fin n → ℝ)
    (q : Fin n → ℝ) (v : Fin m → ℝ)
    (p : 0 < ∑ i, dRead q (K i)) :
    dRead (dNormalize
      (fun i => dRead q (K i))) v =
    dRead q (dRoute v K) /
      dRead q (dRoute (fun _ => 1) K) := by
  rw [dTotals _ v p, dFeatures, dFeatures]
  have h : dRead (fun i => dRead q (K i)) v =
      ∑ i, v i*dRead q (K i) := by
    unfold dRead
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  simp only [one_mul]

/-!
The all-ones channel is expressed as a constant function on the position type. This permits exactly the same theorem to process it as the value channel. The numerator requires a separate rearrangement of scalar factors.
-/

/-!
## 38.3 Prefix memory for an unseen query

**Theorem.** A feature state starts at zero and updates by $`z_{k+1,j}=z_{k,j}+v_k K_{kj}`. For any query $`q` at any horizon $`N`,

$$`R(q,z_N)=\sum_{k<N}v_k R(q,K_k).`

The query is tested against the state after processing the prefix, so the update itself requires no knowledge of that query.

**Proof.** The pairing with the initial state is zero, matching the empty prefix. At the next step distribute the query across the sum of the old state and the new value-weighted key. The old read remains, and the new contribution is $`v_k` times the read on $`K_k`. Apply the induction hypothesis to the first term. Appending the new contribution to the earlier sum proves the formula.
-/

theorem dMemory {n : ℕ}
    (z K : ℕ → Fin n → ℝ) (v : ℕ → ℝ)
    (init : ∀ j, z 0 j = 0)
    (H : ∀ k j, z (k+1) j =
      z k j + v k*K k j)
    (q : Fin n → ℝ) (N : ℕ) :
    dRead q (z N) =
      ∑ k ∈ Finset.range N, v k*dRead q (K k) := by
  induction N with
  | zero => simp [dRead, init]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold dRead
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [H]
    ring

/-!
The prefix is indexed by natural numbers while the state coordinates have a fixed finite type. The successor argument rewrites a sum over time into a previous read and a new term before expanding feature coordinates.
-/

/-!
## 38.4 What a compressed state cannot see

**Theorem.** Suppose a perturbation $`u` of stored values satisfies $`\sum_i u_i K_{ij}=0` in every feature coordinate. Then replacing $`v` by $`v+u` leaves the unnormalized value response identical for every query. In particular the identity is simultaneous over arbitrary feature queries.

**Proof.** Compute the new stored vector at a coordinate $`j`. The sum over positions splits into the old weighted key sum and the weighted sum using $`u`. The latter is zero by the hypothesis. Thus the complete stored vector is unchanged, by equality in each coordinate. For a given query, express both unnormalized responses as reads of their respective stored vectors using the factorization theorem. Their equality follows from equality of those vectors. The argument uses no specific query property.
-/

theorem dUnseen {m n : ℕ}
    (K : Fin m → Fin n → ℝ)
    (v u : Fin m → ℝ)
    (h : ∀ j, dRoute u K j = 0)
    (q : Fin n → ℝ) :
    (∑ i, (v i+u i)*dRead q (K i)) =
      ∑ i, v i*dRead q (K i) := by
  have p : dRoute (fun i => v i+u i) K =
      dRoute v K := by
    funext j
    have a := h j
    unfold dRoute at a ⊢
    rw [show (∑ i, (v i+u i)*K i j) =
        (∑ i, v i*K i j) + ∑ i, u i*K i j by
      simp only [add_mul, Finset.sum_add_distrib]]
    rw [a, add_zero]
  rw [← dFeatures K q (fun i => v i+u i),
    ← dFeatures K q v, p]

/-!
The essential intermediate object is an equality of feature vectors. The proof establishes it before using any particular query. Rewriting the two response sums by the feature identity then completes the comparison.
-/

/-!
## 38.5 Perfect retrieval from matching features

**Exercise.** Suppose for a specified query $`q` all key pairings vanish except at position $`j`, where the pairing is one. Show that reading the compressed value state returns $`v_j` exactly. Use a single condition containing both the match and the mismatches.

**Solution.** Write the pairing with key $`i` as the indicator of $`j=i`. The feature identity replaces the read of the stored vector by the sum over positions of their values times these indicators. Distribute multiplication into the indicator cases. For a mismatch the term becomes zero, while for a match it is the original value. Since $`j` belongs to the finite position set, precisely its contribution remains. The resulting scalar is $`v_j`, regardless of the values at any of the other positions.
-/

theorem dRetrieve {m n : ℕ}
    (K : Fin m → Fin n → ℝ)
    (v : Fin m → ℝ) (q : Fin n → ℝ) (j : Fin m)
    (matchKey : ∀ i, dRead q (K i) =
      if j = i then 1 else 0) :
    dRead q (dRoute v K) = v j := by
  rw [dFeatures]
  simp only [matchKey, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-!
The key condition fixes an orientation for the equality test so the finite indicator sum matches the library lemma directly. The final membership statement concerns the full finite set of positions.
-/

/-!
# 39. Selective memory in a sequence

A sequence layer can update its state by a coefficient chosen from the current token. In [Mamba](https://arxiv.org/abs/2312.00752), Gu and Dao develop selective state space models for sequence processing. We examine the scalar recurrence $`z_{k+1}=a_kz_k+b_k` as a setting where memory, forgetting and block composition can be quantified exactly.

The coefficients below are realized numbers. They may come from a complicated upstream network. When comparing two states with the same coefficients, we are measuring how already written information is transported. A comparison that changes the future coefficients as well would need to account separately for that source of variation. This distinction will be especially clear in the single-write experiment.
-/

/-!
## 39.1 A summary for two consecutive blocks

**Theorem.** Represent an affine state transformation by its pair $`(a,b)`, acting as $`z\mapsto az+b`. If a first block has summary $`p=(a,b)` and a later block has summary $`q=(c,d)`, the composite in chronological order has summary

$$`p\star q=(ca,cb+d).`

The second block acts on the entire result of the first, including any information added there.

**Proof.** Pass the original state through the first block, obtaining $`az+b`. Substitute this expression into the second block. The output is $`c(az+b)+d`. Distribute the second multiplier to obtain $`(ca)z+(cb+d)`. The coefficient and the added term are exactly those in the proposed summary. The order in the expression for the added term records which transformation occurred later.
-/

def dApply (p : ℝ × ℝ) (z : ℝ) := p.1*z+p.2

def dJoin (p q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1*p.1, q.1*p.2 + q.2)

theorem dSequential (p q : ℝ × ℝ) (z : ℝ) :
    dApply (dJoin p q) z =
      dApply q (dApply p z) := by
  change q.1*p.1*z + (q.1*p.2 + q.2) =
    q.1*(p.1*z+p.2)+q.2
  ring

/-!
The ordered pair stores the multiplier first and the write second. Expanding its projection functions by a definitional change of goal produces an identity in the scalar coordinates. This fixes the chronological convention for later composition.
-/

/-!
## 39.2 Regrouping a scan

**Theorem.** The chronological product on affine summaries is associative. For arbitrary block summaries $`p,q,r`,

$$`(p\star q)\star r=p\star(q\star r).`

The equality concerns both stored coefficients. It is therefore available before supplying any particular input state, which is important when merging summaries in parallel.

**Proof.** For the multiplier coordinate, expanding either grouping produces the product of the three multipliers in reverse chronological order, with only a change of parentheses. For the added coordinate, the first write is multiplied by both later multipliers. The middle write is multiplied only by the last, and the final write is unscaled. Distributing multiplication over addition in the two groupings gives these same three contributions. Equality of both coordinates proves equality of the ordered pairs.
-/

theorem dAssociative (p q r : ℝ × ℝ) :
    dJoin (dJoin p q) r =
      dJoin p (dJoin q r) := by
  apply Prod.ext
  · change r.1*(q.1*p.1) = r.1*q.1*p.1
    ring
  · change r.1*(q.1*p.2+q.2)+r.2 =
      r.1*q.1*p.2 + (r.1*q.2+r.2)
    ring

/-!
Product extensionality produces independent goals for the multiplier and the write. The explicit target expressions unpack the nested pair projections. Their comparison uses only associativity and distributivity in the real numbers.
-/

/-!
## 39.3 A summary for any prefix

**Theorem.** Let $`p_k` be the transformation at index $`k`. Start the summary at $`(1,0)` and append each $`p_k` by the chronological product. If a state sequence satisfies $`z_{k+1}=p_k(z_k)`, then applying the summary of length $`N` to $`z_0` gives $`z_N`.

**Proof.** The empty summary acts by multiplication by one and addition of zero, so the initial state is recovered. At a successor index the definition joins the previous summary with the next transformation. By the two-block identity its action first applies the previous summary and then the next transformation. Replace the intermediate result by $`z_k` using induction. The stipulated update gives $`z_{k+1}`, which completes the prefix identity for arbitrary length.
-/

def dSummary (p : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k+1 => dJoin (dSummary p k) (p k)

theorem dPrefix (p : ℕ → ℝ × ℝ) (z : ℕ → ℝ)
    (H : ∀ k, z (k+1) = dApply (p k) (z k))
    (N : ℕ) :
    dApply (dSummary p N) (z 0) = z N := by
  induction N with
  | zero => simp [dSummary, dApply]
  | succ k ih =>
    rw [dSummary, dSequential, ih, H k]

/-!
The implementation builds a summary by extending a prefix. The proof applies the two-block semantic identity before substituting the induction hypothesis. This separates the representation of a state transition from the sequence of states itself.
-/

/-!
## 39.4 Exactly how much survives

**Theorem.** Suppose two trajectories $`x,y` use identical multipliers $`a_k` and writes $`b_k`, starting from possibly different initial states. At horizon $`N`,

$$`x_N-y_N=(x_0-y_0)\prod_{k<N}a_k.`

The identity records the full signed dependence on an initial discrepancy under the specified future coefficients.

**Proof.** At time zero the product is empty and equals one. Subtract the two recurrences at the next time. Their writes are identical and disappear. Factor the common multiplier to leave $`a_k(x_k-y_k)`. By induction the parenthesized difference is the initial difference multiplied by all preceding multipliers. Append the current multiplier, using commutativity in the scalar product, to obtain the claimed formula at the next index. No factor has been divided out.
-/

theorem dMemoryProduct (a b x y : ℕ → ℝ)
    (X : ∀ k, x (k+1) = a k*x k + b k)
    (Y : ∀ k, y (k+1) = a k*y k + b k) (N : ℕ) :
    x N-y N =
      (x 0-y 0)*∏ k ∈ Finset.range N, a k := by
  induction N with
  | zero => simp
  | succ k ih =>
    calc
      _ = a k*(x k-y k) := by
        rw [X, Y]
        ring
      _ = _ := by
        rw [ih, Finset.prod_range_succ]
        ring

/-!
Both update assumptions depend on the same sequences of coefficients. This is used at the subtraction step, where a single write term cancels. The product expansion remains valid for zero and negative multipliers.
-/

/-!
## 39.5 Splitting old state from a new write

**Exercise.** Consider a scalar gate $`a_k` in $`[0,1]` and state update $`z_{k+1}=a_k z_k+(1-a_k)x_k`. If the initial value and all incoming values lie in a common interval $`[l,u]`, prove that every state lies in that interval. Allow the gate to vary freely over time.

**Solution.** At the initial index the premise supplies both bounds. Suppose $`z_k` is in the interval. The gate and its complement are nonnegative. Multiply the bounds for $`z_k` by $`a_k` and the bounds for $`x_k` by its complement. Adding the lower comparisons gives $`a_kl+(1-a_k)l=l` as a lower bound. Adding the upper comparisons gives $`u` as the upper bound. This proves the successor assertion and hence the result at all indices.
-/

theorem dGateRange (a x z : ℕ → ℝ) (l u : ℝ)
    (g : ∀ k, 0 ≤ a k ∧ a k ≤ 1)
    (v : ∀ k, l ≤ x k ∧ x k ≤ u)
    (start : l ≤ z 0 ∧ z 0 ≤ u)
    (H : ∀ k, z (k+1) =
      a k*z k + (1-a k)*x k) (N : ℕ) :
    l ≤ z N ∧ z N ≤ u := by
  induction N with
  | zero => exact start
  | succ k ih =>
    obtain ⟨p,q⟩ := g k
    have r := sub_nonneg.mpr q
    rw [H]
    constructor
    · linarith [mul_le_mul_of_nonneg_left ih.1 p,
        mul_le_mul_of_nonneg_left (v k).1 r]
    · linarith [mul_le_mul_of_nonneg_left ih.2 p,
        mul_le_mul_of_nonneg_left (v k).2 r]

/-!
The gate bounds yield one nonnegative multiplier for each input to the update. The lower and upper endpoints are propagated separately. The proof does not depend on statistical independence between the gates and the states.
-/

/-!
# 40. A learning rule carried by the context

Could a sequence layer implement an update of a temporary predictor while leaving the network parameters untouched? Von Oswald and colleagues explore such a construction in [Transformers learn in-context by gradient descent](https://arxiv.org/abs/2212.07677). Here we derive an explicit correspondence for linear regression and a linear attention read.

A context contains examples $`A_i` with scalar labels $`y_i`. Let $`w` denote a temporary coefficient vector. We use residuals $`r_i=y_i-R(A_i,w)`, so the correction is added to the predictor. This sign is opposite to the residual convention in Part II. We ask what the proposed computation implements, without assuming that a training procedure will discover these particular weights or representations.
-/

/-!
## 40.1 The correction encoded by residuals

**Theorem.** Store the residual-weighted sum $`z_j=\sum_i r_i A_{ij}`. For a proposed direction $`v` and step $`h`, consider the squared residual energy after subtracting $`hR(A_i,v)` from each current residual. It equals

$$`V(r)-2hR(v,z)+h^2\sum_i R(A_i,v)^2.`

Thus the stored vector represents the negative linear coefficient of the half-squared loss in every direction.

**Proof.** Expand the square at each example. Sum constant terms and squared prediction changes separately. The mixed term contains the sum of $`r_i R(A_i,v)`. Each pairing equals $`R(v,A_i)` by exchanging the real factors at every coordinate. Apply the feature-state identity to move the common direction outside the sum of weighted features. The mixed term becomes $`-2hR(v,z)`, as asserted.
-/

theorem dCorrection {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (v : Fin n → ℝ) (h : ℝ) :
    dEnergy (fun i => r i-h*dRead (A i) v) =
      dEnergy r - 2*h*dRead v (dRoute r A) +
      h^2 * ∑ i, (dRead (A i) v)^2 := by
  rw [dFeatures]
  unfold dEnergy
  rw [Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : dRead v (A i) = dRead (A i) v := by
    simp only [dRead, mul_comm]
  rw [e]
  ring

/-!
The formal statement permits any current residual vector. It expands the proposed response exactly and identifies the first-order coefficient through the earlier feature summary. The full quadratic energy is retained.
-/

/-!
## 40.2 A gradient step as an attention read

**Theorem.** Let $`w^+=w+h z` with $`z` the residual-weighted sum. For every query $`q`, the updated prediction is

$$`R(q,w)+h\sum_i r_i R(q,A_i).`

The second term is a linear attention read using the context features as keys and the residuals as scalar values. There is no row normalization in this identity.

**Proof.** Expand the query pairing against $`w+h z`. Distribute the query coefficient over both terms at each coordinate. Separate the two sums and move the common multiplier $`h` outside the second. The first sum is the prior prediction. The second is the query read on the residual state. The feature factorization moves the query past the stored sum and yields exactly the displayed attention expression.
-/

def dAdapt {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (r : Fin m → ℝ) (w : Fin n → ℝ)
    (h : ℝ) (j : Fin n) := w j + h*dRoute r A j

theorem dContext {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (w q : Fin n → ℝ) (h : ℝ) :
    dRead q (dAdapt A r w h) =
      dRead q w + h * ∑ i, r i*dRead q (A i) := by
  rw [← dFeatures]
  unfold dRead dAdapt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-!
The summary is reconstructed on the right by applying the feature identity backward. Both expressions then sum over parameter coordinates, where equality follows from distributivity. The predictor and query keep distinct roles in the statement.
-/

/-!
## 40.3 A context with orthonormal rows

**Theorem.** Suppose the context features obey $`R(A_j,A_i)=\mathbf1_{j=i}`. At any context position $`j` the preceding update gives

$$`R(A_j,w^+)=R(A_j,w)+h r_j.`

The orthogonality assumption is imposed on the complete feature table, while the initial predictor and residual vector may be arbitrary.

**Proof.** Take the query to be the feature row $`A_j` in the attention representation of the gradient update. Each residual $`r_i` is multiplied by the pairing of its key with the selected query. By assumption the coefficient vanishes for every other context item and equals one for the selected item. Hence the sum returns precisely $`r_j`. Restore the multiplier and the prior prediction to obtain the stated response at $`j`.
-/

theorem dOrtho {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (w : Fin n → ℝ) (h : ℝ)
    (H : ∀ j i, dRead (A j) (A i) =
      if j = i then 1 else 0) (j : Fin m) :
    dRead (A j) (dAdapt A r w h) =
      dRead (A j) w + h*r j := by
  have p := dRetrieve A r (A j) j (H j)
  rw [dContext, ← dFeatures, p]

/-!
The exact retrieval statement from the feature memory chapter is used with the residuals as values. The final chain of rewrites identifies the learned correction by the single selected feature row.
-/

/-!
## 40.4 Repeating the internal learner

**Theorem.** Assume orthonormal context rows as above. Starting from $`w_0`, repeatedly apply the update with constant step $`h`, recomputing residuals $`r_{k,i}=y_i-R(A_i,w_k)` each time. Then every context coordinate satisfies

$$`r_{N,j}=(1-h)^N r_{0,j}.`

The residuals supplied to later layers are computed from the updated predictor. The formula describes that feedback, including the possibility of a signed multiplier.

**Proof.** At the initial horizon the power equals one. The orthonormal update identity adds $`h r_{k,j}` to the current prediction. Subtracting this prediction from the unchanged label gives $`r_{k,j}-h r_{k,j}=(1-h)r_{k,j}`. Substitute the previous power formula for that residual and combine the new multiplier with the old power. This completes the induction at any selected context coordinate.
-/

theorem dRepeat {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (r : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ)
    (h : ℝ) (H : ∀ j i, dRead (A j) (A i) =
      if j = i then 1 else 0)
    (R : ∀ k j, r k j = y j-dRead (A j) (w k))
    (W : ∀ k, w (k+1) = dAdapt A (r k) (w k) h)
    (N : ℕ) (j : Fin m) :
    r N j = (1-h)^N*r 0 j := by
  induction N with
  | zero => simp
  | succ k ih =>
    calc
      _ = (1-h)*r k j := by
        rw [R (k+1), W, dOrtho A _ _ _ H,
          R k j]
        ring
      _ = _ := by rw [ih, pow_succ', mul_assoc]

/-!
Two trajectory equations are used here. The first binds each residual to a label and prediction. The second specifies the temporary predictor update. Keeping them separate makes explicit where the current labels enter each repeated read.
-/

/-!
## 40.5 A query the learner cannot change

**Exercise.** Drop the orthonormality assumption. Suppose instead a test query $`q` has zero pairing with every context key. Show that any sequence of the specified adaptation steps leaves the prediction at $`q` unchanged, even with variable step sizes and arbitrary residual values.

**Solution.** The update formula for a query consists of its previous prediction plus an attention sum. Every summand of that sum has the factor $`R(q,A_i)`, zero by hypothesis. The full correction is therefore zero independently of the residuals and the chosen multiplier. Induct from the initial prediction. The new prediction equals the preceding one, which equals the original one by the induction hypothesis. The span of the available features imposes this limitation for any choice of labels.
-/

theorem dBlind {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (q : Fin n → ℝ)
    (r : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ)
    (h : ℕ → ℝ) (H : ∀ i, dRead q (A i) = 0)
    (W : ∀ k, w (k+1) =
      dAdapt A (r k) (w k) (h k))
    (N : ℕ) : dRead q (w N) = dRead q (w 0) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [W, dContext]
    simp [H, ih]

/-!
The recurrence is deliberately stated for arbitrary correction values. The proof uses only their multipliers in the context read. The fixed feature table is the sole geometric hypothesis behind the invariant.
-/

end C29
end
