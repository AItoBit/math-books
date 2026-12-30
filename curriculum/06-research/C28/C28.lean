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
namespace C28
open Matrix
open scoped BigOperators Matrix

/-!
# Scientific Machine Learning

## What did the solver learn?

A surrogate is trained to predict a field from a small collection of sensors. Its predictions match a physical equation at the points on a grid. Its validation loss is small. A user now changes the mesh, queries the field between sensors and feeds the result back into the model for the next time step.

Which guarantees have traveled with the prediction? This book follows that question through four operations. We measure a residual, impose structure on an update, learn an operator on sampled fields and estimate the consequences for a final scientific quantity.

Our main objects are finite. This choice allows us to put the field, the sampled equation, the learned correction and the measuring instrument into the same calculation. A continuum interpretation requires further analysis of how those objects change under refinement.

## Prerequisites and notation

The starting points are C10, Numerical PDE, and C12, Mathematics of Machine Learning. We assume familiarity with residuals, linear algebra, finite differences and empirical risk. No experience with a proof assistant is needed to follow the mathematical arguments.

An index on a finite grid may range over the first $`n` natural numbers or belong to the finite type with $`n` elements. Both start at zero. The former convention facilitates comparisons with adjacent grid points. The latter makes incompatible matrix dimensions visible to the type checker. We specify the range of a sum whenever the domain could be ambiguous.

The symbol for a field can refer to a sampled vector. The inner product, scaling by grid spacing and normalization by the number of samples have to be read from each definition. A bound stated for a raw sum should be used with its stated units.

## Reading the evidence

Each of the 160 theorem proofs and 20 exercise solutions is paired with a named Lean proof. The chapter introductions locate these results in the research literature. Cited work, informal motivation, modeling choices and suggestions for experimentation are outside the proof inventory. A named formal result applies under its own hypotheses.

On the first page of each pair, read the mathematical argument or attempt the exercise before looking at the solution. Turn to the next page for the complete code and a guide to the formal steps. In the proof finder at the end, select a declaration to return to its source page.

Watch for conditional estimates. A coercivity constant, a bound on the response to perturbations or the existence of an adjoint can be substantial inputs. When they appear as hypotheses, applying the result to a new simulator requires supplying that evidence.

## Residuals and identification

Imagine debugging a model whose loss has fallen below a stringent threshold. Ask which degrees of freedom actually participated in that measurement. The route starts with elementary residual vectors, moves to boundary conditions and stencils, and culminates in a stability argument that converts a discrete equation defect into a bound on the field.

## Physical structure

For a model inside a numerical update, the questions change. Does it move a conserved quantity between cells? Can it create extrema? Could a correction reverse progress? Read the inverse chapters with the corresponding forward equations nearby. An unknown coefficient may be almost invisible in a particular experiment.

## Learning operators

The input to an operator can be an entire function. The algorithm may receive only a few values of that function. These chapters follow information as it passes from observations to latent coefficients, through a quadrature rule and finally into a basis reconstruction. They isolate errors introduced by each representation.

## Prediction and dynamics

Structure at one step, error after many steps and accuracy of a particular observable are three separate objectives. Follow the order in which hypotheses are introduced. The last two chapters show how a change in what we measure affects the allocation of computational work and the interpretation of residuals.

## Reading a proof term

Lean writes a declaration as a name followed by parameters, its type and a proof. Braces mark parameters that are ordinarily inferred. A function arrow describes either a function or an implication, depending on the types on its two sides.

The tactic intro introduces a variable or hypothesis. The tactic rw replaces equals by equals. A calc block records a sequence of equalities or inequalities. Finite sums often require both an equality of the index sets and a pointwise equality of the summands. The tactic ring normalizes polynomial identities. The arithmetic tactics linarith and nlinarith produce proof terms for inequalities.

Read a conditional theorem from the outside inward. Identify the variable being predicted and the measurement being used. Then check that all the assumptions refer to the same grid, initial state and normalization.

## Shared imports and scope

This preamble applies to the entire book. Definitions are available to later chapters in source order. The companion project supplies the pinned dependencies and an audit of the full module. The audit records uses of propositional extensionality, classical choice and quotient soundness. The book introduces no additional mathematical axioms.
-/

/-!
# 1. What a residual can identify

A neural field assigns a candidate value to every point in a domain. Physics enters when we test the field against an equation. At a collocation site we might subtract a measured forcing from a predicted negative Laplacian. An optimizer receives a list of discrepancies and can change the field only through that list and any additional constraints. The experiments of Krishnapriyan and collaborators in [Characterizing possible failure modes in physics-informed neural networks](https://arxiv.org/abs/2109.01050) motivate separating optimization from identification. Suppose an optimizer could return an exact minimum. What information would the reported value contain? Start with finite residual vectors, keep their sources unrestricted, and isolate the precise steps requiring further structure.
-/

/-!
## 1.1 A raw objective has units

**Theorem.** Let $`r_i` be real residuals indexed by nonnegative integers. For a batch of size $`N` define the raw squared loss

$$`L_N(r)=\sum_{i=0}^{N-1}r_i^2.`

Then $`L_N(r)\ge0` for every $`N`, including an empty batch. Throughout the finite calculations a sequence represents a vector through its indicated prefix. This convention permits comparing two meshes without changing the type of a predictor.

**Proof.** The square of every real number is nonnegative. Add these inequalities over the batch. For an empty batch the sum is zero by convention. Thus an optimization log reporting a strictly negative value cannot be a direct evaluation of this objective in exact real arithmetic.
-/

noncomputable def sLoss (n : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (r i)^2

theorem sLoss_nonneg (n : ℕ) (r : ℕ → ℝ) :
    0 ≤ sLoss n r := by
  unfold sLoss
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg (r i)

/-!
The finite sum uses real arithmetic. Calling the definition noncomputable records the representation of real numbers in the library. The theorem concerns the mathematical objective. Faithfulness of any floating point evaluation would require an additional error analysis.
-/

/-!
## 1.2 A single bad collocation site

**Theorem.** For each index $`j<N`, the individual squared residual satisfies $`r_j^2\le L_N(r)`. Unnormalized loss therefore gives a simultaneous bound for every point of the batch, including any point selected after seeing the predictions.

**Proof.** Regard the sum as the contribution from the singleton $`\{j\}` plus the sum over its complement in the batch. All squares on the complement are nonnegative. Removing that sum leaves a lower bound equal to the single square.

The distinction between a sum and a reported average becomes important on large meshes. With one defective sensor and thousands of exact ones, averaging dilutes the defect. Here the size of every defect is retained in the bound.
-/

theorem sSite (n : ℕ) (r : ℕ → ℝ)
    (j : ℕ) (hj : j < n) :
    (r j)^2 ≤ sLoss n r := by
  unfold sLoss
  apply Finset.single_le_sum
    (f := fun i => (r i)^2)
  · intro i _
    exact sq_nonneg _
  · exact Finset.mem_range.mpr hj

/-!
Membership in the sampled prefix enters explicitly. Without it an unobserved entry can take arbitrary values. The finite sum lemma works for nonnegative summands in general and will also let us inspect a single edge of a discrete energy.
-/

/-!
## 1.3 Interpreting exact training

**Theorem.** The raw objective vanishes precisely when $`r_j=0` for all $`j<N`. This statement identifies an equivalence between one scalar equality and a system of sampled equations. It leaves all coordinates beyond the last observed index unconstrained.

**Proof.** Suppose $`L_N(r)=0`. For every sampled $`j` the previous estimate bounds its square by zero. Together with nonnegativity this forces a zero square, so the real number itself vanishes. Conversely each assumed zero coordinate contributes zero to the sum, proving the equality.

When $`N=0` the coordinate condition is vacuous. In particular a solver interface should report how many equations were tested alongside a loss of zero.
-/

theorem sLoss_zero (n : ℕ) (r : ℕ → ℝ) :
    sLoss n r = 0 ↔ ∀ j < n, r j = 0 := by
  constructor
  · intro h j hj
    have b := sSite n r j hj
    rw [h] at b
    have z := le_antisymm b (sq_nonneg (r j))
    exact sq_eq_zero_iff.mp z
  · intro h
    unfold sLoss
    apply Finset.sum_eq_zero
    intro j hj
    rw [h j (Finset.mem_range.mp hj)]
    norm_num

/-!
The reverse implication uses a local simplification at a bound index. The forward implication separates the order argument from the algebraic fact that the real numbers have no nonzero element with square zero. Both arguments work uniformly over batch sizes.
-/

/-!
## 1.4 Weights that preserve information

**Theorem.** Suppose a weight function satisfies $`w_i\ge a` for every sampled index. Its weighted objective obeys

$$`aL_N(r)\le\sum_{i<N}w_i r_i^2.`

This comparison makes the lowest weight visible in a certificate. Boundary residuals and interior residuals often receive separate weights. A near-zero boundary weight can make a bound for the combined unweighted loss numerically ineffective.

**Proof.** For each sampled index multiply $`a\le w_i` by $`r_i^2`. The multiplier is nonnegative, so the order is preserved even if the residual itself changes sign. Sum these inequalities and factor the common scalar $`a` out of the left side. The comparison itself requires no strict positivity.
-/

theorem sWeightFloor (n : ℕ) (r w : ℕ → ℝ)
    (a : ℝ) (h : ∀ i < n, a ≤ w i) :
    a * sLoss n r ≤
      ∑ i ∈ Finset.range n, w i * (r i)^2 := by
  unfold sLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right
    (h i (Finset.mem_range.mp hi)) (sq_nonneg _)

/-!
A sign condition would become necessary if we divided an inequality by the lower weight. Keeping the theorem in multiplication form captures the full range of valid inputs. Only sampled indices need meet the bound.
-/

/-!
## 1.5 Residuals evaluated with imperfect physics

**Theorem.** Suppose an approximate residual is $`r`, and $`d` is the correction needed to obtain the target residual. Then

$$`L_N(r+d)\le2L_N(r)+2L_N(d).`

The correction may depend on the predicted solution. This permits a mesh-dependent differentiation error or a constitutive approximation evaluated at the current state. Statistical independence plays no role.

**Proof.** For each coordinate subtract the square of the sum from twice the sum of the two individual squares. The result is $`(r_i-d_i)^2`, hence nonnegative. Sum the inequalities over the sampled indices. Distribute summation over addition and pull the scalar coefficients outside. This gives the stated bound with both sources of error retained.
-/

theorem sLoss_add (n : ℕ) (r d : ℕ → ℝ) :
    sLoss n (fun i => r i + d i) ≤
      2 * sLoss n r + 2 * sLoss n d := by
  unfold sLoss
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (r i - d i)]

/-!
The explicit function in the first argument of the loss specifies componentwise addition. Combining the two sums before applying scalar arithmetic keeps the nonlinear tactic confined to two real variables. The number of residuals never affects that calculation.
-/

/-!
## 1.6 What averaging two predictions saves

**Theorem.** For two residual lists $`r,s`, let $`m_i=(r_i+s_i)/2` and $`d_i=r_i-s_i`. Then

$$`4L_N(m)+L_N(d)=2L_N(r)+2L_N(s).`

For a linear physical operator applied to two fields with common forcing, the residual of their average is their average residual. A nonlinear operator requires that compatibility to be checked separately.

**Proof.** At coordinate $`i` expand the square of the sum and the square of the difference. Their mixed terms cancel. The term $`4m_i^2` contributes exactly the square of the sum. The two remaining squares each occur twice. Adding over coordinates proves the identity, including its exact coefficient on the discrepancy.
-/

theorem sMid (n : ℕ) (r s : ℕ → ℝ) :
    4 * sLoss n (fun i => (r i+s i)/2) +
        sLoss n (fun i => r i-s i) =
      2 * sLoss n r + 2 * sLoss n s := by
  unfold sLoss
  simp only [Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The proof uses an equality of sums on identical index sets. Even for a nonlinear predictor class the identity remains valid in the residual vectors. The theorem says nothing about whether the midpoint can be attained by another network.
-/

/-!
## 1.7 Agreement between minimizers

**Theorem.** Suppose two residual lists have the same loss, and the loss of the first is no larger than that of their midpoint. Then they agree at every sampled index.

These assumptions apply to two global minimizers whenever the midpoint residual is feasible. They do not require equality of parameters or of fields at unobserved points.

**Proof.** The midpoint identity bounds the loss of the difference by zero after using the two assumptions. Its nonnegativity forces equality. The characterization of zero loss gives zero difference at each tested coordinate. Thus any nonuniqueness of the minimizers must lie outside what these residuals distinguish.
-/

theorem sAgree (n : ℕ) (r s : ℕ → ℝ)
    (he : sLoss n r = sLoss n s)
    (hm : sLoss n r ≤
      sLoss n (fun i => (r i+s i)/2)) :
    ∀ j < n, r j = s j := by
  have hz : sLoss n (fun i => r i-s i) = 0 := by
    have hn := sLoss_nonneg n (fun i => r i-s i)
    linarith [sMid n r s]
  intro j hj
  exact sub_eq_zero.mp ((sLoss_zero n _).mp hz j hj)

/-!
The argument requires only a comparison with one particular competitor. The theorem avoids a large formal interface for optimization over arbitrary parameter spaces. It can be applied once the competitor and its objective have been established in a concrete model.
-/

/-!
## 1.8 Changing the units of the equation

**Theorem.** For a real scalar $`c` and an arbitrary residual list the objective transforms according to

$$`L_N(cr)=c^2L_N(r).`

This law matters when a learning problem mixes measurements with physical equations recorded in different units. A change of physical units affects the scale of the objective even when the underlying predictions have identical meaning.

**Proof.** Expanding each summand gives $`(cr_i)^2=c^2r_i^2` by commutativity of real multiplication. Pull the common factor out of the finite sum. The remaining sum is exactly the original loss. The identity includes a zero multiplier and places no restriction on the signs of the raw residuals.
-/

theorem sLoss_scale (n : ℕ) (r : ℕ → ℝ)
    (c : ℝ) :
    sLoss n (fun i => c*r i) =
      c^2 * sLoss n r := by
  unfold sLoss
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_pow c (r i) 2

/-!
This statement will also let us move a common damping or correction parameter through a residual norm. Unlike an implication about exact solutions, the identity preserves quantitative information about arbitrary imperfect predictions.
-/

/-!
## 1.9 Exercise on nearly optimal residuals

**Exercise.** Suppose the midpoint loss of two sampled residuals is at least $`b` and each endpoint loss is at most $`b+\epsilon`. Bound their squared discrepancy uniformly over batch sizes. Think of $`b` as a lower certificate used to judge two training runs.

**Solution.** Add twice each endpoint bound. The midpoint identity rewrites the left side as four times the midpoint loss plus the discrepancy. Subtract at least $`4b` from this sum. The remaining discrepancy is bounded above by $`4\epsilon`.

A lower estimate for an optimization objective is useful here only if it applies to the midpoint residual. A bound certified solely for feasible predictions needs an additional argument if residual midpoints may be infeasible.
-/

theorem sNear (n : ℕ) (r s : ℕ → ℝ)
    (b ε : ℝ)
    (hr : sLoss n r ≤ b + ε)
    (hs : sLoss n s ≤ b + ε)
    (hm : b ≤ sLoss n
      (fun i => (r i+s i)/2)) :
    sLoss n (fun i => r i-s i) ≤ 4*ε := by
  have h := sMid n r s
  linarith

/-!
All quantities entering the last arithmetic step are loss values. No differentiability of the objective or convexity in network weights is used. The hypotheses also reveal precisely which quantity needs to be certified when the two trials use different parameterizations.
-/

/-!
# 2. Building the boundary into the trial field

Sukumar and Srivastava develop geometry-aware trial functions in [Exact imposition of boundary conditions with distance functions in physics-informed deep neural networks](https://arxiv.org/abs/2104.08426). The simplest laboratory is the interval $`[0,1]`. We can calculate exactly which components of a field are fixed by the architecture and how much freedom remains for a network. A boundary constraint and an observation constraint have different mathematical roles. We will prescribe arbitrary endpoint data, then build an explicit family of fields with identical readings at every point in a finite observation set. The construction concerns unrestricted real functions and polynomial perturbations. Membership in a chosen finite neural architecture is a separate question.
-/

/-!
## 2.1 An affine lift with an adjustable interior

**Theorem.** For real endpoint values $`a,b` and any function $`F` on the real line define the lifted trial field

$$`U_F(x)=(1-x)a+xb+x(1-x)F(x).`

Then $`U_F(0)=a` and $`U_F(1)=b` simultaneously. These boundary values persist across any training trajectory that changes only $`F`.

**Proof.** At zero the multiplier of $`F` and the coefficient of $`b` both vanish. The remaining coefficient of $`a` equals one. At one the multiplier again vanishes, while the coefficient of $`a` becomes zero and that of $`b` becomes one. These evaluations require no limiting argument because the trial map already assigns a finite real number at each endpoint.
-/

noncomputable def sLift (a b : ℝ) (F : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  (1-x)*a + x*b + x*(1-x)*F x

theorem sEnds (a b : ℝ) (F : ℝ → ℝ) :
    sLift a b F 0 = a ∧ sLift a b F 1 = b := by
  constructor
  · simp [sLift]
  · simp [sLift]

/-!
The architecture is a function constructor accepting another function. The quantified argument may represent a trained network, interpolation formula or tabulated extension. The proof is independent of how that argument is generated and uses no boundary loss.
-/

/-!
## 2.2 Conditioning the adjustable coordinate

**Theorem.** Two trials sharing the same endpoint values satisfy

$$`U_F(x)-U_G(x)=x(1-x)(F(x)-G(x)).`

The change in the physical output therefore has a spatially varying gain. Recording only changes in the raw network output can misrepresent the effect of an update close to a prescribed boundary.

**Proof.** Expand the two trial maps at the same coordinate. The affine contributions involving $`a` occur with opposite signs. The same cancellation removes $`b`. The remaining two terms have the common factor $`x(1-x)`. Distribute subtraction through that factor to obtain the formula at every real coordinate, including points outside the physical interval.
-/

theorem sLiftGap (a b x : ℝ) (F G : ℝ → ℝ) :
    sLift a b F x - sLift a b G x =
      x*(1-x)*(F x-G x) := by
  unfold sLift
  calc
    _ = x*(1-x)*F x - x*(1-x)*G x := by
      ring
    _ = x*(1-x)*(F x-G x) := by
      exact (mul_sub _ _ _).symm

/-!
The equality eliminates the shared degrees of freedom before any inequality is used. This approach keeps boundary data out of stability constants. If two fields have different prescribed values the cancellation on the first line is unavailable.
-/

/-!
## 2.3 Where the gain is largest

**Theorem.** If $`0\le x\le1` then the gain of the trial map obeys

$$`0\le x(1-x)\le1/4.`

The upper bound is reached at $`x=1/2`. Together with the previous difference identity, this gives the spatial factor needed to compare changes across trials with common boundary data.

**Proof.** Both factors in the gain are nonnegative by the interval constraints. For the upper bound subtract the gain from one quarter. Completing the square gives $`(x-1/2)^2`, which is nonnegative for every real $`x`. Evaluating the original product at the midpoint gives one quarter exactly. Thus the bound cannot be lowered on the full interval.
-/

theorem sGain (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) :
    (0 ≤ x*(1-x) ∧ x*(1-x) ≤ 1/4) ∧
      (1/2:ℝ)*(1-1/2) = 1/4 := by
  constructor
  · constructor
    · exact mul_nonneg hl (sub_nonneg.mpr hr)
    · nlinarith [sq_nonneg (x-1/2)]
  · norm_num

/-!
The first branch uses the interval restriction. The second uses a global nonnegative polynomial. Keeping the midpoint evaluation in the statement distinguishes proof of an upper bound from verification that the stated constant is sharp.
-/

/-!
## 2.4 Solving for a hidden value

**Theorem.** Fix an interior point $`0<x<1` and a desired output $`y`. There exists a real constant $`v` such that the trial with $`F` identically $`v` takes the value $`y` at $`x`.

**Proof.** Subtract the affine lift from the desired value and divide by the nonzero gain. Explicitly take

$$`v=\frac{y-((1-x)a+xb)}{x(1-x)}.`

Both factors in the denominator are strictly positive. When substituted into the trial, multiplication by the gain cancels the denominator. Adding back the affine contribution leaves $`y`. This solves a single interpolation constraint. The constant selected for one location need not work at another.
-/

theorem sInterior (a b x y : ℝ)
    (hl : 0 < x) (hr : x < 1) :
    ∃ v : ℝ, sLift a b (fun _ => v) x = y := by
  have h : x*(1-x) ≠ 0 :=
    (mul_pos hl (sub_pos.mpr hr)).ne'
  let z := (1-x)*a+x*b
  refine ⟨(y-z)/(x*(1-x)), ?_⟩
  change z+x*(1-x)*((y-z)/(x*(1-x))) = y
  rw [mul_div_cancel₀ _ h]
  ring

/-!
The existential proof constructs the witness before simplifying its effect. The positivity hypotheses justify cancellation in a language where division is a total operation. At a boundary point the witness formula would no longer solve an arbitrary interpolation problem.
-/

/-!
## 2.5 A polynomial invisible to the sensors

**Theorem.** Given sensor positions $`p_0,\ldots,p_{N-1}`, define

$$`B(x)=\prod_{i<N}(x-p_i).`

For every sampled index $`j<N` we have $`B(p_j)=0`. Repetition of sensor positions is allowed. In particular, recording many repeated measurements can improve estimation of a noisy value without creating new locations at which this perturbation is visible.

**Proof.** On substituting $`p_j` into the product, the factor indexed by $`j` is $`p_j-p_j=0`. It occurs among the factors because $`j<N`. The whole product vanishes regardless of the size or signs of the remaining factors. The argument requires only one zero factor.
-/

noncomputable def sBump (n : ℕ) (p : ℕ → ℝ)
    (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - p i)

theorem sHidden (n : ℕ) (p : ℕ → ℝ)
    (j : ℕ) (hj : j < n) :
    sBump n p (p j) = 0 := by
  unfold sBump
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  exact sub_self _

/-!
The factorization supplies an explicit witness index to the finite product lemma. Only the first $`N` sensor positions are used. The definition also handles the empty product, for which the theorem has no admissible witness index.
-/

/-!
## 2.6 Certifying a genuine blind direction

**Theorem.** Suppose $`x` differs from every observed location $`p_i` with $`i<N`. Then $`B(x)\ne0`, and for any $`0<x<1` the boundary-compatible perturbation $`x(1-x)B(x)` is nonzero as well.

**Proof.** Each difference $`x-p_i` is nonzero by the hypothesis. A finite product of nonzero real numbers is nonzero, so $`B(x)` cannot vanish. For an interior point the gain is positive. Multiplication by this gain therefore keeps the value nonzero.

This verifies that the invisible perturbation changes an actual physical prediction, even after both endpoint constraints are enforced. Its usefulness as a numerical construction may depend on the conditioning of the product.
-/

theorem sVisible (n : ℕ) (p : ℕ → ℝ) (x : ℝ)
    (h : ∀ i < n, x ≠ p i) :
    sBump n p x ≠ 0 ∧
      (0 < x → x < 1 → x*(1-x)*sBump n p x ≠ 0) := by
  have hb : sBump n p x ≠ 0 := by
    unfold sBump
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (h i (Finset.mem_range.mp hi))
  refine ⟨hb, ?_⟩
  intro hl hr
  exact mul_ne_zero
    (mul_pos hl (sub_pos.mpr hr)).ne' hb

/-!
The two conclusions isolate the contribution of each hypothesis. Distinctness from the sensor list suffices for the product itself. The interior bounds are introduced only after proving that first fact, when the boundary multiplier enters.
-/

/-!
## 2.7 The whole loss is unchanged

**Theorem.** Replace $`F` by $`G(x)=F(x)+cB(x)` for arbitrary real $`c`. For every vector of observed values $`y`, the squared observation losses for $`U_F` and $`U_G` coincide on the sensor batch.

This statement concerns values. A loss that also measures a derivative can distinguish fields whose values agree at the same points.

**Proof.** Fix a sampled index $`i`. By the vanishing product property, $`G(p_i)=F(p_i)`. Applying the common affine lift and gain preserves this equality. Subtracting the same measurement and squaring gives identical terms in the two objectives. Equality follows by summing over the common index set.
-/

theorem sSameData (n : ℕ) (p y : ℕ → ℝ)
    (a b c : ℝ) (F : ℝ → ℝ) :
    let G := fun x => F x + c*sBump n p x
    sLoss n (fun i => sLift a b G (p i)-y i) =
      sLoss n (fun i => sLift a b F (p i)-y i) := by
  intro G
  unfold sLoss
  apply Finset.sum_congr rfl
  intro i hi
  have hz := sHidden n p i (Finset.mem_range.mp hi)
  simp [sLift, G, hz]

/-!
A local definition keeps the perturbation visible inside the theorem statement. The proof unfolds the squared loss only far enough to compare summands and uses the previously certified zero factor at exactly the relevant index.
-/

/-!
## 2.8 Recovering the adjustable coordinate

**Theorem.** At a fixed interior location $`x`, any two raw fields producing the same lifted value must agree there. More precisely, $`U_F(x)=U_G(x)` implies $`F(x)=G(x)` whenever $`0<x<1`.

**Proof.** The equality of lifted values makes their difference zero. By the difference formula, this means the product of $`x(1-x)` and $`F(x)-G(x)` vanishes. The first factor is strictly positive at an interior point. Real numbers have no zero divisors, so the second factor must vanish. Rearranging gives the required equality.

This pointwise injectivity coexists with a large family of fields that agree on the entire sample and differ elsewhere.
-/

theorem sRecover (a b x : ℝ) (F G : ℝ → ℝ)
    (hl : 0 < x) (hr : x < 1)
    (h : sLift a b F x = sLift a b G x) :
    F x = G x := by
  have hz := sub_eq_zero.mpr h
  rw [sLiftGap] at hz
  have hp : 0 < x*(1-x) :=
    mul_pos hl (sub_pos.mpr hr)
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

/-!
The proof first converts an equality of values into a vanishing difference. It then uses the same positive gain as in the existence construction. Neither step requires a lower bound uniform over all interior points.
-/

/-!
## 2.9 Exercise on arbitrary hidden discrepancies

**Exercise.** At an unsampled interior point $`x` prescribe an arbitrary change $`d` in the physical trial field. Find a coefficient $`c` in the invisible family of the previous section that realizes this change exactly.

**Solution.** The difference formula gives $`x(1-x)cB(x)` for the change. The nonvanishing theorem allows the choice

$$`c=d/[x(1-x)B(x)].`

Substitution, rearrangement of scalar factors and cancellation yield $`d`. Every such coefficient leaves the observation loss unchanged by the preceding theorem. An error estimate based on these observations alone would therefore need some restriction excluding sufficiently large perturbations, or new information such as a bound on physical residuals.
-/

theorem sBlindShift (n : ℕ) (p : ℕ → ℝ)
    (a b x d : ℝ) (F : ℝ → ℝ)
    (hl : 0 < x) (hr : x < 1)
    (h : ∀ i < n, x ≠ p i) :
    ∃ c : ℝ, sLift a b
      (fun t => F t+c*sBump n p t) x -
      sLift a b F x = d := by
  have hn := (sVisible n p x h).2 hl hr
  let w := x*(1-x)*sBump n p x
  refine ⟨d/w, ?_⟩
  rw [sLiftGap]
  calc
    _ = d/w*w := by unfold w; ring
    _ = d := div_mul_cancel₀ _ hn

/-!
The scalar $`w` gathers the two possible obstructions to the interpolation. Their nonvanishing was proved together, so the last division cancellation can reuse that result directly. Only the final witness depends on the requested displacement.
-/

/-!
# 3. Learning a stencil under moment constraints

A learned derivative rule may adapt to each patch of a simulated field. It can also destroy exact identities on simple inputs unless those identities are built into its output. Bar-Sinai and collaborators in [Learning data driven discretizations for partial differential equations](https://arxiv.org/abs/1808.04930) study predictions of spatial derivatives on coarse grids. Here we examine the linear rule obtained by freezing the weights chosen at one location. Its low polynomial moments determine what it does to smooth test profiles. A separate squared norm measures amplification of perturbations. We will build a one-parameter family, compute its algebraic accuracy and ask what is paid for a higher degree of exactness.
-/

/-!
## 3.1 Three moments of a row

**Theorem.** Let $`w_i` be real weights on offsets $`t_i` for $`i<N`. Suppose the sums of $`w_i`, $`w_it_i` and $`w_it_i^2` are respectively $`0,0,2`. Then the response of this row to any quadratic profile satisfies

$$`\sum_{i<N}w_i(a+bt_i+ct_i^2)=2c.`

The offsets may be irregular and need not be centered. The moment conditions refer to offsets in the units of differentiation.

**Proof.** Distribute the multiplication by $`w_i` across the three monomials. Separate the resulting sums and factor the common amplitudes $`a,b,c` out of them. The assumed moments annihilate the constant and linear terms and leave exactly twice the quadratic coefficient.
-/

theorem sMoments (n : ℕ) (w t : ℕ → ℝ)
    (a b c : ℝ)
    (h0 : ∑ i ∈ Finset.range n, w i = 0)
    (h1 : ∑ i ∈ Finset.range n, w i*t i = 0)
    (h2 : ∑ i ∈ Finset.range n, w i*(t i)^2 = 2) :
    ∑ i ∈ Finset.range n,
      w i*(a+b*t i+c*(t i)^2) = 2*c := by
  have he (i : ℕ) :
      w i*(a+b*t i+c*(t i)^2) =
        a*w i + b*(w i*t i) + c*(w i*(t i)^2) := by
    ring
  simp only [he, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [← Finset.mul_sum, h0, h1, h2]
  ring

/-!
The rewrite inside the sum deliberately groups factors so the three moment hypotheses apply without commutativity rewrites later. A generator can output different weights in each patch. The theorem applies separately to each output meeting these conditions.
-/

/-!
## 3.2 Why three points leave no freedom

**Theorem.** On unit offsets $`-1,0,1` the only row satisfying the preceding three moments has weights $`1,-2,1` in that order. Consequently exactness through degree two on this three point support leaves no adjustable real coefficient.

**Proof.** Name the weights $`p,q,r`. Their equations reduce to

$$`p+q+r=0,\quad -p+r=0,\quad p+r=2.`

The second equation makes the outer coefficients equal, so the third determines both as one. The first then fixes the center coefficient at negative two. Substitution of these three values verifies all constraints in the reverse direction. To retain adjustable degrees of freedom we will enlarge the support.
-/

theorem sThreePoints (p q r : ℝ) :
    (p+q+r = 0 ∧ -p+r = 0 ∧ p+r = 2) ↔
      (p = 1 ∧ q = -2 ∧ r = 1) := by
  constructor
  · rintro ⟨h0,h1,h2⟩
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-!
Using equivalence includes feasibility along with uniqueness. This matters for design constraints. A proof that every feasible row is the same could hold for an inconsistent set of equations. The reverse implication rules out that possibility here.
-/

/-!
## 3.3 Examining the first even defect

**Theorem.** Write $`D_h f(x)=f(x-h)-2f(x)+f(x+h)`. For $`f(x)=a+bx+cx^2+dx^3+ex^4`, the unscaled central difference satisfies

$$`D_hf(x)=h^2(2c+6dx+12ex^2)+2eh^4.`

The coefficient in parentheses is the second derivative of this polynomial. Keeping the step size visible helps separate differentiation from the choice of units for the row.

**Proof.** Expand the two translated polynomials in powers of $`h`. Equal and opposite odd powers cancel. The constant coefficient is removed by subtracting two copies of the center. The even terms of degree two combine as displayed, and both outer samples contribute $`eh^4` to the remainder.
-/

noncomputable def sDiff (h : ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  f (x-h)-2*f x+f (x+h)

noncomputable def sPoly (a b c d e x : ℝ) : ℝ :=
  a+b*x+c*x^2+d*x^3+e*x^4

theorem sEvenDefect (a b c d e h x : ℝ) :
    sDiff h (sPoly a b c d e) x =
      h^2*(2*c+6*d*x+12*e*x^2)+2*e*h^4 := by
  unfold sDiff sPoly
  ring

/-!
The stencil operates on functions without requiring differentiability. The only specialization to a polynomial occurs in the argument to this theorem. Its exact remainder makes a useful diagnostic even before one studies approximation of general smooth profiles.
-/

/-!
## 3.4 Choosing a correction direction

**Theorem.** Apply the central difference twice to a quartic polynomial with leading coefficient $`e`. At every point and every real step size,

$$`D_h(D_h f)(x)=24eh^4.`

In particular this correction vanishes identically on all polynomials of degree at most three. An arbitrary scalar multiple may therefore be added to the central row without disturbing those polynomial responses.

**Proof.** Use the first difference formula at the three locations $`x-h,x,x+h`. The terms independent of location disappear in the second difference. The linear dependence on location cancels by symmetry. What remains is the central difference of the quadratic term $`12eh^2x^2`, equal to $`24eh^4`.
-/

theorem sFourth (a b c d e h x : ℝ) :
    sDiff h (sDiff h (sPoly a b c d e)) x =
      24*e*h^4 := by
  change sDiff h (sPoly a b c d e) (x-h) -
      2*sDiff h (sPoly a b c d e) x +
      sDiff h (sPoly a b c d e) (x+h) =
    24*e*h^4
  rw [sEvenDefect, sEvenDefect, sEvenDefect]
  ring

/-!
Unfolding just the outer stencil retains the three inner calls as recognizable expressions. Their previously established response is then substituted. The exact fourth difference is independent of the location at which the stencil is applied.
-/

/-!
## 3.5 A coefficient chosen by a network

**Theorem.** Let $`\alpha` be the scalar selected by a predictor at the output location. Define the learned row $`D_h f+\alpha D_h(D_h f)`. On a quartic its response equals the exact second derivative multiplied by $`h^2`, plus the error

$$`(2+24\alpha)eh^4.`

The predictor may depend on the same input patch being differentiated. The scalar is used once, after both differences have been formed.

**Proof.** Substitute the response of the uncorrected stencil. Add $`\alpha` times the fourth difference response at the same location. Collect the two terms containing $`eh^4` and retain the scaled derivative term unchanged. This gives the stated pointwise decomposition for every real $`\alpha`.
-/

noncomputable def sLearned (α h : ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  sDiff h f x + α*sDiff h (sDiff h f) x

theorem sPatchResponse (a b c d e α h x : ℝ) :
    sLearned α h (sPoly a b c d e) x =
      h^2*(2*c+6*d*x+12*e*x^2) +
        (2+24*α)*e*h^4 := by
  unfold sLearned
  rw [sFourth, sEvenDefect]
  ring

/-!
Taking the scalar as an arbitrary real avoids restricting the network architecture. A method that varied its coefficient inside the outer differentiation would define a different expression. The theorem explicitly fixes the placement of the adaptive coefficient.
-/

/-!
## 3.6 Exactness fixes the quartic correction

**Theorem.** Take a step $`h\ne0` and a test polynomial with $`e\ne0`. At any location the learned row reproduces the scaled second derivative exactly if and only if $`\alpha=-1/12`.

**Proof.** The difference between the learned response and its intended value is $`(2+24\alpha)eh^4`. The last two factors are nonzero by hypothesis. Thus the error vanishes precisely when $`2+24\alpha=0`, whose unique solution is the displayed coefficient. Conversely inserting that coefficient makes the error vanish.

Even a predictor with extensive nonlinear capacity must output this value on a genuinely quartic test patch if the row belongs to the given family and exactness is required there.
-/

theorem sFixWeight (a b c d e α h x : ℝ)
    (he : e ≠ 0) (hh : h ≠ 0) :
    sLearned α h (sPoly a b c d e) x =
      h^2*(2*c+6*d*x+12*e*x^2) ↔
      α = -1/12 := by
  rw [sPatchResponse]
  constructor
  · intro hz
    have hu : (2+24*α)*(e*h^4) = 0 := by
      linarith
    have hn := mul_ne_zero he (pow_ne_zero 4 hh)
    have hc := (mul_eq_zero.mp hu).resolve_right hn
    linarith
  · intro hα
    rw [hα]
    ring

/-!
The last two factors are grouped before cancellation. If the tests contained only cubics, the leading coefficient would vanish and the forward implication would fail. This identifies an experimental design requirement for learning a stencil coefficient from polynomial data.
-/

/-!
## 3.7 The row on arbitrary inputs

**Theorem.** For any real function, the learned stencil is a symmetric five point row. Its weights from left to right at offsets $`-2h,-h,0,h,2h` are

$$`\alpha,\quad1-4\alpha,\quad6\alpha-2,\quad1-4\alpha,\quad\alpha.`

This formula describes the actual numerical operation even on profiles with jumps, where Taylor expansion would offer little information.

**Proof.** Write out the second application of the central row. The two far samples appear once each. The immediate neighbors each appear with coefficient negative four. The center receives one contribution from each side and four from the center itself. Multiply these coefficients by $`\alpha` and add the original central row. Grouping equal locations gives the five weights.
-/

theorem sRow (f : ℝ → ℝ) (α h x : ℝ) :
    sLearned α h f x =
      α*(f (x-2*h)+f (x+2*h)) +
      (1-4*α)*(f (x-h)+f (x+h)) +
      (6*α-2)*f x := by
  unfold sLearned sDiff
  rw [show x-h-h = x-2*h by ring]
  rw [show x+h+h = x+2*h by ring]
  rw [show x-h+h = x by ring]
  rw [show x+h-h = x by ring]
  ring

/-!
The initial equalities normalize locations inside applications of an unknown function. Ring normalization on the outer coefficients alone cannot assume two syntactically different arguments represent the same point. Only after these substitutions are the samples treated as independent scalar symbols.
-/

/-!
## 3.8 A deterministic noise budget

**Theorem.** For any two real lists of weights and perturbations,

$$`2\sum_{i<N}w_i r_i\le L_N(w)+L_N(r).`

This bound controls a signed response by two squared norms. It applies to any fixed row and remains valid if the row was chosen after observing the perturbation. No probability model for interpolation noise enters the comparison.

**Proof.** The nonnegative square $`(w_i-r_i)^2` gives $`2w_ir_i\le w_i^2+r_i^2` at each site. Summing and separating the two groups of squares yields the result. The weights should be supplied in the units of the operator used, including any inverse powers of the grid spacing used for differentiation.
-/

noncomputable def sPair (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, u i * v i

theorem sYoung (n : ℕ) (u v : ℕ → ℝ) :
    2*sPair n u v ≤ sLoss n u + sLoss n v := by
  unfold sPair sLoss
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (u i-v i)]

/-!
The finite pairing will return when testing a physical residual against an approximate solution. The same elementary estimate provides a bridge between the algebra of a discrete equation and an observable norm of the error.
-/

/-!
## 3.9 Exercise on accuracy and sensitivity

**Exercise.** Compare the squared row norms of the uncorrected stencil and the quartic-exact stencil, in unscaled units. Find their exact difference. Treat the five positions as separate measurement coordinates.

**Solution.** The squared row norm for parameter $`\alpha` is

$$`2\alpha^2+2(1-4\alpha)^2+(6\alpha-2)^2.`

The first two terms count symmetric pairs of coefficients. The last term is the square of the center coefficient. At zero this expression is six. Substituting $`-1/12` and subtracting six gives $`275/72`. Thus exactness on the quartic test comes with increased squared row norm. The change affects the weight contribution to the deterministic noise budget even for data unrelated to polynomials.
-/

noncomputable def sRowEnergy (α : ℝ) : ℝ :=
  2*α^2 + 2*(1-4*α)^2 + (6*α-2)^2

theorem sNoiseCost :
    sRowEnergy 0 = 6 ∧
      sRowEnergy (-1/12) - sRowEnergy 0 =
        275/72 := by
  unfold sRowEnergy
  norm_num

/-!
The comparison is exact rational arithmetic in the real field. It checks sensitivity through a row norm, leaving the actual sign and correlation structure of measurement errors free. Predicting average errors would require additional modeling assumptions.
-/

/-!
# 4. Moving derivatives between trial and test fields

Variational training can replace a collection of strong equations by pairings against test functions. Kharazmi, Zhang and Karniadakis explore this route in [Variational Physics-Informed Neural Networks For Solving Partial Differential Equations](https://arxiv.org/abs/1912.00873). Here the tests live on a chain of vertices. Keeping both end contributions will reveal when the discrete stiffness operator is symmetric and when a residual can be converted into a positive energy. The network generating the trial values may be entirely nonlinear. What matters for these identities is the arrangement of the grid values after evaluation. We start on a unit mesh with an oriented difference from each vertex to its right neighbor.
-/

/-!
## 4.1 Accumulating a discrete gradient

**Theorem.** For a real sequence $`u` write $`(Gu)_i=u_{i+1}-u_i`. Then for every chain of length $`n`,

$$`\sum_{i<n}(Gu)_i=u_n-u_0.`

The left side uses $`n` edges and the right uses two of the $`n+1` vertices. On a chain of length zero the endpoints denote the same value.

**Proof.** For zero length the two sides vanish. Suppose the identity holds for $`n`. The next edge contributes $`u_{n+1}-u_n` to the partial sum. The earlier endpoint term $`u_n` cancels exactly against this subtraction, leaving $`u_{n+1}-u_0`. Induction proves the formula for all lengths, with no regularity assumption on the sequence.
-/

noncomputable def sGrad (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  u (i+1) - u i

theorem sChain (n : ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, sGrad u i =
      u n-u 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold sGrad
    ring

/-!
An arbitrary sequence represents the finite grid through a prefix. Extending a mesh by one edge introduces one new index without transporting an existing vector into a larger coordinate type. All uses of the identity specify the endpoint explicitly.
-/

/-!
## 4.2 A discrete product rule

**Theorem.** For two fields $`u,q` along a chain, the difference of their product over an edge satisfies

$$`G(uq)_i=q_i(Gu)_i+u_{i+1}(Gq)_i.`

The two undifferentiated factors are evaluated at opposite ends of the edge. Using a single location for both would require an additional correction involving both increments.

**Proof.** Start with $`u_{i+1}q_{i+1}-u_iq_i`. Insert and subtract $`u_{i+1}q_i`. The pair containing $`q_i` factors as $`q_i(u_{i+1}-u_i)`. The other pair factors as $`u_{i+1}(q_{i+1}-q_i)`. This accounts for the shift in the formula and fixes its orientation before summation over a mesh.
-/

theorem sProductRule (u q : ℕ → ℝ) (i : ℕ) :
    sGrad (fun j => u j*q j) i =
      q i*sGrad u i + u (i+1)*sGrad q i := by
  unfold sGrad
  calc
    _ = (u (i+1)*q i - u i*q i) +
        (u (i+1)*q (i+1)-u (i+1)*q i) := by
      ring
    _ = _ := by ring

/-!
The index of the shifted field is a natural number, so its successor always exists in the sequence representation. The intermediate product inserted in the calculation exposes why the shift survives when the edge equations are summed.
-/

/-!
## 4.3 Summation by parts with traces

**Theorem.** Set $`(Tu)_i=u_{i+1}`, $`(Dq)_i=q_i-q_{i+1}` and $`\langle a,b\rangle_n=\sum_{i<n}a_ib_i`. Then

$$`\langle Gu,q\rangle_n=u_nq_n-u_0q_0+\langle Tu,Dq\rangle_n.`

The auxiliary endpoint value $`q_n` is included in both terms on the right. Keeping it explicit permits a single identity for different boundary treatments.

**Proof.** For a chain of zero length the endpoint terms cancel and both pairings vanish. To append one edge, add $`(u_{n+1}-u_n)q_n` to the old left side. On the right update the terminal trace and add $`u_{n+1}(q_n-q_{n+1})`. Their combined increment is exactly the same, proving the claim by induction.
-/

noncomputable def sNext (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  u (i+1)

noncomputable def sDiv (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  q i - q (i+1)

theorem sParts (n : ℕ) (u q : ℕ → ℝ) :
    sPair n (sGrad u) q = u n*q n-u 0*q 0 +
      sPair n (sNext u) (sDiv q) := by
  unfold sPair
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ]
    unfold sNext sGrad sDiv
    ring

/-!
The sign of the divergence was chosen so the interior pairing enters positively. Successor expansion is performed once on each sum. The remaining calculation treats individual boundary and flux values as unrelated real variables.
-/

/-!
## 4.4 Which Laplacian is positive?

**Theorem.** Define the stiffness operator $`A=DG`. Its value at index $`i` is the negative central second difference at vertex $`i+1`,

$$`(Au)_i=2u_{i+1}-u_i-u_{i+2}.`

This sign convention corresponds to the negative Laplacian in the differential equation for diffusion. Keeping the indexing shift makes it possible to pair the result against a test at its actual center.

**Proof.** By definition the divergence subtracts the increment on edge $`i+1` from the increment on edge $`i`. Expanding both increments gives two copies of the middle value with a positive sign and one copy of each exterior value with a negative sign.
-/

noncomputable def sStiff (u : ℕ → ℝ) : ℕ → ℝ :=
  sDiv (sGrad u)

theorem sStiffRow (u : ℕ → ℝ) (i : ℕ) :
    sStiff u i =
      2*u (i+1)-u i-u (i+2) := by
  change (u (i+1)-u i) -
    (u (i+2)-u (i+1)) =
    2*u (i+1)-u i-u (i+2)
  ring

/-!
The definition composes elementary edge and divergence maps. The proof exposes a three point expression by definitional equality, then uses exact polynomial normalization. The output list starts at the first interior center even though its index starts at zero.
-/

/-!
## 4.5 The weak equation

**Theorem.** Let $`v` be a test field satisfying $`v_0=v_n=0`. Then for any trial field $`u`,

$$`\langle Tv,Au\rangle_n=\langle Gv,Gu\rangle_n.`

This places one discrete derivative on each field. In particular the physical trial need not have zero boundary data. Only the test must cancel the boundary terms.

**Proof.** Apply the summation by parts identity with $`v` in the first slot and the edge flux $`Gu` in the second. The terminal trace contains $`v_n` and the initial trace contains $`v_0`, so each vanishes. Replace the divergence of the flux by $`Au` and reverse the equality to obtain the stated weak form.
-/

theorem sWeak (n : ℕ) (u v : ℕ → ℝ)
    (h0 : v 0 = 0) (hn : v n = 0) :
    sPair n (sNext v) (sStiff u) =
      sPair n (sGrad v) (sGrad u) := by
  have h := sParts n v (sGrad u)
  rw [hn, h0, zero_mul, zero_mul] at h
  rw [sub_zero, zero_add] at h
  exact h.symm

/-!
The terminal stiffness value may inspect $`u_{n+1}` in the sequence representation. Its test multiplier is $`v_n=0`. The weak identity consequently depends only on the trial values along the original chain, with no exterior boundary prescription.
-/

/-!
## 4.6 Reciprocity of two test problems

**Theorem.** Suppose both fields $`u,v` vanish at the two ends of the chain. Then interchanging source and test in the stiffness pairing leaves it unchanged,

$$`\langle Tv,Au\rangle_n=\langle Tu,Av\rangle_n.`

This is the symmetry used in comparing two responses of the same linear material. Boundary conditions are essential in the argument, since each field becomes the test in one pairing.

**Proof.** Convert the left side to the weak gradient product using the endpoint conditions for $`v`. Convert the right side in the same way using the conditions for $`u`. The two sums range over identical edges. Each summand agrees by commutativity of real multiplication.
-/

theorem sReciprocity (n : ℕ) (u v : ℕ → ℝ)
    (hu : u 0 = 0) (hu' : u n = 0)
    (hv : v 0 = 0) (hv' : v n = 0) :
    sPair n (sNext v) (sStiff u) =
      sPair n (sNext u) (sStiff v) := by
  rw [sWeak n u v hv hv']
  rw [sWeak n v u hu hu']
  unfold sPair
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-!
The theorem names each boundary assumption and uses it only in the corresponding application of the weak form. It verifies symmetry on the constrained space without constructing a matrix basis for that space or choosing internal coordinates.
-/

/-!
## 4.7 Energy from a strong residual

**Theorem.** For a field $`e` vanishing at both endpoints, define its energy by $`E_n(e)=L_N(Ge)` with $`N=n`. Then

$$`\langle Te,Ae\rangle_n=E_n(e).`

In error analysis $`e` may be the difference of a predicted and a reference field satisfying the same prescribed data. Their difference is the appropriate argument for this identity.

**Proof.** Test the weak equation for $`e` with $`e` itself. This gives the pairing of $`Ge` with $`Ge`. Each factor is the same real increment, so its product is the square of that increment. The finite sum of these squares is exactly the defined energy.
-/

noncomputable def sEnergy (n : ℕ) (u : ℕ → ℝ) :
    ℝ := sLoss n (sGrad u)

theorem sGreen (n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (hn : u n = 0) :
    sPair n (sNext u) (sStiff u) =
      sEnergy n u := by
  rw [sWeak n u u h0 hn]
  unfold sPair sEnergy sLoss
  simp only [pow_two]

/-!
The energy is defined as a loss of a transformed sequence. Positivity and the zero characterization established for arbitrary lists therefore carry over directly when needed. The additional information proved here is its equality with an operator pairing.
-/

/-!
## 4.8 Nonuniform conductivity

**Theorem.** Suppose the edge conductivity $`k_i` is at least $`a` on the first $`n` edges. For any field $`u` with zero endpoints, put $`q_i=k_i(Gu)_i`. Then

$$`aE_n(u)\le\langle Tu,Dq\rangle_n.`

The flux can vary from edge to edge. No smoothness condition on $`k` is needed, which permits jumps at interfaces between materials.

**Proof.** Transfer the divergence onto the test by summation by parts. Both trace terms vanish. Factor the edge product as $`k_i(Gu)_i^2` at each location. The weighted loss comparison now bounds the resulting sum below by $`a` times the unweighted gradient energy.
-/

noncomputable def sFlux (k u : ℕ → ℝ) (i : ℕ) :
    ℝ := k i*sGrad u i

theorem sMaterial (n : ℕ) (u k : ℕ → ℝ) (a : ℝ)
    (h0 : u 0 = 0) (hn : u n = 0)
    (hk : ∀ i < n, a ≤ k i) :
    a*sEnergy n u ≤
      sPair n (sNext u) (sDiv (sFlux k u)) := by
  have h := sParts n u (sFlux k u)
  simp only [hn,h0,zero_mul,sub_zero,zero_add] at h
  rw [← h]
  apply le_trans (sWeightFloor n (sGrad u) k a hk)
  unfold sPair
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  unfold sFlux
  ring

/-!
The final comparison factors the material coefficient out of one of the two gradients. The bound remains true for zero or negative floors. A useful positive stability estimate will need a strictly positive floor.
-/

/-!
## 4.9 Exercise on zero energy

**Exercise.** Assume $`u_0=0` and $`E_n(u)=0`. Determine the entire field on the chain, without imposing a separate value at the right endpoint.

**Solution.** The zero loss characterization applied to the gradient shows $`u_{i+1}-u_i=0` on every observed edge. Start at vertex zero, whose value is fixed. If the field vanishes at vertex $`j` and $`j+1\le n`, the zero increment on edge $`j` forces the next vertex to vanish. Induction proves $`u_j=0` for every $`j\le n`.

This is the uniqueness mechanism behind using a single anchor when training on gradient data, even though the energy itself involves only differences.
-/

theorem sAnchored (n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (he : sEnergy n u = 0) :
    ∀ j ≤ n, u j = 0 := by
  have hg := (sLoss_zero n (sGrad u)).mp he
  intro j
  induction j with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have h : k < n := hk
    have heq : u (k+1) = u k :=
      sub_eq_zero.mp (hg k h)
    exact heq.trans (ih h.le)

/-!
The induction generalizes the bound on the current vertex by introducing it after the induction step. The successor bound is also the strict edge bound required by the zero loss statement. This prevents an extra edge from entering the result.
-/

/-!
# 5. A certificate for a discrete elliptic equation

The error of a trained field can arise from optimization, approximation of the governing equation and incomplete sampling of the domain. [Efficient Error Certification for Physics-Informed Neural Networks](https://arxiv.org/abs/2305.10157) studies bounds on residuals across continuous input regions. We consider a complementary question on a finite chain. Given every interior equation residual, what can we infer about the solution itself? A bound needs both a control on the inverse of the physical operator and the right boundary data. We derive the required stability estimate from scratch for a Dirichlet chain. The development keeps track of the power of the mesh size and treats the last, unused residual slot explicitly.
-/

/-!
## 5.1 A cumulative sum estimate

**Theorem.** For a sequence $`v` and any prefix of length $`m`,

$$`\left(\sum_{i<m}v_i\right)^2\le mL_m(v).`

This comparison will control the displacement obtained by integrating local gradients. It also describes the effect of errors with coherent signs. All terms on the right are local squares even though the left contains cross products between distant sites.

**Proof.** Apply the finite Cauchy–Schwarz inequality to $`v` and the constant sequence of ones on the same prefix. Their inner product is the sum of $`v`. The squared norm of the constant sequence is the number of indices, namely $`m`. Substitution gives the inequality with the displayed factor.
-/

theorem sCumulative (m : ℕ) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, v i)^2 ≤
      (m:ℝ)*sLoss m v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.range m) (fun _ => (1:ℝ)) v
  have h1 : (∑ _i ∈ Finset.range m, (1:ℝ)^2) =
      (m:ℝ) := by simp
  rw [h1] at h
  simpa only [one_mul, sLoss] using h

/-!
The library inequality uses products of sums of squares and holds without dividing by the first squared norm. As a result the proof also covers an empty prefix. Converting the cardinality to a real number accounts for the explicit cast.
-/

/-!
## 5.2 Extending a prefix

**Theorem.** If $`m\le n` then $`L_m(v)\le L_n(v)` for the same real sequence $`v`. This permits replacing a local energy by a single global quantity when estimating all intermediate vertices.

**Proof.** Put $`k=n-m`, so the longer prefix has length $`m+k`. Split its sum into the initial $`m` terms and the next $`k` terms, indexed as $`m+j` for $`0\le j<k`. Each term in this second group is a square and hence nonnegative. Removing the group can only lower the sum. The first group is precisely $`L_m(v)`.

Both the sequence and the individual terms must be held fixed during this comparison.
-/

theorem sPrefix (m n : ℕ) (v : ℕ → ℝ)
    (h : m ≤ n) :
    sLoss m v ≤ sLoss n v := by
  unfold sLoss
  have hn : n = m + (n-m) :=
    (Nat.add_sub_of_le h).symm
  rw [hn, Finset.sum_range_add]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg _

/-!
The proof decomposes the upper limit using a natural subtraction identity. This avoids an implicit assumption that sums for two different grids are comparable. Here the arrays are literally the same on the common set of indices.
-/

/-!
## 5.3 One pinned endpoint

**Theorem.** Suppose $`u_0=0`. For any vertex $`m\le n` we have

$$`u_m^2\le n E_n(u).`

This is a pointwise estimate on displacement from a fixed reference value. In contrast to a regression model with an unconstrained intercept, the gradient measurements now have an absolute anchor.

**Proof.** Sum the gradients from the initial vertex up to vertex $`m`. The telescoping formula and the zero initial value give $`u_m`. Apply the cumulative estimate to obtain the bound $`mE_m(u)`. The energy is nonnegative and monotone as the prefix grows. Replace $`m` by $`n` in both factors to obtain the uniform bound.
-/

theorem sPinned (m n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (hm : m ≤ n) :
    (u m)^2 ≤ (n:ℝ)*sEnergy n u := by
  have h := sCumulative m (sGrad u)
  rw [sChain, h0, sub_zero] at h
  apply le_trans h
  apply mul_le_mul
  · exact Nat.cast_le.mpr hm
  · exact sPrefix m n (sGrad u) hm
  · exact sLoss_nonneg m _
  · exact Nat.cast_nonneg _

/-!
The product comparison needs nonnegativity of the shorter energy and the larger length. Keeping these as explicit goals records the order information that allows both substitutions to be made without division or a positivity assumption on chain length.
-/

/-!
## 5.4 Discrete Poincaré inequality

**Theorem.** Let $`u_0=0` and recall that $`(Tu)_i=u_{i+1}`. The shifted field obeys

$$`L_n(Tu)\le n^2 E_n(u).`

This estimate sacrifices sharpness to make the dependence on chain length transparent. It will combine with energy testing to produce a computable residual certificate.

**Proof.** Every index $`i<n` gives a vertex $`i+1\le n`. The pinned bound controls the square at each such vertex by $`n E_n(u)`. Add the $`n` inequalities. The resulting sum of the same upper bound equals $`n` times that bound. Moving both length factors together gives the stated estimate, including the empty chain.
-/

theorem sPoincare (n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) :
    sLoss n (sNext u) ≤ (n:ℝ)^2*sEnergy n u := by
  unfold sLoss
  calc
    _ ≤ ∑ _i ∈ Finset.range n,
          (n:ℝ)*sEnergy n u := by
      apply Finset.sum_le_sum
      intro i hi
      exact sPinned (i+1) n u h0
        (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range]
      rw [nsmul_eq_mul]
      ring

/-!
The shifted field excludes the anchored vertex and includes the terminal one. This is exactly the test array in the discrete weak form. The final simplification changes a repeated additive sum into real multiplication by the cardinality.
-/

/-!
## 5.5 Discarding the unused equation

**Theorem.** For a chain of length $`n` define $`R_nu` by $`(R_nu)_i=(Au)_i` except at $`i+1=n`, where the value is set to zero. Under the two homogeneous endpoint conditions,

$$`\langle Tu,R_nu\rangle_n=E_n(u).`

This avoids reading a physical equation centered on the right boundary. The padded vector has exactly $`n` slots and only the interior equations contribute.

**Proof.** Compare the pairing to that with $`Au`. At every unmodified index the summands coincide. At the modified index the multiplier is $`u_n=0`, so both contributions vanish. The original pairing equals the energy by the discrete Green identity.
-/

noncomputable def sMask (n : ℕ) (u : ℕ → ℝ)
    (i : ℕ) : ℝ :=
  if i+1 = n then 0 else sStiff u i

theorem sMaskedGreen (n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (hn : u n = 0) :
    sPair n (sNext u) (sMask n u) =
      sEnergy n u := by
  rw [← sGreen n u h0 hn]
  unfold sPair
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i+1 = n
  · simp [sNext, sMask, hi, hn]
  · simp [sMask, hi]

/-!
The mask tests the vertex number associated with the equation. Its value at slots beyond the summation range is irrelevant. This lets us express the certificate using finite residual data while reusing the full sequence calculus.
-/

/-!
## 5.6 A stability argument without division

**Theorem.** Suppose three nonnegative quantities $`U,E,R` represent squared field size, energy and squared residual. If $`C\ge0`, $`U\le CE` and $`E^2\le UR`, then

$$`U\le C^2 R.`

The argument works even if the field size vanishes. In applications $`C` is a Poincaré constant in squared units.

**Proof.** Multiply $`U\le CE` by $`U` and use the same inequality to bound the other occurrence of $`U`. This gives $`U^2\le C^2E^2\le C^2UR`. If $`U=0` the assertion follows by nonnegativity. Otherwise cancel the positive factor $`U`. This separates the scalar stability mechanism from the details of the differential equation.
-/

theorem sAbsorb (U E R C : ℝ)
    (hu : 0 ≤ U) (he : 0 ≤ E)
    (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hp : U ≤ C*E) (hg : E^2 ≤ U*R) :
    U ≤ C^2*R := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg _) hr
  have hb := mul_le_mul hp hp hu (mul_nonneg hc he)
  have hd := mul_le_mul_of_nonneg_left hg
    (sq_nonneg C)
  apply le_of_mul_le_mul_left _ h
  linarith

/-!
The zero case is split off before invoking strict cancellation. In the positive case the final linear arithmetic combines polynomial inequalities after normalization. The only nonlinear order steps are monotone multiplication by quantities whose signs are specified.
-/

/-!
## 5.7 The operator certificate

**Theorem.** Every field $`u` vanishing at the two endpoints of a chain satisfies

$$`L_n(Tu)\le n^4 L_n(R_nu).`

In particular the right side contains no unknown values outside the physical chain. The factor corresponds to unscaled second differences and raw sums of squared errors.

**Proof.** Take $`U=L_n(Tu)`, $`E=E_n(u)` and $`R=L_n(R_nu)`. All three are sums of squares. The Poincaré comparison gives $`U\le n^2E`. The masked Green identity represents $`E` as the pairing of the field and residual. Finite Cauchy–Schwarz gives $`E^2\le UR`. Apply the scalar stability result with $`C=n^2` and collect the two powers of $`n^2`.
-/

theorem sCertificate (n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (hn : u n = 0) :
    sLoss n (sNext u) ≤
      (n:ℝ)^4*sLoss n (sMask n u) := by
  have he : (sEnergy n u)^2 ≤
      sLoss n (sNext u)*sLoss n (sMask n u) := by
    rw [← sMaskedGreen n u h0 hn]
    exact Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.range n) (sNext u) (sMask n u)
  have h := sAbsorb _ _ _ _
    (sLoss_nonneg n _) (sLoss_nonneg n _)
    (sLoss_nonneg n _) (sq_nonneg _)
    (sPoincare n u h0) he
  rw [show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring]
  exact h

/-!
This proof brings the earlier algebraic and combinatorial ingredients together. Cauchy–Schwarz applies to matching finite prefixes, while the boundary conditions enter through the two discrete estimates. The constants have been retained through the whole dependency chain.
-/

/-!
## 5.8 Returning to physical units

**Theorem.** On a unit interval divided into $`n` equal cells the scaled residual in our zero-padded convention is $`P_nu=n^2R_nu`. If both endpoint errors vanish then

$$`L_n(Tu)\le L_n(P_nu).`

Thus the certificate in physical units has a common upper constant across mesh refinements. The statement remains meaningful as a finite identity even on an empty chain.

**Proof.** Apply the unscaled certificate. The right side is $`n^4` times the loss of the masked residual. The loss scaling identity moves that factor into the residual vector as $`(n^2)^2`. The resulting objective is exactly the squared loss of the physical residual.
-/

noncomputable def sPhysical (n : ℕ) (u : ℕ → ℝ)
    (i : ℕ) : ℝ :=
  (n:ℝ)^2*sMask n u i

theorem sPhysicalBound (n : ℕ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (hn : u n = 0) :
    sLoss n (sNext u) ≤ sLoss n (sPhysical n u) := by
  apply le_trans (sCertificate n u h0 hn)
  apply le_of_eq
  unfold sPhysical
  rw [sLoss_scale]
  ring

/-!
The scaling identity is used in the direction that removes a common factor from the residual before checking equality. Both sides represent unnormalized sums on the same grid. The proof gives a discrete certificate without estimating continuum discretization error.
-/

/-!
## 5.9 Exercise on a reference solution

**Exercise.** Let two fields $`v,w` have identical boundary data. Find an observable upper bound on the squared difference of their predictions on the shifted chain, using their two physical residual arrays.

**Solution.** Put $`u=v-w`. At both endpoints the common data cancel, so the physical certificate applies. Its left side directly measures the requested difference. On an interior slot the second difference of $`v-w` equals the difference of the two second differences by distribution of subtraction. On the final slot all masked outputs vanish. Consequently the right side equals $`L_n(P_nv-P_nw)`, which is the desired bound. One may use an exact discrete solution for $`w` when available.
-/

theorem sCompare (n : ℕ) (v w : ℕ → ℝ)
    (h0 : v 0 = w 0) (hn : v n = w n) :
    sLoss n (fun i => v (i+1)-w (i+1)) ≤
      sLoss n (fun i =>
        sPhysical n v i - sPhysical n w i) := by
  apply le_trans (sPhysicalBound n (fun i => v i-w i)
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr hn))
  apply le_of_eq
  unfold sLoss
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i+1 = n
  · simp [sPhysical, sMask, h]
  · simp only [sPhysical, sMask, ite_eq_right h,
      sStiffRow]
    ring

/-!
The proof verifies linearity at the exact stencil used in the certificate. The two boundary equalities are consumed before comparing residuals, so no interior match is assumed. This is a genuine error estimate for two arbitrary discrete predictions.
-/

/-!
# 6. Learning fluxes that conserve mass

A learned list of cell updates can fit snapshots while creating mass between observation times. Chen, Gelb and Lee propose training a flux function in [Designing Neural Networks for Hyperbolic Conservation Laws](https://arxiv.org/abs/2211.14375). The decisive architectural choice is that adjacent cells share a single interface flux with opposite orientations. We will derive the resulting identities for a chain and then for a network of cells without a preferred ordering. The same mechanism that cancels internal transfers creates an ambiguity when recovering fluxes from observations. Distinguishing conservation of totals from accuracy of the transport will let us analyze what the architecture guarantees before fitting any data.
-/

/-!
## 6.1 A telescoping flux budget

**Theorem.** Write $`M_n(u)=\sum_{i<n}u_i` for the total on equal-volume cells. For a list $`q` of face fluxes and a real step ratio $`h`, put

$$`V_i=u_i+h(q_i-q_{i+1}).`

Then $`M_n(V)=M_n(u)+h(q_0-q_n)`. The face fluxes may be generated jointly by a network that reads the entire input.

**Proof.** For zero cells both totals and the difference of boundary fluxes vanish. When adding cell $`n`, its increment contributes $`h(q_n-q_{n+1})` to the budget. Combine this with $`h(q_0-q_n)` from the shorter grid. The intermediate face cancels, leaving the new boundary difference. The induction uses the same value $`q_n` on both sides.
-/

noncomputable def sMass (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, u i

noncomputable def sUpdate (h : ℝ) (u q : ℕ → ℝ)
    (i : ℕ) : ℝ := u i+h*(q i-q (i+1))

theorem sBudget (n : ℕ) (h : ℝ) (u q : ℕ → ℝ) :
    sMass n (sUpdate h u q) =
      sMass n u + h*(q 0-q n) := by
  unfold sMass
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ]
    unfold sUpdate
    ring

/-!
The sequence of face values extends one slot past the cells. The theorem does not ask how those values were learned. It checks the cancellation induced by the indexing convention for every possible numerical flux.
-/

/-!
## 6.2 Closing the periodic seam

**Theorem.** Suppose the two exterior face slots store the same value, $`q_n=q_0`. Then the flux update preserves $`M_n` exactly for any step ratio and any input. The same assertion includes a closed boundary with zero flux on both ends.

**Proof.** Substitute the equality of the seam values into the mass budget. The net boundary contribution becomes $`h(q_0-q_0)`, which is zero. No other contribution survives.

The condition concerns a pair of outputs of the learned rule. A periodic encoding can enforce equality by sharing a face variable. Independently computing two seam predictions may leave a discrepancy even when each is close to a desired target.
-/

theorem sPeriodic (n : ℕ) (h : ℝ) (u q : ℕ → ℝ)
    (hq : q n = q 0) :
    sMass n (sUpdate h u q) = sMass n u := by
  calc
    _ = sMass n u + h*(q 0-q n) :=
      sBudget n h u q
    _ = sMass n u + h*(q 0-q 0) := by rw [hq]
    _ = _ := by
      rw [sub_self, mul_zero, add_zero]

/-!
A local equality of two entries is sufficient for a global identity, even if the interior fluxes were inconsistent with the underlying differential equation. This narrow conclusion explains why conservation tests alone cannot validate the predicted dynamics.
-/

/-!
## 6.3 Measuring drift over a trajectory

**Theorem.** Let $`u^k` denote successive states satisfying the flux update with time-dependent step ratios $`h_k` and face vectors $`q^k`. At any horizon $`m` the total change is

$$`M_n(u^m)-M_n(u^0)=\sum_{k<m}h_k(q^k_0-q^k_n).`

The step ratios need not be constant. This accounting identity also permits intentional injection and removal of mass through the ends.

**Proof.** At horizon zero both sides are zero. To extend the horizon, express the final state by the assumed recurrence. Its mass differs from the previous total by the one-step budget. Append exactly this quantity to the accumulated sum. Induction yields the formula for every finite horizon.
-/

theorem sTrajectory (n m : ℕ)
    (U Q : ℕ → ℕ → ℝ) (h : ℕ → ℝ)
    (hs : ∀ k, U (k+1) =
      sUpdate (h k) (U k) (Q k)) :
    sMass n (U m) - sMass n (U 0) =
      ∑ k ∈ Finset.range m, h k*(Q k 0-Q k n) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [hs k, sBudget, Finset.sum_range_succ]
    rw [← ih]
    ring

/-!
The recurrence relates whole states, rather than assuming the desired mass identity at each step. The theorem substitutes the recurrence into the observable before using the proved one-step budget. Step choices can depend on earlier observations.
-/

/-!
## 6.4 An undetectable flux offset

**Theorem.** Add a common real offset $`c` to every face value. For every cell the flux update is unchanged,

$$`V_i(u,q+c)=V_i(u,q).`

A data set that records only before and after states therefore cannot distinguish a common flux bias through this update. A separate measurement of the absolute flux would supply information absent from the differences.

**Proof.** Expand the increment of the modified update. In the expression $`(q_i+c)-(q_{i+1}+c)`, the added value occurs once with each sign. Cancel those terms. The original difference remains, with exactly the same multiplier and starting value as the unmodified update.
-/

theorem sFluxOffset (h c : ℝ) (u q : ℕ → ℝ) :
    sUpdate h u (fun i => q i+c) =
      sUpdate h u q := by
  funext i
  unfold sUpdate
  have hz : q i+c-(q (i+1)+c) =
      q i-q (i+1) := by
    ring
  rw [hz]

/-!
Function extensionality converts the equality of two entire update maps into a calculation at one arbitrary cell. The constant shift is unrestricted in magnitude. The result is independent of the number of active cells and the choice of boundary convention.
-/

/-!
## 6.5 Characterizing the ambiguity

**Theorem.** Conversely, if $`h\ne0` and two face fields $`p,q` produce identical updates on all $`n` cells from the same state, then $`p_j-q_j=p_0-q_0` for every $`j\le n`. Thus a common offset accounts for all ambiguity in this one-dimensional flux reconstruction.

**Proof.** At each cell cancel the shared initial value and then the nonzero factor $`h`. Equal increments imply $`p_i-q_i=p_{i+1}-q_{i+1}`. Starting from face zero and propagating this equality one edge at a time proves the claim by induction. No equality of fluxes at either boundary is required in the argument.
-/

theorem sFluxGauge (n : ℕ) (h : ℝ) (hh : h ≠ 0)
    (u p q : ℕ → ℝ)
    (hu : ∀ i < n, sUpdate h u p i =
      sUpdate h u q i) :
    ∀ j ≤ n, p j-q j = p 0-q 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    rfl
  | succ i ih =>
    intro hj
    have hi : i < n := hj
    have hd : h*(p i-p (i+1)) =
        h*(q i-q (i+1)) :=
      add_left_cancel (hu i hi)
    have he := mul_left_cancel₀ hh hd
    linarith [ih hi.le]

/-!
The hypothesis of equal updates is required only for active cells. Its final valid index is one less than the final face index in the conclusion. The induction transports the offset across exactly this additional face.
-/

/-!
## 6.6 Nonuniform cell volumes

**Theorem.** Suppose the cell volumes $`v_i` vary and the update is defined by the local balances

$$`v_i(w_i-u_i)=h(q_i-q_{i+1})\quad(i<n).`

The change in volume-weighted mass is then $`\langle v,w\rangle_n-\langle v,u\rangle_n=h(q_0-q_n)`. The conservation calculation itself does not require dividing by a small volume.

**Proof.** For every cell distribute $`v_i` over the difference of the two states. Sum these local equations. The left side separates into the difference of volume pairings. On the right the sum of consecutive flux differences is the negative of the accumulated gradient of $`q`. Telescoping leaves precisely the two boundary values with the stated signs.
-/

theorem sVolumes (n : ℕ) (h : ℝ)
    (v u w q : ℕ → ℝ)
    (hb : ∀ i < n, v i*(w i-u i) =
      h*(q i-q (i+1))) :
    sPair n v w - sPair n v u = h*(q 0-q n) := by
  unfold sPair
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n,
          (-h)*sGrad q i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_sub, hb i (Finset.mem_range.mp hi)]
      unfold sGrad
      ring
    _ = _ := by
      rw [← Finset.mul_sum, sChain]
      ring

/-!
Multiplication by volume is part of the local hypothesis. This supports implicit and explicit updates alike. Strict positivity would be necessary to determine a cell value from its balance by division, whereas the aggregate identity needs only the balances.
-/

/-!
## 6.7 A mesh with arbitrary connectivity

**Theorem.** For each ordered pair of cells let $`J_{ij}` be the net transfer into $`i` from $`j`, with absent connections assigned zero. Suppose $`J_{ij}=-J_{ji}` throughout the finite mesh. Then

$$`\sum_{i<n}\sum_{j<n}J_{ij}=0.`

This is conservation without an ordering of neighboring faces. A network may use different geometric features for different connections as long as the oriented transfers obey the constraint.

**Proof.** Replace every transfer by the negative of its reverse using the hypothesis. Pull the negative sign outside both sums and exchange the two finite summations. The total equals its own negative, hence it is zero over the reals.
-/

theorem sSkewTotal (n : ℕ) (J : ℕ → ℕ → ℝ)
    (hs : ∀ i < n, ∀ j < n, J i j = -J j i) :
    ∑ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, J i j = 0 := by
  let S := Finset.range n
  have h : (∑ i ∈ S, ∑ j ∈ S, J i j) =
      ∑ i ∈ S, ∑ j ∈ S, -J j i := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hs i (Finset.mem_range.mp hi) j
      (Finset.mem_range.mp hj)
  simp only [Finset.sum_neg_distrib] at h
  rw [Finset.sum_comm] at h
  change (∑ i ∈ S, ∑ j ∈ S, J i j) = 0
  rw [Finset.sum_comm]
  linarith

/-!
The two membership proofs restrict skew symmetry to the actual mesh. The exchange of sums is valid for any finite connectivity pattern. No assumption of a rectangular grid, regular degree or ordering of the cells enters the cancellation.
-/

/-!
## 6.8 Projecting raw pair predictions

**Theorem.** Given a directed predictor $`B_{ij}` without symmetry, use the transfer

$$`J_{ij}=(B_{ij}-B_{ji})/2.`

Then the total of all cell updates $`u_i+\sum_{j<n}J_{ij}` equals the original total. This projection can be applied after a learned message function and before the final accumulation into cell values.

**Proof.** Exchanging $`i` and $`j` reverses the difference in the numerator, so each transfer is the negative of its reverse. The skew total theorem gives zero for the double sum of transfers. Separating the original state from the transfer term in the total leaves only its original mass, as claimed.
-/

noncomputable def sExchange (B : ℕ → ℕ → ℝ)
    (i j : ℕ) : ℝ := (B i j-B j i)/2

theorem sMeshMass (n : ℕ) (u : ℕ → ℝ)
    (B : ℕ → ℕ → ℝ) :
    sMass n (fun i => u i +
      ∑ j ∈ Finset.range n, sExchange B i j) =
      sMass n u := by
  have h : ∀ i < n, ∀ j < n,
      sExchange B i j = -sExchange B j i := by
    intro i _ j _
    unfold sExchange
    ring
  unfold sMass
  rw [Finset.sum_add_distrib, sSkewTotal n _ h]
  rw [add_zero]

/-!
The algebraic projection works for arbitrary raw predictions. It can be evaluated only on connected pairs if missing pairs are assigned zero in both directions. The theorem states conservation of a raw total, suitable for variables already expressed in mass units.
-/

/-!
## 6.9 Exercise on local growth

**Exercise.** Does an exactly balanced two-cell transfer force the sum of squared cell values to decrease? Compute the energy change for a transfer $`t` into the first cell from the second and exhibit a strict increase from equal initial values.

**Solution.** Start with $`a,b` and end with $`a+t,b-t`. The total stays $`a+b`. Expanding the two updated squares and subtracting the old ones gives $`2t(a-b)+2t^2`. With $`a=b` and any nonzero $`t` the change is strictly positive. Thus an internal transfer can raise a convex measure of variation while preserving the total exactly. Stability calls for a further restriction on the transfer.
-/

theorem sMassGrowth (a b t : ℝ) :
    (a+t)+(b-t) = a+b ∧
    (a+t)^2+(b-t)^2-(a^2+b^2) =
      2*t*(a-b)+2*t^2 ∧
    (a = b → t ≠ 0 →
      a^2+b^2 < (a+t)^2+(b-t)^2) := by
  constructor
  · ring
  constructor
  · ring
  intro h ht
  subst b
  nlinarith [sq_pos_of_ne_zero ht]

/-!
The last clause retains every nonzero transfer magnitude. The counterexample is therefore robust even for small steps. The theorem separates conservation and dissipation in the same pair of variables, an issue that motivates the next stability analysis.
-/

/-!
# 7. A learned update with controlled dissipation

The authors of [Entropy stable conservative flux form neural networks](https://arxiv.org/abs/2411.01746) combine a learned flux with numerical mechanisms designed to avoid oscillations. Here we analyze a simpler scheme whose dissipation can be evaluated exactly. A predictor selects a mixing coefficient shared across a periodic grid, and each cell takes a weighted combination of its present value and the value immediately to its right. The architecture has a deliberately small number of degrees of freedom. This lets us distinguish a stability statement for one state from a contraction statement involving two states. For physical interpretation the squared value serves as a convex entropy density.
-/

/-!
## 7.1 A monotone local rule

**Theorem.** Let $`0\le a\le1` and define the two-input map

$$`B_a(x,y)=(1-a)x+ay.`

If $`x\le X` and $`y\le Y`, then $`B_a(x,y)\le B_a(X,Y)`. The two input pairs must use the same mixing coefficient in this comparison.

**Proof.** The bound $`a\le1` makes $`1-a` nonnegative. Multiplying $`x\le X` by this first weight therefore preserves the ordering. Multiply $`y\le Y` by the nonnegative second weight $`a` and add the two resulting inequalities. The two sides are the corresponding mixed values. The argument includes both limiting weights zero and one, where a coordinate may be ignored completely.
-/

noncomputable def sMix (a x y : ℝ) : ℝ :=
  (1-a)*x+a*y

theorem sMonotone (a x y X Y : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) :
    sMix a x y ≤ sMix a X Y := by
  unfold sMix
  exact add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb))
    (mul_le_mul_of_nonneg_left hy ha)

/-!
The proof is order-theoretic after establishing the signs of the weights. Comparing inputs evaluated with different network outputs would require additional terms. This is the first place where freezing a learned parameter changes the claim being proved.
-/

/-!
## 7.2 A local maximum principle

**Theorem.** If $`x,y` both lie in the interval $`[\ell,r]` and $`a\in[0,1]`, then the mixed output also lies in that interval. The weight may now be chosen after seeing the pair because the assertion concerns a single evaluation.

**Proof.** Compare $`(x,y)` to $`(\ell,\ell)` and $`(r,r)` by the monotonicity theorem with the selected weight. At either constant pair the mixed value equals that constant, since the two weights sum to one. Substitution proves the lower and upper bounds simultaneously.

This result gives a local way to enforce admissible ranges of concentrations, even if neighboring cells use different selectors.
-/

theorem sInterval (a x y l r : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : l ≤ x ∧ x ≤ r) (hy : l ≤ y ∧ y ≤ r) :
    l ≤ sMix a x y ∧ sMix a x y ≤ r := by
  have hl := sMonotone a l l x y ha hb hx.1 hy.1
  have hr := sMonotone a x y r r ha hb hx.2 hy.2
  have same (z : ℝ) : sMix a z z = z := by
    unfold sMix
    ring
  rw [same l] at hl
  rw [same r] at hr
  exact ⟨hl, hr⟩

/-!
Both endpoint comparisons use the weight returned for the actual pair. The theorem never requests a new network evaluation at an endpoint pair. It therefore remains applicable to adaptive choices whose outputs vary rapidly with the input.
-/

/-!
## 7.3 The entropy lost at an interface

**Theorem.** For all real weights and input pairs, the difference between the mixed square and the square of the mixed value is

$$`(1-a)x^2+ay^2-B_a(x,y)^2=a(1-a)(y-x)^2.`

The right side records the interaction between disagreement of neighboring states and the weight. It vanishes when the two inputs coincide or either input is copied exactly.

**Proof.** Expand $`B_a(x,y)^2` into the two pure squares and the mixed term. Subtraction leaves the coefficient $`a(1-a)` on each pure square and $`-2a(1-a)` on the mixed product. Factoring out the common coefficient recovers the squared difference.
-/

theorem sDissipation (a x y : ℝ) :
    (1-a)*x^2+a*y^2-(sMix a x y)^2 =
      a*(1-a)*(y-x)^2 := by
  unfold sMix
  calc
    _ = a*(1-a)*x^2+a*(1-a)*y^2 -
        2*a*(1-a)*x*y := by
      ring
    _ = _ := by
      ring

/-!
The identity retains the full defect instead of using a convexity inequality. A later summation can therefore locate the exact amount of dissipation. Removing the restriction on $`a` also makes the same identity available for diagnosing unstable weights.
-/

/-!
## 7.4 Realizing the mixture by a flux

**Theorem.** Apply the mixture on every cell with one scalar coefficient, defining $`(B_au)_i=B_a(u_i,u_{i+1})`. If $`u_n=u_0` then the update preserves the total mass on the first $`n` cells.

**Proof.** Use the conservative update with face values $`q_i=-u_i` and step ratio $`a`. At cell $`i` the result is $`u_i+a(-u_i+u_{i+1})`, precisely the mixture. The seam equality gives $`q_n=q_0`. Hence the periodic budget theorem proves the assertion.

The sign in the flux corresponds to transport using the neighbor on the right. This representation also explains why a shared value of $`a` matters to the global budget.
-/

noncomputable def sSweep (a : ℝ) (u : ℕ → ℝ)
    (i : ℕ) : ℝ := sMix a (u i) (u (i+1))

theorem sSweepMass (n : ℕ) (a : ℝ) (u : ℕ → ℝ)
    (hu : u n = u 0) :
    sMass n (sSweep a u) = sMass n u := by
  have he : sSweep a u =
      sUpdate a u (fun i => -u i) := by
    funext i
    unfold sSweep sUpdate sMix
    ring
  rw [he]
  exact sPeriodic n a u _ (congrArg Neg.neg hu)

/-!
The flux identity holds for every cell, including the last cell drawing its neighbor from the seam. The mass conclusion uses no restriction on the coefficient. That restriction enters when passing from a budget to a stability inequality.
-/

/-!
## 7.5 Summing the entropy defect

**Theorem.** Suppose $`u_n=u_0`. The exact global balance for any real weight $`a` is

$$`L_n(B_au)+a(1-a)E_n(u)=L_n(u).`

Here $`E_n` sums the squares of forward differences around the periodic chain. Even the edge crossing the seam is included.

**Proof.** Use the scalar dissipation identity to rewrite the updated square plus its defect as the mixture of the two original squares. Add this equality over the cells. The resulting sum is the total obtained by applying the same sweep to the sequence of squared values. That sequence inherits the seam condition. The mass identity therefore reduces its updated total to $`L_n(u)`.
-/

theorem sEntropy (n : ℕ) (a : ℝ) (u : ℕ → ℝ)
    (hu : u n = u 0) :
    sLoss n (sSweep a u) +
        a*(1-a)*sEnergy n u = sLoss n u := by
  have hs : (u n)^2 = (u 0)^2 := by rw [hu]
  have hm := sSweepMass n a (fun i => (u i)^2) hs
  apply Eq.trans _ hm
  unfold sLoss sEnergy sMass
  unfold sLoss
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold sSweep sGrad
  have hd := sDissipation a (u i) (u (i+1))
  unfold sMix at hd ⊢
  linarith

/-!
The proof applies mass conservation to a second sequence as an algebraic device. It does not assume the square of the output is the output on squares. The exact failure of that commutation is the local defect already calculated.
-/

/-!
## 7.6 Global contraction of the squared size

**Theorem.** If $`0\le a\le1` and $`u_n=u_0`, then the sweep cannot increase the raw squared norm,

$$`L_n(B_au)\le L_n(u).`

The parameter can vary from one state to the next, as long as each individual sweep uses a common admissible weight across all its cells.

**Proof.** Both $`a` and $`1-a` are nonnegative. The gradient energy is a sum of squares, so its product with those two weights is nonnegative as well. The exact entropy balance writes the old loss as the new loss plus this nonnegative quantity. Dropping the latter proves the inequality.
-/

theorem sSweepBound (n : ℕ) (a : ℝ) (u : ℕ → ℝ)
    (hu : u n = u 0)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    sLoss n (sSweep a u) ≤ sLoss n u := by
  have h : 0 ≤ a*(1-a) :=
    mul_nonneg ha (sub_nonneg.mpr hb)
  have he : 0 ≤ sEnergy n u :=
    sLoss_nonneg n _
  have hd := mul_nonneg h he
  linarith [sEntropy n a u hu]

/-!
Only the last step combines the objective values. The separate proof of nonnegative dissipation states the sign information needed by that step. This decomposition is useful when replacing the scalar coefficient by an independently certified dissipation factor.
-/

/-!
## 7.7 Stability of differences

**Theorem.** Let two inputs $`u,v` satisfy the seam condition. If they are advanced with the same weight $`a\in[0,1]`, then

$$`L_n(B_au-B_av)\le L_n(u-v).`

The comparison controls the propagation of perturbations in the state, provided the coefficient is held fixed across the two evaluations.

**Proof.** Subtract the two update formulas. The two terms involving the current cells combine into $`1-a` times their difference, and the neighboring terms combine into $`a` times their difference. Thus the output difference equals the sweep of the input difference. The latter sequence is periodic at the seam because both original inputs are. Apply the single-state bound.
-/

theorem sSweepDistance (n : ℕ) (a : ℝ)
    (u v : ℕ → ℝ) (hu : u n = u 0)
    (hv : v n = v 0) (ha : 0 ≤ a) (hb : a ≤ 1) :
    sLoss n (fun i => sSweep a u i-sSweep a v i) ≤
      sLoss n (fun i => u i-v i) := by
  let d := fun i => u i-v i
  have hd : d n = d 0 := by
    unfold d
    rw [hu,hv]
  have he : (fun i => sSweep a u i-sSweep a v i) =
      sSweep a d := by
    funext i
    unfold sSweep sMix d
    ring
  rw [he]
  exact sSweepBound n a d hd ha hb

/-!
The difference relation is established by extensional equality of entire sequences. Replacing either occurrence of the scalar by a different adaptive choice would invalidate this factorization. The theorem is a fixed-coefficient comparison between inputs.
-/

/-!
## 7.8 A selector perturbation

**Theorem.** For one input $`u`, compare two sweeps using coefficients $`a` and $`b`. Without any seam assumption their difference obeys

$$`L_n(B_au-B_bu)=(a-b)^2E_n(u).`

This separates sensitivity to the learned coefficient from the response to a changed input. A field with large gradient energy magnifies a given coefficient error.

**Proof.** At cell $`i` the state contributions independent of the weights cancel. The remaining difference is $`(a-b)(u_{i+1}-u_i)`. Thus the entire list of differences is a scalar multiple of the gradient list. Applying the scaling law for squared loss gives the displayed identity with the same coefficient at every index.
-/

theorem sSelector (n : ℕ) (a b : ℝ) (u : ℕ → ℝ) :
    sLoss n (fun i => sSweep a u i-sSweep b u i) =
      (a-b)^2*sEnergy n u := by
  have he : (fun i => sSweep a u i-sSweep b u i) =
      (fun i => (a-b)*sGrad u i) := by
    funext i
    unfold sSweep sMix sGrad
    ring
  rw [he]
  exact sLoss_scale n (sGrad u) (a-b)

/-!
The fixed-input identity keeps the exact gradient energy of the observed state. It gives a data-dependent estimate for a weight perturbation without replacing the state by a worst-case norm bound or assuming that the predictor is differentiable.
-/

/-!
## 7.9 Exercise on inadmissible coefficients

**Exercise.** Suppose a periodic field has strictly positive gradient energy. Show that a sweep with a weight outside $`[0,1]` strictly increases its squared size. This detects instability through a global observable rather than a single output overshoot.

**Solution.** When $`a<0` the factor $`1-a` is positive. When $`a>1` the factor $`a` is positive and $`1-a` is negative. In both cases $`a(1-a)<0`. Multiplying by the strictly positive gradient energy preserves negativity. The global entropy balance therefore expresses the old squared norm as the new one plus a negative quantity, proving strict growth. The positive energy hypothesis excludes constant periodic profiles.
-/

theorem sUnstable (n : ℕ) (a : ℝ) (u : ℕ → ℝ)
    (hu : u n = u 0) (he : 0 < sEnergy n u)
    (ha : a < 0 ∨ 1 < a) :
    sLoss n u < sLoss n (sSweep a u) := by
  have h : a*(1-a) < 0 := by
    rcases ha with hl | hr
    · exact mul_neg_of_neg_of_pos hl (by linarith)
    · exact mul_neg_of_pos_of_neg
        (by linarith) (by linarith)
  have hd := mul_neg_of_neg_of_pos h he
  linarith [sEntropy n a u hu]

/-!
The proof divides the inadmissible region into its two connected pieces and handles the signs explicitly. The same entropy equality proves dissipation and growth, so the instability threshold is a property of the update rather than an artifact of an upper estimate.
-/

/-!
# 8. Guarding a learned correction

A network can propose a correction after inspecting the current residual field. [Error-Conditioned Neural Solvers](https://arxiv.org/abs/2606.27354) studies this iterative use of the physical discrepancy. A proposed update is an experiment whose outcome we can sometimes predict before committing to a new state. For the linear Dirichlet operator we can evaluate the image of the proposed change, compute an exact loss along its direction and quantify how well it aligns with the residual. We derive an acceptance test, then translate repeated successful tests into a bound on field error. No learning algorithm is assumed to pass the test. Its validity is checked directly on each proposal.
-/

/-!
## 8.1 Pushing a proposal through the operator

**Theorem.** Let $`u` be a trial field and $`v` a proposed correction, possibly generated by a nonlinear map of $`u`. The physical residual operator $`P_n` of the chain satisfies

$$`P_n(u+t v)=P_nu+tP_nv`

for every scalar $`t`. The coefficient scales the proposal after it has been generated.

**Proof.** Work at an arbitrary output slot. If the mask suppresses this slot then all three operator outputs vanish. Otherwise expand the three point stiffness row of $`u+tv`. Group the terms in $`u` and the terms in $`v`, factoring $`t` out of the latter. Multiplying by the common mesh scale gives the identity.
-/

theorem sPhysLinear (n : ℕ) (u v : ℕ → ℝ)
    (t : ℝ) :
    sPhysical n (fun i => u i+t*v i) =
      fun i => sPhysical n u i +
        t*sPhysical n v i := by
  funext i
  by_cases h : i+1 = n
  · simp [sPhysical, sMask, h]
  · simp only [sPhysical, sMask, ite_eq_right h,
      sStiffRow]
    ring

/-!
The mask is resolved before arithmetic, ensuring the same identity applies to interior equations and empty boundary slots. The theorem compares functions on the entire sequence representation, so substitution in a finite loss requires no separate index bookkeeping.
-/

/-!
## 8.2 A residual for every candidate step

**Theorem.** For a prescribed discrete source $`b`, take the signed residual $`r(u)=b-P_nu`. Put $`d=P_nv`. Then the full residual after scaling a fixed proposal is

$$`r(u+tv)=r(u)-td.`

This sign convention makes positive alignment between $`r` and $`d` desirable for a positive step. The source may have arbitrary coordinates; in a Dirichlet problem its padded boundary slot is normally zero.

**Proof.** Substitute the corrected state into the residual definition. Use linearity of the physical operator to evaluate its image. Subtracting the sum of the two images from the common source leaves the original discrepancy minus the scaled proposal image.
-/

noncomputable def sResidual (n : ℕ) (b u : ℕ → ℝ)
    (i : ℕ) : ℝ := b i-sPhysical n u i

theorem sResidualMove (n : ℕ) (b u v : ℕ → ℝ)
    (t : ℝ) :
    sResidual n b (fun i => u i+t*v i) =
      fun i => sResidual n b u i -
        t*sPhysical n v i := by
  funext i
  unfold sResidual
  rw [sPhysLinear]
  ring

/-!
A proposed field and its image have the same sequence type but different physical units. The operator in the final factor is essential. Subtracting the proposed field directly would generally give an incorrect residual trajectory.
-/

/-!
## 8.3 An exact quadratic loss model

**Theorem.** For any residual vector $`r`, image direction $`d` and step $`t`,

$$`L_n(r-td)=L_n(r)-2t\langle r,d\rangle_n+t^2L_n(d).`

The right side depends on three scalars that can be computed before trying different step lengths. There is no remainder even for steps larger than one as long as the same direction is used throughout.

**Proof.** Expand every square of $`r_i-td_i`. The pure residual squares sum to $`L_n(r)`. The products contribute $`-2t` times the pairing, and the direction squares contribute $`t^2` times the direction loss. Separate the three sums and collect their common factors.
-/

theorem sQuadratic (n : ℕ) (r d : ℕ → ℝ) (t : ℝ) :
    sLoss n (fun i => r i-t*d i) =
      sLoss n r - 2*t*sPair n r d +
        t^2*sLoss n d := by
  unfold sLoss sPair
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The proof combines the separate sums into a single expression before comparing summands. This order avoids expanding numerical mesh coefficients and makes the result independent of the particular physical operator that produced the image direction.
-/

/-!
## 8.4 The excess from a mistuned step

**Theorem.** Suppose $`sL_n(d)=\langle r,d\rangle_n`. Then for every real step $`t` the difference from the objective at $`s` is

$$`L_n(r-td)-L_n(r-sd)=(t-s)^2 L_n(d).`

This exact identity quantifies the sensitivity to rounding a suggested line search step. It remains valid when the direction vanishes on the active prefix.

**Proof.** Expand both objectives by the quadratic formula. The two constant terms cancel. Substitute $`sL_n(d)` for the residual pairing and factor out $`L_n(d)`. The remaining coefficient is $`t^2-s^2-2s(t-s)`, which equals the square of the step discrepancy. This gives the formula without dividing by the direction energy.
-/

theorem sStepExcess (n : ℕ) (r d : ℕ → ℝ)
    (s t : ℝ) (hs : s*sLoss n d = sPair n r d) :
    sLoss n (fun i => r i-t*d i) -
      sLoss n (fun i => r i-s*d i) =
      (t-s)^2*sLoss n d := by
  rw [sQuadratic, sQuadratic]
  rw [← hs]
  ring

/-!
Using the line equation as the hypothesis distinguishes a formula certifying a step from a formula computing one. For a degenerate direction the equation can hold at many steps. The identity still measures their objective difference correctly.
-/

/-!
## 8.5 Computing an optimal real step

**Theorem.** When $`L_n(d)>0`, put $`s=\langle r,d\rangle_n/L_n(d)`. Among all real steps $`t`, this choice satisfies

$$`L_n(r-sd)\le L_n(r-td).`

The comparison allows negative steps. If the algorithm imposes nonnegative steps, a separate check must decide whether the computed ratio is admissible.

**Proof.** The direction energy is nonzero, so the stated ratio satisfies the line equation by multiplication and cancellation. Apply the step excess identity with that value of $`s`. The resulting squared discrepancy is nonnegative, as is its product with the positive direction energy. Thus the objective at any competing step is at least the value at the ratio.
-/

noncomputable def sStep (n : ℕ) (r d : ℕ → ℝ) :
    ℝ := sPair n r d / sLoss n d

theorem sBest (n : ℕ) (r d : ℕ → ℝ)
    (hd : 0 < sLoss n d) (t : ℝ) :
    sLoss n (fun i => r i-sStep n r d*d i) ≤
      sLoss n (fun i => r i-t*d i) := by
  have hs : sStep n r d*sLoss n d = sPair n r d :=
    div_mul_cancel₀ _ hd.ne'
  apply sub_nonneg.mp
  rw [sStepExcess n r d _ _ hs]
  exact mul_nonneg (sq_nonneg _) hd.le

/-!
The strict lower bound justifies the computation of the scalar. The proof tests the resulting witness against an arbitrary competitor. No search over discretized steps or differentiability of an optimization routine enters the certificate.
-/

/-!
## 8.6 A division-free acceptance condition

**Theorem.** Let $`R=L_n(r)`, $`D=L_n(d)>0` and $`p=\langle r,d\rangle_n`. If $`p^2\ge\gamma RD` and $`sD=p`, then

$$`L_n(r-sd)\le(1-\gamma)R.`

For $`\gamma` between zero and one this tests whether the direction captures a required fraction of the residual in squared units.

**Proof.** Multiply the quadratic loss at $`s` by $`D`. Substitute the line equation into both terms involving $`s`. Their sum becomes $`-p^2`, so the product equals $`RD-p^2`. The alignment hypothesis bounds this by $`(1-\gamma)RD`. Cancel the strictly positive factor $`D` to obtain the claimed contraction.
-/

theorem sAccept (n : ℕ) (r d : ℕ → ℝ)
    (γ s : ℝ) (hd : 0 < sLoss n d)
    (hs : s*sLoss n d = sPair n r d)
    (ha : γ*sLoss n r*sLoss n d ≤
      (sPair n r d)^2) :
    sLoss n (fun i => r i-s*d i) ≤
      (1-γ)*sLoss n r := by
  rw [sQuadratic, ← hs]
  rw [← hs] at ha
  apply le_of_mul_le_mul_right _ hd
  linarith

/-!
Although the comparison is nonlinear in the original vectors, it reduces to one polynomial inequality in scalar summaries. The alignment threshold is checked without computing a cosine, a square root or a normalized residual when the residual already vanishes.
-/

/-!
## 8.7 A run of accepted proposals

**Theorem.** Let $`r^k,d^k` be residuals and proposal images. Assume $`r^{k+1}=r^k-s_kd^k`, each image has positive squared norm, and each pair meets the previous alignment and line equations with common $`\gamma\le1`. Then

$$`L_n(r^m)\le(1-\gamma)^m L_n(r^0).`

For positive $`\gamma` this is a geometric performance certificate for the actual sequence of tested proposals.

**Proof.** The zero-step bound is equality. At a successor step apply the acceptance theorem to bound the next loss by $`1-\gamma` times the present one. Multiply the induction estimate by this nonnegative factor and combine the two bounds. Collecting powers yields the claimed exponent.
-/

theorem sRun (n m : ℕ) (r d : ℕ → ℕ → ℝ)
    (s : ℕ → ℝ) (γ : ℝ) (hg : γ ≤ 1)
    (hm : ∀ k, r (k+1) =
      fun i => r k i-s k*d k i)
    (hd : ∀ k, 0 < sLoss n (d k))
    (hs : ∀ k, s k*sLoss n (d k) =
      sPair n (r k) (d k))
    (ha : ∀ k, γ*sLoss n (r k)*sLoss n (d k) ≤
      (sPair n (r k) (d k))^2) :
    sLoss n (r m) ≤ (1-γ)^m*sLoss n (r 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [hm k]
    apply le_trans (sAccept n _ _ γ (s k)
      (hd k) (hs k) (ha k))
    have h := mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr hg)
    rw [pow_succ]
    linarith

/-!
The recurrence and scalar tests are hypotheses about the generated sequence. No assumption about training success is hidden in the conclusion. The theorem allows a different proposal direction at every step while retaining a common certified alignment threshold.
-/

/-!
## 8.8 What the residual says about the field

**Theorem.** Let $`w` be a reference solution satisfying $`P_nw=b` and let $`u` satisfy the same endpoint data. Then

$$`L_n(Tu-Tw)\le L_n(r(u)).`

This provides a field error certificate for any accepted state. It also applies to rejected states whose residuals are available. The loss is computed against a known source without needing the reference values in the interior.

**Proof.** Apply the comparison estimate for the physical operator to $`u,w`. Substitute $`b` for $`P_nw`. The two residual arrays $`P_nu-b` and $`b-P_nu` have opposite signs, hence identical squared losses. The second is the signed residual required here.
-/

theorem sFieldBound (n : ℕ) (u w b : ℕ → ℝ)
    (h0 : u 0 = w 0) (hn : u n = w n)
    (hw : sPhysical n w = b) :
    sLoss n (fun i => u (i+1)-w (i+1)) ≤
      sLoss n (sResidual n b u) := by
  apply le_trans (sCompare n u w h0 hn)
  apply le_of_eq
  unfold sLoss
  apply Finset.sum_congr rfl
  intro i _
  unfold sResidual
  rw [hw]
  ring

/-!
This result uses the discrete stability theorem instead of assuming that reducing the residual reduces every field error by the same factor. The upper certificate can decrease along a trajectory even when individual solution coordinates move nonmonotonically.
-/

/-!
## 8.9 Exercise on a backward direction

**Exercise.** A predictor proposes an image direction $`d` with $`\langle r,d\rangle_n\le0`. Show that no nonnegative step along this proposal can improve the residual loss. Allow the direction to be zero.

**Solution.** Expand the objective at $`t\ge0`. The linear change $`-2t\langle r,d\rangle_n` is nonnegative because the pairing is nonpositive. The quadratic change $`t^2L_n(d)` is also nonnegative. Their sum therefore cannot decrease the starting loss.

A positive acceptance fraction based only on the squared alignment does not enforce the sign of the optimal step. A code path allowing only forward corrections should inspect the sign of the pairing separately.
-/

theorem sWrongWay (n : ℕ) (r d : ℕ → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hp : sPair n r d ≤ 0) :
    sLoss n r ≤ sLoss n (fun i => r i-t*d i) := by
  rw [sQuadratic]
  have hq := mul_nonneg (sq_nonneg t)
    (sLoss_nonneg n d)
  have hl := mul_nonpos_of_nonneg_of_nonpos ht hp
  linarith

/-!
The sign argument covers a zero pairing and a zero step. It uses no normalized direction and therefore remains meaningful at a stationary trial where a division-based update would require explicit safeguards.
-/

/-!
# 9. Identifying a spatial conductivity

He and collaborators use distinct neural representations of conductivity and state variables in [Physics-Informed Neural Networks for Multiphysics Data Assimilation with Application to Subsurface Transport](https://arxiv.org/abs/1912.02968). A central question is whether the chosen measurements distinguish changes in the material. We examine a chain where the conductivity multiplies the gradient. A single boundary experiment reveals an aggregate resistance. Interior gradient and flux measurements can provide more, depending on whether the applied fields excite each edge. We keep the orientation $`q_i=k_i(u_{i+1}-u_i)`, with any conventional minus sign absorbed in the reported flux direction. All measurements in this chapter refer to the same fixed mesh.
-/

/-!
## 9.1 A constant current from interior balance

**Theorem.** Let $`q` be a sequence of edge currents on a chain of length $`n`. Suppose $`q_i-q_{i+1}=0` whenever $`i+1<n`. Then $`q_j=q_0` for each $`j<n`. Every interior balance is used only once in propagating the common current through the chain.

**Proof.** The initial assertion is reflexive. Suppose the assertion holds at edge $`j` and that edge $`j+1` is present. The balance at the intervening vertex gives $`q_j=q_{j+1}`. Reversing this equality and composing it with $`q_j=q_0` completes the induction. For an empty chain no edge has to satisfy the conclusion.
-/

theorem sConstantCurrent (n : ℕ) (q : ℕ → ℝ)
    (h : ∀ i, i+1 < n → sDiv q i = 0) :
    ∀ j < n, q j = q 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    have he : q k = q (k+1) :=
      sub_eq_zero.mp (h k hk)
    exact he.symm.trans (ih (by omega))

/-!
The divergence condition stops before the last edge. This avoids postulating a current on the exterior of the chain. The proof requires no constitutive model and therefore separates interior balance from conversion of a gradient into a current.
-/

/-!
## 9.2 The resistance measured by the endpoints

**Theorem.** Suppose each active conductivity $`k_i` is nonzero and $`k_i(Gu)_i=J` on every edge. Then the endpoint displacement is

$$`u_n-u_0=J\sum_{i<n}1/k_i.`

This is a series law for the discrete chain. The input data at its two endpoints depend on the conductivity through the sum of reciprocal values.

**Proof.** Solve the local flux equation by division by $`k_i`. This gives $`(Gu)_i=J(1/k_i)` at each edge, with the stated nonzero condition justifying cancellation. Sum all the gradients and use telescoping on the left. On the right factor the common current outside the sum of resistances.
-/

noncomputable def sResistance (n : ℕ) (k : ℕ → ℝ) :
    ℝ := ∑ i ∈ Finset.range n, 1/k i

theorem sSeries (n : ℕ) (u k : ℕ → ℝ) (J : ℝ)
    (hk : ∀ i < n, k i ≠ 0)
    (hq : ∀ i < n, sFlux k u i = J) :
    u n-u 0 = J*sResistance n k := by
  rw [← sChain]
  unfold sResistance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [← hq i h]
  unfold sFlux
  have hne := hk i h
  field_simp

/-!
The conductivities are allowed to vary on each edge. The proof invokes the nonvanishing assumption only at the current summation index. The measured endpoint displacement and current remain symbolic, including their signs.
-/

/-!
## 9.3 A boundary measurement cannot locate a layer

**Theorem.** Consider two edges with nonzero conductivities $`a,b` and common current $`J`. Starting at zero, the configurations $`(a,b)` and $`(b,a)` can realize the same endpoint displacement

$$`d=J/a+J/b.`

The corresponding intermediate values are $`J/a` and $`J/b`. Thus swapping layers can leave all the prescribed boundary data unchanged.

**Proof.** For the first configuration the initial drop gives $`a(J/a)=J`. Subtracting the intermediate value from $`d` leaves $`J/b`, so the second current also equals $`J`. Reverse the two assignments and repeat the cancellations for the second configuration. Both use the same total displacement and current regardless of the order of the layers.
-/

theorem sSwapLayers (a b J : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    let d := J/a + J/b
    a*(J/a) = J ∧ b*(d-J/a) = J ∧
    b*(J/b) = J ∧ a*(d-J/b) = J := by
  intro d
  have hf : d-J/a = J/b := by unfold d; ring
  have hg : d-J/b = J/a := by unfold d; ring
  rw [hf, hg]
  exact ⟨mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb,
    mul_div_cancel₀ _ hb, mul_div_cancel₀ _ ha⟩

/-!
The four equations provide two explicit realizations of one observation. Since the theorem quantifies over arbitrary nonzero values, a user can choose distinct positive conductivities to obtain genuinely different layer arrangements with the same boundary measurements.
-/

/-!
## 9.4 Identifying one illuminated edge

**Theorem.** Suppose a measured state $`u` has nonzero gradient on edge $`i`. If two conductivity fields $`k` and $`p` produce the same flux on this edge for that state, then $`k_i=p_i`.

The state is fixed and known in this assertion. A joint estimation problem in which each conductivity comes with its own unknown state needs additional measurements or equations.

**Proof.** Expand the two flux expressions. Their equality says $`k_i(Gu)_i=p_i(Gu)_i`. The shared gradient is nonzero, so cancel it from the right of both products. The cancellation determines precisely the conductivity at the tested edge, with no claim about other edges.
-/

theorem sEdgeIdentify (k p u : ℕ → ℝ) (i : ℕ)
    (hg : sGrad u i ≠ 0)
    (hq : sFlux k u i = sFlux p u i) :
    k i = p i := by
  have h : k i*sGrad u i = p i*sGrad u i := by
    exact hq
  apply mul_right_cancel₀ hg
  exact h

/-!
Cancellation checks the exact excitation requirement. It gives a uniqueness statement in exact arithmetic but carries no quantitative estimate of sensitivity to noise. The subsequent bounds replace nonvanishing by a measured lower limit on squared gradients.
-/

/-!
## 9.5 Quantitative excitation on a chain

**Theorem.** Suppose the observed state $`u` satisfies $`(Gu)_i^2\ge\beta` on every edge $`i<n`. Then

$$`\beta L_n(k-p)\le L_n(q(k,u)-q(p,u)),`

where $`q(k,u)` denotes the constitutive flux. A strictly positive $`\beta` gives quantitative separation between distinct conductivity estimates.

**Proof.** At each edge the flux difference is $`(k_i-p_i)(Gu)_i`. Its square is the conductivity discrepancy squared times the squared gradient. Multiply the excitation inequality by the nonnegative conductivity discrepancy squared. This bounds the local product below by $`\beta(k_i-p_i)^2`. Sum the local inequalities and pull the common factor outside the sum.
-/

theorem sExcited (n : ℕ) (k p u : ℕ → ℝ) (β : ℝ)
    (hg : ∀ i < n, β ≤ (sGrad u i)^2) :
    β*sLoss n (fun i => k i-p i) ≤
      sLoss n (fun i => sFlux k u i-sFlux p u i) := by
  unfold sLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := hg i (Finset.mem_range.mp hi)
  apply le_trans (mul_le_mul_of_nonneg_right h
    (sq_nonneg (k i-p i)))
  unfold sFlux
  apply le_of_eq
  ring

/-!
The theorem compares full constitutive flux arrays. It cannot be applied directly when only their divergences are observed, because those observations permit a common offset. The measurement model in the formal statement is essential to its interpretation.
-/

/-!
## 9.6 Pooling several experiments

**Theorem.** Focus on one edge with two competing material values $`a,b`. Let $`g_j` be the measured gradient there under experiment $`j<m`. The total squared flux discrepancy is

$$`L_m(ag-bg)=(a-b)^2 L_m(g).`

Pooling the experiments therefore exposes the accumulated gradient energy at a location. An individual experiment may have a vanishing gradient without spoiling the usefulness of the entire collection.

**Proof.** At every experiment the difference $`ag_j-bg_j` factors as $`(a-b)g_j`. Thus the vector of discrepancies is a common scalar multiple of the gradient vector. Apply the previously proved loss scaling identity to obtain the desired equality.
-/

theorem sPoolEdge (m : ℕ) (g : ℕ → ℝ) (a b : ℝ) :
    sLoss m (fun j => a*g j-b*g j) =
      (a-b)^2*sLoss m g := by
  have he : (fun j => a*g j-b*g j) =
      (fun j => (a-b)*g j) := by
    funext j
    exact (sub_mul a b (g j)).symm
  rw [he]
  exact sLoss_scale m g (a-b)

/-!
Here the loss index represents experiments, while earlier it represented spatial locations. Both roles are finite sums of real squares. Using the same primitive operation permits reuse of the scaling theorem without identifying experiment indices with vertices.
-/

/-!
## 9.7 A global certificate from pooled probes

**Theorem.** Write $`g_{ij}` for the measured gradient at edge $`i` in experiment $`j`, and assume $`\sum_{j<m}g_{ij}^2\ge\beta` for each $`i<n`. The total squared flux discrepancy, summed over all experiments and edges, dominates $`\beta L_n(k-p)`.

The assumption permits different experiments to illuminate different regions. No single state needs a uniform gradient across the chain.

**Proof.** For each edge use the pooled identity with the two material values $`k_i,p_i`. Replace the pooled gradient energy by its lower bound, multiplied by the nonnegative squared material discrepancy. Add the resulting inequalities across the spatial index to recover the desired estimate.
-/

theorem sPooled (n m : ℕ) (k p : ℕ → ℝ)
    (g : ℕ → ℕ → ℝ) (β : ℝ)
    (hg : ∀ i < n, β ≤ sLoss m (g i)) :
    β*sLoss n (fun i => k i-p i) ≤
      ∑ i ∈ Finset.range n, sLoss m (fun j =>
        k i*g i j - p i*g i j) := by
  unfold sLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := hg i (Finset.mem_range.mp hi)
  apply le_trans (mul_le_mul_of_nonneg_right h
    (sq_nonneg (k i-p i)))
  apply le_of_eq
  exact (mul_comm _ _).trans
    (sPoolEdge m (g i) (k i) (p i)).symm

/-!
The nested sums put the experiment loss inside each edge term. The condition can therefore be checked locally before aggregating over the chain. It is a property of the chosen excitations and a known state field in each experiment.
-/

/-!
## 9.8 Noisy comparison without a known truth

**Theorem.** Fix a measured state $`u` whose squared gradients dominate $`\beta`. Given a measured flux list $`y`, let $`e(k)=q(k,u)-y` and likewise for $`p`. Then

$$`\beta L_n(k-p)\le2L_n(e(k))+2L_n(e(p)).`

This controls disagreement between two inferred materials from their respective fits to the same observations, with no declaration that either fitted material is correct.

**Proof.** Apply excitation stability to the two predicted fluxes. Their difference is the difference of the two observation residuals because the measurement cancels. For each coordinate the square of a difference is bounded by twice the sum of the squares, by nonnegativity of the square of the sum. Add over the chain.
-/

theorem sFitDiameter (n : ℕ) (k p u y : ℕ → ℝ)
    (β : ℝ) (hg : ∀ i < n, β ≤ (sGrad u i)^2) :
    β*sLoss n (fun i => k i-p i) ≤
      2*sLoss n (fun i => sFlux k u i-y i) +
      2*sLoss n (fun i => sFlux p u i-y i) := by
  apply le_trans (sExcited n k p u β hg)
  unfold sLoss
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg
    (sFlux k u i+sFlux p u i-2*y i)]

/-!
The theorem takes the measured flux as an arbitrary list. Both models must be evaluated against that same list and a common set of gradients. Errors in an independently inferred gradient are outside this particular bound.
-/

/-!
## 9.9 Exercise on a missing excitation

**Exercise.** Suppose the measured gradient vanishes on a specific edge $`j`. Show that changing the conductivity there by an arbitrary amount leaves the entire predicted flux sequence unchanged, while the conductivity discrepancy at $`j` equals that prescribed change.

**Solution.** Define $`p_i=k_i` for $`i\ne j` and $`p_j=k_j+c`. The difference at $`j` is $`c`. At any other location the two products defining the flux agree because the material values agree. At $`j` the common gradient is zero and kills either material value. Equality follows at every index. The example isolates an exact information deficit even when the complete flux field is measured.
-/

theorem sDarkEdge (u k : ℕ → ℝ) (j : ℕ) (c : ℝ)
    (h : sGrad u j = 0) :
    ∃ p : ℕ → ℝ, p j-k j = c ∧
      sFlux p u = sFlux k u := by
  refine ⟨fun i => if i = j then k i+c else k i, ?_⟩
  constructor
  · simp
  funext i
  by_cases hi : i = j
  · subst i
    simp [sFlux, h]
  · simp [sFlux, hi]

/-!
A piecewise sequence gives a constructive witness. The theorem works with arbitrary real conductivity predictions. If positivity is required for the modified field, choose a positive change and start from positive conductivity. The identification issue then persists.
-/

/-!
# 10. Regularizing the learned inverse

The network in a reconstruction method may encode information about plausible materials. Li and collaborators study learned penalties in [NETT: Solving Inverse Problems with Deep Neural Networks](https://arxiv.org/abs/1803.00092). We consider a tractable restriction in which a network provides a reference value on each edge and a quadratic penalty measures departures from that reference. The data model is the measured flux relation of the preceding chapter with known gradients. By solving the regularized problem exactly we can see what comes from the observations, what is inherited from the reference and where sensitivity to measurement noise is largest. All estimates here concern the specified quadratic model.
-/

/-!
## 10.1 Balancing a measurement and a prediction

**Theorem.** For gradient $`g`, measured flux $`y`, reference prediction $`p` and penalty strength $`\mu>0`, define the estimator

$$`z=\frac{gy+\mu p}{g^2+\mu}.`

It satisfies the normal equation $`(g^2+\mu)z=gy+\mu p`. We will use this equation to prove optimality for the objective $`(gx-y)^2+\mu(x-p)^2`. It represents a local compromise between fitting flux and following a learned reference.

**Proof.** The square $`g^2` is nonnegative. Adding the strictly positive penalty makes the denominator strictly positive for every gradient, including zero. Multiplication of the estimator by its denominator therefore cancels the division and leaves exactly $`gy+\mu p`.
-/

noncomputable def sReg (g y p μ : ℝ) : ℝ :=
  (g*y+μ*p)/(g^2+μ)

theorem sNormal (g y p μ : ℝ) (hm : 0 < μ) :
    (g^2+μ)*sReg g y p μ = g*y+μ*p := by
  have hd : 0 < g^2+μ :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hm
  unfold sReg
  exact mul_div_cancel₀ _ hd.ne'

/-!
The explicit positivity assumption excludes a singular estimator at a dark edge. Once the identity is available, most of the optimization arguments can proceed polynomially, without expanding a quotient or propagating a denominator through a finite sum.
-/

/-!
## 10.2 Completing the square at the optimizer

**Theorem.** Put $`C(x)=(gx-y)^2+\mu(x-p)^2` and let $`z` denote the regularized estimate with $`\mu>0`. At every competing value $`x`,

$$`C(x)-C(z)=(g^2+\mu)(x-z)^2.`

The identity retains both sources of curvature. The observation contributes $`g^2` while the prior contributes the constant floor $`\mu`.

**Proof.** Subtract the two expanded costs. The constants disappear and the linear term in the difference is $`-2(gy+\mu p)(x-z)`. Replace its coefficient using the normal equation. Combining with $`(g^2+\mu)(x^2-z^2)` leaves $`(g^2+\mu)(x-z)^2`. No restriction on the sign of the data or the competitor is needed.
-/

noncomputable def sCost (g y p μ x : ℝ) : ℝ :=
  (g*x-y)^2+μ*(x-p)^2

theorem sCostGap (g y p μ x : ℝ) (hm : 0 < μ) :
    sCost g y p μ x -
      sCost g y p μ (sReg g y p μ) =
      (g^2+μ)*(x-sReg g y p μ)^2 := by
  have h := sNormal g y p μ hm
  have e := congrArg
    (fun a => a*(x-sReg g y p μ)) h
  unfold sCost
  linarith

/-!
The normal equation is multiplied by the distance from the candidate. This supplies the precise polynomial equality needed to remove the mixed term. The arithmetic tactic can then work with the estimator treated as an atomic scalar.
-/

/-!
## 10.3 A certificate over the entire mesh

**Theorem.** Apply the scalar estimator to every measured edge, producing a list $`z`. Write $`\mathcal J(x)=\sum_{i<n} C_i(x_i)` for the total objective using local data $`g_i,y_i,p_i` and common $`\mu>0`. Then

$$`\mu L_n(x-z)\le\mathcal J(x)-\mathcal J(z).`

An upper estimate on the objective gap therefore provides a quantitative certificate for the distance to the regularized reconstruction.

**Proof.** Apply the scalar cost identity separately at every coordinate. Replace each curvature $`g_i^2+\mu` by its lower bound $`\mu`, preserving the inequality because the factor multiplying it is a square. Sum over the mesh and separate the two objective sums.
-/

noncomputable def sEst (g y p : ℕ → ℝ)
    (μ : ℝ) (i : ℕ) : ℝ := sReg (g i) (y i) (p i) μ

noncomputable def sObj (n : ℕ) (g y p : ℕ → ℝ)
    (μ : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, sCost (g i) (y i) (p i) μ (x i)

theorem sGlobalGap (n : ℕ) (g y p x : ℕ → ℝ)
    (μ : ℝ) (hm : 0 < μ) :
    μ*sLoss n (fun i => x i-sEst g y p μ i) ≤
      sObj n g y p μ x -
      sObj n g y p μ (sEst g y p μ) := by
  unfold sLoss sObj
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold sEst
  rw [sCostGap _ _ _ _ _ hm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [sq_nonneg (g i)]

/-!
The objective and estimator are defined on whole sequences, while the bound controls only the observed prefix. The scalar penalty is shared across sites. This is why it can be extracted as one common lower bound.
-/

/-!
## 10.4 Uniqueness on the fitted coordinates

**Theorem.** If a competing field $`x` has total cost no greater than the coordinatewise estimate $`z` for $`\mu>0`, then $`x_i=z_i` at every active index. This certifies optimality and excludes any distinct competitor on the fitted prefix with an equal or smaller objective.

**Proof.** The global gap inequality places the nonnegative quantity $`\mu L_n(x-z)` below a nonpositive difference of costs. Thus the product is zero. The multiplier is strictly positive, so the loss must vanish. Apply the zero loss characterization to obtain $`x_i-z_i=0` for all $`i<n`. This establishes agreement at exactly the coordinates that enter the objective.
-/

theorem sOptimal (n : ℕ) (g y p x : ℕ → ℝ)
    (μ : ℝ) (hm : 0 < μ)
    (hc : sObj n g y p μ x ≤
      sObj n g y p μ (sEst g y p μ)) :
    ∀ i < n, x i = sEst g y p μ i := by
  let d := fun i => x i-sEst g y p μ i
  have hg := sGlobalGap n g y p x μ hm
  have hz : μ*sLoss n d = 0 := by
    apply le_antisymm
    · exact le_trans hg (sub_nonpos.mpr hc)
    · exact mul_nonneg hm.le (sLoss_nonneg n d)
  have he := (mul_eq_zero.mp hz).resolve_left hm.ne'
  intro i hi
  exact sub_eq_zero.mp ((sLoss_zero n d).mp he i hi)

/-!
The formulation compares an arbitrary competitor to a fully constructed field. It avoids assuming the existence of a minimizer. Equality is deliberately restricted to the active indices because the objective cannot distinguish extensions beyond those coordinates.
-/

/-!
## 10.5 Quantifying the reference bias

**Theorem.** Suppose the measured flux is exact, $`y=gk`, for a true local conductivity $`k`. For a positive penalty the error of the regularized estimate satisfies

$$`(g^2+\mu)(z-k)=\mu(p-k).`

This expresses how a learned reference error enters an exact physical reconstruction. Improving the data fit alone does not guarantee that a fixed positive penalty will reproduce the truth.

**Proof.** Multiply the estimator by $`g^2+\mu` using the normal equation. The data term becomes $`g^2k`. Subtracting $`(g^2+\mu)k` cancels this observed contribution. The remainder is $`\mu p-\mu k`, which factors as stated. The calculation remains valid at a vanishing gradient.
-/

theorem sReferenceBias (g k p μ : ℝ)
    (hm : 0 < μ) :
    (g^2+μ)*(sReg g (g*k) p μ-k) =
      μ*(p-k) := by
  have h := sNormal g (g*k) p μ hm
  calc
    _ = (g^2+μ)*sReg g (g*k) p μ -
        (g^2+μ)*k := by ring
    _ = _ := by rw [h]; ring

/-!
The formula keeps the sensitivity in multiplication form. This exposes the division required to turn the identity into an error estimate and keeps the excitation and penalty contributions to curvature visible as separate quantities.
-/

/-!
## 10.6 A sharp bound on noise transmission

**Theorem.** Hold $`g,p,\mu` fixed with $`\mu>0`. For two flux values $`y,w`, let $`d` be the difference of their regularized estimates. Then

$$`4\mu d^2\le(y-w)^2.`

The estimate is uniform over the local gradient, including arbitrarily weak excitation.

**Proof.** Subtract the two normal equations. This gives $`(g^2+\mu)d=g(y-w)`. Multiply by $`d` and expand the nonnegative square $`(y-w-2gd)^2`. Replace $`g(y-w)d` using the multiplied identity. The terms containing $`g^2d^2` cancel and the remainder is $`(y-w)^2-4\mu d^2`. Its nonnegativity gives the bound. The next exercise will test the constant at a particular excitation.
-/

theorem sNoise (g y w p μ : ℝ) (hm : 0 < μ) :
    4*μ*(sReg g y p μ-sReg g w p μ)^2 ≤
      (y-w)^2 := by
  let d := sReg g y p μ-sReg g w p μ
  have hd : (g^2+μ)*d = g*(y-w) := by
    unfold d
    linarith [sNormal g y p μ hm, sNormal g w p μ hm]
  have he := congrArg (fun t => t*d) hd
  change 4*μ*d^2 ≤ (y-w)^2
  linarith [sq_nonneg (y-w-2*g*d)]

/-!
The cancellation uses a square involving both the data difference and the output difference. Bounding these pieces separately would obscure the constant. The proof is valid for every pair of measurements and places no distributional condition on the noise.
-/

/-!
## 10.7 Data perturbations on an arbitrary mesh

**Theorem.** Keep the gradients and learned reference fixed. For two lists of flux measurements $`y,w` let $`z(y),z(w)` be their fitted conductivity fields for the same positive penalty strength. Then

$$`4\mu L_n(z(y)-z(w))\le L_n(y-w).`

This stability bound has no factor growing with the number of measured edges. It applies to perturbations correlated across the entire mesh.

**Proof.** Apply the scalar noise estimate with $`g_i,p_i,y_i,w_i` at edge $`i`. All estimates have the same coefficient $`4\mu`. Add them over the active prefix and move this coefficient outside the sum. Recognize the resulting expressions as the losses of the field and data differences.
-/

theorem sMeshNoise (n : ℕ) (g y w p : ℕ → ℝ)
    (μ : ℝ) (hm : 0 < μ) :
    4*μ*sLoss n (fun i => sEst g y p μ i -
      sEst g w p μ i) ≤
      sLoss n (fun i => y i-w i) := by
  unfold sLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact sNoise (g i) (y i) (w i) (p i) μ hm

/-!
The common reference is an explicit argument to both estimates. If a network recomputes its prediction from each new measurement, the hypotheses no longer describe the full change. A second bound must then account for that change in reference.
-/

/-!
## 10.8 When the learned reference also moves

**Theorem.** With the gradient and measurement fixed, two real references $`p,q` satisfy

$$`|z(p)-z(q)|^2\le |p-q|^2`

for every positive penalty. Here $`z(p)` denotes the estimate at reference $`p`. This controls the part of the reconstruction error contributed by a moving reference.

**Proof.** Write $`d=z(p)-z(q)`. Subtraction of the two normal equations gives $`(g^2+\mu)d=\mu(p-q)`. Multiply by $`d`. Nonnegativity of $`(gd)^2` gives $`\mu d^2\le\mu(p-q)d`. Cancel the positive penalty. Now expand $`(p-q-d)^2\ge0` and combine the two inequalities to get $`d^2\le(p-q)^2`. Squared absolute values of real numbers equal ordinary squares.
-/

theorem sPriorMotion (g y p q μ : ℝ)
    (hm : 0 < μ) :
    (sReg g y p μ-sReg g y q μ)^2 ≤ (p-q)^2 := by
  let d := sReg g y p μ-sReg g y q μ
  have hd : (g^2+μ)*d = μ*(p-q) := by
    unfold d
    linarith [sNormal g y p μ hm, sNormal g y q μ hm]
  have he := congrArg (fun t => t*d) hd
  have hb : d^2 ≤ (p-q)*d := by
    apply le_of_mul_le_mul_left _ hm
    linarith [sq_nonneg (g*d)]
  change d^2 ≤ (p-q)^2
  linarith [sq_nonneg (p-q-d)]

/-!
The estimate handles arbitrary signs of the gradient by preserving its square. It describes sensitivity of the local inverse to a changed network output. The stability of the network itself as a map of observations is a separate issue.
-/

/-!
## 10.9 Exercise on the worst excitation

**Exercise.** Suppose the excitation satisfies $`g^2=\mu>0`. Prove that the scalar data perturbation estimate is an equality for every pair of flux readings with the same reference. Explain what the equality says about a uniform improvement of the constant.

**Solution.** The difference $`d` satisfies $`2\mu d=g(y-w)` by the two normal equations and the chosen excitation. Square this identity to obtain $`4\mu^2d^2=\mu(y-w)^2`. Cancel the positive penalty, giving exactly $`4\mu d^2=(y-w)^2`. Distinct readings yield equality with positive right side, ruling out an increase of the coefficient multiplying $`d^2` uniformly over all gradients.
-/

theorem sSharp (g y w p μ : ℝ)
    (hm : 0 < μ) (hg : g^2 = μ) :
    4*μ*(sReg g y p μ-sReg g w p μ)^2 =
      (y-w)^2 := by
  let d := sReg g y p μ-sReg g w p μ
  have hd : (g^2+μ)*d = g*(y-w) := by
    unfold d
    linarith [sNormal g y p μ hm, sNormal g w p μ hm]
  rw [hg] at hd
  have he : ((μ+μ)*d)^2 = (g*(y-w))^2 :=
    congrArg (fun t : ℝ => t^2) hd
  rw [mul_pow g, hg] at he
  change 4*μ*d^2 = (y-w)^2
  apply mul_left_cancel₀ hm.ne'
  linarith

/-!
The excitation assumption enters after subtracting the normal equations. The last cancellation is justified by strict positivity even though the squared difference of readings could be zero. The certificate therefore covers exact ties as well as arbitrarily large perturbations.
-/

/-!
# 11. Information before approximation

Suppose the input to a surrogate is a forcing field and its output is the temperature at a particular probe. One group can buy more sensors. Another can increase the latent dimension of the network. Which investment could eliminate an observed discrepancy? Separate the observation map from the trainable part before answering. A particularly revealing experiment is to search for two forcings that produce identical sensor readings.

The branch and trunk architecture of Lu, Jin and Karniadakis in [DeepONet](https://arxiv.org/abs/1910.03193) provides one setting for this question. The next bounds apply to any deterministic predictor that uses only the recorded readings. We start with a single scalar output because a failure at a single probe already matters to a user who requests that quantity.
-/

/-!
## 11.1 The fiber of a sensor

Write $`S:X\to Y` for the data collection procedure and $`D:Y\to Z` for a deterministic decoder. A fiber of $`S` consists of all inputs with a prescribed measurement. The output space can itself be a space of functions.

**Theorem.** If $`S(x)=S(y)`, then the two reconstructed outputs are equal for every $`D`.

**Proof.** Substitute the common measurement into the decoder. Both evaluations now have the same argument and use the same function. This proves the assertion without a metric on any of the spaces. In experiments, fix the trained parameters and any inference randomness before interpreting a difference as evidence of additional inputs to a decoder.
-/

theorem tFiber {X Y Z : Type}
    (S : X → Y) (D : Y → Z)
    {x y : X} (h : S x = S y) :
    D (S x) = D (S y) := by
  exact congrArg D h

/-!
Function congruence is the entire mechanism. A value of type $`Z` need not have decidable equality. The given equality is transported to an equality of outputs without any test for whether two computed values coincide.
-/

/-!
## 11.2 The cost of two indistinguishable fields

**Theorem.** Let $`F:X\to\mathbb R` be the response we want. For measurements coinciding at $`x,y`, the sum of the two absolute errors of $`D\circ S` is at least $`|F(x)-F(y)|`.

**Proof.** Use the common prediction as an intermediate point on the real line. The difference of the true responses is the sum of the difference from the first response to that point and the difference from the point to the second response. Apply the triangle inequality and reverse the second absolute difference. The result charges the predictor for both errors together, allowing it to favor one of the two inputs.
-/

theorem tPair {X Y : Type} (S : X → Y)
    (D : Y → ℝ) (F : X → ℝ)
    {x y : X} (h : S x = S y) :
    |F x - F y| ≤
      |F x - D (S x)| + |F y - D (S y)| := by
  rw [h, abs_sub_comm (F y)]
  exact abs_sub_le _ _ _

/-!
The rewrite replaces the first measurement by the second. A separate rewrite changes only the orientation of the second error. Lean then matches the intermediate point of the triangle inequality with the shared prediction.
-/

/-!
## 11.3 A necessary accuracy test

For a proposed uniform tolerance $`\epsilon` it is useful to run a falsification test before any training. One can search a simulator archive for large response differences on a single fiber.

**Theorem.** If every prediction error is at most $`\epsilon`, every such pair of responses has separation at most $`2\epsilon`.

**Proof.** Apply the two-input inequality to an arbitrary pair with equal readings. Bound the first term by the tolerance evaluated at the first input and the second by the same tolerance evaluated at the second input. Their sum is $`2\epsilon`. Only the uniform error hypothesis allowed us to use both inputs, even if one is exceedingly rare.
-/

theorem tTolerance {X Y : Type}
    (S : X → Y) (D : Y → ℝ) (F : X → ℝ)
    (e : ℝ) (ok : ∀ z, |F z - D (S z)| ≤ e)
    (x y : X) (h : S x = S y) :
    |F x - F y| ≤ 2*e := by
  have hp := tPair S D F h
  linarith [ok x, ok y]

/-!
The universal quantifier precedes the adversarial choice of inputs. Applying the bound at two points is legitimate even if the pair is selected after inspecting the trained decoder. Nothing here converts an average test score into a uniform guarantee.
-/

/-!
## 11.4 The midpoint rule on a fiber

**Theorem.** Suppose every value of the target on a measurement fiber lies in $`[a,b]`. Returning $`(a+b)/2` on that fiber gives error at most $`(b-a)/2` there.

**Proof.** Fix a value $`t` in the interval. Subtract the midpoint from the lower bound $`a\le t` and from the upper bound $`t\le b`. The resulting endpoints are negatives of each other, with positive endpoint equal to the half width. The absolute value formulation joins these inequalities. One need only enclose the range. Finding inputs attaining its extrema might be considerably harder than constructing a valid enclosure.
-/

theorem tMiddle (a b t : ℝ)
    (lo : a ≤ t) (hi : t ≤ b) :
    |t - (a+b)/2| ≤ (b-a)/2 := by
  apply abs_le.mpr
  constructor
  · linarith
  · linarith

/-!
The theorem quantifies over the scalar value on a fiber. The range assumptions are exactly the information required from the physical model. The two branches correspond to undershooting and overshooting the output.
-/

/-!
## 11.5 Recovering a quantity exactly

**Theorem.** Suppose a map $`R:Y\to X` selects a field consistent with each measurement in the range of $`S`, so $`S(R(Sx))=Sx`. If the response $`F` is constant on every fiber, $`F\circ R` is an exact decoder on the observed range.

**Proof.** Fix an input $`x` and compare it with its selected representative $`R(Sx)`. The consistency identity puts them in the same fiber. Apply constancy of the response to that pair. The output has been recovered without requiring the reconstructed field to equal the original field. The map need not satisfy any consistency constraint at measurements that cannot occur.
-/

theorem tRecover {X Y Z : Type}
    (S : X → Y) (R : Y → X) (F : X → Z)
    (pick : ∀ x, S (R (S x)) = S x)
    (fixed : ∀ x y, S x = S y → F x = F y)
    (x : X) : F (R (S x)) = F x := by
  exact fixed _ _ (pick x)

/-!
The selection map appears as data. No appeal to an algorithm for inverting a forward problem is hidden in this proof. The underscores are arguments inferred from the final equality and the consistency hypothesis.
-/

/-!
## 11.6 An invisible polynomial

Consider the measurement consisting of the two endpoint values of a field on the unit interval. Introduce a real amplitude $`a` and the field $`B_a(t)=4at(1-t)`. The query is at the midpoint.

**Theorem.** For every amplitude the measurement is the zero pair and the query returns exactly $`a`.

**Proof.** At zero the factor $`t` vanishes. At one the factor $`1-t` vanishes. At the midpoint both factors are $`1/2`, giving a product $`1/4` which cancels the prefactor four. This example places the missing information inside a family of smooth fields with a single scalar parameter.
-/

def tBump (a t : ℝ) : ℝ := 4*a*t*(1-t)

def tEnds (f : ℝ → ℝ) : ℝ × ℝ :=
  (f 0, f 1)

theorem tBlind (a : ℝ) :
    tEnds (tBump a) = (0,0) ∧
      tBump a (1/2) = a := by
  constructor
  · simp [tEnds, tBump]
  · unfold tBump
    ring

/-!
The field is defined on the whole real line, and only three evaluations are used. A conjunction keeps the observation record and the target value attached to the same input amplitude.
-/

/-!
## 11.7 Why a finite tolerance can fail

**Theorem.** For any decoder from endpoint values and any finite $`\epsilon\ge0`, some polynomial from the preceding family has midpoint error strictly greater than $`\epsilon`.

**Proof.** Read the prediction $`p` at the zero pair. Choose amplitude $`p+\epsilon+1`. The endpoints are zero and the true response is this amplitude. The signed difference from the prediction is $`\epsilon+1`, positive and strictly larger than $`\epsilon`. The absolute error therefore exceeds the target. The choice of input depends on the decoder, which is permitted in a worst-case assessment of a fixed prediction rule.
-/

theorem tUnbounded (D : ℝ × ℝ → ℝ)
    (e : ℝ) (he : 0 ≤ e) :
    ∃ a, e < |tBump a (1/2) -
      D (tEnds (tBump a))| := by
  let a := D (0,0) + e + 1
  refine ⟨a, ?_⟩
  rw [(tBlind a).1, (tBlind a).2]
  have ha : 0 ≤ a - D (0,0) := by
    dsimp [a]
    linarith
  rw [abs_of_nonneg ha]
  dsimp [a]
  linarith

/-!
The existential witness is supplied before proving the inequality. Both components of the preceding result use this same witness. The extra unit margin avoids any issue about whether equality counts as meeting the tolerance.
-/

/-!
## 11.8 A sensor with finite precision

If exact equality of readings is unrealistic, a decoder sensitivity bound provides a quantitative replacement. Work with a single real measurement and a decoder $`D` satisfying $`|D(x)-D(y)|\le L|x-y|` for all real $`x,y`.

**Theorem.** For responses $`u,v` and readings $`x,y`, the response distance is at most

$$`|u-D(x)|+L|x-y|+|v-D(y)|.`

**Proof.** First travel from $`u` to $`D(x)` and then toward $`v`. Bound the remaining distance by the route through $`D(y)`. Use the sensitivity inequality on the middle leg and symmetry on the last one. This version allows close recordings to be distinguished, subject to the stated cost of decoder amplification.
-/

theorem tNear (D : ℝ → ℝ) (L : ℝ)
    (h : ∀ x y, |D x - D y| ≤ L*|x-y|)
    (u v x y : ℝ) :
    |u-v| ≤ |u-D x| + L*|x-y| + |v-D y| := by
  have h₁ := abs_sub_le u (D x) v
  have h₂ := abs_sub_le (D x) (D y) v
  rw [abs_sub_comm (D y) v] at h₂
  linarith [h x y]

/-!
The Lipschitz condition is imposed on the decoder, with two real arguments. The proof never differentiates the representation. This is useful when the reconstruction includes a switch between two solvers.
-/

/-!
## 11.9 The best constant response

**Exercise.** The same sensor reading occurs for two responses $`a,b`. The application incurs squared error on both, with equal weight. Show by an exact regret formula that predicting the midpoint minimizes the total squared loss.

**Solution.** Write $`m=(a+b)/2`. Expand the squared errors of a proposed constant $`p` about $`m`. The cross terms cancel because the two errors at $`m` have opposite signs. The excess over the midpoint loss is $`2(p-m)^2`. Since this expression is nonnegative, moving the prediction away from the midpoint cannot improve the total. This problem uses a sum of costs in place of the uniform criterion of the previous sections.
-/

theorem tPairRegret (a b p : ℝ) :
    let m := (a+b)/2
    (p-a)^2+(p-b)^2 - ((m-a)^2+(m-b)^2)
       = 2*(p-m)^2 ∧
    (m-a)^2+(m-b)^2 ≤ (p-a)^2+(p-b)^2 := by
  dsimp
  constructor
  · ring
  · nlinarith [sq_nonneg (p-(a+b)/2)]

/-!
The formal statement keeps the exact gap and the minimization inequality together. A polynomial normalization establishes the first component. The second uses the sign of a specific square, making the global optimization argument explicit.
-/

/-!
# 12. Separating inputs from queries

A branch network reads a specimen and returns a short vector of coefficients. A trunk network reads a requested location and returns values of shared basis functions. Training both at once can hide a severe restriction on how responses vary across specimens. The next calculations concern what can be represented even if the two networks are allowed to be arbitrary functions.

Compare the decomposition of approximation errors studied by Lanthaler, Mishra and Karniadakis in [Error estimates for DeepOnets](https://arxiv.org/abs/2102.09618). We isolate a finite table of evaluations. This makes it possible to detect a bottleneck with no distribution over input functions and no compactness assumptions.
-/

/-!
## 12.1 The response table

**Theorem.** With $`r` channels, let $`B_{ik}` be coefficient $`k` for specimen $`i` and $`T_{jk}` feature $`k` at query $`j`. The matrix of all responses $`\sum_k B_{ik}T_{jk}` is $`BT^\top`.

**Proof.** Fix a specimen and a query. Matrix multiplication contracts a row of the left factor against a column of the right factor. Column $`j` of the transpose is the feature list of query $`j`. Therefore the entry is the stated channel sum. Since both indices were arbitrary the whole response table agrees. This orientation stores one row per query even when the input and query counts differ.
-/

def tTable {m n r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (T : Matrix (Fin n) (Fin r) ℝ) :=
  B * Tᵀ

theorem tContract {m n r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (T : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin m) (j : Fin n) :
    tTable B T i j = ∑ k, B i k * T j k := by
  exact Matrix.mul_apply

/-!
Two different dimensions distinguish specimen indices from query indices. Transposition is computational on entries, so the multiplication formula already has the desired type after unfolding definitions.
-/

/-!
## 12.2 One channel and four observations

Here a single channel means a pure product, without an additive output bias.

**Theorem.** Suppose the two branch readings are $`a,b` and the two trunk readings are $`u,v`. The determinant of the two-by-two response table is zero for any four real readings.

**Proof.** The product of the diagonal entries is $`(au)(bv)` and the product of the other two entries is $`(av)(bu)`. Both products contain each of the four scalars exactly once. Real multiplication is commutative, so their difference vanishes. No assumption that any particular entry can be divided out is needed. The test also applies when a trained feature vanishes on a probe.
-/

def tArea (p q r s : ℝ) : ℝ :=
  p*s-q*r

theorem tOneChannel (a b u v : ℝ) :
    tArea (a*u) (a*v) (b*u) (b*v) = 0 := by
  unfold tArea
  ring

/-!
We record the determinant as a polynomial in row order. This is convenient for perturbation estimates because each entry can be bounded separately. Polynomial normalization checks the cancellation without a nonsingularity condition.
-/

/-!
## 12.3 A quantitative separation

**Theorem.** A table with both diagonal entries strictly greater than $`1/2` and both off-diagonal magnitudes strictly below $`1/2` has positive determinant.

**Proof.** The diagonal product exceeds $`1/4` by multiplication of positive strict bounds. The absolute off-diagonal product is below $`1/4` by multiplication of the two magnitude bounds. The signed product is at most its magnitude. Subtracting gives strict positivity. The threshold was chosen to test approximation of the identity table in the maximum entry norm. The strict inequalities are important when a prediction sits exactly on the boundary.
-/

theorem tPositiveArea (p q r s : ℝ)
    (hp : 1/2 < p) (hs : 1/2 < s)
    (hq : |q| < 1/2) (hr : |r| < 1/2) :
    0 < tArea p q r s := by
  have a := mul_lt_mul_of_pos_right
    hp (show 0 < s by linarith)
  have b := mul_le_mul_of_nonneg_right
    hq.le (abs_nonneg r)
  rw [← abs_mul] at b
  unfold tArea
  linarith [le_abs_self (q*r)]

/-!
The off-diagonal estimate needs only one strict inequality after the other is relaxed. The proof records the nonnegative multiplier explicitly so that no monotonicity rule ever multiplies by a signed off-diagonal entry.
-/

/-!
## 12.4 A lower bound independent of training

**Theorem.** A single separated channel cannot approximate every entry of the identity table with absolute error strictly smaller than $`1/2`.

**Proof.** Suppose it did. Each diagonal entry lies within half a unit of one and is therefore strictly larger than one half. The off-diagonal entries have magnitudes below one half. The positive determinant test applies. But the single-channel identity makes this same determinant zero. The contradiction is independent of how the coefficients were computed, including how many hidden units were used inside either of the two networks.
-/

theorem tRankBarrier (a b u v : ℝ) :
    ¬ (|a*u-1| < 1/2 ∧ |a*v| < 1/2 ∧
       |b*u| < 1/2 ∧ |b*v-1| < 1/2) := by
  rintro ⟨p,q,r,s⟩
  have hp := (abs_lt.mp p).1
  have hs := (abs_lt.mp s).1
  have h := tPositiveArea (a*u) (a*v)
    (b*u) (b*v) (by linarith) (by linarith) q r
  rw [tOneChannel] at h
  exact lt_irrefl _ h

/-!
The negation covers the simultaneous requirements, so the location of the bad entry is allowed to depend on all four readings. This is a uniform approximation obstruction for a specified architecture.
-/

/-!
## 12.5 A table on the boundary

**Theorem.** A one-channel prediction with both branch values one and both trunk values $`1/2` attains absolute error exactly $`1/2` on every entry of the identity table.

**Proof.** Every coefficient-feature product has the same value, one half. At a zero target the error is one half, and at a unit target the signed difference is negative one half. Both absolute differences equal the threshold. Together with the impossibility of a strict improvement, this exhibits the boundary behavior without any assumption that an infimum over trained weights must be attained.
-/

theorem tBoundaryTable (i j : Fin 2) :
    |(1 : ℝ)*(1/2) -
      (if i = j then 1 else 0)| = 1/2 := by
  by_cases h : i = j
  · norm_num [h]
  · norm_num [h]

/-!
Index equality selects the desired entry of the target matrix. The proof splits only on that equality. Each branch reduces by rational arithmetic with the absolute value evaluated at a known sign.
-/

/-!
## 12.6 The response of a weighted detector

Suppose a detector returns the weighted sum of its readings across queries. Use a column $`w` of query weights and view the result as a vector over specimens.

**Theorem.** Applying the response table to $`w` gives the same vector as evaluating $`T^\top w` first and then multiplying by $`B`.

**Proof.** Expand the two matrix-vector products. The inner sum forms the contribution of each query to one latent coordinate. Distributing the outer coefficient and interchanging the finite query and latent sums contracts the original channel products first. This is associativity of the rectangular matrix action.
-/

theorem tDetector {m n r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (T : Matrix (Fin n) (Fin r) ℝ)
    (w : Fin n → ℝ) :
    tTable B T *ᵥ w = B *ᵥ (Tᵀ *ᵥ w) := by
  exact (Matrix.mulVec_mulVec w B Tᵀ).symm

/-!
The library theorem is stated in the direction from nested actions to a product. Symmetry recovers the evaluation order of interest. The dimensions determine that the intermediate column has exactly the latent width.
-/

/-!
## 12.7 Hidden basis changes

**Theorem.** Let $`P,Q` be square channel maps satisfying $`PQ=I`. Replacing the branch table by $`BP` and the trunk table by $`TQ^\top` preserves the predicted table.

**Proof.** Transposing the modified trunk yields $`QT^\top`. In the new product, associate the factors so $`P` and $`Q` become adjacent. Their product acts as the identity, leaving the original $`BT^\top`. This explains why comparing individual trained channels between two fits can be misleading without a convention for the latent basis. Only one orientation of the inverse identity enters the argument.
-/

theorem tGauge {m n r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (T : Matrix (Fin n) (Fin r) ℝ)
    (P Q : Matrix (Fin r) (Fin r) ℝ)
    (h : P * Q = 1) :
    tTable (B * P) (T * Qᵀ) = tTable B T := by
  unfold tTable
  rw [transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc B P Q,
      h, Matrix.mul_one]

/-!
Order matters here. The transposition law reverses the product, and associativity exposes the stated right inverse. No commutation rule is available for the channel matrices.
-/

/-!
## 12.8 Exact representation by storing probes

**Theorem.** For any $`m` by $`n` real response table $`A`, width $`n` suffices to represent it exactly on the specified inputs and probes if the two tables can be chosen freely.

**Proof.** Give each probe its own channel. Choose the trunk table to be the $`n` by $`n` identity and take the branch table equal to $`A`. The transpose of the identity is again the identity, so the channel contraction returns $`A`. This construction concerns only a finite experiment. It says nothing about predicting a new field or providing a continuous interpolation between the probes.
-/

theorem tStore {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      tTable B T = A := by
  refine ⟨A, 1, ?_⟩
  simp [tTable]

/-!
The existential witnesses are actual matrices, so the claim is representability with a given width. No auxiliary hypothesis asserts the outcome of fitting either network to its prescribed table.
-/

/-!
## 12.9 A detector no branch can help

**Exercise.** Suppose $`T^\top w=0`. Prove that a detector with weights $`w` must report zero on every specimen, regardless of the branch coefficients. State the conclusion as an equality of vectors.

**Solution.** Apply the detector factorization. The latent input to the branch matrix is the zero vector by assumption. Every component of the final vector is a sum of coefficients multiplied by zero, hence zero. This proof distinguishes two kinds of missing information. Chapter 11 studied indistinguishable inputs. Here the trunk suppresses an output measurement even if the branch has perfect knowledge of every input.
-/

theorem tSilent {m n r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (T : Matrix (Fin n) (Fin r) ℝ)
    (w : Fin n → ℝ) (h : Tᵀ *ᵥ w = 0) :
    tTable B T *ᵥ w = 0 := by
  rw [tDetector, h]
  simp

/-!
The right side is the zero function on specimen indices. Lean infers a different zero function in the hypothesis from the latent dimension. Explicit dimensions prevent conflating these two vectors.
-/

/-!
# 13. When quadrature is part of the network

An integral layer receives a sampled function. Its implementation may look indistinguishable from a matrix multiply until the grid changes. A measurement attached to a large cell should generally have a different weight from one attached to a small cell. A learned kernel and a quadrature rule play different roles in that decision.

Kovachki and colleagues discuss discretization of learned maps in [Neural Operator](https://arxiv.org/abs/2108.08481). Here we freeze a single output location and combine kernel and quadrature into one row. The emphasis is on tests that an implementation can perform exactly at the level of its mathematical weights. None of these finite tests alone certifies a continuum limit.
-/

/-!
## 13.1 Mass of a constant

Write $`Q_w(f)=\sum_i w_i f_i` on a finite grid. The vector $`w` may already include the factors of a learned kernel at the requested output point.

**Theorem.** A constant input $`v` produces $`(\sum_i w_i)v`.

**Proof.** In each term the right factor is the same number $`v`. Pull it to the right of the sum using distributivity. The formula includes a row of zero mass, so it can be used to inspect a derivative-like layer as well as a smoothing layer. There is no normalization step in this calculation. The row actually used at evaluation time is what matters.
-/

def tQ {n : ℕ} (w f : Fin n → ℝ) :=
  ∑ i, w i * f i

theorem tMass {n : ℕ} (w : Fin n → ℝ)
    (v : ℝ) :
    tQ w (fun _ => v) = (∑ i, w i)*v := by
  unfold tQ
  rw [Finset.sum_mul]

/-!
The input is the constant function on the finite type of nodes. The library equality expands the right side so it matches the definition exactly. Neither a grid ordering nor a volume convention is implicit.
-/

/-!
## 13.2 Calibrating the row

**Theorem.** A row integrates every constant to that same constant if and only if its mass is one.

**Proof.** Necessity follows by applying the promised reproduction to the constant one. By the mass formula the result is the row mass itself. Conversely take any constant. The same formula multiplies it by one, giving it back. The condition is an equality on the weights and does not require them to be nonnegative. We will need a separate condition for range preservation.
-/

theorem tCalibrate {n : ℕ} (w : Fin n → ℝ) :
    (∀ v : ℝ, tQ w (fun _ => v) = v) ↔
      ∑ i, w i = 1 := by
  constructor
  · intro h
    simpa [tMass] using h 1
  · intro h v
    rw [tMass, h, one_mul]

/-!
The first implication chooses a probe rather than introducing an arbitrary one. In the reverse implication the universal quantifier requires success for a fresh scalar. This asymmetry underlies many tests of exact reproduction.
-/

/-!
## 13.3 Coordinate reproduction

**Theorem.** Suppose a calibrated row has coordinate moment $`\sum_i w_i x_i=z`. Then it evaluates any affine field $`ax+b` exactly at $`z`.

**Proof.** Distribute each product into a term proportional to $`x_i` and a constant term. Sum them separately. Move $`a` in front of the coordinate sum and $`b` behind the mass sum. Inserting the two moment equations gives $`az+b`. This criterion is useful when the requested point lies between grid nodes and the row functions as an interpolation layer.
-/

theorem tAffine {n : ℕ} (w x : Fin n → ℝ)
    (z a b : ℝ) (m : ∑ i, w i = 1)
    (h : tQ w x = z) :
    tQ w (fun i => a*x i+b) = a*z+b := by
  rw [← h]
  unfold tQ
  simp only [mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, m, one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The two scalar constraints have different jobs. Rewriting the coordinate moment backwards restores the common finite sum, allowing the remaining algebra to be checked separately for each grid index.
-/

/-!
## 13.4 An order-preserving layer

**Theorem.** For nonnegative weights and input fields ordered at every node, $`f_i\le g_i`, we have $`Q_w(f)\le Q_w(g)`.

**Proof.** Fix one node. Multiplying its input inequality by the associated nonnegative weight preserves the order. Adding all resulting inequalities proves the assertion. The calculation is local to a single output row. It does not assume that different outputs use the same weights. It does require the compared inputs to be tested by the same row, an issue for data-dependent kernels.
-/

theorem tOrder {n : ℕ} (w f g : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) :
    tQ w f ≤ tQ w g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-!
The weights are supplied once for both sides. This is the place to look before applying the result to an adaptive layer that recomputes a kernel after perturbing its input.
-/

/-!
## 13.5 Preserving an interval

**Theorem.** A nonnegative row of mass one sends a field with all values in $`[a,b]` to a value in $`[a,b]`.

**Proof.** Use the constant field $`a` as the smaller input in the order comparison and $`b` as the larger one in a second comparison. The actual input lies between them pointwise. The calibration criterion replaces the two constant responses by their original levels. The middle response is therefore bracketed as required. This is a useful check for a layer acting on volume fractions.
-/

theorem tRange {n : ℕ} (w f : Fin n → ℝ)
    (a b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : ∑ i, w i = 1)
    (hf : ∀ i, a ≤ f i ∧ f i ≤ b) :
    a ≤ tQ w f ∧ tQ w f ≤ b := by
  have c := (tCalibrate w).mpr m
  constructor
  · have h := tOrder w (fun _ => a) f hw
      (fun i => (hf i).1)
    rwa [c a] at h
  · have h := tOrder w f (fun _ => b) hw
      (fun i => (hf i).2)
    rwa [c b] at h

/-!
Each projection from the paired hypotheses is used at every node. Naming the calibration function once allows both endpoint rewrites to refer to exactly the same row mass.
-/

/-!
## 13.6 Signed weights and perturbation gain

**Theorem.** For any signed row and pointwise error at most $`\delta`, the response error is bounded by $`\delta\sum_i |w_i|`.

**Proof.** Bring the difference of outputs inside the sum. Its summands are $`w_i(f_i-g_i)`. Apply the triangle inequality and take the absolute value of each product. The pointwise error bound can be multiplied by the now nonnegative coefficient $`|w_i|`. Finally collect the common tolerance. The resulting diagnostic uses absolute mass and can detect amplification hidden by cancellation in the signed mass.
-/

theorem tGain {n : ℕ} (w f g : Fin n → ℝ)
    (d : ℝ) (h : ∀ i, |f i-g i| ≤ d) :
    |tQ w f - tQ w g| ≤ (∑ i, |w i|)*d := by
  unfold tQ
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (h i) (abs_nonneg _)

/-!
The absolute sum estimate is a Mathlib inequality. The remaining steps expose its summands and apply the prescribed data bound. There is no estimate on a norm of an unspecified interpolation algorithm.
-/

/-!
## 13.7 Refining a quadrature cell

**Theorem.** Split each weight $`w_i` into two child weights $`a_i,b_i` with $`a_i+b_i=w_i`. If both children inherit the same parent value, the sum of the two child-row responses equals the parent response.

**Proof.** Pair child contributions with the same parent index. Distributivity changes $`a_i f_i+b_i f_i` to $`(a_i+b_i)f_i`. The hypothesis turns this into $`w_i f_i`. Summing gives the original response. This is a consistency requirement for replication of cell data, distinct from consistency under resampling a varying field.
-/

theorem tSplit {n : ℕ}
    (a b w f : Fin n → ℝ)
    (h : ∀ i, a i+b i = w i) :
    tQ a f + tQ b f = tQ w f := by
  unfold tQ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, h]

/-!
The representation uses two arrays on the old index set. Their pointwise correspondence encodes which children have the same parent. Working with this pairing avoids arbitrary ordering conventions on the refined mesh.
-/

/-!
## 13.8 A bound for a learned kernel

**Theorem.** Let two effective rows $`w,v` differ on the same grid. Then

$$`|Q_w(f)-Q_v(f)|^2\le \left(\sum_i(w_i-v_i)^2\right)\sum_i f_i^2.`

**Proof.** Combine the two sums and factor out the common field value in each term. The result is the inner product of the row error with the field. Apply finite Cauchy–Schwarz and use the invariance of squaring under the absolute value. This test measures sensitivity to changing the row while keeping the input fixed, complementing the earlier input perturbation estimate.
-/

theorem tKernelError {n : ℕ}
    (w v f : Fin n → ℝ) :
    |tQ w f - tQ v f|^2 ≤
      (∑ i, (w i-v i)^2) * ∑ i, (f i)^2 := by
  unfold tQ
  rw [sq_abs, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun i => w i-v i) f

/-!
Keeping the squared inequality avoids square-root conventions for a grid with no active probes. The last line applies the finite form of Cauchy–Schwarz to two concrete functions on the same finite type.
-/

/-!
## 13.9 A calibrated extrapolator

**Exercise.** Find a two-node row that preserves constants but sends an input taking only values zero and one outside their range. Verify the input bounds as well as the response.

**Solution.** Choose weights $`-1,2` and input values $`0,1` in that order. The weights sum to one. Both entries of the input are in the required interval and the returned value is two. This supplies a calibrated counterexample to the interval claim with nonnegativity removed. It is also a useful unit test for a mesh-transfer implementation that permits extrapolation weights.
-/

theorem tOvershoot :
    ∃ w f : Fin 2 → ℝ,
      (∑ i, w i) = 1 ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ tQ w f = 2 := by
  refine ⟨![-1,2], ![0,1], ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · norm_num [tQ, Fin.sum_univ_two]

/-!
The vector literals supply witnesses. Enumerating the two possible input indices establishes the quantified constraint. Exact rational normalization then evaluates the row without a floating-point tolerance.
-/

/-!
# 14. Latent spaces with a physical metric

In a reduced simulation one can train a predictor for the coordinates of a field in a small space. Before blaming the predictor for a poor reconstruction, determine how much error even the best coordinates must leave. The answer depends on the measuring instrument. A Euclidean loss on coefficients need not match the error measured on the reconstructed field.

The operator inference literature asks which structures should survive learning in reduced coordinates. See [Physics-informed regularization and structure preservation](https://arxiv.org/abs/2107.02597). Here we derive exact certificates for a finite grid with a Euclidean metric. The orthogonality and normalization requirements are exposed separately so that the role of the basis is visible.
-/

/-!
## 14.1 Expanding a grid error

Denote the squared length of a sampled field by $`E(x)=\sum_i x_i^2` and the inner product by $`\langle x,y\rangle=\sum_i x_i y_i`.

**Theorem.** For two fields on the same grid,

$$`E(x-y)=E(x)+E(y)-2\langle x,y\rangle.`

**Proof.** In every coordinate expand $`(x_i-y_i)^2` into the two squares and their signed cross term. Add these identities over the grid, collecting the three sums. The factor two is common to all cross terms and can be moved outside the sum. All operations use the given grid without an additional sample-count divisor.
-/

def tEnergy {n : ℕ} (x : Fin n → ℝ) :=
  ∑ i, (x i)^2

theorem tEnergySub {n : ℕ} (x y : Fin n → ℝ) :
    tEnergy (x-y) =
      tEnergy x + tEnergy y - 2*tQ x y := by
  unfold tEnergy tQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

/-!
Chapter 13’s weighted response is exactly the inner product when its first argument is another field. The explicit pointwise subtraction rule passes from vector subtraction to scalar subtraction inside the summand.
-/

/-!
## 14.2 Orthogonal error components

**Theorem.** Let $`r` be the discarded component and $`d` a proposed displacement within the retained space. If their inner product is zero, measuring $`r-d` costs exactly $`E(r)+E(d)`.

**Proof.** Apply the expansion to this pair. Orthogonality removes the entire cross term. What remains is the energy of the discarded field and the energy of the displacement, both measured using the same coordinates. This conditional identity is especially useful when the learned displacement varies with the sample. No probabilistic independence condition is involved.
-/

theorem tPythagoras {n : ℕ} (r d : Fin n → ℝ)
    (h : tQ r d = 0) :
    tEnergy (r-d) = tEnergy r + tEnergy d := by
  rw [tEnergySub, h, mul_zero, sub_zero]

/-!
The hypothesis is the orthogonality certificate at this particular input. Rewriting it after the general expansion is enough. Later steps construct a certificate directly from the residual equations of a least-squares fit.
-/

/-!
## 14.3 A certificate of optimal reconstruction

**Theorem.** Suppose $`p` is the reconstruction of a field $`x` and $`y` is an alternative with $`\langle x-p,y-p\rangle=0`. Then $`E(x-p)\le E(x-y)`.

**Proof.** Write the alternative residual as the original residual minus the displacement $`y-p`. Orthogonality expresses its energy as the sum of the old energy and the energy of the displacement. The latter is nonnegative by adding its squared entries. The inequality is certified for each alternative satisfying the condition. The test does not require inverting a possibly ill-conditioned basis matrix.
-/

theorem tBest {n : ℕ} (x p y : Fin n → ℝ)
    (h : tQ (x-p) (y-p) = 0) :
    tEnergy (x-p) ≤ tEnergy (x-y) := by
  have he : (x-p)-(y-p) = x-y := by
    funext i
    simp only [Pi.sub_apply]
    ring
  have hs := tPythagoras _ _ h
  rw [he] at hs
  rw [hs]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => sq_nonneg _))

/-!
The first equality is an equality of functions checked at each grid point. The final order lemma requires only a nonnegative increment. Its proof unfolds the squared length through inference of the target.
-/

/-!
## 14.4 What orthonormal columns buy

Use a synthesis matrix $`U` with $`n` rows and $`r` columns. Let $`U^\top U=I_r`.

**Theorem.** Synthesizing a vector of coefficients and immediately analyzing the field by $`U^\top` returns exactly those coefficients.

**Proof.** Apply associativity of the matrix action to the two consecutive products. The resulting product matrix is the Gram matrix of the columns, which equals the identity by the assumed orthonormality. Its action on the coefficient vector returns that vector. The reverse order would describe a map on the grid rather than on the coefficient space.
-/

theorem tAnalyze {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (h : Uᵀ * U = 1) (c : Fin r → ℝ) :
    Uᵀ *ᵥ (U *ᵥ c) = c := by
  rw [mulVec_mulVec, h, one_mulVec]

/-!
The shape of the identity follows from the order of matrix multiplication. In particular the theorem accepts a rectangular synthesis matrix, with no assumption about a right inverse on the full grid.
-/

/-!
## 14.5 Projecting twice

**Theorem.** Under the same column condition the grid matrix $`P=UU^\top` satisfies $`P^2=P`.

**Proof.** In $`UU^\top UU^\top` associate the middle pair first. Replace $`U^\top U` by the identity on coefficients and remove that identity. The remaining outer factors give $`P`. Reapplying the same reconstruction matrix therefore has no further effect. The order of the factors is essential when importing a projector from a numerical code that stores the basis in rows.
-/

theorem tProject {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (h : Uᵀ * U = 1) :
    (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  rw [← Matrix.mul_assoc,
      Matrix.mul_assoc U Uᵀ U, h, Matrix.mul_one]

/-!
The proof involves two applications of associativity in opposite directions. The second specifies the three matrices to avoid rewriting the outer product before the Gram matrix becomes visible.
-/

/-!
## 14.6 Moving a basis across a pairing

**Theorem.** For a grid residual $`e` and coefficients $`d`,

$$`\langle e,Ud\rangle=\langle U^\top e,d\rangle.`

**Proof.** Expand the inner product on the grid and then the reconstruction in each coordinate. Distribute the factor $`e_i` through the sum over latent indices. Exchange the two sums. For each latent index $`j` the coefficient of $`d_j` is now $`\sum_i U_{ij}e_i`. This is precisely the analyzed residual at $`j`. This identity also applies to a redundant collection of columns.
-/

theorem tMove {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (e : Fin n → ℝ) (d : Fin r → ℝ) :
    tQ e (U *ᵥ d) = tQ (Uᵀ *ᵥ e) d := by
  simp only [tQ, mulVec, dotProduct,
    transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The double sum has different index types for sensors and coefficients. After interchanging the sums, each inner summand is checked by commutativity and associativity of real multiplication.
-/

/-!
## 14.7 The normal equation suffices

**Theorem.** If $`U^\top e=0`, then $`\langle e,Ud\rangle=0` for every coefficient correction $`d`.

**Proof.** Transfer the synthesis matrix to the residual in the pairing. By the hypothesis the resulting first vector consists entirely of zeros. Its dot product with the proposed coefficient correction vanishes term by term. This supplies the orthogonality test for any displacement presented as $`Ud`, using a system with one equation per latent coordinate. Uniqueness of the coefficients does not enter the proof.
-/

theorem tNormal {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (e : Fin n → ℝ) (h : Uᵀ *ᵥ e = 0)
    (d : Fin r → ℝ) : tQ e (U *ᵥ d) = 0 := by
  rw [tMove, h]
  simp [tQ]

/-!
The zero in the hypothesis lives in the coefficient space. The zero in the conclusion is real. Simplifying the weighted response bridges the two without constructing an inverse.
-/

/-!
## 14.8 A coefficient error with the correct units

**Theorem.** If $`U^\top U=I`, then $`E(Ud)=E(d)` for every coefficient discrepancy $`d`.

**Proof.** The grid energy is the inner product of the synthesized vector with itself. Move the synthesis matrix from the second argument across the pairing. The first argument is then the analysis of a synthesis, which returns the original $`d`. The remaining inner product is the coefficient energy. Here orthonormality is the explicit bridge from a training loss in latent coordinates to a physical error on the grid.
-/

theorem tIsometry {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (h : Uᵀ * U = 1) (d : Fin r → ℝ) :
    tEnergy (U *ᵥ d) = tEnergy d := by
  have hp := tMove U (U *ᵥ d) d
  rw [tAnalyze U h] at hp
  simpa only [tQ, tEnergy, pow_two] using hp

/-!
The pairing equality is specialized with the synthesized discrepancy as its first argument. Unfolding the sum of squares at the very end keeps the matrix argument independent of scalar expansion.
-/

/-!
## 14.9 A complete loss decomposition

**Exercise.** An orthonormal decoder receives a coefficient perturbation $`d`. The old residual is $`e` and satisfies $`U^\top e=0`. Find the new squared reconstruction error exactly in terms of the old residual and the coefficient error.

**Solution.** The change of reconstruction is $`Ud`. Its inner product with the old residual vanishes by the normal equation. The new residual $`e-Ud` therefore has energy $`E(e)+E(Ud)`. Use the isometry of synthesis to replace the second term by $`E(d)`. This is a pointwise decomposition and therefore requires no independence between the perturbation and the original field.
-/

theorem tSplitLoss {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (h : Uᵀ * U = 1)
    (e : Fin n → ℝ) (he : Uᵀ *ᵥ e = 0)
    (d : Fin r → ℝ) :
    tEnergy (e - U *ᵥ d) =
      tEnergy e + tEnergy d := by
  rw [tPythagoras _ _ (tNormal U e he d),
      tIsometry U h]

/-!
The proof deliberately reuses three results. To change the metric in the training problem, the pairing lemma, normal equation and isometry are the interfaces to revisit.
-/

/-!
# 15. Spectral filters and unresolved modes

In [Fourier Neural Operator](https://arxiv.org/abs/2010.08895), Li and collaborators parameterize an operator through its action in frequency space. What can go wrong if a mode is discarded before a nonlinear interaction? We work with real modal coordinates in a chosen orthonormal frame. Paired real channels could encode sine and cosine coefficients. The proofs concern diagonal gains and their interaction with projections, without an assumption that every learned layer has this form.

The key diagnostics will be the largest allowed gain, the distribution of energy over discarded coordinates and a pair of fields that share the same retained coordinates. These tests can be applied to a single trained spectral block before coupling it to a time integrator.
-/

/-!
## 15.1 A finite multiplier

Let $`M_a` multiply modal coefficient $`x_i` by gain $`a_i`. The gain might be a fitted transfer factor at a fixed time lag.

**Theorem.** Applying $`M_b` and then $`M_a` gives the multiplier with entries $`a_i b_i`.

**Proof.** Compare the two proposed outputs in any coordinate. The first evaluates to $`a_i(b_i x_i)`. Associativity groups the first two factors, leaving $`(a_i b_i)x_i`. No coefficient of a different mode entered either evaluation. This calculation describes stacking linear spectral updates with a common basis before introducing activation functions.
-/

def tFilter {n : ℕ} (a x : Fin n → ℝ) :=
  fun i => a i * x i

theorem tStack {n : ℕ} (a b x : Fin n → ℝ) :
    tFilter a (tFilter b x) =
      tFilter (tFilter a b) x := by
  funext i
  exact (mul_assoc _ _ _).symm

/-!
The same function implements applying a filter and combining its gains with another vector of gains. Function extensionality permits a proof in one coordinate with an arbitrary index.
-/

/-!
## 15.2 The energy budget

**Theorem.** If every squared gain is at most $`A`, the output has energy at most $`A E(x)`.

**Proof.** Each squared output equals $`a_i^2 x_i^2`. The input square is nonnegative, so substituting the bound for $`a_i^2` preserves the order. Sum over all modes and extract $`A`. This estimate measures the action of a given filter on every possible input. It does not infer a gain bound from the energies of a few observed outputs.
-/

theorem tFilterBound {n : ℕ} (a x : Fin n → ℝ)
    (A : ℝ) (h : ∀ i, (a i)^2 ≤ A) :
    tEnergy (tFilter a x) ≤ A*tEnergy x := by
  unfold tEnergy tFilter
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (h i) (sq_nonneg _)

/-!
The statement uses a bound on squared gains. There is no assumption that the multiplier itself is positive. The proof pays for a sign reversal only through the squared amplitude.
-/

/-!
## 15.3 Testing an individual mode

**Theorem.** For each valid coordinate $`j`, the vector equal to one there and zero elsewhere has input energy one and filtered energy $`a_j^2`.

**Proof.** In the input energy every term except the $`j`th is a zero square. That term is one. Multiplication leaves all the zero coordinates at zero, and the remaining value becomes $`a_j`. Its square gives the whole output energy. The test isolates a single coefficient even if all the other gains are larger in magnitude.
-/

def tMode {n : ℕ} (j : Fin n) (i : Fin n) : ℝ :=
  if j = i then 1 else 0

theorem tModeEnergy {n : ℕ} (a : Fin n → ℝ)
    (j : Fin n) :
    tEnergy (tMode j) = 1 ∧
    tEnergy (tFilter a (tMode j)) = (a j)^2 := by
  simp [tEnergy, tMode, tFilter, mul_ite, ite_pow]

/-!
The equality test on indices selects an element of a finite type. The given index is also a witness that the grid is inhabited. The simplifier eliminates terms that carry a zero selector.
-/

/-!
## 15.4 A necessary and sufficient gain condition

**Theorem.** The inequality $`E(M_a x)\le A E(x)` holds for all coefficient vectors if and only if $`a_j^2\le A` at every mode.

**Proof.** In the necessary direction apply the uniform estimate to the single-mode vector at $`j`. Substitute its input and output energies. The resulting bound is exactly the condition at that index. In the other direction use the energy budget for arbitrary $`x`. The universal input quantifier is essential to the test. A distribution confined to a smaller modal subspace would not permit this argument.
-/

theorem tGainIff {n : ℕ} (a : Fin n → ℝ)
    (A : ℝ) :
    (∀ x, tEnergy (tFilter a x) ≤ A*tEnergy x)
    ↔ ∀ j, (a j)^2 ≤ A := by
  constructor
  · intro h j
    have p := h (tMode j)
    rw [(tModeEnergy a j).1, (tModeEnergy a j).2,
        mul_one] at p
    exact p
  · intro h x
    exact tFilterBound a x A h

/-!
Both directions use the earlier lemmas without introducing a maximizer. A pointwise condition remains meaningful even for a zero-dimensional vector space, where indexing a largest gain would need special treatment.
-/

/-!
## 15.5 Measuring the discarded tail

Let $`P(i)` indicate retained modes. The truncation $`C_P` keeps $`x_i` on these modes and inserts zero elsewhere.

**Theorem.** The squared error $`E(x-C_P x)` equals the sum of input squares with the retained terms replaced by zero.

**Proof.** At a retained index the original value is subtracted from itself. At a discarded index only zero is subtracted, leaving the entire amplitude. The resulting equality holds term by term after squaring, hence in the finite sum. This expression allows a different mask on each experiment, provided the reported mask is the one actually used.
-/

def tCut {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (x : Fin n → ℝ) :=
  fun i => if P i then x i else 0

theorem tTail {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (x : Fin n → ℝ) :
    tEnergy (x - tCut P x) =
      ∑ i, if P i then 0 else (x i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [tCut, h]

/-!
Decidability is required to evaluate the conditional at a grid index. The case split concerns membership, so no order or contiguity is required of the retained frequencies.
-/

/-!
## 15.6 Paying for a rough tail

**Theorem.** Let all roughness weights $`w_i` be nonnegative, with $`w_i\ge R` on discarded modes. Then

$$`R E(x-C_Px)\le\sum_i w_i x_i^2.`

**Proof.** Use the tail identity to express the left side as a sum. Each retained term is zero and the corresponding roughness term is nonnegative. For every discarded term multiply $`R\le w_i` by the input square. Adding the comparisons gives the result. Writing the inequality this way keeps the dependence on a possible spectral threshold visible without dividing by it.
-/

theorem tRough {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (x w : Fin n → ℝ)
    (R : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, ¬ P i → R ≤ w i) :
    R*tEnergy (x-tCut P x) ≤
      ∑ i, w i*(x i)^2 := by
  rw [tTail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : P i
  · rw [ite_eq_left hi, mul_zero]
    exact mul_nonneg (hw i) (sq_nonneg _)
  · rw [ite_eq_right hi]
    exact mul_le_mul_of_nonneg_right
      (h i hi) (sq_nonneg _)

/-!
The lower bound on the roughness weight receives a proof of nonmembership in the mask. The retained branch uses only nonnegativity. This distinction allows a constant mode to have weight zero.
-/

/-!
## 15.7 When filtering commutes with truncation

**Theorem.** For a fixed diagonal filter and mask, cutting before applying the filter gives exactly the same output as cutting afterward.

**Proof.** On retained coordinates the two orders both return $`a_i x_i`. On discarded coordinates the filter applied to a zero amplitude returns zero, and cutting last also returns zero. Equality on every coordinate proves equality of vectors. Commutation here depends on acting separately on the same coordinates used to define the mask. An operation defined pointwise on the physical grid deserves its own test.
-/

theorem tCommute {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (a x : Fin n → ℝ) :
    tFilter a (tCut P x) =
      tCut P (tFilter a x) := by
  funext i
  by_cases h : P i <;> simp [tCut, tFilter, h]

/-!
Both sides use one predicate and one fixed vector of gains. Neither depends on an intermediate output. A gain selected from the truncated signal would require two different coefficient vectors in the statement.
-/

/-!
## 15.8 Nonlinearity returns unresolved energy

On two sites write the field as $`(m+d,m-d)`. Take the arithmetic mean after squaring on the physical grid.

**Theorem.** The excess of this output over squaring the retained mean $`m` equals $`d^2`.

**Proof.** Expand both squares. The terms linear in the contrast $`d` are opposite, so averaging cancels them. Each square contributes the same $`m^2` and $`d^2`. Subtract the retained-only prediction $`m^2` to obtain the stated remainder. In a closure model the discarded channel has influenced the retained quantity through an interaction with itself.
-/

def tMeanSquare (m d : ℝ) : ℝ :=
  ((m+d)^2+(m-d)^2)/2

theorem tReturn (m d : ℝ) :
    tMeanSquare m d - m^2 = d^2 := by
  unfold tMeanSquare
  ring

/-!
An exact polynomial identity keeps the effect visible without a small-contrast assumption. The mean uses physical sites, while $`m,d` are coordinates of their symmetric and antisymmetric components.
-/

/-!
## 15.9 The unresolved-mode obstruction

**Exercise.** A predictor receives only the mean $`m` and must predict the mean square. Compare the two fields at this same mean with contrasts zero and $`d`. Lower-bound the sum of absolute errors for any predictor.

**Solution.** The response for zero contrast is $`m^2`. The other response is $`m^2+d^2`. Their separation is $`d^2` since the square is nonnegative. Every predictor of the mean alone returns the same value at both inputs. The triangle inequality through this common output forces the sum of errors to be at least $`d^2`.
-/

theorem tMissing (D : ℝ → ℝ) (m d : ℝ) :
    d^2 ≤ |tMeanSquare m d - D m| +
      |tMeanSquare m 0 - D m| := by
  have h := abs_sub_le (tMeanSquare m d)
    (D m) (tMeanSquare m 0)
  have hz : tMeanSquare m 0 = m^2 := by
    unfold tMeanSquare
    ring
  rw [abs_sub_comm (D m) (tMeanSquare m 0),
      hz, tReturn, abs_of_nonneg (sq_nonneg d)] at h
  rw [hz]
  exact h

/-!
The predictor is quantified as an arbitrary function. The obstruction comes from what it can observe, rather than a restriction on depth, width or the optimization procedure used to choose its parameters.
-/

/-!
# 16. Learning a geometric time step

Training on positions and momenta raises a design question. Should a model learn every entry of the time-step matrix, or should it learn the coefficients of a few simple maps whose composition has the desired geometry? The architecture of [SympNets](https://arxiv.org/abs/2001.03750) motivates studying elementary shears. We analyze one canonical pair with real variables $`q,p`. A kick changes momentum and a drift changes position.

We deliberately distinguish area from energy. Both are often described informally as structure. One concerns pairs of input vectors, the other a quadratic expression on a single state. A solver intended for long rollouts deserves separate tests for the two properties.
-/

/-!
## 16.1 A learned kick

For pairs $`x,y` use the oriented area $`A(x,y)=x_q y_p-x_p y_q`. A linear kick of strength $`a` sends $`(q,p)` to $`(q,p-aq)`.

**Theorem.** Applying the same kick to both input vectors preserves their oriented area.

**Proof.** Substitute the new momenta into the two terms of the area. The first term loses $`a x_q y_q`, and the term being subtracted loses exactly the same product. Their changes cancel. The scalar may have either sign. A state-dependent choice of two unrelated coefficients would require a different calculation.
-/

def tKick (a : ℝ) (x : ℝ × ℝ) :=
  (x.1, x.2-a*x.1)

def tForm (x y : ℝ × ℝ) : ℝ :=
  x.1*y.2-x.2*y.1

theorem tKickArea (a : ℝ) (x y : ℝ × ℝ) :
    tForm (tKick a x) (tKick a y) =
      tForm x y := by
  simp only [tForm, tKick]
  ring

/-!
The determinant of a pair of vectors is evaluated directly. The parameter occurs once in the hypotheses and is used twice in the expression. That sharing encodes a linear, fixed update.
-/

/-!
## 16.2 A learned drift

Define $`D_b(q,p)=(q+bp,p)`, an update that leaves momentum fixed. The drift coefficient may differ from the kick coefficient.

**Theorem.** The drift preserves the same oriented area.

**Proof.** The added part of the first product in the area is $`b x_p y_p`. The change of the second product is $`b y_p x_p`, identical by commutativity. Hence the original difference remains. The two classes of shears affect complementary coordinates, which makes them useful as primitives for composing a physical update.
-/

def tDrift (b : ℝ) (x : ℝ × ℝ) :=
  (x.1+b*x.2, x.2)

theorem tDriftArea (b : ℝ) (x y : ℝ × ℝ) :
    tForm (tDrift b x) (tDrift b y) =
      tForm x y := by
  simp only [tForm, tDrift]
  ring

/-!
The argument compares the two full products. It does not divide by either momentum. The case of a stationary position or a linearly dependent pair is covered by the same polynomial equality.
-/

/-!
## 16.3 Composition with two learned coefficients

**Theorem.** A step $`S_{a,b}=D_b\circ K_a` consisting of a kick followed by a drift preserves area for all $`a,b`.

**Proof.** Evaluate area after the final drift. Its invariance reduces the expression to the area of the two kicked vectors. Now use kick invariance to return to the original pair. In the drift, momentum must be read from the kicked state. Substituting the original momentum would describe another algorithm entirely.

This order of evaluation is part of the architecture. The proof reflects the evaluation order in reverse, starting with the last transformation applied.
-/

def tStep (a b : ℝ) (x : ℝ × ℝ) :=
  tDrift b (tKick a x)

theorem tStepArea (a b : ℝ) (x y : ℝ × ℝ) :
    tForm (tStep a b x) (tStep a b y) =
      tForm x y := by
  unfold tStep
  rw [tDriftArea, tKickArea]

/-!
The previous two theorems provide the entire proof. Reusing the equalities at this level is safer than expanding every coefficient of a long product of update matrices.
-/

/-!
## 16.4 A schedule of steps

Allow a different pair of parameters $`(a_k,b_k)` at each step, shared by the two trajectories. Let $`R_0` be the identity and $`R_{k+1}=S_{a_k,b_k}\circ R_k`.

**Theorem.** For every horizon $`n`, $`A(R_n x,R_n y)=A(x,y)`.

**Proof.** At horizon zero neither input is changed. For the successor, apply the one-step result to the pair obtained at the previous horizon. Its area equals the initial area by induction. No convergence assumption on the sequence of trained parameters enters the argument. It handles nonstationary schedules because at every depth the required single-step property holds for all real coefficients.
-/

def tFlow (a b : ℕ → ℝ) (x : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => x
  | k+1 => tStep (a k) (b k) (tFlow a b x k)

theorem tFlowArea (a b : ℕ → ℝ) (x y : ℝ × ℝ)
    (n : ℕ) :
    tForm (tFlow a b x n) (tFlow a b y n) =
      tForm x y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [tFlow, tFlow, tStepArea, ih]

/-!
The recursive definition consumes the horizon. A schedule may be infinite, but evaluating the field at a given natural number needs only a finite initial segment.
-/

/-!
## 16.5 Inverting the step

**Theorem.** Starting at a step output, drift by $`-b` and then kick by $`-a`. The initial state is recovered exactly.

**Proof.** Call the updated momentum $`p'=p-aq`. The stored position is $`q+bp'`. Drifting backward subtracts $`bp'` while leaving the updated momentum unchanged, so the position returns to $`q`. The inverse kick then adds $`aq` to $`p'`, recovering $`p`. Both coordinates agree with the input. Reversing the signs without reversing the order would require a separate commutation property.
-/

theorem tReverse (a b : ℝ) (x : ℝ × ℝ) :
    tKick (-a) (tDrift (-b) (tStep a b x)) =
      x := by
  apply Prod.ext
  · simp only [tStep, tKick, tDrift]
    ring
  · simp only [tStep, tKick, tDrift]
    ring

/-!
Product extensionality generates the two reconstruction equations. The identity concerns exact real arithmetic. A memory-saving implementation that reconstructs states in reduced precision would need a roundoff analysis.
-/

/-!
## 16.6 What simultaneous updates do

Contrast the ordered step with the simultaneous update $`E_h(q,p)=(q+hp,p-hq)`, in which both increments read the old state.

**Theorem.** This simultaneous update multiplies oriented area by $`1+h^2`.

**Proof.** Substitute the two updated positions and momenta in the determinant. The terms of first degree in $`h` cancel between the two products. The terms of second degree leave $`h^2` times the initial determinant. Add the unchanged constant term to obtain the factor. The calculation isolates a geometric error caused by where each increment reads its data.
-/

def tEuler (h : ℝ) (x : ℝ × ℝ) :=
  (x.1+h*x.2, x.2-h*x.1)

theorem tEulerArea (h : ℝ) (x y : ℝ × ℝ) :
    tForm (tEuler h x) (tEuler h y) =
      (1+h^2)*tForm x y := by
  simp only [tForm, tEuler]
  ring

/-!
Both right-hand coordinates use the original argument. The name of the definition fixes this convention for later reference. The proof exposes a multiplicative defect, including its dependence on the time step.
-/

/-!
## 16.7 The modified oscillator energy

Set $`a=b=h` and define $`J_h(q,p)=q^2+p^2-hqp`.

**Theorem.** An ordered step with these equal coefficients leaves $`J_h` unchanged.

**Proof.** Insert $`p'=p-hq` and $`q'=q+hp'` into $`J_h(q',p')`. The terms quadratic in $`hp'` cancel, leaving $`q^2+(p')^2+hqp'`. Substitute the updated momentum. The terms in $`h^2q^2` cancel, and the two mixed contributions combine to $`-hqp`. The result is the initial modified energy. The mixed term compensates for reading the new momentum during the drift.
-/

def tModified (h : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1^2+x.2^2-h*x.1*x.2

theorem tInvariant (h : ℝ) (x : ℝ × ℝ) :
    tModified h (tStep h h x) =
      tModified h x := by
  simp only [tModified, tStep, tDrift, tKick]
  ring

/-!
A single parameter controls the update and the invariant. A new choice of step size changes the expression being measured. The earlier schedule result about area cannot by itself justify using this energy for a varying schedule.
-/

/-!
## 16.8 Comparing with the physical norm

**Theorem.** For $`|h|\le1`, twice the modified energy bounds $`q^2+p^2` from above, in the sense $`q^2+p^2\le2J_h(q,p)`.

**Proof.** The product $`hqp` is at most its absolute value, which is at most $`|qp|` by the step bound. Squaring the difference of $`|q|` and $`|p|` gives $`2|qp|\le q^2+p^2`. Putting the inequalities together bounds the possible loss due to the mixed term by half the sum of squares. This is a sufficient range for quantitative control, without any claim of sharpness.
-/

theorem tControl (h : ℝ) (x : ℝ × ℝ)
    (hh : |h| ≤ 1) :
    x.1^2+x.2^2 ≤ 2*tModified h x := by
  have hp := mul_le_mul_of_nonneg_right hh
    (abs_nonneg (x.1*x.2))
  rw [← abs_mul, one_mul, abs_mul x.1] at hp
  have hq := sq_nonneg (|x.1|-|x.2|)
  rw [sub_sq, sq_abs, sq_abs] at hq
  unfold tModified
  nlinarith [le_abs_self (h*(x.1*x.2))]

/-!
The square bound uses the absolute values of two coordinates. Its expansion allows the proof to compare a signed cross term with positive squares under just one step-size assumption.
-/

/-!
## 16.9 Long trajectories with a fixed step

**Exercise.** Let $`|h|\le1`. Prove that along the constant schedule the squared Euclidean length after every number of steps is at most twice the initial modified energy.

**Solution.** First show that $`J_h` is constant along the trajectory by induction on the horizon. The initial value gives the base case. Each new state is obtained by the ordered step, so the one-step invariance supplies the induction step. Apply the comparison with the physical norm to the final state. The modified energy there equals the initial one, giving the bound independently of the horizon.
-/

theorem tOrbit (h : ℝ) (hh : |h| ≤ 1)
    (x : ℝ × ℝ) (n : ℕ) :
    let y := tFlow (fun _ => h) (fun _ => h) x n
    y.1^2+y.2^2 ≤ 2*tModified h x := by
  let a := fun _ : ℕ => h
  have he : tModified h (tFlow a a x n) =
      tModified h x := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [tFlow]
      change tModified h
        (tStep h h (tFlow a a x k)) = _
      rw [tInvariant, ih]
  have p := tControl h (tFlow a a x n) hh
  rw [he] at p
  exact p

/-!
Only the invariant is proved by induction. The norm estimate is applied once after that induction. This ordering avoids paying the comparison constant again at every time step.
-/

/-!
# 17. How local errors travel

A model that predicts the next state may be evaluated thousands of times on its own outputs. Training data from clean trajectories can leave this regime poorly explored. The pushforward strategy in [Message Passing Neural PDE Solvers](https://arxiv.org/abs/2202.03376) motivates examining errors at states that the trained model actually visits. We isolate the deterministic part of that question.

The first comparison uses a scalar state to display every hypothesis. The subsequent recurrence is a statement about nonnegative budgets and can also be applied after a suitable distance estimate has been derived for fields. We will distinguish a fixed source of local error from a source that changes with the state.
-/

/-!
## 17.1 Two routes through the same step

Let $`F` be the physical update and $`G` the learned one. The true input is $`x` and the predicted input is $`y`.

**Theorem.** If $`F` has Lipschitz bound $`L` and the model defect at $`y` is at most $`d`, then

$$`|G(y)-F(x)|\le d+L|y-x|.`

**Proof.** Compare the learned update first with the physical update at the predicted input. The hypothesis bounds this distance by $`d`. Apply the physical sensitivity bound to the remaining difference between the two physical updates. Combining the two legs by the triangle inequality proves the claim.
-/

theorem tLocal (F G : ℝ → ℝ) (x y L d : ℝ)
    (h : ∀ u v, |F u-F v| ≤ L*|u-v|)
    (e : |G y-F y| ≤ d) :
    |G y-F x| ≤ d+L*|y-x| := by
  exact (abs_sub_le _ (F y) _).trans
    (add_le_add e (h y x))

/-!
The intermediate point is specified explicitly. It determines the input at which a defect estimate is needed. Supplying only a bound at the true input would not satisfy this particular lemma.
-/

/-!
## 17.2 When validation uses the true state

**Theorem.** Suppose instead that $`G` has Lipschitz bound $`K` and its error is at most $`d` at $`x`. The output discrepancy is then at most $`K|y-x|+d`.

**Proof.** Insert $`G(x)` between the prediction at $`y` and the true output at $`x`. The first difference now uses the learned map at two inputs. The second is the measured defect at the true state. Apply the respective bounds and the triangle inequality. This route makes the learned sensitivity a quantity that the analysis must supply.
-/

theorem tTeacher (F G : ℝ → ℝ) (x y K d : ℝ)
    (h : ∀ u v, |G u-G v| ≤ K*|u-v|)
    (e : |G x-F x| ≤ d) :
    |G y-F x| ≤ K*|y-x|+d := by
  exact (abs_sub_le _ (G x) _).trans
    (add_le_add (h y x) e)

/-!
The displayed order of the two terms tracks the path through the comparison state. This lets the reader identify which certificate comes from validation data and which one controls the response off the trajectory.
-/

/-!
## 17.3 The unrolled budget

Let $`e_{k+1}\le L e_k+d` with $`L\ge0`. The comparison sequence $`B_0=b`, $`B_{k+1}=LB_k+d` starts from a known bound $`e_0\le b`.

**Theorem.** For every horizon $`n`, $`e_n\le B_n`.

**Proof.** Start with the initial inequality. If the estimate holds at $`k`, multiply it by $`L`, which preserves order. Adding the local budget gives $`L e_k+d\le L B_k+d`. The error recurrence bounds $`e_{k+1}` by the left side and the defining recursion identifies the right side. Induction reaches every finite horizon.
-/

def tBudget (L d b : ℝ) : ℕ → ℝ
  | 0 => b
  | k+1 => L*tBudget L d b k+d

theorem tDominate (e : ℕ → ℝ) (L d b : ℝ)
    (p : 0 ≤ L) (init : e 0 ≤ b)
    (step : ∀ k, e (k+1) ≤ L*e k+d)
    (n : ℕ) : e n ≤ tBudget L d b n := by
  induction n with
  | zero => exact init
  | succ k ih =>
    rw [tBudget]
    have h := mul_le_mul_of_nonneg_left ih p
    linarith [step k]

/-!
The recurrence requires no sign condition on the initial bound or the additive term. Only the multiplier participates in a monotonicity argument. The usual nonnegative-error interpretation is a special case.
-/

/-!
## 17.4 The exact geometric accumulation

**Theorem.** For all real $`L,d,b` and natural $`n`, the comparison sequence is

$$`B_n=L^n b+d\sum_{j=0}^{n-1}L^j.`

**Proof.** At zero the sum is empty. Advance the formula one step. The initial contribution acquires another factor $`L`. In the sum, multiplying by $`L` advances every exponent by one. Adding the latest defect restores exponent zero. This gives exactly the claimed sum at the next horizon. Keeping the complete finite sum avoids a singular denominator in the neutral case.
-/

theorem tSeries (L d b : ℝ) (n : ℕ) :
    tBudget L d b n =
      L^n*b+d*(∑ j ∈ Finset.range n, L^j) := by
  induction n with
  | zero => simp [tBudget]
  | succ n ih =>
    rw [tBudget, ih, Finset.sum_range_succ']
    simp only [pow_succ, pow_zero,
      ← Finset.sum_mul]
    ring

/-!
The shifted finite-sum recurrence places the new term at the lower endpoint. After rewriting successor powers, the common factor moves out of the sum. Polynomial normalization compares the remaining scalar expressions.
-/

/-!
## 17.5 A forecast with neutral gain

**Theorem.** When $`L=1`, the exact comparison value is $`b+nd`.

**Proof.** Use the geometric accumulation formula. All powers of the gain, including the zeroth power, equal one. The sum of the $`n` unit contributions is $`n`, now interpreted as a real scalar. The initial term stays equal to $`b`. This case can be evaluated directly even when $`d=0`. It is useful for systems with transported perturbations that neither decay nor grow in the chosen distance.
-/

theorem tNeutral (d b : ℝ) (n : ℕ) :
    tBudget 1 d b n = b+n*d := by
  rw [tSeries]
  simp [mul_comm]

/-!
The horizon is a natural number in the recursion, while multiplication by a real defect coerces it to the real field. The finite-sum simplification accounts for that coercion explicitly.
-/

/-!
## 17.6 A forward invariant tolerance

**Theorem.** Let $`L\ge0` and suppose a tolerance $`R` satisfies $`LR+d\le R`. If $`e_0\le R` and $`e_{k+1}\le L e_k+d`, then $`e_n\le R` at every step.

**Proof.** The initial condition gives the base case. At the next step replace $`e_k` by its inductive upper bound, using $`L\ge0`. The resulting estimate $`LR+d` lies within the proposed tolerance by assumption. This proves invariance by induction. Such a certificate can be more directly useful to an engineer than a formula for every horizon.
-/

theorem tTube (e : ℕ → ℝ) (L d R : ℝ)
    (p : 0 ≤ L) (init : e 0 ≤ R)
    (cap : L*R+d ≤ R)
    (step : ∀ k, e (k+1) ≤ L*e k+d)
    (n : ℕ) : e n ≤ R := by
  induction n with
  | zero => exact init
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih p
    linarith [step k]

/-!
The cap is a single scalar check and the recurrence is a local property. Neither hypothesis states the global trajectory bound. The induction connects them without dividing by the contraction gap.
-/

/-!
## 17.7 Centering at equilibrium

**Theorem.** If $`r` satisfies $`Lr+d=r`, then $`B_n-r=L^n(b-r)` for all horizons.

**Proof.** At time zero both differences equal $`b-r`. At each successor subtract the equilibrium equation from the budget recursion. The additive terms cancel, leaving $`L` times the old centered value. The induction formula gives the next power of $`L`. This representation separates the cost of the initial discrepancy from the persistent local error. No sign assumption is necessary for the equality.
-/

theorem tCenter (L d b r : ℝ)
    (h : L*r+d = r) (n : ℕ) :
    tBudget L d b n-r = L^n*(b-r) := by
  induction n with
  | zero => simp [tBudget]
  | succ n ih =>
    rw [tBudget, pow_succ]
    calc
      _ = L*(tBudget L d b n-r) := by linarith
      _ = _ := by rw [ih]; ring

/-!
The equilibrium is given by its defining equation, so the same argument also covers a neutral map with zero defect. The first step in the calculation uses only a linear combination of the supplied equality.
-/

/-!
## 17.8 Feeding learned trajectories into the certificate

**Theorem.** Suppose $`x_{k+1}=F(x_k)` and $`y_{k+1}=G(y_k)`. Assume the physical update is $`L`-Lipschitz, $`L\ge0`, and the local defect on each predicted state is at most $`d`. Then the error at $`n` is bounded by $`B_n` initialized at $`|y_0-x_0|`.

**Proof.** Take the absolute difference sequence as the error. Rewrite its successor using the trajectory equations. The predicted-state comparison supplies the required recurrence at each index. Its initial bound holds with equality, so the budget domination theorem applies directly.
-/

theorem tForecast (F G : ℝ → ℝ) (x y : ℕ → ℝ)
    (L d : ℝ) (p : 0 ≤ L)
    (h : ∀ u v, |F u-F v| ≤ L*|u-v|)
    (hx : ∀ k : ℕ, x (k+1) = F (x k))
    (hy : ∀ k : ℕ, y (k+1) = G (y k))
    (hd : ∀ k : ℕ, |G (y k)-F (y k)| ≤ d)
    (n : ℕ) :
    |y n-x n| ≤ tBudget L d |y 0-x 0| n := by
  refine tDominate (fun k => |y k-x k|)
    L d _ p le_rfl ?_ n
  intro k
  rw [hy, hx, add_comm]
  exact tLocal F G _ _ L d h (hd k)

/-!
Only the observations at nonnegative integer times are used. The two state sequences are evaluated at these times. The errors are indexed by the step count, allowing the comparison sequence to remain discrete.
-/

/-!
## 17.9 A constant defect can attain the budget

**Exercise.** Consider the true scalar update $`x\mapsto Lx` and the learned update $`y\mapsto Ly+d`. If both trajectories start at the same state, show that their signed difference after $`n` steps equals the comparison sequence with zero initial discrepancy.

**Solution.** The difference initially vanishes. Subtracting the recursions gives the next signed difference as $`L` times the current difference plus $`d`. By induction it agrees with $`B_n` exactly. This is a signed statement, so no positivity of the gain or the forcing is required. It identifies a concrete mechanism for coherent accumulation.
-/

theorem tAttain (x y : ℕ → ℝ) (L d : ℝ)
    (init : y 0 = x 0)
    (hx : ∀ k, x (k+1) = L*x k)
    (hy : ∀ k, y (k+1) = L*y k+d)
    (n : ℕ) : y n-x n = tBudget L d 0 n := by
  induction n with
  | zero => simp [init, tBudget]
  | succ k ih =>
    rw [hy, hx, tBudget, ← ih]
    ring

/-!
The signed difference retains the direction of the perturbation. Taking absolute values prematurely would lose the exact cancellation of the common signal. The induction uses no probabilistic model for local errors.
-/

/-!
# 18. Learning an entire time family

A model can take a time lag as an input. That design raises a test which single-step accuracy misses. If the requested lag is split in two, how close is the sequential prediction to the direct prediction? The training strategy of [Poseidon](https://arxiv.org/abs/2405.19101) uses the semigroup property of evolution to draw on intermediate snapshots. We examine exactly which relations a discrete time family must satisfy for such comparisons to be informative.

Our clock takes nonnegative integer values. The state space is initially unrestricted. Later we specialize to scalar states to distinguish an approximate composition law from accurate physical prediction. A clock tick can represent any chosen sampling interval.
-/

/-!
## 18.1 Defining an autonomous trajectory

Let $`F:X\to X` be a fixed update. Define $`R_0 x=x` and $`R_{k+1}x=F(R_k x)`.

**Theorem.** For all nonnegative integers $`m,n`,

$$`R_{m+n}x=R_n(R_m x).`

**Proof.** Hold the first lag $`m` fixed. At second lag zero both sides return the state after $`m` updates. For a successor lag apply $`F` to the equality at the preceding lag. By the recursive definition the two resulting expressions are exactly the desired states one tick later. This establishes composition for a time-independent update on any state space.
-/

def tRun {X : Type} (F : X → X) (x : X) :
    ℕ → X
  | 0 => x
  | k+1 => F (tRun F x k)

theorem tCompose {X : Type} (F : X → X)
    (x : X) (m n : ℕ) :
    tRun F x (m+n) = tRun F (tRun F x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg F ih

/-!
Natural-number addition reduces on its second argument. Inducting on the second lag aligns the successor calculation with definitional reduction of the trajectory. No separate algebra of time parameters is needed.
-/

/-!
## 18.2 Are long skips free parameters?

**Theorem.** Let $`U_n:X\to X` satisfy $`U_0 x=x` and $`U_{k+1}x=U_1(U_k x)` at all states. Then $`U_n x=R_n x` for the fixed update $`F=U_1`.

**Proof.** At zero this is the assumed initial condition. For the next lag, replace $`U_{k+1}` using its consistency rule. By induction the inner evaluation agrees with the $`k`-step rollout. Applying the one-tick map makes it the next rollout. A model with exact consistency of this kind has no independent freedom in its long skips once the one-step map is prescribed.
-/

theorem tRigid {X : Type} (U : ℕ → X → X)
    (z : ∀ x, U 0 x = x)
    (s : ∀ k x, U (k+1) x = U 1 (U k x))
    (n : ℕ) (x : X) :
    U n x = tRun (U 1) x n := by
  induction n with
  | zero => exact z x
  | succ k ih => rw [s k, ih, tRun]

/-!
Only the adjacent-lag relation is assumed. The proof uses it at the original initial state, so it does not need a separate axiom about commutation of two arbitrary skips.
-/

/-!
## 18.3 From adjacent checks to all splits

**Theorem.** Under those same hypotheses one has $`U_{m+n}x=U_n(U_m x)` for every split.

**Proof.** Rewrite the direct prediction as a rollout of $`U_1` using the preceding result. Split the rollout after $`m` steps by the autonomous composition identity. The inner rollout equals $`U_m x` and the outer one is evaluation of $`U_n` at this intermediate state. These identifications give the desired equality. The last identification is where the hypothesis on all initial states becomes relevant.
-/

theorem tAllSplits {X : Type} (U : ℕ → X → X)
    (z : ∀ x, U 0 x = x)
    (s : ∀ k x, U (k+1) x = U 1 (U k x))
    (m n : ℕ) (x : X) :
    U (m+n) x = U n (U m x) := by
  rw [tRigid U z s (m+n), tCompose,
      tRigid U z s n, tRigid U z s m]

/-!
The rewrites use specific horizon arguments to distinguish inner and outer evaluations. The proof makes no linearity or continuity assumption on the clock-conditioned network.
-/

/-!
## 18.4 A physical fixed point

**Theorem.** If the autonomous update fixes a state $`x_*`, then every rollout from that state returns $`x_*`.

**Proof.** The zero-step output is the initial state. Suppose the state at step $`n` equals $`x_*`. Applying the update gives $`F(x_*)`, equal by hypothesis to $`x_*`. Induction proves the statement. In physical evaluation, an equilibrium field provides a particularly clean initial condition for a long-horizon consistency check. The equilibrium relation must hold for the implemented update for this argument to apply.
-/

theorem tRest {X : Type} (F : X → X)
    (x : X) (h : F x = x) (n : ℕ) :
    tRun F x n = x := by
  induction n with
  | zero => rfl
  | succ k ih => rw [tRun, ih, h]

/-!
The equilibrium enters once per induction step. This use explains why a residual estimate that is merely small at a reference field cannot be substituted for the equality without deriving a new bound.
-/

/-!
## 18.5 The cost of composing two approximations

Let $`A,B` be two real maps representing consecutive physical stages, and let $`a,b` be the trained approximations. Suppose $`B` has Lipschitz bound $`L`.

**Theorem.** If the first approximation has error at most $`u` at $`x` and the second at most $`v` at $`a(x)`, then the composed error is at most $`v+Lu` for $`L\ge0`.

**Proof.** Insert $`B(a(x))` between the composed outputs. The second-stage defect costs $`v` and the remaining difference is at most $`L` times the first-stage error. Use nonnegativity to substitute $`u`.
-/

theorem tStage (A B a b : ℝ → ℝ)
    (x L u v : ℝ) (p : 0 ≤ L)
    (h : ∀ s t, |B s-B t| ≤ L*|s-t|)
    (e : |a x-A x| ≤ u)
    (f : |b (a x)-B (a x)| ≤ v) :
    |b (a x)-B (A x)| ≤ v+L*u := by
  have hi := tLocal B b (A x) (a x) L v h f
  have hu := mul_le_mul_of_nonneg_left e p
  linarith

/-!
The proof specializes the predicted-state comparison from Chapter 17. This time the true and predicted inputs come from two different first-stage maps. Sensitivity is charged only at the second stage.
-/

/-!
## 18.6 The direct prediction as a third path

**Theorem.** Let $`q` be a target, $`p` a composed prediction and $`r` a direct skip. If $`|p-q|\le a` and $`|r-p|\le b`, the direct prediction has error at most $`a+b`.

**Proof.** In the difference $`r-q` insert and subtract $`p`. The triangle inequality separates the inconsistency $`r-p` from the already controlled error $`p-q`. The two stated bounds give $`b+a`, which is $`a+b`. A composition test therefore supports an accuracy guarantee only when there is an anchored path whose error has been estimated independently.
-/

theorem tSkip (p q r a b : ℝ)
    (anchor : |p-q| ≤ a)
    (defect : |r-p| ≤ b) :
    |r-q| ≤ a+b := by
  have h := abs_sub_le r p q
  linarith

/-!
Working with three outputs keeps the direction of inference explicit. The anchor might come from a numerical certificate for a short rollout. The other hypothesis measures agreement between two learned predictions.
-/

/-!
## 18.7 Perfect consistency with the wrong velocity

Consider translations $`U_n(x)=x+nv` on the real line. The parameter $`v` will be treated as a learned velocity.

**Theorem.** These predictions have the identity at lag zero and satisfy every composition check, for any $`v`.

**Proof.** At zero the increment vanishes. Composing advances by $`mv` and then by $`nv`. Their sum is $`(m+n)v`, which is the direct increment. The argument makes no use of the physically correct velocity. This supplies a family in which a consistency loss can be evaluated exactly without identifying the motion from data.
-/

def tTravel (v : ℝ) (n : ℕ) (x : ℝ) :=
  x+n*v

theorem tTravelLaw (v x : ℝ) (m n : ℕ) :
    tTravel v 0 x = x ∧
    tTravel v (m+n) x =
      tTravel v n (tTravel v m x) := by
  constructor
  · simp [tTravel]
  · simp only [tTravel, Nat.cast_add]
    ring

/-!
The casts turn a discrete clock into a real displacement. Rewriting the cast of the time sum is the only step external to the elementary polynomial equality for composition.
-/

/-!
## 18.8 The size of the ambiguity

**Theorem.** For two velocity models $`v,w` started at the same location, the absolute error after lag $`n` is exactly $`n|v-w|`.

**Proof.** Subtract the predicted positions. The initial locations cancel and the common lag factors out. Take the absolute value of the product. The lag is a natural number cast to a real, hence nonnegative, so it comes out unchanged. This measures how a velocity discrepancy is reflected in a forecast without relying on an approximate expansion around a fitted parameter.
-/

theorem tTravelGap (v w x : ℝ) (n : ℕ) :
    |tTravel v n x-tTravel w n x| =
      n*|v-w| := by
  unfold tTravel
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]

/-!
The cancellation uses equality of the two initial states. The proof treats the zero horizon and all later horizons in the same calculation. There is no division by elapsed time.
-/

/-!
## 18.9 How one measurement breaks the symmetry

**Exercise.** Two translation models from the same initial point predict the same position at one positive integer lag. Show that their velocities agree. Explain which assumption permits removal of the time factor.

**Solution.** Subtract the common initial position in the two predictions. The equality is then $`nv=nw`. Positivity of the lag gives a nonzero real scalar. Cancel this scalar to conclude $`v=w`. The argument uses the specific translation model. It does not supply a general identification theorem for arbitrary autonomous dynamics from one snapshot.
-/

theorem tIdentify (v w x : ℝ) (n : ℕ)
    (hn : 0 < n)
    (h : tTravel v n x = tTravel w n x) :
    v = w := by
  have hp : (0:ℝ) < (n:ℝ) := by
    exact Nat.cast_pos.mpr hn
  unfold tTravel at h
  exact mul_left_cancel₀ hp.ne' (add_left_cancel h)

/-!
Addition cancels in the real additive group without a side condition. Multiplicative cancellation in the field takes the explicit nonzero witness furnished by positivity of the cast.
-/

/-!
# 19. Combining simulators of different fidelities

A coarse simulator may be cheap enough to evaluate on a rich design, while a fine solver is available at just a few parameter values. Lye, Mishra and Molinaro in [A Multi-level procedure for enhancing accuracy of machine learning algorithms](https://arxiv.org/abs/1909.09448) explore training on a hierarchy of corrections. For a fixed input we first separate the bias of the finest simulator from the error of learning each increment. We then work with paired data across inputs. This distinction matters because a decomposition can be exact at every input and still offer little reduction in training cost. The final estimates identify a condition under which level allocation can help.
-/

/-!
## 19.1 A fidelity ladder

**Theorem.** At one fixed input let $`f_j` denote a scalar observable computed at resolution level $`j`. Define $`\delta_j=f_{j+1}-f_j`. The fine value after $`L` refinements satisfies

$$`f_L=f_0+\sum_{j<L}\delta_j.`

The resolution ratio and solver type can vary across levels. The equality requires only that each interior level enter two adjacent increments with the same value.

**Proof.** For zero refinements the sum is empty, giving the base value. Suppose the reconstruction has reached $`f_L`. The next increment adds $`f_{L+1}-f_L` to that value. The earlier endpoint cancels and the result is $`f_{L+1}`. This proves the identity for every finite hierarchy.
-/

noncomputable def uDelta (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  f (j+1)-f j

theorem uLadder (L : ℕ) (f : ℕ → ℝ) :
    f L = f 0 +
      ∑ j ∈ Finset.range L, uDelta f j := by
  induction L with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    unfold uDelta
    ring

/-!
The theorem describes one query and an arbitrary sequence of solver values. The induction explicitly shows where an intermediate level must be shared. It requires no nested function spaces or regular geometric progression of mesh widths.
-/

/-!
## 19.2 A signed error decomposition

**Theorem.** Let $`b` be a learned base prediction and $`d_j` predicted increments. Define $`H_L=b+\sum_{j<L}d_j`. For the true observable $`y`, the exact prediction error equals

$$`H_L-y=(b-f_0)+(f_L-y)+\sum_{j<L}(d_j-\delta_j).`

The middle term measures the discrepancy of the finest available solver from the quantity of interest. It remains even when every learned component reproduces its numerical target.

**Proof.** Expand the sum of increment errors as a difference of sums. By the fidelity identity the true increments sum to $`f_L-f_0`. Substituting this expression and canceling the repeated base and finest values gives the stated decomposition.
-/

noncomputable def uPredict (L : ℕ) (b : ℝ)
    (d : ℕ → ℝ) : ℝ :=
  b + ∑ j ∈ Finset.range L, d j

theorem uSplit (L : ℕ) (b y : ℝ) (d f : ℕ → ℝ) :
    uPredict L b d-y = (b-f 0)+(f L-y)+
      ∑ j ∈ Finset.range L, (d j-uDelta f j) := by
  unfold uPredict
  rw [Finset.sum_sub_distrib]
  have h := uLadder L f
  linarith

/-!
All three kinds of discrepancy retain their signs. The formula distinguishes the scientific target from the finest numerical value. A validation protocol using only fine solver outputs has no direct access to the intermediate term involving the true observable.
-/

/-!
## 19.3 A worst-case budget by level

**Theorem.** Suppose $`|b-f_0|\le B`, $`|f_L-y|\le F` and $`|d_j-\delta_j|\le e_j` on every active level. Then the prediction error satisfies

$$`|H_L-y|\le B+F+\sum_{j<L}e_j.`

The bounds may depend on the particular query, and the errors may reinforce one another across the entire hierarchy.

**Proof.** Substitute the signed error decomposition. Apply the triangle inequality first between the grouped endpoint terms and the increment sum, then within the pair of endpoints. Bound the absolute value of the sum by the sum of absolute values. Replace each contribution by its prescribed upper bound, preserving the inequality under addition.
-/

theorem uBudget (L : ℕ) (b y B F : ℝ)
    (d f e : ℕ → ℝ)
    (hb : |b-f 0| ≤ B) (hf : |f L-y| ≤ F)
    (he : ∀ j < L, |d j-uDelta f j| ≤ e j) :
    |uPredict L b d-y| ≤
      B+F+∑ j ∈ Finset.range L, e j := by
  rw [uSplit L b y d f]
  apply le_trans (abs_add_le _ _)
  apply add_le_add
  · exact le_trans (abs_add_le _ _) (add_le_add hb hf)
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j hj
  exact he j (Finset.mem_range.mp hj)

/-!
The outer inequality is deterministic. Each error budget can come from a different validation procedure, provided it applies to the same query and target. Bounds established on unrelated test sets would need a separate transfer argument.
-/

/-!
## 19.4 Defects from unpaired paths

**Theorem.** At each level $`j<L` suppose the training target uses a fine reading $`f_{j+1}` and a possibly mismatched coarse reading $`g_j`. Reconstruct with base $`f_0` and these targets. The bias relative to the fine endpoint equals

$$`\sum_{j<L}(f_j-g_j).`

This is a pathwise statement. Equal marginal distributions of two simulator inputs would not force their realized outputs to match on each path.

**Proof.** Subtract $`f_L` from the reconstruction and expand the differences inside the finite sum. Replace $`f_L` by its expression through the correctly paired ladder. The two base terms and every fine reading cancel, leaving only the coarse mismatch at each level.
-/

theorem uMismatch (L : ℕ) (f g : ℕ → ℝ) :
    uPredict L (f 0) (fun j => f (j+1)-g j) -
      f L = ∑ j ∈ Finset.range L, (f j-g j) := by
  have h := uLadder L f
  unfold uDelta at h
  rw [Finset.sum_sub_distrib] at h
  unfold uPredict
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-!
The equality measures the mismatch before taking any average. It allows a coupling error to be distinguished from an approximation error in the learned increment. Both can coexist even when every individual simulator is deterministic.
-/

/-!
## 19.5 When a difference is easier to predict

**Theorem.** Consider two centered lists of simulator readings $`f,g` evaluated on a common batch of size $`n`. The increment has strictly smaller squared size than the fine list alone exactly when

$$`L_n(g)<2\langle f,g\rangle_n.`

For centered data this expresses a variance comparison through the paired covariance and coarse variance, using unnormalized sums. The identity behind it actually holds for arbitrary real lists.

**Proof.** Expand the squared discrepancy. Each coordinate contributes $`f_i^2+g_i^2-2f_ig_i`. Summation gives the fine and coarse squared sizes minus twice the pairing. Subtract the fine squared size from both sides of the desired strict comparison and rearrange. Each step is reversible.
-/

theorem uUseful (n : ℕ) (f g : ℕ → ℝ) :
    sLoss n (fun i => f i-g i) < sLoss n f ↔
      sLoss n g < 2*sPair n f g := by
  have h := sQuadratic n f g 1
  simp only [one_mul, one_pow] at h
  rw [h]
  constructor
  · intro hl
    linarith
  · intro hr
    linarith

/-!
The proof reuses the exact quadratic response from the correction chapter. Centering is relevant to statistical interpretation, while the theorem itself is expressed in coordinates so it remains valid on uncentered test lists and at zero sample size.
-/

/-!
## 19.6 Rescaling a coarse prediction

**Theorem.** A control variate can use a fitted coefficient $`a` on the coarse output. Suppose $`aL_n(g)=\langle f,g\rangle_n`. For any alternative coefficient $`b`,

$$`L_n(f-bg)=L_n(f-ag)+(b-a)^2L_n(g).`

The precise penalty for mistuning the coarse scale depends on the squared size of the coarse signal. The fit can also absorb differences in output units between two solvers.

**Proof.** Write the residuals as changes along the direction $`g` from the initial vector $`f`. The assumed pairing identity is exactly the line equation for the best coefficient. Apply the step excess identity and move the loss at $`a` to the right side.
-/

theorem uFitScale (n : ℕ) (f g : ℕ → ℝ) (a b : ℝ)
    (ha : a*sLoss n g = sPair n f g) :
    sLoss n (fun i => f i-b*g i) =
      sLoss n (fun i => f i-a*g i) +
        (b-a)^2*sLoss n g := by
  have h := sStepExcess n f g a b ha
  calc
    _ = (b-a)^2*sLoss n g +
        sLoss n (fun i => f i-a*g i) := by linarith
    _ = _ := add_comm _ _

/-!
The training criterion here uses the same finite batch for both outputs. This algebraic optimality does not estimate the accuracy of an empirical mean on new inputs. Such an estimate would need a sampling model and a defined evaluation protocol.
-/

/-!
## 19.7 Trading precision against sampling work

**Theorem.** Consider a deterministic allocation model. On level $`j` let $`x_j>0` be sample effort, $`c_j` a cost amplitude and $`v_j` an error amplitude. Define

$$`W=\sum_{j<L}(c_jx_j)^2,\quad V=\sum_{j<L}(v_j/x_j)^2.`

Then $`WV\ge(\sum_{j<L}c_jv_j)^2`. For independent unbiased sampling one often models $`x_j^2` as the sample count, but the inequality does not require that interpretation.

**Proof.** Apply finite Cauchy–Schwarz to the sequences $`c_jx_j` and $`v_j/x_j`. Their squared sizes are $`W` and $`V`. Each paired contribution reduces to $`c_jv_j` by cancellation of $`x_j`, which is nonzero. Substitution gives the lower bound.
-/

theorem uWork (L : ℕ) (c v x : ℕ → ℝ)
    (hx : ∀ j < L, 0 < x j) :
    (sPair L c v)^2 ≤
      sLoss L (fun j => c j*x j) *
      sLoss L (fun j => v j/x j) := by
  have he : sPair L c v =
      sPair L (fun j => c j*x j)
        (fun j => v j/x j) := by
    unfold sPair
    apply Finset.sum_congr rfl
    intro j hj
    have h := (hx j (Finset.mem_range.mp hj)).ne'
    field_simp
  rw [he]
  exact Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.range L) _ _

/-!
Using amplitudes avoids square roots in the formal statement and includes real-valued relaxations of integer sample counts. The theorem proves the deterministic work inequality. Validating an error model for a particular simulator remains a statistical obligation.
-/

/-!
## 19.8 An allocation attaining the lower bound

**Theorem.** Suppose the allocation obeys $`v_j=t c_j x_j^2` and $`x_j>0` at every active level, with common real $`t`. Then the work inequality is exact. This condition specifies how the relative efforts should vary in the continuous allocation model.

**Proof.** Dividing by $`x_j` gives $`v_j/x_j=t c_jx_j`. Hence $`V=t^2W` by scaling each square. Also $`c_jv_j=t(c_jx_j)^2`, so summing gives $`\sum c_jv_j=tW`. Squaring the second equality produces $`t^2W^2`, identical to the product $`WV`. Both calculations use only active levels and do not impose any conditions on unused simulator entries.
-/

theorem uBalanced (L : ℕ) (c v x : ℕ → ℝ) (t : ℝ)
    (hx : ∀ j < L, 0 < x j)
    (hv : ∀ j < L, v j = t*c j*(x j)^2) :
    (sPair L c v)^2 =
      sLoss L (fun j => c j*x j) *
      sLoss L (fun j => v j/x j) := by
  let W := sLoss L (fun j => c j*x j)
  have hp : sPair L c v = t*W := by
    unfold sPair W sLoss
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hv j (Finset.mem_range.mp hj)]
    ring
  have he : sLoss L (fun j => v j/x j) = t^2*W := by
    unfold W sLoss
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    have eq : v j/x j = t*(c j*x j) := by
      rw [div_eq_iff (hx j h).ne', hv j h]
      ring
    exact (congrArg (fun a : ℝ => a^2) eq).trans
      (mul_pow t (c j*x j) 2)
  rw [hp, he]
  unfold W
  ring

/-!
The proof calculates work and error in terms of the same finite sum. Equality is conditional on the allocation rule being met. Rounding sample counts or setting a minimum number of fine simulations can disturb this condition.
-/

/-!
## 19.9 Exercise on coherent model bias

**Exercise.** Suppose every increment prediction exceeds its true target by the same real $`e`. Take the base prediction to be exact. Compute the difference between the assembled prediction and the finest available observable, including a hierarchy with no refinements.

**Solution.** Use the signed error decomposition with the fine output as target. Both endpoint errors then vanish. Each increment discrepancy equals $`e` by assumption. Summing the constant across $`L` refinements yields $`Le`. This is an exact linear dependence on depth in the presence of a shared bias. For an empty hierarchy the expression is zero, consistent with evaluating only the exact base prediction.
-/

theorem uCommonBias (L : ℕ) (d f : ℕ → ℝ)
    (e : ℝ) (h : ∀ i < L, d i = uDelta f i+e) :
    uPredict L (f 0) d-f L = (L:ℝ)*e := by
  rw [uSplit L (f 0) (f L) d f]
  rw [sub_self, sub_self, zero_add, zero_add]
  calc
    _ = ∑ _i ∈ Finset.range L, e := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i (Finset.mem_range.mp hi)]
      ring
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range]
      exact nsmul_eq_mul _ _

/-!
The common bias identity realizes a concrete accumulation mechanism without any distributional assumptions on the simulator values. It explains why signed errors on paired validation cases should accompany reports of squared errors aggregated separately by level.
-/

/-!
# 20. Which residuals matter to a scientific output?

A simulation may have millions of state values while the requested output is a single weighted average. A small discrepancy in one region can matter more than a large discrepancy elsewhere. [Neural network guided adjoint computations in dual weighted residual error estimation](https://arxiv.org/abs/2102.12450) studies learned approximations to the auxiliary problem that assigns these weights. We close the finite analysis with an exact identity for the error in a linear observable. A second identity tracks what happens when the weights themselves are approximate. We work with rectangular coefficient arrays and distinguish the number of scientific variables from the number of equations used to constrain them.
-/

/-!
## 20.1 Sending a test vector backward

**Theorem.** Let $`A` have $`m` active rows and $`n` active columns. Write $`(Ax)_i=\sum_{j<n} A_{ij}x_j` and $`(A^\top z)_j=\sum_{i<m}A_{ij}z_i`. For any state $`x` and equation weights $`z`,

$$`\langle z,Ax\rangle_m=\langle A^\top z,x\rangle_n.`

The dimensions of the two pairings can differ. No invertibility of $`A` is assumed.

**Proof.** Move $`z_i` inside each sum defining the forward action. The resulting double sum has terms $`z_iA_{ij}x_j`. Exchange the two finite summations. For each fixed column, factor $`x_j` outside the row sum. The remaining coefficient is exactly the transposed action on $`z`.
-/

noncomputable def uAction (n : ℕ) (A : ℕ → ℕ → ℝ)
    (x : ℕ → ℝ) (i : ℕ) : ℝ := sPair n (A i) x

noncomputable def uDual (m : ℕ) (A : ℕ → ℕ → ℝ)
    (z : ℕ → ℝ) : ℕ → ℝ :=
  uAction m (fun j i => A i j) z

theorem uAdjoint (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (x z : ℕ → ℝ) :
    sPair m z (uAction n A x) =
      sPair n (uDual m A z) x := by
  unfold uDual uAction sPair
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
The finite array representation extends beyond the active rectangle, but every sum supplies an explicit bound. The proof uses only entries from the specified rectangle. Transposition acts by exchanging the two indices without moving or duplicating any values.
-/

/-!
## 20.2 Residual as an image of the state error

**Theorem.** Let $`x` be an exact state and $`v` a prediction. Define $`e=x-v` and the signed discrepancy $`r=Ax-Av`. Then $`r=Ae` on every row. For a measurement source $`b=Ax` one can evaluate the left side as $`b-Av` without knowing the entries of $`x`.

**Proof.** In any row expand the difference of the two finite sums. Both sums use exactly the same coefficients and column range. Combine their summands by subtraction. The common entry $`A_{ij}` factors outside the difference $`x_j-v_j`, leaving precisely the row action on the state error.
-/

noncomputable def uDiff (x v : ℕ → ℝ) (i : ℕ) :
    ℝ := x i - v i

theorem uActionGap (n : ℕ) (A : ℕ → ℕ → ℝ)
    (x v : ℕ → ℝ) :
    uDiff (uAction n A x) (uAction n A v) =
      uAction n A (uDiff x v) := by
  funext i
  unfold uDiff uAction sPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_sub _ _ _).symm

/-!
The sign of the error is exact state minus prediction. This choice will cause the estimated output correction to be added to the predicted output. An opposite residual convention changes that sign in every subsequent formula.
-/

/-!
## 20.3 An exact observable without a full inverse

**Theorem.** For a goal $`J(x)=\langle c,x\rangle_n` suppose the adjoint equation $`A^\top z=c` holds on the active state coordinates. Then

$$`J(x)-J(v)=\langle z,Ax-Av\rangle_m.`

The existence of these weights depends on the selected goal. The identity makes no separate demand that every component of the state can be recovered from the equations.

**Proof.** Use the action difference identity to rewrite the discrepancy as $`A(x-v)`. Transfer the operator to $`z` by the adjoint identity. At every active index substitute $`c_j` for the transposed action. Distributing the remaining inner product over the difference gives precisely the two goal values.
-/

theorem uExactGoal (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (x v c z : ℕ → ℝ)
    (hz : ∀ j < n, uDual m A z j = c j) :
    sPair n c x - sPair n c v =
      sPair m z (uDiff (uAction n A x)
        (uAction n A v)) := by
  rw [uActionGap, uAdjoint]
  unfold sPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hz j (Finset.mem_range.mp hj)]
  unfold uDiff
  ring

/-!
Only the active prefix of the adjoint equation is assumed. The proof checks equality at a bound index before distributing subtraction. A global solution operator or a choice of inverse for the rectangular coefficient array is unnecessary.
-/

/-!
## 20.4 A computable correction with learned weights

**Theorem.** For arbitrary learned equation weights $`z` define the corrected prediction by

$$`J_c=J(v)+\langle z,Ax-Av\rangle_m.`

Then $`J(x)-J_c=\langle c-A^\top z,x-v\rangle_n`. The quantity $`d=c-A^\top z` is the residual of the adjoint equation and can be evaluated from the proposed weights.

**Proof.** Replace the forward discrepancy by the action on $`x-v`. The transposition identity moves this action to the weights. Subtract the resulting pairing from the goal difference. At each coordinate the two terms have a common state error, giving the factor $`c_j-(A^\top z)_j`. Collect these terms into the stated pairing.
-/

noncomputable def uCorrect (m n : ℕ)
    (A : ℕ → ℕ → ℝ) (v b c z : ℕ → ℝ) : ℝ :=
  sPair n c v +
    sPair m z (uDiff b (uAction n A v))

theorem uRemainder (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (x v c z : ℕ → ℝ) :
    sPair n c x -
      uCorrect m n A v (uAction n A x) c z =
      sPair n (uDiff c (uDual m A z))
        (uDiff x v) := by
  unfold uCorrect
  rw [uActionGap, uAdjoint]
  unfold sPair
  rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold uDiff
  ring

/-!
The constructor for the corrected output accepts a measured source $`b`. The theorem specializes that source to $`Ax`, making consistency explicit. Its right side isolates the price of an inaccurate adjoint solve while keeping the state error exact.
-/

/-!
## 20.5 A product estimate for two approximations

**Theorem.** For approximate state $`v`, learned weights $`z` and exact source $`Ax`, the squared corrected goal error is bounded by the product

$$`L_n(c-A^\top z)\,L_n(x-v).`

The estimate separates the quality of the learned weighting from the accuracy of the state prediction. Both use squared sums on the state coordinates, even when the residual used for the correction has a different length.

**Proof.** The preceding identity represents the error as the finite pairing of the adjoint discrepancy and state error. Square that identity. Apply finite Cauchy–Schwarz to the two lists. Their squared sizes are the two losses on the right, which proves the result.
-/

theorem uProduct (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (x v c z : ℕ → ℝ) :
    (sPair n c x -
      uCorrect m n A v (uAction n A x) c z)^2 ≤
      sLoss n (uDiff c (uDual m A z)) *
      sLoss n (uDiff x v) := by
  rw [uRemainder]
  exact Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.range n) _ _

/-!
No positivity assumption on the operator is used. The estimate depends on the state error, which may be inaccessible when evaluating a new query. To make the bound computable we next introduce an independently verified stability comparison.
-/

/-!
## 20.6 An observable certificate from two residuals

**Theorem.** Suppose a stability estimate $`L_n(w)\le C L_m(Aw)` is available for every state difference $`w`. For exact source $`b=Ax`, the corrected squared output error is bounded by

$$`L_n(c-A^\top z)\,C L_m(b-Av).`

Once $`C` is known, both factors involving the learned predictions are directly measurable. The stability assumption is stronger than the representability of a single observable.

**Proof.** Start from the product estimate. Apply the stability hypothesis to $`w=x-v`. The image of this difference equals $`b-Av`. Multiplication by the nonnegative adjoint discrepancy loss preserves the upper bound. Substitution yields the desired certificate.
-/

theorem uTwoResiduals (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (x v b c z : ℕ → ℝ) (C : ℝ)
    (hb : uAction n A x = b)
    (hs : ∀ w, sLoss n w ≤
      C*sLoss m (uAction n A w)) :
    (sPair n c x-uCorrect m n A v b c z)^2 ≤
      sLoss n (uDiff c (uDual m A z)) *
      (C*sLoss m (uDiff b (uAction n A v))) := by
  rw [← hb]
  apply le_trans (uProduct m n A x v c z)
  apply mul_le_mul_of_nonneg_left
  · rw [uActionGap]
    exact hs (uDiff x v)
  · exact sLoss_nonneg n _

/-!
The stability comparison is quantified over all directions and must be supplied for the particular operator. A model with a nullspace generally needs a restriction on the admissible states. The earlier exact goal result can still apply in that setting.
-/

/-!
## 20.7 A diagonal stability certificate

**Theorem.** Suppose the active forward outputs satisfy $`(Aw)_i=g_iw_i` for all inputs, and $`C\ge0` satisfies $`1\le Cg_i^2` at every active coordinate. Then

$$`L_n(w)\le C L_n(Aw)`

for every input. This gives a concrete way to discharge the preceding stability hypothesis for the known-gradient conductivity model on a fully excited mesh expressed as a diagonal array.

**Proof.** Multiply each coordinate inequality $`1\le Cg_i^2` by the nonnegative square $`w_i^2`. Rewrite the product $`g_i^2w_i^2` as $`(g_iw_i)^2` and substitute the assumed action. Sum over the common coordinate prefix and factor out $`C`.
-/

theorem uDiagonal (n : ℕ) (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℝ) (C : ℝ)
    (ha : ∀ w i, i < n →
      uAction n A w i = g i*w i)
    (hg : ∀ i < n, 1 ≤ C*(g i)^2) :
    ∀ w, sLoss n w ≤ C*sLoss n (uAction n A w) := by
  intro w
  unfold sLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [ha w i h, mul_pow, ← mul_assoc]
  have hh := mul_le_mul_of_nonneg_right (hg i h)
    (sq_nonneg (w i))
  rw [one_mul] at hh
  exact hh

/-!
The scalar comparison uses only the products $`Cg_i^2`. A separate sign assumption on $`C` is unnecessary in the formal result because each squared state value is multiplied directly into the supplied inequality. The empty prefix is also covered.
-/

/-!
## 20.8 Noise added to the source

**Theorem.** Hold the predicted state and adjoint weights fixed. For two measured source lists $`b,\tilde b`, the change in the corrected prediction is exactly

$$`J_c(b)-J_c(\tilde b)=\langle z,b-\tilde b\rangle_m.`

Large learned equation weights can therefore make the correction sensitive to noise. A test of adjoint accuracy alone does not describe the effect of changing the physical measurements.

**Proof.** Expand both corrected values. Their uncorrected predictions are identical and cancel. Combine the remaining two finite sums by subtraction. At each equation row, subtracting the same predicted action from both measurements leaves their difference. Factor out the common weight to obtain the stated pairing.
-/

theorem uSourceMotion (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (v b t c z : ℕ → ℝ) :
    uCorrect m n A v b c z -
      uCorrect m n A v t c z =
      sPair m z (uDiff b t) := by
  unfold uCorrect
  have h (a x y : ℝ) : a+x-(a+y) = x-y := by ring
  rw [h]
  unfold sPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold uDiff
  ring

/-!
The two corrections share one state and one set of weights. If a learned solver responds to a new source by changing either prediction, the resulting change contains additional terms. This formula isolates direct propagation through the final correction.
-/

/-!
## 20.9 Exercise on an invisible state component

**Exercise.** A single equation reports $`x+y` for two unknown state coordinates. For which linear goals $`cx+dy` can one choice of weight $`z` recover the exact goal error from the equation residual for every true and predicted state?

**Solution.** The required identity is

$$`c(x-u)+d(y-v)=z[(x+y)-(u+v)].`

Test it first with prediction zero and true state $`(1,0)`. This forces $`c=z`. The test $`(0,1)` similarly forces $`d=z`. Conversely if both coefficients equal $`z`, distributing multiplication proves the identity at every pair of states. Thus a single equation determines precisely the goals with this shared coefficient, even when the individual coordinates remain ambiguous.
-/

theorem uLastGoal (c d z : ℝ) :
    (∀ x y u v : ℝ,
      c*(x-u)+d*(y-v) = z*((x+y)-(u+v))) ↔
      c = z ∧ d = z := by
  constructor
  · intro h
    constructor
    · simpa using h 1 0 0 0
    · simpa using h 0 1 0 0
  · rintro ⟨hc,hd⟩ x y u v
    rw [hc,hd]
    ring

/-!
The necessity argument uses only two basis probes. The converse verifies all data and predictions at once. This final example identifies the distinction between certifying one requested scientific output and reconstructing an entire physical state.
-/

end C28
end
