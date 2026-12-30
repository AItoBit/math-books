import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace C31

/-!
# First-Order Methods

Two algorithms ask for a gradient at the same point. One steps downhill. The other first remembers a direction in which a previous step succeeded. What can either one certify after a fixed number of calls? The answer depends on what the oracle promises and what we measure.

## How much can a history of gradients buy?

Take a one-dimensional quadratic of curvature L and start a unit distance from its minimizer. A gradient step of length 1/L lands exactly on the solution. Now use a convex function whose curvature is L close to the solution but whose derivative stays constant outside that region. The same nominal step can keep moving in one direction for a very long time. A proof that inspects only the quadratic may have found a strength of the algorithm or a weakness of its test set.

For this reason a recurring problem in this book is to construct a pair of witnesses. A potential function bounds the performance of an algorithm on every admissible objective. A particular objective and initial condition force the algorithm to pay a comparable cost. If the numbers disagree, either the analysis leaves slack or a more difficult example remains to be found. Much of modern first-order complexity theory is a search for both witnesses at once.

## Preparation and notation

This is C31. It assumes C17, Convex Analysis, and P3, Probability Theory. The principal setting is a finite-dimensional Euclidean space. We use the inner product and its norm unless a different geometry is specified. Recall the subgradient inequality, the normal cone, conditional expectation and the variance of a sum. The stochastic chapters always condition on the information available before drawing a fresh index. A random output index is a separate random variable.

Write L for a positive smoothness bound, μ for a strong convexity parameter and x⋆ for a minimizer when one exists. A gap is a function value minus the optimal value. A step η can have units of inverse curvature. A dimensionless step h corresponds to η equal to h/L. In the last part a schedule of length N describes N calls and the point after the final update, with the starting point indexed by zero.

## Reading paths

**Rates from inequalities.** Chapters 1–17 move from the oracle to the descent and averaging arguments. Keep a page with the three quantities distance, objective gap and gradient norm. Each comparison between two columns requires a hypothesis. Then work through the proximal and mirror inequalities in Chapters 18–27.

**Operators and constraints.** Chapters 28–34 treat splitting and saddle problems. When the algorithm returns an average, compute a gap for the average before attempting a claim about the last point. The two-step correction for a rotating vector field is an instructive example of why ordinary descent intuition can fail.

**Acceleration and complexity.** Chapters 35–51 start from polynomials on quadratic functions and continue through potentials, restart, errors and lower bounds. A nonlinear counterexample to a momentum method is especially useful before reading about the general oracle model.

**Frontier seminar.** The last part studies variance reduction, stationarity, performance estimation and long gradient steps. Try to reconstruct a one-step performance certificate without a semidefinite solver. Then compare a schedule that is strong at selected horizons with one required to perform well at every horizon. The final experiments use exact rational arithmetic and the reading guide distinguishes primary papers from the arguments developed in this volume.

## Checked components

The book can be read as a single Lean 4 module. A numbered result is followed by a mathematical argument and a statement specifying the portion checked in Lean. Some statements concern arbitrary lists or recurrence parameters. Others are exact numerical consequences of analytic assumptions. A cleared rational inequality is interpreted only when the sign and nonvanishing of each denominator have been justified. Natural subtraction in the code returns zero on a negative difference.

The separate Lean project imports the book and a supplementary proof library. The full analytic theory, including smooth interpolation, probabilistic oracle assumptions and the more recent lower-bound constructions, also uses results outside the formal development. The mathematical discussion states which guarantees depend on such inputs.
-/

/-!
# 1. What an oracle knows

A device accepts a point x and returns two readings. The first is a number f(x) and the second a vector g(x). If the function is differentiable and the second reading is its gradient we call this an exact first-order oracle. To predict the quality of a proposed method, specify a class of functions, an initial point, a budget of calls and an error criterion. The same observed vector can justify very different conclusions in two classes.

**Figure 1 · One call.** A rule proposes a point from the history. The oracle returns local data, which extend the history available for the next choice.

Throughout the opening examples a call supplies the actual value and derivative at the requested point in exact arithmetic. We assume neither an expression for f nor access to symbolic derivatives elsewhere. An algorithm told that f is a fixed known polynomial could determine its minimum without making any calls. Lower bounds based on indistinguishable histories require that such extra information has been excluded. Likewise a claim about every allowed starting point differs from a statement for a prescribed distribution of starting points.

## Indistinguishable readings

Consider two objectives on the real line. The first is x²/2−x and the second is 2x²−x. At zero both values are zero and both derivatives are minus one. The minimizers are one and one quarter, respectively. Both functions have derivative with Lipschitz constant at most four. A rule that returns a point after this one call must use the same output for both objectives when its internal randomness is fixed.

The two loss gaps at a proposed output x are (x−1)²/2 and 2(x−1/4)². The point one half makes both gaps one eighth. No other point does as well in the worst case. To see this, a first gap at most one eighth requires x in the interval from one half to three halves. A second gap at most one eighth requires x between zero and one half. Only the shared endpoint remains.

There is a second proof that also covers a randomized output. Weight the first gap twice as much as the second. The weighted average is (x−1/2)² plus one eighth. Taking expectations shows that the maximum of the two expected gaps is still at least one eighth, since a weighted average cannot exceed the maximum. The fixed output one half is optimal even among randomized rules for this particular observation problem. The location of the initial query was fixed at zero throughout.
-/

def ofmGapA (u v : Int) := 4*(u-v)^2
def ofmGapB (u v : Int) := (4*u-v)^2

/-!

**Proposition 1.1 · A one-call certificate.** At x equal to u/v with v nonzero, scale both gaps by eight times v². Twice the first scaled gap plus the second equals three times v² plus six times (2u−v)².

**Proof.** Substitute the two gap formulas. The resulting quadratic has leading coefficient twenty-four and is minimized when twice u equals v. Completing the square gives the identity, which remains polynomial even when v is zero.
-/

theorem ofmFirstQuery (u v : Int) :
    2*ofmGapA u v + ofmGapB u v =
    3*v^2+6*(2*u-v)^2 := by
  unfold ofmGapA ofmGapB
  grind

/-!

**Exercise 1.2 · Examine two plausible steps.** Starting from zero take a step against the observed derivative with step lengths one and one quarter. Find the larger gap for each and compare them with the balanced step one half.

**Solution.** Step one solves the first problem but incurs gap 9/8 on the second. Step one quarter solves the second but incurs 9/32 on the first. Step one half gives 1/8 on both. In common units of one part in 128 the three worst gaps are 144, 36 and 16.
-/

theorem ofmThreeSteps :
    max (ofmGapA 4 4) (ofmGapB 4 4) = 144 ∧
    max (ofmGapA 1 4) (ofmGapB 1 4) = 36 ∧
    max (ofmGapA 2 4) (ofmGapB 2 4) = 16 := by
  decide

/-!
## Information and cost

A deterministic first-order method chooses the next point from the previous queries and replies, together with side information declared in advance. A final output can be a queried point or a different point formed from this history. A statement about N updates may use N calls if each update consumes one gradient, yet evaluating the final gradient can require an additional call. Always check whether an error certificate is computable from the available history.

A finite sum of m losses illustrates a second ambiguity. Computing one full gradient by reading every summand uses m component gradients. If each component gradient updates only a few coordinates then even this count may be a poor measure of time. We will give rates in a specified oracle model and keep separate any assumptions about the cost of producing an answer.

**Lemma 1.3 · Count components.** A procedure using u complete passes over m terms and v batches of b component gradients has component cost um+vb, including repetitions. It fits in the budget of u+k complete passes exactly when vb ≤ km.

**Proof.** Expand the product (u+k)m and cancel the common charge um. The equality relies on counting every requested component with the same weight.
-/

theorem ofmCalls (u m v b k : Nat) :
    u*m+v*b ≤ (u+k)*m ↔ v*b ≤ k*m := by
  rw [Nat.add_mul]
  omega

/-!

**Exercise 1.4 · A change of units.** Replace f by cf for a positive scalar c. Determine how the step length in x−η∇f(x) must change to preserve the update, and how a target objective gap should change. Does the minimizer move?

**Solution.** The new gradient is multiplied by c. Dividing the old step length by c cancels that factor. The minimizer set is unchanged because the ordering of function values is unchanged, while each gap is multiplied by c. With the relation c times the new step equals the old step, the code checks equality of coordinate updates.
-/

theorem ofmUnits (x g c h k : Int) (a : c*k = h) :
    x-k*(c*g) = x-h*g := by
  rw [← a]
  grind

/-!
# 2. One supporting plane controls all points

Let f be a finite real-valued function on a Euclidean space. We call it convex when its value on every segment is at most the linear interpolation of the endpoint values. Unless otherwise specified the domain of a smooth function in these opening chapters is the whole space. Later a constraint set will limit the search. This distinction matters when an argument takes a step outside a feasible region.

**Figure 2 · The supporting line.** At the center the affine model touches a convex quadratic. At every other point the vertical separation is positive.

## From segments to gradients

Fix x and y and use the segment x+t(y−x) for 0 < t ≤ 1. Convexity bounds the difference quotient from x by f(y)−f(x). If f is differentiable, let t decrease to zero to obtain

f(y) ≥ f(x)+⟨∇f(x), y−x⟩.

Conversely suppose this inequality holds at every point. Apply it at the convex combination z = (1−t)x+ty with targets x and y. Multiply by their respective weights and add. The linear terms sum to zero, proving convexity. The converse proof only needs a vector supporting f at z. Such a vector is called a subgradient when its affine lower bound holds on the entire domain.

In the differentiable case a subgradient is unique. Test the supporting inequality along both positive and negative small displacements in any direction and use differentiability. The two directional inequalities force equality of the linear forms in every direction, identifying the subgradient with the gradient.

**Lemma 2.1 · Cancellation at a barycenter.** In one coordinate let nonnegative weights a and b satisfy (a+b)z = ax+by. The weighted linear displacements from z cancel for every slope g.

**Proof.** Factor out the slope and collect the two terms containing z. The remaining quantity is the barycenter equation with opposite signs on its sides. Sum over coordinates for the Euclidean version.
-/

theorem ofmBarycenter (a b x y z g : Int)
    (h : (a+b)*z = a*x+b*y) :
    a*(g*(x-z))+b*(g*(y-z)) = 0 := by
  calc
    _ = g*((a*x+b*y)-(a+b)*z) := by grind
    _ = 0 := by rw [h]; simp

/-!
## An oracle at a corner

For f(x) = |x|, every slope from minus one to one supports the function at zero. A slope greater than one fails at x equal to one. A slope below minus one fails at minus one. Conversely the two half-lines give exactly the two required inequalities. In particular the existence of a zero subgradient characterizes an unconstrained minimum, because the corresponding supporting inequality is f(y) ≥ f(x) for every y. An oracle allowed to return any one subgradient may still return one at this minimum.

**Exercise 2.2 · A misleading stopping rule.** A solver stops only if the oracle supplies a subgradient of norm at most one half. At the minimum of the absolute value can a valid oracle prevent stopping? Check the supporting inequality on every integer with slope one.

**Solution.** Yes. The affine function y at the origin never exceeds |y| and has slope one. In fact the oracle can return slopes of magnitude one at all points. A nonzero reported subgradient cannot by itself certify failure of optimality.
-/

theorem ofmCorner (y : Int) :
    y ≤ max y (-y) ∧ (2 : Int)*1 > 1 := by
  omega

/-!
## Monotonicity

Let g support f at x and let h support it at y. The discrepancy between f(y) and the lower model at x is nonnegative. So is the reverse discrepancy. Adding them yields ⟨g−h,x−y⟩ ≥ 0. This is monotonicity of the subgradient relation. It holds for every choice at either endpoint. It says very little about the size of the gradient difference when x and y are close, as the absolute value shows.

A support also yields a gap certificate when the domain is bounded. If x⋆ minimizes over a set C and a bound R on ‖x−x⋆‖ is known, then

f(x)−f(x⋆) ≤ ⟨g,x−x⋆⟩ ≤ R‖g‖.

This justifies a small-subgradient stopping test under a distance bound. The previous example concerns necessity. A sufficient stopping test need never trigger for an adversarial subgradient selection.

**Proposition 2.3 · Add two support inequalities.** If the scalar supporting conditions hold in both directions, the product of the two differences is nonnegative.

**Proof.** The two affine increments sum to the negative of the desired product. The changes in function value cancel. This argument treats the values and slopes as supplied data, with no need to evaluate f away from the queried points.
-/

theorem ofmMonotone (x y g h u v : Int)
    (a : u+g*(y-x) ≤ v) (b : v+h*(x-y) ≤ u) :
    0 ≤ (g-h)*(x-y) := by
  rw [show (g-h)*(x-y) = -g*(y-x)-h*(x-y) by grind,
    Int.neg_mul]
  omega

/-!

**Exercise 2.4 · An average from two queries.** Suppose u and v are upper bounds on gaps at x and y. For z equal to one third x plus two thirds y, bound its gap and decide whether a target of four is certified when u is eight and v is two.

**Solution.** Convexity gives three times the gap at z at most u+2v, equal to twelve in the example. This certifies four. An arbitrary nonconvex objective could violate the interpolation step even if both endpoint values were known exactly.
-/

theorem ofmAverage (u v g : Int)
    (h : 3*g ≤ u+2*v) (a : u ≤ 8) (b : v ≤ 2) :
    g ≤ 4 := by
  omega

/-!
# 3. A quadratic allowance for a linear model

Assume f is differentiable and its gradient is L-Lipschitz for some L positive. Thus the distance between gradients at x and y is at most L times the distance between x and y. This is the smoothness condition used in the following chapters. It allows a guarantee about a step using information at the starting point alone.

## Integrating one segment

For a displacement d consider the scalar function of time f(x+td) from zero to one. The gradient is continuous, so the fundamental theorem of calculus applies. Subtract the integral of the constant inner product ⟨∇f(x),d⟩. The remainder is the integral of

⟨∇f(x+td)−∇f(x),d⟩.

Its absolute value at time t is at most Lt‖d‖² by smoothness and Cauchy–Schwarz. Integrating gives a remainder in absolute value at most L‖d‖²/2. In particular

f(x+d) ≤ f(x)+⟨∇f(x),d⟩ + L‖d‖²/2.

This is the descent lemma. The name refers to what happens when d makes the right side smaller than the current objective. The estimate itself holds for uphill steps as well, and no convexity was needed. For convex f the lower supporting plane of Chapter 2 improves the lower estimate to a nonnegative remainder.

**Lemma 3.1 · A model with equality.** For a scalar quadratic with curvature L and any linear term, the doubled difference between the new value and its first-order prediction equals L times the squared displacement.

**Proof.** Expand the quadratic at x+d and subtract the value at x. The linear increment is the derivative Lx+b times d. The remaining term is Ld²/2. The formal identity uses twice the objective to keep all coefficients integral.
-/

theorem ofmQuadraticModel (L b x d : Int) :
    (L*(x+d)^2+2*b*(x+d))-(L*x^2+2*b*x) -
      2*(L*x+b)*d = L*d^2 := by
  grind

/-!
## A local test with a global use

Suppose the numerical value of L is unknown. For a proposed model curvature M positive, minimize the upper model as a function of d. Completing the square gives d = −∇f(x)/M. Test whether the actual function value there satisfies the upper estimate with M. If the test fails, double M and try again from the same x. Every M at least L passes, so an initial M₀ greater than zero terminates after at most the first k doublings for which 2ᵏM₀ ≥ L.

This test costs one gradient and one initial value at x plus as many trial function evaluations as there are attempts. If the first successful trial followed a failure, its M is less than 2L. Successful acceptance for one trial need not establish a global smoothness constant. It certifies the required local inequality for precisely that displacement.

**Exercise 3.2 · Trial counts.** Suppose L equals nineteen and M₀ equals three. What is the largest number of failed attempts? Give a smooth scalar objective where this number is reached from a nonstationary point.

**Solution.** Trial curvatures are three, six, twelve and twenty-four. At most three fail. For the scalar quadratic with curvature nineteen, the exact remainder exceeds the trial allowance whenever M is below nineteen and d is nonzero. All three smaller trials therefore fail.
-/

theorem ofmDoublings :
    3*2^2 < 19 ∧ 19 ≤ 3*2^3 ∧ 3*2^3 < 2*19 := by
  decide

/-!
## An error in the direction

Often the vector available to the algorithm is g+e, with g the true gradient and e an unknown error. Take d equal to −(g+e)/L. Substitution and expansion now give

f(x+d) ≤ f(x) − ‖g‖²/(2L) + ‖e‖²/(2L).

All mixed terms cancel at precisely this step length. If the error has norm at most a fraction θ of the true gradient norm, with θ below one, the guaranteed decrease is at least (1−θ²)‖g‖²/(2L). For an absolute error bound the conclusion becomes weaker near a stationary point. Even a perfectly known L cannot force descent there without more information about the error.

**Proposition 3.3 · An exact cancellation.** In each coordinate the doubled linear contribution at this step plus the quadratic allowance, scaled by L, equals the squared error minus the squared gradient.

**Proof.** The linear term contributes −2g(g+e) and the quadratic term adds (g+e)². The mixed products have equal magnitudes and opposite signs. Sum the identity over coordinates.
-/

theorem ofmNoiseModel (g e : Int) :
    -2*g*(g+e)+(g+e)^2 = e^2-g^2 := by
  grind

/-!

**Exercise 3.4 · Read the descent certificate.** The squared gradient is at least 25, the squared error at most nine and L equals four. Which positive decrease is guaranteed? What if the same bound on the error is available when the gradient vanishes?

**Solution.** The certified decrease is at least sixteen divided by eight, or two. At a stationary point the bound instead permits an increase up to nine eighths. A quadratic at its minimum with an error of length three attains this latter value.
-/

theorem ofmNoisyStep (u v G E : Int)
    (h : 8*(v-u) ≤ E-G) (a : 25 ≤ G) (b : E ≤ 9) :
    v ≤ u-2 := by
  omega

/-!
# 4. Curvature below as well as above

For a differentiable function on Euclidean space, call f μ-strongly convex with μ positive when every lower supporting plane can be raised by a quadratic bowl of curvature μ. Explicitly, with g = ∇f(x),

f(y) ≥ f(x) + ⟨g,y−x⟩ + μ‖y−x‖²/2.

Subtracting μ‖x‖²/2 from the objective gives an ordinary convex function. To verify this, take its proposed supporting plane and expand the difference of squared norms. The result is exactly the displayed inequality. This equivalence will allow a sharp contraction argument in Chapter 9.

## Existence and the distance to a solution

The lower model at any one point tends to positive infinity with the distance from that point. A minimizing sequence is therefore bounded. In finite dimensions it has a convergent subsequence and continuity gives a minimum. At a minimum x⋆ the gradient vanishes. The lower model at x⋆ then gives

μ‖x−x⋆‖²/2 ≤ f(x)−f(x⋆).

This proves uniqueness and turns an objective gap into a distance certificate. If the function is also L-smooth, the upper model at x⋆ bounds the same gap by L‖x−x⋆‖²/2. In positive dimension a nonzero displacement shows μ ≤ L. The ratio κ = L/μ is the condition number of these two bounds. Its value depends on the declared constants and on the norm.

**Lemma 4.1 · Compatibility of two models.** If a doubled gap lies between μD and LD for a positive squared distance D, then μ ≤ L.

**Proof.** Combine the comparisons and cancel the strictly positive D. Without positivity the same data would allow arbitrary curvature parameters at D equal to zero.
-/

theorem ofmCurvature (m L D G : Nat) (h : 0 < D)
    (low : m*D ≤ G) (high : G ≤ L*D) : m ≤ L :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans low high) h

/-!
## A computable upper bound on the gap

The lower model at x is minimized over y at x−g/μ. Its minimum is f(x)−‖g‖²/(2μ). Since f dominates the model everywhere, the optimum value is at least this minimum. We have shown

f(x)−f(x⋆) ≤ ‖g‖²/(2μ).

In contrast to a certificate using a distance to x⋆, the right side is available at the current query whenever μ is known. The descending upper model at step 1/L gives the reverse inequality ‖g‖²/(2L) ≤ f(x)−f(x⋆) for an L-smooth function having a global minimum, even without convexity. Together these comparisons bracket the unknown gap using one gradient norm.

**Proposition 4.2 · The supporting bowl.** Multiplying the doubled increment of a scalar lower quadratic model by its curvature and adding the squared slope gives a perfect square.

**Proof.** Expand (μd+g)² with d the displacement. This proves the lower bound by nonnegativity, with equality when μd+g vanishes. For several coordinates add the individual squares and use the vector displacement −g/μ.
-/

theorem ofmBowl (m d g : Int) :
    m*(2*g*d+m*d^2)+g^2 = (m*d+g)^2 := by
  grind

/-!

**Exercise 4.3 · How informative is one gradient?** The gradient norm is six, the lower curvature is two and the smoothness bound is eighteen. Find the allowed interval for the gap and construct two scalar quadratics realizing its endpoints at the same query with the same gradient and value.

**Solution.** The interval runs from one to nine. At the origin use objectives with common linear term 6x and no constant. Give one curvature eighteen and the other curvature two. Their minima occur at −1/3 and −3 with gaps one and nine, respectively. Each function satisfies the declared pair of bounds.
-/

theorem ofmGapInterval (G : Int) :
    (2*2*G ≤ 6^2 ∧ 6^2 ≤ 2*18*G) ↔
    1 ≤ G ∧ G ≤ 9 := by
  omega

/-!
## Perturbing the linear objective

Adding the two lower models for x and y gives strong monotonicity,

⟨∇f(x)−∇f(y), x−y⟩ ≥ μ‖x−y‖².

For any linear perturbation vector a the function f(x)−⟨a,x⟩ remains μ-strongly convex. Its unique minimum x(a) satisfies ∇f(x(a)) = a. Given another vector b, apply strong monotonicity to these two solutions and use Cauchy–Schwarz. Dividing by their distance when nonzero gives ‖x(a)−x(b)‖ ≤ ‖a−b‖/μ. Thus the inverse gradient map exists on the whole space under the assumptions here and its sensitivity is known.

**Exercise 4.4 · A sensitivity test.** Take f(x) = 3x²/2. Find x(a) and the absolute displacement when a changes from six to fifteen. Does the sensitivity bound with μ equal to three have slack?

**Solution.** The equation 3x = a gives x(a) = a/3. The points are two and five. Their distance is three, exactly a third of the change of the linear coefficient. The inverse bound cannot be improved over all such objectives.
-/

theorem ofmLinearShift (x y : Int) (a : 3*x = 6)
    (b : 3*y = 15) : x = 2 ∧ y = 5 ∧ 3*(y-x) = 15-6 := by
  omega

/-!
# 5. Descent before convexity

Consider a function with L-Lipschitz gradient on Euclidean space. Assume it is bounded below by a finite number B. A minimizer need not exist. Start with x₀ and take xₖ₊₁ = xₖ−ηgₖ, where gₖ is the gradient at xₖ and η is fixed and positive. Which step lengths guarantee progress even on a nonconvex objective?

## The descent window

Using the quadratic upper model of Chapter 3 gives

f(xₖ)−f(xₖ₊₁) ≥ η(1−Lη/2)‖gₖ‖².

The coefficient is positive for 0 < η < 2/L. Its maximum occurs at 1/L, where it equals 1/(2L). This step maximizes the guaranteed decrease based only on the local model. It need not minimize the objective on the actual search line.

At the boundary step 2/L take the scalar function Lx²/2. The next point is −x and the method oscillates at constant objective unless started at zero. Above this step the absolute multiplier exceeds one and the objective grows. Thus boundedness below and smoothness alone cannot enlarge the interval for a fixed universal step.

**Lemma 5.1 · Best coefficient of decrease.** In the normalized step variable t = Lη, the doubled decrease coefficient times L is 2t−t². Its deficit from one is (1−t)².

**Proof.** Expand the last square. The identity also holds after writing t as p/q and clearing q². It identifies the unique maximizing normalized step t equal to one for real choices.
-/

theorem ofmWindow (p q : Int) :
    q^2-(2*p*q-p^2) = (q-p)^2 := by
  grind

/-!

**Exercise 5.2 · A boundary orbit.** Take f(x) = 2x² and start at three. Compare the first two updates at steps one quarter, one half and three quarters.

**Solution.** The gradient is 4x, so the three multipliers are zero, minus one and minus two. The first orbit reaches zero immediately. The second visits minus three and returns. The third visits minus six and then twelve. Even the stable boundary orbit need not approach a stationary point.
-/

theorem ofmOscillation :
    let next := fun k x : Int => (1-k)*x
    next 1 3 = 0 ∧ next 2 3 = -3 ∧
    next 2 (next 2 3) = 3 ∧ next 3 (next 3 3) = 12 := by
  decide

/-!
## A finite guarantee

Take η = 1/L for n positive updates. Sum the decrease estimate. Consecutive values cancel, leaving

Σ ‖gₖ‖² ≤ 2L(f(x₀)−f(xₙ)) ≤ 2L(f(x₀)−B),

where the sum runs from zero through n−1 and the endpoint denotes the point after all n updates. The smallest squared norm among those n gradients is bounded by the right side divided by n. The corresponding iterate is already known if we retain the best measured gradient norm and its point. The point after the last update has not been queried by this procedure.

A uniformly chosen queried point has the same upper bound in expectation on its squared gradient norm. That fact alone gives no comparable bound for the last point without additional structure. For an infinite run the series of squared norms is bounded, so each gradient norm tends to zero. The points need not converge to a global minimizer. Even a stationary starting point could be a local maximum.
-/

def ofmCharge : List Nat → Nat
  | [] => 0
  | a :: xs => a+ofmCharge xs

/-!

**Proposition 5.3 · No long run of expensive gradients.** For a list of squared gradients all at least t, its length times t cannot exceed an upper bound on their sum.

**Proof.** By induction each entry contributes at least t. Apply the sum bound from the descent argument in the chosen common energy units. Contraposition certifies a small gradient once the length exceeds the energy budget divided by t.
-/

theorem ofmStationary (xs : List Nat) (t B : Nat)
    (h : ∀ x ∈ xs, t ≤ x) (p : ofmCharge xs ≤ B) :
    xs.length*t ≤ B := by
  apply Nat.le_trans _ p
  clear p
  induction xs with
  | nil => simp [ofmCharge]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,ofmCharge]
    have g := ih h.2
    omega

/-!
## Stationarity as a certificate

When L and a lower bound on the initial gap are all that is known, beware of which way the inequality points. A lower bound on f itself gives an upper bound on the gap. An observed feasible value gives an upper bound on the minimum and therefore only a lower bound on the gap. Using the latter in the iteration count could lead to premature termination.

**Exercise 5.4 · Norm or squared norm?** With L equal to ten and an initial objective at most twenty above a known lower bound, find the sufficient number of calls for a best gradient norm at most one tenth. Repeat for a best squared norm at most one tenth.

**Solution.** The sum budget is four hundred. A norm target one tenth gives a squared target one hundredth and requires forty thousand calls under the estimate. A squared target one tenth requires four thousand. Both budgets refer to the gradients at the queried points.
-/

theorem ofmTwoBudgets (n : Nat) :
    (100*(2*10*20) ≤ n ↔ 40000 ≤ n) ∧
    (10*(2*10*20) ≤ n ↔ 4000 ≤ n) := by
  omega

/-!
# 6. A distance that pays for suboptimality

Assume now that f is convex and L-smooth and attains its minimum at x⋆. Keep the step η = 1/L. Convexity allows the slope computed at one end of a long segment to control a gap across that segment. We can use this information without knowing the distance to the solution during the run.

## The three-point estimate

At a current point x write g = ∇f(x) and y = x−g/L. Let z be any comparison point. The smooth upper model at y and the convex lower model at z, both taken from x, give

f(y)−f(z) ≤ ⟨g,x−z⟩ − ‖g‖²/(2L).

Expand ‖y−z‖² using y−z = x−z−g/L. Substitution turns the right side into L/2 times the decrease from ‖x−z‖² to ‖y−z‖². Thus

2(f(y)−f(z)) ≤ L(‖x−z‖²−‖y−z‖²).

When z is a minimizer the left side is nonnegative, so each step decreases the squared distance to every minimizer unless the new point is already optimal and equality happens to hold. The important feature is the comparison with the function value at the new point. The available gradient was taken at the old point.

**Lemma 6.1 · An exact distance expansion.** For a scalar coordinate displacement from z equal to d and gradient coordinate g, the difference of L²d² and (Ld−g)² is 2Lgd−g².

**Proof.** Expand the second square, cancel equal terms and collect the cross product. Summing over all coordinates gives the distance identity used above after dividing by L².
-/

theorem ofmDistance (L d g : Int) :
    L^2*d^2-(L*d-g)^2 = 2*L*g*d-g^2 := by
  grind

/-!
## The ordinary rate

Write Fₖ for f(xₖ)−f(x⋆) and Dₖ for ‖xₖ−x⋆‖². Summing the three-point estimate over N updates bounds twice the sum of gaps at indices one through N by L times the drop from the initial squared distance to the final one. The objective is nonincreasing by Chapter 5, so each of these gaps is at least the gap at step N. With R an upper bound on the initial distance we conclude that the last gap is at most LR²/(2N).

The basic summation admits a more general form. Suppose an analysis supplies nonnegative charges cₖ and a potential Pₖ with Pₖ₊₁+cₖ ≤ Pₖ. Then the sum of the charges plus the last potential is bounded by the initial potential. No assumption on monotonicity of the charges is necessary for this step. Monotonicity or a separate selection rule enters when passing from the sum to a particular output.
-/

def ofmPrefix (c : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => ofmPrefix c n + c n

/-!

**Proposition 6.2 · Finite potential argument.** If every step pays a charge by a drop in potential, then at every finite horizon the partial sum of charges plus the terminal potential is bounded by the starting potential.

**Proof.** For zero steps the charge sum is empty. Given the assertion after n steps, replace the terminal potential there by a lower estimate equal to the next potential plus the next charge. This establishes the assertion after n+1 steps. The arithmetic even allows signed charges.
-/

theorem ofmTelescoping (P c : Nat → Int)
    (h : ∀ i, P (i+1)+c i ≤ P i) (n : Nat) :
    ofmPrefix c n + P n ≤ P 0 := by
  induction n with
  | zero => simp [ofmPrefix]
  | succ n ih =>
    rw [ofmPrefix]
    have k := h n
    omega

/-!

**Exercise 6.3 · A fixed final target.** Suppose every one of N charges is at least twice an integer G. The initial potential is at most B and the terminal potential at least zero. Deduce the bound on the final target. Which hypothesis fails if a stochastic method uses the gap at its last iterate for G?

**Solution.** Each charge pays at least 2G. Thus 2NG ≤ B. In a stochastic method the last point can be worse than earlier points because of noise. Using twice its gap as a common lower bound on the preceding gap charges would require a new argument. Here the hypothesis is stated directly as a step inequality with a constant charge.
-/

theorem ofmLastBound (P : Nat → Int) (n : Nat) (G B : Int)
    (h : ∀ i, P (i+1)+2*G ≤ P i) (a : P 0 ≤ B)
    (b : 0 ≤ P n) : (n : Int)*(2*G) ≤ B := by
  have k := ofmTelescoping P (fun _ => 2*G) h n
  have s : ofmPrefix (fun _ => 2*G) n = (n : Int)*(2*G) := by
    clear k b
    induction n with
    | zero => simp [ofmPrefix]
    | succ n ih =>
      rw [ofmPrefix,ih,Int.natCast_succ]
      grind
  rw [s] at k
  omega

/-!
## What the estimate discarded

The terminal distance, each difference between an earlier charge and the final gap, and each discrepancy in a supporting-plane inequality were discarded in obtaining the ordinary bound. To sharpen the constant we must decide which of these losses can actually be small at once. A function with a long almost-linear stretch makes consecutive gradients similar. Near a smooth minimum the gradient must instead taper to zero. The next two chapters quantify both behaviors.

**Exercise 6.4 · A quadratic diagnostic.** Take f(x) = x²/2 but use L = 2 in the iteration. Starting at one compute the first three gaps. How does the gap at step three compare with the bound using R = 1?

**Solution.** The iterates are successive powers of one half. The gaps after the first three steps are 1/8, 1/32 and 1/128. The ordinary upper estimate is 1/3. A single favorable quadratic need not predict the worst objective gap over all smooth convex functions.
-/

theorem ofmQuadraticGaps (n : Nat) :
    2*(2^n)^2 = 2*4^n ∧
    2*4^1 = 8 ∧ 2*4^2 = 32 ∧ 2*4^3 = 128 := by
  rw [← Nat.pow_mul,Nat.mul_comm n 2,Nat.pow_mul]
  simp

/-!
# 7. A price for changing gradients

The ordinary supporting estimate f(y) ≥ f(x)+⟨∇f(x),y−x⟩ pays no attention to the gradient at y. Smooth convex functions satisfy a stronger inequality. The missing term measures the squared difference of the two gradients. It is this term that will pay for a sharper convergence certificate.

## Subtract a supporting slope

Fix y, write h = ∇f(y), and define the shifted objective φ(z) = f(z)−⟨h,z⟩. It remains convex and L-smooth. Its gradient vanishes at y, so y is a global minimum of φ. Apply Chapter 3 to φ at x with step 1/L. The value achieved by this step is at least φ(y). Consequently

φ(x)−φ(y) ≥ ‖∇φ(x)‖²/(2L).

Substitution gives the two-point interpolation inequality

f(x)−f(y)−⟨∇f(y),x−y⟩ ≥ ‖∇f(x)−∇f(y)‖²/(2L).

It uses the domain assumption. The point reached by a step on φ need not lie on the segment joining the two observations. We have established a necessary inequality on pairs of oracle data. The question of whether a collection of data satisfying the inequalities can be realized by a single function is a further interpolation problem.

**Lemma 7.1 · Recover the two-point estimate.** Let u and v be the shifted values at x and y, and w the value after a descent step on the shifted function. If v ≤ w and 2Lw ≤ 2Lu−D for D the squared gradient difference, then D ≤ 2L(u−v).

**Proof.** Multiply the first inequality by 2L and compose it with the descent comparison. Moving the resulting terms gives the result. The sign of the scaling factor is essential.
-/

theorem ofmTwoPoint (u v w D L : Int) (l : 0 ≤ L)
    (a : v ≤ w) (b : 2*L*w ≤ 2*L*u-D) :
    D ≤ 2*L*(u-v) := by
  have k := Int.mul_le_mul_of_nonneg_left a
    (show 0 ≤ 2*L by omega)
  rw [Int.mul_sub]
  omega

/-!
## Cocoercivity

Write g = ∇f(x). Add the last inequality and its counterpart with x and y exchanged. The function values cancel and we obtain

⟨g−h,x−y⟩ ≥ ‖g−h‖²/L.

This property is called cocoercivity with constant 1/L. It implies monotonicity, and Cauchy–Schwarz recovers Lipschitz continuity. Expanding the distance between two gradient updates starting at x and y shows that for a step η in the interval from zero to 2/L, the update cannot increase that distance. More precisely the squared distance decreases by at least η(2/L−η)‖g−h‖². Choosing y at a minimum gives a distance estimate even for steps above 1/L.

**Proposition 7.2 · Consecutive gradients shrink.** Put y = x−g/L and h = ∇f(y). The inequality ‖g−h‖² ≤ ⟨g−h,g⟩ implies ‖h‖²+‖g−h‖² ≤ ‖g‖².

**Proof.** Write G and H for the squared norms of g and h, and C for their inner product. The hypothesis becomes G+H−2C ≤ G−C, so H ≤ C. Substituting this bound into the desired inequality proves it. The geometric hypothesis follows from cocoercivity.
-/

theorem ofmGradientDecay (G H C : Int)
    (a : G+H-2*C ≤ G-C) : H+(G+H-2*C) ≤ G := by
  omega

/-!
## Improve both parts of the ordinary argument

Apply the two-point inequality from x to the next iterate y, using the gradient h at y as the supporting slope. The displacement x−y equals g/L. Twice L times the decrease in objective is therefore at least

2⟨h,g⟩ + ‖g−h‖² = ‖g‖² + ‖h‖².

Also apply the two-point inequality with target x⋆ and supporting slope g at x. The gradient at x⋆ vanishes. Rearranging gives

2(f(x)−f(x⋆)) ≤ 2⟨g,x−x⋆⟩ − ‖g‖²/L.

Using the distance expansion of Chapter 6, the right side is L times the decrease in squared distance. The old argument charged the gap after the step. The new inequality can charge the gap before it. This shift gains one endpoint in the next summation.

**Exercise 7.3 · The stronger decrease.** Using the preceding formulas show that twice L times the objective decrease is at least twice the smaller squared gradient norm. At a step of length 1/L which endpoint supplies that smaller norm?

**Solution.** The sum of two numbers bounds twice the smaller. At this step the new gradient has smaller or equal norm by Proposition 7.2. In the formal check D is twice L times the decrease, C is the inner product and the squared gradient difference is nonnegative.
-/

theorem ofmDescentPair (G H C D : Int)
    (a : G+H-2*C ≤ G-C)
    (b : 2*C+(G+H-2*C) ≤ D) (s : 0 ≤ G+H-2*C) :
    2*H ≤ D := by
  omega

/-!

**Exercise 7.4 · A forbidden transcript.** A one-dimensional oracle claims f(0) = 0, g(0) = 0, f(1) = 1/4 and g(1) = 1. Can these data come from a convex function with L equal to one? Check the ordinary support tests before using the stronger test.

**Solution.** The zero support at zero permits any nonnegative value at one. The support at one predicts minus three quarters at zero, so it also passes. The squared gradient difference is one, forcing the increment from zero to be at least one half by the stronger inequality. The data fail that test. All three comparisons below use units of one quarter.
-/

theorem ofmImpossible :
    (0 : Int) ≤ 1 ∧ (1-4 : Int) ≤ 0 ∧
    ¬ (2 : Int) ≤ 1 := by
  decide

/-!
# 8. An exact worst-case constant

Take N gradient steps of length 1/L on a convex L-smooth function with a minimum x⋆. Suppose the initial distance to this point is at most R. The ordinary analysis yielded an upper bound LR²/(2N) on the final objective gap. We will prove the best possible bound for this algorithm and this error criterion,

**Figure 8 · Two kinds of curvature.** The derivative of the clipped quadratic is horizontal on either side of a central linear segment. Only that segment attains the smoothness bound.

LR²/(4N+2).

This is a result about the fixed step 1/L and the last iterate after N updates. It does not compare different step schedules or methods allowed to combine earlier gradients. We will first derive an upper bound that holds for every dimension and then produce a one-dimensional example attaining it.

## A normalization that keeps the constants small

Divide the function and its gradient by L. Now the smoothness constant is one, step lengths are one, and the iterates are unchanged. Use Fᵢ for the normalized gap, gᵢ for the normalized gradient and Dᵢ for the squared distance to x⋆. Write H for the squared norm of the last gradient, and use F and D without indices for the final gap and distance squared. The gradient g at the final point exists even if the algorithm never queried it.

By Chapter 7 the gradient norms are nonincreasing and the decrease from index i to i+1 is at least half the sum of the two squared gradient norms. Each such decrease is therefore at least H. Summing backward shows

Fᵢ ≥ F + (N−i)H.

On the other hand the change in squared distance at step i pays at least 2Fᵢ. Summing this inequality for i from zero through N−1 and keeping the terminal distance gives

R² ≥ D + 2NF + N(N+1)H.

The factor N(N+1) counts twice the triangular sum N+(N−1)+⋯+1. The first and last weights here reflect our ability to charge the gap at the point before each update.
-/

def ofmSlopeBill (F H : Int) : Nat → Int
  | 0 => 0
  | k+1 => ofmSlopeBill F H k + 2*(F+((k : Int)+1)*H)

/-!

**Lemma 8.1 · A triangular sum of improvements.** Charging twice each of F+H through F+NH gives 2NF+N(N+1)H.

**Proof.** With no updates there is no charge. Increasing the horizon by one adds twice F and twice the new horizon times H. The difference between two successive quadratic coefficients is exactly twice the new horizon. Here F and H are held fixed while adding terms of a finite sum.
-/

theorem ofmTriangle (F H : Int) (n : Nat) :
    ofmSlopeBill F H n = 2*(n : Int)*F+
      (n : Int)*(n+1 : Int)*H := by
  induction n with
  | zero => simp [ofmSlopeBill]
  | succ n ih =>
    rw [ofmSlopeBill,ih,Int.natCast_succ]
    grind

/-!
## The last gradient pays for the missing terms

Write d for the vector from x⋆ to the final point. The stronger support inequality of Chapter 7 at the last point says 2F ≤ 2⟨g,d⟩−H. Multiply by N+1 and compare the result with D+N(N+1)H. The difference between this latter expression and (N+1)(2⟨g,d⟩−H) is

‖d−(N+1)g‖².

It is nonnegative. Hence D+N(N+1)H ≥ 2(N+1)F. Add the remaining 2NF in the previous bound to obtain R² ≥ (4N+2)F. Restoring the objective scale supplies the claimed estimate. In particular the argument is valid for zero steps, reducing to the smooth upper model at the minimizer.

**Proposition 8.2 · The endpoint multiplier.** For a final normalized gradient coordinate g and displacement coordinate d, the algebraic slack from multiplying the endpoint comparison by n+1 is a square.

**Proof.** Expand the cross term and combine the two contributions of g squared. Their coefficients sum to (n+1)². This proves the identity coordinate by coordinate.
-/

theorem ofmEndpoint (n d g : Int) :
    d^2+n*(n+1)*g^2-(n+1)*(2*g*d-g^2) =
    (d-(n+1)*g)^2 := by
  grind

/-!

**Exercise 8.3 · Check a certificate from three supplied comparisons.** Let C be the last inner product. Starting only with the distance budget, the supporting inequality and the nonnegative endpoint slack, deduce the sharp estimate. Which scalar needs a sign hypothesis when multiplying the support estimate?

**Solution.** Multiply 2F ≤ 2C−H by n+1, which must be nonnegative. The endpoint slack lets us replace this product by at most D+n(n+1)H. The distance budget bounds this by R²−2nF. Move 2nF to the left. No sign conditions on the other supplied quantities are needed at this algebraic stage.
-/

theorem ofmExactBound (n F C D H B : Int)
    (hn : 0 ≤ n) (d : D+2*n*F+n*(n+1)*H ≤ B)
    (s : 2*F ≤ 2*C-H)
    (p : (n+1)*(2*C-H) ≤ D+n*(n+1)*H) :
    (4*n+2)*F ≤ B := by
  have k := Int.mul_le_mul_of_nonneg_left s
    (show 0 ≤ n+1 by omega)
  rw [show (4*n+2)*F = 2*n*F+(n+1)*(2*F) by grind]
  omega

/-!
## Construct an extremizer

Assume R positive and put a = R/(2N+1). In normalized units take the Huber function with derivative clipped to the interval from −a to a. In formulas the function is x²/2 on |x| ≤ a and a|x|−a²/2 elsewhere. These expressions agree in value and first derivative at both joins. The derivative is nondecreasing and 1-Lipschitz because it is the scalar projection of x onto an interval. Hence the function is convex and 1-smooth. It is minimized at zero.

Start at R. For the first N updates the gradient is a and the points are R−ia at index i, ending at (N+1)a. In particular they stay in the linear portion, allowing equality in the triangular estimate. At the endpoint the vector d equals (N+1)g, so the final square vanishes. The final value is (N+1/2)a², exactly R²/(4N+2). Multiplying the function by L finishes the construction. The location of the join depends on the chosen horizon.

**Exercise 8.4 · A numerical trajectory.** Take N equal to four, R equal to nine and L equal to three. Determine every query and the final gap. Then verify the general extremal gap identity in doubled normalized units.

**Solution.** The join is at one. The four queries are at nine, eight, seven and six, and the endpoint is five. The actual gradient is three throughout and the step length is one third. The final gap is three times four and one half, or 27/2. In general twice the normalized endpoint value is 2a(N+1)a−a². Multiplication by 2N+1 gives the initial distance squared.
-/

theorem ofmHuber (n a : Int) :
    (2*n+1)*(2*a*((n+1)*a)-a^2) = ((2*n+1)*a)^2 ∧
    (4*4+2 : Int)*27 = 2*3*9^2 := by
  grind

/-!
# 9. A contraction from two curvature bounds

Suppose again that f is L-smooth and μ-strongly convex, with 0 < μ ≤ L. The lower curvature supplies more information than an upper bound on the initial distance. It allows progress to be measured as a fraction of the remaining error. This changes both the convergence law and a reasonable choice of step.

## A direct argument in function values

At step length 1/L the decrease is at least ‖g‖²/(2L). By Chapter 4 this is at least μ/L times the current gap F. Therefore the new gap is at most (1−μ/L)F. Iterating gives the factor (1−μ/L) raised to N after N steps. The elementary inequality 1−t ≤ exp(−t) bounds this by exp(−N/κ), where κ = L/μ. A sufficient number of steps for reducing the initial gap by a factor ρ in (0,1) is the ceiling of κ log(1/ρ).

When L equals μ the upper and lower quadratic models agree at every displacement. The objective is a quadratic with constant Hessian μI, plus an affine function. The single step 1/L then solves the problem from every initial point. This case should be separated before dividing by L−μ.

**Proposition 9.1 · Pay a fixed fraction.** If the new gap U satisfies 2LU ≤ 2LF−G, and G is at least 2μF, then LU ≤ (L−μ)F. Here G represents the squared gradient norm.

**Proof.** Replace the subtracted quantity by its lower bound. Collect like terms and cancel the factor two. The estimate compares gaps directly and needs no norm conversion.
-/

theorem ofmLinearGap (L m F U G : Int)
    (d : 2*L*U ≤ 2*L*F-G) (s : 2*m*F ≤ G) :
    L*U ≤ (L-m)*F := by
  rw [Int.sub_mul]
  rw [Int.mul_assoc,Int.mul_assoc] at d
  rw [Int.mul_assoc] at s
  omega

/-!
## Use the whole sector of slopes

For L greater than μ consider φ(x) = f(x)−μ‖x‖²/2. This function is convex. Subtracting the same quadratic from the upper model shows that φ has an upper quadratic model with coefficient L−μ. The proof of Chapter 7 uses only such an upper model and convexity, so it applies directly. There is no need to infer the smaller constant from the triangle inequality on gradients, which would give L+μ.

Take points x,y and set d = x−y and h = ∇f(x)−∇f(y). The gradient difference of φ is h−μd. Cocoercivity for φ says

(L−μ)⟨h−μd,d⟩ ≥ ‖h−μd‖².

On expanding, this becomes (L+μ)⟨h,d⟩ ≥ ‖h‖²+Lμ‖d‖². This single inequality keeps the gradient difference and distance tied together. Combining separate lower and upper estimates on the inner product and the norm can lose that dependence.

**Lemma 9.2 · Expand the shifted inequality.** Write H for the squared norm of h, C for the inner product and D for the squared norm of d. The shifted cocoercivity condition implies the last comparison.

**Proof.** Open the product on the left and the square on the right. Both sides contain μ²D. The two mixed terms on the right and the one on the left combine into the sum of the two curvature constants multiplying C.
-/

theorem ofmSector (L m H C D : Int)
    (a : (L-m)*(C-m*D) ≥ H-2*m*C+m^2*D) :
    H+L*m*D ≤ (L+m)*C := by
  have k : (L-m)*(C-m*D)-(H-2*m*C+m^2*D) =
      (L+m)*C-(H+L*m*D) := by grind
  omega

/-!
## Choose a step to cancel a term

Take the step length 2/(L+μ). Multiply the squared distance after applying the update at both x and y by (L+μ)². It becomes

(L+μ)²‖d‖² − 4(L+μ)⟨h,d⟩ + 4‖h‖².

Apply the preceding comparison to the middle term. The last term cancels exactly, leaving at most (L−μ)²‖d‖². Thus the map contracts distances by the factor (L−μ)/(L+μ). Put y equal to the fixed point x⋆ to get a geometric bound after any number of steps. The objective gap is then bounded by L/2 times the resulting squared distance. If one converts the initial distance bound back into an initial objective gap using μ, an extra factor κ appears. A distance contraction and a relative function bound do not have identical prefactors.

**Exercise 9.3 · Check the cancellation.** Use the sector inequality alone to bound the expanded next squared distance after clearing denominators.

**Solution.** The lower estimate on (L+μ)C is multiplied by minus four, reversing its direction. The resulting norm terms cancel. The remaining scalar coefficient (L+μ)²−4Lμ equals (L−μ)².
-/

theorem ofmContract (L m H C D : Int)
    (s : H+L*m*D ≤ (L+m)*C) :
    (L+m)^2*D-4*((L+m)*C)+4*H ≤ (L-m)^2*D := by
  rw [show (L-m)^2*D = (L+m)^2*D-4*(L*m*D) by grind]
  omega

/-!

**Exercise 9.4 · Equal loss at opposite ends.** Compare the scalar quadratics of curvatures one and nine. Find the common step that minimizes the larger absolute error multiplier and compute the contraction after three steps.

**Solution.** The two signed multipliers are 1−η and 1−9η. At η equal to one fifth these are four fifths and minus four fifths. Any smaller step increases the first and any larger step makes the second more negative. Thus the worst distance ratio after three steps is 64/125. Clearing the common denominator proves the lower bound for every rational trial step p/q with q positive.
-/

theorem ofmBalance (p q : Int) :
    4*q ≤ 5*(q-p) ∨ 4*q ≤ 5*(9*p-q) := by
  omega

/-!
# 10. Exact line search can keep turning

Consider f(x) = xᵀAx/2−bᵀx with A symmetric positive definite. The gradient at x is Ax−b. In the eigenbasis of A a constant step η multiplies the error coordinate belonging to λ by 1−ηλ. After N steps the multiplier is the N-th power of this quantity. If different steps are used, the error multiplier is a polynomial in λ with one factor per step and value one at zero.

## A fixed quadratic and a whole class

For a known spectrum containing just the eigenvalues one and nine, steps one ninth and one in succession annihilate all coordinates. Neither step depends on the data vector b or on the initial point. This success would be misleading as a prediction for every quadratic with spectrum in the interval from one to nine. At eigenvalue five the same two-step polynomial equals minus sixteen ninths. One component of the error has grown. A polynomial small on a specified finite spectrum can be large in the gaps between those eigenvalues.

For all λ in a closed interval the absolute value of 1−ηλ is bounded by the maximum of its endpoint values, by convexity in λ. The balanced step of Chapter 9 is therefore the best constant step for the worst one-step contraction on this interval. Nonconstant steps and iterations that remember past directions allow different polynomials.
-/

def ofmTwoStep (l : Int) := (9-l)*(1-l)

/-!

**Example 10.1 · A hidden eigenvalue.** In units of one ninth the polynomial for the two proposed steps vanishes at one and nine but has absolute value greater than nine at five.

**Proof.** The first factor vanishes at nine, the second at one. At five the factors after clearing the denominator are four and minus four. This accounts for amplification at the missed eigenvalue.
-/

theorem ofmInterior :
    ofmTwoStep 1 = 0 ∧ ofmTwoStep 9 = 0 ∧
    ofmTwoStep 5 = -16 ∧ ofmTwoStep 5 < -9 := by
  decide

/-!
## Minimize along the gradient direction

At a nonstationary point write g = Ax−b. Restrict the objective to the line x−ηg. The result is f(x)−η‖g‖²+η²gᵀAg/2. Its unique minimum is at

η = ‖g‖²/(gᵀAg).

If the eigenvalues are between μ and L, the step lies between 1/L and 1/μ. The new gradient is g−ηAg and its inner product with g vanishes. Exact line search therefore forces successive gradients to be orthogonal. This does not imply that the third direction is new. Even in the plane it is possible to alternate forever between two perpendicular lines without ever reaching the minimum.

**Lemma 10.2 · Orthogonality after line search.** In a plane with diagonal curvatures a,b let the gradient be (u,v) and take the step p/q. If p times the curvature-weighted squared length equals q times the ordinary squared length then the old gradient is perpendicular to the next gradient.

**Proof.** Multiply the next gradient by q. Its coordinates become (q−pa)u and (q−pb)v. Their inner product with the original gradient is the difference of the two quantities assumed equal.
-/

theorem ofmLineOrthogonal (u v a b p q : Int)
    (h : p*(a*u^2+b*v^2) = q*(u^2+v^2)) :
    u*((q-p*a)*u)+v*((q-p*b)*v) = 0 := by
  calc
    _ = q*(u^2+v^2)-p*(a*u^2+b*v^2) := by grind
    _ = 0 := by rw [h]; simp

/-!
## A slow orbit with an optimal step every time

Take A diagonal with entries one and nine, b zero and the starting point (9,1). Its gradient is (9,9). The exact step is 162/810, equal to one fifth. At the next point the two signed coordinate multipliers are four fifths and minus four fifths. The magnitudes of the gradient coordinates are still equal. Since the formula for the exact step depends only on the squares of these coordinates, the next step is again one fifth. This persists at every iteration.

The gradient directions alternate between the lines of slopes one and minus one. The distance ratio is exactly four fifths per step. Both objective terms are multiplied by sixteen twenty-fifths, so this is also the objective ratio. A solver that is allowed exact minimization along each current negative gradient need not improve on the balanced fixed step for a particular initial configuration.

**Exercise 10.3 · Preserve the ratio.** Assume u and v have equal squares. Verify the one-fifth step condition without dividing and show that the new gradient coordinates still have equal squares.

**Solution.** Under the stated equality, the denominator of the step formula becomes ten times the common square and the numerator twice that square. For the next coordinates multiply by five before squaring. Both squares become sixteen times the same quantity. The test remains an identity at zero, where the actual algorithm would stop instead of dividing.
-/

theorem ofmSlowPair (u v : Int) (h : u^2 = v^2) :
    u^2+9*v^2 = 5*(u^2+v^2) ∧
    (4*u)^2 = (-4*v)^2 := by
  grind

/-!

**Exercise 10.4 · The price of each search.** Suppose a matrix-vector product costs one unit and dot products are charged separately. Starting with a known gradient, how many further matrix-vector products are needed to take k exact gradient line searches on a positive definite quadratic while carrying the gradient forward? Why is this accounting special to quadratics?

**Solution.** One product Ag gives the denominator and also the gradient update. Reusing it costs one product per step, for k products total. If the gradient is recomputed at every new point instead, the line search product and the new gradient product cost two per step. For a nonquadratic objective the gradient need not vary linearly along the line, so the same recurrence is unjustified. The integer comparison below includes a common initial product for the first gradient.
-/

theorem ofmReuse (k : Nat) :
    (1+2*k)-(1+k) = k ∧ 1+k ≤ 1+2*k := by
  omega

/-!
# 11. A projection remembers the normal direction

Let C be a nonempty closed convex subset of Euclidean space. Given a tentative point u outside the constraints, a natural repair is to choose the closest point of C. To analyze an algorithm we need more than the fact that this repair is small. We want an inequality comparing the repaired point with every feasible comparator.

**Figure 11 · A nearest point.** The residual points along the outward normal. Its inner product with any direction into the feasible set is nonpositive.

## Existence, uniqueness and a variational inequality

Minimize ‖u−z‖² over z in C. A minimizing sequence stays bounded because its distances to the fixed point u remain bounded. A convergent subsequence has a limit in C by closedness. Continuity shows that this limit attains the infimum. If p and q both minimize, the squared distance at their feasible midpoint is the average of their squared distances minus ‖p−q‖²/4. Distinct minimizers would give a strict improvement. Denote the unique minimizer by P(u).

Take p = P(u). For every z in C the segment from p to z remains feasible. The right derivative of the squared distance along this segment must be nonnegative at its initial point. This gives

⟨u−p,z−p⟩ ≤ 0.

Conversely any feasible p satisfying all these inequalities minimizes the distance. Expand ‖u−z‖² by adding u−p and p−z. Their inner product is nonnegative, so

‖p−z‖² + ‖u−p‖² ≤ ‖u−z‖².

The displacement discarded during projection can therefore be charged against the old distance to any feasible comparator. The vector u−p belongs to the outward normal cone, the set of vectors with nonpositive inner product against every feasible displacement from p.

**Lemma 11.1 · Midpoint improvement.** The squared distance identity for a midpoint can be expressed with integer coefficients after multiplying by four.

**Proof.** Write twice the displacement to the midpoint as 2u−p−q. Expanding its square and adding the squared difference of p and q leaves twice the sum of the two original squared distances. The vector statement follows upon adding coordinates.
-/

theorem ofmMidpoint (u p q : Int) :
    (2*u-p-q)^2+(p-q)^2 = 2*((u-p)^2+(u-q)^2) := by
  grind

/-!
## Compare two repairs

Let q = P(v). Test the normal inequality at p against q and the one at q against p. Adding gives

‖p−q‖² ≤ ⟨p−q,u−v⟩.

This property is called firm nonexpansiveness. By Cauchy–Schwarz it implies ‖P(u)−P(v)‖ ≤ ‖u−v‖ after handling p = q separately. It also controls the rejected displacements. Their difference is (u−v)−(p−q). Expand its squared length and use the firm estimate to see that the sum of this square and ‖p−q‖² is at most ‖u−v‖².

**Proposition 11.2 · Retain the rejected displacement.** Write A for the squared distance between inputs, B for that between projections and C for the inner product of the two differences. Under B ≤ C the two output squares sum to at most A.

**Proof.** The rejected squared distance is A+B−2C. Adding B gives A+2(B−C), which cannot exceed A. This requires no smoothness assumptions on an objective.
-/

theorem ofmFirm (A B C : Int) (h : B ≤ C) :
    B+(A+B-2*C) ≤ A := by
  omega

/-!
## Projection onto a half-space

Let a be a nonzero vector and C the half-space ⟨a,z⟩ ≤ b. A point u in C projects to itself. For a point outside, put t = (⟨a,u⟩−b)/‖a‖². Then p = u−ta lies on the boundary, and the rejected vector ta has nonpositive inner product with z−p for every feasible z. The variational inequality proves the formula. Computing this projection needs only an inner product, a known squared length and a scaled vector subtraction.

**Exercise 11.3 · A sloping boundary.** Project (4,3) onto the half-space with first coordinate plus twice the second at most five. Compute the squared length of the rejected vector and test the inequality against the origin.

**Solution.** The normal vector (1,2) has squared length five. The violation is five, so t is one and the projection is (3,1). Its squared distance to zero is ten. Adding the rejected square five gives fifteen, bounded by the old squared distance twenty-five. The strict slack reflects an interior comparator.
-/

theorem ofmHalfspace :
    (4+2*3 : Int)-5 = 1^2+2^2 ∧
    (3+2*1 : Int) = 5 ∧
    (3^2+1^2 : Int)+(1^2+2^2) < 4^2+3^2 := by
  decide

/-!

**Exercise 11.4 · Why closedness matters.** For the open ray x > 0 find the infimum of the distance from −1. Prove that no candidate on the ray realizes it, using the point halfway from that candidate to zero.

**Solution.** The distance at x is 1+x, approaching one as x decreases to zero. Replacing x by x/2 leaves the ray feasible and strictly decreases the distance. In integer units the inequality can be cleared of the factor two. Without closedness a closest point iteration can be undefined at its first repair.
-/

theorem ofmOpenRay (x : Int) (h : 0 < x) :
    0 < x ∧ 2+x < 2*(1+x) := by
  omega

/-!
# 12. A subgradient can point uphill

Consider the absolute value at a positive point x. A subgradient step with length η sends it to x−η. When η is greater than twice x the objective increases. With η fixed and x strictly between zero and η the next step brings it back, since the derivative has changed sign. The algorithm may cross the optimum repeatedly without improving the best point already seen.

## Use distance instead of function decrease

Let C be a nonempty closed convex set. For t starting at one, choose xₜ in C and obtain a supporting vector gₜ for a convex function fₜ at xₜ. Take the next point by projecting xₜ−ηgₜ onto C, using a constant step η positive. The functions can vary with t. Our comparison point z must be one and the same member of C for all rounds.

Write Dₜ = ‖xₜ−z‖². The projection inequality of Chapter 11 and a square expansion imply

Dₜ₊₁ ≤ Dₜ − 2η⟨gₜ,xₜ−z⟩ + η²‖gₜ‖².

Convexity bounds fₜ(xₜ)−fₜ(z) above by the inner product. Thus twice η times this loss difference is at most the drop in D plus η²‖gₜ‖². Neither the loss difference nor the drop needs to be positive. Retaining signed quantities is essential for changing objectives.

**Lemma 12.1 · A step pays a comparison.** Suppose the projected step gives the distance inequality above with C denoting the inner product and G the squared gradient norm. If the loss difference F is at most C, the step gives the claimed upper bound on 2ηF.

**Proof.** Multiply F ≤ C by the nonnegative number 2η. Rearrange the distance inequality and combine the two estimates. The checked expression uses integers in common units.
-/

theorem ofmRegretStep (D U C F G t : Int)
    (p : 0 ≤ t) (a : U ≤ D-2*t*C+t^2*G) (b : F ≤ C) :
    2*t*F ≤ D-U+t^2*G := by
  have h := Int.mul_le_mul_of_nonneg_left b
    (show 0 ≤ 2*t by omega)
  omega

/-!
## Regret and optimization

Sum through T rounds and drop the final nonnegative distance. The sum of fₜ(xₜ)−fₜ(z) is the regret relative to the fixed comparator z. If the initial distance to z is at most R and the subgradients have norm at most G then the regret is at most

R²/(2η) + ηTG²/2.

This bound holds for each comparator with the stated initial bound, even if we select that comparator after seeing the losses. The proof made no assumption about their generation. To compete with the best fixed point on a bounded set we may take R equal to the diameter.

When fₜ is always the same function f and z is a minimizer, each term is an objective gap. Convexity makes the gap at the average of the T query points no larger than the average gap. This is a feasible average because C is convex. In the nonstationary setting there need not be a single function whose gap at that average is controlled. The returned object and its certificate differ in the two applications.

**Exercise 12.2 · Balance the charges.** Suppose R and G are positive and the horizon T is given. Choose η minimizing the regret bound. What is the resulting gap bound for one fixed objective?

**Solution.** The two charges balance at η = R/(G√T). Their sum is RG√T, giving average gap at most RG/√T. Completing the square shows no other positive step gives a smaller value in this bound. For a square horizon T = k² the following inequality is encoded as an exact slack identity after multiplying by twice the step.
-/

theorem ofmBalanced (R G k t : Int) :
    R^2+t^2*k^2*G^2-2*t*R*G*k = (R-t*G*k)^2 := by
  grind

/-!
## Lower than zero

Regret relative to the best fixed comparator can be negative. The learner is allowed to change points, so some sequences of choices beat every fixed point. This observation explains why the telescoping inequality was proved for signed charges. It also warns against interpreting an online regret estimate as an estimate of a distance traveled.

**Example 12.3 · Better than every fixed point.** On the interval from minus one to one take losses f₁(x) = x and f₂(x) = −x. Every fixed point incurs cumulative loss zero. The sequence of actions minus one then one incurs cumulative loss minus two.

**Proof.** Add the two losses at the same point and observe cancellation. At the chosen endpoints both individual losses equal minus one. This example compares allowable action sequences and makes no claim that an online method predicts the second loss.
-/

theorem ofmNegative (z : Int) :
    z+(-z) = 0 ∧ (-1 : Int)+(-1) < z+(-z) := by
  omega

/-!

**Exercise 12.4 · Last or average?** On the absolute value objective take x₁ equal to one and step four with no constraints. Compute four query points, their mean and the last objective value. Which output happens to minimize the objective over the four observed points? Does averaging here reach the optimum?

**Solution.** The points are 1,−3,1,−3. Their average is −1 and the last objective is three. The first and third queries give the smallest observed value one. Averaging ties their value but misses the optimum zero. A constant step can leave an error floor even for the average.
-/

theorem ofmCornerOrbit :
    (1-4 : Int) = -3 ∧ (-3+4 : Int) = 1 ∧
    (1-3+1-3 : Int) = 4*(-1) ∧
    max (-3 : Int) 3 > max (-1 : Int) 1 := by
  decide

/-!
# 13. Choose the step without a horizon

The tuned subgradient method in Chapter 12 presupposes a norm bound and the final number of rounds. In a stream of observations the horizon may be unknown and the largest gradients may be rare. We will choose each step length from the squared norms already observed, including that of the current gradient. This choice has different consequences for a deterministic regret proof and for a stochastic expectation argument.

## The changing price of distance

Let C have finite positive diameter R. For any fixed z in C let Dₜ again denote the squared distance to z. Take positive nonincreasing step lengths ηₜ and apply the projected subgradient estimate. Dividing each round by its own step gives

2(fₜ(xₜ)−fₜ(z)) ≤ (Dₜ−Dₜ₊₁)/ηₜ + ηₜ‖gₜ‖².

The first term no longer telescopes directly. Write aₜ = 1/ηₜ. Collect coefficients of each squared distance in the sum through T. We obtain a₁D₁ plus the sum from t equal to two through T of (aₜ−aₜ₋₁)Dₜ, minus a final term aₜDₜ₊₁ evaluated at T. The differences aₜ−aₜ₋₁ are nonnegative. Replacing the distances in the positive terms by R² and dropping the final subtraction bounds the sum by a last price times R², or R²/η at the final round.

This use of a diameter bound is more demanding than knowing the initial distance to z. With a fixed step only the initial squared distance needed an upper bound. With the varying price, every increase in the price charges the current squared distance.

**Lemma 13.1 · A change of price.** If the old price a is at most b and the present distance squared D is at most M, changing the price on D costs at most (b−a)M.

**Proof.** Both prices multiply the same distance. Subtracting their charges gives (b−a)D. The nonnegative multiplier allows the comparison with M. The same inequality is added at each change of price.
-/

theorem ofmPrice (a b D M : Int) (h : a ≤ b) (k : D ≤ M) :
    b*D-a*D ≤ (b-a)*M := by
  rw [← Int.sub_mul]
  exact Int.mul_le_mul_of_nonneg_left k (by omega)

/-!
## Use the energy already spent

Let Sₜ = s² + Σ ‖gᵢ‖² through the current round with a positive initial scale s, and set ηₜ = R/√Sₜ. Then the distance charge is at most R√S at the last round. To bound the other term write b = √Sₜ and a = √Sₜ₋₁, so that ‖gₜ‖² = b²−a². The equality

(b²−a²)/b = (b−a)(1+a/b)

shows that the charge ηₜ‖gₜ‖² is at most 2R(b−a). The sum therefore costs at most 2R times the increase of the square root of S. Putting the estimates together gives

regret ≤ (3R/2)√S at the last round − Rs.

In this expression the final square root means √(s² + Σ ‖gᵢ‖²). The subtraction prevents the initial reserve from being counted twice. The estimate holds simultaneously for all finite prefixes of any sequence satisfying the individual supporting inequalities. Taking a deterministic horizon afterward requires no further argument.

**Proposition 13.2 · Pay the square-root increment.** For b at least a the difference between twice b times the increment b−a and the energy increment b²−a² is a square.

**Proof.** Expanding gives b²−2ab+a². Nonnegativity proves the displayed upper estimate after division by positive b. The slack is small compared with the energy increment when a and b are close.
-/

theorem ofmRootCost (a b : Int) :
    2*b*(b-a)-(b^2-a^2) = (b-a)^2 := by
  grind

/-!

**Exercise 13.3 · A rare large update.** For one hundred rounds the gradient norms are one except for a single norm equal to fifty. Use R and s equal to one. Compare the adaptive upper bound with the bound obtained from the best constant step using only the maximum norm.

**Solution.** The final S is 1+99+2500 = 2600, less than 51². The adaptive regret bound is strictly below 75.5. Using G equal to fifty and T equal to one hundred gives 500 for the tuned maximum-norm bound. This is a comparison of guarantees. The best constant step with prior knowledge of the full sum of squared norms could also use that finer information.
-/

theorem ofmSpike :
    1+99+50^2 = 2600 ∧ 2600 < 51^2 ∧
    3*51-2 = 151 ∧ 151 < 2*(50*10) := by
  decide

/-!
## A zero initial reserve

One may take s equal to zero by explicitly leaving x unchanged whenever all gradients observed so far are zero. In those rounds the supporting inequality already shows fₜ(xₜ) ≤ fₜ(z). Start the positive-price argument with the first nonzero gradient, taking the preceding square root to be zero. If no such gradient occurs, the regret is nonpositive. This convention also restores exact invariance of the displacement under a common positive rescaling of every loss.

**Exercise 13.4 · Check units at a restart.** Suppose a computation changes objective units by multiplying every gradient by c positive. How should a positive reserve s be changed to keep the same updates? What if earlier measured gradients are still stored in the old units?

**Solution.** Scale s by c and multiply the entire stored energy by c², including past squared norms. The new square root then scales by c and the new step length is divided by c, exactly compensating the gradient change. Recomputing only the new gradient in different units while leaving the accumulated sum unchanged mixes two incompatible scales.
-/

theorem ofmEnergyUnits (s u c : Int) :
    (c*s)^2+c^2*u = c^2*(s^2+u) := by
  grind

/-!
# 14. A stochastic oracle is a conditional promise

Consider a fixed convex objective f on a closed convex set C. The query xₜ may depend on every earlier random answer. We need an oracle guarantee that remains meaningful after this choice. Write Hₜ for the information available immediately before drawing the next answer, including any randomness already used to select xₜ. In probabilistic terms Hₜ is a sigma algebra and xₜ is measurable with respect to it.

**Figure 14 · Before the next draw.** The new seed is fresh given the past. The current query is already fixed when that seed is drawn.

## The mean used in a proof

Let Gₜ be the random vector returned. Assume a conditional mean gₜ = E(Gₜ given Hₜ) that is almost surely a subgradient of f at xₜ. Assume also a finite conditional second moment, with global integrability whenever taking unconditional expectations. In the differentiable case this gives the familiar unbiased gradient model. Write ξₜ = Gₜ−gₜ. The conditional mean of ξₜ vanishes. For any fixed comparator z and integrable products,

E(⟨ξₜ,xₜ−z⟩ given Hₜ) = 0.

The reason is that the displacement is known before the answer. Replacing xₜ by the updated point generally breaks this identity, since the update depends on Gₜ. The same warning applies to a data-dependent comparator chosen using the errors themselves.

A simple violation of the model uses one random sign ξ chosen at the start and added to every future gradient. Each occurrence of ξ has marginal mean zero, but after a first response revealing the sign, its conditional mean is the sign itself. Repeated calls then carry a persistent bias relative to the history.

**Example 14.1 · A centered error meets its own history.** Let the past query be the sign observed in a previous round. With a repeated sign, the expected product of current error and query is one. With an independent new sign the expected product is zero.

**Proof.** In the repeated experiment the product is the square of a sign on both outcomes. In the independent experiment there are two equal-sign outcomes and two opposite-sign outcomes. The formal calculation takes sums before dividing by the population sizes.
-/

theorem ofmHistory :
    (1 : Int)+(-1) = 0 ∧ 1*1+(-1 : Int)*(-1) = 2 ∧
    1*1+1*(-1 : Int)+(-1)*1+(-1)*(-1) = 0 := by
  decide

/-!
## Second moment and variance

Expanding the squared norm of gₜ+ξₜ shows that its conditional expectation equals ‖gₜ‖² plus the conditional variance E(‖ξₜ‖² given Hₜ). The mixed term vanishes by the same measurability argument. A bound on the variance by itself can hold even when ‖gₜ‖ is large. If an analysis uses a bound on the second moment of the oracle answer, it must control both terms.

For example take the scalar objective x²/2. An oracle returning x plus an independent fair sign has conditional variance one everywhere, while the conditional second moment is x²+1. No uniform second moment bound holds on the whole line. On the interval from −R to R the bound R²+1 works.

**Lemma 14.2 · A two-point noise law.** An equal mixture of g+a and g−a has second moment g²+a² and variance a².

**Proof.** The two deviations from the mean g are a and minus a. Expand their squares and the two uncentered squares and average. The doubled formulas hold without division.
-/

theorem ofmVariance (g a : Int) :
    (g+a)^2+(g-a)^2 = 2*(g^2+a^2) ∧
    ((g+a)-g)^2+((g-a)-g)^2 = 2*a^2 := by
  grind

/-!
## Small batches and finite populations

At a fixed query draw B conditionally independent answers with the same conditional mean and conditional variance at most σ². Their average remains unbiased. The squared norm of the sum of the B centered errors has conditional expectation at most Bσ², since all cross terms vanish by conditional independence. Dividing by B² gives variance at most σ²/B. This assumption is usually justified by independent sampling with replacement from a data set. It should be reconsidered when batch elements share preprocessing noise.

For a finite population of m vectors with mean g, let vᵢ denote the centered deviations and V their average squared norm. For m at least two the sum of inner products over ordered pairs of distinct indices is minus the sum of squared lengths, by expanding the squared norm of Σ vᵢ = 0. Thus the expected inner product of two distinct uniformly sampled deviations is −V/(m−1). In a uniform batch of B distinct indices with 1 ≤ B ≤ m, the exact variance of the mean is

(V/B) (m−B)/(m−1).

This calculation conditions on the whole population at the current query. If an epoch algorithm uses the remaining terms of an earlier random permutation at a new iterate, those terms are generally no longer a fresh uniform sample of all indices conditional on the history.

**Exercise 14.3 · A finite population correction.** Take m equal to ten and B equal to four. What fraction of the single-draw variance remains under sampling without replacement? Compare with replacement. Check the formula for B equal to m.

**Solution.** The fraction is six divided by thirty-six, or one sixth. With replacement it is one quarter. At a full batch the correction vanishes because each population member appears exactly once. The calculation below also checks the symbolic coefficient from B diagonal and B(B−1) off-diagonal terms.
-/

theorem ofmFiniteBatch (B m : Int) :
    B*(m-1)-B*(B-1) = B*(m-B) ∧
    (6*(10-4) : Int) = 4*(10-1) ∧
    m*(m-m) = 0 := by
  grind

/-!

**Exercise 14.4 · Selecting the step after seeing the error.** Suppose a query is at a stationary point and the stochastic gradient is a fair sign. Choose step one on the positive sign and step two on the negative sign. What is the expected displacement of the unprojected update?

**Solution.** The two updates give displacements minus one and two. Their mean is one half. The step multiplied the error before averaging and depended on that error. Consequently one cannot simply pull this step outside a conditional expectation. Chapter 13 used a deterministic regret inequality and did not need this operation.
-/

theorem ofmAfterDraw :
    (1 : Int)+(-1) = 0 ∧ -(1*1 : Int)-2*(-1) = 1 := by
  decide

/-!
# 15. Which stochastic iterate should we return?

Keep the stochastic oracle of Chapter 14. Assume a minimizer x⋆ of f over C exists and start from a fixed feasible point within distance R of it. Suppose that the conditional second moment of each answer is at most G². Take the projected step using Gₜ and a deterministic positive step length ηₜ. The iterates need not stay in a bounded set, but at every fixed finite horizon the distance to x⋆ has finite second moment by the projection inequality and the second moment bound.

## Condition first, then telescope

For one round expand the squared distance from the tentative new point to x⋆ and bound the projected distance by this quantity. The linear term contains the inner product of Gₜ with xₜ−x⋆. Condition on Hₜ and replace Gₜ in that term by the supporting vector gₜ. In the last term use the conditional second moment bound.

Take unconditional expectations and denote the resulting expected squared distances and expected gaps by Dₜ and Fₜ. The supporting inequality then gives

2ηₜFₜ ≤ Dₜ−Dₜ₊₁ + ηₜ²G².

An example explains how the conditional proof tolerates dependent step histories. Suppose the answer error is equally likely to be a positive or a negative coordinate vector, with the coordinate itself selected from the history. Each coordinate could be visited at times strongly correlated with earlier observations. The error vector nevertheless has conditional mean zero and conditional squared norm one. The inner product term disappears upon averaging over its fresh sign. A new independent direction at every step would impose a stronger requirement than this calculation uses.

This calculation uses x⋆ as a fixed comparison point. The objective gap has a finite first moment because it is bounded by a subgradient norm times the distance. The norm of the conditional mean is at most G by conditional Jensen. With a constant step through T rounds we can now apply Chapter 12 to the expected quantities. For R and G positive, step R/(G√T) gives an expected gap at most RG/√T at the average of the T queried points.

Convexity was applied to the actual random points on each sample path before taking the expectation. A random index chosen uniformly and independently returns the same upper bound in expectation by direct averaging over the index. Choosing the smallest observed noisy function value would require a separate analysis of the selection rule.

**Proposition 15.1 · A probabilistic conversion.** Suppose a nonnegative returned gap has expectation at most B. For a threshold a positive the probability of reaching or exceeding a is at most B/a. In the uniform finite case with n outcomes and k large gaps the cleared bound is ka ≤ nB.

**Proof.** Every large outcome costs at least a towards the total, and other outcomes contribute nonnegative gaps. Compare that partial charge with the sum over all outcomes. The same indicator argument gives the expectation version. The formal check isolates the finite comparison once the two sum bounds have been supplied.
-/

theorem ofmConfidence (k n a B total : Nat)
    (h : k*a ≤ total) (b : total ≤ n*B) :
    k*a ≤ n*B := Nat.le_trans h b

/-!
## Strong convexity and nonuniform weights

Assume in addition that each conditional supporting vector obeys the lower model with curvature μ positive at the comparator x⋆. For example this follows for a differentiable μ-strongly convex objective. We get the improvement

2ηₜFₜ ≤ (1−μηₜ)Dₜ−Dₜ₊₁ + ηₜ²G².

Choose ηₜ = 2/(μ(t+1)) with t starting at one. Divide by twice the step and multiply by t. The result is

tFₜ ≤ (μ/4)(t(t−1)Dₜ−t(t+1)Dₜ₊₁) + (G²/μ)t/(t+1).

At the first round the old distance has coefficient zero. At all later rounds its coefficient exactly cancels the previous negative term. Dropping the terminal negative distance and using t/(t+1) ≤ 1 gives a bound TG²/μ on the sum of the weighted expected gaps.

**Lemma 15.2 · Adjacent coefficients match.** When weights grow as the round number and the step is chosen as above, the coefficient t(t+1) paid at round t equals the initial coefficient of round t+1. The initial coefficient at one vanishes.

**Proof.** Replace t by t+1 in the polynomial t(t−1). Subtraction inside the second factor leaves t. Commuting the two factors proves equality. The calculation also records the difference of consecutive initial coefficients.
-/

theorem ofmWeightMatch (t : Int) :
    t*(t+1) = (t+1)*((t+1)-1) ∧
    (1 : Int)*(1-1) = 0 ∧ t*(t+1)-t*(t-1) = 2*t := by
  grind

/-!
## Normalize the output

Return the weighted average of the T query points with weights one through T. Their sum is T(T+1)/2. By convexity and the preceding estimate, the expected gap is at most

2G²/(μ(T+1)).

It is possible to maintain this output without retaining the entire trajectory. At round t add the current point with fraction 2/(t+1) and retain the previous average with fraction (t−1)/(t+1). The retained fraction is zero at the first round. This is an update of the reported answer. The next oracle query still follows the projected stochastic step.

**Exercise 15.3 · Keep one accumulator.** Before appending the next point, suppose the old weighted sum in one coordinate is t(t−1)/2 times its old average. Derive the formula for the new average and check it at t equal to three.

**Solution.** Add t copies of the new coordinate and divide by t(t+1)/2. The coefficients become (t−1)/(t+1) and 2/(t+1). At t equal to three the previous and current entries receive equal fractions. This is correct because the old total weight was three and the added weight is also three.
-/

theorem ofmAccumulator (t x y : Int) :
    t*(t-1)*x+2*t*y = t*((t-1)*x+2*y) ∧
    (3-1 : Int) = 2 := by
  grind

/-!

**Exercise 15.4 · Read an expectation honestly.** Let G equal three and μ equal two. Find the first T for which the weighted expected gap bound is at most one hundredth. Using only the nonnegative-gap probability conversion, how many rounds suffice to make the probability of gap at least one tenth at most one hundredth?

**Solution.** The bound is 9/(T+1). For the first target we require T+1 at least nine hundred. For the second target the expected gap must be at most one thousandth under this conversion, so T+1 at least nine thousand suffices. These counts are distinct from a statement which would control every prefix of a single run with high probability.
-/

theorem ofmTwoTargets (T : Nat) :
    (9*100 ≤ T+1 ↔ 899 ≤ T) ∧
    (9*1000 ≤ T+1 ↔ 8999 ≤ T) := by
  omega

/-!
# 16. Smooth stochastic descent and a noise floor

We now drop convexity and instead use smoothness. Assume a differentiable L-smooth function on the full Euclidean space with lower bound B. At each history the oracle mean is the gradient gₜ and the conditional variance is at most σ². For a fixed positive step η the next point is xₜ−ηGₜ. We will measure the squared gradient norm at a specified random output. All expectations below are finite for a fixed starting point and a finite number of rounds. Indeed the Lipschitz gradient grows at most linearly in distance from a fixed origin, the second moments of the iterates propagate by induction, and the objective has at most quadratic absolute growth by the two-sided model.

## The one-step comparison

Apply the quadratic upper estimate with the random displacement −ηGₜ. The conditional mean of the linear term is −η‖gₜ‖². The quadratic term has conditional expectation at most Lη² times (‖gₜ‖²+σ²)/2. Hence the conditional expected decrease is at least

η(1−Lη/2)‖gₜ‖² − Lη²σ²/2.

When η ≤ 1/L the coefficient of the gradient term is at least η/2. Sum the unconditional inequalities through T updates and use the lower bound B. Write Δ = f(x₁)−B. If J is uniform on the T query indices and independent of the run, we obtain

E ‖∇f(xⱼ)‖² ≤ 2Δ/(ηT) + Lησ²,

where xⱼ denotes the point at the selected index. The first term decreases with the horizon. The second is a fixed allowance for the noise if η is held constant. An upper bound containing such an allowance does not by itself prove that an error floor is unavoidable. We will construct an exact example below.

**Lemma 16.1 · Separate signal and noise.** Let a represent the normalized step Lη and let H be a squared gradient norm. For 0 ≤ a ≤ 1, twice the normalized decrease (2a−a²)H less a² times a noise level V is at least aH−a²V.

**Proof.** Subtract the common noise cost. The gain over the weaker coefficient is a(1−a)H, nonnegative on this interval. In rational units a = p/q, multiplying by q² gives the checked inequality.
-/

theorem ofmSignal (p q H V : Int) (h : 0 ≤ p)
    (k : p ≤ q) (g : 0 ≤ H) :
    p*q*H-p^2*V ≤ (2*p*q-p^2)*H-p^2*V := by
  have a := Int.mul_nonneg h (show 0 ≤ q-p by omega)
  rw [show p*(q-p) = p*q-p^2 by grind] at a
  have b := Int.mul_le_mul_of_nonneg_right
    (show p*q ≤ 2*p*q-p^2 by rw [Int.mul_assoc]; omega) g
  omega

/-!
## Tune the step and size the batch

For Δ and σ positive the unconstrained minimizer of the right side of the expected gradient estimate is the square root of 2Δ/(LTσ²). Take the smaller of this and 1/L. At the unconstrained minimizer the two costs are equal and their sum is twice the square root of 2LΔσ²/T. If the step is clipped to 1/L the bound instead reads 2LΔ/T + σ². In the latter regime σ² is at most 2LΔ/T. When σ vanishes use the deterministic step. If Δ is zero, the initial point is a global minimizer and needs no update.

For an independent batch of b observations the variance bound becomes σ²/b. Fix a total of N = bT elementary oracle calls. In the interior regime the bound after tuning the step becomes twice the square root of 2LΔσ²/N. The batch size has disappeared. It still affects the number of sequential updates and whether the interior regime applies. With a sufficiently large batch the step restriction prevents further gains from increasing the step.

**Exercise 16.2 · Locate the clipping threshold.** At a fixed elementary budget N = bT and variance σ²/b, show that the unconstrained step is at most 1/L exactly when 2LΔb² ≤ Nσ². Evaluate the largest admissible batch dividing N when L and Δ equal one, σ² equals two and N equals 4096.

**Solution.** Square the step comparison and clear positive factors. This first gives 2LΔb ≤ Tσ². Multiply by b and substitute N. For the given numbers b² ≤ 4096, so sixty-four is allowed, divides N and is the largest choice.
-/

theorem ofmClip (b : Nat) :
    2*b*b ≤ 4096*2 ↔ b ≤ 64 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hc
    have g : 65 ≤ b := by omega
    have t := Nat.mul_le_mul g g
    rw [Nat.mul_assoc] at h
    omega
  · intro h
    have t := Nat.mul_le_mul h h
    rw [Nat.mul_assoc]
    omega

/-!
## A scalar recurrence that keeps the noise

For f(x) = x²/2 take a new independent fair sign at each call and add it to the gradient. At step η the next iterate is (1−η)x minus η times the sign. Conditional on x its expected square is (1−η)²x²+η². Thus the expected squared distance follows an affine recursion with multiplier (1−η)². For 0 < η < 2 this multiplier lies below one. The fixed value is η/(2−η), and subtracting it from the recurrence shows geometric convergence of the second moment to this positive value, even when the starting point is zero.

**Proposition 16.3 · A stationary second moment.** The claimed fixed value solves the affine recursion. Clearing its denominator leaves a polynomial identity valid also for a rational step p/q.

**Proof.** The denominator of one minus the squared multiplier in rational coordinates is q² and its numerator is p(2q−p). Multiplying the proposed fixed value p/(2q−p) by this difference gives exactly p²/q².
-/

theorem ofmNoiseFloor (p q : Int) :
    (q^2-(q-p)^2)*p = p^2*(2*q-p) := by
  grind

/-!

**Exercise 16.4 · A point or an average of points?** Use the scalar noisy quadratic at step one. Starting with the first updated point, compute the expected squared gradient at a uniformly selected updated point and at the average of T updated points.

**Solution.** Every updated point is minus the sign just drawn. Its squared gradient is one. The average has mean zero and variance 1/T by independence, so its expected squared gradient is 1/T. Here the gradient is linear. A gradient evaluated at an average of arbitrary nonconvex iterates can behave quite differently. The finite check shows the contrast on the two-step population of four possible sign pairs.
-/

theorem ofmAverageNoise :
    (1+1+1+1 : Int) = 4 ∧
    ((1+1)^2+(1-1)^2+(-1+1)^2+(-1-1)^2 : Int) = 8 := by
  decide

/-!
# 17. Measure the step that remains feasible

On the nonnegative ray minimize f(x) = (x+2)²/2. The minimum is at zero and the ordinary gradient there is two. A stopping rule designed to drive the gradient norm below one can never succeed on the feasible region. The constraint supplies the missing force. To detect it we will measure how much of a trial step remains after projection.

## The projected gradient mapping

Let C be a nonempty closed convex set and let f be differentiable and L-smooth on the full space. For feasible x and η positive define

y = P(x−η∇f(x)),     Gη(x) = (x−y)/η,

where P is projection onto C. Here Gη is a deterministic mapping, distinct from the stochastic oracle vectors of the previous chapters. With C equal to the entire space it reduces to the gradient. In general the mapping vanishes precisely when the gradient satisfies the variational inequality

⟨∇f(x),z−x⟩ ≥ 0 for every z in C.

Indeed Gη(x) vanishes if and only if x itself is the projection of the tentative point. Chapter 11 translates that assertion into the displayed inequality. If f is convex this is sufficient for optimality by the supporting-plane estimate. Necessity at a minimum follows for any differentiable f by testing feasible segments and taking right derivatives. Thus the zero set is independent of the positive step parameter. The magnitude of a nonzero mapping can depend strongly on it.

**Exercise 17.1 · A small value by a bad choice of units.** For the opening example take x equal to one. Determine Gη(1) for every positive η. Can the mapping be made arbitrarily small at this fixed nonoptimal point?

**Solution.** The gradient at one is three. For η at most one third the projected step stays at the tentative point, so the mapping equals three. Above one third every larger step projects to zero and the mapping becomes 1/η. This tends to zero as η grows. Reporting the step parameter together with the norm matters in a stopping test. For η = p/q the next calculation shows the scaled displacement q times the actual displacement.
-/

theorem ofmRayStep (p q : Int) (a : 0 < p) (b : 0 < q) :
    q-max 0 (q-3*p) = min q (3*p) ∧
    0 < q-max 0 (q-3*p) := by
  omega

/-!
## A descent estimate without convexity of f

Put g = ∇f(x) and G = Gη(x). Use the projection inequality with comparison point x. Since the rejected displacement is η(G−g) and x−y = ηG, the inequality is equivalent to

⟨g,G⟩ ≥ ‖G‖².

It also implies ‖G‖ ≤ ‖g‖ by Cauchy–Schwarz. The smooth upper model applied to the actual step y−x = −ηG now gives

f(x)−f(y) ≥ η(1−Lη/2)‖G‖².

At η = 1/L, if f is bounded below on C, summation gives the same bound on the best squared mapping norm as in Chapter 5 for the unconstrained gradient. No additional gradient evaluation at y is necessary to compute G. The projection itself can be expensive and must be counted if it dominates the gradient evaluation.

**Proposition 17.2 · Keep the projection sign.** At step 1/L suppose the model yields 2L times the objective decrease at least 2C−H, with C the inner product between gradient and mapping and H the squared mapping norm. The normal inequality C ≥ H then implies a decrease of at least H/(2L).

**Proof.** Subtract H from 2C−H. The remaining quantity is twice the nonnegative difference C−H. Positivity of L is needed only for the final division.
-/

theorem ofmProjected (D C H L : Int)
    (h : H ≤ C) (a : 2*C-H ≤ 2*L*D) : H ≤ 2*L*D := by
  omega

/-!
## A comparison point anywhere in the set

If f is convex, compare with z in C. Subtract its supporting lower bound from the smooth upper model for y to obtain

f(y)−f(z) ≤ ⟨g,y−z⟩ + (L/2)‖y−x‖².

The normal inequality for this z gives ⟨g,y−z⟩ ≤ ⟨G,y−z⟩. Rewrite twice η times the last inner product by expanding the squared distance to z. The result is

2η(f(y)−f(z)) ≤ ‖x−z‖²−‖y−z‖²−(1−Lη)‖x−y‖².

At step lengths at most 1/L the last term can be dropped. Together with descent this proves the same ordinary last-iterate bound as Chapter 6, now with initial squared distance divided by 2ηN. The sharp endpoint improvement of Chapter 8 used inequalities for a true gradient at an unconstrained minimizer. One cannot obtain a sharp constrained estimate merely by changing that symbol to G.

**Lemma 17.3 · Three-point calculation.** For real coordinates x,y,z the two-distance difference minus the squared step equals twice the product of x−y and y−z.

**Proof.** Insert the intermediate coordinate y into x−z and expand the square. The two square terms cancel, leaving only the mixed contribution. Sum over coordinates to recover the vector formula.
-/

theorem ofmThreePoint (x y z : Int) :
    (x-z)^2-(y-z)^2-(x-y)^2 = 2*(x-y)*(y-z) := by
  grind

/-!
## The next objective to minimize

The projection y minimizes the squared distance to x−ηg on C. Expanding this distance, removing terms independent of the new variable u and dividing by 2η shows that it also minimizes

⟨g,u−x⟩ + ‖u−x‖²/(2η)

over C. The constraint can be encoded by adding a function equal to zero on C and positive infinity elsewhere. This reformulation suggests keeping a general convex penalty in the same minimization while approximating only the smooth part by a linear term. The next chapter develops that update.

**Exercise 17.4 · Complete the square before projecting.** Verify the equivalence of the two minimizations above and specify the constant removed. For the scalar ray problem at x equal to one and η equal to one half, find the projection and the mapping.

**Solution.** The squared distance to x−ηg expands to the squared displacement plus twice η times the linear term plus η²‖g‖². The last term is the constant before division. At x equal to one the tentative point is minus one half, so the projection is zero and the mapping equals two. The exact objective drops from nine halves to two.
-/

theorem ofmProjectModel (u x t g : Int) :
    (u-(x-t*g))^2 = (u-x)^2+2*t*g*(u-x)+t^2*g^2 ∧
    max (0 : Int) (2-3) = 0 ∧ (2 : Int)*(1-0) = 2 := by
  grind

/-!
# 18. A gradient step with a nonsmooth destination

The function x ↦ |x| has a minimizer we can see and a subgradient method that need not recognize it. With a fixed positive step, an iterate lying strictly between zero and the step can jump across the origin and then back again. A different update asks which point is worth traveling to after charging a quadratic price for distance. The endpoint can be exactly zero even when the starting point is not.

**Figure 18 · An implicit correction.** The point solving the penalized subproblem determines the location at which a subgradient can be read off.

## Existence and a certificate

Throughout this part work in finite-dimensional real Euclidean spaces unless a norm and its dual are specified. Let g be a proper lower semicontinuous convex function, allowed the value positive infinity. For η positive, define Pη(x) to be the minimizer over u of

g(u) + ‖u−x‖²/(2η).

This proximal map is defined for every x. A proper closed convex function in finite dimensions admits an affine lower bound, by a supporting hyperplane at a relative interior point of its domain. The positive quadratic dominates that affine function at large distance, so a minimizing sequence stays bounded. Lower semicontinuity gives attainment on a compact sublevel set. Strict convexity of the quadratic gives uniqueness. In the special case of an indicator of a nonempty closed convex set, Pη is its metric projection.

Write p=Pη(x). The optimality condition is (x−p)/η in the subdifferential of g at p. Indeed the continuous quadratic permits the convex sum rule, and zero in the subdifferential characterizes a global minimum. Conversely any p satisfying this inclusion must be the unique minimizer. Evaluating the subgradient inequality at z and using the squared-distance identity gives

2η(g(p)−g(z)) ≤ ‖x−z‖²−‖p−z‖²−‖x−p‖².

The unused squared displacement has a purpose. It pays for a change in the smooth part when the two updates are combined in Chapter 20.

**Lemma 18.1 · The three distances.** In one coordinate the difference of the three squares above is twice the product of x−p and p−z.

**Proof.** Write x−z as the sum of the two shorter displacements and expand. Summing the identity over all coordinates gives the Euclidean inner product version. The formal computation uses integers and permits either sign of each displacement.
-/

theorem spmDistances (x p z : Int) :
    (x-z)*(x-z)-(p-z)*(p-z)-(x-p)*(x-p) =
      2*((x-p)*(p-z)) := by
  rw [show x-z = (x-p)+(p-z) by omega]
  simp only [Int.add_mul,Int.mul_add]
  rw [Int.mul_comm (p-z) (x-p)]
  omega

/-!
## The threshold rule

Take g(u)=λ|u| with λ nonnegative. For a positive output the optimality equation gives p=x−ηλ, valid exactly when x exceeds ηλ. A negative output gives p=x+ηλ when x is below −ηλ. The subdifferential at zero is the interval from −λ to λ. Hence every other input goes to zero. This soft threshold has a whole interval of inputs with the same image. The map remains continuous at both endpoints.
-/

def spmSoft (t x : Int) := max 0 (x-t) - max 0 (-x-t)

/-!

**Proposition 18.2 · Exact identification in one step.** For nonnegative threshold t, the soft threshold vanishes exactly on the closed interval from −t to t. At other inputs the output has the same sign as the input.

**Proof.** Above t only the first positive part contributes and below −t only the second contributes. Between the endpoints both parts vanish. Choosing a common integer grid makes the conclusion exact also at equality.
-/

theorem spmSoftZone (t x : Int) (h : 0 ≤ t) :
    (spmSoft t x = 0 ↔ -t ≤ x ∧ x ≤ t) ∧
    (0 < spmSoft t x ↔ t < x) ∧
    (spmSoft t x < 0 ↔ x < -t) := by
  unfold spmSoft
  omega

/-!

**Exercise 18.3 · Composition in a special case.** Show that applying two soft thresholds of nonnegative sizes equals one threshold at their sum. Does the same additive parameter law hold for the proximal map of a quadratic?

**Solution.** On a positive input the first threshold shortens the distance to zero by its size, capped at zero. The second repeats this operation. Negative inputs follow by oddness. For g(u)=u²/2 the map divides by 1+η. Two unit steps divide by four whereas one step of size two divides by three. The linear threshold law is special.
-/

theorem spmSoftAdd (a b x : Int) (p : 0 ≤ a) (q : 0 ≤ b) :
    spmSoft b (spmSoft a x) = spmSoft (a+b) x := by
  unfold spmSoft
  omega

/-!

**Exercise 18.4 · A certificate at the kink.** At input seven with threshold ten, verify the optimality inequality against any integer candidate z after multiplying the objective by twice the step. Identify the source of uniqueness.

**Solution.** The candidate zero has scaled objective 49. The value at z minus this value equals z²−14z+20|z|. It is at least z² since 20|z| dominates 14z. The positive quadratic gives strict separation for every nonzero competitor, including real ones.
-/

theorem spmKink (z : Int) :
    z*z ≤ (z-7)*(z-7)+20*max z (-z)-49 := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

/-!
# 19. A differentiable price for moving

The minimum value in the proximal problem is itself a function of the starting point. For fixed η denote it by Eηg(x), the Moreau envelope. Even the absolute value produces a differentiable envelope. We will compute the derivative without assuming that its minimizer depends differentiably on x.

## Two starting points

Put p=Pη(x) and q=Pη(y). The subgradients at p and q from Chapter 18 satisfy monotonicity. Indeed add the two subgradient inequalities with their points interchanged. Multiplying by η yields

⟨p−q,x−y⟩ ≥ ‖p−q‖².

This property is called firm nonexpansiveness. Expand the norm of (x−p)−(y−q) and use the displayed inequality to find

‖p−q‖² + ‖(x−p)−(y−q)‖² ≤ ‖x−y‖².

In particular the proximal map and its displacement map are both Lipschitz with constant one. Using the triangle inequality separately on the two terms of the displacement would have given two. The sharper constant will be exactly the one needed for a smooth step of length η on the envelope.

**Lemma 19.1 · A squared test of firmness.** With a the input difference and b the output difference, the scalar firm inequality ab ≥ b² is equivalent to the sum-of-squares estimate b²+(a−b)² ≤ a².

**Proof.** Expand the square, commute the scalar factors and cancel a². The comparison that remains is twice the firm inequality. The same cancellation applies with an inner product in place of a scalar product.
-/

theorem spmFirm (a b : Int) :
    b*b ≤ a*b ↔ b*b + (a-b)*(a-b) ≤ a*a := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm b a]
  omega

/-!
## A sandwich for the derivative

For an increment h, test the old minimizer p in the new objective. This gives

Eηg(x+h) ≤ Eηg(x) + ⟨x−p,h⟩/η + ‖h‖²/(2η).

For the reverse bound, use g(u) ≥ g(p)+⟨x−p,u−p⟩/η in the new objective before minimizing over u. Completing the square leaves the affine expression Eηg(x)+⟨x−p,h⟩/η plus ‖u−p−h‖²/(2η). Its minimum is the affine expression. The residual between the true new value and that affine expression is therefore between zero and a constant times ‖h‖². This proves differentiability with gradient (x−p)/η. The same global affine minorants show convexity. The displacement estimate makes the gradient 1/η-Lipschitz.

**Proposition 19.2 · The residual square.** Write a=x−p and b=u−p. After scaling by twice the step, the lower model at u has the form 2ab+(b−a−h)². Its excess above a²+2ah is (b−h)².

**Proof.** Distribute both squares. The b terms linear in a cancel against 2ab and the only remaining term involving both a and h is 2ah. The last square vanishes at b=h.
-/

theorem spmEnvelope (a b h : Int) :
    2*(a*b)+(b-a-h)*(b-a-h) =
    a*a+2*(a*h)+(b-h)*(b-h) := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm b a,Int.mul_comm h a]
  omega

/-!
## The Huber profile

For g(u)=|u|, soft thresholding shows Eηg(x) equals x²/(2η) in the central interval and |x|−η/2 outside. The gradient clips x/η at magnitude one. The second derivative jumps at the junctions, so differentiability of the envelope should not be confused with arbitrary smoothness. The envelope lies below g by testing u=x. If g is globally G-Lipschitz, the drop is at most ηG²/2, by minimizing −G‖u−x‖+‖u−x‖²/(2η) over distances.

**Exercise 19.3 · An exact tradeoff.** For a convex G-Lipschitz function the preceding argument gives a maximum smoothing bias ηG²/2. Prove the scalar inequality by completing the square and exhibit a function attaining the bound.

**Solution.** Twice η times the difference between the lower model and minus ηG²/2 is the square of the distance minus ηG in parentheses. Equality requires travel of length ηG. A linear function of slope G realizes this at every input by moving in the negative direction. A minimizer of the original function is unnecessary for the bias estimate.
-/

theorem spmBias (d t : Int) :
    0 ≤ d*d - 2*(t*d) + t*t := by
  have h : 0 ≤ (d-t)*(d-t) := by
    by_cases e : 0 ≤ d-t
    · exact Int.mul_nonneg e e
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub] at h
  rw [Int.mul_comm d t] at h
  omega

/-!

**Exercise 19.4 · A step on the envelope.** Show that gradient descent of step η on Eηg gives the proximal iteration on g. Determine the fixed points using the optimality condition. What happens if g has no minimizer?

**Solution.** Subtracting η times the gradient subtracts x−p, leaving p. A fixed point is equivalent to zero in the subdifferential of g at that point, hence to a minimizer. When no minimizer exists the map still has a value at every input but has no fixed point. For g(x)=x it translates by −η. The formal identity assumes only the scaled gradient equation.
-/

theorem spmEnvelopeStep (x p t v : Int) (h : t*v = x-p) :
    x-t*v = p ∧ (p=x ↔ t*v=0) := by
  omega

/-!
# 20. Forward on the smooth term and backward on the rest

Suppose F=f+g, where f is differentiable, convex and L-smooth on the entire space, with L positive. Take g as in Chapter 18 and suppose a minimizer x⋆ exists. We can evaluate a gradient of f and a proximal map of g. A proximal step on all of F could be as expensive as solving the original problem. There is a way to keep the two operations separate.

## A one-step inequality

From x in the domain of g take a forward gradient step to x−η∇f(x). Apply Pη for g to this point and denote the result by p. The proximal certificate now reads

(x−p)/η − ∇f(x) in ∂g(p).

Thus a fixed point solves the composite problem by the sum rule. Let z be any comparison point of finite objective. Add the subgradient estimate for g at p, the smooth upper bound for f(p) from x and the supporting lower bound for f(z) at x. The two occurrences of ⟨∇f(x),p−z⟩ cancel. After the three-distance identity we obtain

2η(F(p)−F(z)) ≤ ‖x−z‖²−‖p−z‖²−(1−ηL)‖x−p‖².

For η at most 1/L the final term can be discarded. If z=x we have the stronger decrease coefficient 2−ηL on the displacement, since the second distance is also the squared step. Distinguishing these two comparisons prevents using the larger coefficient in a bound against x⋆.

**Lemma 20.1 · Cancel the linearization.** Work in common scaled units. Suppose the smooth difference is bounded by A+B, the nonsmooth difference by D−A−R and D is a potential drop. Show that B ≤ R suffices to bound the composite difference by D, whatever the sign of A.

**Proof.** Add the first two inequalities. The linearization A disappears, leaving the difference between the smooth remainder and the proximal displacement charge. The check includes the unspent remainder.
-/

theorem spmCancel (f g A B D R : Int)
    (p : f ≤ A+B) (q : g ≤ D-A-R) (h : B ≤ R) :
    f+g+(R-B) ≤ D ∧ f+g ≤ D := by
  omega

/-!
## Why the last iterate suffices

Take a fixed positive step at most 1/L. With z=x⋆ sum the one-step inequality for N iterations. The squared distances telescope. The sum of the N objective gaps at the new points, times 2η, is at most ‖x₀−x⋆‖². Since z=x gives monotonicity, the last gap is no larger than their average. We have

F(x at N) − F(x⋆) ≤ ‖x₀−x⋆‖² / (2ηN).

The same proof works with positive steps bounded by 1/L, replacing ηN by their sum. There is no need to know a bound on the distance to the minimizer in order to execute the method. Such a bound is needed to translate this guarantee into an iteration count in advance.

**Theorem 20.2 · Telescoping a fixed target gap.** Suppose every step pays at least w times a target gap G from a nonnegative potential. After N steps, NwG plus the final potential is at most the initial one.

**Proof.** At zero steps equality holds. Add the latest payment to the previous bound and cancel the intermediate potential. In applying this identity choose G to be the last gap on the fixed horizon, using monotonicity only over that horizon.
-/

theorem spmLast (D : Nat → Nat) (w G N : Nat)
    (h : ∀ k, k < N → w*G+D (k+1) ≤ D k) :
    N*(w*G)+D N ≤ D 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have d := ih (fun k hk => h k (by omega))
    have e := h n (by omega)
    rw [Nat.succ_mul]
    omega

/-!
## A first composite model

Take f(x)=‖Ax−b‖²/2 and g(x)=λ times the sum of absolute coordinates. The gradient is Aᵀ(Ax−b) with Lipschitz constant at most the squared spectral norm of A. The penalty and the squared distance separate by coordinates, so the backward step applies a soft threshold ηλ independently to each component. The resulting method is iterative soft thresholding. A sparse output can be produced by one step without knowing in advance which coordinates of the optimizer vanish.

**Exercise 20.3 · A coordinate appearing at the boundary.** With η equal to one quarter, λ equal to two and current coordinate zero, determine exactly when a gradient entry g creates a nonzero coordinate. What happens at g equal to minus two?

**Solution.** After scaling by four the trial coordinate is −g and the threshold is two. A new nonzero entry appears precisely when g lies outside the interval from minus two to two. At minus two the update is still zero, even though an arbitrarily small perturbation in one direction activates it.
-/

theorem spmActive (g : Int) :
    (spmSoft 2 (-g) ≠ 0 ↔ g < -2 ∨ 2 < g) ∧
    spmSoft 2 2 = 0 := by
  unfold spmSoft
  omega

/-!

**Exercise 20.4 · Which step test failed?** For the scalar smooth quadratic f(x)=Lx²/2 with g zero, use ηL=3/2. Does the function decrease away from the minimizer? Can we still discard the displacement term in the general comparison proof just because the function decreases?

**Solution.** The new coordinate is minus one half of the old one, so the function drops by a factor of four. The coefficient 1−ηL is nevertheless negative. Discarding the positive contribution on the right would strengthen the inequality without justification. The scaled constants below distinguish comparison against a minimizer from comparison against the current point.
-/

theorem spmStepSigns (x y : Int) (h : 2*y = -x) :
    4*(y*y) = x*x ∧ (2-3 : Int) < 0 ∧ (4-3 : Int) > 0 := by
  have e := congrArg (fun u : Int => u*u) h
  change 2*y*(2*y) = (-x)*(-x) at e
  rw [Int.neg_mul_neg,
      show 2*y*(2*y) = 2*2*(y*y) by ac_rfl] at e
  omega

/-!
# 21. What vanishes at a constrained solution?

Consider minimizing a smooth function f over a nonempty closed convex set C. A gradient can be large at the solution because its negative points outside the feasible region. For instance f(x)=x on the nonnegative half-line has its minimum at zero and derivative one everywhere. We need a residual that accounts for the geometry of C.

## The projected gradient mapping

Take g to be the indicator of C in Chapter 20. For feasible x and positive η let p be the projection of x−η∇f(x) onto C and set Gη(x)=(x−p)/η. For convex f, Gη vanishes precisely at minimizers. Indeed the projection inequality at a fixed point is ⟨∇f(x),z−x⟩ ≥ 0 for every feasible z. It implies optimality by the supporting inequality. Conversely, differentiating f along the feasible segment from a minimizer to z gives this variational inequality.

There are two nearby residuals. The normal cone at p consists of all w with ⟨w,z−p⟩ ≤ 0 for every z in C. The projection condition gives Gη(x)−∇f(x) in this cone. Therefore the vector

v = Gη(x) + ∇f(p) − ∇f(x)

is a subgradient of the constrained objective at p. By L-smoothness its norm is at most (1+ηL)‖Gη(x)‖. For convex f and a known bound R on ‖p−x⋆‖, the gap at p is at most R times this norm. An important detail is the location of the certificate. It concerns p, whereas the gradient used to form the projection was evaluated at x.

**Proposition 21.1 · Transfer to a nearby point.** Suppose a measured mapping norm is at most M and ηL is at most one. If a candidate subgradient norm is at most twice M and the distance bound is R, then a gap estimated by their product is at most 2RM.

**Proof.** The analytic comparison follows from the triangle inequality and ‖p−x‖ = η‖Gη(x)‖. Multiply the two nonnegative upper estimates for the distance and subgradient. This final step is the integer certificate below.
-/

theorem spmNearby (gap r v R M : Nat)
    (h : gap ≤ r*v) (d : r ≤ R) (e : v ≤ 2*M) :
    gap ≤ 2*R*M := by
  calc
    gap ≤ R*(2*M) := Nat.le_trans h (Nat.mul_le_mul d e)
    _ = 2*R*M := by ac_rfl

/-!
## How the scale can mislead

On the nonnegative half-line with f(x)=x, the projected update is max of zero and x−η. The mapping is the smaller of one and x/η. For fixed positive x and very large η it approaches zero even though the gap at x is unchanged. The next point, however, is exactly optimal. A stopping test that reports the old point and uses an arbitrary step can be misleading. The same distinction arises for a general composite problem with a proximal candidate p.
-/

def spmTravel (x t : Int) := x - max 0 (x-t)

/-!

**Exercise 21.2 · Clip the displacement.** On the half-line show that travel is the smaller of x and the step t. Compare the mapping at x=10 for step one and step one thousand.

**Solution.** When the trial point is feasible the travel is t, otherwise it is x. Thus the two mapping values are one and one hundredth, although the old gap is ten in each case. The check works in the units of travel before dividing by the step.
-/

theorem spmClip (x t : Int) :
    spmTravel x t = min x t ∧
    spmTravel 10 1 = 1 ∧ spmTravel 10 1000 = 10 := by
  unfold spmTravel
  omega

/-!
## A useful guarantee without convexity of f

For differentiable L-smooth f the upper model still holds, even if f fails to be convex. Testing the projection inequality against the current feasible x gives ⟨∇f(x),p−x⟩ ≤ −‖p−x‖²/η. Hence

f(x)−f(p) ≥ η(1−ηL/2)‖Gη(x)‖².

Fix η positive and at most 1/L. Assume f is bounded below on C by m. Sum over N positive iterations. The smallest squared mapping norm among the N old points is at most 2(f(x₀)−m)/(ηN). This is a stationarity result. Without convexity a stationary point can fail to minimize even locally. The residual bound for the nearby point still follows by the normal cone and gradient argument interpreted as a stationarity inclusion.

**Lemma 21.3 · A finite search for a small residual.** Suppose a nonempty list of squared readings on an integer grid has sum at most its length times T. At least one reading is at most T.

**Proof.** If all readings exceed T each is at least T+1. Summing gives a contradiction for a nonempty list. The proof keeps the stronger strict inequality for a list known to have a first element.
-/

theorem spmSmall (a T : Nat) (xs : List Nat)
    (h : a+xs.sum ≤ (xs.length+1)*T) :
    ∃ b ∈ a :: xs, b ≤ T := by
  induction xs generalizing a with
  | nil => exact ⟨a,by simp,by simpa using h⟩
  | cons x xs ih =>
    by_cases p : a ≤ T
    · exact ⟨a,by simp,p⟩
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at h
    have q : x+xs.sum ≤ (xs.length+1)*T := by
      rw [Nat.succ_mul]
      omega
    obtain ⟨b,m,d⟩ := ih x q
    exact ⟨b,List.mem_cons_of_mem _ m,d⟩

/-!

**Exercise 21.4 · A stationary maximum.** On the interval from minus one to one take f(x)=−x². Start exactly at zero. Compute the projected iterates for any positive step and bound the actual gap from below.

**Solution.** The derivative vanishes at zero so projection leaves the point fixed. The endpoint values are minus one, and no feasible point has a lower value because its squared magnitude is at most one. The gap remains one even though every mapping is zero.
-/

theorem spmMaximum (t : Int) :
    min 1 (max (-1) (0-t*0)) = 0 ∧
    (-(0*0) : Int) - (-(1*1)) = 1 := by
  simp
  <;> decide

/-!
# 22. Paying for one coordinate at a time

An oracle need not return a whole vector at each call. For a sparse quadratic, changing coordinate i may require touching only the nonzero entries in one column. The corresponding decrease must be compared with this smaller cost. We begin with the mathematics of one coordinate and then specify what must be maintained between steps.

**Figure 22 · Axis moves.** Updating just one of two coordinates gives a path of horizontal and vertical segments. The drawn segments show three successive pairs of updates.

## Coordinate smoothness

Let f be convex and differentiable on all of Euclidean d-space. Assume for each coordinate that the partial derivative along its own line is Lipschitz with positive bound Lᵢ. Integrate along the line to get

f(x+heᵢ) ≤ f(x)+h∂ᵢf(x)+Lᵢh²/2.

If the derivative gᵢ is known, minimize this model at h=−gᵢ/Lᵢ. The guaranteed decrease is gᵢ²/(2Lᵢ). A full gradient Lipschitz constant bounds every Lᵢ but need not be comparable to the smallest one. All subsequent inequalities use the coordinate actually moved, with all other entries held fixed.

For f(x)=‖Ax−b‖²/2 let aᵢ denote column i. Maintain r=Ax−b. Then gᵢ=aᵢᵀr, the update to r is haᵢ and the model is exact for Lᵢ=‖aᵢ‖². A zero column can be excluded. The saved work comes from maintaining r, including its initial construction and occasional recomputation to control numerical drift. Recomputing every coordinate of the gradient after each move may remove the intended advantage.

**Lemma 22.1 · The model minimizer.** For any scalar trial h and positive L, twice L times the predicted objective change plus g² equals (g+Lh)².

**Proof.** Expand the square and group the two mixed terms. This identity proves optimality of the choice Lh=−g and quantifies the loss for an inexact coordinate solve.
-/

theorem spmModel (L g h : Int) :
    L*(2*g*h+L*h*h)+g*g = (g+L*h)*(g+L*h) := by
  rw [Int.mul_add,Int.add_mul,Int.mul_add g,Int.mul_add (L*h)]
  rw [show L*(2*g*h) = 2*(g*(L*h)) by ac_rfl,
      show L*(L*h*h) = L*h*(L*h) by ac_rfl,
      Int.mul_comm (L*h) g]
  omega

/-!
## One conditional expectation

Choose a coordinate uniformly using a fresh draw, conditional on the current point. The expected decrease is at least the sum over i of gᵢ²/Lᵢ divided by 2d. With M the largest coordinate bound, this is at least ‖∇f(x)‖²/(2dM). If f is μ-strongly convex and has a minimizer, minimizing its quadratic lower support at x gives the gap bound f(x)−f(x⋆) ≤ ‖∇f(x)‖²/(2μ). Thus the conditional expected gap contracts by at most the factor 1−μ/(dM). The tower property passes this bound to ordinary expectations and induction gives its N-th power.

This guarantee uses independence from the past only through the conditional sampling law. A random permutation processed without replacement has a different conditional distribution midway through an epoch. The same single-step proof cannot be transferred by noting that each position of the permutation is marginally uniform.

**Proposition 22.2 · Clear the contraction.** Let D be the gap before a step and H its conditional expected value after the step, both expressed on a common grid. If the squared gradient G lies between 2μD and 2dM(D−H), then dMH ≤ (dM−μ)D.

**Proof.** Transitivity eliminates G. Divide by two and distribute dM over the difference. The script uses m to denote the product dM.
-/

theorem spmCoord (G D H m u : Int)
    (a : 2*u*D ≤ G) (b : G ≤ 2*m*(D-H)) :
    m*H ≤ (m-u)*D := by
  rw [Int.mul_assoc] at a
  rw [Int.mul_assoc, Int.mul_sub m] at b
  rw [Int.sub_mul]
  omega

/-!

**Exercise 22.3 · A sharp isotropic example.** Take the quadratic with all diagonal entries one and no off-diagonal entries. Set every initial coordinate to one. For uniform independent coordinate choices, compute the expected gap after N steps and compare it with the contraction bound.

**Solution.** A selected coordinate is set to zero forever. Each coordinate remains one precisely when all N draws miss it, of probability ((d−1)/d) raised to N. Summing the expected squared coordinates and dividing by two gives d/2 times this probability. Here μ=M=1 and equality holds in the contraction estimate. The checked identity counts the missing-coordinate words when one new choice is appended.
-/

theorem spmMiss (d N : Nat) (h : 1 ≤ d) :
    (d-1)^(N+1)+(d-1)^N = (d-1)^N*d := by
  rw [Nat.pow_succ, ← Nat.mul_succ]
  rw [show (d-1).succ = d by omega]

/-!
## Simultaneous moves can interact

A coordinate upper bound controls movement along one line. Updating many coordinates at once can generate cross terms. For f(x)= (Σ xᵢ)²/2 each coordinate bound is one. Exact minimization in one coordinate sets the sum to zero. If every coordinate simultaneously uses the old sum s, each subtracts s, so the new sum becomes (1−d)s. With three or more variables this increases the objective whenever s is nonzero. Parallel coordinate methods need an additional bound for simultaneous perturbations.

**Exercise 22.4 · A parallel step.** In the three-variable sum example start from (1,0,0). Compare the independent proposals based on the old vector with a sequence of three exact coordinate updates.

**Solution.** The three proposals subtract one from every coordinate, giving (0,−1,−1) and sum minus two. The objective quadruples. A first exact update on coordinate one gives the zero vector. All subsequent steps then leave it fixed. The identity for the parallel sum is valid at any initial vector.
-/

theorem spmParallel (a b c : Int) :
    let s := a+b+c
    (a-s)+(b-s)+(c-s) = -2*s ∧
    (a-s)+b+c = 0 := by
  omega

/-!
# 23. Probabilities and separable penalties

Uniform sampling charged every coordinate the largest curvature. Suppose we can choose a distribution before running the algorithm. A natural question is which law gives the strongest one-step guarantee for an unknown gradient. A second question is whether that law works when a penalty prevents taking the unconstrained coordinate step.

## Sampling by curvature

Use positive probabilities pᵢ. The smooth coordinate update from Chapter 22 gives expected decrease at least half the weighted sum of gᵢ² with weights pᵢ/Lᵢ. The largest common lower bound on these weights is their minimum. If every weight is at least c, summing pᵢ ≥ cLᵢ gives c ≤ 1/S with S the sum of the coordinate constants. The choice pᵢ=Lᵢ/S makes every ratio equal and attains this bound.

For a μ-strongly convex smooth objective the resulting conditional expected gap contracts by 1−μ/S. This minimax choice maximizes the guaranteed coefficient in front of the Euclidean squared gradient for arbitrary gradient vectors. It need not minimize time to solve a particular problem. On a separable diagonal quadratic, every exact coordinate step solves its own coordinate forever. Repeatedly choosing one highly curved coordinate can waste time while a flatter coordinate remains untouched.

**Exercise 23.1 · Two curvatures.** Take coordinate constants one and nine. Compare the minimax value under curvature sampling with uniform sampling. For the diagonal quadratic with these entries, give an initial point for which uniform sampling has a larger first expected decrease.

**Solution.** The minimum ratio under curvature sampling is one tenth, compared with one eighteenth under uniform sampling. At (1,0) only coordinate one matters. Its probability is one tenth or one half respectively, and selecting it removes the entire gap. The checked products compare both ratios of the curvature law and its common lower bound with the uniform bound.
-/

theorem spmUnequal :
    1*9 = 9*1 ∧ 10 < 18 ∧ 1*2 < 1*10 := by
  decide

/-!
## Add a separable nonsmooth term

Now F(x)=f(x)+Σ gᵢ(xᵢ) with each gᵢ proper closed convex. Start at a point of finite objective and assume a minimizer exists. For this discussion denote the smooth derivative in coordinate i by sᵢ. Minimize over a scalar displacement h the expression

sᵢh + Lᵢh²/2 + gᵢ(xᵢ+h)−gᵢ(xᵢ).

This is a one-dimensional proximal step. Let Δᵢ be minus its minimum. It is nonnegative because zero is allowed. The actual objective decreases by at least Δᵢ if coordinate i is selected. There is no need to evaluate all Δᵢ to implement the step. For analysis define a joint model by summing these expressions over i at independent displacements. Its minimum is exactly minus the sum of the Δᵢ. This separability identity allows us to test the joint model on a full direction even though the actual update changes only one coordinate.

For any θ between zero and one, insert hᵢ=θ(x⋆ᵢ−xᵢ) into each model. Convexity of the penalties bounds their changes by θ times the endpoint differences. Supporting f at x gives the same linear comparison for the derivatives. Writing D for the current gap and W for the sum of Lᵢ times the squared coordinate distances to x⋆, we obtain

Σ Δᵢ ≥ θD − θ² W/2.

Uniform sampling divides the right side by d. More generally probabilities bounded below by p give a factor p because each Δᵢ is nonnegative. Curvature sampling no longer cancels the coordinate constants by the previous argument. Sharper composite bounds can instead use a geometry adapted to the chosen law.

**Lemma 23.2 · Charge the smallest probability.** If nonnegative model decreases a and b are weighted by integer masses m and n each at least t, then the weighted decrease is at least t times their sum.

**Proof.** Multiply each mass comparison by the corresponding nonnegative decrease and add. For longer lists this applies repeatedly to a partial sum and the next term. The use of nonnegativity is essential.
-/

theorem spmLaw (a b m n t : Nat) (p : t ≤ m) (q : t ≤ n) :
    t*(a+b) ≤ m*a+n*b := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right a p)
    (Nat.mul_le_mul_right b q)

/-!
## One composite rate

Assume W ≤ κD for every point reached with positive gap and take κ at least one. Such a comparison follows from strong convexity of F with κ at least twice the largest coordinate bound divided by the strong convexity constant. Taking θ equal to 1/κ gives Σ Δᵢ ≥ D/(2κ). Thus uniform sampling contracts the conditional expected gap by the factor 1−1/(2κd). For zero gap the objective cannot decrease below its minimum, and the nonincrease at each coordinate implies the next gap is also zero.

**Proposition 23.3 · A composite payment.** With θ equal to 1/κ, the cleared joint-model estimate 2κ²Δ ≥ 2κD−W and W ≤ κD imply 2κΔ ≥ D when κ is positive.

**Proof.** Replace W by the upper bound. This leaves a common positive factor κ, which cancels in the inequality. Here Δ is the sum of all model decreases, before the probability factor.
-/

theorem spmComposite (k D W a : Nat) (p : 0 < k)
    (h : 2*k*D ≤ 2*k*k*a+W) (b : W ≤ k*D) :
    D ≤ 2*k*a := by
  rw [show 2*k*D = 2*(k*D) by ac_rfl,
      show 2*k*k*a = 2*(k*k*a) by ac_rfl] at h
  apply Nat.le_of_mul_le_mul_left _ p
  rw [show k*(2*k*a) = 2*(k*k*a) by ac_rfl]
  omega

/-!
-/

def spmFirstOnly (x : Int × Int) : Int × Int := (0,x.2)

/-!

**Exercise 23.4 · A missing coordinate.** For F(x,y) equal to the sum of the two squared coordinates, let the sampling law choose only the first coordinate. Start at (3,4). Find the gap after any positive number of exact coordinate minimizations. Identify exactly where the probabilistic proof loses force.

**Solution.** The first coordinate becomes zero and stays there. The second remains four, leaving gap sixteen. The minimum probability is zero, so the guaranteed fraction of the joint model decrease is zero. The model itself can predict a large gain that the chosen sampling law will never realize.
-/

theorem spmUnseen :
    spmFirstOnly (3,4) = (0,4) ∧
    spmFirstOnly (0,4) = (0,4) ∧ (4 : Int)*4 = 16 := by
  decide

/-!
# 24. Replace the squared distance

A probability vector near a face of the simplex can change by a tiny Euclidean distance while the relative weight of a rare event doubles. In other problems a unit of displacement in one coordinate costs far more than a unit in another. The distance used to price a step can encode this information, provided the same geometry also yields a potential that telescopes.

## The tangent deficit

Let h be convex on a convex domain and differentiable at the base points used below. Define the Bregman divergence

D(z,x) = h(z)−h(x)−⟨∇h(x),z−x⟩.

The base point is the second argument. The first argument may be a boundary point where h is finite and a gradient may not exist. Supporting h at x shows D is nonnegative. If h is strictly convex along the segment from x to a different z, the inequality is strict. Adding an affine function to h changes neither its deficit nor the steps computed from that deficit.

For h(x)=‖x‖²/2 the divergence equals half the squared Euclidean distance. With a positive definite matrix M defining the quadratic h(x)=xᵀMx/2, it becomes half the squared M norm of z−x. In contrast, for h(x)=−log x on the positive half-line, D(z,x)=z/x−1−log(z/x). Here scale all arguments by the same positive amount and the divergence stays fixed. Even interchanging the two arguments generally changes the answer.

-/

def spmTilt (a b x : Int) := x*x+a*x+b

/-!

**Lemma 24.1 · Ignore an affine tilt.** On a scalar quadratic with linear and constant terms, twice the tangent deficit reduces to a coefficient times the squared increment. In particular the two affine terms disappear.

**Proof.** Use a unit quadratic coefficient and double the entire model. The derivative of the doubled function is 2x plus the linear coefficient. Expanding both values and the tangent term leaves the squared displacement. The proof works on each coordinate and scales by its weight.
-/

theorem spmAffine (a b x z : Int) :
    spmTilt a b z - spmTilt a b x - (2*x+a)*(z-x) =
      (z-x)*(z-x) := by
  simp only [spmTilt,Int.add_mul,Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm z x, Int.mul_assoc 2, Int.mul_assoc 2]
  omega

/-!
## The identity behind a mirror step

Take x and p differentiability points and z any point of finite h. Expand the three divergences D(z,x), D(z,p) and D(p,x). On taking the first minus the other two, every value of h cancels. The remaining linear terms give

D(z,x)−D(z,p)−D(p,x) = ⟨∇h(p)−∇h(x),z−p⟩.

A quadratic generator turns this into the identity of Chapter 18 with its factor of two divided out. There is no symmetry assumption anywhere in the derivation. In particular the distance measuring travel is D(p,x), with the old iterate as the base point. Reversing the arguments here changes the mirror descent proof.

-/

def spmDiv (u v g x z : Int) := u-v-g*(z-x)

/-!

**Proposition 24.2 · A formal three-point identity.** Treat the three function values and the two derivatives as independent symbols. The stated equality holds even before imposing convexity or any relation between the symbols.

**Proof.** Cancel the six function-value terms by pairs. Group the terms with each derivative and collect the common displacement z−p. Convexity is needed later to infer inequalities from this identity.
-/

theorem spmThree (a b c g q x p z : Int) :
    spmDiv c a g x z - spmDiv c b q p z -
      spmDiv b a g x p = (q-g)*(z-p) := by
  simp only [spmDiv,Int.sub_mul,Int.mul_sub]
  omega

/-!

**Exercise 24.3 · A unit test for argument order.** On the positive line with h(x)=−log x compute D(2,1) and D(1,2). Determine which is larger using the integral of 1/t on the interval from one to two.

**Solution.** The values are 1−log 2 and log 2−1/2. Convexity of the reciprocal function puts its graph strictly below its endpoint chord on the open interval. Thus log 2 is strictly below the trapezoid area 3/4. The first divergence is larger. The check models this strict comparison after clearing a common scale for the two values.
-/

theorem spmOrder (u d : Int) (h : 4*u < 3*d) :
    2*u-d < 2*d-2*u := by
  omega

/-!
## Curvature in a chosen norm

Fix a norm and assume h is one-strongly convex for it, so D(p,x) ≥ ‖p−x‖²/2. The dual norm of a linear functional g is the supremum of its pairing over the unit ball. The definition implies ⟨g,x−p⟩ ≤ ‖g‖ in the dual norm times ‖x−p‖. Consequently a linear benefit of moving can be paid for by the divergence plus half the square of the dual gradient norm, with the step length entering quadratically.

**Exercise 24.4 · The price of a linear gain.** For nonnegative readings u and v, show that twice their product minus v² is bounded by u². Identify the maximizing v for fixed u. Interpret u as the step times the dual norm.

**Solution.** The difference between u² and the proposed gain is (v−u)². This vanishes exactly when the two readings agree. This scalar maximization is used when we do not know the actual length v of the next displacement.
-/

theorem spmPay (u v : Int) :
    u*u-(2*(u*v)-v*v) = (v-u)*(v-u) := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm v u]
  omega

/-!
# 25. Mirror descent as a comparison argument

A constrained mirror step replaces the Euclidean quadratic by the divergence of Chapter 24. The payoff is an estimate measured in the dual norm of the oracle output. The cost of changing geometry appears in the initial divergence, the strong convexity of the generator and the difficulty of solving the step.

**Figure 25 · Change the geometry.** For a regular unconstrained mirror step, subtract a scaled gradient in dual coordinates and return by the inverse mirror map.

## One step, with its domain specified

Let C be a convex set, h one-strongly convex in a chosen norm on its domain, and x a feasible differentiability point of h. Given a vector g and η positive, minimize over feasible u the expression η⟨g,u⟩+D(u,x). Assume the minimizer p exists and both h and its gradient are defined there. These are real requirements when a generator has a restricted domain. They will be checked for the simplex in Chapter 26. Uniqueness follows from strong convexity.

At p, nonnegative directional derivatives along feasible segments give

⟨ηg+∇h(p)−∇h(x),z−p⟩ ≥ 0

for any feasible z where h is finite. By the three-point identity,

η⟨g,p−z⟩ ≤ D(z,x)−D(z,p)−D(p,x).

We want a comparison at x because that is where the oracle was called. Add η⟨g,x−p⟩. By duality, strong convexity and Exercise 24.4, this costs at most D(p,x)+η²‖g‖²/2, with the norm of g taken in the dual space. The final inequality is

η⟨g,x−z⟩ ≤ D(z,x)−D(z,p)+η²‖g‖²/2.

If h is strongly convex with constant α instead of one, the last term is divided by α. Rescaling h changes both this constant and the initial divergence. Treating one in isolation can produce a fictitious improvement.

**Lemma 25.1 · A debit and a refund.** In scaled units let A bound the comparison at p, B the cost of shifting the comparison to x, and M the displacement charge. Show how the two occurrences of M cancel.

**Proof.** Add the upper bounds A ≤ D−E−M and B ≤ M+Q. Cancellation leaves D−E+Q. No lower bound on either comparison term is necessary.
-/

theorem spmRefund (A B M D E Q : Int)
    (a : A ≤ D-E-M) (b : B ≤ M+Q) :
    A+B ≤ D-E+Q := by
  omega

/-!
## The correct averaging weights

At each time t, suppose gₜ belongs to the subdifferential of a convex objective f at xₜ. Then the inner product in the preceding display bounds f(xₜ)−f(z) from above. Sum over times 0 through N−1 with positive steps ηₜ. The divergence terms telescope to D(z,x₀) minus the nonnegative terminal divergence. Divide by the sum W of steps. Jensen's inequality at the weighted average of the old points, with weights ηₜ/W, gives the objective bound

f(average) − f(z) ≤ (D(z,x₀) + Σ ηₜ²‖gₜ‖²/2) / W.

This proof gives a bound on the average and on the best visited objective. It does not require f to be nonincreasing. The same analysis without Jensen applies to a succession of different convex losses fₜ and bounds weighted regret against one fixed z. Allowing z to move would disrupt the telescoping comparison.

-/

def spmSum (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => spmSum v n + v n

/-!

**Proposition 25.2 · Weighted telescope.** Let a sequence of payments pₜ satisfy pₜ+D at the next time at most D at the current time plus qₜ. Then the sum of all payments plus the final divergence is bounded by the initial divergence plus the sum of all charges.

**Proof.** Keep the terminal divergence while inducting on the number of times. At the next step use its old appearance to pay for the new comparison. Signed payments are allowed, as in the regret interpretation.
-/

theorem spmTelescope (p D q : Nat → Int)
    (h : ∀ i, p i+D (i+1) ≤ D i+q i) (N : Nat) :
    spmSum p N + D N ≤ D 0 + spmSum q N := by
  induction N with
  | zero => simp [spmSum]
  | succ n ih =>
    simp only [spmSum]
    have e := h n
    omega

/-!

**Exercise 25.3 · Tune a fixed horizon.** Suppose D(z,x₀) ≤ R²/2 and every dual norm is at most G, with R,G positive. Choose a constant step depending on N to make the two numerator terms equal. Find the resulting bound.

**Solution.** Balance R² with Nη²G² to obtain η=R/(G√N). The bound becomes RG/√N. The comparison below checks the balancing equation on a square horizon N=m² using a common scaling for ηG and R.
-/

theorem spmBalance (R m y : Nat) (p : m*y = R) :
    m*m*(y*y) = R*R := by
  rw [← p]
  ac_rfl

/-!

**Exercise 25.4 · An average with the wrong weights.** Exhibit two nonnegative gaps with step weights nine and one for which the weighted average is at most one but the ordinary average is at least five. What guarantee on the last gap can be read from this example alone?

**Solution.** Take gaps zero and ten. The weights sum to ten and the weighted sum is ten. The ordinary average is five and the last gap is ten. The weighted inequality by itself cannot promise a last gap near one. The example concerns the logical information in the inequality, without prescribing an oracle trajectory.
-/

theorem spmWrongWeights (m : Nat) :
    (m+1)*0 + 1*(m+2) = (m+1)+1 ∧
    2*m ≤ 2*(0+(m+2)) := by
  omega

/-!
# 26. Entropy and the price of many choices

Suppose a decision is a distribution on d alternatives and a loss vector assigns one loss to each alternative. A distribution x incurs their weighted mean. Under a coordinatewise loss bound, the infinity norm of a loss vector need not grow with d. A geometry with that dual norm suggests a dependence on the logarithm of d instead of the number of alternatives.

## The generator on the simplex

On the simplex let h(x) be the sum of xᵢ log xᵢ, using natural logarithms and the continuous value zero at a zero coordinate. At a strictly positive base point its divergence is the sum of zᵢ log(zᵢ/xᵢ), with zero summands for zᵢ zero. Indeed the derivative is 1+log xᵢ and the linear contributions from total mass cancel. The uniform starting point has D(z,x₀) = log d + h(z) ≤ log d for any comparator in the simplex, including a vertex.

We need one-strong convexity in the sum of absolute coordinates. On a segment of positive distributions with direction v, the second derivative at the intermediate point w is the sum of vᵢ²/wᵢ. By Cauchy–Schwarz, multiplying this sum by Σ wᵢ gives an upper bound on (Σ |vᵢ|)². Since the mass is one, integrating the second derivative with the Taylor remainder weight gives D(z,x) ≥ ‖z−x‖₁²/2 in the positive simplex. To permit a boundary comparator take interior approximations along the segment from x and pass to the limit by continuity of the first argument. Differentiability at the comparator was never used.

**Lemma 26.1 · A weighted square.** For two positive masses p,q and magnitudes a,b, clearing denominators in the two-coordinate Cauchy comparison gives the square (aq−bp)² as the slack.

**Proof.** Multiply (a²/p+b²/q)(p+q)−(a+b)² by pq. Expand the products and combine the two mixed terms. The nonnegative square also specifies the equality ratio.
-/

theorem spmEntropy (a b p q : Int) :
    (a*a*q+b*b*p)*(p+q)-(a+b)*(a+b)*(p*q) =
    (a*q-b*p)*(a*q-b*p) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  rw [show a*a*q*p = a*a*(p*q) by ac_rfl,
      show b*b*p*q = b*b*(p*q) by ac_rfl,
      show a*a*q*q = a*q*(a*q) by ac_rfl,
      show b*b*p*p = b*p*(b*p) by ac_rfl,
      show a*b*(p*q) = a*q*(b*p) by ac_rfl,
      show b*a*(p*q) = b*p*(a*q) by ac_rfl]
  omega

/-!
## The update is exponential

Given finite losses gᵢ, multiply each positive xᵢ by exp(−ηgᵢ) and divide by the sum Z. Denote the resulting distribution by p. Substituting its logarithm into the mirror objective gives

η⟨g,u⟩ + D(u,x) = D(u,p) − log Z.

Since the divergence is nonnegative and zero only at its base, p is the unique minimizer. It is strictly positive, verifying inductively the domain requirement of Chapter 25. This derivation also proves invariance under adding the same number to every loss. In floating point one may subtract the largest log weight before exponentiating, preserving the real answer while limiting overflow. Underflow of a tiny weight to zero can still remove an alternative permanently unless one retains the logarithms.

**Exercise 26.2 · Common rescaling.** Suppose two unnormalized weights a,b are multiplied by the same positive number c. Verify that normalizing the first weight yields the same fraction and explain what fails if c vanishes.

**Solution.** The fraction ca/(ca+cb) equals a/(a+b) by canceling c, provided a+b is positive. The cleared equality below remains true even for zero c, but both numerator and denominator of the rescaled expression would then vanish. Clearing a denominator can remove a necessary domain test.
-/

theorem spmNormalize (a b c : Nat) :
    (c*a)*(a+b) = a*(c*a+c*b) := by
  rw [← Nat.mul_add]
  ac_rfl

/-!
## Regret against the best alternative

For losses with absolute entries at most one, the dual norm is at most one. Chapter 25 with constant step gives cumulative loss at most that of any fixed distribution plus (log d)/η + ηN/2. Choose the vertex of minimum cumulative loss after the complete sequence is known. The pointwise proof holds simultaneously for all comparators, so this choice is permitted. For d greater than one and positive N, balancing the two charges gives regret at most √(2N log d). For d equal to one the regret is zero without tuning.

**Proposition 26.3 · A finite regret budget.** Suppose a common scale represents the logarithmic initialization and the total movement charge by integers A and B. If the doubled weighted regret is at most 2A+B and B ≤ 2A then the weighted regret is at most 2A.

**Proof.** The balanced budget 2A+B is at most 4A. Divide by two without assuming that the regret is nonnegative. A sequence of changing decisions can outperform the best fixed choice.
-/

theorem spmRegret (A B R : Int) (u : 2*R ≤ 2*A+B)
    (h : B ≤ 2*A) : R ≤ 2*A := by
  omega

/-!

**Exercise 26.4 · A comparator on the boundary.** Take two alternatives with initial weights one half each. Choose η=log 2 and repeat the loss vector (0,1) for k rounds. Find the ratio of the two unnormalized weights and the probability of the second alternative. Is the best fixed comparator ever reached in finite time?

**Solution.** The first weight stays fixed and the second halves each round, so the first-to-second ratio becomes 2 raised to k. The second probability is the reciprocal of one plus that power, positive for every finite k. The best fixed alternative can be used in the comparison despite lying on a face never reached by the algorithm.
-/

theorem spmOdds (k : Nat) :
    2^(k+1)+1 = 2*(2^k+1)-1 ∧ 1 < 2^k+1 := by
  have e : 0 < 2^k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

/-!
# 27. Smoothness measured by another function

The Euclidean upper model uses L times half the squared length of a step. When the curvature of a loss diverges near a boundary, no global L of this kind may exist. A generator with comparable curvature can still provide a global model. We follow the relative smoothness approach of Lu, Freund and Nesterov.

## Two tangent deficits

Let h be strictly convex and differentiable on an open convex region, and let f be convex and differentiable there. We say f is L-smooth relative to h when

f(p) ≤ f(x)+⟨∇f(x),p−x⟩ + L D(p,x)

for all points of the region, with D the divergence generated by h. Rearranging shows this is equivalent to convexity of Lh−f by its tangent inequality. For twice differentiable functions this is equivalent to the Hessian of f being at most L times the Hessian of h in quadratic form order. Similarly a lower support with the additional term μD(p,x) expresses relative strong convexity, equivalent to convexity of f−μh.

For example, on the positive orthant take h(x)=−Σ log xᵢ and f(x)=Σ (xᵢ−bᵢ log xᵢ) for positive counts bᵢ. The two Hessians are diagonal with entries 1/xᵢ² and bᵢ/xᵢ² respectively. The largest count supplies L and the smallest supplies μ. The ordinary Euclidean curvature becomes unbounded near zero, while the relative constants are global.

**Lemma 27.1 · Weighted Hessian bands.** If two counts lie between μ and L, any nonnegative weighted sum of those counts lies between the same two constants times the sum of the weights.

**Proof.** Multiply the two interval comparisons by their nonnegative weights and add. In the example the weights are squared coordinate displacements divided by squared positive positions.
-/

theorem spmRelativeBand (u L a b p q : Nat)
    (ha : u ≤ a) (hb : u ≤ b) (e : a ≤ L) (g : b ≤ L) :
    u*(p+q) ≤ a*p+b*q ∧ a*p+b*q ≤ L*(p+q) := by
  rw [Nat.mul_add, Nat.mul_add]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_right p ha)
    (Nat.mul_le_mul_right q hb),
    Nat.add_le_add (Nat.mul_le_mul_right p e)
    (Nat.mul_le_mul_right q g)⟩

/-!
## Spend the divergence exactly once

For positive L take the minimizer p of ⟨∇f(x),u−x⟩+L D(u,x) over the feasible region, assuming it exists and belongs to the differentiability region. The mirror optimality inequality with step 1/L controls ⟨∇f(x),p−z⟩ by L times D(z,x)−D(z,p)−D(p,x). Use relative smoothness at p and relative strong convexity at z to estimate their function difference. The term L D(p,x) cancels. This leaves

f(p)−f(z) ≤ (L−μ)D(z,x)−L D(z,p).

At z=x this gives monotonicity. For z=x⋆ and μ zero, telescoping followed by monotonicity gives a last gap bounded by L D(x⋆,x₀)/N. For 0 < μ ≤ L the nonnegative gap implies the divergence contracts by the factor 1−μ/L. The displayed formula also bounds the next objective gap directly in terms of the previous divergence. These arguments do not require h itself to be one-strongly convex in a fixed norm.

**Proposition 27.2 · Geometric decay in the correct order.** Let D be the divergence with the minimizer in its first argument. If every transition obeys LD at the next step at most (L−μ)D at the current step, derive the corresponding N-step power comparison.

**Proof.** Induct on the horizon. Multiply the next-step bound by the previous power of L, move the factor L−μ outside and apply the induction hypothesis. The formal comparison names the nonnegative difference m.
-/

theorem spmRelativeRate (D : Nat → Nat) (L m N : Nat)
    (h : ∀ i, L*D (i+1) ≤ m*D i) :
    L^N*D N ≤ m^N*D 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    calc
      _ ≤ L^n*(m*D n) := Nat.mul_le_mul_left _ (h n)
      _ = m*(L^n*D n) := by ac_rfl
      _ ≤ m*(m^n*D 0) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-!
## A rational update for counts

In the scalar positive-count example the first-order condition is

1/p = (1−b/L)/x + 1/L.

The right side is positive when 0 < b ≤ L, proving existence of the interior solution. Thus p = Lx/(x+L−b). In reciprocal coordinates the update is affine and its fixed point is 1/b. It never crosses the boundary, unlike a Euclidean step with a poorly chosen constant.

**Exercise 27.3 · One step or many.** Take b=L. Find the next iterate from any positive x. For b less than L show that the new iterate lies between x and b.

**Solution.** In the first case the next value is b. In the second case multiply p−b by the positive denominator to get (L−b)(x−b), and p−x gives x(b−x) after the same multiplication. Their signs place p between the old value and the minimizer.
-/

theorem spmCount (L x b : Int) :
    L*x-b*(x+L-b) = (L-b)*(x-b) ∧
    L*x-x*(x+L-b) = x*(b-x) := by
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul]
  rw [Int.mul_comm b L,Int.mul_comm x L]
  omega

/-!

**Exercise 27.4 · A count of zero.** If b is zero, the scalar objective on the positive line is x. Derive the reciprocal trajectory for any positive L. Why is a convergence claim using a finite initial divergence to a minimizer unavailable?

**Solution.** Every step adds 1/L to the reciprocal coordinate. Thus x decreases to zero, which is outside the open domain. The generator diverges there. There is no feasible minimizer with finite divergence to put into the proof. In units scaled by L the reciprocal increment is one.
-/

theorem spmUnitGrowth (x : Nat → Int)
    (h : ∀ i, x (i+1) = x i+1) (N : Nat) :
    x N = x 0+N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [h,ih]
    omega

/-!
# 28. An operator with no objective function

Some of the preceding arguments compare gradients at two points without using an objective value. This distinction matters in games. A player decreasing one variable and a player increasing another generate a vector field that may rotate forever around an equilibrium. The geometric property inherited from convexity is monotonicity.

**Figure 28 · A rotation.** At each displayed point on the circle the field is tangent. A forward step along a tangent moves off the circle.

## Read the graph

An operator A can assign a whole set of vectors to a point. Its graph consists of pairs (x,u) with u in A(x). It is monotone if ⟨x−y,u−v⟩ ≥ 0 for all graph pairs (x,u),(y,v). It is μ-strongly monotone if the lower bound can be replaced by μ‖x−y‖² with μ positive. A strong operator has at most one zero, since choosing u and v equal to zero forces x=y. A zero means a point x with zero among the values of A(x).

The subdifferential of a proper closed convex function is monotone by adding two supporting inequalities. Its zeros are minimizers. For a nonempty closed convex set C the normal cone N at x in C consists of vectors w with ⟨w,z−x⟩ ≤ 0 for every z in C. It has no values outside C. This is the subdifferential of the indicator. The inclusion zero in A(x)+N(x) for a single-valued field A therefore says exactly that ⟨A(x),z−x⟩ ≥ 0 for every z in C. This is a variational inequality.

A monotone graph is maximal monotone if no additional pair can be adjoined while keeping monotonicity. This is a property of graph inclusion. A constant zero operator defined on the whole space is maximal although none of the comparisons is strict. The same rule restricted to one point is monotone but admits many extensions.

**Lemma 28.1 · Two different meanings of uniqueness.** Strong monotonicity rules out two distinct zeros. Ordinary monotonicity alone does not. In a squared-distance comparison, show that positive strength forces a zero distance when the paired outputs both vanish.

**Proof.** The scalar pairing on the right becomes zero. A positive factor times a nonnegative distance is then at most zero. Over the integers, the product vanishes only if the distance vanishes. The everywhere zero operator supplies the ordinary monotone counterexample.
-/

theorem spmUnique (m D : Nat) (p : 0 < m) (h : m*D ≤ 0) :
    D = 0 := by
  have e : m*D = 0 := by omega
  rcases Nat.mul_eq_zero.mp e with q | q <;> omega

/-!
## A rotating example

In the plane put J(x,y)=(−y,x). This field is monotone because the pairing of every displacement with its image is zero. It is the descent-ascent field of the function −xy, minimizing in x and maximizing in y. It cannot be the gradient of a differentiable potential on the plane. If it were, its continuously differentiable components would give a twice continuously differentiable potential, whose mixed derivatives must agree. Here they are minus one and one.

Starting from w, an explicit step w−ηJw has squared norm (1+η²)‖w‖² because J is an isometry perpendicular to its input. A positive constant step therefore expands every nonzero orbit. This example warns against transplanting the smooth convex gradient proof to an arbitrary Lipschitz monotone field.

**Proposition 28.2 · A certificate of expansion.** For an integer-scaled step with numerator a and denominator d, the transformed coordinates dx+ay and dy−ax have total squared norm (d²+a²) times the original squared norm.

**Proof.** Expand the two squares. The cross terms cancel and the remaining terms group by coordinate. Dividing by d² when d is positive gives the forward-step formula.
-/

theorem spmTurn (d a x y : Int) :
    (d*x+a*y)*(d*x+a*y)+(d*y-a*x)*(d*y-a*x) =
      (d*d+a*a)*(x*x+y*y) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  rw [show d*x*(a*y) = d*y*(a*x) by ac_rfl,
      show a*y*(d*x) = a*x*(d*y) by ac_rfl]
  rw [show d*x*(d*x) = d*d*(x*x) by ac_rfl,
      show a*y*(a*y) = a*a*(y*y) by ac_rfl,
      show d*y*(d*y) = d*d*(y*y) by ac_rfl,
      show a*x*(a*x) = a*a*(x*x) by ac_rfl]
  omega

/-!

**Exercise 28.3 · A stronger comparison.** A field is called β-cocoercive if the monotone pairing is at least β times the squared norm of the output difference. For β positive show that a forward step of size at most 2β is nonexpansive. Explain why J fails the hypothesis.

**Solution.** Expand the new squared distance. Its change is the step squared times the output distance squared minus twice the step times the pairing. The upper bound becomes η(η−2β) times the output distance squared. For J the pairing vanishes even when the output distance is positive.
-/

theorem spmCoco (u b D P : Nat)
    (h : b*D ≤ P) (e : u ≤ 2*b) :
    u*u*D ≤ 2*u*P := by
  calc
    _ ≤ u*(2*b)*D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_left u e)
    _ = 2*u*(b*D) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-!

**Exercise 28.4 · Repair a rotation with damping.** Add the identity to J. Find the factor by which the squared norm changes in a forward step and minimize it over positive steps.

**Solution.** The two perpendicular components have coefficients 1−η and −η. The sum of their squares is minimized at η equal to one half with value one half. For rational step a/d, twice the numerator of the squared factor exceeds d² by (2a−d)².
-/

theorem spmDamping (a d : Int) :
    2*((d-a)*(d-a)+a*a)-d*d = (2*a-d)*(2*a-d) := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm d a]
  rw [show d*(2*a) = 2*(a*d) by ac_rfl,
      show 2*a*d = 2*(a*d) by ac_rfl,
      show 2*a*(2*a) = 4*(a*a) by
        change 2*a*(2*a) = 2*2*(a*a)
        ac_rfl]
  omega

/-!
# 29. Resolvents and implicit iterations

Instead of evaluating the operator at the point we are about to leave, ask for its value at the destination. For a monotone graph A and a positive η the resulting instruction is to find p and u satisfying

x=p+ηu,      u in A(p).

Denote the destination by JηA(x) when it exists, the resolvent of the scaled operator. The symbol J now denotes a resolvent with its operator specified, distinct from the bare rotation in Chapter 28.

## A map from a graph

If x=p+ηu and y=q+ηv, monotonicity gives ⟨p−q,x−y⟩ ≥ ‖p−q‖². In particular identical inputs force identical destinations, so the resolvent is single-valued wherever defined. It is firmly nonexpansive by Chapter 19. For the subdifferential of g this is precisely the proximal map, available everywhere by Chapter 18. The normal-cone resolvent is the projection.

For general graphs we use Minty's surjectivity theorem in a finite-dimensional Hilbert space. A monotone operator is maximal monotone exactly when I+ηA has the entire space as its range for a positive η, and then this holds for every positive η. One implication can be checked immediately. Suppose the range is full and a pair (x,u) can be added monotonically. Solve x+ηu=p+ηv with (p,v) in the existing graph. Monotonicity of the enlarged graph forces p=x by the preceding argument and then v=u. The added pair was already present. We use the converse as an external theorem.

**Lemma 29.1 · Agreement at a common input.** If two candidate destinations have the same input, then their difference d and the difference e of the scaled operator outputs sum to zero. Prove that de ≥ 0 forces d=e=0 in one dimension.

**Proof.** Substituting e=−d leaves minus a square at least zero. In any Euclidean space the same substitution gives the negative squared norm. The integer check treats the positive and negative cases explicitly.
-/

theorem spmCommon (d e : Int) (a : d+e = 0) (h : 0 ≤ d*e) :
    d=0 ∧ e=0 := by
  have j : e = -d := by omega
  subst e
  rw [Int.mul_neg] at h
  by_cases p : d = 0
  · omega
  · have g : 0 < d*d := by
      by_cases q : 0 < d
      · exact Int.mul_pos q q
      · rw [← Int.neg_mul_neg]
        exact Int.mul_pos (by omega) (by omega)
    omega

/-!
## What the implicit step buys

Apply the resolvent repeatedly and fix a zero z, hence a fixed point of the map. Firm nonexpansiveness gives

‖p−z‖² + ‖x−p‖² ≤ ‖x−z‖².

The squared steps are summable and the iterates remain bounded. Every cluster point is fixed because the steps tend to zero and the resolvent is continuous. Distances to this particular fixed point are nonincreasing, and along the convergent subsequence they tend to zero. Thus the full sequence converges in the finite-dimensional setting. If the graph has no zero the initial comparison point is missing, so this argument supplies no convergence claim.

For a μ-strongly monotone graph the first pairing gains the extra term ημ‖p−q‖². By Cauchy–Schwarz, the resolvent is contractive with Lipschitz bound 1/(1+ημ). A large η can improve the theoretical contraction dramatically while making the implicit equation harder to solve.

**Proposition 29.2 · A last-step bound.** Since the resolvent is nonexpansive, successive step lengths are nonincreasing. If N steps have total squared length at most D, then the last squared length times N is at most D.

**Proof.** Each of the N terms dominates the last one. Apply the fixed target telescope of Chapter 20 to the squared distances from a fixed point, with unit weight. The formal statement keeps the nonnegative terminal distance in the argument.
-/

theorem spmResidual (F : Nat → Nat) (N a : Nat)
    (h : ∀ i, i < N → a+F (i+1) ≤ F i) :
    N*a ≤ F 0 := by
  have b := spmLast F 1 a N (by simpa using h)
  rw [Nat.one_mul] at b
  omega

/-!

**Exercise 29.3 · Return to the rotation.** At unit step solve the implicit equation for the field (−y,x). Compare the squared lengths of the input and output with the corresponding explicit step.

**Solution.** Writing the input as (u,v), the destination has coordinates (u+v)/2 and (v−u)/2. The squared length halves. The explicit step doubled it. The checked equations use the doubled destination coordinates to avoid division.
-/

theorem spmImplicit (u v : Int) :
    (u+v)-(v-u) = 2*u ∧ (v-u)+(u+v) = 2*v ∧
    (u+v)*(u+v)+(v-u)*(v-u) = 2*(u*u+v*v) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

/-!

**Exercise 29.4 · A different cost model.** Suppose the scaled strong monotonicity factors are two and four, so the respective norm contraction bounds are one half and one quarter per outer step. Their costs are three and eight units. Compare the cost certified for a factor of 256 reduction.

**Solution.** At one half the bound needs eight iterations costing 24. At one quarter it needs four iterations costing 32. A smaller factor per solve need not win after accounting for the solve cost. In an inexact implementation one would also need to budget the residual left in each implicit equation.
-/

theorem spmImplicitBudget :
    2^8 = 256 ∧ 4^4 = 256 ∧ 8*3 < 4*8 := by
  decide

/-!
# 30. Two reflections and a hidden solution

Given maximal monotone graphs A and B, suppose their individual resolvents can be applied but the resolvent of the sum is unavailable. We seek x with zero in A(x)+B(x). The issue is that applying the two resolvents successively usually solves a different fixed-point equation. Douglas–Rachford splitting retains an auxiliary point whose projection through one resolvent yields the solution.

**Figure 30 · Reflected points.** A pair of reflections generates the proposal. Averaging with the original point gives a relaxed update.

## Reflect the resolvents

Fix η positive. Write J for the resolvent of ηA, K for that of ηB. Define reflections R=2J−I and S=2K−I. These maps are nonexpansive. Indeed if d is an input difference and b is the corresponding difference under J, the reflected squared distance is ‖d‖²−4(⟨b,d⟩−‖b‖²). The parenthesis is nonnegative by firmness. The same calculation applies to K.

The composition SR is nonexpansive. Set T=(I+SR)/2. Averaging any nonexpansive map with the identity gives a firmly nonexpansive map. To verify this, write c for the difference of the two images under SR. The squared norms of (d+c)/2 and (d−c)/2 sum to (‖d‖²+‖c‖²)/2, at most ‖d‖². These are respectively the differences under T and I−T.

**Lemma 30.1 · The reflected test.** For scalar displacement differences b and d, firm nonexpansiveness is equivalent to (2b−d)² ≤ d².

**Proof.** Expand the left side, subtract d² and divide by four. The equivalence between firm nonexpansiveness and nonexpansiveness of the reflection is dimension independent by the corresponding norm identity.
-/

theorem spmReflect (b d : Int) :
    b*b ≤ b*d ↔ (2*b-d)*(2*b-d) ≤ d*d := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [show 2*b*(2*b) = 2*2*(b*b) by ac_rfl,
      show 2*b*d = 2*(b*d) by ac_rfl,
      show d*(2*b) = 2*(b*d) by ac_rfl]
  omega

/-!
## Find the solution inside the fixed point

From z compute x=Jz, y=K(2x−z) and set z′=z+y−x. Direct substitution gives z′=Tz. The resolvent inclusions are

(z−x)/η in A(x),      (2x−z−y)/η in B(y).

At a fixed point y=x and these two values sum to zero at the same argument. Thus x solves the inclusion. Conversely if a in A(x) and −a in B(x), set z=x+ηa. The two resolvent equations give x=y and hence a fixed point. In particular a solution implies existence of a fixed point of T even without a separate maximality claim for the sum.

By the finite-dimensional argument of Chapter 29 for firmly nonexpansive maps, repeated application of T converges to a fixed point if one exists. Continuity of J implies convergence of the shadow sequence x to a solution. The fixed point z need not be a solution itself. Reporting z in place of its shadow can give a wrong answer even at exact convergence.

**Proposition 30.2 · Quantify the mismatch.** Before a fixed point is reached, the sum of the two scaled graph values is x−y and the auxiliary displacement is y−x. At a fixed point the graph values cancel.

**Proof.** Add the two displayed numerators and use the update. A small sum away from a fixed point refers to two nearby graph arguments. It cannot generally be interpreted as a small element of the sum at a single point.
-/

theorem spmShadow (z x y p : Int) (h : p = z+y-x) :
    (z-x)+(2*x-z-y) = z-p ∧ (p=z ↔ x=y) := by
  omega

/-!

**Exercise 30.3 · A nontrivial shadow.** In one dimension take A(x)=x−2 and B(x)=x with unit step. Find the solution, the two resolvents and the fixed point. What would uncorrected successive resolvents produce at stationarity?

**Solution.** The solution is one. Jz=(z+2)/2 and Kz=z/2, so the Douglas–Rachford fixed point is zero with shadow one. Uncorrected KJ maps z to (z+2)/4 and fixes two thirds. The distinction persists with exact solves. The cleared equations below recover both the shadow and the auxiliary fixed point.
-/

theorem spmAffineShadow (x y z : Int)
    (a : 2*x = z+2) (b : 2*y = 2*x-z) (c : x=y) :
    x=1 ∧ z=0 ∧ 4*2=2+2*3 := by
  omega

/-!
## Why the averaging matters

For normal cones to two lines the two reflected resolvents are ordinary geometric reflections. Their product is a rotation by twice the angle between the lines. When the lines are perpendicular this is a half-turn. The raw product then has a period-two orbit from every nonzero starting point in the plane. Its average with the identity goes to zero in one step.

**Exercise 30.4 · Vary the relaxation.** For perpendicular lines replace the half average by a fraction θ of the reflected product and 1−θ of the identity. Find the interval giving strict contraction and the parameter giving one-step convergence.

**Solution.** The new multiplier is 1−2θ. Its magnitude is below one precisely for 0 < θ < 1. It vanishes at one half. For θ expressed as p/q with q positive, the strict bounds can be checked without division.
-/

theorem spmRelax (p q : Int) :
    (-q < q-2*p ∧ q-2*p < q ↔ 0 < p ∧ p < q) ∧
    (q-2*p = 0 ↔ 2*p = q) := by
  omega

/-!
# 31. Two copies and a multiplier

To minimize f+g one may introduce separate variables x and z, minimize f(x)+g(z) and impose x=z. This duplication can make each update local to a different block of data. Its price is a feasibility requirement that has to be enforced. We derive the alternating direction method of multipliers, ADMM, for this consensus form and prove a residual estimate from the graph inequalities.

## Alternating minimizations

Let f and g be proper lower semicontinuous convex functions. Fix a positive penalty ρ. Use a multiplier y and scale it as u=y/ρ. Adding the linear term ⟨y,x−z⟩ and the penalty ρ‖x−z‖²/2 to the objective gives an augmented Lagrangian. Completing the square rewrites those two terms as ρ‖x−z+u‖²/2 minus ρ‖u‖²/2. Hold u fixed while minimizing first in x at the old z, then in z at the new x. Finally add the constraint discrepancy to u.

Starting with z and u, denote the new values by x, z′ and u′. The first minimizer is the proximal map for f at z−u with step 1/ρ. The second is the proximal map for g at x+u with the same step. The multiplier update is u′=u+x−z′. Hence the subgradient inclusions are

−ρ(u′+z′−z) in ∂f(x),       ρu′ in ∂g(z′).

Assume there is a pair x⋆,u⋆ satisfying −ρu⋆ in ∂f(x⋆) and ρu⋆ in ∂g(x⋆). Adding their support inequalities proves that x⋆ minimizes the sum. Existence of such a multiplier is an assumption here. A minimizer without an applicable subdifferential sum rule does not by itself produce one.

**Lemma 31.1 · Two residuals from a single sweep.** The primal discrepancy x−z′ equals the change of the scaled multiplier. The sum of the selected subgradients is −ρ times the change of z.

**Proof.** The first statement rearranges the multiplier update. The first proximal subgradient can be written −ρ(x−z+u). Adding the second and substituting the update gives the second identity. This explains the appearance of a scaled difference of successive z values in a stopping test.
-/

theorem spmADMM (x z w u v r : Int) (h : v = u+x-w) :
    x-w = v-u ∧ -(r*(x-z+u))+r*v = -(r*(w-z)) := by
  subst v
  simp only [Int.mul_add,Int.mul_sub]
  omega

/-!
## A potential from the two graphs

Write a=u′−u and b=z′−z. Monotonicity of the first graph at the solution implies

⟨x−x⋆,u′−u⋆+b⟩ ≤ 0.

The second graph gives ⟨z′−x⋆,u′−u⋆⟩ ≥ 0. Substitute x=z′+a into the first inequality and remove the nonnegative term. The remaining comparison is

⟨a,u′−u⋆⟩ + ⟨b,z′−x⋆⟩ + ⟨a,b⟩ ≤ 0.

After one completed sweep, ρu belongs to ∂g(z). Thus successive pairs of the second graph give ⟨a,b⟩ ≥ 0. Remove this term as well. Twice the first inner product equals the new squared distance from u⋆ minus the old one plus ‖a‖². The analogous identity holds for z. Consequently the sum of squared distances from the solution pair decreases by at least ‖a‖²+‖b‖² on each subsequent sweep.

**Proposition 31.2 · The energy debit.** In coordinates relative to the solution, if the sum of the two new-point pairings is nonpositive, the old squared energy pays for the new squared energy and both squared increments.

**Proof.** Subtract the new components from the old and expand both squares. The difference between the available drop and the required payment is minus twice the pairing sum. The scalar calculation extends by summing the coordinate identities before applying the aggregate sign.
-/

theorem spmEnergy (u v a b : Int) (h : a*u+b*v ≤ 0) :
    u*u+v*v+a*a+b*b ≤ (u-a)*(u-a)+(v-b)*(v-b) := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm u a, Int.mul_comm v b]
  omega

/-!

**Exercise 31.3 · The first sweep matters.** Let g be identically zero and start with z equal to zero and u equal to one. Take f also zero except for the constraint x=2 imposed by an indicator. At ρ equal to one, compute a and b in the first sweep. Is their pairing nonnegative?

**Solution.** The first minimizer is two and the second is three. The multiplier becomes zero, giving a=−1 and b=3. The pairing is minus three. The original pair did not satisfy the second graph inclusion. From the new pair onward it does, explaining why the potential argument began after a completed sweep.
-/

theorem spmFirstSweep :
    (1+2-3 : Int) = 0 ∧ ((0-1 : Int)*(3-0)) = -3 := by
  decide

/-!

**Exercise 31.4 · What the sum proves.** Suppose after initialization the squared energy is at most 50. Over the next 200 sweeps show that both unscaled increments have norm at most one half on at least one common sweep. Does this tell us they are small on every sweep?

**Solution.** The sum of the combined squared increments is at most 50. Some combined value is at most one quarter, which bounds each squared component on that same sweep. An average bound leaves room for larger individual readings. Over an infinite run, summability additionally implies both increments tend to zero. The finite comparison below uses readings scaled by four.
-/

theorem spmJoint (a b : Nat) (h : 200*(a+b) ≤ 4*50) :
    a ≤ 1 ∧ b ≤ 1 := by
  omega

/-!
The estimate explains why monitoring only primal feasibility can be dangerous. At an iterate with x=z′ the first discrepancy is zero, yet the sum of the two selected subgradients can still be large. When interpreting tolerances in physical units, restore the factor ρ on the dual residual. More general linearly constrained forms of ADMM have different residual maps and may need extra solvability assumptions on the block subproblems.
-/

/-!
# 32. A gap with two opponents

For a convex objective the value at a known minimizer gives a natural comparison. In a saddle problem a scalar function is minimized in one argument and maximized in the other. A small change in its value along an algorithm can conceal simultaneous opportunities for both players to improve. We need a comparison with two independent test points.

## A restricted saddle gap

Let X and Y be nonempty convex sets and let L(x,y) be convex in x and concave in y. In this chapter L with two arguments denotes the payoff. A saddle point satisfies

L(x⋆,y) ≤ L(x⋆,y⋆) ≤ L(x,y⋆)

for every feasible pair. At a candidate (x,y) define the gap over test sets U inside X and V inside Y as the supremum of L(x,v)−L(u,y) for u in U and v in V. For the full sets this is nonnegative, by testing the candidate against itself, and zero exactly at a saddle. The value may be infinite. For restricted sets nonnegativity follows if they include the candidate, or if the pair of test sets contains a saddle point. Otherwise a restricted gap can even be negative.

For example on the real plane take L(x,y)=xy. The unique saddle is the origin. Every other candidate has infinite full gap by sending at least one test coordinate along the appropriate ray. Restricting both test coordinates to the interval from −R to R gives R times |x|+|y| in parentheses. A claim about a decaying gap must therefore include the region over which opponents are allowed to move.
-/

def spmGap (x y u v : Int) := x*v-u*y

/-!

**Exercise 32.1 · A best response on a square.** At x=−2 and y=3, compute the gap on the interval of radius four. Identify an attaining pair and prove that no feasible pair does better.

**Solution.** Both coefficients of the test variables are negative, so take u=v=−4. The payoff difference is eight plus twelve. The lower bounds on the two coordinates already prove optimality, and the chosen pair also satisfies the upper bounds.
-/

theorem spmCorner (u v : Int) (a : -4 ≤ u) (b : -4 ≤ v) :
    spmGap (-2) 3 u v ≤ 20 ∧ spmGap (-2) 3 (-4) (-4) = 20 := by
  unfold spmGap
  omega

/-!
## A monotone field bounds the payoff

Suppose the payoff is differentiable on a neighborhood of the feasible region. For w=(x,y) let F(w) be the pair consisting of the x gradient and the negative y gradient. For z=(u,v) use the convex supporting inequality in x and the concave supporting inequality in y, both at w. Adding gives

L(x,v)−L(u,y) ≤ ⟨F(w),w−z⟩.

Interchanging w and z gives the negative of the left side bounded by ⟨F(z),z−w⟩. Adding proves monotonicity of F. This proof needs no second derivatives or symmetry of a Jacobian. For a differentiable saddle problem the variational inequality in Chapter 28 is equivalent to the saddle condition by testing the two variables separately and invoking convexity and concavity.

**Lemma 32.2 · Off-diagonal cancellation.** Suppose the two payoff differences are bounded by the corresponding operator pairings. Their sum gives a nonnegative total pairing even when each comparison can have either sign.

**Proof.** The first left side is a−b and the second is b−a. Their sum is zero. The right side is the pairing of the field difference with the point difference by bilinearity.
-/

theorem spmOpponents (a b P Q : Int)
    (h : a-b ≤ P) (e : b-a ≤ Q) : 0 ≤ P+Q := by
  omega

/-!
## Average first and then optimize

Suppose at each generated point wₜ we have an estimate of the pairing with wₜ−z by a difference of potentials depending on z. Summing over the same z telescopes the potentials. For the arithmetic means x̄ and ȳ, convexity in x and concavity in y give

N(L(x̄,v)−L(u,ȳ)) ≤ Σ (L(xₜ,v)−L(u,yₜ)).

If the bound on the summed pairings is uniform over the test set, we may now take the supremum to obtain a gap bound for the average. A bound for each z with a constant diverging as z escapes to infinity may be entirely compatible with an infinite full gap. We also cannot let the opponent choose a different z on each round and expect the same telescoping formula.

**Proposition 32.3 · Two fixed tests versus switching.** Choose one of two opponents and keep it fixed over two rounds. Suppose each fixed cumulative advantage is at most B. Show that the best fixed total is at most B while a switching opponent can have total 2B for positive B.

**Proof.** The best fixed total is the larger of two numbers already bounded by B. For the switching example the first test pays B then zero and the second pays zero then B. Select the larger payoff in each round.
-/

theorem spmSwitch (a b c d B : Int)
    (p : a+c ≤ B) (q : b+d ≤ B) (h : 0 < B) :
    max (a+c) (b+d) ≤ B ∧ max B 0 + max 0 B = 2*B := by
  omega

/-!

**Exercise 32.4 · A cycle with perfect average.** In the bilinear game take four successive points (1,0), (0,1), (−1,0) and (0,−1). Evaluate the full-square gap of radius one at each point and at their average. What conclusion about a last point can a guarantee on the average supply here?

**Solution.** Each gap is one because the sum of the absolute coordinates is one. The mean is the origin and has zero gap. Repeating the list gives perfect averages on all complete periods and never yields a small individual gap. The algebraic check below records the same cancellation for any radius along the axes.
-/

theorem spmCycle (r : Int) (h : 0 < r) :
    r+0+(-r)+0 = 0 ∧ 0+r+0+(-r) = 0 ∧
    max r (-r) + max (-r) r = 2*r := by
  omega

/-!
# 33. Two evaluations and a stable rotation

The forward step failed even on a two-dimensional bilinear game. An implicit step controlled the same rotation but required solving an equation. The extragradient method of Korpelevich obtains a useful comparison from two explicit evaluations. The second evaluation is at a trial point, and the final displacement starts back at the old point.

## Keep the two projections separate

Let C be nonempty, closed and convex. Let F be a monotone field on C with Lipschitz constant L positive. From x in C form

p = projection of x−ηF(x),       q = projection of x−ηF(p).

Use q as the next iterate and retain p for the gap estimate. For any feasible z, projection optimality at q and the identity of Chapter 18 give

2η⟨F(p),q−z⟩ ≤ ‖x−z‖²−‖q−z‖²−‖x−q‖².

To move the comparison from q to p, split F(p) into F(x) plus its change. Test the first projection against q. This gives η⟨F(x),p−q⟩ ≤ ⟨x−p,p−q⟩. Adding twice this last pairing to minus ‖x−q‖² leaves minus the two squared lengths ‖x−p‖² and ‖p−q‖². The field change contributes at most 2ηL‖x−p‖‖p−q‖. By twice-product bounded by sum of squares we conclude

2η⟨F(p),p−z⟩ ≤ ‖x−z‖²−‖q−z‖²−(1−ηL)(‖x−p‖²+‖p−q‖²).

The derivation has so far used only the Lipschitz property of the field and the two projection inequalities. For ηL ≤ 1 we can discard the nonpositive last term. Monotonicity becomes useful when interpreting the comparison against a solution. If z solves the variational inequality then ⟨F(p),p−z⟩ ≥ ⟨F(z),p−z⟩ ≥ 0. Thus the next point is no farther from any solution. For ηL < 1 the two squared lengths are summable along the run.

**Lemma 33.1 · A canceled cross term.** For displacements a=x−p and b=p−q the combination −‖a+b‖²+2⟨a,b⟩ equals −‖a‖²−‖b‖². If a field error term is at most the sum of these squares, no positive error remains.

**Proof.** Expand the square. In the scalar identity the two mixed products are equal, so the compensating term cancels them. Apply the assumed upper bound to the remaining signed sum.
-/

theorem spmExtra (a b e : Int) (h : e ≤ a*a+b*b) :
    -((a+b)*(a+b))+2*(a*b)+e ≤ 0 := by
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm b a]
  omega

/-!
## A bound for the average trial point

For a differentiable convex-concave saddle problem take C to be the product of the two feasible sets and F the field from Chapter 32. Fix ηL ≤ 1. Sum the inequality and apply the convexity and concavity comparisons to the average of the p points. If the squared distance from x₀ to each test pair is at most R², the restricted saddle gap of that average is at most R²/(2ηN). No assertion has been made about the average of the q points. The first mapping gave the point whose field was used to test the final displacement, so its location enters both arguments of the pairing.

For a general monotone operator with a single Lipschitz value, monotonicity also yields ⟨F(z),p−z⟩ ≤ ⟨F(p),p−z⟩. Summing gives the same upper bound for the supremum of ⟨F(z),average of p minus z⟩ over a bounded test region. This quantity uses F at the test point. Interchanging the evaluation and averaging operations would generally change the quantity.

**Exercise 33.2 · Budget the calls.** Suppose the squared test radius is at most 12 and L=5. Use the boundary step 1/L. Find the smallest number of complete iterations certified for gap at most one thousandth. Express the cost in field evaluations assuming neither call can be reused.

**Solution.** The gap bound is 30/N, so thirty thousand complete iterations and sixty thousand evaluations suffice. A call at the last trial point is usually not a call at the new iterate. A comparison based on one oracle call per iteration would undercount this method.
-/

theorem spmCallCount (N : Nat) :
    (12*5*1000 ≤ 2*N ↔ 30000 ≤ N) ∧ 2*30000 = 60000 := by
  omega

/-!
## A sharp boundary on a bilinear game

Remove constraints and let F=J be the quarter-turn of Chapter 28, so L=1. The trial point is p=x−ηJx. Since J²=−I, the final point q=x−ηJp equals (1−η²)x−ηJx. Its squared norm is (1−η²+η⁴) times the old squared norm. For 0 < η < 1 this is strictly below one. At η=1 the multiplier is one and q=−Jx. The method cycles through four points for every nonzero start. The p points rotate with the same period because the trial map commutes with J. Their average over a period is zero. This is an algorithmic realization of the distinction in Exercise 32.4.

**Proposition 33.3 · The best scalar rotation step.** Over real step sizes the squared multiplier 1−η²+η⁴ is at least three quarters. Equality for a positive step occurs at η² equal to one half.

**Proof.** Write t=η² and complete the square. Four times the multiplier minus three is (2t−1)². The computation below checks the identity with t represented by h/d, multiplying by d² throughout.
-/

theorem spmBestTurn (h d : Int) :
    4*(d*d-h*d+h*h)-3*(d*d) = (2*h-d)*(2*h-d) := by
  simp only [Int.sub_mul,Int.mul_sub]
  rw [show 2*h*(2*h) = 2*2*(h*h) by ac_rfl,
      show 2*h*d = 2*(h*d) by ac_rfl,
      show d*(2*h) = 2*(h*d) by ac_rfl]
  omega

/-!

**Exercise 33.4 · Two steps with the wrong anchor.** What happens if the second move starts at p instead of x in this unconstrained rotation? Give the squared multiplier and compare at η=1.

**Solution.** This performs two ordinary forward steps in succession. Each multiplies squared norm by 1+η². At step one the incorrect anchored update multiplies squared norm by four, while the actual extragradient update preserves it. The distinction is visible even though both methods make two evaluations at the same pair of points on their first iteration.
-/

theorem spmBadAnchor (a b : Int) :
    (a-b)-(b+a) = -2*b ∧ (b+a)+(a-b) = 2*a ∧
    (1+1 : Int)*(1+1) = 4 := by
  omega

/-!
# 34. A coupled primal and dual step

A saddle objective with a bilinear coupling can use additional structure. Consider

**Figure 34 · A linear coupling.** The forward map sends primal displacements to the dual space. The adjoint returns dual information to the primal space.

L(x,y) = f(x) + ⟨Kx,y⟩ − g(y),

with a linear map K and proper closed convex f and g, possibly nonsmooth. Restrict all candidates and tests to their finite domains. Assume a saddle exists. Each individual proximal map is available. We derive a primal-first form of the Chambolle–Pock algorithm by finding an inner product in which the two explicit block updates combine into one implicit step.

## Why the extrapolated point appears

Let the primal and dual steps η and σ be positive. From (x,y) form p by taking the proximal map for f at x−ηKᵀy with step η. Then take q to be the proximal map for g at y+σK(2p−x) with step σ. The new state is (p,q). The dual update uses a point reflected past the new primal variable. Replacing 2p−x by p removes the algebraic symmetry used below.

Write a=x−p and b=y−q. The first optimality condition says a/η−Kᵀy belongs to ∂f(p). Adding Kᵀq gives a/η−Kᵀb. The second condition says b/σ+K(2p−x) belongs to ∂g(q). Subtracting Kp gives b/σ−Ka. Thus for the graph

A(p,q) = (∂f(p)+Kᵀq, ∂g(q)−Kp),

we have M(a,b) in A(p,q), where M has diagonal blocks I/η and I/σ and off-diagonal blocks −Kᵀ and −K. This is a symmetric operator. The graph A is monotone because the two mixed pairings cancel and the remaining two subdifferentials are monotone. Its zeros are saddle points by applying the support inequalities to the two separate variables.

**Lemma 34.1 · The missing transpose partner.** In the dual condition the extrapolation leaves exactly the negative coupling applied to the primal displacement. In one dimension with coupling coefficient k, the same identity holds on every integer grid.

**Proof.** Expand k(2p−x)−kp and group it as −k(x−p). In the primal condition the paired term is −ky+kq. The two signs agree, as required by symmetry.
-/

theorem spmPairBlocks (k x p y q : Int) :
    k*(2*p-x)-k*p = -(k*(x-p)) ∧
    -(k*y)+k*q = -(k*(y-q)) := by
  rw [Int.mul_sub,show k*(2*p) = 2*(k*p) by ac_rfl,
    Int.mul_sub,Int.mul_sub]
  omega

/-!
## A genuine metric

Let c=√(ησ)‖K‖, where the norm is the Euclidean operator norm. The quadratic form of M at (a,b) equals the sum of ‖a‖²/η and ‖b‖²/σ minus 2⟨Ka,b⟩. The absolute value of the last term is at most c times that same sum, by applying the two-squares bound to the scaled lengths ‖a‖/√η and ‖b‖/√σ. For c strictly below one the form is therefore bounded below by a positive multiple of the diagonal form and above by 1+c times that form. Write ‖w‖ with a subscript M for its induced norm.

At the boundary c=1 this argument gives only semidefiniteness. With K equal to the scalar one and both steps one, the form is (a−b)² and vanishes on a line. The strict condition is sufficient for this metric proof. It is not asserted to be the full convergence region of every variant.

-/

def spmMetric (a b : Int) := 5*(a*a+b*b)-6*(a*b)

/-!

**Exercise 34.2 · An exact scalar test.** For η=σ=1 and k=3/5 clear the factor five in the metric. Show that its lower and upper comparisons with the ordinary squared norm have constants two and eight in these units. Find directions attaining both limits.

**Solution.** Subtract twice the ordinary squared norm to obtain three times (a−b)². Subtract the metric from eight times the ordinary squared norm to obtain three times (a+b)². Equality occurs at a=b and a=−b respectively.
-/

theorem spmMetricRange (a b : Int) :
    spmMetric a b - 2*(a*a+b*b) = 3*((a-b)*(a-b)) ∧
    8*(a*a+b*b) - spmMetric a b = 3*((a+b)*(a+b)) := by
  simp only [spmMetric,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm b a]
  omega

/-!
## A bound with the same test pair throughout

For a comparison z=(u,v), the two subgradient inequalities at the new point w′=(p,q) yield

L(p,v)−L(u,q) ≤ ⟨M(w−w′),w′−z⟩,

where w=(x,y). Indeed the first block contributes the f inequality plus ⟨K(p−u),q⟩. The second contributes the g inequality minus ⟨Kp,q−v⟩. Their sum leaves the desired mixed terms. Twice the right side is the old squared M distance to z minus the new squared M distance minus the squared M step. Summing over N positive iterations and averaging the new states gives a gap at most R²/(2N) if every test pair has initial M distance at most R. This proof still works for nonsmooth f and g. It uses their subgradients at the new points supplied directly by the proximal updates.

With a saddle as the test pair the left side is nonnegative. Hence the squared M steps are summable. Since the metric controls Euclidean distances, the iterates are bounded and their successive differences vanish. A cluster point is fixed by continuity of the two proximal maps, and therefore is a saddle. Distances to this saddle are nonincreasing and converge to zero along the chosen subsequence. This proves convergence of the full state in finite dimensions, in addition to the averaged gap estimate. It does not give that same rate on the last state.

**Proposition 34.3 · The comparison uses both blocks.** In the bilinear part of the support inequalities, the two contributions on the new pair cancel exactly. The remaining terms are the payoff at the new primal and test dual minus that at the test primal and new dual.

**Proof.** Distribute the two pairings. The terms involving the new primal and new dual have opposite signs. The scalar computation records the same cancellation in one coordinate.
-/

theorem spmBilinear (k p q u v : Int) :
    k*(p-u)*q-k*p*(q-v) = k*p*v-k*u*q := by
  rw [Int.mul_sub,Int.sub_mul,Int.mul_sub]
  omega

/-!
-/

def spmBoundary (x y : Int) := (x-y,y+2*(x-y)-x)

/-!

**Exercise 34.4 · A cancellation at the metric boundary.** Set f and g identically zero, take K equal to one and both steps equal to one. Compute the next two states. Does failure of positive definiteness by itself prove divergence?

**Solution.** From (x,y) we obtain p=x−y and q=y+2p−x=x−y. The next state is zero. This exact example converges in two iterations despite the degeneracy of the metric. A failed sufficient condition cannot decide every boundary case. For general problems one must supply a different proof or a counterexample.
-/

theorem spmTwoSweeps (x y : Int) :
    spmBoundary x y = (x-y,x-y) ∧
    spmBoundary (spmBoundary x y).1 (spmBoundary x y).2 =
      (0,0) := by
  unfold spmBoundary
  simp only [Prod.mk.injEq,true_and]
  omega

/-!
The coupled proof used exactly one copy of a potential at each time. To pursue faster rates one can ask whether a new sequence of points and a growing coefficient on the objective gap can be made to telescope together. That question changes what must be preserved in a step, even for an unconstrained smooth objective.
-/

/-!
# 35. A method is a polynomial on a quadratic

A quadratic on a line is a poor test of acceleration. At one nonstationary point, knowledge of the curvature permits a step straight to the solution. In higher dimension the same step must serve several curvatures at once. That tension between simultaneous scalar problems gives an exact design problem for an algorithm.

**Figure 35 · One spectral component.** On a quadratic each eigenvalue enters a scalar polynomial. Its value multiplies the initial error along that direction.

## Work in error coordinates

Let f(x) = xᵀHx/2 − bᵀx with H real symmetric and μI ≤ H ≤ LI in quadratic form order, where 0 < μ < L. Then x⋆ solves Hx⋆ = b. Set eₖ = xₖ−x⋆. We have ∇f(xₖ) = Heₖ and

f(xₖ)−f(x⋆) = eₖᵀHeₖ/2.

Take a sequence of gradient steps with step sizes η₀,η₁,… . The error after k steps is pₖ(H)e₀, where p₀ is the constant one and pₖ₊₁(t) = (1−ηₖt)pₖ(t). For example two steps have polynomial 1−(η₀+η₁)t+η₀η₁t². The order of fixed step sizes cannot change the final error in exact arithmetic. It can change the intermediate magnitudes drastically.

More generally suppose every query is the starting point plus a linear combination of earlier gradients. Conditional on the scalar coefficients along one run, induction gives a polynomial of degree at most k and constant term one for the k-th update. Multiplying an earlier error by H raises the degree bound by one and removes its constant term. Adding its scalar multiple to the initial error restores the constant one. Adaptive coefficients can change the polynomial from one run to another. This distinction will matter in lower bounds.
-/

def acmProduct (t : Int) : List Int → Int
  | [] => 1
  | h :: hs => (1-h*t)*acmProduct t hs

/-!

**Lemma 35.1 · Concatenate two schedules.** The response to a concatenated list of steps in a scalar mode is the product of the two responses.

**Proof.** The empty schedule has response one. Remove the first factor of a nonempty first list, apply the statement to its tail and reassociate. The calculation is polynomial and can be tested here with arbitrary integer inputs without a sign restriction.
-/

theorem acmAppend (t : Int) (u v : List Int) :
    acmProduct t (u++v) = acmProduct t u * acmProduct t v := by
  induction u with
  | nil => simp [acmProduct]
  | cons a u ih =>
    simp only [List.cons_append,acmProduct,ih,Int.mul_assoc]

/-!
## The right worst case

Diagonalize H orthogonally. In each eigenvector of eigenvalue λ the coordinate of e₀ is multiplied by pₖ(λ). For a fixed polynomial p, the maximum absolute value of p on the known interval bounds the relative Euclidean error. It also bounds the relative error in the energy norm √(eᵀHe), since the squared transformed coordinates have the same positive weights in numerator and denominator. The relative objective gap has the square of that factor.

These estimates are sharp over the class of quadratics with those spectral bounds if the polynomial is chosen in advance. Put the entire initial error in a direction attaining the maximum. A scalar Hessian equal to that eigenvalue suffices. If both interval endpoints must also appear, append diagonal entries for them and choose zero initial error there. This argument does not choose the polynomial after seeing its adversary.

**Proposition 35.2 · A mode cannot hide its multiplier.** For a positive initial energy w in one mode, a bound b on the squared multiplier s is equivalent to the weighted energy bound sw ≤ bw.

**Proof.** Multiply by the positive weight in one direction. In the reverse direction cancel that weight. Zero weight would make every comparison hold.
-/

theorem acmMode (s b w : Nat) (h : 0 < w) :
    s*w ≤ b*w ↔ s ≤ b := by
  constructor
  · exact fun e => Nat.le_of_mul_le_mul_right e h
  · exact fun e => Nat.mul_le_mul_right _ e

/-!

**Exercise 35.3 · Kill two modes.** A Hessian has just eigenvalues one and nine. Use steps one and one ninth. Find the final error on each mode. What is the intermediate amplification at eigenvalue nine when the larger step is first?

**Solution.** The first step kills mode one and multiplies mode nine by −8. The second kills mode nine. In reverse order the first multiplier on mode nine is zero. The cleared second factor is 9−λ. Both products vanish at the stated eigenvalues.
-/

theorem acmTwoModes :
    (1-1 : Int)*(9-1) = 0 ∧ (1-9 : Int)*(9-9) = 0 ∧
    (1-9 : Int) = -8 := by
  decide

/-!

**Exercise 35.4 · A missing eigenvalue.** Keep those two steps but insert the eigenvalue five. Show that the new mode is larger in absolute value after both steps than before either. Which piece of the design problem was left out?

**Solution.** The multiplier is (1−5)(9−5)/9 = −16/9. Killing the endpoints does not control the interior of a continuous interval. We need a polynomial that balances all possible curvatures including those between the roots.
-/

theorem acmInterior :
    ((1-5 : Int)*(9-5)).natAbs = 16 ∧ (9 : Nat) < 16 := by
  decide

/-!
# 36. The minimax polynomial

Choose a degree budget k ≥ 1 and seek the smallest possible uniform error on the entire curvature interval. The constraint at zero from Chapter 35 must remain. Without it the zero polynomial would solve an unrelated problem by assuming access to the solution.

**Figure 36 · Three oscillations.** A degree-three Chebyshev polynomial on its reference interval touches alternating upper and lower levels at the endpoints and two interior extrema.

## A normalized oscillation

Put c = (L+μ)/2 and a = (L−μ)/2. The variable x = (c−t)/a maps the spectral interval onto the interval from minus one to one and maps t zero to γ = c/a > 1. Let Tₖ be the Chebyshev polynomial given by Tₖ(cos θ) = cos(kθ). The cosine addition identity gives T₀ = 1, T₁ = x and

Tₖ₊₁(x) = 2xTₖ(x)−Tₖ₋₁(x).

Induction proves degree k. On the unit interval with both signs included the absolute value is at most one, and at xⱼ = cos(jπ/k) for j from zero to k its value alternates between one and minus one. At γ we have Tₖ(γ) = cosh(k arcosh γ) by the same recurrence. The candidate response is

p(t) = Tₖ((c−t)/a) / Tₖ(γ).

Suppose a competitor of degree at most k, also equal to one at zero, had strictly smaller uniform error. At the k+1 spectral points corresponding to xⱼ, the difference of our candidate and the competitor would have alternating strict signs. The intermediate value theorem supplies at least k distinct roots between those points. There is a further root at t zero since both are normalized there, and zero lies outside the interval. A nonzero polynomial of degree at most k cannot have those k+1 roots. This proves optimality. The contradiction uses strict improvement, so it suffices without a separate uniqueness argument.
-/

def acmCheb (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*acmCheb x (n+1)-acmCheb x n

/-!

**Lemma 36.1 · Alternation at the two ends.** The polynomials at x equal to one are always one. At minus one their values are alternating signs.

**Proof.** The first two terms have the asserted values. If a consecutive pair at minus one is z,−z, the next is 2z−z = z. The pair at one repeats unchanged. Induct on consecutive pairs.
-/

theorem acmEnds (k : Nat) :
    acmCheb 1 k = 1 ∧ acmCheb (-1) k = (-1 : Int)^k := by
  suffices h : ∀ n, acmCheb 1 n = 1 ∧ acmCheb 1 (n+1) = 1 ∧
      acmCheb (-1) n = (-1 : Int)^n ∧
      acmCheb (-1) (n+1) = -((-1 : Int)^n) from
    ⟨(h k).1,(h k).2.2.1⟩
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [acmCheb,a,b,c,d,Int.pow_succ]
    simp [Int.mul_neg]
    <;> omega

/-!
## Read the acceleration factor

Set κ = L/μ and ρ = (√κ−1)/(√κ+1). Then γ = (ρ+ρ⁻¹)/2. From the hyperbolic cosine expression we obtain the optimal uniform factor

2ρᵏ / (1+ρ raised to 2k).

Its upper bound 2ρᵏ decays at a rate determined by √κ, whereas the best single constant step repeated k times has factor ((κ−1)/(κ+1)) raised to k. When the curvature range is wide, the distinction between √κ and κ in an iteration count is decisive.

The k roots of the normalized polynomial are the positive numbers c−a cos((2j−1)π/(2k)) with j from one through k. Taking gradient steps equal to their reciprocals realizes the polynomial by Chapter 35. All roots are inside the interval. Individual factors may amplify errors, and the schedule uses the horizon k in advance. A different implementation advances the Chebyshev recurrence directly with the normalizations adjusted at each step.

**Proposition 36.2 · The reciprocal parameter.** If √κ equals u/v with u > v > 0, the quantities u−v and u+v satisfy the cleared numerator identity for γ as the mean of ρ and its reciprocal.

**Proof.** Add the squares of the difference and the sum. The cross terms cancel. The denominator uses (u−v)(u+v) = u²−v², giving γ = (u²+v²)/(u²−v²).
-/

theorem acmReciprocal (u v : Int) :
    (u-v)*(u-v)+(u+v)*(u+v) = 2*(u*u+v*v) ∧
    (u-v)*(u+v) = u*u-v*v := by
  simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_sub,
    Int.mul_comm v u]
  omega

/-!

**Exercise 36.3 · Degree two on a small interval.** For μ = 1 and L = 9 find the normalized quadratic. Verify the three alternating errors and compare their absolute value with the error of two optimal constant steps.

**Solution.** The variable is (5−t)/4. Using T₂(x) = 2x²−1 gives numerator 2(5−t)²−16 with denominator 34. The three errors are 16/34, −16/34, 16/34. Their absolute value is less than (4/5)².
-/

theorem acmDegreeTwo :
    let p := fun t : Int => 2*(5-t)^2-16
    (p 0,p 1,p 5,p 9) = (34,16,-16,16) ∧
    16*25 < 16*34 := by
  decide

/-!

**Exercise 36.4 · A strict alternation test.** Suppose a competing polynomial has scaled values u,v,w strictly between −16 and 16 at the three test points above. Check the signs of the three candidate-minus-competitor differences. Why is the root outside the interval essential?

**Solution.** The first and third differences are positive, the middle one negative. This gives two distinct interior roots, which a quadratic could have. The extra root at zero makes three and rules it out.
-/

theorem acmAlternate (u v w : Int)
    (a : u < 16) (b : -16 < v) (c : w < 16) :
    0 < 16-u ∧ -16-v < 0 ∧ 0 < 16-w := by
  omega

/-!
# 37. The heavy ball on a quadratic

A schedule depending on a final horizon can be inconvenient. Consider the fixed recurrence proposed by Polyak, with two pieces of information carried forward,

xₖ₊₁ = xₖ − η∇f(xₖ) + β(xₖ−xₖ₋₁).

Initialize x₋₁ = x₀ unless two initial positions are specified. On a quadratic each eigenmode of curvature λ evolves by the second order recurrence with characteristic polynomial

z² − (1+β−ηλ) z + β.

The roots can be complex. Their moduli govern the asymptotic behavior of the two-dimensional state consisting of consecutive errors. A repeated root can introduce a factor linear in the iteration number.

## Match the endpoints

Choose ρ as in Chapter 36. Set β = ρ² and η = 4/(√L+√μ)². Then ημ = (1−ρ)² and ηL = (1+ρ)². Consequently the middle coefficient 1+β−ηλ varies from 2ρ to −2ρ. At the endpoints the polynomial has repeated root ρ or −ρ. In the interior it has conjugate roots whose product is ρ², so both have modulus ρ. Every eigenmode has the same spectral radius. This explains the exceptional performance one can see on long runs with a fixed quadratic.

There is also an optimality argument within this two-parameter family. Assume every characteristic root at the two endpoints has modulus at most r < 1. Evaluate the polynomial at one. Its value is ηλ and it factors as the product of one minus each root. The triangle and reverse triangle inequalities put each factor in modulus between 1−r and 1+r. For positive step size it follows that

(1−r)² ≤ ημ,     ηL ≤ (1+r)².

Dividing yields √κ ≤ (1+r)/(1−r), or r ≥ ρ. Thus no constant positive step and constant real momentum can make the worst endpoint spectral radius smaller. The argument optimizes the state recurrence. The finite-horizon norm for a prescribed initialization is a different objective.
-/

def acmMid (b s lam : Int) := 1+b-s*lam

/-!

**Proposition 37.1 · A cleared endpoint constraint.** Write √κ = u/v and r = a/b with positive denominators. If u(b−a) ≤ v(b+a), then b(u−v) ≤ a(u+v). In fact the conditions are equivalent.

**Proof.** Expand both products in the first inequality and move the terms containing a to the right. The resulting inequality is the second after commuting scalar factors.
-/

theorem acmOptimal (u v a b : Int) :
    u*(b-a) ≤ v*(b+a) ↔ b*(u-v) ≤ a*(u+v) := by
  simp only [Int.mul_sub,Int.mul_add]
  rw [Int.mul_comm b u,Int.mul_comm b v,
    Int.mul_comm a u,Int.mul_comm a v]
  omega

/-!
## Resolve a repeated root

With repeated root z the recurrence has coefficients 2z and −z². Any sequence (a+bk)zᵏ satisfies it by substitution. If z is nonzero the first two entries determine a and b and hence give all solutions. For zero initial velocity and unit initial error the first updated error is 1−ηλ = 2z−z². Thus the exact response at time k is

(1+k(1−z)) zᵏ.

At the upper endpoint z = −ρ, this can grow in absolute value for several steps. The asymptotic radius comparison gives no assurance that each of those steps decreases the objective.

**Lemma 37.2 · The linear prefactor.** The affine coefficient a+bk obeys the centered second difference equation. This is the cancellation obtained on factoring the common power z raised to k+2 from the repeated-root recurrence.

**Proof.** Expand the coefficients at k, k+1 and k+2. The constant contribution and both copies of the increment cancel.
-/

theorem acmLinearFactor (a b k : Int) :
    a+b*(k+2) = 2*(a+b*(k+1))-(a+b*k) := by
  simp only [Int.mul_add]
  omega

/-!

**Exercise 37.3 · A transient increase.** Set μ = 1 and L = 25. Compute the tuned parameters and the first two updated errors at λ = 25 from initial error one and zero velocity. Compare the second error with the radius squared.

**Solution.** We have ρ = 2/3, β = 4/9 and η = 1/9. The first error is −16/9. The second is 52/27 since the recurrence coefficient is −12/9. The radius squared is just 4/9. Even the first step increases the objective on this mode.
-/

theorem acmTransient :
    (9-25 : Int) = -16 ∧
    (-12 : Int)*(-16)-4*9 = 3*52 ∧ 52 > 3*4 := by
  decide

/-!

**Exercise 37.4 · Why the Chebyshev method can differ.** For the same interval compare the optimal degree one error with the absolute first heavy-ball error on the upper mode. Does the spectral radius result predict equality?

**Solution.** The optimal constant step for one iteration is 2/26 and the worst factor is 24/26. The heavy-ball first factor is 16/9 on the upper mode, which is larger. The spectral radius minimizes a long-run quantity for a recurrence that keeps two positions. A degree one minimax problem optimizes the first output.
-/

theorem acmOneStep :
    (24 : Nat)*9 < 16*26 ∧ 24 < 26 ∧ 16 > 9 := by
  decide

/-!
# 38. A cycle hidden between quadratic regions

On a smooth convex function the local curvature can change as the iteration crosses between regions. Stability of every constant-curvature recurrence does not suffice for stability of the resulting sequence. We analyze a one-dimensional construction of Lessard, Recht and Packard, including a check that the usual initialization can approach a cycle.

## A continuous gradient

Define g on the real line by the following three affine pieces. Use 25x up to one, x+24 between one and two, and 25x−24 from two onwards. The endpoint values match. Let f be the integral of g from zero to x. It has a unique minimizer at zero. For any x < y, the slope of the secant of g is a weighted average of the slopes of the pieces cut by the interval. Thus the gradient is 25-Lipschitz and g(x)−x is nondecreasing. By integration f is one-strongly convex.

Use the tuned parameters of Chapter 37. If the current position is x and the previous one is y, the next position is

(13x − 4y − g(x))/9.

Only the outer pieces will be visited in the example. Seek a period-three orbit p,q,r with p,q below one and r above two. The three equations are

12p+9q+4r = 0,    4p+12q+9r = 0,    9p+4q+12r = 24.

Elimination gives the numerators 792, −2208 and 2592 over the common denominator 1225. Substitution checks the three equations and the inequalities placing the points in the intended pieces. This already gives a nonconvergent trajectory with two chosen initial positions.
-/

def acmGradNum (x d : Int) :=
  if x ≤ d then 25*x else if x ≤ 2*d then x+24*d else 25*x-24*d

def acmHBNum (y x d : Int) := 13*x-4*y-acmGradNum x d

/-!

**Proposition 38.1 · A closed orbit.** Applying the scaled update successively at p,q,r returns to the initial ordered pair. All three states are distinct.

**Proof.** Evaluate the gradient using the scaled coordinates. Since the next denominator in an unsimplified step is nine times the original denominator, compare with nine times the expected numerator at each update.
-/

theorem acmCycle :
    acmHBNum 2592 792 1225 = 9*(-2208) ∧
    acmHBNum 792 (-2208) 1225 = 9*2592 ∧
    acmHBNum (-2208) 2592 1225 = 9*792 ∧
    (-2208 : Int) < 792 ∧ (792 : Int) < 2592 := by
  decide

/-!
## Attraction from a stationary start

Take both initial positions equal to 33/10. Starting at index zero the first four positions are 33/10, −16/5, 14/5 and 16/45. Continue with the signed numerator recurrence below. At indices eleven and twelve the positions are 212192/98415 and 545128/885735. They differ from the orbit values r and p respectively by less than 1/22 each. The recursion stores the old and current numerator on the same positive denominator. Increasing that denominator by a factor of nine costs no rounding.
-/

structure AcmHB where
  old : Int
  now : Int
  den : Int

def acmRun : Nat → AcmHB
  | 0 => ⟨33,33,10⟩
  | k+1 =>
    let z := acmRun k
    ⟨9*z.now,acmHBNum z.old z.now z.den,9*z.den⟩

/-!

**Exercise 38.2 · Enter a small neighborhood.** Check the two exact fractions at indices eleven and twelve, retaining the common denominator until the last comparison.

**Solution.** At step twelve the old entry represents index eleven. Multiply each stored numerator by the proposed denominator and compare with the stored denominator times the proposed numerator. This tests the full sequence of branch choices in the gradient routine.
-/

theorem acmEntered :
    let z := acmRun 12
    0 < z.den ∧ z.old*98415 = z.den*212192 ∧
    z.now*885735 = z.den*545128 := by
  decide

/-!
While current positions agree with the outer pieces of their orbit partners, their differences satisfy the repeated-root recurrence with z = −2/3. Let u,v be the errors at indices eleven and twelve. At index twelve plus j the predicted error is

(−2/3) raised to j times ((j+1)v + (2/3)ju).

The formula gives v at j zero and the next error by direct substitution. Chapter 37 proves all later terms. If both initial errors have absolute value below 1/22, the absolute error at j is below 1/22 times a multiplier equal to (1+5j/3) times the j-th power of 2/3. It is less than two. Check j = 0,1,2 directly and observe it is nonincreasing from two onward.

**Lemma 38.3 · The invariant margin.** Both initial differences are below 1/22 in absolute value. The bound 2/22 on later errors lies strictly below the smallest distance of an orbit point from the edge of its own region.

**Proof.** Cross multiply the two differences by the product of their denominators. The nearest boundary is two at r, at distance 142/1225. Both other margins exceed this. Thus the predicted iterates remain in their regions, proving by induction that the recurrence used to predict them stays valid.
-/

theorem acmMargins :
    22*(212192*1225-2592*98415 : Int).natAbs < 98415*1225 ∧
    22*(545128*1225-792*885735 : Int).natAbs < 885735*1225 ∧
    2*1225 < 22*142 := by
  decide

/-!

**Exercise 38.4 · Control all later multipliers.** Verify the first three comparisons and the inequality proving monotonicity for j at least two. What is the limit of the three residue subsequences?

**Solution.** The first three multipliers are 1,16/9 and 52/27. The next-to-current ratio is 2(8+5j) divided by 3(3+5j), at most one when j ≥ 2. Each affine prefactor times the geometric power tends to zero, so the subsequences approach the three distinct orbit values.
-/

theorem acmAllLater (j : Nat) (h : 2 ≤ j) :
    16 < 2*9 ∧ 52 < 2*27 ∧
    2*(8+5*j) ≤ 3*(3+5*j) := by
  omega

/-!
This example concerns one tuning. A stronger obstruction for the family of heavy-ball parameters on general smooth strongly convex functions is developed by Goujaud, Taylor and Dieuleveut. The lesson for the next chapters is to demand a proof that remains valid when curvature varies along a trajectory.
-/

/-!
# 39. Store the lower models

To pass beyond quadratics, consider an L-smooth convex differentiable function f on a finite-dimensional Euclidean space with a minimizer x⋆. Fix a starting point x₀ and let R = ‖x₀−x⋆‖. Each gradient evaluation at y gives a global affine lower model

ℓᵧ(u) = f(y) + ⟨∇f(y),u−y⟩.

It also permits a step of length 1/L along the negative gradient, lowering the value from f(y) by at least ‖∇f(y)‖²/(2L). The first piece of information concerns every possible minimizer. The second concerns one new point. We will connect them by maintaining an inequality between a function value and a minimized aggregate of models.

## A quadratic with a moving center

Start with ψ₀(u) = ‖u−x₀‖²/2. At step k choose a positive weight a and a point y, and form ψₖ₊₁ = ψₖ + aℓᵧ. Let Aₖ be the sum of all weights through step k, with A₀ = 0 and Aₖ₊₁ = Aₖ+a. The aggregate has the form

ψₖ(u) = mₖ + ‖u−zₖ‖²/2,

where mₖ is its minimum. Write g = ∇f(y). Completing the square gives the updates

zₖ₊₁ = zₖ−ag,

mₖ₊₁ = mₖ + a(f(y)+⟨g,zₖ−y⟩) − a²‖g‖²/2.

Only one vector and one scalar are needed for the aggregate. Neither requires storing old gradients. The weights have the units of inverse curvature. In particular the squared norm term in the minimum update is proportional to the square of the step weight.

For the coordinate identities below let q be the product of weight and gradient in one coordinate. Summing these identities gives the Euclidean formulas.
-/

def acmShiftedSquare (u z q : Int) :=
  (u-z)*(u-z)+2*q*(u-z)

/-!

**Lemma 39.1 · Complete the aggregate square.** Adding twice a linear term q times the displacement to the squared displacement moves the center from z to z−q and subtracts q² from the minimum.

**Proof.** Write the new displacement as (u−z)+q and expand its square. The cross terms give exactly the added linear term and the remaining constant is q².
-/

theorem acmComplete (u z q : Int) :
    acmShiftedSquare u z q =
      (u-(z-q))*(u-(z-q))-q*q := by
  unfold acmShiftedSquare
  rw [show u-(z-q) = (u-z)+q by omega]
  rw [Int.add_mul,Int.mul_add,Int.mul_add q,Int.mul_comm (u-z) q]
  rw [Int.mul_assoc 2 q]
  omega

/-!
## A lower bound with a radius

For any u, model validity gives ψₖ(u) ≤ ‖u−x₀‖²/2 + Aₖ f(u). In particular mₖ ≤ R²/2 + Aₖ f(x⋆). With a known upper bound on R and positive Aₖ, this produces a lower bound on the optimal value. The bare minimum mₖ divided by Aₖ need not be a lower bound. The initial quadratic is positive at most possible minimizers.

Suppose we also maintain Aₖ f(xₖ) ≤ mₖ. Then Aₖ times the objective gap is at most R²/2. The true mₖ can be followed as a diagnostic even when the algorithm does not need it to generate the iterates. The initial inequality holds exactly since both terms vanish at k zero. Chapter 40 will derive the rule that propagates it.

**Proposition 39.2 · Chain the two certificates.** In integer units let m be twice the model minimum and h bound the squared radius. If 2Af ≤ m ≤ h+2Af⋆, then 2A(f−f⋆) ≤ h even when the objective values are negative.

**Proof.** Combine the two inequalities and subtract the same product 2Af⋆. Keeping a signed model value avoids any truncation when a loss is shifted by a constant.
-/

theorem acmCertificate (A f v m h : Int)
    (p : 2*A*f ≤ m) (q : m ≤ h+2*A*v) :
    2*A*(f-v) ≤ h := by
  rw [Int.mul_sub]
  omega

/-!

**Exercise 39.3 · The uncorrected minimum.** Let f(u) be u²/2, x₀ equal to two and the first query y equal to zero with weight one. Then change y to one. In which case does the bare aggregate minimum exceed the true optimum?

**Solution.** At zero the tangent vanishes and the aggregate minimum is zero. At one the tangent is u−1/2 and the aggregate is (u−2)²/2+u−1/2. Its minimum at one is one, exceeding the true optimum zero. Subtracting the radius correction of two restores a valid lower estimate.
-/

theorem acmBareModel (u : Int) :
    (u-2)*(u-2)+2*u-1 = (u-1)*(u-1)+2 ∧
    (0 : Int) < 2 ∧ (2 : Int)-4 ≤ 0 := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

/-!

**Exercise 39.4 · Changing the origin of values.** Add a scalar c to every function value without changing the gradients. What happens to zₖ, mₖ and the test comparing the current weighted value with the minimum, for a fixed schedule and fixed query points?

**Solution.** The center stays fixed since the gradients agree. The minimum increases by Aₖc, exactly as does the weighted current value. The test is invariant. This justifies using negative objectives without shifting the analysis to a positive scale.
-/

theorem acmValueShift (A c m f : Int) :
    A*(f+c) ≤ m+A*c ↔ A*f ≤ m := by
  rw [Int.mul_add]
  omega

/-!
# 40. Derive the accelerated step

Assume the certificate of Chapter 39 at the current state. Suppress the subscript k and mark new quantities with a prime. Let A′ = A+a. We want to verify A′f(x′) ≤ m′ after one gradient query. Two terms in the lower estimate for m′ will dictate the algorithm.

**Figure 40 · A lower model accumulates.** Each new gradient supports a lower model. An estimate of its minimum controls the weighted objective gap.

## Choose the interpolation point

Convexity at y gives f(x) ≥ f(y)+⟨g,x−y⟩ with g = ∇f(y). Insert this in m ≥ Af(x), then apply the exact update for m′. We obtain

m′ ≥ A′f(y) + ⟨g, A(x−y)+a(z−y)⟩ − a²‖g‖²/2.

Choose y = (Ax+az)/A′. This makes the inner product vanish before g is known. Next choose x′ = y−g/L. The descent inequality bounds A′f(x′) above by A′f(y)−A′‖g‖²/(2L). To guarantee the new certificate it suffices to choose La² ≤ A′. The new center z′ = z−ag completes the update. It uses the same gradient as x′, so the two movements together cost only one new oracle call.

This is one form of Nesterov acceleration. Its weights derive from the different quadratic prices of a direct gradient step and of changing the minimum of a lower model. There is no hypothesis on eigenvalues along the run.
-/

def acmBalance (A a x z y : Int) := A*(x-y)+a*(z-y)

/-!

**Lemma 40.1 · Interpolation cancels the unknown gradient.** The coefficient of g is zero whenever the cleared weighted-average equation holds in a coordinate.

**Proof.** Expand the two differences and collect the two occurrences of y into (A+a)y. The stated equation cancels the remaining terms. Zero initial A is allowed, so the first query is the initial center.
-/

theorem acmBlend (A a x z y : Int)
    (h : (A+a)*y = A*x+a*z) : acmBalance A a x z y = 0 := by
  unfold acmBalance
  rw [Int.add_mul] at h
  rw [Int.mul_sub,Int.mul_sub]
  omega

/-!
## An explicit schedule

The largest positive a satisfying the quadratic comparison is (1+√(1+4LA))/(2L). We may instead use a smaller predetermined number to simplify the rate proof. On step k+1 take a = (k+2)/(2L) with k starting at zero. Summing the weights gives Aₖ = k(k+3)/(4L). Indeed the first k numerators are the integers from two to k+1. Now 4L times the slack Aₖ₊₁−La² equals (k+1)(k+4)−(k+2)² = k. The comparison holds for every k, with equality on the first step.

Consequently after k ≥ 1 calls,

f(xₖ)−f(x⋆) ≤ 2LR²/(k(k+3)).

The proof used an unknown R only in the final comparison. Running the method requires L and the iteration number. This distinction between the inputs to an algorithm and the inputs to a numerical certificate will recur when we consider restart.
-/

def acmWeight (k : Nat) := k*(k+3)

/-!

**Theorem 40.2 · Two identities for the schedule.** In units of 1/(4L), the aggregate increases by 2(k+2) and the next aggregate dominates the square (k+2)² with slack exactly k.

**Proof.** Expand both sides of the two identities. In the increment the quadratic terms cancel. For the slack the surviving linear coefficient is one and the constants cancel.
-/

theorem acmSchedule (k : Nat) :
    acmWeight (k+1) = acmWeight k + 2*(k+2) ∧
    acmWeight (k+1) = (k+2)^2+k := by
  simp only [acmWeight,Nat.pow_two,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_one]
  omega

/-!

**Exercise 40.3 · An exact call count.** For LR² = 200 and a desired gap of at most one, find the smallest k certified by the explicit schedule. Show how to exclude all smaller positive k without testing them individually.

**Solution.** We need k(k+3) at least 400. At eighteen the product is 378 and at nineteen it is 418. Both factors are nondecreasing on the nonnegative integers, so no earlier index qualifies.
-/

theorem acmCalls (k : Nat) :
    400 ≤ acmWeight k ↔ 19 ≤ k := by
  unfold acmWeight
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have j : k*(k+3) ≤ 18*21 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro h
    have j : 19*22 ≤ k*(k+3) :=
      Nat.mul_le_mul h (by omega)
    omega

/-!

**Exercise 40.4 · Where the minimum went.** For the optimal weight satisfying La² = A′, derive x′ as a convex combination of the old x and the new z′. Why does this formula change if the inequality is strict?

**Solution.** The combination (Ax+az′)/A′ equals y−a²g/A′. At equality its gradient coefficient is exactly 1/L. A smaller weight shortens the gradient displacement obtained by that combination. The direct step in the original algorithm remains y−g/L.
-/

theorem acmRecover (A a x z y g : Int)
    (h : A*x+a*z = (A+a)*y) :
    A*x+a*(z-a*g) = (A+a)*y-a*a*g := by
  rw [Int.mul_sub, ← Int.mul_assoc a a g]
  omega

/-!
# 41. A contracting model under strong convexity

Suppose now that f is μ-strongly convex with 0 < μ ≤ L. Instead of accumulating affine minorants with ever larger total weight, we can average quadratic minorants of fixed curvature. The average forgets an old error at a geometric rate. The position at which to evaluate the next gradient will again be forced by cancellation.

## A different initial model

Use ψ₀(u) = f(x₀) + μ‖u−x₀‖²/2. This auxiliary function starts above the optimal value at its minimum. It need not be a global lower bound on f. At a new query y define

hᵧ(u) = f(y)+⟨g,u−y⟩+μ‖u−y‖²/2,     g = ∇f(y).

Strong convexity gives hᵧ(u) ≤ f(u) for all u. With τ = √(μ/L), update ψ′ = (1−τ)ψ+τhᵧ. The value ψ′(x⋆)−f(x⋆) is at most (1−τ) times ψ(x⋆)−f(x⋆). This inequality does not yet tell us the value of the iterate. We will maintain f(x) ≤ min ψ.

Write ψ(u) = m+μ‖u−z‖²/2 and set w = (1−τ)z+τy. Completing squares in the two quadratic terms and then in the gradient term gives a new center and minimum

z′ = w − τg/μ,

m′ = (1−τ)m + τf(y) + τ(1−τ)⟨g,z−y⟩ + μτ(1−τ)‖z−y‖²/2 − τ²‖g‖²/(2μ).

The term with the squared distance between the two old centers is nonnegative. The factor on the gradient inner product arises because w−y = (1−τ)(z−y).
-/

def acmCentered (u z : Int) := (u-z)*(u-z)

/-!

**Lemma 41.1 · An average of two squares.** For centers z and y, the sum of the two squared displacements equals twice the squared displacement from their midpoint plus half their squared separation. Verify this without fractions.

**Proof.** Multiply by two. The result equals the square of 2u−z−y plus the square of z−y. For general weights the same expansion uses the identity that the weighted deviations of the two centers from their mean sum to zero.
-/

theorem acmMidpoint (u z y : Int) :
    2*(acmCentered u z+acmCentered u y) =
      (2*u-z-y)*(2*u-z-y)+acmCentered z y := by
  unfold acmCentered
  rw [show 2*u-z-y = (u-y)+(u-z) by omega,
      show z-y = (u-y)-(u-z) by omega]
  have h := (acmReciprocal (u-y) (u-z)).1
  omega

/-!
## Close the loop

Use m ≥ f(x) and f(x) ≥ f(y)+⟨g,x−y⟩. The coefficient of the gradient in the resulting lower bound is

(1−τ)(x−y+τ(z−y)).

Choose y = (x+τz)/(1+τ). The coefficient vanishes, and τ²/μ = 1/L. Dropping the nonnegative center separation gives m′ ≥ f(y)−‖g‖²/(2L) ≥ f(x′) with x′ = y−g/L. This proves the invariant including τ equal to one. No division by 1−τ was used.

After k steps we obtain the stronger energy bound

f(xₖ)−f(x⋆) + μ‖zₖ−x⋆‖²/2 ≤ (1−τ)ᵏ times (f(x₀)−f(x⋆)+μR²/2).

Indeed the left side is at most ψₖ(x⋆)−f(x⋆). Strong convexity bounds the initial parenthesis by twice the initial objective gap. Thus the objective gap shrinks with an exponent proportional to k divided by √κ.
-/

def acmScaledGap (e : Nat → Nat) (b k : Nat) := b^k * e k

/-!

**Theorem 41.2 · Iterate a rational contraction.** Let a nonnegative sequence e satisfy b times its next value at most a times its current value at every step. Then b raised to k times its k-th value is at most a raised to k times its initial value.

**Proof.** Multiply the last step inequality by b raised to the previous index. Commute a past that power and apply induction. This models an energy contraction after common scaling and includes zero contraction.
-/

theorem acmDecay (e : Nat → Nat) (a b : Nat)
    (h : ∀ k, b*e (k+1) ≤ a*e k) (k : Nat) :
    acmScaledGap e b k ≤ a^k*e 0 := by
  unfold acmScaledGap
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    calc
      _ ≤ b^k*(a*e k) := Nat.mul_le_mul_left _ (h k)
      _ = a*(b^k*e k) := by ac_rfl
      _ ≤ a*(a^k*e 0) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-!

**Exercise 41.3 · Why curvature must be certified.** Let f(x) = x²/2. Use a claimed strong convexity parameter two in the model at y equal to one. Test it at zero and identify the failed inequality.

**Solution.** The proposed model at zero gives one half minus one plus one, or one half. The true value is zero. The contraction of the auxiliary value at the optimum already lacks justification before choosing any momentum formula.
-/

theorem acmBadCurvature :
    (1-2+2 : Int) > 0 ∧ (1-2+1 : Int) = 0 := by
  decide

/-!

**Exercise 41.4 · A finite horizon comparison.** If κ = 16, show that thirteen steps certify a gap at most one twentieth of the initial gap using the factor two above. Does twelve suffice by the same bound?

**Solution.** The contraction is three quarters. Compare 40 times three raised to the step count with the same power of four. The test first succeeds at thirteen since it fails at twelve and the bound decreases monotonically.
-/

theorem acmThirteen :
    40*3^13 ≤ (4 : Nat)^13 ∧ 40*3^12 > (4 : Nat)^12 := by
  decide

/-!
# 42. Where to evaluate the gradient

A program stores two consecutive iterates, while Chapter 41 used an iterate and the center of a model. Eliminating the center clarifies the difference between heavy ball and the accelerated method. It also reveals a vulnerability to using the wrong point in an oracle call.

## A two-position implementation

For the fixed-curvature schedule use the symbols of Chapter 41. The interpolation equation gives τz = (1+τ)y−x. Multiplying the center update by τ and using τ²/μ = 1/L yields

τz′ = (1−τ)((1+τ)y−x)+τ²y−g/L = x′−(1−τ)x.

Substitute this into (1+τ)y′ = x′+τz′. Rearrangement gives

y′ = x′ + β(x′−x),     β = (1−τ)/(1+τ).

Initialize x₋₁ = x₀. In each step extrapolate from the two positions to y, then query g at y and set x′ = y−g/L. The extrapolation is performed before evaluating the gradient. Heavy ball uses the gradient at x. On a quadratic mode of eigenvalue λ the new recurrence reads

eₖ₊₁ = (1−λ/L)((1+β)eₖ−βeₖ₋₁).

Its effective momentum is β(1−λ/L), which vanishes at the upper endpoint. In contrast the coefficient of the previous iterate in Chapter 37 did not depend on λ.
-/

def acmExtrap (x y b : Int) := x+b*(x-y)

/-!

**Proposition 42.1 · Eliminate one state.** Suppose two cleared center identities hold, so u is the scaled new center and y is the next query. Then the displacement from the new iterate has the stated momentum numerator.

**Proof.** Substitute u in the interpolation equation, subtract the scaled new iterate from both sides and factor out 1−τ. The scalar check uses τ = a/b with a common denominator.
-/

theorem acmEliminate (a b u x y z : Int)
    (h : u = b*z-(b-a)*x) (j : (b+a)*y = b*z+u) :
    (b+a)*(y-z) = (b-a)*(z-x) := by
  rw [Int.mul_sub,Int.mul_sub (b-a),j,h,Int.add_mul,
    Int.sub_mul,Int.sub_mul]
  omega

/-!
## A local diagnostic

Let a quadratic oracle with L = 10 receive x = 1, x₋₁ = 0 and β = 1/2. For the mode λ = 10 the extrapolated point is 3/2. The prescribed update is zero. A program evaluating at x instead returns 1/2. This test exercises the order of operations even if both methods use the same number of vectors and exhibit fast convergence on some data. Test more than the first step, since the first extrapolation is trivial at a zero-velocity start.

**Exercise 42.2 · Find the discrepancy in any mode.** Compare the two gradient locations starting from extrapolation y and current x. Multiply the difference between the two new iterates by L. How does it depend on λ?

**Solution.** The point y itself cancels. The discrepancy of the update querying y minus the one querying x is λ(x−y) after scaling. It vanishes in a flat mode and can be large at high curvature.
-/

theorem acmQuery (L lam x y : Int) :
    (L*y-lam*y)-(L*y-lam*x) = lam*(x-y) := by
  rw [Int.mul_sub]
  omega

/-!
## A variable coefficient in the convex case

Return to Chapter 40 with the equality weights A′ = La². Put t = La on the present step. Then A′ = t²/L and A = (t²−t)/L. At the next step the parameter s satisfies s²−s = t². Starting with A zero gives t equal to one on the first step. The equality version of Exercise 40.4 gives z′ = t x′−(t−1)x. The next interpolation places weight 1/s on z′ and the rest on x′, giving

y′ = x′ + ((t−1)/s)(x′−x).

This is the familiar recurrence behind a proximal algorithm in Chapter 44. Substituting the explicit smaller schedule of Chapter 40 into this formula without rederiving the identity would be incorrect. The elimination used equality in the weight equation.

**Lemma 42.3 · The variable coefficient.** If the new center is the affine combination determined by t, and s times the next query is the sum of that center and s−1 copies of the new position, the proposed displacement follows.

**Proof.** Expand the two center expressions. Subtract s times the new position. What remains is t−1 times its difference from the previous position.
-/

theorem acmVariable (s t x z u y : Int)
    (h : u = t*z-(t-1)*x) (g : s*y = (s-1)*z+u) :
    s*(y-z) = (t-1)*(z-x) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.one_mul] at h g ⊢
  omega

/-!

**Exercise 42.4 · A boundary case.** If μ equals L, what becomes of the extrapolation in the strongly convex schedule? Prove directly that the gradient step is exact for an unconstrained differentiable function satisfying both bounds.

**Solution.** Then τ is one and β is zero. The lower and upper quadratic models with curvature L agree everywhere, so f equals either model about any query point. Its minimizer is the gradient step. Equivalently the upper and lower inequalities squeeze the new value to the optimum, as the scalar implication records.
-/

theorem acmExactBoundary (f model optimum : Int)
    (h : optimum ≤ f) (g : f ≤ model) (m : model = optimum) :
    f = optimum := by
  omega

/-!
# 43. A lower model from a proximal step

Consider F = f+h, where f is convex and differentiable with L-Lipschitz gradient, L positive, and h is proper, lower semicontinuous and convex. Work in Euclidean space, assume f is defined everywhere and take a minimizer x⋆ of F. We revisit the proximal gradient step to prepare for acceleration. The key issue is which information at an extrapolated query is actually needed. In particular h(y) can be infinite.

## The comparison inequality

Given y choose x′ as the minimizer over x of

h(x) + f(y) + ⟨∇f(y),x−y⟩ + L‖x−y‖²/2.

This model is strongly convex and has a unique minimizer. To see existence use an affine minorant of the closed proper convex h, available by separation in finite dimensions. Together with the positive quadratic it forces bounded sublevel sets. Closedness then gives attainment. Smoothness makes the model value at x′ at least F(x′). For any u in the domain of h, strong convexity of the model subtracts L‖u−x′‖²/2 from its value at u to bound that minimum above. Finally convexity gives f(y)+⟨∇f(y),u−y⟩ ≤ f(u). Combining all three steps yields

F(x′)−F(u) ≤ L(‖u−y‖²−‖u−x′‖²)/2.

This inequality only uses the values of h at u and x′. It applies to a projection onto a closed convex set even if extrapolation left the set, provided the smooth part has the stated domain.
-/

def acmDelta (u y z : Int) :=
  acmCentered u y - acmCentered u z

/-!

**Lemma 43.1 · Three comparisons in order.** In doubled units let q and m be the model values at the candidate and the comparator. If the true candidate value is at most q, q plus the strong convexity correction is at most m, and m is bounded by the true comparator value plus the input quadratic, the comparison inequality follows.

**Proof.** Subtract the comparator value and the strong convexity correction from the chain of inequalities. This preserves the sign of the distance difference even when the comparator is closer to the input.
-/

theorem acmThreeBounds (F U q m inCost outCost : Int)
    (h : F ≤ q) (j : q+outCost ≤ m) (k : m ≤ U+inCost) :
    F-U ≤ inCost-outCost := by
  omega

/-!
## A new affine minorant

Define G = L(y−x′). Expanding the two squares in the comparison inequality gives

F(u) ≥ F(x′) + ‖G‖²/(2L) + ⟨G,u−y⟩.

Thus a lower model based at y is available even when the objective there is infinite. Its intercept is determined by the output of the proximal step and the squared norm of the gradient mapping. In the smooth case h zero the intercept is at most f(y) by descent. The new minorant can then be weaker than the ordinary tangent but has exactly the structure needed to cancel the cost of moving the auxiliary center.

To apply Chapter 40 replace g by G in the center update, and replace f(y) in its affine model by the new intercept. The minimized aggregate loses a²‖G‖²/2 but gains A′‖G‖²/(2L) beyond A′F(x′). The old iterate belongs to the domain of h if we start there. Consequently the same weighted certificate propagates and gives a rate for the full composite gap. Evaluating the intercept is useful in the proof. The algorithm needs only the proximal output to recover G.

**Proposition 43.2 · The intercept correction.** In a scalar coordinate the difference of the two squared distances in the comparison inequality equals twice the product of y−x′ and y−u minus (y−x′)².

**Proof.** Write the second displacement as (u−y)+(y−x′). Expand its square, cancel the first squared displacement and collect the two mixed terms.
-/

theorem acmIntercept (u y z : Int) :
    acmDelta u y z = 2*(y-z)*(y-u)-(y-z)*(y-z) := by
  unfold acmDelta acmCentered
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc]
  rw [Int.mul_comm u y,Int.mul_comm u z,Int.mul_comm z y]
  omega

/-!

**Exercise 43.3 · Extrapolation outside a feasible interval.** Minimize x²/2 over the nonnegative half line, using curvature bound L = 2. Start one step at y equal to −2. Find x′, G and the affine minorant. Test its value at u equal to zero.

**Solution.** The unconstrained step goes to −1 and projection gives zero. The gradient mapping is −4. The intercept is four and the affine minorant is 4−4(u+2). Its value at zero is minus four, safely below the true zero. For all nonnegative u it remains nonpositive.
-/

theorem acmOutside (u : Int) (h : 0 ≤ u) :
    4-4*(u+2) ≤ 0 ∧ 4-4*(0+2 : Int) = -4 := by
  omega

/-!

**Exercise 43.4 · Diagnose a fixed point.** Show that G vanishes exactly at a minimizer, without assuming differentiability of h. Use a scalar minimum comparison to justify the reverse implication.

**Solution.** If G vanishes then the affine lower model says F(u) ≥ F(x′) for every feasible u and y equals x′. Conversely, if y minimizes F, set u = y in the comparison inequality. The nonnegative gap is bounded above by minus a positive multiple of the squared displacement. Both must vanish.
-/

theorem acmFixed (gap cost : Int) (h : 0 ≤ gap)
    (j : 0 ≤ cost) (k : gap ≤ -cost) : gap = 0 ∧ cost = 0 := by
  omega

/-!
# 44. FISTA and a telescoping distance

The fast iterative shrinkage-thresholding algorithm of Beck and Teboulle is often presented as a short recurrence with a square root. We will derive a potential directly from the comparison inequality, so that every shift of index has a visible purpose.

## Fix an indexing convention

Let x₀ belong to the domain of h. Start at y₁ = x₀ and t₁ = 1. At step k ≥ 1 take the proximal gradient step of Chapter 43 from yₖ, calling the result xₖ. Choose the positive solution of

tₖ₊₁²−tₖ₊₁ = tₖ².

Then set yₖ₊₁ = xₖ + ((tₖ−1)/tₖ₊₁)(xₖ−xₖ₋₁). In the first step the next extrapolation has zero momentum. The explicit positive root is (1+√(1+4tₖ²))/2. It lies between tₖ+1/2 and tₖ+1 by squaring the positive quantities in these comparisons. Thus tₖ ≥ (k+1)/2.

Write dₖ = F(xₖ)−F(x⋆) and zₖ = tₖxₖ−(tₖ−1)xₖ₋₁, with z₀ = x₀. For the step with t = tₖ define u as the convex combination of xₖ₋₁ and x⋆ with respective weights 1−1/t and 1/t. Convexity gives F(u)−F(x⋆) ≤ (1−1/t)dₖ₋₁. The comparison inequality multiplied by 2t² gives

2t² dₖ ≤ 2(t²−t)dₖ₋₁ + L‖t(yₖ−u)‖² − L‖t(xₖ−u)‖².

The second displacement is zₖ−x⋆. The first is zₖ₋₁−x⋆ by the extrapolation formula, including the initial case. This is the cancellation behind the method.
-/

def acmAux (t x old : Int) := t*x-(t-1)*old

/-!

**Lemma 44.1 · The first displacement.** Suppose the extrapolation satisfies t(y−x) = (s−1)(x−w). Then ty minus the scaled comparator (t−1)x+x⋆ equals the previous auxiliary point sx−(s−1)w minus x⋆.

**Proof.** Expand the extrapolation equation. Replace ty−tx in the displacement by the right hand side. Collect the remaining copy of x.
-/

theorem acmDisplacement (t s y x w opt : Int)
    (h : t*(y-x) = (s-1)*(x-w)) :
    t*y-((t-1)*x+opt) = acmAux s x w-opt := by
  unfold acmAux
  simp only [Int.mul_sub, Int.sub_mul, Int.one_mul] at h ⊢
  omega

/-!
## Telescope the energy

Move the last squared term to the left. For k at least two replace t²−t by the previous parameter squared. At k one this coefficient vanishes. It follows by induction that

2tₖ²dₖ + L‖zₖ−x⋆‖² ≤ L‖x₀−x⋆‖².

In particular the objective gap is at most 2LR²/(k+1)². This argument permits a smaller tₖ ≥ 1 if tₖ²−tₖ is at most tₖ₋₁² and the extrapolation uses the actual parameters. The growth estimate for tₖ would then have to be checked separately. The potential decreases even though the objective can rise between iterates. A proof about a sum of two nonnegative terms is sensitive to which term is discarded.
-/

def acmPotential (t d e : Nat) := 2*t*t*d+e

/-!

**Theorem 44.2 · A step of the potential.** If the cleared comparison bounds the new energy by 2(t²−t) times the old gap plus the old distance term, and t²−t ≤ s², then the new energy is bounded by the old potential with parameter s.

**Proof.** Multiply the parameter inequality by twice the nonnegative old gap. Add the distance term, and use associativity. For t at least one the natural subtraction models the actual nonnegative coefficient.
-/

theorem acmPotentialStep (t s d D e E : Nat)
    (h : acmPotential t d e ≤ 2*(t*t-t)*D+E)
    (j : t*t-t ≤ s*s) :
    acmPotential t d e ≤ acmPotential s D E := by
  apply Nat.le_trans h
  unfold acmPotential
  rw [Nat.mul_assoc 2 s s]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 j)) E

/-!

**Exercise 44.3 · Remove the square root.** Consider tₖ = (k+1)/2 for k ≥ 1. Test the inequality needed for the potential and compute its slack. What is the extrapolation coefficient after step k?

**Solution.** For consecutive parameters k/2 and (k+1)/2, four times the new squared parameter minus four times the new parameter is k²−1. The old squared parameter times four is k², so the slack is one fourth. The extrapolation coefficient is (k−1)/(k+2).
-/

theorem acmSlack (k : Int) :
    (k+1)*(k+1)-2*(k+1)+1 = k*k := by
  simp only [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one]
  omega

/-!

**Exercise 44.4 · Does a small gap bound the last step?** Use the potential to bound ‖zₖ−x⋆‖. Then bound ‖xₖ−x⋆‖ by induction and derive a bound on ‖xₖ−xₖ₋₁‖ for k ≥ 1.

**Solution.** The first distance is at most R. The new iterate is a convex combination of zₖ and xₖ₋₁ with weights 1/tₖ and 1−1/tₖ, so its distance is at most R as well. Hence tₖ times the step length equals the distance between zₖ and xₖ₋₁, at most 2R. This uses the full potential in addition to the objective estimate.
-/

theorem acmStepLength (t d R a b : Nat)
    (h : t*d ≤ a+b) (j : a ≤ R) (k : b ≤ R) :
    t*d ≤ 2*R := by
  omega

/-!
# 45. Restart with a reason

Suppose the convex accelerated routine is available but there is extra curvature information for the composite objective. A short run can reduce its own starting gap by a fixed factor. Repeating the run with momentum reset gives geometric convergence. We will separate this proof from purely empirical triggers for resetting the history.

## Quadratic growth suffices

Assume F reaches its minimum and let X⋆ denote the set of minimizers. Suppose every starting point u under consideration satisfies

F(u)−min F ≥ μ dist(u,X⋆)²/2.

Strong convexity implies this inequality, but the optimal set may have more than one point under the displayed condition. Apply Chapter 44 with the nearest minimizer to u. After m steps the new gap is at most

4L divided by μ(m+1)² times the old gap.

Choose m so that μ(m+1)² ≥ 8L. Each block then reduces the gap by at least a factor of two. Restart by taking the output as the next input, restoring the parameter one and using zero initial velocity. The nearest minimizer used by the proof can change between blocks. If growth is known only on the initial sublevel set, halving ensures that each new block starts there. The global assumptions used by the convex routine must still hold at its internal queries.

For an interpretation beyond strong convexity, consider F(x,y) = x²/2. Its minimizers form the vertical axis. The gap is exactly half the squared distance to that axis, and no positive curvature holds in the vertical direction. Relative to a fixed arbitrary minimizer the initial distance might be much larger than needed.
-/

def acmEpoch (m : Nat) := (m+1)^2

/-!

**Proposition 45.1 · Halve an epoch gap.** Suppose μ and L are represented by positive integers and A and B are the old and new gaps in a common scale. From μ(m+1)²B ≤ 4LA and μ(m+1)² ≥ 8L, deduce 2B ≤ A.

**Proof.** Lower bound the left side by 8LB. Regroup this as 4L times 2B and cancel the positive 4L from both sides.
-/

theorem acmHalf (m u L A B : Nat) (h : 0 < L)
    (j : u*acmEpoch m*B ≤ 4*L*A)
    (k : 8*L ≤ u*acmEpoch m) : 2*B ≤ A := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*L by omega)
  have q := Nat.le_trans (Nat.mul_le_mul_right B k) j
  rw [← Nat.mul_assoc, Nat.mul_right_comm 4 L 2]
  exact q

/-!
## Count the calls

After r epochs the gap is bounded by the initial one divided by two raised to r. The number of gradient and proximal evaluations is mr of each, assuming one of each per iteration. The sufficient m grows like √(L/μ). This recovers the square-root dependence on the growth condition number without tuning a strongly convex momentum formula.

A smaller certified growth parameter is safe and can lengthen epochs. An aggressive guess may produce a block with no known contraction. If the optimum is known, a check that the realized gap has halved is decisive. If one knows only a lower bound b on the optimal value, testing that the gap to b has halved is also sufficient. This conservative check can eventually become impossible for a fixed loose b.
-/

def acmBelow (a b : Int) := a-b

/-!

**Lemma 45.2 · A certificate using a lower bound.** For b ≤ v ≤ y ≤ x, where v is the unknown optimum, the test 2(y−b) ≤ x−b implies 2(y−v) ≤ x−v.

**Proof.** Replacing b by v subtracts twice the same nonnegative amount from the left and once from the right. Thus success against the weaker lower bound certifies success against the optimum.
-/

theorem acmLowerTest (b v y x : Int) (h : b ≤ v)
    (j : 2*acmBelow y b ≤ acmBelow x b) :
    2*acmBelow y v ≤ acmBelow x v := by
  unfold acmBelow at *
  omega

/-!

**Exercise 45.3 · A finite budget.** With L/μ = 50 choose the smallest positive epoch length accepted by the halving argument. Find the cost of a factor 1024 reduction and compare with one epoch of the same total length under the convex bound alone.

**Solution.** The length is nineteen since 20² = 400. Ten epochs cost 190 steps. A single 190-step run gives only the factor 200/191² by the growth conversion, larger than 1/1024. These statements compare guarantees on the same class, without predicting a specific trajectory.
-/

theorem acmRestartWork :
    acmEpoch 18 < 8*50 ∧ 8*50 ≤ acmEpoch 19 ∧
    2^10 = 1024 ∧ 19*10 = 190 ∧
    acmEpoch 190 < 200*1024 := by
  decide

/-!
## Event triggers

O'Donoghue and Candès discuss adaptive resets prompted by an objective increase or a change in alignment of the gradient and the latest movement. Such triggers can reveal oscillation without knowledge of μ. They cost information, for example an additional objective evaluation in a gradient-only implementation. A trigger can be combined with certified epochs if the overall policy still guarantees the required progress. Merely bounding the maximum interval between resets does not ensure that acceleration has time to develop.

**Exercise 45.4 · Reset too often.** If a program restarts after every iteration, identify the resulting method. For f(x) = x²/2 with a supplied smoothness bound L = 10 and h zero, compute the relative objective gap after one such step.

**Solution.** Each iteration is the first step of the accelerated routine, so the program reduces to proximal gradient. In the example the position is multiplied by nine tenths, and the gap by 81/100. The reset policy has not guaranteed a halving per step.
-/

theorem acmResetExample :
    (10-1 : Nat)^2 = 81 ∧ 2*81 > 10^2 := by
  decide

/-!
# 46. One new coordinate per call

The order 1/k² in the convex accelerated estimate might look like a limitation of the particular potential. To understand the oracle cost of doing better, we construct a quadratic for which first derivatives reveal the coordinates of a solution one at a time. We first analyze methods that stay in the span of the gradients observed so far.

**Figure 46 · A chain of coordinates.** The gradient at a point supported on the first two coordinates can reveal a third. Later coordinates remain inaccessible in that call.

## The chain

Take m coordinates and a positive number a. Define

f(x) = L/8 times the sum of (x₁−a)² and the squares (xᵢ−xᵢ₊₁)² for i from one to m−1.

The unique minimizer has every coordinate equal to a, with function value zero. Starting at the origin, the initial distance is R = a√m. The objective is convex because it is a sum of squared affine functions. To bound its curvature, let D map a vector to its first coordinate followed by all successive differences. Then ‖Dx‖² ≤ 4‖x‖². Indeed each squared difference is at most twice the sum of the two squared entries. An interior coordinate appears twice, the first in one difference and its own square, and the last in one difference. For m = 1 the same bound is immediate. The Hessian is (L/4)DᵀD, so the function is L-smooth.

For the lower bound, calling L a smoothness bound means that functions with smaller Lipschitz constant belong to the class as well. The oracle reports the exact value and gradient at the point chosen by the algorithm. It does not allow arbitrary access to individual entries of a Hessian. We count one joint call for each point queried and allow a final output computed from the responses without another call.
-/

def acmLink (x y : Int) := (x-y)*(x-y)

/-!

**Lemma 46.1 · A local curvature bound.** Each squared difference is at most twice the sum of the squared endpoints. The exact slack is the squared sum of the endpoints.

**Proof.** Add the squared sum to the squared difference. Their mixed terms cancel. The slack is nonnegative as a square. Summing the local bound with the endpoint counts above proves the operator estimate.
-/

theorem acmCurvature (x y : Int) :
    acmLink x y + (x+y)*(x+y) = 2*(x*x+y*y) := by
  exact (acmReciprocal x y).1

/-!
## A restriction on the transcript

Let Eⱼ be the span of the first j coordinate vectors, with E₀ containing just zero. The gradient at a point of Eⱼ lies in Eⱼ₊₁ for j < m. To see this, differentiate the two differences involving any coordinate past j+1. All their endpoints are zero. The driving term involving a is confined to coordinate one. At the final coordinate there is only the last difference. Thus the Hessian is tridiagonal, and a single multiplication cannot carry a signal farther than one link.

Assume that the first query is zero and each later query and the final output are in the linear span of the gradients already obtained. Coefficients can depend on all observed information, including values. Induction implies that after k calls the output is in Eₖ. This is a much wider class than a preselected polynomial iteration, yet it is still a restriction on an algorithm. The next chapter removes it for a deterministic method by choosing the orientation of the chain.

## The price of the last zero

Take k < m and a candidate in Eₖ. Read the k+1 successive drops from a to x₁, then through xₖ and finally to zero. Their sum is a. Cauchy–Schwarz bounds the sum of their squares below by a²/(k+1). Equality requires equal drops, so even an algorithm that solves the entire visible optimization problem exactly cannot do better. The optimal visible point is the linear ramp with xᵢ = a(1−i/(k+1)) for i at most k.

For a list of integer drops we can prove the cleared lower bound without invoking a library norm. Use a common number A and a positive scale n. Sum the squares of nd−A over drops d. After expansion the terms depend only on the length, the sum and the sum of squares. Setting n equal to length and A to the sum gives the discrete Cauchy inequality.
-/

def acmSquares : List Int → Int
  | [] => 0
  | x :: xs => x*x+acmSquares xs

/-!

**Theorem 46.2 · A common-slope certificate.** For arbitrary integer scale n, target A and list of drops, twice nA times their sum is at most n² times their squared sum plus one copy of A² per entry.

**Proof.** Each entry d contributes the inequality 2nAd ≤ n²d²+A² because (nd−A)² is nonnegative. Add the induction hypothesis on the tail. Choosing a positive length n and setting A equal to the sum yields nA² ≤ n² times the squared sum, and cancellation gives the claimed ramp bound.
-/

theorem acmCommonSlope (ds : List Int) (n A : Int) :
    2*n*A*ds.sum ≤ n*n*acmSquares ds + (ds.length : Int)*(A*A) := by
  induction ds with
  | nil => simp [acmSquares]
  | cons d ds ih =>
    have s : 0 ≤ (n*d-A)*(n*d-A) := by
      by_cases h : 0 ≤ n*d-A
      · exact Int.mul_nonneg h h
      · have j : 0 ≤ -(n*d-A) := by omega
        simpa only [Int.neg_mul_neg] using Int.mul_nonneg j j
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at s
    have e : n*d*(n*d) = n*n*(d*d) := by ac_rfl
    have f : 2*n*A*d = 2*(n*d*A) := by ac_rfl
    rw [e,Int.mul_comm A (n*d)] at s
    simp only [List.sum_cons,acmSquares,List.length_cons,
      Int.natCast_add,Int.natCast_one]
    rw [Int.mul_add,Int.mul_add (n*n),Int.add_mul,Int.one_mul,f]
    omega

/-!

**Exercise 46.3 · Solve a visible prefix.** Let a = 12 and k = 3. Find the optimal visible point and compare its unscaled energy with the abrupt prefix consisting of three copies of twelve followed by zeros.

**Solution.** Four equal drops of three give coordinates nine, six, three. The energy before multiplying by L/8 is 36. The abrupt prefix loses the full twelve at its last link and has energy 144. In each case all drops sum to twelve. The optimum on the visible coordinates need not agree with the corresponding prefix of the full minimizer.
-/

theorem acmRamp :
    acmSquares [3,3,3,3] = 36 ∧
    acmSquares [0,0,0,12] = 144 ∧
    4*acmSquares [3,3,3,3] = 12^2 := by
  decide

/-!

**Exercise 46.4 · Select the dimension.** For a budget k, choose m = k+1 and a = R/√m. Express the lower bound in L,R and k. Compare its order with Chapter 44.

**Solution.** The gap is at least LR² divided by 8(k+1)². The upper bound there has constant two in place of one eighth. The constants differ by sixteen but the powers of the budget match. The hard function and its dimension were allowed to depend on the budget.
-/

theorem acmChainScale (k : Nat) :
    8*(k+1)*(k+1) = 8*(k+1)^2 ∧
    2*(8*(k+1)^2) = 16*(k+1)^2 := by
  rw [Nat.pow_two, Nat.mul_assoc 8,← Nat.mul_assoc 2 8]
  exact ⟨rfl,rfl⟩

/-!
# 47. Hiding a chain from unrestricted queries

A deterministic algorithm might query a dense vector at its first call, immediately activating the entire chain in Chapter 46. Coordinate support in a published basis is too fragile to prove an unrestricted oracle lower bound. We need a family of instances with enough freedom to hide the unseen coordinates until the algorithm commits to its questions.

## State the order of choices

Fix a deterministic algorithm, an initial point zero, constants L,R > 0 and a budget N ≥ 1. Allow the algorithm to choose each query in the entire ambient space based on all past value and gradient responses. It may output a point different from every query. There is no assumption that its output lies in a gradient span. We construct a single smooth convex function on which its gap after N calls is at least LR² divided by 8(N+1)². A budget of at most N can be padded with repeated queries whose answers are ignored.

Use the chain of length m = N+1 with a = R/√m and embed it along orthonormal vectors v₁,…,vₘ in a space of dimension D ≥ 2N+2. For a point x form the hidden coordinates uᵢ = ⟨vᵢ,x⟩ and use the function f from Chapter 46 on u. This composition is convex and L-smooth since orthogonal coordinate extraction and insertion have operator norm one. Extra ambient directions cost nothing. The point a times the sum of the vᵢ is an optimum at distance R. No optimum is closer because every optimum has all m prescribed hidden coordinates.

## Construct a transcript

At call i, numbered from one, the algorithm has already chosen its query xᵢ. Choose vᵢ perpendicular to v₁ through vᵢ₋₁ and to every query x₁ through xᵢ. This requires avoiding a span generated by at most 2i−1 vectors. Future v vectors will be chosen perpendicular to this query too. Consequently the hidden coordinates of xᵢ from i onwards are known to be zero. Compute the value on this partially specified chain, using only the known prefix. By the one-link gradient property its hidden gradient vanishes beyond i. We may now report the full ambient gradient as a linear combination of the first i chosen vectors.

After the last response let w be the algorithm's output. Choose the last direction, of index N+1, perpendicular to the N selected directions, all N queries and w. The dimension assumption leaves a nonzero choice. Normalize it. Every earlier value and gradient agrees with the completed fixed function. Determinism means replaying the algorithm with this function produces exactly that transcript and that output. The last hidden coordinate of w vanishes, so Chapter 46 applies.

This is a resisting oracle argument. The sequential construction is a way of finding a function after an algorithm has been specified. In the resulting worst case the algorithm interacts with one fixed function throughout.
-/

def acmConstraints (i : Nat) := (i-1)+i

/-!

**Lemma 47.1 · Room for the answer.** With D at least 2N+2, each query stage i ≤ N leaves room for a fresh direction. The final choice also leaves room even if all the listed constraints including the output are independent.

**Proof.** At stage i count at most i−1 directions and i queries. At the last choice count N directions, N queries and one output. Each total is strictly below D. The dimension of a span cannot exceed its number of generators.
-/

theorem acmRoom (D N i : Nat) (h : 2*N+2 ≤ D) (g : i ≤ N) :
    acmConstraints i < D ∧ N+N+1 < D := by
  unfold acmConstraints
  omega

/-!
-/

def acmPair (u v : Int × Int) := u.1*v.1+u.2*v.2

/-!

**Exercise 47.2 · Why include the output?** Consider an algorithm with one call that always outputs a fixed unit vector after seeing its answer. Explain why imposing orthogonality only to the query does not force the last hidden coordinate of that output to vanish.

**Solution.** Query zero, choose the first hidden direction perpendicular to the output and complete with the output itself as the second direction. Both hidden directions satisfy the constraint on the query. The last output coordinate is one. Choosing the second direction perpendicular to the output repairs the proof. The two-coordinate example checks the obstruction, while the full construction reserves additional dimensions.
-/

theorem acmOutputMatters :
    acmPair (0,1) (0,0) = 0 ∧
    acmPair (0,1) (1,0) = 0 ∧ acmPair (0,1) (0,1) = 1 := by
  decide

/-!
## Which quantifier has been proved?

The result says that for each deterministic method there exists an instance with the lower bound. It does not place a distribution on instances. In particular, conditioning on a randomized method's seed would choose a potentially different instance for each seed. An adversarial instance in the ordinary randomized worst case must be fixed independently of that seed. A distributional argument requires an additional idea.

-/

def acmLoss (alg instanceId : Bool) : Nat :=
  if alg = instanceId then 1 else 0

/-!

**Proposition 47.3 · The quantifiers differ even for two choices.** There is a binary loss table in which every algorithm has an instance of unit loss but no instance forces unit loss on both algorithms.

**Proof.** Label algorithms and instances by the two Boolean values. Charge one exactly on equality. Each diagonal entry gives a witness for one algorithm. Any fixed column has a zero at the other algorithm. The uniform random choice has expected loss one half in either column.
-/

theorem acmQuantifiers :
    (∀ alg, ∃ i, acmLoss alg i = 1) ∧
    ¬ ∃ i, ∀ alg, acmLoss alg i = 1 := by
  decide

/-!

**Exercise 47.4 · A longer hidden tail.** Suppose we need m ≥ N+1 hidden directions rather than just N+1. Give a sufficient ambient dimension for every remaining direction to be orthogonal to all queries and the output, as well as to the other hidden directions.

**Solution.** Continue selecting orthogonal directions after the output. At the last choice there are at most m−1 previous directions, N queries and one output. Thus D ≥ m+N+1 suffices. This extension will be useful for preserving a fixed fraction of a geometric tail.
-/

theorem acmLongTail (m N D i : Nat)
    (h : N+1 ≤ m) (j : m+N+1 ≤ D) (k : i ≤ m) :
    2*N+2 ≤ D ∧ i-1+N+1 < D := by
  omega

/-!
# 48. A geometric tail under strong convexity

Adding a positive diagonal to a chain makes the optimum decay along its links. The distance left beyond the visible prefix will now be geometric in the query budget. A finite endpoint requires a boundary condition. Simply cutting off an infinite solution would introduce an extra residual at the last coordinate.

## Choose the final diagonal

Fix 0 < μ < L and put c = (L−μ)/4. Let r = (√L−√μ)/(√L+√μ), which lies strictly between zero and one. Direct expansion gives

c(1−r)² = μr,     2c+μ = c(r+r⁻¹).

For m ≥ 2 define a symmetric tridiagonal matrix T with off-diagonal entries −1. Its diagonal entries are two except the last, which is 2−r. For any vector u its form is

u₁² + Σ (uᵢ−uᵢ₊₁)² + (1−r)uₘ²,

where the sum runs from one to m−1. This is nonnegative. It is at most 4‖u‖² by the local bound in Chapter 46 and endpoint counts. Thus H = μI+cT has all eigenvalues between μ and L. The last diagonal adjustment stays within the same spectral bounds.

For a positive scale a consider the objective with Hessian H and linear term minus (ca/r) times the first coordinate. Its minimizer has coordinates a, ar, ar² and so on through a times r raised to m−1. On an interior row use the second parameter identity to cancel its two neighbors. On the first row the missing left neighbor contributes the forcing ca/r. On the last row the missing right neighbor is exactly the correction cr times the current coordinate. Hence there is no mismatch at that end.
-/

def acmRow (diag c left mid right : Int) :=
  diag*mid-c*left-c*right

/-!

**Lemma 48.1 · A geometric interior row.** Let r be p/q. Suppose the cleared diagonal comparison is d p q = c(p²+q²). Then three adjacent scaled entries q²,pq,p² give zero in the tridiagonal row.

**Proof.** Substitute the comparison into the middle product. Distribute c on the right and subtract the two neighboring products. Multiplying the three entries by a common scale preserves the cancellation.
-/

theorem acmGeomRow (d c p q : Int)
    (h : d*(p*q) = c*(p*p+q*q)) :
    acmRow d c (q*q) (p*q) (p*p) = 0 := by
  unfold acmRow
  rw [h,Int.mul_add]
  omega

/-!

**Exercise 48.2 · The endpoint in integers.** Use L = 9 and μ = 1, so c = 2 and r = 1/2. For m = 4 and a = 8, compute the four outputs of H on the proposed minimizer. How much error would the unmodified final diagonal introduce?

**Solution.** The vector is (8,4,2,1), the diagonal is (5,5,5,4) and each off-diagonal entry is −2. The outputs are (32,0,0,0). Using five instead of four in the final row leaves a residual of one, exactly cr times the final coordinate.
-/

theorem acmBoundary :
    acmRow 5 2 0 8 4 = 32 ∧ acmRow 5 2 8 4 2 = 0 ∧
    acmRow 5 2 4 2 1 = 0 ∧ acmRow 4 2 2 1 0 = 0 ∧
    acmRow 5 2 2 1 0 = 1 := by
  decide

/-!
## Complete the hidden function

Let V have the orthonormal hidden directions as columns. In the ambient space use μ‖x‖²/2 plus the quadratic with matrix cT and the linear term evaluated on Vᵀx. This supplies curvature μ even outside the hidden space. The gradient contribution μx is known at every query without knowing V. The hidden tridiagonal part still requires just one new direction per call. The resisting construction of Chapter 47 therefore works with D ≥ m+N+1. The output has zero hidden coordinates from N+1 through m.

Choose a so that the minimizer has norm R. Orthogonality gives a squared distance lower bound on the output equal to the squared norm of the unobserved tail. Relative to R², this is

r raised to 2N times (1−r raised to 2(m−N)) divided by (1−r raised to 2m).

Since r < 1, choose m sufficiently large that r raised to 2(m−N) is at most one half. The ratio then exceeds or equals half of r raised to 2N. Strong convexity turns the corresponding squared distance into an objective gap of at least μR² times r raised to 2N divided by four. Each bound concerns the output after N calls, and the dimension is finite for every fixed N and condition number.

**Proposition 48.3 · No infinite chain is required.** If the missing continuation has weight at most half a common scale s and the full continuation is nonnegative and at most s, the ratio correction in the tail formula is at least one half whenever its denominator is positive.

**Proof.** In common units let u denote the omitted continuation power and v the full power. Twice s−u in parentheses is at least s. The denominator s−v is at most s. This proves the cleared comparison.
-/

theorem acmTailCorrection (s u v : Nat)
    (h : 2*u ≤ s) (g : v < s) :
    0 < s-v ∧ s-v ≤ 2*(s-u) := by
  omega

/-!
## Read the dependence on conditioning

Write κ = L/μ. For √κ ≥ 2 the logarithm of 1/r is log(1+2/(√κ−1)), at most 2/(√κ−1) and hence at most 4/√κ. Thus to push the gap tolerance below μR²/4 by a factor B > 1 on every instance requires at least √κ log B divided by eight calls by this comparison. The constants in this construction leave room for a sharper worst-case result. The scale of the logarithm also depends on whether one specifies a starting distance, a starting gap or a relative error. Those data are not interchangeable without factors involving μ or L.

**Exercise 48.4 · A distance obstruction.** With r equal to one half, N = 3 and m = 5 compute the exact tail fraction. Compare it with the general bound using one half times r raised to 2N.

**Solution.** Scale the starting coordinate to sixteen. The five coordinates become 16,8,4,2,1 and their squared sum is 341. The hidden squared sum after three coordinates is five. The exact fraction 5/341 is greater than 1/128. Even the best approximation on the first three coordinates has this missing energy.
-/

theorem acmFiveLinks :
    acmSquares [16,8,4,2,1] = 341 ∧
    acmSquares [2,1] = 5 ∧ (5 : Nat)*128 > 341 := by
  decide

/-!
# 49. When the gradient arrives with an error

A finite precision gradient, a stale evaluation and a Monte Carlo estimate have different error structures. First take the deterministic case in which the oracle at yₖ returns ∇f(yₖ)+eₖ. The errors may depend on everything observed so far. We ask what accuracy of these calls suffices to preserve the accelerated rate.

**Figure 49 · An uncertain direction.** A computed gradient has a true part and an error. The potential must account for the interaction of the two.

## Carry the residual through the proof

Use the composite setting and FISTA indexing of Chapters 43 and 44. Minimize the same quadratic model exactly but use the supplied gradient. If the new point is xₖ, the resulting comparison for any feasible u becomes

F(xₖ)−F(u) ≤ L(‖u−yₖ‖²−‖u−xₖ‖²)/2 + ⟨eₖ,u−xₖ⟩.

Indeed the extra linear term appears once on evaluating the model at u and once with the opposite sign on recovering a true function bound at xₖ. No approximation to h is made yet.

Choose the same u as in Chapter 44, giving tₖ(u−xₖ) = x⋆−zₖ. Multiply by 2tₖ²/L and repeat the potential argument. For k ≥ 1 write

Dₖ = 2tₖ²(F(xₖ)−F(x⋆))/L + ‖zₖ−x⋆‖²,

with D₀ = R². Set bₖ = tₖ‖eₖ‖/L. Cauchy–Schwarz gives

Dₖ ≤ Dₖ₋₁ + 2bₖ√Dₖ.

The unknown new energy occurs on both sides. Ignoring this dependence would make a bound on error accumulation circular.

## A scalar escape from the implicit inequality

Let w and v be the square roots of successive nonnegative energies. If w ≤ v nothing needs proving. Otherwise (w−v)(w+v) ≤ 2bw. The factor w+v is at least w, which is positive in this case. Therefore w ≤ v+2b. This proves the explicit estimate by induction,

√Dₖ ≤ R + (2/L) times the sum through k of tᵢ‖eᵢ‖.

This pathwise inequality has used no mean-zero promise. If random errors are present, squaring the resulting sum and averaging is a worst-direction approach. It may discard cancellations available to a different analysis.
-/

def acmRootStep (w v b : Nat) := w*w ≤ v*v+2*b*w

/-!

**Lemma 49.1 · Resolve the implicit bound.** For nonnegative integer w,v,b satisfying the squared comparison, the next root w is at most v+2b.

**Proof.** If w were larger, multiply v+2b < w by w and use v² ≤ vw. The result would contradict the given squared comparison. This proof avoids dividing by a possibly zero root.
-/

theorem acmRootBound (w v b : Nat) (h : acmRootStep w v b) :
    w ≤ v+2*b := by
  apply Classical.byContradiction
  intro j
  have k : v+2*b < w := by omega
  have q := Nat.mul_lt_mul_of_pos_right k (show 0 < w by omega)
  have p := Nat.mul_le_mul_left v (show v ≤ w by omega)
  rw [Nat.add_mul] at q
  unfold acmRootStep at h
  omega

/-!

**Proposition 49.2 · Accumulated perturbations.** Suppose a sequence of roots satisfies the one-step test with the successive increments of a nondecreasing allowance B, starting with B zero. Then each root is bounded by the initial one plus twice the current allowance.

**Proof.** Apply the previous lemma and the induction hypothesis. The old allowance and the increment add to the current allowance exactly because of monotonicity. This gives a discrete certificate for any proposed table of weighted errors.
-/

theorem acmAccumulated (w B : Nat → Nat) (e : B 0 = 0)
    (m : ∀ k, B k ≤ B (k+1))
    (h : ∀ k, acmRootStep (w (k+1)) (w k) (B (k+1)-B k))
    (k : Nat) : w k ≤ w 0 + 2*B k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have g := acmRootBound _ _ _ (h k)
    have j := m k
    omega

/-!
## What accuracy schedule is enough?

Since tₖ lies between (k+1)/2 and k, summability of the sequence k‖eₖ‖ suffices to retain an inverse-square objective estimate with a changed constant. In particular ‖eₖ‖ bounded by a constant times k raised to −2−δ with δ positive suffices. At the exponent two the weighted sum can grow logarithmically, leaving a squared logarithm in the numerator of this estimate. Neither condition is asserted necessary. Schmidt, Le Roux and Bach analyze this distinction for inexact proximal gradient methods.

The finite horizon version is often more informative. Suppose every call up to N has deterministic error norm at most ε. Then the root inflation is at most ε N(N+1)/L. To keep it below R one sufficient choice is ε ≤ LR/(N(N+1)). A method whose error is fixed independently of N is therefore poorly described by simply sending N to infinity in this bound. One may instead choose a finite stopping time, improve the oracle or reset the history.

**Exercise 49.3 · An equal accuracy contract.** Let LR = 5100 and N = 50. Find the largest integer tolerance certified by the finite horizon test. How does the required precision change at N = 100?

**Solution.** At fifty calls the denominator is 2550 and the tolerance may be two. At one hundred calls the denominator is 10100, so even one is too large. A fractional tolerance just over one half remains possible. This example uses common units for the gradient error.
-/

theorem acmAccuracy (e : Nat) :
    (e*50*51 ≤ 5100 ↔ e ≤ 2) ∧
    (e*100*101 ≤ 5100 ↔ e = 0) ∧ 100*101 < 2*5100 := by
  omega

/-!

**Exercise 49.4 · Persistent bias.** For f(x) = Lx²/2 and a constant gradient error e, take the step of length 1/L from any extrapolated y. Find the returned point and its gap. Does momentum change this answer?

**Solution.** The step is y−(Ly+e)/L = −e/L independently of y. The gap is e²/(2L) at every iterate, even when the extrapolation rule changes. This gives a direct reason why a deterministic fixed bias can prevent arbitrarily accurate solutions.
-/

theorem acmBias (L y e : Int) :
    L*y-(L*y+e) = -e ∧ (-e)*(-e) = e*e := by
  rw [Int.neg_mul_neg]
  omega

/-!
# 50. An inner solve has several notions of accuracy

In many composite problems evaluating the proximal map is itself an optimization problem. A report that the inner problem was solved to tolerance ε has no meaning until the measured quantity is specified. We compare a first-order residual and an objective certificate for the very same model.

## A residual in the optimality inclusion

Write Qᵧ for the model in Chapter 43 formed with the exact gradient. Let w be a feasible approximate solution. Suppose we have s ∈ ∂h(w) and can bound the norm of

r = s+∇f(y)+L(w−y).

The residual belongs to the subdifferential of Qᵧ at w. The strong subgradient inequality gives Qᵧ(u) ≥ Qᵧ(w)+⟨r,u−w⟩+L‖u−w‖²/2. Repeat Chapter 43 to get

F(w)−F(u) ≤ L(‖u−y‖²−‖u−w‖²)/2 + ⟨r,w−u⟩.

In the analysis of Chapter 49 this is a gradient error of −r. If the model itself was formed with a gradient error e, and r was measured for that perturbed model, the resulting effective gradient error is e−r. The relative signs are important for an exact identity. For a worst-case estimate the triangle inequality bounds the norm by ‖e‖+‖r‖.

There is a simple way to certify a value tolerance from r. Minimize the quadratic lower bound on Qᵧ over u. Its minimizer is w−r/L and its minimum is Qᵧ(w)−‖r‖²/(2L). Hence the model suboptimality is at most ‖r‖²/(2L). A small objective error need not imply a small subgradient at the returned point.

**Counterexample 50.1 · A small value near a corner.** For Q(x) = |x|+x²/2 take w = 1/n with n a positive integer. Show that its gap tends to zero while the only subgradient at w has norm strictly above one.

**Proof.** The minimum is zero at zero. The gap at w equals (2n+1)/(2n²), at most 3/(2n). The derivative is 1+1/n. The cleared comparison below verifies the numerator estimate and the strict derivative inequality at every positive n.
-/

theorem acmCorner (n : Nat) (h : 0 < n) :
    2*n+1 ≤ 3*n ∧ n < n+1 := by
  omega

/-!
## A value certificate still gives a useful inequality

Let v be the exact minimizer of Qᵧ and suppose Qᵧ(w) ≤ Qᵧ(v)+ε. Strong convexity gives ‖w−v‖ ≤ √(2ε/L). Compare Qᵧ(v) to Qᵧ(u) using the zero subgradient at v. Then replace the term −L‖u−v‖²/2 by expanding around w and dropping the nonpositive square of w−v. The result after the smoothness and convexity steps is

F(w)−F(u) ≤ L(‖u−y‖²−‖u−w‖²)/2 + ε + L⟨v−w,u−w⟩.

Thus there is both a value error and a displacement error with controlled norm. This argument never selected a small subgradient at w. In computation the unknown exact v appears only in the proof. A lower bound on the inner optimum, for instance a certified dual value, is enough to validate ε.

**Lemma 50.2 · Expand around the returned point.** The squared distance from u to w minus the squared distance from u to v equals twice the product of v−w and u−w minus the squared distance between v and w in a scalar coordinate.

**Proof.** Write u−v as (u−w)−(v−w), expand its square and cancel. The same identity is obtained by reversing both signs in the product from Proposition 43.2.
-/

theorem acmInnerExpansion (u v w : Int) :
    acmDelta u w v =
      2*(v-w)*(u-w)-(v-w)*(v-w) := by
  rw [acmIntercept]
  rw [show w-v = -(v-w) by omega,show w-u = -(u-w) by omega]
  rw [Int.mul_neg 2, Int.neg_mul_neg,Int.neg_mul_neg]

/-!
## A weighted inner budget

Let w be the next iterate in the accelerated recurrence and form zₖ with that actual point. Multiply the new inequality by 2tₖ²/L and use the same comparator as in Chapter 44. Write bₖ = tₖ√(2εₖ/L). In the notation of Chapter 49 we obtain

Dₖ ≤ Dₖ₋₁ + bₖ² + 2bₖ√Dₖ.

Complete the square to get √Dₖ ≤ bₖ + √(Dₖ₋₁+2bₖ²) ≤ √Dₖ₋₁ + (1+√2)bₖ. Therefore summability of k√εₖ suffices for the accelerated objective estimate. An inner objective tolerance proportional to k raised to −4−δ with positive δ is one simple option. A residual norm proportional to k raised to −2−δ would suffice by the previous chapter. The two exponents reflect the different units.

**Exercise 50.3 · A rational inflation factor.** Show that the more conservative bound w ≤ v+3b follows from w² ≤ v²+b²+2bw for nonnegative w,v,b.

**Solution.** If w ≤ b the bound is immediate. Otherwise (w−b)² ≤ v²+2b² ≤ (v+2b)². Compare the nonnegative square roots and add b. The integer calculation factors out the difference of squares through a monotonicity test.
-/

theorem acmInnerRoot (w v b : Nat)
    (h : w*w ≤ v*v+b*b+2*b*w) : w ≤ v+3*b := by
  apply Classical.byContradiction
  intro j
  have p : (v+3*b)*(v+b) < w*(w-2*b) := by
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega)
      (by omega)
  rw [Nat.mul_sub, Nat.mul_comm w (2*b),Nat.add_mul,
    Nat.mul_add,Nat.mul_add (3*b),Nat.mul_assoc 3 b b] at p
  omega

/-!

**Exercise 50.4 · A feasibility warning.** Suppose h is the indicator of a closed feasible set. An inner solver returns an infeasible point at distance at most ε from that set. Can its objective gap be certified by ε? Explain the role of repairing feasibility before using an objective bound.

**Solution.** At every infeasible point the indicator equals positive infinity. For example the negative number −1/n is within 1/n of the nonnegative half line, yet has infinite indicator there. Projecting or otherwise repairing the result changes the model value and must be included in the certificate. The sign calculation records the obstruction for every positive denominator after scaling the distance to one.
-/

theorem acmInfeasible (d : Int) (h : 0 < d) :
    -d < 0 ∧ 0-(-d) = d := by
  omega

/-!
# 51. What an exact complexity result must match

The estimates so far match orders in a budget or a condition number. A sharper question fixes the budget, the dimension regime, the oracle and a performance measure, then asks for the smallest worst-case guarantee. In this chapter the objective is squared distance to the unique minimizer, with starting distance at most R. The function is differentiable, μ-strongly convex and L-smooth, with 0 < μ < L.

## One call at the starting point

Write x for the given starting point, e = x−x⋆ and g = ∇f(x). Consider the update x−2g/(L+μ). It satisfies

‖x−2g/(L+μ)−x⋆‖² ≤ ((L−μ)/(L+μ))² ‖e‖².

To prove this, subtract μ times the squared Euclidean norm divided by two from f. The resulting function h is convex by strong convexity and obeys a quadratic upper model of curvature L−μ by direct subtraction of the quadratic expansion. For a convex differentiable function with such an upper model of curvature M > 0, the gradient obeys the inequality

⟨∇h(x)−∇h(y), x−y⟩ ≥ ‖∇h(x)−∇h(y)‖²/M.

Indeed subtract the tangent at y from h. The difference is nonnegative and has the same quadratic upper model. A step of length 1/M from x in the negative gradient of that difference shows its value at x is at least the squared gradient difference divided by 2M. Repeat with the two points reversed and add. This gives precisely the displayed inequality, often called cocoercivity.

Apply it with y = x⋆. The gradient difference of h is g−μe. After expanding and collecting terms the conclusion is

(L+μ)⟨g,e⟩ ≥ ‖g‖² + μL‖e‖².

Expand the squared distance after the update. The last inequality cancels the positive squared gradient term. What remains is the claimed bound, since (L+μ)²−4Lμ = (L−μ)². This is an upper bound over the whole smooth strongly convex class obtained without twice differentiability.
-/

def acmSingleCost (s q t : Int) := s-4*q+4*t

/-!

**Proposition 51.1 · Cancellation in the one-call bound.** Let d be the squared starting distance, t the squared gradient and q the inner product multiplied by L+μ. Write S for (L+μ)² and T for (L−μ)². If q ≥ t+μLd, then the cleared squared new distance is at most Td.

**Proof.** The numerator is Sd−4q+4t. Replace q by its lower bound and use the relation S−T = 4μL. The check accepts the combined product μL as one quantity.
-/

theorem acmSingle (S T p d q t : Int) (h : q ≥ t+p*d)
    (j : S-T = 4*p) : acmSingleCost (S*d) q t ≤ T*d := by
  have v := congrArg (fun z => z*d) j
  simp only [Int.sub_mul, Int.mul_assoc] at v
  unfold acmSingleCost
  omega

/-!
## Two indistinguishable responses

To see sharpness even for a method allowed to process the single response arbitrarily, require the query at the origin and set α = 1/L and β = 1/μ. In two dimensions consider two inverse Hessians with the same diagonal (s,u) and opposite off-diagonal entries t and −t, where

s = 2αβ/(α+β),    u = α+β−s,    t = √((s−α)(β−s)).

The harmonic mean s lies between α and β. The two inverse matrices have trace α+β and determinant αβ, so both have eigenvalues α,β. Their inverses H are admissible Hessians. Take the two functions xᵀHx/2 minus b times the first coordinate, with b = R/√(αβ). At the origin they return the same value zero and gradient (−b,0).

The optima are (bs,bt) and (bs,−bt). Both have distance R from the start since s²+t² = s(α+β)−αβ = αβ. Any deterministic output from that reply has squared distance at least b²t² from one of them. Indeed the average of the two squared distances is b²t² plus the squared distance to their midpoint. Substituting s gives t²/(αβ) = ((β−α)/(β+α))². This is exactly the squared factor in the upper bound. The proposed step lands at the midpoint because s = 2/(L+μ).

**Lemma 51.2 · The price of indistinguishability.** For centers (c,h) and (c,−h) the sum of the two squared distances of a point (u,v) equals twice h² plus twice the squared distance to (c,0).

**Proof.** Add the two first-coordinate squares and use the pair identity of Chapter 36 on the two remaining coordinates. At least one of the squared distances is at least half their sum.
-/

theorem acmOppositeCenters (u v c h : Int) :
    (acmLink u c + acmLink v h) +
      (acmLink u c + acmLink v (-h)) =
    2*(h*h)+2*(acmLink u c+v*v) := by
  have e := (acmReciprocal v h).1
  unfold acmLink
  rw [Int.sub_neg]
  omega

/-!

**Exercise 51.3 · An integral pair of inverse matrices.** Take reciprocal curvatures five and twenty. Determine s,u,t. For b = 1, verify the radius and squared one-call factor. Give the actual two-dimensional output attaining it.

**Solution.** The common diagonal is (8,17), and the off-diagonal magnitude is six. The trace is 25 and determinant 100. The minimizers (8,6) and (8,−6) have squared radius 100 and their midpoint (8,0) misses each by squared distance 36. The ratio is 9/25, equal to the square of 15/25.
-/

theorem acmIntegralPair :
    8+17 = 5+20 ∧ 8*17-6^2 = 5*20 ∧
    8^2+6^2 = 100 ∧ 36*25^2 = 100*15^2 := by
  decide

/-!
## Matching at every budget

For a deeper result consider the deterministic first-order oracle model with arbitrary queries, initial distance bounded by R and sufficiently large dimension. Put q = μ/L and define a scalar sequence B₀ = 0 by

Bₖ₊₁ = ((1+q)Bₖ + 2(1+√((1+Bₖ)(1+qBₖ)))) / (1−q)².

Taylor and Drori prove in Theorem 3 of An optimal gradient method for smooth strongly convex optimization that their Information-Theoretic Exact Method returns its distinguished distance iterate after N calls with squared distance at most R² divided by one plus q times the N-th sequence value. The accompanying lower bound of Drori and Taylor in On the oracle complexity of smooth strongly convex minimization matches this factor in dimension 2N+1. These are cited inputs. The simple chain of Chapter 48 gives an order bound and the two quadratics above establish sharpness for a specified first query. Neither argument proves the full matching theorem.

## Reconstruct the first call

To locate the returned point in that method, use B for the current weight and B′ for the next one. Define the mixing coefficient b and step multiplier d by

b = B / ((1−q)B′),     d = ((1−q)²B′−(1+q)B) / (2(1+q+qB)).

Begin with x and z both equal to the starting point. The query is y = (1−b)z+bx. A single gradient g at y supplies two updates. The first sets x′ = y−g/L. The second sets

z′ = (1−qd)z + qd y − dg/L.

Advance the two points and B together, and return the last z for the distance guarantee. This is the scalar parameterization in Algorithm 1 of Taylor and Drori, using B to distinguish these weights from those of Chapter 40. It assumes exact evaluation of the parameters. For large weights the displayed formulas should be assessed for overflow and cancellation before implementation.

At the initial weight zero we find b zero and d = 2/(1+q). Since y = z on this step, the returned point after one call is exactly the one analyzed earlier. The intermediate x′ differs from it unless the gradient vanishes or the curvatures coincide. On the integral inverse-matrix pair of Exercise 51.3 the intermediate point is (5,0) with squared error 45, while the returned point (8,0) has squared error 36. Reporting the other sequence would therefore miss the exact guarantee on the very first test.

**Exercise 51.4 · Check the first step of the exact sequence.** Show that the cited squared factor at one call reduces to the factor obtained directly above. What happens to this factor as μ approaches zero?

**Solution.** Substituting zero for B₀ gives B₁ = 4/(1−q)². Then the denominator after clearing is (1−q)²+4q = (1+q)². Thus the factor is ((1−q)/(1+q))², tending to one. In the weakly curved limit this statement about distance can be much less informative than a bound on function value.
-/

theorem acmFirstExact (a b : Int) :
    (b-a)*(b-a)+4*(a*b) = (b+a)*(b+a) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,
    Int.mul_comm b a]
  omega

/-!
A numerical comparison of two optimization papers should record which point is returned, which quantity is measured, what an oracle call costs and how the initial condition is normalized. A fixed factor in squared distance gives an objective estimate by smoothness, but converting back can lose the full condition number. For a finite sum, one evaluation of the exact gradient can cost a pass through every component. The next part revisits the accounting when the oracle supplies much less per call.
-/

/-!
# 52. A finite sum is an oracle specification

Let F be the average of n differentiable functions fᵢ. Querying index i at x returns the component gradient there. We count one call for one such gradient. Computing the full gradient from scratch takes n calls. A model that offers a single call returning the entire average is different even if the numerical answer is identical.

## A residual noise floor

For the moment use a uniform index independent of the current point conditional on the history. Its gradient is unbiased for ∇F(x). Subtract the full gradient to form n centered vectors aᵢ summing to zero. Their average squared length V is the conditional variance in squared Euclidean norm. It can remain positive at a minimizer. Take the average of the two functions one half times (x−1)² and one half times (x+1)². The minimizer is zero but the two gradients there are opposite unit vectors.

A single gradient step of length η from zero in this example produces a point at distance η with certainty. More generally the next point is (1−η)x plus a balanced sign times η. Averaging the squared distance over the fresh sign gives (1−η)²x²+η². For 0 < η < 2 the resulting affine recurrence has limit η/(2−η). Even an exactly computed sample gradient can inject noise on every call.
-/

def vrTwo (p q x : Int) := (q-p)*x

/-!

**Proposition 52.1 · Opposite disturbances.** After clearing a common denominator, the sum of squares of the two possible next iterates is twice the deterministic squared part plus twice the squared disturbance.

**Proof.** Put a equal to the deterministic part. Expanding (a+b)² and (a−b)² gives opposite mixed terms. The remaining terms have equal signs. For the example use η = p/q and a equal to (q−p)x in the cleared scale.
-/

theorem vrNoise (a b : Int) :
    (a+b)*(a+b)+(a-b)*(a-b) = 2*(a*a)+2*(b*b) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

/-!
## Fresh samples or a subset?

An average of b independent sample gradients with replacement has variance V/b. A uniform subset of size b has no greater variance when n exceeds one. The improvement is strict when b exceeds one and V is positive. To see this expand the squared norm of the sum in an ordered sample without replacement. The b diagonal terms have expectation V each. For any two different positions the expected inner product is −V/(n−1). Indeed the sum of all off-diagonal inner products is the negative of the sum of squares because the centered vectors sum to zero. Dividing by b squared gives the exact variance

V (n−b) divided by b(n−1).

This formula fixes x throughout the batch. In a shuffled epoch the point usually changes after every component. After conditioning on the previous indices the next index is uniform only among the remaining indices, and x may depend on which indices are left.

**Lemma 52.2 · Finite population correction.** The common numerator after combining the diagonal and off-diagonal terms is b(n−b).

**Proof.** In units of V divided by n−1, the diagonal terms sum to b(n−1). There are b(b−1) ordered off-diagonal terms with contribution minus one each. Subtract and factor b.
-/

theorem vrFinite (n b : Int) :
    b*(n-1)-b*(b-1) = b*(n-b) := by
  simp only [Int.mul_sub]
  omega

/-!

**Exercise 52.3 · The last sample in a shuffled epoch.** For the two functions above suppose the first index was the component with gradient x−1. Start at zero and take a step of length one half. Determine the conditional mean of the second gradient under a random permutation. Compare with the full gradient there.

**Solution.** The new point is one half. The sole remaining component has gradient three halves, while the full gradient is one half. Conditioning has removed the randomness. Even before averaging over the first index we can see precisely where conditional unbiasedness would fail.
-/

theorem vrShuffled :
    let x : Int := 1
    x+2 = 3 ∧ (x-2)+(x+2) = 2*x ∧ x+2 ≠ x := by
  decide

/-!

**Exercise 52.4 · A batch of five.** For a population of ten centered vectors of average squared length nine, find both variances for a batch of five. How do they compare for a full batch?

**Solution.** With replacement the variance is nine fifths. Without replacement it is one. A full subset has variance zero. Ten independent draws still have variance nine tenths because repetitions can leave some components out.
-/

theorem vrBatches :
    9*(10-5) = 5*(10-1)*1 ∧ 9*1 > 5*1 ∧
    9*(10-10) = 0 ∧ 0 < 9 := by
  decide

/-!
# 53. Subtract a remembered gradient

Choose a reference point y and compute g = ∇F(y). At a current point x use one uniform index i to form

**Figure 53 · Reuse a reference point.** A paired difference uses the same sampled component twice. The exact gradient at the reference point then restores the mean.

v = ∇fᵢ(x) − ∇fᵢ(y) + g.

Condition on x and y before drawing i. The subtracted term has expectation g, so v is unbiased. At x equal to y every sample gives exactly the full gradient. This is the control variate in stochastic variance reduced gradient descent, usually abbreviated SVRG.

## What the common index buys

If every component has L-Lipschitz gradient, the variance of v is bounded by L² times the squared distance between x and y. Indeed the random part is a gradient difference with norm at most L times that distance. Centering can only decrease its second moment. In the example of Chapter 52 the difference is x−y for either component and the estimator equals x exactly. Using two independent indices would leave two independent offsets even at x equal to y.
-/

def vrSample (gx gy g : Int) := gx-gy+g

/-!

**Lemma 53.1 · Exact centering.** For a two-component average the two corrected gradients have the same sum as the current components if the stored reference mean is exact.

**Proof.** Add both corrected values. The stored mean occurs twice and cancels the sum of the reference components. This argument only needs linearity and does not require convexity.
-/

theorem vrCenter (a b c d g : Int) (h : 2*g = c+d) :
    vrSample a c g + vrSample b d g = a+b := by
  unfold vrSample
  omega

/-!

**Exercise 53.2 · Reuse the sampled index.** Suppose the two component gradients are x+c and x−c. Show that using the same component twice removes the offset. Compute the error for the mismatched pair, first plus and then minus.

**Solution.** Subtracting the reference with the same sign cancels c identically. With different signs, the two copies of c add. Independent uniform choices give a zero error half the time and opposite errors of magnitude twice the absolute offset otherwise.
-/

theorem vrPaired (x y c : Int) :
    vrSample (x+c) (y+c) y = x ∧
    vrSample (x-c) (y-c) y = x ∧
    vrSample (x+c) (y-c) y = x+2*c := by
  unfold vrSample
  omega

/-!
## Measure variance in objective units

Assume now that every component is convex and L-smooth, and F has an unconstrained minimizer x⋆. Let D(x) denote F(x)−F(x⋆). For each component subtract its tangent at x⋆ to obtain a nonnegative smooth convex function minimized there. The descent lemma applied for one step of length 1/L shows that the squared norm of its gradient at x is at most twice L times its value there. Averaging over components cancels the subtracted linear term because ∇F(x⋆) vanishes. We have shown

E ‖∇fᵢ(x)−∇fᵢ(x⋆)‖² ≤ 2L D(x).

Insert the component gradient at x⋆ into v. It becomes the difference of the displacement at x and a centered displacement at y. Use the squared norm inequality for two summands and drop the centering subtraction in the second moment. This bounds E ‖v‖² by 4L times D(x)+D(y) in parentheses. It is the full second moment, which is what the distance recurrence requires. No common component minimizer has been assumed.

**Proposition 53.3 · A cleared moment bound.** If the two displacement moments are bounded by 2L times their respective gaps and the estimator moment is at most twice their sum, then it is bounded by 4L times the sum of gaps.

**Proof.** Substitute the two inequalities, distribute L and combine like terms. In applications one first writes all quantities in compatible units.
-/

theorem vrMoment (L x y u v w : Int)
    (a : u ≤ 2*L*x) (b : v ≤ 2*L*y) (c : w ≤ 2*(u+v)) :
    w ≤ 4*L*(x+y) := by
  rw [Int.mul_add,Int.mul_assoc,Int.mul_assoc]
  rw [Int.mul_assoc] at a b
  omega

/-!

**Exercise 53.4 · An old reference.** For two components with gradients zero and 2x, take x equal to zero and y equal to three. Find both possible estimators and their second moment.

**Solution.** The full reference gradient is three. The two corrected values are three and minus three. Their average vanishes at the minimizer, but their squared average in the sense of a second moment is nine. This example explains why the cost of refreshing y cannot be ignored.
-/

theorem vrStale :
    vrSample 0 0 3 = 3 ∧ vrSample 0 6 3 = -3 ∧
    vrSample 0 0 3 ^ 2 + vrSample 0 6 3 ^ 2 = 18 := by
  decide

/-!
# 54. A complete epoch of SVRG

Assume the component hypotheses of Chapter 53 and suppose F is μ-strongly convex with μ positive. At the start of the epoch freeze y, compute its full gradient, and set x₀ equal to y. For j from zero through m−1 form a fresh corrected gradient vⱼ and update by subtracting ηvⱼ. Use the average of x₀ through x indexed by m−1 as the next reference. This is a specified output rule. Returning the last inner point would need a separate argument.

## Sum a distance inequality

Expand the squared distance from x⋆ after a step. Conditional unbiasedness turns the linear term into minus twice η times the inner product of the gradient with xⱼ−x⋆. Convexity bounds that inner product below by D(xⱼ). Apply Chapter 53 to the squared term. Move all terms involving the current gap to the left to obtain

2η(1−2Lη) D(xⱼ) ≤ ‖xⱼ−x⋆‖² − Eⱼ ‖xⱼ₊₁−x⋆‖² + 4Lη² D(y).

Take expectations conditional on the start of the epoch. The successive squared distances telescope. Drop the final nonnegative term and use strong convexity at the starting point to bound its squared distance by 2D(y)/μ. Jensen’s inequality bounds the next gap by the average of the inner gaps. For η below 1/(2L) the conditional contraction factor is at most

1 divided by μηm(1−2Lη), plus 2Lη divided by 1−2Lη.

The bound is useful only when this number is smaller than one. The condition that the coefficient of the gap be positive is weaker.
-/

def vrEpoch (start finish gap error : Nat) :=
  gap+finish ≤ start+error

/-!

**Lemma 54.1 · Join two portions of an epoch.** An estimate on the first portion and one on the second combine by adding the two gap charges and the two errors. The intermediate distance cancels exactly.

**Proof.** Sum the inequalities and cancel their common nonnegative term. This form retains the final potential until the end of the epoch.
-/

theorem vrChain (u v w a b c d : Nat)
    (x : vrEpoch u v a c) (y : vrEpoch v w b d) :
    vrEpoch u w (a+b) (c+d) := by
  unfold vrEpoch at *
  omega

/-!
## Choose constants before counting work

Set η equal to 1/(8L) and choose m at least 64L/μ, rounded up. The second term becomes one third and the first is at most one sixth. Thus the conditional expected gap halves. Repeated total expectation gives an expected gap after r epochs at most the initial gap times two raised to minus r. This statement is an expectation over the whole run. A particular epoch can end with a larger gap.

**Proposition 54.2 · A rational half.** With a positive epoch length and mμ at least 64L, the cleared inequality for the sum of the two displayed terms to be at most one half holds.

**Proof.** After substitution the first term is 32L divided by 3mμ. Multiply the proposed half bound by 6mμ. The resulting comparison is 64L+2mμ at most 3mμ. Its slack is precisely the amount by which mμ exceeds 64L.
-/

theorem vrHalve (L m u : Nat) (h : 64*L ≤ m*u) :
    64*L + 2*(m*u) ≤ 3*(m*u) := by
  omega

/-!

**Exercise 54.3 · Charge every gradient.** For n equal to ten thousand and L/μ equal to twenty, take the indicated epoch length. How many component gradients guarantee a reduction of the expected gap by a factor of at least one thousand if no individual reference gradients are stored?

**Solution.** Take m equal to 1280 and ten epochs. Each full gradient takes ten thousand calls. Each inner update uses two more. Counting even the first update at that price gives 125600 calls. Storing the reference components would reduce the calls to 112800 while taking storage proportional to nd for d-dimensional gradients.
-/

theorem vrBill :
    64*20 = 1280 ∧ 1000 ≤ 2^10 ∧
    10*(10000+2*1280) = 125600 ∧
    10*(10000+1280) = 112800 := by
  decide

/-!

**Exercise 54.4 · An unreliable interpretation.** Given just an expected gap bound of one thousandth of the initial positive gap, what failure probability follows for a final gap larger than one hundredth of the initial gap? How many successive halvings suffice to reduce this probability bound to one percent?

**Solution.** Markov gives one tenth for the first question. For the second require the expected ratio at most one ten-thousandth. Fourteen halvings suffice and thirteen fail this particular sufficient test. A high-confidence comparison should charge for the extra epochs.
-/

theorem vrMarkov :
    100*100 ≤ 2^14 ∧ 2^13 < 100*100 ∧ 10*100 = 1000 := by
  decide
/-!
# 55. A table of gradients

A snapshot supplies a reference for every index at once. SAGA instead stores a vector aᵢ for each component, typically a gradient from its last visit. Let ā be the average of the table. Sample i uniformly, use the direction

v = ∇fᵢ(x) − aᵢ + ā,

then replace the entry at i by the newly evaluated component gradient. The direction uses the table before replacement. The replacement needs only the new and old entries to update the average. The resulting step costs one fresh component gradient and, in a dense implementation, nd numbers of table storage.

## Which table is being averaged?

Given the current point and table, the mean of aᵢ is ā even if all the entries were collected at different points. Thus the conditional expectation of v is ∇F(x). If the new entry is used in the difference before forming v, that difference vanishes. The new average by itself is generally biased. Its conditional mean is (1−1/n)ā + ∇F(x)/n.
-/

def vrUpdate (s old newValue : Int) := s-old+newValue

/-!

**Lemma 55.1 · Maintaining the sum.** If the table sum equals the sum of all unaffected entries plus the old entry, removing the old entry and adding the new one gives the new table sum.

**Proof.** Split off the unaffected total. The old entry cancels. In vector coordinates the same scalar identity applies to every component of the cached sum.
-/

theorem vrReplace (s t old newValue : Int) (h : s = t+old) :
    vrUpdate s old newValue = t+newValue := by
  unfold vrUpdate
  omega

/-!
## The table has its own potential

Assume convex L-smooth components and μ-strong convexity of F. Let H be the mean squared distance of aᵢ from ∇fᵢ(x⋆). This is an analysis variable. The implementation has no need to know x⋆. The expected next H is at most (1−1/n)H + 2L D(x)/n, by the tangent argument of Chapter 53. For v, subtract the gradient at x⋆ from the component and from the stored entry. The centered table displacement has second moment at most H. Hence the conditional second moment of v is at most 4L D(x)+2H.

Write R for the squared distance to x⋆. Strong convexity gives twice the gradient inner product with x−x⋆ at least 2D(x)+μR. Thus the next expected distance is bounded by

(1−μη)R − (2η−4Lη²)D(x) + 2η²H.

Add c times the table inequality, choosing c = 4nη². The table coefficient becomes c−2η², and the gap coefficient becomes −2η+12Lη². With η = 1/(8L) the latter is negative. Dropping it proves contraction of R+cH with factor at most one minus the smaller of μη and 1/(2n). This elementary bound is enough to explain the combined dependence on sample count and conditioning.
-/

def vrPot (r h c : Nat) := r+c*h

/-!

**Proposition 55.2 · Combine two recurrences.** In a cleared one-step estimate let loss be the charge in the distance inequality, paid be a compensating charge from the table and added be its possible increase. If the two bounds below hold, the combined potential satisfies their sum.

**Proof.** Multiply the table bound by c, add the distance bound, then group the terms at each endpoint. The two different kinds of decrease remain visible for the final choice of c.
-/

theorem vrPotStep (r h u v c loss paid added noise : Nat)
    (a : u+loss ≤ r+noise) (b : v+paid ≤ h+added) :
    vrPot u v c + loss + c*paid ≤
      vrPot r h c + noise + c*added := by
  have e := Nat.mul_le_mul_left c b
  rw [Nat.mul_add,Nat.mul_add] at e
  unfold vrPot
  omega

/-!

**Exercise 55.3 · The gap coefficient.** Put η = 1/(8L) and multiply 2η−12Lη² by 64L. Check positivity. What happens at 1/(6L)?

**Solution.** The first scale gives sixteen minus twelve, hence four. At the second step size multiplying by 36L gives twelve minus twelve. This proof can still discard a zero coefficient but obtains no summable charge from it.
-/

theorem vrGapCoefficient :
    2*8-12 = 4 ∧ 2*6 = 12 ∧ 2*8 > 12 := by
  decide

/-!

**Exercise 55.4 · An unused entry.** At the optimum let every component value in the table equal its correct gradient except one entry with scalar error n. Find the two possible corrected gradients and compute their mean square.

**Solution.** The average stored error is one. The exceptional draw produces 1−n while the n−1 others give one. Their mean is zero and their mean square is n−1. Thus the algorithm can move away from the optimum until the table is also accurate.
-/

theorem vrUnused (n : Int) :
    1-n+(n-1) = 0 ∧
    (1-n)*(1-n)+(n-1) = n*(n-1) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]
  omega

/-!
# 56. Recursive gradient differences

A different way to amortize a full gradient is to estimate changes along the path. At an anchor x₀ take v₀ = ∇F(x₀). After moving from xⱼ₋₁ to xⱼ, draw a fresh batch and add to vⱼ₋₁ the batch average of

∇fᵢ(xⱼ) − ∇fᵢ(xⱼ₋₁).

Both gradients use the same index. The batch is drawn after both points are fixed. This order is central to recursive methods such as SARAH and SPIDER.

## Conditional bias and a martingale

Let eⱼ = vⱼ−∇F(xⱼ). Conditional on the history just before the draw, the mean of eⱼ is eⱼ₋₁. Thus the estimator is generally biased conditional on the history even though, starting from an exact anchor and taking expectations, its mean error is zero. The errors form a martingale at the successive sampling times. Orthogonality of a centered increment with a quantity known before the draw gives the squared norm recursion.

For a batch of b independent draws with replacement, assume the mean squared change of a component gradient between any two points is at most L² times their squared distance. Individual L-smoothness suffices. The conditional expected squared norm of the new error is then at most

‖eⱼ₋₁‖² + (L²/b) ‖xⱼ−xⱼ₋₁‖².

The previous error is not contracted. We can nevertheless keep the cumulative effect small by taking short steps and resetting at controlled intervals.
-/

def vrIncrement (old change actual : Int) := old+change-actual

/-!

**Proposition 56.1 · The prior error survives.** If two equiprobable estimates of the gradient change have mean equal to the actual change, the mean new error is the old error.

**Proof.** Add the two updates of the error. The sum of the estimated changes cancels twice the true change. The two copies of the old error remain. This identifies the conditional mean exactly.
-/

theorem vrMartingale (old a b t : Int) (h : a+b = 2*t) :
    vrIncrement old a t + vrIncrement old b t = 2*old := by
  unfold vrIncrement
  omega

/-!

**Exercise 56.2 · Bias after one random difference.** At one step let the old error be three and the two centered increments be plus or minus two. Compute the next mean and second moment. Repeat with old error minus three and combine the two experiments equally.

**Solution.** The two new values are one and five. Their mean is three and second moment thirteen. The other experiment has values minus five and minus one. Combining them gives zero mean but still second moment thirteen. Cancellation in the unconditional mean does not remove the need to bound the squared error.
-/

theorem vrConditional :
    (1 : Int)+5 = 2*3 ∧ (1 : Int)^2+5^2 = 2*13 ∧
    (1 : Int)+5+(-5)+(-1) = 0 := by
  decide

/-!
## Sum within an epoch

Take an epoch of at most q steps. Number the error terms starting at the exact anchor. Each increment variance enters every later error until the epoch ends. If the successive upper bounds are a₁,a₂ and so on, the sum of the prefix sums is bounded by q times their sum. This is a deterministic counting statement after taking expectations. It also holds for a shorter final epoch. We will apply it before discarding any negative term in the descent estimate.
-/

def vrPrefixes : List Nat → Nat
  | [] => 0
  | a :: xs => (xs.length+1)*a + vrPrefixes xs

/-!

**Lemma 56.3 · Charge an increment at most once per remaining position.** The sum of all nonempty prefix sums of a list of nonnegative charges is at most the list length times its sum.

**Proof.** The first entry occurs in every prefix. Removing it leaves the nonempty prefixes of the tail. By induction the tail charge has multiplier at most the tail length. Increasing that multiplier by one gives the desired bound.
-/

theorem vrPrefixBound (xs : List Nat) :
    vrPrefixes xs ≤ xs.length*xs.sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [vrPrefixes,List.length_cons,List.sum_cons]
    rw [Nat.mul_add,Nat.add_mul xs.length 1 xs.sum]
    omega

/-!

**Exercise 56.4 · A deliberately uneven path.** A three-increment epoch has charges 9,0,1. Compute the prefix sum total. Reverse the path of charges while keeping its total fixed.

**Solution.** The first order gives prefix sums 9,9,10 and total 28. Reversing gives 1,1,10 and total twelve. Both satisfy the crude upper bound thirty. A large early increment is paid for repeatedly, which suggests a possible benefit from changing the reset time. A data-dependent reset needs its own conditional analysis.
-/

theorem vrPath :
    vrPrefixes [9,0,1] = 28 ∧
    vrPrefixes [1,0,9] = 12 ∧ 28 ≤ 3*(9+0+1) := by
  decide

/-!
# 57. A descent inequality with a useful negative term

Leave convexity behind. Assume F is differentiable with L-Lipschitz gradient and bounded below by Fmin. We use this symbol for a lower bound and do not require it to be attained. The target is a point with small gradient. Neither a small gradient nor a small decrease certifies global optimality in this class.

## An identity for a possibly biased step

At x write g for ∇F(x) and take any search vector v. Smoothness bounds F(x−ηv) above by F(x) minus η times the inner product of g with v, plus Lη²‖v‖²/2. Twice the inner product is ‖g‖²+‖v‖²−‖g−v‖². Hence

2(F(x)−F(x−ηv)) ≥ η‖g‖² + η(1−Lη)‖v‖² − η‖g−v‖².

This is a pathwise inequality. It remains valid if the direction has a bias conditional on all previous observations. When η is below 1/L the middle term is nonnegative. Keeping it on the descent side will allow the recursive estimator to pay for its own motion.
-/

def vrSq (x : Int) := x*x

/-!

**Lemma 57.1 · Polarization.** Twice the scalar product equals the two squares minus the square of the difference. Summing over coordinates gives the inner product identity.

**Proof.** Distribute the product in the last square. After the two pure terms cancel, the mixed terms agree by commutativity.
-/

theorem vrPolar (x y : Int) :
    2*(x*y) = vrSq x + vrSq y - vrSq (x-y) := by
  unfold vrSq
  simp only [Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm y x]
  omega

/-!
## Select a point uniformly

First take v equal to g and η equal to 1/L. Summing gives the sum of squared gradients through the first N evaluated points at most 2L times the initial gap to the lower bound. Choose an index uniformly in that range independently of the trajectory. Conditional on the trajectory its expected squared gradient is exactly the arithmetic mean. The resulting bound is proportional to the reciprocal of N. To make the expected squared norm at most ε squared, the sufficient count is proportional to ε to the power minus two.

For deterministic gradients one may keep the best observed norm. With noisy gradients, choosing the smallest observed estimate can bias selection toward favorable errors. Even with exact gradients the final iterate is a different output from the best iterate.

**Proposition 57.2 · A uniform choice.** If the sum of N squared norms is at most B, and B is at most N times a requested tolerance in squared units, then the mean passes the test.

**Proof.** Multiply by the positive number N to compare the mean with the tolerance. The result is transitivity of the two bounds. The conclusion is stated in cleared units so no division or rounding is needed.
-/

theorem vrUniform (s b n t : Nat) (a : s ≤ b) (c : b ≤ n*t) :
    s ≤ n*t := by
  omega

/-!

**Exercise 57.3 · A stationary maximum.** Consider F(x) = cos x. Give a global smoothness bound. At x equal to zero compute the gradient norm and the gap to the global minimum.

**Solution.** The second derivative has magnitude at most one, so the gradient is one-Lipschitz. At the point zero the gradient vanishes and the function value is one. The minimum value is minus one, attained at π, so the gap is two. A stationary point can be a global maximum. The check records the gap once these trigonometric values are substituted.
-/

theorem vrMaximum : (1 : Int)-(-1) = 2 ∧ vrSq 0 = 0 := by
  decide

/-!

**Exercise 57.4 · A bad output rule.** Two candidate points have true scalar gradients one and four. The first is measured exactly. The second is measured as zero or eight with equal probability. Compare the expected true squared gradient of the candidate with smaller measured magnitude against choosing the first point every time.

**Solution.** The second measurement is unbiased. Half the time it looks better and the selected squared gradient is sixteen. Otherwise the first is selected and the squared gradient is one. The resulting expectation is 17/2. Always choosing the first gives one. Unbiasedness at each fixed point does not give unbiasedness after selection.
-/

theorem vrWinner :
    0+8 = 2*4 ∧ 1^2+4^2 = 17 ∧ 17 > 2*1^2 := by
  decide
/-!
# 58. A finite-sum stationarity theorem

Take the recursive update of Chapter 56 and use it in the nonconvex descent argument. Assume a finite sum with n terms, each with L-Lipschitz gradient, and a finite lower bound on F. Write Δ for the initial value minus that lower bound. Neither individual convexity nor an upper bound on the variance at the solution will be required.

**Figure 58 · Counting work.** The epoch cost combines a full refresh with many much smaller coupled updates. Count the two evaluations of each paired sample.

## A specified algorithm

Choose an epoch length q and batch size b with b at least q. At iterations divisible by q compute a full gradient v at the current point. Otherwise draw a new batch of b indices uniformly with replacement and update v by the gradient differences along the last step. Subtract ηv from the current point with η = 1/(2L). Stop after N positive steps and choose a uniformly random evaluated point independently of the run.

Let S be the sum of the expected squared norms of the v vectors and E the sum of the expected squared errors relative to the current full gradients. An increment at a nonanchor iteration has expected squared norm, after centering its noise, at most L²η²/b times the preceding expected squared direction norm. It contributes to at most q later error terms including the current one. Applying Chapter 56 in every epoch gives

E ≤ (q/b)L²η² S ≤ S/4.

The last direction of an epoch need not pay for a new difference at the next anchor. Counting even that direction on the right only enlarges the bound.
-/

def vrQuarter (e s : Nat) := 4*e ≤ s

/-!

**Lemma 58.1 · A uniform error charge.** For positive b and q ≤ b, a bound 4bE ≤ qS implies that the total error is at most one quarter of the total direction energy.

**Proof.** Increase q to b on the right and cancel the common strictly positive integer. The formulation clears the probability averages into a common scale.
-/

theorem vrCharge (b q e s : Nat) (h : 0 < b)
    (k : q ≤ b) (a : 4*b*e ≤ q*s) : vrQuarter e s := by
  have g : b*(4*e) ≤ b*s := by
    rw [← Nat.mul_assoc, Nat.mul_comm b 4]
    exact Nat.le_trans a (Nat.mul_le_mul_right _ k)
  exact Nat.le_of_mul_le_mul_left g h

/-!
## Spend the negative term

Let G be the sum of expected squared full gradients. Add the pathwise inequalities from Chapter 57, take expectations and divide by η. This gives G+S/2 ≤ 4LΔ+E. By the preceding estimate G+S/4 ≤ 4LΔ. In particular the expected squared gradient of the returned point is at most 4LΔ/N. The proof would fail if the squared direction term had been discarded before summing the recursive errors.

**Theorem 58.2 · A closed potential estimate.** In units clearing quarters, suppose 4G+2S ≤ 4B+4E and 4E ≤ S. Then 4G+S ≤ 4B. Hence G ≤ B.

**Proof.** Substitute the second upper bound for the last summand on the right. Subtract S and use its nonnegativity. Here B represents the initial function budget after division by the chosen step size.
-/

theorem vrClose (g s b e : Nat) (h : 4*g+2*s ≤ 4*b+4*e)
    (a : vrQuarter e s) : 4*g+s ≤ 4*b ∧ g ≤ b := by
  unfold vrQuarter at a
  omega

/-!
## Count calls including the last short epoch

There are exactly the ceiling of N/q anchors, each costing n component gradients. Every other step costs at most 2b calls. Using b = q equal to the ceiling of √n gives a bound of order n+√n N. Thus expected squared gradient at most ε² is guaranteed with order n+√n LΔ/ε² calls, allowing at least one iteration. This proof is for the particular constant-step recursion just described. The original SPIDER method and its variants use additional choices of step rule and output guarantees.

**Exercise 58.3 · A budget at a batch boundary.** Take n equal to 10000, b and q equal to 100, and N equal to 301. Compute the exact charged cost. How much would be missed by charging only three anchors and treating the last update as an ordinary difference?

**Solution.** Anchors at 0,100,200,300 leave 297 other steps. The cost is 99400. The mistaken calculation would spend 89600, short by 9800. The gap is an anchor minus one ordinary batch.
-/

theorem vrEpochCost :
    4*10000+297*200 = 99400 ∧
    3*10000+298*200 = 89600 ∧ 99400-89600 = 9800 := by
  decide

/-!

**Exercise 58.4 · A larger step.** Consider the same proof with b equal to q and η equal to h/L. For which h between zero and one can the negative direction charge pay all the error? Test h equal to three fifths and two thirds.

**Solution.** The charge fraction is 1−h and the error coefficient is h². Thus h²+h ≤ 1, with the positive endpoint (√5−1)/2. For three fifths, nine plus fifteen is at most twenty-five. For two thirds, four plus six exceeds nine. A failed sufficient condition alone says nothing about actual divergence.
-/

theorem vrStepTest :
    3^2+3*5 ≤ 5^2 ∧ 2^2+2*3 > 3^2 := by
  decide

/-!
# 59. What does a stochastic lower bound measure?

A result of order ε to the power minus two for a deterministic smooth function and one of order ε to the power minus four for a stochastic problem can both be sharp. To reconcile the statements ask which information a call returns, whether one seed can be applied at two points and whether the output guarantee concerns a norm or its square.

## Fresh noise at every point

Let g be an unbiased estimate at the current point, conditional on the history, with conditional variance at most σ². With constant step η no larger than 1/L, smoothness and conditional expectation give

Eⱼ F(x−ηg) ≤ F(x) − (η/2)‖∇F(x)‖² + Lη²σ²/2.

Indeed the linear term uses the mean and the quadratic term uses the squared mean plus the variance. Sum the bound and choose a random evaluated point as in Chapter 57. Its expected squared gradient is bounded by 2Δ/(Nη)+Lησ². If σ is positive choose the smaller of 1/L and ε²/(2Lσ²) as η. Taking N at least 4Δ/(ηε²) suffices. At small ε and fixed positive σ this gives the inverse fourth power. At σ equal to zero use the deterministic step directly.

Mean-squared smoothness is an extra assumption in the bounded-variance model. On its own it need not bound variance uniformly. For a balanced sign ξ the sample gradient (1+ξ)x has mean-squared change 2 times the squared displacement but variance x². To use such changes the oracle must also permit coupled evaluations. For example the random function with derivative x+ξ for a balanced random offset has sample differences independent of ξ when queried at the same seed. If the oracle draws a new seed every time, subtracting responses at identical points already has positive variance.
-/

def vrDiffNoise (a b : Int) := vrSq (a-b)

/-!

**Lemma 59.1 · Independent seeds inject a second variance.** At coincident points two independent balanced offsets of magnitude one give a mean squared difference of two. A paired seed gives zero.

**Proof.** Two of the four equally likely pairs agree and two differ by two in absolute value. Under pairing only the agreeing pairs can appear.
-/

theorem vrOracle :
    vrDiffNoise 1 1 + vrDiffNoise 1 (-1) +
      vrDiffNoise (-1) 1 + vrDiffNoise (-1) (-1) = 4*2 ∧
    vrDiffNoise 1 1 + vrDiffNoise (-1) (-1) = 0 := by
  decide

/-!
## Compare statements with their parameters visible

Carmon, Duchi, Hinder and Sidford establish lower bounds for finding stationary points of smooth nonconvex functions. Arjevani and collaborators analyze stochastic oracles. In particular their bounded-variance model requires order ε to the power minus four stochastic calls in the worst case, and their mean-squared smooth setting admits a distinct inverse-cubic lower bound with the appropriate parameter choices. These are cited results with fixed nonzero problem scales and the oracle conditions of the respective papers. They concern families of instances, allowing the dimension to grow.

Chapter 58, in contrast, can compute an exact anchor at the finite price n. One cannot insert a small n into that upper bound and compare it with the stochastic lower bound for an oracle with no such operation. If n itself scales as ε to the power minus two, the square-root term in Chapter 58 has inverse-cubic scale. This is an instructive match of exponents, not a transfer of a lower bound between models.

**Exercise 59.2 · Substitute a growing population.** Let ε = 1/u, n = u² and take u² inner steps. Compare the two terms n and √n times the number of steps for positive integral u.

**Solution.** The second term is u³. It dominates u² as soon as u is at least one. Their sum lies between one and two times u³. This substitution makes the parameter dependence explicit.
-/

theorem vrCube (u : Nat) (h : 1 ≤ u) :
    u*u ≤ u*u*u ∧ u*u+u*u*u ≤ 2*(u*u*u) := by
  have a := Nat.mul_le_mul_left (u*u) h
  rw [Nat.mul_one] at a
  omega

/-!
## From expectation to a selected output

An expected squared norm at most ε² implies expected norm at most ε by Cauchy–Schwarz. The reverse need not hold. A rare large gradient can change the second moment while making only a modest contribution to the first. Even a single successful output trial cannot be recognized for free when only noisy gradients are accessible. A stopping test is part of the algorithm, with its own cost and uncertainty.

**Proposition 59.3 · A family with a fixed mean.** For m positive, give one of m equiprobable outcomes magnitude m and every other outcome zero. The mean is one and the second moment is m.

**Proof.** The sum of magnitudes is m. The sum of squares is m squared. Divide by m. The discrete program checks these sums on a list containing the exceptional value and m−1 zeros.
-/

theorem vrRare (n : Nat) :
    let xs := (n+1) :: List.replicate n 0
    xs.sum = n+1 ∧ (xs.map (fun x => x*x)).sum = (n+1)*(n+1) := by
  simp

/-!

**Exercise 59.4 · Probability from a squared guarantee.** Suppose the expected squared gradient is at most ε²/16 with ε positive. Bound the probability of norm greater than ε. For three independent runs what is the chance all three fail this test?

**Solution.** Markov gives at most one sixteenth on each run. Independence bounds joint failure by one over 4096. Without reliable validation this bound concerns existence of a successful member among the three. It gives no rule to identify that member.
-/

theorem vrThreeTrials : 16^3 = 4096 ∧ 16 < 4096 := by
  decide

/-!
# 60. Interpolating an oracle transcript

A finite list records queried points xᵢ, values fᵢ and gradients gᵢ. A claimed worst-case sequence must be realizable by one smooth convex objective at every queried point. Independently selecting a bad local curvature at each step can violate this requirement.

## The interpolation inequality

For L positive, smooth convex interpolation in Euclidean space is equivalent to the family of inequalities over all ordered pairs

fᵢ ≥ fⱼ + ⟨gⱼ,xᵢ−xⱼ⟩ + ‖gᵢ−gⱼ‖²/(2L).

For necessity subtract the tangent at xⱼ. The resulting nonnegative L-smooth function has gradient gᵢ−gⱼ at xᵢ. A gradient step of length 1/L can decrease its value by at least the final quadratic term in the inequality. Its value after that step is still nonnegative. This is the same argument used to bound a variance in Chapter 53.

To see sufficiency put hᵢ = ⟨gᵢ,xᵢ⟩−fᵢ. On the dual space define H(p) as the maximum, over the finite nonempty index set, of

hᵢ + ⟨xᵢ,p−gᵢ⟩ + ‖p−gᵢ‖²/(2L).

At p = gⱼ every term is bounded above by hⱼ, precisely by the original inequality with left index i and right index j. The term j attains it. Therefore H(gⱼ) = hⱼ and xⱼ belongs to the subdifferential of H there. Subtracting the common quadratic ‖p‖²/(2L) leaves a maximum of affine functions, so H is strongly convex with parameter 1/L.
-/

def peSlack (xi xj fi fj gi gj : Int) :=
  2*(fi-fj-gj*(xi-xj)) - (gi-gj)*(gi-gj)

/-!

**Lemma 60.1 · The dual comparison.** At L equal to one in one dimension the slack of the primal inequality, multiplied by two, agrees with twice the difference between hⱼ and the value of the i-th dual quadratic at gⱼ.

**Proof.** Expand hᵢ and hⱼ and cancel the product xᵢgᵢ. Commutativity moves gⱼ next to the primal displacement. The remaining squared difference is identical in either order.
-/

theorem peDual (x y f g a b : Int) :
    peSlack x y f g a b =
    2*((b*y-g)-(a*x-f)-x*(b-a))-(a-b)*(a-b) := by
  unfold peSlack
  rw [Int.mul_sub b,Int.mul_sub x,Int.mul_comm x a,
    Int.mul_comm x b]
  omega

/-!
## Recover a smooth function

Take F(x) equal to the supremum of ⟨x,p⟩−H(p) over p. The quadratic lower growth of H gives attainment, and strong convexity gives a unique maximizer p(x). Its optimality condition is x in the subdifferential at p(x). Apply the strong subgradient inequalities in both directions and add. This bounds ‖p(x)−p(y)‖²/L by the inner product of x−y with that difference. Cauchy–Schwarz gives an L-Lipschitz maximizer map.

The defining supremum bounds F(y)−F(x) between the inner products of y−x with p(x) and p(y). Their difference is at most L times the squared displacement. Hence F is differentiable with gradient p(x) and is L-smooth. It is convex as a supremum of affine functions. At xⱼ uniqueness gives p(xⱼ) = gⱼ and F(xⱼ) = fⱼ. This constructs an interpolant in the original dimension.

**Exercise 60.2 · A false transcript.** A proposed one-smooth convex function has gradient zero at zero and gradient two at one. Could any two recorded values make this possible?

**Solution.** The pair violates the Lipschitz gradient condition immediately. Equivalently add the two interpolation inequalities. The inner product of gradient and position differences is two, smaller than the required squared gradient difference four. Values cancel, so no choice of them repairs the violation.
-/

theorem peImpossible (f g : Int) :
    ¬ (0 ≤ peSlack 0 1 f g 0 2 ∧
       0 ≤ peSlack 1 0 g f 2 0) := by
  unfold peSlack
  omega

/-!

**Proposition 60.3 · Repeated points.** At two identical inputs, satisfying both interpolation inequalities forces the gradient values and function values to coincide.

**Proof.** Add the two inequalities. Their combined right side exceeds the left by the squared gradient difference divided by L, so the gradient difference vanishes. Each function value is now at least the other. The checked scalar statement takes the squared difference as a nonnegative input.
-/

theorem peRepeat (f g s : Int) (hs : 0 ≤ s)
    (a : 2*(f-g) ≥ s) (b : 2*(g-f) ≥ s) :
    s = 0 ∧ f = g := by
  omega

/-!

**Exercise 60.4 · A genuinely curved pair.** For the one-dimensional quadratic x²/2 take samples at zero and two. Evaluate both interpolation slacks at smoothness one. Why are both inequalities tight?

**Solution.** The points have values zero and two and gradients zero and two. The tangent remainder of this quadratic equals half the squared displacement, exactly half the squared gradient change. Both ordered slacks vanish.
-/

theorem peQuadratic :
    peSlack 2 0 2 0 2 0 = 0 ∧ peSlack 0 2 0 2 0 2 = 0 := by
  decide
/-!
# 61. A worst case as a semidefinite program

What is the largest gap that can remain after a fixed number of steps? Chapter 60 lets us replace the unknown function by a finite transcript. A second replacement removes the dimension from the list of variables. This is the performance estimation approach of Drori and Teboulle with the exact interpolation conditions of Taylor, Hendrickx and Glineur.

**Figure 61 · From vectors to constraints.** A fixed schedule makes every query a linear combination of a short list of vectors. Inner products become entries of a positive semidefinite matrix.

## Choose the data vectors

Translate a minimizer to the origin, subtract its value and take L equal to one by dividing the function and gradients by the original smoothness bound. Retain the initial radius R. For gradient steps with fixed dimensionless lengths h₀ through h indexed by N−1, all iterates are linear combinations of the starting point x and the gradients g₀ through g indexed by N−1. Add the gradient at x indexed by N even if the algorithm would stop before requesting it. Interpolation of the final value is easier with this extra variable. Its presence in the analysis does not charge an extra query to the algorithm.

Collect x and the N+1 gradients as columns of a matrix W. The unknown Gram matrix G = WᵀW has size N+2 regardless of the ambient dimension. For a formal coefficient vector a write Wa for its physical vector. The inner product of Wa and Wb is aᵀGb. With a,b fixed this is linear in G. In particular the iterate coefficient vectors are fixed by the schedule. Every interpolation inequality is affine in G and the N+1 function values.
-/

def peVariables (n : Nat) := n+2

/-!

**Lemma 61.1 · The size of a transcript.** With the minimizer included, the number of data points is N+2. The number of ordered inequalities between different data points is (N+2)(N+1).

**Proof.** There are N+1 evaluated or recorded points including the initial point. Add the minimizer. From each source omit just its comparison with itself. In particular using unordered pairs alone would lose one direction per pair.
-/

theorem pePairs (n : Nat) :
    peVariables n * (peVariables n - 1) = (n+2)*(n+1) := by
  rfl

/-!
## Primal formulation and exactness

Maximize the final function value subject to all ordered interpolation inequalities, G positive semidefinite, and its initial diagonal entry at most R². Assign the minimizer zero value, zero position and zero gradient. The previous paragraph proves that every genuine trajectory gives a feasible point. Conversely a positive semidefinite G factors as WᵀW in dimension at most N+2. Form the prescribed iterates from its columns, read off their gradients and values, and invoke Chapter 60 to obtain a single smooth convex interpolant. The zero gradient at the origin makes it a minimizer. Running the fixed method from the reconstructed x reproduces the transcript.

Thus the supremum of this program equals the worst case over unrestricted dimensions. For a dimension cap smaller than N+2 one would need a rank constraint unless a low-rank optimum can independently be established. A small-rank numerical solution is useful evidence but rounding it may spoil feasibility.

**Exercise 61.2 · Count the scalar variables.** For three steps count independent entries of the symmetric Gram matrix, scalar objective values and ordered interpolation inequalities. Is the radius bound included in the last number?

**Solution.** The matrix is five by five with fifteen independent entries. Four scalar function values remain, since the optimum is fixed. There are twenty ordered comparisons. The radius inequality is separate and the positive semidefinite condition is a cone constraint.
-/

theorem peThree :
    peVariables 3 = 5 ∧ (5*6)/2 = 15 ∧ 3+1 = 4 ∧ 5*4 = 20 := by
  decide

/-!
## A certificate can be smaller than the program

Suppose the proposed upper bound minus the final value can be written as a sum of nonnegative multiples of the interpolation slacks, a nonnegative multiple of the starting radius slack and a sum of squared lengths of explicit linear combinations of the data vectors. The bound follows immediately. No strong duality theorem is necessary for this direction. A solver can suggest the multipliers. To prove the bound one must verify the identity and each sign without a tolerance that hides a negative eigenvalue.

**Proposition 61.3 · Add valid inequalities.** Two nonnegative interpolation slacks multiplied by nonnegative integer weights, plus a nonnegative remainder, cannot yield a negative gap between a bound and a candidate value.

**Proof.** Each product is nonnegative. Substitute their sum for the difference. The same argument works for an arbitrary finite list by induction.
-/

theorem peWitness (a b x y r u v : Int) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (e : u-v = a*x+b*y+r) : v ≤ u := by
  have p := Int.mul_nonneg ha hx
  have q := Int.mul_nonneg hb hy
  omega

/-!

**Exercise 61.4 · A sign trap.** A candidate proof ends with a symmetric matrix having diagonal entries one and off-diagonal entries two. All entries are positive. Find a vector showing it cannot be the coefficient matrix of a nonnegative quadratic remainder.

**Solution.** Use (1,−1). The cross term is minus four and the pure terms add to two. The resulting value minus two refutes positive semidefiniteness. An entrywise sign check tests a different property.
-/

theorem peIndefinite :
    let x := (1 : Int)
    let y := (-1 : Int)
    x*x+4*x*y+y*y = -2 := by
  decide

/-!
# 62. A sharp certificate for a long step

Normalize x⋆ and the optimal value to zero and L to one. Write x for the initial point, a for its gradient and b for the gradient at y = x−ha. Let f and g be the corresponding function values. We will optimize a single step over h between zero and three halves. This small problem shows how to discover a dual certificate without calling a solver.

## Pick three inequalities

Use the comparisons of each evaluated point with the minimizer and the one directed comparison from the new point to the old point. The following quantities are nonnegative by Chapter 60.

A = ⟨a,x⟩ − f − ‖a‖²/2.

D = ⟨b,y⟩ − g − ‖b‖²/2.

B = f − g − h⟨b,a⟩ − ‖a−b‖²/2.

Put c = 1+2h. The sum A+D+B cancels f and leaves minus twice g. Seek a decomposition of ‖x‖²−2cg. Subtract c times the sum. The terms linear in x determine the center of a square, namely c(a+b)/2. Expanding the remaining terms gives the identity

‖x‖²−2cg = c(A+D+B) + ‖x−c(a+b)/2‖² + c(4−c)‖a−b‖²/4.

The last coefficient is nonnegative exactly for c between zero and four. Our chosen range of h lies inside that interval. Consequently g is at most ‖x‖² divided by 2c. At h equal to three halves the final square drops out and the constant becomes one eighth.
-/

def peRemainder (c : Int) := c*(4-c)

/-!

**Lemma 62.1 · The coefficient of the mixed term.** After multiplying the square identity by four, the mixed coefficient left after completing the first square is minus twice the common pure coefficient c(4−c).

**Proof.** In the unsquared remainder the mixed coefficient is c(2h−1), equal to c(c−2). Multiplying by four and subtracting twice c squared leaves 2c²−8c. This is exactly the coefficient obtained by expanding the final squared difference.
-/

theorem peMixed (c : Int) :
    4*(c*(c-2))-2*(c*c) = -2*peRemainder c := by
  unfold peRemainder
  simp only [Int.mul_sub]
  omega

/-!
## A matching lower bound

For a unit starting point on the positive line use a Huber function of width t = 1/c. It equals x²/2 between −t and t and t times the absolute value of x minus t²/2 outside. Its derivative is the projection of x onto that interval and hence is one-Lipschitz. At x equal to one the gradient is t. The next point 1−ht is at least t because c is at least 1+h. Its value is t−(h+1/2)t², which equals 1/(2c). Thus the upper bound is sharp for every h under consideration.

At the endpoint h = 3/2 a second example attains the same value. On the pure quadratic x²/2 the point one goes to −1/2. Its function value is one eighth and its two gradients differ. The coefficient of the last square had to vanish for this example to coexist with the Huber extremizer.

**Theorem 62.2 · Two extremizers at one step.** In the normalized unit-radius problem the step 3/2 has worst gap 1/8. A Huber function of width 1/4 and the unit quadratic both attain it.

**Proof.** The displayed square identity proves the upper bound. On the Huber example the new point is 5/8 and the value is 5/32 minus 1/32. On the quadratic it is half the square of −1/2. The check uses units of eighths for coordinates and 128ths for values. The supplementary Lean certificate treats the general upper implication.
-/

theorem peExtremizers :
    let huberY := (8 : Int)-3
    let quadY := (8 : Int)-12
    2*2*huberY-2*2 = 16 ∧ quadY*quadY = 16 ∧
    8*16 = 128 := by
  decide

/-!

**Exercise 62.3 · Recover the best scalar step.** Prove that no other nonnegative fixed step gives a smaller worst gap in this model. What additional class of methods would this argument fail to cover?

**Solution.** Below three halves the Huber lower bound 1/(2+4h) is larger than one eighth. Above three halves the quadratic lower bound (1−h)²/2 is larger. The argument compares predetermined scalar steps. An algorithm receiving extra curvature information is outside this comparison. The integer test below places h on a grid of half units.
-/

theorem peHalfGrid (p : Nat) :
    (p < 3 → 2+2*p < 8) ∧
    (3 < p → 1 < (p-2)*(p-2)) := by
  constructor
  · omega
  · intro h
    have t : 2 ≤ p-2 := by omega
    have e := Nat.mul_le_mul t t
    omega

/-!

**Exercise 62.4 · Undo the normalization.** For L equal to six and R equal to two, give the step length and worst gap. Verify that the radius enters quadratically.

**Solution.** Divide the dimensionless step by six, giving one quarter. Multiplying one eighth by six and by the squared radius gives three. More generally rescale the argument by R and divide the objective by LR². The gradient in the new coordinate is the original gradient divided by LR, giving the normalized unit problem. If the radius is zero the initial point is already a minimizer.
-/

theorem peScale : 2*6 = 3*4 ∧ 8*3 = 6*2^2 := by
  decide

/-!
# 63. Two adversaries for a whole schedule

A sharp step for one call need not be optimal when repeated. Consider a predetermined sequence of nonnegative dimensionless lengths h₁ through hₙ. Normalize to smoothness and starting radius one as in Chapter 62. Write S for the sum of the steps and R for the worst final value gap over this problem class.

## A long linear region

Take the Huber function of width t = 1/(2S+1). Starting at one, the iterate after j steps is one minus t times the prefix sum through j. Indeed all prefixes are at most S, so these iterates are bounded below by (S+1)/(2S+1), at least t. The gradient therefore remains exactly t throughout. The final value gives

R ≥ 1/(4S+2).

To beat a constant multiple of inverse horizon on this family, the average step must become unbounded with the horizon. This is a necessary condition. A very long step can be destructive elsewhere.
-/

def pePrefix (total used : Nat) := 2*total+1-used

/-!

**Proposition 63.1 · The iterate stays on the outer branch.** In units of t, if a prefix has used at most total S, its remaining coordinate is at least S+1. The final Huber value has numerator 2S+1 after clearing twice the squared denominator.

**Proof.** Subtract at most S from 2S+1. At the full sum the scaled point is S+1. Twice that point minus one gives the numerator of the linear branch in the selected units.
-/

theorem peOuter (s p : Nat) (h : p ≤ s) :
    s+1 ≤ pePrefix s p ∧ 2*pePrefix s s - 1 = 2*s+1 := by
  unfold pePrefix
  omega

/-!
## A spectral adversary

On a scalar quadratic of curvature λ between zero and one the final point is the product of the factors 1−λhᵢ. The value is λ/2 times the square of this product. Any valid upper bound must dominate the supremum over the full interval. In particular, testing only curvature one can be dangerously easy. A schedule containing a unit step automatically solves that single quadratic.

The two lower bounds are invariant under reordering. On the quadratic this follows from multiplication of scalars. On the Huber adversary all iterates remain in its linear region. Reordering may still change the worst objective because the actual class contains functions on which some steps cross from one region to another.

**Exercise 63.2 · A deceptive unit factor.** Take steps one and three. Check the final polynomial at curvatures one and one half. What does the linear-region lower bound say?

**Solution.** At one the first factor vanishes. At one half the product is minus one quarter. The final gap is 1/64 there. The Huber width chosen above is 1/9 and the gap is 1/18. Looking at the largest eigenvalue alone would predict no error.
-/

theorem peUnitFactor :
    (1-1 : Int)*(1-3) = 0 ∧
    (2-1 : Int)*(2-3) = -1 ∧
    4*(1+3)+2 = 18 ∧ 18 < 64 := by
  decide

/-!
## A third adversary sees the order

Keep the two steps one and three. This time choose a Huber function of fixed width one third. With the short step first, the first iterate is two thirds. The next subtracts one, leaving minus one third. With the long step first the next point is zero and remains zero. The final gaps differ by 1/18 despite identical polynomial products and identical total step lengths.

This simple witness separates the performance on one function. It does not prove which order has the larger supremum over every function. For that stronger conclusion one needs an upper certificate for one order below a lower example for the other. This is a useful distinction when using performance estimation to design schedules.
-/

def peClip (x t : Int) := max (-t) (min x t)
def peStep (x h t : Int) := x-h*peClip x t

/-!

**Counterexample 63.3 · Commutativity fails on a clipped gradient.** In units of thirds and with threshold one, exchanging the two steps changes the final point from minus one to zero.

**Proof.** Both first gradients equal one in scaled units. The short step preserves the outer positive branch for one more call. The long step takes the point into the center immediately. The second gradients are therefore different.
-/

theorem peOrder :
    peStep (peStep 3 1 1) 3 1 = -1 ∧
    peStep (peStep 3 3 1) 1 1 = 0 := by
  decide

/-!

**Exercise 63.4 · What survives a permutation?** For two arbitrary integral step parameters and integral curvature verify the invariance of the quadratic product and of the sum. Explain why extending to any finite order needs no new identity.

**Solution.** The product factors commute and the summands commute. Any permutation can be obtained from adjacent exchanges. These identities apply to the same curvature on both calls. A gradient that changes its local slope removes that premise.
-/

theorem pePermutation (a b l : Int) :
    (1-a*l)*(1-b*l) = (1-b*l)*(1-a*l) ∧ a+b = b+a := by
  exact ⟨Int.mul_comm _ _,Int.add_comm _ _⟩
/-!
# 64. Order changes the worst case

We can sharpen the conclusion of Chapter 63. Over all smooth convex functions with L equal to one and a minimizer within unit distance of the starting point, steps one then three have strictly smaller worst final gap than steps three then one. The distinction is invisible to every quadratic test.

**Figure 64 · Same steps in two orders.** Starting at one on the asymmetric example, the upper path lands at zero and stays there. The lower path ends at minus four thirds.

## An upper certificate for the short step first

Translate a minimizer to zero with value zero. Put y = x−a with a = ∇F(x) and b = ∇F(y). Chapter 62 at h equal to one gives F(y) ≤ 1/6. To control the final long step we need a gradient bound too.

Cocoercivity at y and zero gives ⟨b,y⟩ ≥ ‖b‖². At x and y it gives ⟨a−b,a⟩ ≥ ‖a−b‖². Expand, cancel ‖a‖² and obtain ⟨a,b⟩ ≥ ‖b‖². Adding yields ⟨b,x⟩ ≥ 2‖b‖². Cauchy–Schwarz and the initial radius imply ‖b‖ ≤ 1/2, including the case b zero. Smoothness now gives

F(y−3b) ≤ F(y)+(9/2−3)‖b‖² ≤ 1/6+3/8 = 13/24.

We have bounded the sum by separate maxima. Equality in both intermediate estimates is not required for the intended separation.
-/

def peBoundShort (f g r : Int) := 2*f ≤ 2*g+3*r

/-!

**Lemma 64.1 · A short step controls the next gradient.** Suppose three scalars represent the squared gradient norm, its inner product with the previous gradient and its inner product with the new point. Under the two cocoercivity inequalities, their last two entries sum to at least twice the first.

**Proof.** Each inner product bounds the squared gradient from below. In the inequality from the two successive points the norm of the old gradient cancels on expansion. The conclusion then follows by addition.
-/

theorem peSecondGradient (old s product point : Int)
    (a : old-product ≥ old-2*product+s) (b : point ≥ s) :
    2*s ≤ product+point := by
  omega

/-!
## A lower witness for the long step first

Use a one-dimensional function with derivative clipped between minus two thirds and one. More precisely take the derivative at z to be the projection of z onto this interval and set the value at zero to zero. Integration gives the quadratic z²/2 on the central interval and the two tangent lines on its exterior. The derivative is nondecreasing and one-Lipschitz, proving convexity and the requested smoothness globally.

Starting at one, the first step of length three reaches minus two. The derivative there is minus two thirds. A unit step reaches minus four thirds. The function value on the negative outer branch is two thirds times the absolute position minus two ninths. At the final point this equals two thirds. Since 2/3 exceeds 13/24, the two suprema are strictly ordered. Neither supremum has been computed exactly.

**Theorem 64.2 · A strict separation.** Under the normalized assumptions, the order (1,3) has worst gap at most 13/24 and the order (3,1) has worst gap at least 16/24.

**Proof.** Combine the short-first certificate with the asymmetric witness just constructed. In units of twenty-fourths the intermediate gap is at most four and the squared gradient at most six. The extra factor three halves turns six into nine. The witness has value sixteen in those units.
-/

theorem peSeparate (f g r : Int) (a : peBoundShort f g r)
    (b : g ≤ 4) (c : r ≤ 6) :
    f ≤ 13 ∧ f < 16 := by
  unfold peBoundShort at a
  omega

def peAsym (x h : Int) := x-h*max (-2) (min 3 x)

/-!

**Exercise 64.3 · Verify the witness on an integer grid.** Use coordinates in thirds and project the gradient onto the interval from −2 to 3 in these units. Check both orders of the two steps on this same objective.

**Solution.** The long step sends 3 to −6 and the unit step then sends −6 to −4. In the other order the unit step reaches zero immediately and the long step leaves it there. The value at −4 in units of eighteenths is twice 2 times 4 minus 2 squared, equal to twelve.
-/

theorem peAsymSteps :
    peAsym (peAsym 3 3) 1 = -4 ∧
    peAsym (peAsym 3 1) 3 = 0 ∧
    2*2*4-2^2 = 12 := by
  decide

/-!

**Exercise 64.4 · A more general first spike.** Put a step h greater than one first, followed by nonnegative steps with sum S. Construct a lower bound by clipping the derivative above at one and below at minus t. Choose t to keep the remaining trajectory in the outer negative region.

**Solution.** The first iterate is 1−h. Write d = h−1 and take t = d/(2S+1). At any later prefix of length sum P the magnitude is d−Pt, at least t. The final value is t(d−St)−t²/2, equal to d² divided by 4S+2. The integer calculation verifies the corresponding clearance when d is a multiple of 2S+1. A long first step can be expensive when there is little time to repair it.
-/

theorem peSpike (s t : Nat) :
    (2*s+1)*t = s*t+(s+1)*t := by
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc]
  omega

/-!
# 65. The silver schedule

Is it possible to exploit very large steps without knowing where the function changes curvature? Altschuler and Parrilo analyze a recursively structured schedule. Normalize L to one again. Write ρ = 1+√2. It satisfies ρ² = 2ρ+1 and ρ−1/ρ = 2.

**Figure 65 · The first seven steps.** Two copies of the three-step block surround a taller central step. The fifth step starts the second copy.

## A recursion on blocks

The first block consists of the single step √2. Block k has length 2ᵏ−1. Concatenate this block, a central step of length 1 + ρᵏ⁻¹ and a second copy of the block. This makes block k+1. The first three step lengths are √2, 2, √2. The fourth is 1+ρ. To return to general L divide every length by L.

Equivalently the i-th step, numbering from one, is one plus ρ to the power ν₂(i)−1, where ν₂(i) is the number of factors of two dividing i. The center at index 2 to the power k has exactly k such factors. For indices in the second copy adding that center index preserves the lower power of two dividing the index in the first copy.

Let Sₖ be the total of block k. The first total equals ρ−1. The recursion gives Sₖ₊₁ = 2Sₖ + 1 + ρᵏ⁻¹. Substituting Sₖ = ρᵏ−1 and using the quadratic identity for ρ proves the corresponding formula for the next block. In particular the average step over complete blocks grows without bound.
-/

def peLength : Nat → Nat
  | 0 => 0
  | k+1 => 2*peLength k + 1

/-!

**Proposition 65.1 · Block length.** Starting with the empty block at level zero, doubling and inserting a central step gives length plus one equal to two raised to the level.

**Proof.** The new length plus one is twice the old length plus one in parentheses. The initial value of the shifted length is one. Induct on the level.
-/

theorem pePower (k : Nat) : peLength k + 1 = 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [peLength,Nat.pow_succ,← ih]
    omega

/-!
## Arithmetic in the quadratic field

Record a number a+b√2 by a pair of integers (a,b). Multiplication by ρ sends the pair to (a+2b,a+b). Multiplication by its inverse sends it to (2b−a,a−b). Therefore both the step sum and the scalar quadratic test at curvature one can be computed without floating-point arithmetic.

At curvature one a step contributes a factor 1−h. The first block has multiplier minus ρ inverse. If the magnitude for block k is ρ⁻ᵏ, repeating the block twice and inserting the center adds the three exponents −k, k−1 and −k. The resulting exponent is −(k+1). In every positive level the overall sign is negative. The objective gap at a complete block is therefore 1/(2ρ²ᵏ), where the exponent denotes 2k. The quadratic is already much easier than the linear-region witness of Chapter 63.
-/

def peSilver (p : Int × Int) := (p.1+2*p.2,p.1+p.2)
def peInverse (p : Int × Int) := (2*p.2-p.1,p.1-p.2)

/-!

**Lemma 65.2 · Reversible exact arithmetic.** The two coordinate transformations for ρ and its inverse undo each other on all integer pairs.

**Proof.** Expand the two compositions and collect the integer coefficients. The pure terms have coefficient one and the mixed coefficients cancel. This gives the inverse without solving for a floating-point root.
-/

theorem peInvert (p : Int × Int) :
    peInverse (peSilver p) = p ∧ peSilver (peInverse p) = p := by
  rcases p with ⟨x,y⟩
  simp only [peInverse,peSilver,Prod.mk.injEq]
  omega

/-!

**Exercise 65.3 · Seven steps.** Compute ρ cubed, the sum of the first seven step lengths and the final signed scalar multiplier at curvature one.

**Solution.** The pairs for ρ, its square and its cube are (1,1), (3,2) and (7,5). The sum is 6+5√2. The reciprocal cube has pair (−7,5). The signed multiplier is therefore 7−5√2, a small negative number. Directly subtracting two nearby rounded values would lose relative precision.
-/

theorem peSeven :
    peSilver (peSilver (peSilver (1,0))) = (7,5) ∧
    peInverse (peInverse (peInverse (1,0))) = (-7,5) := by
  decide

/-!
## The result beyond quadratics

Theorem 1.1 of Altschuler and Parrilo’s second paper on stepsize hedging bounds the worst normalized final gap at N equal to 2ᵏ−1 by 1 / (1 + √(4t² − 3)), where t = ρᵏ. Their result covers smooth convex functions in arbitrary dimension. It uses interpolation inequalities across different portions of the trajectory. The scalar products just computed test the theorem on one family. They do not prove that inequality on all trajectories.

With p = log₂ ρ, the upper bound has order (N+1) raised to −p. Chapter 63 gives the lower bound 1/(4ρᵏ−2) on this same schedule. The two bounds have matching exponent, approximately 1.27155. Determining the best exponent across all schedules requires a different lower bound.

**Exercise 65.4 · Read an exponent without a decimal.** Show that p lies strictly between one and three halves using comparisons of ρ squared with four and eight.

**Solution.** The square is 3+2√2. It exceeds four since two times the square root exceeds one. It is below eight since two times the square root is smaller than five. Square the two positive comparisons to check the integer bounds. Taking logarithms and dividing by two proves the claim.
-/

theorem peExponent : 1^2 < 2^2*2 ∧ 2^2*2 < 5^2 := by
  decide

/-!
# 66. A schedule that can be interrupted

A finite-horizon guarantee asks for a good endpoint at a prescribed number of calls. An anytime guarantee asks for one infinite schedule whose prefixes all perform well. Having a single infinite schedule that works at infinitely many good horizons is weaker. The silver blocks give a striking way to see the difference.

## Interrupt at the spike

Start with a unit point on the unit quadratic. After the first complete block k the displacement has magnitude ρ to the power minus k. The very next step is 1 plus ρ raised to k−1. It multiplies the magnitude by ρ raised to k−1. Just after that step the magnitude is 1/ρ, independent of k. The objective value is 1/(2ρ²). These interrupted points occur at arbitrarily large horizons. The infinite schedule read literally does not even converge in last-iterate function value on this example.

This does not contradict the complete-block upper bound. One could return the last completed point from storage, but then the output rule would differ from last-iterate gradient descent. With a known horizon one may instead take the largest complete block that fits and fill the remaining positions with zero steps, or with ordinary descent steps. This loses only a constant factor in the endpoint rate.
-/

def peInterrupted (k : Int) := -k+(k-1)

/-!

**Lemma 66.1 · The exponent at interruption.** The exponent at every first step after a complete block is minus one. At the following completed block it is minus the next level.

**Proof.** The central multiplication adds k−1 to the incoming exponent −k. The second copy adds a further −k. The first sum is constant and the second decreases by one from the previous complete exponent.
-/

theorem peInterruption (k : Int) :
    peInterrupted k = -1 ∧ peInterrupted k-k = -(k+1) := by
  unfold peInterrupted
  omega

/-!

**Exercise 66.2 · Padding a block.** Take the largest k with 2ᵏ−1 at most N. Prove that the completed block accounts for more than half of N+1 when its length is counted with the initial point.

**Solution.** The next block would have length 2 raised to k+1 minus one, strictly greater than N. Adding one and using the power recursion gives the desired strict inequality. A rate expressed as a power of the shifted horizon thus loses at most the corresponding power of two.
-/

theorem pePadding (n k : Nat) (h : n+1 < 2^(k+1)) :
    n+1 < 2*2^k := by
  rw [Nat.pow_succ] at h
  omega

/-!
## The frontier under precise quantifiers

Write Rₙ(H) for the supremum of the normalized last gap with a prescribed nonnegative vector of n steps H. Allow arbitrary dimension and a fixed class of smooth convex functions with an attained minimum. Translate and scale as in Chapter 61. The finite-horizon question minimizes Rₙ independently for each n. The anytime question fixes all the entries of one infinite vector first, then examines Rₙ on its first n entries for every n. The adversarial function in a worst-case lower bound may depend on n.

Zhang, Lee, Du and Chen construct an anytime acceleration with exponent 2p/(1+p), about 1.1195, where p is the silver exponent. The preprint by Ye and Liu gives lower bounds for this distinction. In its Theorems 1.1 and 1.2 the finite-horizon bound holds at every sufficiently large horizon for every prescribed nonnegative schedule. The anytime bound holds for infinitely many horizons of each fixed infinite nonnegative schedule. The exponents on the inverse powers are p and 2p/(1+p) respectively, each with an additional positive term of order √((log log n)/(log n)). These are cited research results. The vanishing correction leaves room for factors smaller than every fixed positive power of n.

In particular the reported lower bounds do not rule out the exponent two for accelerated methods that use other combinations of past gradients. They concern the specified last-iterate gradient recursion. A schedule chosen in response to observed gradients is a different oracle strategy. The simple interruption calculation proves a failure for one sequence, while the general anytime obstruction requires hard functions constructed for arbitrary sequences.

**Proposition 66.3 · The two exponents are distinct.** If p exceeds one then twice p divided by 1+p lies strictly between one and p.

**Proof.** Clearing the positive denominator gives 1+p less than 2p and 2p less than p+p². The second difference is p times p−1. For a rational proxy p = a/b these are integer comparisons. The same ordered-field proof applies to the real exponent.
-/

theorem peBetween (a b : Nat) (h : b < a) (hb : 0 < b) :
    a+b < 2*a ∧ 2*a*b < a*(a+b) := by
  have e := Nat.mul_lt_mul_of_pos_left h (show 0 < a by omega)
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

/-!

**Exercise 66.4 · A quantifier test.** Suppose a sequence of worst gaps is at least n raised to −(p+δₙ) for infinitely many n, with δₙ tending to zero. Explain why an upper bound K times n raised to −(p+c) for all large n is impossible for any fixed c positive.

**Solution.** Eventually δₙ is smaller than c/2. At the infinitely many lower-bound horizons beyond that point the ratio of the claimed lower value to the proposed upper scale is at least n raised to c/2. This eventually exceeds any fixed K. The discrete check captures the final comparison after a common positive scale has been cleared. The argument says nothing about a factor logarithmic in n.
-/

theorem peRatio (k r d : Nat) (a : k < r) (b : 0 < d) :
    k*d < r*d := by
  exact Nat.mul_lt_mul_of_pos_right a b

/-!
# 67. Exact experiments with two changes of curvature

An optimization experiment can lose the very difference it was designed to measure. A derivative evaluated on the wrong branch at a kink, a negative slack at machine precision or cancellation of two large numbers may look like evidence against a formula. Here all coefficients and iterates live in one of two small fields. We can ask for equality of outputs in either field.

## A data format that exposes the derivative

For positive r and s let a(x) be the projection of x onto the interval from −r to s. Store x, the value f(x) = xa(x)−a(x)²/2 and the derivative a(x) at each call, together with the same record at the returned point. In the central interval this is the usual quadratic. To the left it is the line of slope −r tangent at −r, and to the right the line of slope s tangent at s. The three formulas agree in value and derivative at both thresholds.

Run the file reproduce.py in the Experiment directory with Python 3.10 or later, with assertions enabled. The first part of the output contains six trajectories as lists of exact rational strings. The second and third parts record a certificate check and a block experiment. The saved results.json is a reference output. The file uses integer arithmetic even for an irrational step.

The two one-step runs test the tie at step 3/2. Start at one. With r = s = 2 the iterate moves to −1/2. With r = s = 1/4 it moves to 5/8. A comparison of distances would declare the quadratic run better. A comparison of final values gives equality. At the first endpoint the gradient has magnitude 1/2, twice that at the second. Thus even extremizers for one performance criterion can rank differently under a second criterion.

**Proposition 67.1 · Two terminal records.** In units of one eighth for position and derivative and one hundred twenty-eighth for value, the records for those two endpoints are (−4,16,−4) and (5,16,2).

**Proof.** The update subtracts three halves of the initial slope, eight or two in the chosen units. For final position X and derivative G in these units the scaled function value is 2XG−G². Substitution gives sixteen in both rows. The sign of the derivative identifies the side of the minimizer.
-/

theorem peRecords :
    (2: Int)*8-3*8 = 2*(-4) ∧ 2*8-3*2 = 2*5 ∧
    2*(-4)*(-4)-(-4)^2 = 16 ∧ 2*5*2-2^2 = 16 := by
  decide

/-!
## An experiment with two different questions

In the next four runs compare the two orders on both a symmetric and an asymmetric function. The symmetric widths are 1/3. The asymmetric widths are 2/3 on the left and one on the right. On the first function the order (3,1) wins. On the second it loses. This rules out pointwise dominance. The worst-case comparison of Chapter 64 still holds because it compares two suprema. The function attaining a large value for one order can be an easy instance for the other.

-/

def peThird (x : Int) := max (-1) (min 1 x)

/-!

**Exercise 67.2 · Reverse the ranking.** On the symmetric function record the two trajectories in thirds and their final values in eighteenths. Check both derivatives at the boundaries.

**Solution.** Start at three in these coordinates. The derivative is one. The unit step followed by the long step goes through two to minus one. Its final derivative is minus one and its scaled value is one. The reverse order goes through zero to zero. The derivative at either endpoint of the central interval agrees with the constant outside slope on its side.
-/

theorem peOrderSymmetric :
    3-peThird 3 = 2 ∧ 2-3*peThird 2 = -1 ∧
    3-3*peThird 3 = 0 ∧ peThird 0 = 0 ∧
    peThird 1 = 1 ∧ peThird (-1) = -1 := by
  decide

/-!
## Count equalities before interpreting them

Choose seventeen starting points from −2 to 2 spaced a quarter apart. Take all seven multiples of one quarter from zero to 3/2 as steps. Choose each width independently from 1/4, 1/2, 3/4, 1. The program computes the three slacks A, D, B in Chapter 62, the square and the remaining term. It checks each sign and the identity for all 1904 combinations. Exactly 362 combinations give equality.

It would be misleading to report that fraction as an empirical probability of worst-case behavior without stating how instances are drawn. A start at zero always gives equality. Different pairs of widths can give the same transcript because the iterates never visit a side on which the definitions differ. The grid weights parameter choices equally. It gives a very different weighting of observable transcripts.

**Exercise 67.3 · Remove a trivial stratum.** Count the equalities left after removing all starts at zero. Compare the new proportion with one sixth.

**Solution.** For the zero start the seven steps and sixteen pairs contribute 112 equalities. The remaining 1792 trials have 250 equalities. Six times 250 is 1500, below 1792. This operation is an exact conditioning on a nonzero start under the uniform grid law.
-/

theorem peStrata :
    17*7*4*4 = 1904 ∧ 362-7*16 = 250 ∧
    1904-7*16 = 1792 ∧ 6*250 < 1792 := by
  decide

/-!
## A second arithmetic

The last part of the program stores a+b√2 as a pair of signed integers. It explicitly builds the first eight blocks, multiplies the factors one minus the step and evaluates one more factor after each endpoint. An independent loop forms positive and negative powers of ρ from their respective generators. The two methods must agree on three outputs, the sum, the endpoint and the next point. Checking the next point detects a wrong step immediately after a block. A permutation inside the block would pass all three tests because both the total and the scalar product ignore order. To test order within a block, the two clipped examples suggest recording intermediate points as well.

**Lemma 67.4 · An exact relative scale.** The eighth power of ρ has pair (577,408). The reciprocal has pair (577,−408). Explain how a unit determinant controls cancellation.

**Proof.** Square 1+√2 three times. The pairs at exponents two and four are (3,2) and (17,12). Squaring once more gives (577,408). The product with the conjugate has rational part 577²−2 times 408² equal to one and zero irrational part. Evaluating the small positive quantity by dividing one by the large positive conjugate avoids subtracting nearly equal numbers.
-/

theorem pePairEight :
    17^2+2*12^2 = 577 ∧ 2*17*12 = 408 ∧
    577^2 = 2*408^2+1 := by
  decide

/-!
# 68. Turning a numerical bound into a proof

Suppose a semidefinite solver reports an upper bound 0.12499999 at step 3/2. Both witnesses from Chapter 67 violate it. A small residual in the solver log is consistent with that outcome. How much must we add to the computed value before we have a proof? This chapter develops a repair procedure whose cost can itself be certified.

**Figure 68 · Repair a numerical result.** After fixing the signs and rounding a factor, recompute the coefficient errors exactly. Bounds on the iterates price those errors.

## A universe for the error bound

Use the normalization of Chapter 61. The minimizer is zero, its value is zero and the starting norm is at most one. The steps h₀ through the last step are nonnegative constants, and the smoothness bound is one. Write xᵢ for the points and gᵢ for the gradients, including a gradient at the returned point for purposes of analysis. Let G be the Gram matrix of the list consisting of x₀ followed by g₀ through gₙ. Let F list the n+1 corresponding objective values. The dimension of G is n+2.

For an entirely elementary first estimate set R₀ = 1 and multiply the current radius by 1+hᵢ at each update. Indeed the gradient norm is at most the current norm by Lipschitz continuity and the zero gradient at the origin. The triangle inequality now gives the recursion. Every value Fᵢ is in the interval from zero to Rᵢ²/2 by the quadratic upper model at the origin. In particular tr G is at most T = 1 + Σ Rᵢ², where the sum includes both endpoints.

There is a better choice. Expand the squared norm after a step h and apply cocoercivity against zero. The change is at most h(h−2) times the squared gradient norm. For h up to two no enlargement is needed. For h above two use the gradient norm bound once more. A valid multiplier of the radius is therefore max(1,h−1). Both alternatives are sharp in the full class, as the zero function and the unit quadratic demonstrate.

**Proposition 68.1 · A smaller radius.** If all n steps belong to the interval from zero to two, T = n+2 is valid. A long step h above two increases the current squared radius by a factor of at most (h−1)².

**Proof.** Set every radius to one in the first case. There are n+1 bounded gradient columns and one initial column. In the second case the coefficient after expansion is 1+h(h−2). For a step p/q, multiply by q² to see the completed square. The factor multiplies the bound on squared distance, even if the current function value happens to fall.
-/

theorem peRadius (p q : Int) :
    q*q + p*(p-2*q) = (p-q)*(p-q) := by
  grind

/-!
## Repair the signs first

Write sⱼ for the interpolation slacks, all nonnegative on feasible transcripts. We seek a number u with Fₙ at most u. Pick rational nonnegative multipliers λⱼ and a rational matrix H. Include the initial-radius inequality among the slacks so that a constant is available. Compute the coefficients of the following expression exactly, collecting each entry of the symmetric Gram matrix only once or splitting its coefficient equally across both off-diagonal positions.

u − Fₙ − Σ λⱼsⱼ − tr(HᵀH G) = d + eᵀF + tr(EG).

Here E is symmetric. The left side defines d, e and E. An approximate factor H is harmless because HᵀH is positive semidefinite exactly. For example take a rounded factor from a numerical decomposition, with any desired number of rows. Clip small negative multipliers to zero before computing the coefficients. The new residual includes the effects of clipping. A check made before that change would belong to a different identity.

Set δ equal to the largest absolute row sum of E. For a vector v, use twice the absolute product of two coordinates at most the sum of their squares. Sum over ordered pairs with weights given by the absolute entries of E. Symmetry makes the row and column estimates equal. Thus the absolute value of vᵀEv is at most δ times its squared norm. Decompose G into a sum of outer products of coordinate rows of the list of vectors. Applying the inequality to each row gives tr(EG) at least −δT.

**Lemma 68.2 · An exact off-diagonal check.** With a symmetric two by two residual having zero diagonal and common off-diagonal entry t, a lower bound for the quadratic form is minus the absolute value of t times the squared norm.

**Proof.** For nonnegative t the difference from the lower bound is t times the square of the sum of the coordinates. For negative t it is minus t times the square of their difference. The two polynomial identities after removing the common nonnegative factor are useful tests of an implementation that stores only one triangle.
-/

theorem peOffDiagonal (x y : Int) :
    x*x+y*y+2*x*y = (x+y)*(x+y) ∧
    x*x+y*y-2*x*y = (x-y)*(x-y) := by
  constructor <;> grind

/-!
## A certificate with a remainder

The constant term d can be used with its sign. Only negative coefficients of F can hurt the lower estimate on the residual because every Fᵢ is nonnegative. Consequently the adjusted bound is

Fₙ ≤ u − d + Σ max(0,−eᵢ) Rᵢ²/2 + δT.

This follows by substituting the separate bounds into the identity and discarding the nonnegative terms. The trace of HᵀH G is nonnegative because it is a sum of squared norms of linear combinations of the generating vectors. No rank assumption is necessary. For integer arithmetic scale the entire identity, including the proposed upper value, by a common positive denominator.

**Exercise 68.3 · Cost a repair.** Suppose n = 2 and both steps are at most two. Use millionths as units. Let u be 140000, d be −3, the three components of e be 1, −4 and −8, and the maximum absolute row sum be 5. Give a certified upper value conditional on this residual report being exact.

**Solution.** The constant costs three units and the two negative coefficients cost six together. There are four columns, so the matrix term costs twenty. The final result is 140029 millionths. The arithmetic is conditional on a rational identity and sign checks. A decimal solver display alone does not meet that hypothesis.
-/

theorem peRepair (v s r : Int) (hs : 0 ≤ s)
    (hr : -3-6-5*4 ≤ r) (he : 140000-v = s+r) :
    v ≤ 140029 := by
  omega

/-!
## A small research project

Take a proposed family of schedules with bounded maximum step. At a fixed horizon search over neighboring permutations, keeping the total fixed. For each order record the best explicit lower witness, the numerical estimate and the repaired upper value separately. The linear-region witness is identical across rows. A varying lower bound must therefore use additional information, such as a change of slope along the way. The product on each fixed quadratic is also identical across rows.

A decisive result for two orders consists of an upper certificate for one and a strictly larger lower example for the other. Chapter 64 supplies an initial test pair. For longer schedules the product of worst radius multipliers can make the correction useless. One response is to certify intermediate radii with separate interpolation problems and feed those inequalities into the error estimate. This is logically sound if each intermediate problem is certified without relying on the later result. Keep the dependency order with the certificates.

**Exercise 68.4 · Separate the orders despite rounding.** Suppose the upper bound 13/24 in Chapter 64 were available only with a nonnegative additive correction ε. How large a correction preserves strict separation from the opposite lower example?

**Solution.** The difference between 2/3 and 13/24 is 1/8. Thus any correction strictly less than 1/8 suffices. At equality these certificates allow a tie. If a lower witness has error too, charge the sum of the two one-sided errors to the same margin. This test can decide whether another round of rational reconstruction is worth attempting.
-/

theorem peSeparation (u v d : Int)
    (h : 8*(u+v) < d) :
    13*d+24*u < 16*d-24*v := by
  omega

/-!
# 69. Reading guide and subject index

When comparing complexity theorems, write each result on a separate sheet. Put the function class and dimension first. Then specify the initial information, the oracle response, the cost of a call, the permitted use of memory and the output criterion. Finally write the quantifiers over the algorithm, the function and any random variables. Read the rates only after aligning the sheets. The following comparisons suggest places where that effort pays off.

## From linearization to a convergence rate

For Chapters 1–17 start with Sébastien Bubeck’s [Convex Optimization](https://arxiv.org/abs/1405.4980). Compare the dependence on diameter for a bounded domain with the dependence on starting distance for an unconstrained problem. In a proof by summation identify the one boundary term that carries this information. An a priori bound on every iterate is more than some of these arguments need.

For a stochastic oracle read Bottou, Curtis and Nocedal on [large-scale optimization](https://arxiv.org/abs/1606.04838). Make two columns for the variance at a generic point and the variance at a minimizer. An assumption on one column need not give the desired bound on the other. Compare Lacoste-Julien, Schmidt and Bach on [weighted averaging for stochastic subgradient methods](https://arxiv.org/abs/1212.2002). Derive the weight from the coefficient of squared distance rather than guessing the answer from a rate table.

## Proximal geometry and saddle problems

The account of [proximal splitting by Combettes and Pesquet](https://arxiv.org/abs/0912.3522) gives a broader operator framework for Chapters 18–34. Identify the point at which the backward operator is evaluated. This small distinction changes the point at which a subgradient is available. For comparisons with coordinate updates see Richtárik and Takáč on [randomized coordinate descent](https://arxiv.org/abs/1107.2848). Count a coordinate solve and a full sweep in separate units.

Read Beck and Teboulle on [mirror descent and nonlinear projections](https://www.sciencedirect.com/science/article/pii/S0167637702002316) alongside Lu, Freund and Nesterov on [relative smoothness](https://arxiv.org/abs/1610.05708). In the first case geometry may enter the proof through a dual norm bound. In the second it enters through the departure of the objective from its affine model. Keep the two arguments of each Bregman divergence in order, especially when the reference function is entropy.

For a primal–dual comparison take the [algorithm of Chambolle and Pock](https://doi.org/10.1007/s10851-010-0251-1). Mark every extrapolation in one complete iteration. Track which crossed terms it cancels when the two proximal inequalities are added. Try replacing a restricted test set for the gap by the entire space. The resulting supremum can be infinite even for a finite pair of trial points.

## Momentum, acceleration and limits on information

For Chapters 35–38 compare the control perspective of Lessard, Recht and Packard on [integral quadratic constraints](https://arxiv.org/abs/1408.3595) with Goujaud, Taylor and Dieuleveut on [limitations of the heavy-ball method](https://arxiv.org/abs/2307.11291). A computation on a fixed spectrum uses a single diagonalization for every iteration. Try to identify that step in a proof for a piecewise quadratic function whose active region varies.

For Chapters 39–45 read Wilson, Recht and Jordan on [Lyapunov analyses](https://arxiv.org/abs/1611.02635) and Allen-Zhu and Orecchia on [linear coupling](https://arxiv.org/abs/1407.1537). Translate the state variables between two descriptions of acceleration. Verify the location of the oracle call before comparing the scalar recurrences. Beck and Teboulle’s [FISTA paper](https://doi.org/10.1137/080716542) and O’Donoghue and Candès on [adaptive restart](https://arxiv.org/abs/1204.3982) make a useful second pair. Classify separately a restart period proved from known curvature and a restart chosen by observing the run.

For Chapters 46–51 consult Drori and Taylor on [lower bounds under strong convexity](https://arxiv.org/abs/2101.09740) and Taylor and Drori on the [information-theoretic exact method](https://arxiv.org/abs/2101.09741). Compare Corollary 4 of the former with Theorem 3 of the latter. Mark the distance criterion, number of calls and richness of the instance family. For finite accuracy see Schmidt, Le Roux and Bach on [inexact proximal gradient methods](https://arxiv.org/abs/1109.2415). Write the error in the same units as the term used in the potential.

## Finite sums and stationary points

For Chapters 52–56 use Johnson and Zhang’s [SVRG](https://proceedings.neurips.cc/paper/2013/hash/ac1dd209cbcc5e5d1c6e28598e8cbbe8-Abstract.html), Defazio, Bach and Lacoste-Julien’s [SAGA](https://arxiv.org/abs/1407.0202) and Nguyen and collaborators’ [SARAH](https://arxiv.org/abs/1703.00102). At the beginning of a step freeze everything except the sampled index. Compute the mean of the next direction. For the recursive estimator distinguish a conditionally unbiased difference from a conditionally unbiased gradient estimate.

For Chapters 57–59 see Fang and collaborators’ [SPIDER](https://arxiv.org/abs/1807.01695). Compare the reset frequency, batch size and step rule with the finite-sum proof here. Match the stationarity criterion to the [deterministic lower bounds of Carmon and collaborators](https://arxiv.org/abs/1710.11606) and the [stochastic lower bounds of Arjevani and collaborators](https://arxiv.org/abs/1912.02365). In the stochastic case check whether a single seed can be used to evaluate the sample gradient at two locations. The answer determines whether variance reduction by coupled differences is available.

## Performance estimation and stepsize schedules

Read Drori and Teboulle’s [performance estimation formulation](https://arxiv.org/abs/1206.3209) before Taylor, Hendrickx and Glineur’s [smooth strongly convex interpolation theorem](https://arxiv.org/abs/1502.05666). A set of necessary inequalities suffices for many upper bounds. To recover an example attaining the bound from an optimizer of the matrix problem one also needs a sufficiency argument. Chapters 60–62 separate these tasks.

For Chapters 63–66 read Theorem 1.1 of Altschuler and Parrilo on the [silver stepsize schedule](https://arxiv.org/abs/2309.16530). Compare its specified final times with the prefixes considered by Zhang, Lee, Du and Chen in [anytime acceleration](https://arxiv.org/abs/2411.17668). In particular distinguish the infinite extension of one block construction from a sequence designed for interruption.

Theorems 1.1 and 1.2 of the [preprint by Ye and Liu](https://arxiv.org/abs/2609.09152) are the lower-bound inputs in Chapter 66. Read the quantifier over horizons twice. Record separately the limiting power and the explicit correction in the exponent. For a seminar project compare the proved asymptotic statement with the finite separations one can certify by the method of Chapter 68. A short schedule and an asymptotic lower bound answer different questions.

## A route through the Lean library

The supplemental library has two independent entry points. In the Formalization module inspect the fields of Trace and the hypotheses of Valid. Start with the four-step example. Use the comparison at each time and telescope to get a bound on the weighted sum. Then examine how a desired conclusion about one point changes the sign, positivity and monotonicity assumptions.

In the Certificate module read Fits alongside Chapter 62. The step p/q has positive denominator. The slacks have been multiplied by 2q. First check the identity in Gram entries, then the conversion from a list of coordinate rows and the proof of positivity. The two final witnesses exhibit equality data. The English argument supplies the analytic link between a smooth function and its interpolation inequalities. The separate calculation in Chapter 67 can expose a coding mistake long before one attempts a proof about all input lists.

## Subject index by chapter

**A–C.** Acceleration, 39–45 and 51. Anytime schedules, 66. Bregman divergence, 24–27. Certificates, 8, 51, 62 and 68. Chebyshev polynomial, 36. Cocoercivity, 7, 9, 64 and 68. Conditional expectation, 14–16 and 52–56. Coordinate descent, 22–23. Curvature, 3–4 and 27. Cycles, 38.

**D–H.** Descent lemma, 3–5. Douglas–Rachford iteration, 30. Entropy, 26. Error accumulation, 49–50 and 68. Exact line search, 10. Extragradient, 33. Finite sums, 52–58. FISTA, 44. Gradient mapping, 17 and 21. Gram matrix, 61–62 and 68. Heavy ball, 37–38. Huber functions, 8 and 62–67.

**I–P.** Interpolation, 60–61. Last iterate, 15, 64 and 66. Lipschitz gradient, 3 and 7. Lower bounds, 46–48, 51, 59 and 66. Mirror descent, 25–26. Monotone operators, 28–30. Moreau envelope, 19. Normal cone, 11. Oracle, 1, 14, 47 and 59. Performance estimation, 61–62 and 68. Potential, 6, 25, 39–44 and 55. Primal–dual gap, 32–34. Projection, 11 and 17. Proximal map, 18–21 and 43.

**Q–Z.** Quadratic functions, 10 and 35–38. Relative smoothness, 27. Resolvent, 29. Restart, 45. Saddle point, 32–34. Sampling without replacement, 52. Silver steps, 65–67. Splitting, 20 and 28–34. Stationarity, 5, 17, 21 and 57–59. Strong convexity, 4, 9, 41 and 48. Subgradient, 12–13. Telescope, 6, 25 and 44. Variance reduction, 53–58. Zero chain, 46–47.
-/

end C31
