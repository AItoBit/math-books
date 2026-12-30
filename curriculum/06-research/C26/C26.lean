module

public import Std
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.Variance
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import MathBooks.Research.C26Support.GoldenThompsonInequality

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

@[expose] public section

namespace C26

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-!
# Randomized Numerical Linear Algebra

A least squares fit may depend on just one row out of a million. If we can afford to read only a sample twice, how do we keep that row from disappearing? A good answer must say both what the sample preserves and how we will know when the answer is wrong.

## Two matrices that look identical to a sampler

Consider a single column with n entries. In the first problem every entry is one and every response is zero. In the second problem replace the last entry and its response by n. The fitted scalar changes from zero to n² divided by n²+n−1. Most of the observations have not changed. An algorithm allowed to look only at a small uniform sample may return exactly the same answer on these two problems. Ask first what information it was allowed to read. Then ask how much confidence its output deserves.

There is a different risk when the only operation available is multiplication by a matrix. Suppose we estimate its trace from a few random vectors. A small error in an average can coexist with a large error in one contribution. If we use the same contributions to select a subspace and to validate it, an apparently perfect answer may result from an unintended dependence. Chapters 45–52 examine this problem and several ways of exploiting, or avoiding, dependence.

## Audience and conventions

C26 assumes C3, Numerical Linear Algebra, and P8, High-Dimensional Probability. You should be able to derive the normal equations, work with an orthogonal projector, diagonalize a real symmetric matrix and manipulate conditional expectations. A first reading can take the explicitly cited concentration inequalities as given. On a second reading examine where boundedness, independence and a common subspace enter each use.

We work over the reals unless otherwise stated. A data matrix normally has n rows and d columns. For a square operator n denotes its order. The Euclidean norm on vectors induces the spectral norm on matrices. The Frobenius norm counts all squared entries before taking a square root. A superscript T denotes transpose. A dagger denotes the Moore–Penrose inverse. The distortion parameter in an embedding refers to squared norms unless the statement explicitly measures lengths. Probabilities concern the random choices of the algorithm on a fixed input. A guarantee simultaneous for all vectors of a fixed subspace can be much stronger than one for a single vector.

## Reading paths

**Regression and solvers.** Use Chapters 1–7 to identify the quantity to preserve, Chapters 8–15 for embeddings and Chapters 16–30 for sampling and preconditioning. Compare the number of matrix entries read with the size of the smaller system actually solved. Write down both passes over the data when a method first estimates sampling probabilities.

**Spectra and operators.** Read Chapters 31–45 for the transition from range finding to Krylov methods, low-rank reconstruction and independent validation. Then read Chapters 46–57 for trace and log-determinant estimation. A vector of n entries, a basis of k such vectors and a k by k core matrix have very different storage costs even if they arise from the same number of operator calls.

**Research seminar.** Choose a fixed matrix from the final experiments. Predict which change of basis alters the distribution of a sign probe but leaves a Gaussian test unchanged. Derive a bound before measuring its slack. The last part includes a reproducible comparison and a reading guide to recent work. We distinguish proven bounds from a proposed experimental protocol.

## Reading the formal work

The prose gives the mathematical argument. Each numbered result has a Lean 4 declaration immediately below its proof or solution. Its type specifies the checked part, which may be a general algebraic identity, a discrete model or an implication with an analytic hypothesis made explicit. For a rational estimate, read the factors used to clear denominators before interpreting a natural-number inequality. Natural subtraction truncates at zero. Integer subtraction retains the sign.

The accompanying Lean project imports the complete book and a set of companion modules in C26Lab. The Gaussian calculations in Chapters 10–12 and the strong law in Chapter 23 use Mathlib measures. The companion modules retain their standard-library models. In particular, checking a bound conditional on a moment estimate does not prove the analytic moment estimate itself. The external results and their hypotheses are identified where they are used.
-/

/-!
# 1. The row that decides a fit

A row access experiment makes the stakes of randomization precise. A data file describes a real n by d matrix A and a response vector b of length n. At a requested index i we can read the row of A and the corresponding entry of b. We want a vector x with small loss F(x) = ‖Ax−b‖², using the Euclidean norm. Suppose d is much smaller than n. How many indices have to be inspected?

**Figure 1 · A rare observation.** A sample can agree on every row it reads and still miss the one observation that changes the fit. Compare the bottom entries.

## An adversary with one nonzero response

Take d equal to one. All but one of the rows are zero, with zero responses. At an unknown index J the design entry is one and the response is either one or minus one. A solver that has seen J can return the response and fit exactly. A solver that missed J received exactly the same information for either response. Since the optimum loss is zero, any finite multiplicative guarantee requires an exact fit.

This difficulty survives a positive noise floor. Add an always visible observation with design entry zero and response one. The two losses are now 1+(x−1)² and 1+(x+1)². Their sum is 4+2x², so the worse of them is at least two. Each optimum equals one. A ratio strictly smaller than two therefore still distinguishes the signs. At ratio two the output zero works for both.
-/

def cfLoss (x y : Int) := 1+(x-y)^2

/-!

**Lemma 1.1 · A minimax certificate.** The two losses sum to four plus twice the squared input, and at the origin each equals two.

**Proof.** The linear terms of the two squares have opposite signs. Cancelling them leaves two copies of the squared input and four constant units. The polynomial identity works over the reals. We check it on arbitrary integers here.
-/

theorem cfLossPair (x : Int) :
    cfLoss x 1 + cfLoss x (-1) = 4+2*x^2 ∧
    cfLoss 0 1 = 2 ∧ cfLoss 0 (-1) = 2 := by
  unfold cfLoss
  grind

/-!
## Turning loss into an observation

Let the solver announce a real number x and decode it as positive exactly when x is positive. On the positive input a wrong decision gives x ≤ 0, hence (x−1)² ≥ 1. On the negative input a wrong decision gives x > 0, hence (x+1)² > 1. In either case the noisy loss cannot be less than two. An exact fit in the noiseless experiment must return the signed unit itself.

The implication goes one way. Guessing a positive sign and returning ten would be disastrous even if the hidden response were positive. For a lower bound we can afford to credit such a leaf. To establish attainability we must also specify the magnitude. In the companion proofs, the sign recovery lemma handles the first step and the exact sign construction handles the second.

## Adaptive requests

Put a uniform distribution on the special position among n candidate rows, independently of a fair response sign. Condition first on every random choice internal to the algorithm. Follow its execution on answers that always report zero. This produces a fixed list of at most m distinct requested indices if the algorithm has a budget of m calls. Repeated requests only shorten that list of distinct indices.

The actual execution reaches J if and only if the zero-answer list contains J. Until then the answers agree, even for an adaptive algorithm. On a miss the output is independent of the sign and succeeds for at most one sign. If the list has h distinct indices, at most 2h+(n−h) of the 2n equally likely inputs can succeed. Averaging over the internal choices yields success probability at most one half plus m divided by 2n. A uniform success guarantee on every input implies the same guarantee under this particular distribution.

There is a small trap in charging calls to a nonexistent data file. A solver might be promised that some response is nonzero. Its advertised budget need only hold on files satisfying that promise. Suppose a candidate never occurs on the zero path. Put the hidden entry there. All replies agree with that path, so its distinct calls have been made on a genuine input. Otherwise take the last candidate to occur for the first time on the zero path. The actual execution with this hidden entry asks for every candidate by the time it reaches that position. In both cases the count of distinct candidates on the zero path is bounded by a cost paid on a promised input.

The proof for the last remaining candidate uses the second idea recursively. Postpone a hit while a different candidate remains available. The argument permits revisits and early stopping. It never needs to charge a call made after the last possible first hit.

**Proposition 1.2 · A necessary budget.** Success on nine tenths of all sign and position pairs forces inspection of at least four fifths of the candidate rows on the zero path for a deterministic algorithm.

**Proof.** Even crediting every visited position with both successful signs, the number of successful pairs is at most n+h. Compare ten times this bound with eighteen times n. The same linear inequality in the expected path length holds after averaging over a randomized algorithm.
-/

theorem cfBudget (n h wins : Nat) (u : h ≤ n)
    (v : wins ≤ 2*h+(n-h)) (w : 18*n ≤ 10*wins) :
    4*n ≤ 5*h := by
  omega

/-!

**Exercise 1.3 · Achieve the bound.** For n equal to fifteen, find the smallest number of distinct requests that allows failure probability at most one tenth on every input. Describe the randomization explicitly.

**Solution.** Choose a uniformly random twelve-element subset and inspect it in increasing order, stopping at the first hit. A hit reveals the sign. Return the signed unit you observe. On a miss return the signed unit chosen by an independent fair coin. Each fixed position is missed with probability three fifteenths. A wrong guess costs another factor one half, giving one tenth. With eleven requests the upper bound on the success count is twenty-six out of thirty, too small.
-/

theorem cfFifteen :
    10*(15+12) = 9*(2*15) ∧
    10*(15+11) < 9*(2*15) := by
  decide

/-!
## A finite random tape you can inspect

Make one ticket for every increasing list of twelve positions. The first candidate can either be included, leaving eleven more choices, or excluded, leaving twelve. This recurrence enumerates the tickets without duplication. There are 455 tickets. Fix an arbitrary hidden position before drawing. Including it leaves eleven choices among fourteen, so 364 tickets hit it. This argument applies even to the final position, although the solver may stop early on many other inputs.

Issue each ticket twice, once with each fallback sign. Each hit earns two successes. Each miss earns one. For either fixed response the count is therefore 455+364 = 819 successes in 910 equally likely runs. The maximum number of calls is twelve and no history repeats a position. The proof in Design.threshold compares this concrete strategy with arbitrary finite lotteries over adaptive query trees. The proof of the lower bound on the loss needs only monotonicity, constant preservation and additivity of the seed average on bounded counts.

Try deleting the fallback coin while always guessing positive. The average over the two signs is unchanged. A negative input now loses on all 91 missing tickets. It is the per-input requirement that makes a fair fallback useful.

## Paying for access

Linear sketching changes the resources available. In one pass over all rows we can accumulate weighted sums into a smaller array and perform expensive factorizations only on that array. The hard row then participates even when the number of retained sums is small. In another model an index structure built from the design lets us draw nonuniform rows many times for different responses. Such an index costs time or memory to build. Claims about a fast solve need to specify which of these arrangements is available.

**Exercise 1.4 · An accounting test.** A preprocessing stage costs 800 units and makes each later fit cost 30 units. A direct fit costs 110 units each time. Determine the first number of fits at which the preprocessing plan is strictly cheaper.

**Solution.** Each later fit saves eighty units. Ten fits recover the cost exactly. The eleventh gives the first strict improvement. This comparison assumes a fixed design and that all reads of a new response are included in the per-fit charge.
-/

theorem cfAmortized (k : Nat) :
    800+30*k < 110*k ↔ 11 ≤ k := by
  omega

/-!
# 2. The choice of a coordinate system

A compressed least squares problem should keep track of a distance to a subspace. Before introducing random matrices it helps to separate two questions. Which point of the subspace is closest to the data? How accurately can we recover its coordinates in the original columns?

**Figure 2 · The projection triangle.** With design vector (3,4) and response (2,11), the fitted vector is (6,8). The residual (−4,3) is perpendicular to the design.

## The projection identity

Let A have rank r. Choose an n by r matrix Q with orthonormal columns spanning the column space of A. Write A = QR with R of size r by d and full row rank. For full column rank this can be a thin QR factorization with triangular R. For dependent columns a basis can first be extracted, and the remaining columns expressed in that basis. In either case QᵀQ is the identity on r coordinates.

Put y = Qᵀb and e = b−Qy. Then Qᵀe vanishes. Every residual is the sum of Q(Rx−y) and −e, which are perpendicular. Thus

F(x) = ‖Rx−y‖² + ‖e‖².

Since R maps onto the r-dimensional coordinate space, there is at least one solution to Rx = y. Every such solution gives the same prediction Qy and the same minimum squared residual ‖e‖². Any two of these coefficients differ by a vector in the kernel of A. This proof includes b already in the column space and the zero matrix with its empty orthonormal basis.

Two logically different choices are being made. One is a coordinate system for the column space. The other is a coefficient for a particular right-hand side. The companion result Fit.minimum accepts the factorization, orthonormality and surjectivity as explicit inputs. A second route through the normal equations avoids these inputs. Along any line through a minimizer the linear term in the loss expansion must vanish, since otherwise a sufficiently small step of the opposite sign improves the fit. Conversely, a vanishing cross term leaves a sum of the old loss and a nonnegative square. This argument is useful when a numerical method produces a candidate but never produces Q.

**Lemma 2.1 · The cross term.** If two plane vectors (a,b) and (u,v) have zero inner product then the squared length of their difference is the sum of the two squared lengths.

**Proof.** Expand the two squares. The entire mixed contribution is minus twice au+bv in parentheses. The dimension-independent identity follows by summing the same scalar expansion in every coordinate.
-/

theorem cfPythagoras (a b u v : Int) (h : a*u+b*v = 0) :
    (a-u)^2+(b-v)^2 = a^2+b^2+(u^2+v^2) := by
  grind

/-!
## Two observations with unequal weights

Take a single column with entries three and four. A perpendicular column has entries minus four and three. Both columns have length five. The two unit vectors obtained by dividing by five form an orthonormal basis of the plane. For data (p,q) the fitted coefficient is (3p+4q)/25 and the minimum squared residual is (−4p+3q)²/25. The factor twenty-five arises once from normalizing the direction and once from converting the length along that direction into a coefficient of the unnormalized design.
-/

def cfTwo (x p q : Int) := (3*x-p)^2 + (4*x-q)^2

/-!

**Proposition 2.2 · Clear every denominator.** Multiplying the two-row objective by twenty-five gives a square measuring the coefficient discrepancy plus a square independent of the choice of coefficient.

**Proof.** Resolve the residual into the two perpendicular directions above. Their dot products with the residual are 25x−3p−4q and 4p−3q. The sum of the two squares is twenty-five times the squared residual.
-/

theorem cfResolved (x p q : Int) :
    25*cfTwo x p q =
    (25*x-3*p-4*q)^2 + (4*p-3*q)^2 := by
  unfold cfTwo
  grind

/-!

**Exercise 2.3 · A residual with no coefficient error.** Take p equal to two and q equal to eleven. Find the optimum and the error at coefficient three. Which part of the objective remains after an exact solve?

**Solution.** The numerator of the coefficient is fifty, giving the optimum two. The perpendicular numerator has magnitude twenty-five. Thus the irreducible loss is twenty-five. Moving to coefficient three adds the squared column length, increasing the loss to fifty. A nonzero residual here is compatible with zero coefficient error.
-/

theorem cfUnavoidable :
    3*2+4*11 = 25*2 ∧ cfTwo 2 2 11 = 25 ∧
    cfTwo 3 2 11 = 50 := by
  decide

/-!
## What a normal equation says

At every minimizer the residual is perpendicular to every column, hence Aᵀ(Ax−b) = 0. Conversely this condition makes the residual perpendicular to every feasible change AΔx. The projection identity proves optimality. This reasoning justifies the equations even when the Gram matrix is singular. Solving them by explicitly forming that matrix can introduce a separate numerical difficulty, as the next chapter explains.

**Exercise 2.4 · Two answers to a singular system.** Take the column (3,4) twice. With the same data as before show that any coefficient pair of sum two is optimal and determine the unique minimum length pair.

**Solution.** Only the sum enters the objective. Twice the squared coefficient norm is the squared sum plus the squared difference. With sum two, minimal length therefore means equal coefficients, namely one and one. The identity below keeps the sum as a constraint.
-/

theorem cfSingular (x y : Int) (h : x+y = 2) :
    cfTwo (x+y) 2 11 = 25 ∧
    2*(x^2+y^2) = 4+(x-y)^2 := by
  constructor
  · rw [h]
    decide
  · have e : 2*(x^2+y^2) = (x+y)^2+(x-y)^2 := by
      grind
    rw [e,h]
    rfl

/-!
# 3. A small residual can hide a large coefficient

Set A equal to the diagonal matrix with entries one and a positive number t below one. For right-hand side (0,t) the exact coefficient is (0,1). The trial coefficient zero misses that coefficient by one, yet its residual has length t. No absolute residual threshold independent of t controls the coefficient error on these examples.

## The singular directions

For a real n by d matrix A of rank r greater than zero use the compact singular value decomposition A = UΣVᵀ. The columns of U and V are orthonormal bases for the column space and the row space, respectively. The diagonal of Σ consists of the positive singular values in decreasing order σ₁ through σᵣ. The spectral theorem applied to AᵀA constructs V. Dividing each corresponding image under A by its singular value gives the orthonormal columns of U.

The minimum norm solution of the least squares problem is x⋆ = VΣ⁻¹Uᵀb. This vector minimizes because it gives the projected data UUᵀb. It is perpendicular to the null space, so adding a null vector can only increase its length. Write A† for the map taking b to this solution. Its operator norm, the largest output norm over unit inputs, is 1/σᵣ. The ratio κ = σ₁/σᵣ is the condition number on the active subspaces. For a general perturbation of b the absolute change in x⋆ is at most the norm of that perturbation divided by σᵣ. Equality occurs along the last column of U.

**Lemma 3.1 · The missing lower bound.** If a squared prediction error P dominates a squared coefficient error E times a positive squared lower scale s, and P is at most t, then sE ≤ t. In particular P smaller than sk excludes E at least k.

**Proof.** Compose the two inequalities. If E is at least k, multiplication by a nonnegative s preserves this order. On the active subspace the singular value expansion supplies s equal to the smallest positive singular value squared. The discrete check starts with that lower estimate.
-/

theorem cfPredict (P E s t k : Nat)
    (h : s*E ≤ P) (g : P ≤ t) (small : P < s*k) :
    s*E ≤ t ∧ E < k := by
  refine ⟨Nat.le_trans h g, ?_⟩
  apply Decidable.byContradiction
  intro w
  have a := Nat.mul_le_mul_left s (Nat.le_of_not_gt w)
  omega

/-!
## Forming a Gram matrix

The nonzero eigenvalues of AᵀA are the squared singular values. Consequently a full column rank design with condition number κ gives a Gram system with condition number κ² in the Euclidean norm. A backward error of size u relative to the Gram matrix norm can already be comparable to its smallest eigenvalue when uκ² is of order one. This statement is about a possible perturbation. Actual rounding errors depend on how inner products are evaluated and on the data.

Take the columns (1,0) and (1,t). The exact Gram entries are one except for the last diagonal entry 1+t². Rounding that last entry down to one makes the matrix singular. For a toy arithmetic that rounds to the nearest multiple of 1/M, with M a positive integer, this happens whenever 2Mt² < 1. It can happen even if the nonzero t is exactly representable on the input grid.

**Exercise 3.2 · A visible input disappears.** On the grid with M equal to one hundred take t equal to one hundredth. Compute the exact Gram determinant and the determinant after rounding.

**Solution.** The exact determinant is t², or one ten-thousandth. In units of one ten-thousandth the increment in the final entry is one and the grid spacing is one hundred. Thus the closest grid point is one and the rounded determinant vanishes. Scaling both columns by one hundred clears all denominators in the test.
-/

theorem cfRoundedGram :
    2*1 < 100 ∧
    10000*10001-10000*10000 = 10000 ∧
    10000*10000-10000*10000 = 0 := by
  decide

/-!

A rounding check must exclude every other grid point. In units of the grid spacing, an entry at distance strictly less than one half from a given integer is closer to that integer than to any other. The strict inequality matters at a tie. The proof in Scale.nearestOne first treats an arbitrary integer competitor and only then specializes to the hundredth grid. A determinant computed from exactly rounded entries can still carry the wrong rank information.

**Proposition 3.3 · A determinant test for two columns.** The determinant of the Gram matrix of two plane columns equals the square of their signed area.

**Proof.** For columns (a,b) and (c,d), expand the product of the squared norms and subtract the square of ac+bd. The surviving three terms are precisely the expansion of (ad−bc)². This identifies the quantity lost by rounding in the preceding example.
-/

theorem cfArea (a b c d : Int) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 =
      (a*d-b*c)^2 := by
  grind

/-!

**Exercise 3.4 · What can be certified without rank?** Give two coefficients an arbitrarily large distance apart that make the same prediction for the row (1,1). Explain why comparing only losses cannot distinguish them.

**Solution.** Compare (0,0) with (k,−k). Their predictions agree for every k and every right-hand side therefore produces the same residual. The squared coefficient distance is 2k². A coefficient certificate must fix the null space component, for example by selecting the minimum norm representative.
-/

theorem cfNull (k : Int) :
    k+(-k) = 0 ∧ k^2+(-k)^2 = 2*k^2 := by
  grind

/-!
# 4. The scale on which to compare errors

A student comparing two approximate matrices reports that one has smaller error. To interpret the claim, ask what will be applied to the matrix next. Multiplication by a carefully chosen direction and multiplication by an isotropic random probe measure different quantities.

## Two matrix norms

For a real matrix B define its spectral norm ‖B‖₂ as the largest length of Bx over unit vectors x, and its Frobenius norm ‖B‖F as the square root of the sum of all squared entries. An orthogonal change of output basis preserves each column length. An orthogonal change of input basis preserves each row length. Hence the Frobenius norm is invariant under both changes. The singular value decomposition gives ‖B‖F² equal to the sum of squared singular values and ‖B‖₂ equal to the largest singular value, with both norms zero for the zero matrix.

For nonzero B the stable rank is ‖B‖F² divided by ‖B‖₂². It lies between one and the rank because the largest squared singular value is at most the sum and at least the average over the positive terms. A long tail of small singular values can leave this ratio close to one. Nevertheless a requirement to preserve every vector of a column space can force as many sketch rows as the exact rank.
-/

def cfEnergy : List Nat → Nat
  | [] => 0
  | a :: xs => a+cfEnergy xs

/-!

**Lemma 4.1 · An energy comparison.** For a list of squared singular values bounded by M, their sum is at most the length of the list times M.

**Proof.** The empty sum vanishes. Remove the first value, apply the estimate to the remaining list and pay at most M for the removed value. The arithmetic below uses integer energy units.
-/

theorem cfEnergyBound (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≤ M) :
    cfEnergy xs ≤ xs.length*M := by
  induction xs with
  | nil => simp [cfEnergy]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (by
      intro y hy
      exact h y (by simp [hy]))
    simp only [cfEnergy,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-!
## A probe interpretation

Let g have mean zero and identity covariance in the input space. The expectation of ‖Bg‖² is ‖B‖F². Indeed expand each squared row dot product. Products of distinct coordinates have mean zero, while each squared coordinate has mean one. The same argument works without centering if the second moment matrix itself is the identity. Later we will use this distinction to separate a mean identity from a high probability statement.

**Proposition 4.2 · Four probes in the plane.** For a row (a,b) and all four possible pairs of signs, the sum of the four squared dot products equals four times the squared row length.

**Proof.** The products of opposite signs cancel the mixed terms from equal signs. The two square terms occur four times each. Applying the identity to every row and summing proves the matrix version in input dimension two.
-/

theorem cfPlaneProbe (a b : Int) :
    (a+b)^2+(a-b)^2+(-a+b)^2+(-a-b)^2 =
      4*(a^2+b^2) := by
  grind

/-!

**Exercise 4.3 · Ranking two errors.** Compare the diagonal errors (3,0,0) and (2,2,2) in both norms. Which is preferred under mean squared probe loss? Which is preferred under the worst unit input?

**Solution.** Their squared Frobenius errors are nine and twelve, so the first wins the probe test. Their squared spectral errors are nine and four, so the second wins the worst input test. No change of basis can remove this disagreement.
-/

theorem cfPreference :
    cfEnergy [9,0,0] < cfEnergy [4,4,4] ∧
    max 9 (max 0 0) > max 4 (max 4 4) := by
  decide

/-!
The difference in ranking survives a consistent change of orthonormal coordinates. The directions at which the worst errors occur may change. The worst squared length itself stays fixed because an orthogonal change takes the unit sphere onto itself. A surjectivity hypothesis is essential in this argument. An isometric injection into a larger space might miss the maximizing direction altogether. The Energy module distinguishes preservation of length from coverage of the unit sphere.

## The quadratic form of a distortion

For a linear sketch S, the squared norm change at a vector u is uᵀ(SᵀS−I)u. On the subspace represented by an orthonormal matrix Q it suffices to analyze H = QᵀSᵀSQ−I. This is a symmetric matrix. The maximum absolute quadratic form on the unit sphere equals its largest absolute eigenvalue by orthogonal diagonalization. Thus a small spectral norm of H is exactly the uniform relative squared norm guarantee on the subspace. The Frobenius norm supplies a sufficient bound and may be larger.

**Exercise 4.4 · Stable rank near one.** Consider one squared singular value 10000 and k further squared singular values equal to one. For which k is the stable rank at most 1.01? What is the largest possible exact rank in this family under that constraint?

**Solution.** The ratio is (10000+k)/10000. Clearing denominators gives k at most one hundred. The family can therefore have rank 101 under the given bound. Making the leading singular value larger permits still longer positive tails.
-/

theorem cfTailCount (k : Nat) :
    100*(10000+k) ≤ 101*10000 ↔ k+1 ≤ 101 := by
  omega

/-!
# 5. A guarantee with the quantifiers in order

Put a distribution on m by n matrices S. We want to choose it independently of a particular r-dimensional subspace W of the real coordinate space of dimension n. We call it an oblivious subspace embedding distribution with parameters ε and δ for dimension r if for each fixed such W, with probability at least 1−δ over S,

(1−ε)‖u‖² ≤ ‖Su‖² ≤ (1+ε)‖u‖²

holds simultaneously for every u in W. Throughout this part the distortion refers to squared norms, with 0 < ε < 1 and 0 < δ < 1. We also call a successful fixed matrix an embedding of W. If the guarantee holds for dimension r it holds with the same probability for a fixed lower-dimensional space by extending a basis. The empty subspace needs no probabilistic estimate.

## A null vector chosen too late

If m is less than r, rank and nullity give a nonzero vector of W killed by S. It violates the lower inequality. Thus m at least r is a deterministic requirement. If m is less than n, every realization has some nonzero null vector, whether or not it succeeds on the initially specified W. In particular an algorithm cannot inspect the sketch, choose an arbitrary new direction in the original space, and invoke the fixed-space guarantee for that direction.

The distinction is visible with a matrix chosen from a finite family. On n coordinates erase one uniformly chosen coordinate and keep all the others. For a fixed coordinate axis, squared lengths are unchanged with probability 1−1/n. After learning the erased coordinate we can name a coordinate axis that fails with certainty. The family illustrates a quantifier issue even though we have only proved a bound for the coordinate axes.
-/

def cfKeeps (erased target : Nat) :=
  if target = erased then 0 else 1

/-!

**Proposition 5.1 · One exception per axis.** On three coordinates each fixed axis is kept in exactly two of the three erasures. The axis indexed by the erased coordinate is never kept.

**Proof.** The erasure agrees with a given index in just one case. Substituting the erased index itself always triggers the zero case. Restricting the candidate index to the three allowed values is essential to the first assertion.
-/

theorem cfAdaptive (i : Nat) (h : i < 3) :
    cfKeeps 0 i + cfKeeps 1 i + cfKeeps 2 i = 2 ∧
    cfKeeps i i = 0 := by
  have u : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases u with rfl | rfl | rfl <;> decide

/-!
## What can depend on the sketch?

Once S succeeds on W, the guarantee includes a vector of W selected after seeing S. An important example is a residual produced by minimizing a sketched objective. It is random, yet it belongs to a fixed space when the data and the response were fixed before sketching. This is a reason to pay for a simultaneous estimate.

Let Q be an orthonormal basis matrix for W and let T = SQ. From Chapter 4 the embedding condition is equivalent to all eigenvalues of TᵀT belonging to the interval from 1−ε through 1+ε. Taking square roots gives singular values of T in the corresponding square root interval. Consequently the condition number of T is at most the square root of (1+ε)/(1−ε). None of these bounds require the columns of the original data matrix to have comparable lengths.

**Exercise 5.2 · Translate a design requirement.** What is the largest allowed squared distortion if the displayed condition number estimate is required to be at most two? Check a rational distortion p/q with q positive and p below q.

**Solution.** Square the requirement and clear the positive denominator. This gives q+p ≤ 4(q−p), or 5p ≤ 3q. Thus the cutoff is three fifths. The estimate is attained on a plane by stretching the two axes to the extreme allowed lengths.
-/

theorem cfCondition (p q : Nat) (h : p < q) :
    q+p ≤ 4*(q-p) ↔ 5*p ≤ 3*q := by
  omega

/-!
There is a rational test case at the cutoff. Take columns (6,2)/5 and (−1,3)/5. Their dot product vanishes. The squared length of the image of (x,y), multiplied by 25, is 40x²+10y². On the unit circle the extrema are 40 and 10 in these units, so the unscaled squared lengths range from two fifths to eight fifths. The ratio of the endpoint lengths is exactly two. The companion proof of sharpness checks the whole plane as well as the two witnesses.

## From lengths to angles

For a symmetric distortion matrix H of spectral norm at most ε, Cauchy–Schwarz gives an absolute bilinear bound of ε times the product of the two input lengths. This controls the change of inner products on W. A direct route with no eigenvectors uses polarization. For unit vectors u,v subtract the squared errors at u+v and u−v. The result is four times the inner product error. The sum of the two squared lengths is four. Apply the two squared norm bounds, divide by four and then restore the lengths. Zero inputs are immediate.

**Lemma 5.3 · The polarization budget.** Suppose signed errors a and b of two squared norms are bounded in absolute value by p and q respectively. If p+q = 4e and a−b = 4h then h lies between −e and e.

**Proof.** Subtracting the lower bound on b from the upper bound on a gives the upper estimate. Reversing the two choices gives the lower estimate. The variables can express scaled inner products in common units.
-/

theorem cfPolar (a b p q e h : Int)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q)
    (sum : p+q = 4*e) (diff : a-b = 4*h) :
    -e ≤ h ∧ h ≤ e := by
  omega

/-!

**Exercise 5.4 · A test set too small.** Send both coordinate unit vectors of a plane to the scalar one. Verify that the lengths of those two vectors are preserved. Which vector detects a rank failure? Explain the role of a mixed term.

**Solution.** Each unit vector maps to a scalar of norm one. Their difference maps to zero despite having squared length two. The inner product changed from zero to one. Checking diagonal entries of a Gram matrix cannot control its off-diagonal entries.
-/

theorem cfAxesOnly :
    (1+0 : Int)^2 = 1 ∧ (0+1 : Int)^2 = 1 ∧
    (1+(-1) : Int)^2 = 0 ∧ (1 : Int)^2+(-1)^2 = 2 := by
  decide

/-!
# 6. Embed the residual family

Choose A and b before drawing S. Solve the smaller problem of minimizing Fₛ(x) = ‖SAx−Sb‖² and denote any minimizer by x̂. To determine whether this is safe, first ask which vectors S will be applied to. They lie in the affine set of residuals Ax−b. A fixed linear space containing this set is the column space of the matrix formed by adjoining b to A. Its dimension is at most r+1.

**Figure 6 · One subspace for all residuals.** Embedding the augmented column space controls the norm of every residual that the optimization can select.

## A two-sided comparison

Assume S succeeds on this augmented space and choose an original minimizer x⋆. Compare three quantities in order. The lower embedding inequality bounds (1−ε)F(x̂) by Fₛ(x̂). Optimality bounds this by Fₛ(x⋆). The upper embedding inequality bounds the latter by (1+ε)F(x⋆). Together they prove

F(x̂) ≤ ((1+ε)/(1−ε)) F(x⋆).

We used the embedding event twice without paying two failure probabilities, because both residuals belong to the same fixed space. When the optimum is zero, the comparison forces the returned loss to vanish. If S is injective on the column space, it also preserves the null space of A after left multiplication. A consistent system then has exactly the same solution set after sketching.

It is often the square root of the loss that a specification names as the residual tolerance. A request for residual norm at most 1+ρ times optimum means a squared loss factor of (1+ρ)². Confusing the two specifications can change a sketch dimension proportional to the reciprocal squared distortion by a constant factor.
-/

def cfBand (p q f g : Nat) :=
  (q-p)*f ≤ q*g ∧ q*g ≤ (q+p)*f

/-!

**Theorem 6.1 · Exact solve transfer.** Suppose the original and compressed losses at two candidates satisfy their bands with distortion p/q, and the second compressed loss is at most the first. Then the second original loss times q−p is bounded by the first times q+p.

**Proof.** Use the lower band at the second point, monotonicity of scaling by q and the upper band at the first. Division by q−p requires q greater than p. The cleared inequality itself requires only the bands.
-/

theorem cfTransfer (p q f g u v : Nat)
    (h : cfBand p q f g) (j : cfBand p q u v)
    (better : v ≤ g) : (q-p)*u ≤ (q+p)*f :=
  Nat.le_trans j.1 (Nat.le_trans (Nat.mul_le_mul_left q better) h.2)

/-!

**Exercise 6.2 · Buy a ten percent residual guarantee.** Find the largest embedding distortion that suffices in this comparison to bound the residual norm ratio by 11/10. Interpret the answer for a consistent system.

**Solution.** Comparing the squared factor with 121/100 gives 100(q+p) ≤ 121(q−p). The cutoff is 21/221. At zero optimum a ratio is undefined, but the undivided inequality still requires exact recovery of the prediction for any distortion less than one.
-/

theorem cfTenPercent (p q : Nat) (h : p < q) :
    100*(q+p) ≤ 121*(q-p) ↔ 221*p ≤ 21*q := by
  omega

/-!
## A trap in a one-column problem

Can we omit the response from the embedded space? Let A be the first coordinate vector in the plane and b the second. Take S to be the row (1,M). Then S preserves every vector in the column space. The compressed fit minimizes (x−M)² and the unique solution M gives original loss 1+M². The optimal original loss is one. A perfectly conditioned sketched design therefore does not by itself certify a good fit. Independent control of the interaction with the response is necessary in an alternative analysis.

**Example 6.3 · Arbitrarily large original loss.** On integer inputs the sketch in this example fixes the first axis and annihilates the residual at x equal to M. For any nonnegative integer budget K, setting M equal to K+1 gives original loss greater than K.

**Proof.** The residual vector is (x,−1). Its image vanishes at x equal to M, but the squared length there is M²+1. Since M is a positive integer its square is at least M.
-/

theorem cfBadResponse (x : Int) (K : Nat) :
    x+(K : Int)*0 = x ∧
    ((K : Int)+1) + ((K : Int)+1)*(-1) = 0 ∧
    K < (K+1)^2+1 := by
  refine ⟨by grind,by grind,?_⟩
  rw [Nat.pow_two,Nat.mul_add,Nat.mul_one]
  omega

/-!
## A solve with a tolerance

Suppose the smaller problem is stopped with a certificate Fₛ(x̂) ≤ (1+τ) min Fₛ + η, where τ and η are nonnegative. Evaluating the compressed objective at x⋆ upper bounds that minimum. The same comparison gives

(1−ε)F(x̂) ≤ (1+τ)(1+ε)F(x⋆) + η.

An iterative solver can supply this sort of certificate by combining a residual evaluation with a lower bound on the compressed optimum. A small change between consecutive iterates alone would be insufficient. In a near-consistent system even a small fixed additive tolerance can dominate the target loss.

**Exercise 6.4 · Allocate an additive tolerance.** Take ε equal to one fifth and τ equal to zero. The optimum original loss is fifty. Find the largest integer η allowed by the displayed upper estimate if it must imply an original loss of at most eighty without any rounding.

**Solution.** Four fifths of eighty is sixty-four. Six fifths of fifty is sixty. Their difference leaves four units. Increasing η to five would give a real upper bound larger than eighty, so this argument would no longer certify the requested tolerance.
-/

theorem cfTolerance (eta : Nat) :
    6*50+5*eta ≤ 4*80 ↔ eta ≤ 4 := by
  omega

/-!
# 7. The angle that improves the loss bound

A subtle weakness of Chapter 6 is that the two extreme distortion estimates were used as if they could be attained independently. The optimality equations tie the two residuals together. Keeping this constraint changes the small-distortion loss from first order to second order in ε.

## Project after sketching

Use e = b−Ax⋆ with e perpendicular to the columns of A, and set u = A(x̂−x⋆). Let B be the augmented space. The compressed normal equation says S(u−e) is perpendicular to the entire compressed column space. Since Su belongs to that space,

⟨Su,S(u−e)⟩ = 0.

In the original space the same inner product is ‖u‖². By Chapter 5 the absolute change is at most ε‖u‖‖u−e‖ on the embedding event. If u vanishes there is no excess loss. Otherwise divide by ‖u‖ and square to obtain

‖u‖² ≤ ε²(‖u‖²+‖e‖²).

Moving the first term on the right gives an excess prediction error bound ε²‖e‖² divided by 1−ε². Adding the optimal loss yields the sharper total loss factor 1/(1−ε²). This proof does not invert a Gram matrix. It remains valid for rank-deficient A, even though the minimizers can now differ in their null space components.

**Theorem 7.1 · A second-order budget.** Write U for prediction error squared and E for optimal loss. Given q²U ≤ p²(U+E) with p ≤ q, the total loss U+E times q²−p² is at most q²E.

**Proof.** Add q²E to the starting inequality and collect the total loss on each side. Subtract p² times that total. To interpret this as a ratio require p strictly below q.
-/

theorem cfAngle (p q U E : Nat) (le : p ≤ q)
    (h : q^2*U ≤ p^2*(U+E)) :
    (q^2-p^2)*(U+E) ≤ q^2*E := by
  have t := Nat.pow_le_pow_left le 2
  have s := Nat.mul_le_mul_right (U+E) t
  rw [Nat.sub_mul]
  rw [Nat.mul_add (q^2)] at s ⊢
  omega

/-!

**Exercise 7.2 · Compare sketch sizes.** For a squared loss factor of 101/100, find the largest distortion allowed by the sharper result and by the comparison in Chapter 6. Compare dimensions for a sketch whose row bound is proportional to the inverse squared distortion.

**Solution.** The new condition is 101ε² ≤ 1. The old one is 201ε ≤ 1. Ignoring the same proportionality factor and integer rounding, the two dimension requirements are 101 and 40401. The old requirement exceeds four hundred times the new one by one unit of the proportionality factor. Both statements use exactly the same embedding event.
-/

theorem cfPrecision (p q : Nat) (le : p < q) :
    (100*q^2 ≤ 101*(q^2-p^2) ↔ 101*p^2 ≤ q^2) ∧
    (100*(q+p) ≤ 101*(q-p) ↔ 201*p ≤ q) ∧
    201^2 = 400*101+1 := by
  have a := Nat.pow_le_pow_left (Nat.le_of_lt le) 2
  omega

/-!
## Attainment in two dimensions

Let A be the first coordinate vector and b the second. Choose ε equal to 3/5. Specify a Gram matrix G = SᵀS with first row (16,12) and second row (12,34), divided by twenty-five. Its trace is two and its eigenvalues are 2/5 and 8/5. In particular it has a real square root and S can be chosen as that square root. The entire plane is embedded with the stated squared distortion. Equivalently twenty-five times G−I in parentheses has square equal to 225 times the identity. This makes the extremal distortion visible without finding the two eigenvectors.

The compressed normal equation reads 16x = 12. Its solution x̂ = 3/4 has original loss 25/16 while the optimum is one. The factor 1/(1−ε²) is exactly 25/16. No general bound obtained just from this embedding hypothesis and exact optimality can be uniformly smaller at ε equal to 3/5.

**Proposition 7.3 · An extremal metric.** The symmetric matrix with rows (−9,12) and (12,9) multiplies every squared length by 225.

**Proof.** Each column has squared length 225. The two inner products between distinct columns vanish. The resulting sum of two squares identity verifies the distortion calculation above.
-/

theorem cfMetric (x y : Int) :
    (-9*x+12*y)^2 + (12*x+9*y)^2 = 225*(x^2+y^2) := by
  grind

/-!

**Exercise 7.4 · Construct a family of equality cases.** Replace 3,4,5 by positive lengths a,b,c satisfying a²+b² = c². Guess a symmetric matrix which, divided by c², has eigenvalues 1 plus or minus a/c and produces coefficient a/b.

**Solution.** Use rows (b²,ab) and (ab,c²+a²). After subtracting c² from each diagonal entry the rows become (−a²,ab) and (ab,a²). This trace-zero symmetric matrix squares to a²c² times the identity. The normalized metric is positive definite since a is below c. The normal equation is b²x = ab and the original loss is 1+(a/b)² = c²/b². The algebraic check uses the squared-length identity for the unnormalized perturbation.
-/

theorem cfTriple (a b c x y : Int) (h : a^2+b^2 = c^2) :
    (-a^2*x+a*b*y)^2+(a*b*x+a^2*y)^2 =
    a^2*c^2*(x^2+y^2) := by
  rw [← h]
  grind

/-!
# 8. A sketch made of fair signs

Let S have m rows and n columns. Its entries are independent random signs divided by the square root of m. Given a fixed vector x in the input space, one row before scaling produces Z equal to the sum of σᵢxᵢ over the coordinates, where each σᵢ takes values one and minus one with equal probability. Then ‖Sx‖² is the average of m independent copies of Z².

**Figure 8 · A signed measurement.** Each output coordinate adds signed contributions from many input coordinates. Scaling the rows preserves the squared norm in expectation.

## How much independence?

Expanding Z² gives the diagonal sum ‖x‖² plus twice a sum over unordered pairs of distinct indices. Each product σᵢσⱼ in that sum has zero mean. Thus the expected squared length after sketching is exactly the input squared length. Pairwise independence and fair marginal signs suffice for this conclusion.

The fourth moment sees more patterns. Any index occurring an odd number of times makes the corresponding term have zero expectation under independent fair signs. Among ordered quadruples, one surviving type has all indices equal. Another type uses each of two distinct indices twice, in six possible orders. Thus

E Z⁴ = Σ xᵢ⁴ + 6 Σᵢ<ⱼ xᵢ²xⱼ² = 3‖x‖⁴ − 2 Σ xᵢ⁴.

Independence on every subset of at most four coordinates in a row suffices. Subtracting the square of E Z² gives variance of Z² at most 2‖x‖⁴. The exact variance vanishes on a single coordinate axis, which every sign sketch preserves deterministically.

**Lemma 8.1 · Four places and two labels.** For a two-coordinate vector the sum of fourth powers over all sign choices is four times the sum of the two fourth powers and six mixed products.

**Proof.** The signs of the two labels agree twice and disagree twice. Expanding the two resulting fourth powers cancels the terms containing odd exponents. The coefficient six counts the possible choices of two positions.
-/

theorem cfFourth (x y : Int) :
    2*(x+y)^4+2*(x-y)^4 = 4*(x^4+y^4+6*x^2*y^2) := by
  grind

/-!
## A hidden dependence

Draw three independent signs and set a fourth equal to their product. Every triple of the resulting four signs is independent and uniform. Indeed any three values uniquely recover the remaining sign through the condition that the product of all four is one. The fourth mixed moment, however, is now one. For input (1,1,1,1) the sum is four or minus four on two of eight outcomes and zero on the other six. Its fourth moment is sixty-four, whereas the independent formula gives forty.

**Exercise 8.2 · Check the variance failure.** Compute the second moment and the variance of the squared row output in the dependent experiment. Does the independent upper bound still hold?

**Solution.** The second moment is four. The variance of Z² is 64−16 = 48, exceeding the independent upper bound 32. Multiplying expectations by eight replaces them by sums over equally likely sign choices.
-/

theorem cfDependent :
    2*4^2 = 8*4 ∧ 2*4^4 = 8*64 ∧
    64-4^2 = 48 ∧ 2*4^2 < 48 := by
  decide

/-!
## Averaging rows

For independent rows the centered errors Yⱼ = Zⱼ²−‖x‖² are uncorrelated. Therefore the variance of their sum is the sum of the variances. Rescaling by m for the average divides this sum by m². The result is at most 2‖x‖⁴/m. Pairwise independence of the rows suffices here even when four-wise independence is needed inside each row. These two levels of the independence assumption must be checked separately for generators that reuse random bits.

**Proposition 8.3 · Averaging a variance bound.** Suppose the variance V of the sum is at most m times a common bound B, and the variance W of the average satisfies m²W = V. For positive m the inequality mW ≤ B follows.

**Proof.** Substitute for V, regroup the factor m² and cancel the positive factor m. Rational quantities in this calculation may first be scaled to the same integer units.
-/

theorem cfAverage (m V W B : Nat) (h : 0 < m)
    (s : V ≤ m*B) (g : m^2*W = V) : m*W ≤ B := by
  apply Nat.le_of_mul_le_mul_left _ h
  rw [← Nat.mul_assoc,← Nat.pow_two,g]
  exact s

/-!

**Exercise 8.4 · Reuse one row.** Let x have two unit entries. Use one sign row and copy it m times before scaling. For which m does the estimated squared norm lie within one half of its true value with positive probability?

**Solution.** The output before division is either zero in every row or has magnitude two in every row. The average of their squares is therefore zero or four. Neither lies in the interval from one through three. No positive number of copies repairs this dependence. The calculation below clears the denominator.
-/

theorem cfRepeat (m : Nat) (h : 0 < m) :
    ¬ (m ≤ 0 ∧ 0 ≤ 3*m) ∧ ¬ (m ≤ 4*m ∧ 4*m ≤ 3*m) := by
  omega

/-!
# 9. Buying confidence with repetitions

For a fixed nonzero input x, let T be the squared norm estimate from an independent sign sketch, divided by ‖x‖². Chapter 8 gives E T = 1 and E(T−1)² ≤ 2/m. Mark every outcome on which the absolute error exceeds ε. On the marked set the squared error is at least ε². Taking expectations of this comparison gives

Pr( |T−1| > ε ) ≤ 2/(mε²).

Thus a single estimate can be made reliable by choosing m at least 2/(δε²). At δ equal to one millionth this is an expensive way to proceed. We first examine what repetition can save, then ask what repetition fails to preserve.

## The finite form of a tail estimate

A finite random bit string gives a uniform finite sample space. For each outcome record an integer upper certificate of the scaled squared error. If q marks a threshold in the same units, then q times the number of certificates at or above q is bounded by the sum of all certificates. When the certificates are rounded up this is a conservative test. Rounding to the nearest integer may discard some of the cost of a bad event.
-/

def cfBad (q : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (if q ≤ a then 1 else 0) + cfBad q xs

/-!

**Lemma 9.1 · Count a costly event.** For nonnegative integer certificates in a list, the count at or above a threshold times that threshold is bounded by the total.

**Proof.** Charge a qualifying entry exactly the threshold and every other entry zero. Neither charge exceeds the entry. Induct over the list to add the charges. The inequality remains meaningful at threshold zero, though it then conveys no information about the count.
-/

theorem cfMarkov (xs : List Nat) (q : Nat) :
    cfBad q xs*q ≤ xs.sum := by
  induction xs with
  | nil => simp [cfBad]
  | cons x xs ih =>
    simp only [cfBad,List.sum_cons,Nat.add_mul]
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

/-!
## A median experiment

Take an odd number k of independent estimates of the same squared norm. Choose m at least 16/ε² so that a single estimate is bad with probability at most 1/8. If their median is bad, at least (k+1)/2 estimates are bad. For a specified subset of that size, the probability all its entries are bad is at most (1/8) raised to the subset size, by independence. There are at most 2ᵏ subsets of all sizes. The union bound gives failure probability at most

2ᵏ 8 raised to −(k+1)/2, which is 2 raised to −(k+3)/2.

In particular k of order log(1/δ) suffices. Taking a median creates a nonlinear estimator. A linear sketch can store the stacked row products, with median evaluation applied to individual queries. The median itself is generally not the squared norm of one fixed linear transformation of the input.

**Exercise 9.2 · An explicit budget.** Use ε equal to one quarter and require failure at most one in 1024. Compare the direct second moment row count with the median construction using the displayed bound. Take the smallest odd k certified by that bound.

**Solution.** One direct estimate needs 2 times 16 times 1024 rows under this test. One block of the median construction uses 256. With seventeen blocks the exponent (k+3)/2 is ten, giving 4352 rows. Fifteen blocks would yield exponent nine. These are sufficient budgets for one fixed query.
-/

theorem cfRepeatBudget :
    2*16*1024 = 32768 ∧ 17*256 = 4352 ∧
    2^17*1024 = 8^9 ∧ 2^15*1024 > 8^8 := by
  decide

/-!

**Proposition 9.3 · Median robustness.** In a sorted list of 2h+1 values, if the median is below the target interval then at least h+1 values lie below the lower endpoint. If the median is above the interval, at least h+1 lie above the upper endpoint. In either case at most h values can be good.

**Proof.** The median has h entries on each side in sorted order. When it is too small, all preceding values are also too small. When it is too large use all following values. Equal values cause no difficulty. We compare each with an endpoint of the interval, never with a strict inequality against the middle value. The companion theorem Median.robustness starts with a sorted list split into two halves of equal size and the middle element. It derives the counts before applying the arithmetic below.
-/

theorem cfMedian (h below above good : Nat)
    (count : below+above+good = 2*h+1)
    (bad : h+1 ≤ below ∨ h+1 ≤ above) : good ≤ h := by
  omega

def cfMedian3 (x y z : Int) :=
  x+y+z-min x (min y z)-max x (max y z)

def cfReading (x y : Int) := cfMedian3 (x^2) (y^2) ((x+y)^2)

/-!

**Exercise 9.4 · A failure of quadratic structure.** On a plane take the median of three readings x², y² and (x+y)². Show that this function cannot be ‖S(x,y)‖² for any fixed real linear S.

**Solution.** At the two coordinate vectors the median is one. At their sum it is one, and at their difference it is also one. The sum of the last two readings is two while twice the sum of the first two readings is four. Every squared Euclidean norm of a linear map satisfies the parallelogram identity, which demands equality. Thus the median cannot directly replace the quadratic objective of Chapter 6.
-/

theorem cfNotLinear :
    cfReading 1 1 + cfReading 1 (-1) ≠
      2*(cfReading 1 0 + cfReading 0 1) := by
  decide

/-!
# 10. A Gaussian calculation with constants

A sketch with independent standard normal entries divided by √m admits a direct calculation of both tails. The Gaussian model is useful even when its dense matrix is never stored. It provides a reference case for the cost of reducing distortion and failure probability simultaneously with one linear map.

## The moment generating function

Fix x of unit length independently of S. The unscaled dot product in each row is standard normal by the rule for linear combinations of independent Gaussian variables. Distinct rows give independent dot products. Write Y for m‖Sx‖², the sum of squares of m independent standard normal variables. If Z is one standard normal and λ is less than one half, multiplying the normal density by exp(λZ²) replaces its quadratic exponent by −(1−2λ)Z²/2. Changing variables in the integral gives

E exp(λY) = (1−2λ) raised to −m/2.

For λ positive, on the upper event Y ≥ m(1+ε) the exponential is at least exp(λm(1+ε)). Divide the expectation by this lower bound. Minimizing the logarithm of the result gives λ = ε/(2(1+ε)). For the lower event Y ≤ m(1−ε) take λ negative. The exponential is then larger on smaller arguments and the minimizing value is −ε/(2(1−ε)). These choices are admissible for 0 < ε < 1.

**Lemma 10.1 · Two tilted precisions.** With ε = p/q, the upper tilt satisfies (1−2λ)(q+p) = q and the lower tilt satisfies (1−2λ)(q−p) = q. Both tilted precisions are positive.

**Proof.** For the upper tilt write 2λ as p/(q+p) and cancel p after clearing denominators. For the lower tilt write it as −p/(q−p). The hypothesis q greater than p guarantees positivity in both cases. The integer calculation checks the numerators and denominators explicitly.
-/

theorem cfTilts (p q : Int) (h : 0 < p) (k : p < q) :
    (q+p)-p = q ∧ (q-p)-(-p) = q ∧
    0 < q+p ∧ 0 < q-p ∧ 0 < q := by
  omega

/-!
## Simplify using integrals

Use natural logarithms. Substitution into the upper tail bound gives exp of −m/2 times the positive quantity ε−log(1+ε). For the lower tail that positive quantity is −ε−log(1−ε). These differences can lose significant digits in numerical work for small ε. Instead write each as the integral from zero to ε of t/(1+t) and t/(1−t), respectively. On this interval the first integrand is at least t/2 and the second at least t. The integrals are at least ε²/4 and ε²/2. Consequently

Pr( |‖Sx‖²−1| ≥ ε ) ≤ 2 exp(−mε²/8).

Scaling x handles all fixed nonzero inputs. For a zero vector every linear map preserves its squared norm exactly, and we do not divide by that norm. Observe that the lower-tail estimate is actually stronger. We used the weaker exponent to keep a single expression when applying a union bound.

**Proposition 10.2 · A common integrand estimate.** For 0 ≤ t < 1 both integrands dominate t/2. In integer coordinates t = a/b this follows from a(b+a) ≤ 2ab and a(b−a) ≤ 2ab.

**Proof.** The denominators b+a and b−a are positive and at most twice b. Multiply each comparison by nonnegative a. This step supplies the pointwise inequalities used in integration.
-/

theorem cfIntegrands (a b : Int) (ha : 0 ≤ a) (h : a < b) :
    a*(b+a) ≤ a*(2*b) ∧ a*(b-a) ≤ a*(2*b) := by
  exact ⟨Int.mul_le_mul_of_nonneg_left (by omega) ha,
         Int.mul_le_mul_of_nonneg_left (by omega) ha⟩

/-!

**Exercise 10.3 · A confidence in bits.** Use the common exponent to guarantee failure at most 2 raised to −20 for one vector, with ε = 1/4. Give a sufficient integer row count using log 2 less than 7/10.

**Solution.** It suffices that m/128 reach 21 log 2. Replacing the logarithm by 7/10 yields m at least 1881.6, hence take 1882. For the logarithm bound, the first four terms of the exponential series at 7/10 already sum to more than two. The integer test multiplies those four terms by 6000.
-/

theorem cfGaussianBudget :
    6000+4200+1470+343 > 2*6000 ∧
    10*1881 < 128*21*7 ∧ 128*21*7 ≤ 10*1882 := by
  decide

/-!
## An exponent check without logarithms

A second certificate avoids taking a logarithm. The tangent bound exp(x) ≥ 1+x gives exp(7/400) ≥ 407/400. Raise to the fortieth power. The integer inequality 407 to the fortieth power > 2 times 400 to the fortieth power shows that exp(7/10) exceeds two. Use twenty-one copies of this comparison, the inequality 1882/128 ≥ 21 times 7/10, and the identity exp(z) exp(−z) = 1. The leading factor two in the tail estimate consumes one of the twenty-one bits.

This proof is a useful way to audit a reported row budget. The Tilt module starts from the stated tail bound. It tracks the four properties of the exponential used in the calculation, namely its value at zero, the addition law, positivity and the tangent inequality. The derivation below proves the one-direction estimate for Gaussian rows. The arithmetic certificate alone does not establish the estimate for a different sketch distribution.

## A variance check on the exponent

The squared standard normal has expectation one and variance two, from the second and fourth moments one and three. These moments follow by integration by parts in the same Gaussian density. Hence the typical deviation of Y/m is on the scale √(2/m). The exponential bound becomes informative at the same scale when the failure probability is a fixed small constant. This comparison does not prove a lower bound on the number of rows required by other distributions.

**Exercise 10.4 · Spend a factor of four.** If ε is halved, find a row multiplier that keeps the exponent unchanged. Does the same multiplier work for the direct variance bound of Chapter 9?

**Solution.** Multiply m by four to keep mε² fixed. Both displayed bounds depend on this product alone. Their costs for tighter confidence differ, since one tail is exponential and the other reciprocal.
-/

theorem cfScaling (m p q : Nat) :
    (4*m)*p^2*q^2 = m*(2*p)^2*q^2 := by
  grind

/-!
## The one-row integral

Let Z have the standard normal law on the real line, with mean zero and variance one. Its density is exp(−x²/2) divided by √(2π), where π is the circle constant. For a real tilt t, the moment generating function of Z² is the expectation of exp(tZ²), provided the integrand is integrable.

**Proposition 10.5 · Tilt one normal square.** For every real t < 1/2, exp(tZ²) is integrable and its expectation is 1/√(1−2t).

**Proof.** Set b=1/2−t, which is positive. The density times exp(tx²) is exp(−bx²)/√(2π), since adding the two exponents gives −bx². The Gaussian integral is finite and equals √(π/b) for b>0. Changing variables from x to √b x gives the factor 1/√b in that integral. Multiplication by 1/√(2π) now gives 1/√(2b), with both radicands positive. This proves integrability and the formula for every negative as well as every admissible positive tilt. □
-/

theorem cfSquareGaussian (t : ℝ) (ht : t < 1/2) :
    Integrable (fun x : ℝ => Real.exp (t*x^2)) (gaussianReal 0 1) ∧
    mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t =
      (Real.sqrt (1-2*t))⁻¹ := by
  have hb : 0 < (1/2:ℝ)-t := sub_pos.mpr ht
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have shape (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (t*x^2) =
      (Real.sqrt (2*Real.pi))⁻¹ *
        Real.exp (-((1/2:ℝ)-t)*x^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff_integrable_smul₀'
        (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun x => gaussianPDF_lt_top)]
    simp_rw [show ∀ x : ℝ, (gaussianPDF 0 1 x).toReal =
      gaussianPDFReal 0 1 x from fun x => ENNReal.toReal_ofReal
        (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul, shape]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [mgf, integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, shape, integral_const_mul,
      integral_gaussian]
    rw [← div_eq_inv_mul, ← Real.sqrt_div (by positivity),
      ← Real.sqrt_inv]
    congr 1
    field_simp [hb.ne', Real.pi_pos.ne']

/-!
## From one row to independent rows

**Proposition 10.6 · Multiply the tilted moments.** Let Z₁,…,Zₘ be independent measurable standard normal random variables on a common probability space, and let Y be the sum of their squares. For t < 1/2, exp(tY) is integrable and its expectation is (1/√(1−2t)) raised to the m-th power. An empty sum has Y=0 and gives expectation one.

**Proof.** Squaring each variable separately preserves independence. The exponential of t times the sum is the product of the m exponentials. The expectation of that product is the product of the expectations, by independence and the integrability of the individual factors established in Proposition 10.5. Equality in law transfers each factor's integrability and expectation from the standard normal density to the variable Zᵢ. All m factors are therefore the same number. For an empty product the integrand is the constant one. □
-/

theorem cfIndependentSquares {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Nat} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i))
    (independent : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (t : ℝ) (ht : t < 1/2) :
    let Y := ∑ i, (fun ω => (Z i ω)^2)
    Integrable (fun ω => Real.exp (t*Y ω)) μ ∧
      mgf Y μ t = ((Real.sqrt (1-2*t))⁻¹)^m := by
  let X := fun i : Fin m => fun ω => (Z i ω)^2
  have hX : iIndepFun X μ :=
    independent.comp _ (fun _ => measurable_id.pow_const 2)
  have hmeas (i : Fin m) : Measurable (X i) :=
    (meas i).pow_const 2
  have hrow := cfSquareGaussian t ht
  have : IsProbabilityMeasure μ := independent.isProbabilityMeasure
  constructor
  · exact hX.integrable_exp_mul_sum hmeas
      (fun i _ => (law i).integrable_comp hrow.1)
  · change mgf (∑ i, X i) μ t = _
    rw [hX.mgf_sum hmeas]
    have h (i : Fin m) :
        mgf (X i) μ t = (Real.sqrt (1-2*t))⁻¹ := by
      calc
        mgf (X i) μ t =
            mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t :=
          (law i).integral_comp hrow.1.aestronglyMeasurable
        _ = _ := hrow.2
    simp [h]

/-!
## Keep the exact logarithmic terms

**Lemma 10.7 · Lower bounds for the two rates.** If 0 ≤ ε < 1, then ε−log(1+ε) ≥ ε²/4 and −ε−log(1−ε) ≥ ε²/2.

**Proof.** On the interval from zero to ε the denominators 1+x and 1−x are positive. The derivative of x−log(1+x) is 1−1/(1+x)=x/(1+x). The derivative of −x−log(1−x) is −1+1/(1−x)=x/(1−x). Both antiderivatives vanish at zero. Since 1+x ≤ 2, the first derivative is at least x/2. Since 1−x ≤ 1, the second is at least x. The fundamental theorem of calculus and the integrals of x/2 and x give the two inequalities. This argument also gives equality at ε=0. □
-/

theorem cfGaussianRates (e : ℝ) (he : 0 ≤ e) (hlt : e < 1) :
    e^2/4 ≤ e-Real.log (1+e) ∧
    e^2/2 ≤ -e-Real.log (1-e) := by
  have up (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x := by
    rw [Set.uIcc_of_le he] at hx
    linarith [hx.1]
  have down (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x := by
    rw [Set.uIcc_of_le he] at hx
    linarith [hx.2]
  have iup : IntervalIntegrable (fun x => x/(1+x)) volume 0 e :=
    (continuous_id.continuousOn.div
      (continuous_const.add continuous_id).continuousOn
      (fun x h => (up x h).ne')).intervalIntegrable
  have idown :
      IntervalIntegrable (fun x => x/(1-x)) volume 0 e :=
    (continuous_id.continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
      (fun x h => (down x h).ne')).intervalIntegrable
  have eu : (∫ x in 0..e, x/(1+x)) = e-Real.log (1+e) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => x-Real.log (1+x)) (f' := fun x => x/(1+x))
      (fun x hx => by
        have d := ((hasDerivAt_id x).const_add 1).log (up x hx).ne'
        convert (hasDerivAt_id x).sub d using 1
        · rfl
        · simp only [id_eq]
          field_simp [(up x hx).ne']
          ring) iup
    simpa using h
  have ed : (∫ x in 0..e, x/(1-x)) = -e-Real.log (1-e) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -x-Real.log (1-x)) (f' := fun x => x/(1-x))
      (fun x hx => by
        have d := ((hasDerivAt_id x).const_sub 1).log (down x hx).ne'
        convert (hasDerivAt_id x).neg.sub d using 1
        · rfl
        · simp only [id_eq]
          field_simp [(down x hx).ne']
          ring) idown
    simpa using h
  constructor
  · rw [← eu]
    have small := intervalIntegral.integral_mono_on he
      ((continuous_id.div_const 2).intervalIntegrable 0 e) iup
      (fun x hx => by
        have hx' : x < 1 := hx.2.trans_lt hlt
        have hp : 0 < 1+x := by linarith [hx.1]
        apply (le_div_iff₀ hp).2
        simp only [id_eq]
        nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith)])
    simp only [id_eq, intervalIntegral.integral_div,
      integral_id] at small
    linarith
  · rw [← ed]
    have small := intervalIntegral.integral_mono_on he
      (continuous_id.intervalIntegrable 0 e) idown
      (fun x hx => by
        have hp : 0 < 1-x := by linarith [hx.2]
        apply (le_div_iff₀ hp).2
        simp only [id_eq]
        nlinarith [sq_nonneg x])
    simp only [id_eq, integral_id] at small
    linarith

/-!
## Convert the moment to a probability

**Theorem 10.8 · Two tails for normalized Gaussian energy.** With the independent normals and Y from Proposition 10.6, assume m>0 and 0<ε<1. The probability of |Y/m−1| ≥ ε is at most 2 exp(−mε²/8).

**Proof.** Set u=ε/(2(1+ε)) and l=−ε/(2(1−ε)). The denominators are positive, u>0 and l<0. The identities 1−2u=1/(1+ε) and 1−2l=1/(1−ε) show that both tilts are below 1/2. Markov's inequality applied to exp(uY) bounds the event Y ≥ m(1+ε) by exp(−um(1+ε)) times its moment. Proposition 10.6 turns this product into exp of −m(ε−log(1+ε))/2. For exp(lY) the exponential is decreasing in Y. On Y ≤ m(1−ε) it is at least exp(lm(1−ε)), so the lower event is bounded by exp of −m(−ε−log(1−ε))/2. Lemma 10.7 bounds the upper event by exp(−mε²/8) and the lower event by exp(−mε²/4), which is at most the upper bound. Positive m makes |Y/m−1| ≥ ε exactly the union of those two events. The union bound gives the factor two. □
-/

theorem cfGaussianTail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Nat} (hm : 0 < m)
    (Z : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (Z i))
    (independent : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    let Y := ∑ i, (fun ω => (Z i ω)^2)
    μ.real {ω | e ≤ |Y ω / (m:ℝ)-1|} ≤
      2*Real.exp (-(m:ℝ)*e^2/8) := by
  let Y : Ω → ℝ := ∑ i, (fun ω => (Z i ω)^2)
  let u : ℝ := e / (2*(1+e))
  let l : ℝ := -e / (2*(1-e))
  have hp : 0 < 1+e := by linarith
  have hn : 0 < 1-e := by linarith
  have mass : 0 < (m:ℝ) := by exact_mod_cast hm
  have : IsProbabilityMeasure μ := independent.isProbabilityMeasure
  have up : 1-2*u = (1+e)⁻¹ := by
    dsimp [u]
    field_simp [hp.ne']
    ring
  have lo : 1-2*l = (1-e)⁻¹ := by
    dsimp [l]
    field_simp [hn.ne']
    ring
  have ut : u < 1/2 := by
    have pos : 0 < (1+e)⁻¹ := inv_pos.mpr hp
    linarith
  have lt : l < 1/2 := by
    have pos : 0 < (1-e)⁻¹ := inv_pos.mpr hn
    linarith
  have zu : 0 ≤ u := by
    exact div_nonneg he.le (by positivity)
  have zl : l ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hu := cfIndependentSquares Z meas independent law u ut
  have hl := cfIndependentSquares Z meas independent law l lt
  have rate := cfGaussianRates e he.le hlt
  have gu : cgf Y μ u = (m:ℝ)/2 * Real.log (1+e) := by
    rw [cgf, hu.2, up, Real.log_pow, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_inv]
    ring
  have gl : cgf Y μ l = (m:ℝ)/2 * Real.log (1-e) := by
    rw [cgf, hl.2, lo, Real.log_pow, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_inv]
    ring
  have ux : -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2 := by
    dsimp [u]
    field_simp [hp.ne']
  have lx : -l*((m:ℝ)*(1-e)) = (m:ℝ)*e/2 := by
    dsimp [l]
    field_simp [hn.ne']
  have upper : μ.real {ω | (m:ℝ)*(1+e) ≤ Y ω} ≤
      Real.exp (-(m:ℝ)*e^2/8) := by
    have h := measure_ge_le_exp_cgf ((m:ℝ)*(1+e)) zu hu.1
    rw [gu, ux] at h
    apply h.trans (Real.exp_le_exp.mpr _)
    nlinarith [mul_le_mul_of_nonneg_left rate.1 mass.le]
  have lower : μ.real {ω | Y ω ≤ (m:ℝ)*(1-e)} ≤
      Real.exp (-(m:ℝ)*e^2/8) := by
    have h := measure_le_le_exp_cgf ((m:ℝ)*(1-e)) zl hl.1
    rw [gl, lx] at h
    apply h.trans (Real.exp_le_exp.mpr _)
    nlinarith [mul_le_mul_of_nonneg_left rate.2 mass.le,
      mul_nonneg mass.le (sq_nonneg e)]
  have event : {ω | e ≤ |Y ω/(m:ℝ)-1|} =
      {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪
      {ω | Y ω ≤ (m:ℝ)*(1-e)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg,
      le_max_iff]
    constructor
    · rintro (h | h)
      · left
        rw [mul_comm]
        exact (le_div_iff₀ mass).1 (by linarith)
      · right
        rw [mul_comm]
        exact (div_le_iff₀ mass).1 (by linarith)
    · rintro (h | h)
      · left
        rw [mul_comm] at h
        linarith [(le_div_iff₀ mass).2 h]
      · right
        rw [mul_comm] at h
        linarith [(div_le_iff₀ mass).2 h]
  change μ.real {ω | e ≤ |Y ω/(m:ℝ)-1|} ≤ _
  rw [event]
  exact (measureReal_union_le _ _).trans
    (by simpa [two_mul] using add_le_add upper lower)

/-!
## Apply the tail bound to a fixed direction

**Corollary 10.9 · A fixed unit vector through a Gaussian sketch.** Let the m unscaled rows be independent measurable standard Gaussian vectors in d-dimensional Euclidean space. Let x be a fixed unit vector and form S by dividing every row by √m, where m>0. If 0<ε<1, the probability of |‖Sx‖²−1| ≥ ε is at most 2 exp(−mε²/8).

**Proof.** Projection onto x is the continuous linear functional v ↦ ⟨x,v⟩. It sends a standard Gaussian row to a real Gaussian whose mean is zero and whose variance equals the square of the functional's norm. That norm is ‖x‖=1, so each projected row is a standard normal. Applying the same measurable functional separately to each row preserves their independence. The sum of the squared projected rows divided by m is exactly ‖Sx‖², because each row was scaled by 1/√m. Apply Theorem 10.8 to that normalized sum. The vector x is a parameter chosen before the rows are drawn. □
-/

theorem cfGaussianProjection {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | e ≤
      |(∑ i, (innerSL ℝ x (row i ω))^2) / (m:ℝ)-1|} ≤
      2*Real.exp (-(m:ℝ)*e^2/8) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    innerSL ℝ x
  have projected : (stdGaussian _).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    dsimp [L]
    rw [innerSL_apply_norm, hx]
    norm_num
  have result := cfGaussianTail hm
    (fun i => L ∘ row i)
    (fun i => L.continuous.measurable.comp (meas i))
    (independent.comp _ (fun _ => L.continuous.measurable))
    (fun i => HasLaw.comp ⟨L.continuous.aemeasurable, projected⟩
      (law i)) e he hlt
  simpa [L, Finset.sum_apply] using result

/-!
# 11. How many lengths must survive?

A data set contains N fixed vectors in a high-dimensional space. We would like all pairwise distances after sketching to remain close to their original values. Dependence between these distances might seem to demand a joint distribution calculation. A sufficiently sharp estimate for one predetermined direction already gives a useful result.

## Count the directions before the draw

Normalize each nonzero pair difference before drawing the sketch. Repeated locations impose no condition, and reversing a pair preserves the squared norms. There are at most N(N−1)/2 test vectors. Theorem 11.9 combines the individual Gaussian bounds of Chapter 10 into a failure probability at most

N(N−1) exp(−mε²/8).

For N at least two, Corollary 11.10 gives the sufficient row budget m ≥ 8ε⁻² log(N(N−1)/δ). This is the Johnson–Lindenstrauss guarantee in squared-distance form. Even when N is exponential in a parameter k, the row budget for fixed ε and δ grows only linearly in k. The conclusion is meaningful as a dimension reduction when m is smaller than n. If N is zero or one there are no pairs to test. If the data contain many collinear differences, the count can be made much smaller by identifying proportional vectors.

Proposition 11.5 proves the finite union bound used here. All tests use the same draw, so their failure events belong to one probability space. Corollary 11.6 explains how a count of tests turns a per-direction tail estimate into a bound for the full list.
-/

def cfPairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => cfPairs k ++ (List.range k).map (fun i => (i, k))

/-!

**Proposition 11.1 · Count unordered pairs.** Index N locations from zero through N−1, keeping separate indices even for coincident locations. The list obtained by comparing each new location with each earlier one contains exactly the pairs (i,j) with i < j < N, without repetitions. If L is its length, then 2L+N=N². Thus the test budget before discarding zero or repeated directions is N(N−1)/2.

**Proof.** At N=0 the list is empty and both sides of the length identity are zero. On adding the location indexed k, append precisely the pairs (i,k) with 0 ≤ i < k. Each new first index occurs once and its second index differs from all the old second indices. The old and new lists together therefore have exactly the required membership and contain no repetitions. There are k new entries. Twice the length plus the new number of locations increases by 2k+1, the difference between (k+1)² and k². This establishes the claim by induction. □
-/

theorem cfPairsFormula (n : Nat) :
    2*(cfPairs n).length+n = n^2 ∧
    (∀ i j, (i,j) ∈ cfPairs n ↔ i < j ∧ j < n) ∧
    (cfPairs n).Nodup := by
  induction n with
  | zero => simp [cfPairs]
  | succ n ih =>
    obtain ⟨count, members, distinct⟩ := ih
    rw [cfPairs]
    have newMember (i j : Nat) :
        (i,j) ∈ (List.range n).map (fun v => (v,n)) ↔
        i < n ∧ j = n := by
      simp [List.mem_map, List.mem_range, and_left_comm, eq_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_range]
      have step : (n+1)^2 = n^2+2*n+1 := by grind
      rw [step]
      omega
    · intro i j
      rw [List.mem_append, members, newMember]
      omega
    · apply List.nodup_append.mpr
      refine ⟨distinct, ?_, ?_⟩
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ (List.nodup_range (n := n))
        intro a b hab h
        exact hab (congrArg Prod.fst h)
      · intro p hp q hq eq
        subst q
        obtain ⟨i,j⟩ := p
        have oldBound := ((members i j).mp hp).2
        have newIndex := ((newMember i j).mp hq).2
        omega

/-!

**Exercise 11.2 · The vertices of a simplex.** Take one hundred and one locations, ε equal to one half and δ equal to 1/100. Bound the Gaussian row count by a multiple of log 2 using a nearby power of two. Would the result compress a simplex in one hundred dimensions?

**Solution.** The logarithm argument N(N−1)/δ is 1010000, at most 2 raised to twenty. The multiplier is thirty-two. Using log 2 at most 7/10, 448 rows suffice. This exceeds the original dimension one hundred. A sufficient estimate can be correct without recommending a useful computation. In this case the identity map already requires fewer rows and gives zero distortion.
-/

theorem cfSimplex :
    101*100*100 ≤ 2^20 ∧
    32*20*7 = 10*448 ∧ 100 < 448 := by
  decide

/-!
## Counting pairs of failures together

The union estimate spends a full unit of risk on each failing direction at an outcome where several fail together. Suppose we arrange the test directions in pairs before drawing the map. Within each pair let the failure events be F and G. If each event has probability at most a and their intersection has probability at least b, their union has probability at most 2a−b. Indeed the sum of the indicators of the union and intersection equals the sum of the two original indicators. Summing over k pairs now costs at most k(2a−b). A lone unpaired direction can be charged separately. No independence between different pairs enters this calculation.

The statistical difficulty is to justify a useful lower bound on a joint failure probability. For a Gaussian sketch, Bernstein, Dunton and Priest [analyze a pair of errors using a bivariate gamma distribution](https://arxiv.org/abs/2305.17123). As a seminar problem, take the origin and three points on a line, then move one point off the line. Which tests are initially identical after normalization? Which pairs would you group after the perturbation? The companion proof checks the indicator calculation given the marginal and joint estimates. The bivariate distribution is an external reading.

## A selection guarantee

Include a fixed query y and a fixed collection of candidates among the locations. Let x be an original nearest neighbor, and let z be a nearest neighbor in the sketch. When all query distances are preserved,

(1−ε)‖z−y‖² ≤ ‖Sz−Sy‖² ≤ ‖Sx−Sy‖² ≤ (1+ε)‖x−y‖².

This is the two-sided comparison of Chapter 6 in a different feasible set. The sharper angle argument in Chapter 7 used an orthogonality condition. There is no such condition for a general discrete search. For a query included before the draw, only the differences involving that query need to be tested. The full pairwise event also permits the user to choose any of the original locations as the query after sketching.

For an exact identification theorem suppose the nearest original point is unique. A sufficient margin is that the second smallest squared distance times 1−ε exceed the smallest squared distance times 1+ε. Equality of the two bounds permits a tie in the sketch and an arbitrary tie rule could return the wrong label.

**Lemma 11.3 · A margin preserves order.** Let f and g be original squared distances and u and v their sketched squared distances. Fix 0 ≤ ε < 1. Suppose u ≤ (1+ε)f, (1−ε)g ≤ v and (1+ε)f < (1−ε)g. Then u < v. For identifying a unique nearest candidate, use the smallest original squared distance for f and apply the lemma to each competing candidate as g.

**Proof.** The upper band places u at or below (1+ε)f. The strict margin places (1+ε)f below (1−ε)g. The lower band places (1−ε)g at or below v. The chain has a strict step and therefore so does its conclusion. The calculation uses only the order axioms and applies in every linearly ordered commutative ring. □
-/

theorem cfMargin {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] (e f g u v : K)
    (_he : 0 ≤ e ∧ e < 1)
    (hu : u ≤ (1+e)*f) (hv : (1-e)*g ≤ v)
    (margin : (1+e)*f < (1-e)*g) : u < v := by
  exact Std.lt_of_lt_of_le (Std.lt_of_le_of_lt hu margin) hv

/-!
## An obstruction to extending the conclusion

Consider the origin and all coordinate vectors in a space of dimension d at least three. Project orthogonally onto the hyperplane perpendicular to the all-ones vector. The squared length of a projected coordinate vector is 1−1/d. Differences between distinct coordinate vectors already belong to the hyperplane, so their squared lengths are unchanged. This deterministic map preserves the pairwise squared distances of the d+1 locations to distortion 1/d but kills their all-ones combination. It has a null direction in their linear span even as the pairwise distortion tends to zero.

**Exercise 11.4 · Clear the projection.** Let d=k+3 for a natural number k. Multiply the projector by d to obtain the matrix dI−J, where J has every entry one. Write its first two columns as lists u and v. Compute their squared lengths, the squared length of u−v and the sum of each row. By permuting indices this suffices for any one column, any two distinct columns and any row. **Hint.** Set a=d−1. The remaining k+1 coordinates of both columns equal −1. Compare their tails before squaring.

**Solution.** The two lists begin (a,−1) and (−1,a) and have the same remaining k+1 entries. Squaring either list entrywise gives sum a²+1+(k+1)=d(d−1). Subtracting gives the entries d and −d first, followed by k+1 zeroes. Hence the squared difference has sum 2d². Each row is a permutation of the first column because the matrix is symmetric and the diagonal entry merely moves. Its sum is a−1−(k+1)=0. Dividing the squared column lengths by d² gives squared length 1−1/d. Dividing the squared difference length by d² gives 2. The row sum explains why the all-ones vector is sent to zero. □
-/

theorem cfLostDirection (k : Nat) :
    let d : Int := (k : Int)+3
    let tail := List.replicate (k+1) (-1 : Int)
    let u := (d-1) :: (-1) :: tail
    let v := (-1) :: (d-1) :: tail
    let normSq := fun xs : List Int => (xs.map (fun x => x^2)).sum
    normSq u = d*(d-1) ∧ normSq v = d*(d-1) ∧
    normSq (List.zipWith (· - ·) u v) = 2*d^2 ∧ u.sum = 0 := by
  simp
  grind

/-!
## What the test file leaves out

The centering example has two different uses. It separates a finite metric guarantee from a subspace guarantee, and it gives us an inexpensive diagnostic for a proposed test set. Write down the vector of all ones. Which of the tested differences has a large component in that direction?

For two distinct coordinate vectors the answer is immediate. Their difference has coordinate sum zero. Subtracting its average changes nothing. Only the pairs involving the origin see the discarded direction. A coordinate vector has average 1/d, so the component removed from it has d coordinates equal to 1/d. Its squared length is 1/d. The surviving squared length is 1−1/d. The entire list of pairwise tests can therefore pass at distortion 1/d even though centering erases the vector of all ones.

Here is a way to check the calculation without guessing which terms cancel. First clear the denominator. The matrix C = dI−J is symmetric. Acting on a vector x gives the vector whose i-th entry is d times the i-th entry of x less the sum of all entries. This output has sum zero, so applying C again just multiplies by d. Consequently the Gram matrix of its columns is dC. The diagonal gives d(d−1) and every off-diagonal entry is −d. Subtracting twice that off-diagonal entry from the sum of two diagonal entries gives 2d², the squared length of a column difference. Dividing by d² now recovers both distance statements at once.

To expose the lost direction, change the test file. Add the vector of all ones to the observations, keeping the origin. Their separation vanishes after centering. That single extra test rules out this map. Finding such a test after inspecting a proposed map is a different task from designing a small fixed suite that certifies every map. The next chapter uses a finite suite designed to test every direction indirectly.

## From one test to a joint guarantee

A sketch is sampled once. Let Ω be the space of possible draws and μ their probability measure, so μ(A) is the probability of the event A. A list of failure events records, for each test, the draws on which it fails. Write U(L) for the union of a list L of events. Define U of the empty list to be the empty set and U(A followed by L) to be A ∪ U(L). Repeated tests are allowed.

**Proposition 11.5 · A union bound for one shared draw.** For any finite list L of events on a common measure space, the measure of U(L) is at most the sum of the measures of the listed events. In the probability setting the same estimate applies even when every test uses the same random sketch.

**Proof.** For the empty list both sides are zero. For a list with first event A and tail L, two-set subadditivity bounds μ(A ∪ U(L)) by μ(A)+μ(U(L)). The induction hypothesis bounds the second term by the sum for the tail. The resulting sum is exactly the sum for the full list. The two-set inequality and the induction require no independence. □
-/

theorem cfFailureUnion {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω)) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.map μ).sum := by
  induction events with
  | nil => simp
  | cons event tail ih =>
    calc
      μ (event ∪ tail.foldr (· ∪ ·) ∅)
          ≤ μ event + μ (tail.foldr (· ∪ ·) ∅) :=
        MeasureTheory.measure_union_le _ _
      _ ≤ μ event + (tail.map μ).sum := add_le_add_right ih _
      _ = ((event :: tail).map μ).sum := rfl

/-!

**Corollary 11.6 · A uniform budget for different tests.** If each event in L has measure at most p, where p is an extended nonnegative real number, then μ(U(L)) ≤ |L|p. In particular, a finite test schedule whose per-test bound is p meets any allowed failure budget δ with |L|p ≤ δ.

**Proof.** Use Proposition 11.5 to bound the union by the sum. To bound that sum, start with zero for the empty list. On adding an event, bound the new term by p and apply the inductive bound to the old terms. This adds p to the upper bound, yielding the new length times p. The last assertion follows by transitivity. The empty-list estimate also applies when there are no nonzero pair differences. □
-/

theorem cfUniformFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω))
    (p δ : ENNReal) (each : ∀ s ∈ events, μ s ≤ p) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.length : ENNReal)*p ∧
    ((events.length : ENNReal)*p ≤ δ →
      μ (events.foldr (· ∪ ·) ∅) ≤ δ) := by
  have totals :
      (events.map μ).sum ≤ (events.length : ENNReal)*p := by
    induction events with
    | nil => simp
    | cons event tail ih =>
      have head := each event (by simp)
      have rest := ih fun s hs =>
        each s (List.mem_cons_of_mem _ hs)
      simpa [add_mul, add_comm] using add_le_add head rest
  have union := le_trans (cfFailureUnion μ events) totals
  exact ⟨union, fun h => le_trans union h⟩

/-!

**Proposition 11.7 · Apply the budget to unordered pairs.** For N labelled locations, assign an event Aᵢⱼ to each pair i < j < N. Suppose μ(Aᵢⱼ) ≤ 2p for every such pair. Then the measure of their union is at most N(N−1)p. A coincident pair may be assigned the empty event. The bound holds for N=0 and N=1, when the union is empty.

**Proof.** Form the list from Proposition 11.1 and replace each pair by its failure event. The new list has the same length L. Every event in it satisfies the per-pair bound by the membership part of Proposition 11.1. Corollary 11.6 gives L(2p). The length formula gives 2L+N=N² and hence 2L=N(N−1), with the empty case interpreted as zero. Regrouping the multiplication gives the claimed bound. Lemma 11.8 supplies the fixed-pair tail estimate needed for the Gaussian model. □
-/

theorem cfPairFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (n : Nat)
    (failure : Nat × Nat → Set Ω) (p : ENNReal)
    (bound : ∀ i j, i < j → j < n → μ (failure (i,j)) ≤ 2*p) :
    μ (((cfPairs n).map failure).foldr (· ∪ ·) ∅) ≤
      (↑(n*(n-1)) : ENNReal)*p := by
  have each : ∀ s ∈ (cfPairs n).map failure, μ s ≤ 2*p := by
    intro s hs
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp hs
    have pair := (cfPairsFormula n).2.1 i j
    obtain ⟨ordered, inside⟩ := pair.mp hij
    exact bound i j ordered inside
  have budget := (cfUniformFailure μ _ (2*p) 0 each).1
  rw [List.length_map] at budget
  have sq : 2*(cfPairs n).length+n = n*n := by
    simpa [Nat.pow_two] using (cfPairsFormula n).1
  have count : n*(n-1) = 2*(cfPairs n).length := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [← sq, Nat.add_sub_cancel]
  refine budget.trans_eq ?_
  rw [count, Nat.cast_mul, Nat.cast_two]
  ac_rfl

/-!
## From directions to the simultaneous event

For a direction v and a draw of the unscaled Gaussian rows, define its sketch energy E(v) as the sum of the squared row inner products divided by the number m of rows. For the matrix with each row divided by √m, this is the squared norm of the image of v. We will work directly with this energy.
-/

noncomputable def cfSketchEnergy {Ω : Type*} {m d : Nat}
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (∑ i, (innerSL ℝ v (row i ω))^2) / (m:ℝ)

/-!

**Lemma 11.8 · Remove the unit-length restriction.** Let the m unscaled rows be independent measurable standard Gaussian vectors and let m>0. For a fixed vector v, write E(v) for the sum of its squared row readings divided by m. If 0<ε<1, the probability of |E(v)−‖v‖²| > ε‖v‖² is at most 2 exp(−mε²/8).

**Proof.** For v=0 every reading is zero and the strict failure inequality is false. For v≠0 put u=v/‖v‖. Each inner product is linear in its first entry, so E(v)=‖v‖²E(u). Subtract ‖v‖², take absolute values, and cancel the positive factor ‖v‖². Every relative failure for v is then in the event |E(u)−1| ≥ ε. The unit-vector bound of Corollary 10.9 and monotonicity of probability give the result. The formal statement uses extended nonnegative measure values. Under a probability measure the values are finite, so the real-valued bound transfers without loss. □
-/

theorem cfGaussianRelative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (v : EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2|} ≤
      2*ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8)) := by
  by_cases h : v = 0
  · subst v
    simp [cfSketchEnergy]
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize h
  have scale : ‖v‖ • u = v := NormedSpace.norm_smul_normalize v
  have energy (ω : Ω) :
      cfSketchEnergy row v ω = ‖v‖^2*cfSketchEnergy row u ω := by
    unfold cfSketchEnergy
    have sumEq : (∑ i, (innerSL ℝ v (row i ω))^2) =
        ‖v‖^2 * (∑ i, (innerSL ℝ u (row i ω))^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have lin : innerSL ℝ v (row i ω) =
          ‖v‖ * innerSL ℝ u (row i ω) := calc
        _ = innerSL ℝ (‖v‖ • u) (row i ω) :=
          congrArg (fun z => innerSL ℝ z (row i ω)) scale.symm
        _ = _ := by rw [map_smul, smul_apply, smul_eq_mul]
      rw [lin, mul_pow]
    rw [sumEq, mul_div_assoc]
  have cut :
      {ω | e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2|} ⊆
      {ω | e ≤ |cfSketchEnergy row u ω - 1|} := by
    intro ω hω
    change e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2| at hω
    change e ≤ |cfSketchEnergy row u ω - 1|
    rw [energy, ← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg _)]
      at hω
    exact (lt_of_mul_lt_mul_left
      (by simpa [mul_comm] using hω) (sq_nonneg ‖v‖)).le
  have : IsProbabilityMeasure μ := independent.isProbabilityMeasure
  have tail := cfGaussianProjection hm u hu row meas independent
    law e he hlt
  apply (measure_mono cut).trans
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (by positivity)).2 tail

/-!

**Theorem 11.9 · Simultaneous preservation of a fixed data set.** Fix N labelled points before drawing the Gaussian sketch from Lemma 11.8. The probability that there exist two labels in the data set whose squared distance changes by more than ε times that distance is at most N(N−1) exp(−mε²/8). Here the relative error is measured against the original squared distance.

**Proof.** For labels i and j the squared distance before sketching is ‖xᵢ−xⱼ‖² and the squared distance after sketching is E(xᵢ−xⱼ). Equal labels cannot fail. Reversing the order negates the input difference, which preserves both squared quantities. Therefore the failure event is the union of the failure events indexed by i<j<N. By Proposition 11.1 the pair list has exactly those members. Taking the union of its event list amounts to belonging to at least one event, as follows by induction using the union of the head event with the union of the tail. Apply Lemma 11.8 to each fixed difference and use Proposition 11.7 to count the resulting budget. This argument uses a single shared sketch and makes no independence assumption between pair events. □
-/

theorem cfGaussianPairs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m) (n : Nat)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (x : Nat → EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 <
        |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} ≤
      (↑(n*(n-1)) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8)) := by
  let fail := fun ij : Nat × Nat => {ω |
    e*‖x ij.1-x ij.2‖^2 <
      |cfSketchEnergy row (x ij.1-x ij.2) ω - ‖x ij.1-x ij.2‖^2|}
  have unionMem (ω : Ω) (pairs : List (Nat × Nat)) :
      ω ∈ (pairs.map fail).foldr (· ∪ ·) ∅ ↔
        ∃ ij ∈ pairs, ω ∈ fail ij := by
    induction pairs with
    | nil => simp
    | cons p ps ih => simp [ih]
  have hset : {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 <
        |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} =
      ((cfPairs n).map fail).foldr (· ∪ ·) ∅ := by
    ext ω
    rw [unionMem]
    constructor
    · rintro ⟨i,j,hin,hjn,hbad⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨(i,j), ((cfPairsFormula n).2.1 i j).2
          ⟨hij,hjn⟩, hbad⟩
      · simp [cfSketchEnergy] at hbad
      · have flip : x i-x j = -(x j-x i) := by abel
        have eneg (v : EuclideanSpace ℝ (Fin d)) :
            cfSketchEnergy row (-v) ω = cfSketchEnergy row v ω := by
          simp [cfSketchEnergy]
        rw [flip, norm_neg, eneg] at hbad
        exact ⟨(j,i), ((cfPairsFormula n).2.1 j i).2
          ⟨hji,hin⟩, hbad⟩
    · rintro ⟨⟨i,j⟩,hp,hbad⟩
      obtain ⟨hij,hjn⟩ := ((cfPairsFormula n).2.1 i j).1 hp
      exact ⟨i,j,hij.trans hjn,hjn,hbad⟩
  rw [hset]
  apply cfPairFailure
  intro i j _ _
  exact cfGaussianRelative hm row meas independent law
    (x i-x j) e he hlt

/-!

**Corollary 11.10 · A sufficient row count at confidence 1−δ.** Assume N≥2 and δ>0. Under the previous hypotheses, if mε²/8 ≥ log(N(N−1)/δ), then the probability that any pair fails is at most δ. In the confidence interpretation take δ<1.

**Proof.** Put K=N(N−1) and t=mε²/8. The assumptions give K/δ>0. Exponentiating the row-budget inequality yields K/δ ≤ exp(t), because the exponential is increasing and inverts the logarithm at a positive argument. Multiply by δ exp(−t). The right side is δ since exp(t) exp(−t)=1. The left side is the bound K exp(−t) from Theorem 11.9. For N=0 or N=1 there are no failures by that theorem, so no logarithmic row requirement is needed. □
-/

theorem cfGaussianPairBudget {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m) (n : Nat)
    (hn : 2 ≤ n) (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (x : Nat → EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) (δ : ℝ) (hd : 0 < δ)
    (budget : Real.log ((↑(n*(n-1)) : ℝ)/δ) ≤ (m:ℝ)*e^2/8) :
    μ {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 <
        |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} ≤
      ENNReal.ofReal δ := by
  have h := cfGaussianPairs hm n row meas independent law x e he hlt
  refine h.trans ?_
  rw [← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let k := (↑(n*(n-1)) : ℝ)
  let t := (m:ℝ)*e^2/8
  have hk : 0 < k := by
    have hpos : 0 < n * (n-1) := Nat.mul_pos (by omega) (by omega)
    dsimp [k]
    exact_mod_cast hpos
  have hratio : k/δ ≤ Real.exp t := by
    rw [← Real.exp_log (div_pos hk hd)]
    exact Real.exp_le_exp.mpr budget
  change k * Real.exp (-(m:ℝ)*e^2/8) ≤ δ
  have expNeg : -(m:ℝ)*e^2/8 = -t := by dsimp [t]; ring
  rw [expNeg]
  calc
    k * Real.exp (-t) = (k/δ) * Real.exp (-t) * δ := by
      field_simp [hd.ne']
    _ ≤ (Real.exp t * Real.exp (-t))*δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le) hd.le
    _ = δ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-!

**Corollary 11.11 · A deterministic choice exists.** Under Corollary 11.10 with 0<δ<1, some realization of the sketch preserves every squared distance in the data set to relative error at most ε.

**Proof.** If no realization worked, every outcome would belong to the failure event. Its measure would then be one. Corollary 11.10 gives measure at most δ, which is strictly smaller than one. Thus at least one outcome works simultaneously for every pair. This is an existence proof. It places no bound on the time to certify a proposed realization. □
-/

theorem cfGaussianPairsExist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m) (n : Nat)
    (hn : 2 ≤ n) (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (x : Nat → EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1)
    (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1)
    (budget : Real.log ((↑(n*(n-1)) : ℝ)/δ) ≤ (m:ℝ)*e^2/8) :
    ∃ ω, ∀ i j, i < n → j < n →
      |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2| ≤
        e*‖x i-x j‖^2 := by
  have : IsProbabilityMeasure μ := independent.isProbabilityMeasure
  let F : Set Ω := {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 <
    |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|}
  have hF : μ F < 1 :=
    (cfGaussianPairBudget hm n hn row meas independent law
      x e he hlt δ hd budget).trans_lt (ENNReal.ofReal_lt_one.2 hd1)
  by_contra none
  have every (ω : Ω) : ω ∈ F := by
    by_contra absent
    apply none
    refine ⟨ω, fun i j hi hj => le_of_not_gt ?_⟩
    intro hbad
    exact absent ⟨i,j,hi,hj,hbad⟩
  rw [Set.eq_univ_of_forall every, measure_univ] at hF
  exact (lt_irrefl _ hF)

/-!
# 12. From a finite net to an entire sphere

The coordinate example of Chapter 11 leaves open an efficient strategy. Test a finite set that is deliberately spread over the sphere, then prove that small errors on this set compel small errors everywhere. We must cover the unit sphere of a fixed r-dimensional space. Its ambient dimension n will drop out of the covering count.

**Figure 12 · A net on the unit circle.** A finite set of representatives covers the circle at the chosen resolution. A bound on nearby differences extends the tests between representatives.

## A packing argument

Fix 0 < ρ < 1/2. A ρ-net is a subset of the unit sphere such that every unit vector has distance at most ρ from a member. The volume argument below gives a size bound depending on the dimension of the sphere's ambient space. First isolate the elementary cancellation used when the two radii have an integer ratio.

**Proposition 12.1 · A net with integer radius ratio.** For ρ equal to one quarter the ratio of outer to inner radii is nine. If the volume argument yields k times t raised to r at most (9t) raised to r for a positive t, then k ≤ 9ʳ.

**Proof.** Factor the power of the product and cancel the positive factor t raised to r. The inequality holds in any common integer units for the radii.
-/

theorem cfPacking (k t r : Nat) (ht : 0 < t)
    (h : k*t^r ≤ (9*t)^r) : k ≤ 9^r := by
  rw [Nat.mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos ht)

/-!
## Capture the worst quadratic form

For a symmetric error operator, controlling its quadratic form on a suitable net controls it throughout the sphere. The argument will bound two cross terms and absorb their common dependence on the operator norm. The following numerical lemma explains why the radius must stay below one half.

**Lemma 12.2 · Absorb the unknown norm.** Let D be the unknown norm, α the bound on the tested values and E the desired bound. Express the net radius as ρ=a/b with b positive and 2a<b. If bD ≤ bα+2aD and bα ≤ (b−2a)E, then D ≤ E.

**Proof.** Subtract 2aD from the first bound to obtain (b−2a)D ≤ bα. Combine this with the second bound. If E were smaller than D, multiplication by the positive b−2a would give the opposite strict inequality. Thus D ≤ E. When ρ=1/2 the multiplier vanishes, so this argument cannot establish an upper bound on D. □
-/

theorem cfAbsorb {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [Lean.Grind.OrderedRing K]
    (a b D alpha E : K) (_hb : 0 < b) (gap : 2*a < b)
    (tested : b*D ≤ b*alpha+2*a*D)
    (budget : b*alpha ≤ (b-2*a)*E) : D ≤ E := by
  have absorbed : (b-2*a)*D ≤ b*alpha := by grind
  have combined : (b-2*a)*D ≤ (b-2*a)*E :=
    Std.le_trans absorbed budget
  by_cases target : D ≤ E
  · exact target
  · have other := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left
        (show E < D by grind) (show 0 < b-2*a by grind)
    exact False.elim ((Std.not_lt_of_ge combined) other)

/-!
## Who chooses the point?

There are three choices in the net proof. The choice of a net comes first. The random sketch comes second. The worst direction can come last. A proof which asks for a Gaussian tail estimate at the third step is trying to use the estimate outside its hypotheses. It is the deterministic statement about a successful net that allows the last choice to depend on the matrix.

Try the following thought experiment. Give one person the list of test points and the sketch, and let that person certify the net inequalities. Give a second person complete access to the matrix and allow any unit direction as a challenge. If the first person has succeeded, the second cannot find a violation at the larger tolerance. All randomness has already been spent. The remaining argument bounds two cross terms separately and moves their common contribution to the left. Even the rule that selects a nearby representative need not have been fixed in advance.

A second subtlety concerns the word “maximal.” We do not have to solve a largest packing problem. A partial list with room to grow has two possibilities. Either it covers the sphere, or an uncovered point can be prepended while preserving separation. Suppose every separated list has at most N entries. Assign an empty list N+1 opportunities to extend. Each extension consumes one opportunity, so the sum of the length and the opportunities remaining stays strictly greater than N. Running out of opportunities would leave a separated list with more than N entries. The process must therefore end by covering. No choice of a largest packing occurs anywhere in the proof.

## An explicit Gaussian embedding

For distortion ε in the interval (0,1) and a positive failure budget δ, the detailed argument below gives the sufficient row threshold mε²/32 ≥ r log 9 + log(2/δ). Its dimension term is linear in r because the net radius is fixed. The proof uses independence of the Gaussian rows and one union bound across the fixed net.

**Exercise 12.3 · Include the response.** A design has rank twelve. Its response is outside the column space. For ε equal to one half and δ equal to 1/64, give a sufficient row count by bounding 9 by 16 and log 2 by 7/10. Round up after the last multiplication.

**Solution.** The augmented dimension is thirteen. Thus thirteen times log 9 plus log 128 is at most fifty-nine times log 2. The remaining factor is 128. The resulting sufficient count is the ceiling of 5286.4, or 5287. These constants reflect a conservative proof.
-/

theorem cfAugmentedCount :
    9^13*128 ≤ 2^59 ∧
    10*5286 < 128*59*7 ∧ 128*59*7 ≤ 10*5287 := by
  decide

/-!

**Exercise 12.4 · A tradeoff in net radius.** Compare ρ equal to one eighth with one quarter at fixed ε. Which gives the smaller coefficient of r in the sufficient Gaussian dimension, ignoring the confidence term?

**Solution.** The general coefficient apart from 8ε⁻² is log(1+2/ρ) divided by (1−2ρ)². At one eighth this becomes sixteen ninths times log 17. At one quarter it is four times log 9. The first is smaller since 17 to the fourth power is less than 9 to the ninth power. The confidence coefficient also decreases. This comparison only optimizes a proof, without establishing that any of the resulting dimensions are necessary.
-/

theorem cfNetChoice : 17^4 < 9^9 ∧ 16 < 4*9 := by
  decide

/-!
## Constructing the net in the subspace
-/

section

open Set Metric Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-!
**Proposition 12.5 · Volume bound for a separated set.** Let F be an r-dimensional real normed space. If ρ>0 and s is a finite set of unit vectors with d(x,y)>ρ for distinct members x and y, then |s|≤(1+2/ρ)ʳ.

**Proof.** Set t=ρ/2 and R=1+t. A point in two of the open balls of radius t would give d(x,y)<2t by the triangle inequality. They are therefore disjoint. For a point w in one of these balls, ‖w‖≤‖w−x‖+‖x‖<t+1. The whole union lies in the open ball of radius R about zero. Give F an additive Haar volume. For each u>0 the volume of an open ball of radius u is uʳ times the volume of the unit ball. The latter is positive and finite because the ball is nonempty, open and bounded in finite dimension. Finite additivity on the disjoint balls and monotonicity yield |s| tʳ times the unit volume at most Rʳ times the same volume. Cancel the unit volume and divide by the positive tʳ. Since R/t=1+2/ρ, the claimed estimate follows. □
-/

theorem cfVolumePacking (s : Finset E) (ρ : ℝ) (hρ : 0 < ρ)
    (sphere : ∀ x ∈ s, ‖x‖ = 1)
    (separated : (s : Set E).Pairwise fun x y => ρ < dist x y) :
    (s.card : ℝ) ≤ (1 + 2/ρ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let t : ℝ := ρ / 2
  let R : ℝ := 1 + t
  let k := finrank ℝ E
  have ht : 0 < t := by dsimp [t]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let U : Set E := ⋃ x ∈ s, ball x t
  have disjoint : Set.PairwiseDisjoint (s : Set E)
      fun x => ball x t := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have h := separated hx hy hxy
    change t + t ≤ dist x y
    dsimp [t]
    linarith
  have inside : U ⊆ ball (0 : E) R := by
    apply iUnion₂_subset
    intro x hx
    apply ball_subset_ball'
    rw [dist_zero_right, sphere x hx]
    dsimp [R]
    linarith
  have scaling (x : E) (r : ℝ) (hr : 0 < r) :
      μ (ball x r) = ENNReal.ofReal (r^k) * μ (ball 0 1) :=
    μ.addHaar_ball_of_pos x hr
  have budget :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (t^k) * μ (ball 0 1) ≤
        ENNReal.ofReal (R^k) * μ (ball 0 1) := calc
    _ = μ U := by
      dsimp [U]
      rw [measure_biUnion_finset disjoint
        (fun _ _ => measurableSet_ball)]
      simp only [scaling _ _ ht, Finset.sum_const,
        nsmul_eq_mul, mul_assoc]
    _ ≤ μ (ball (0 : E) R) := measure_mono inside
    _ = _ := scaling _ _ hR
  have canceled :=
    (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos μ (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).1 budget
  have realBudget := ENNReal.toReal_le_of_le_ofReal
    (pow_nonneg hR.le _) canceled
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _)] at realBudget
  calc
    (s.card : ℝ) ≤ R^k / t^k :=
      (le_div_iff₀ (pow_pos ht _)).2 realBudget
    _ = (1 + 2/ρ)^k := by
      rw [← div_pow]
      congr 1
      dsimp [R,t]
      field_simp [hρ.ne']
      exact add_comm _ _

/-!
**Proposition 12.6 · Build a net at a prescribed radius.** In a finite-dimensional real normed space of dimension r, let ρ>0 and let the integer N be at least (1+2/ρ)ʳ. There is a finite set of at most N unit vectors within distance ρ of every unit vector.

**Proof.** Start with the empty set. If some unit vector is uncovered, insert it. Its distance from every existing point exceeds ρ, so it is new and the separation condition persists. Proposition 12.5 bounds the size of every intermediate set by N. Start with N+1 insertion opportunities and keep the size plus the remaining opportunities greater than N. Each insertion preserves this sum. Exhausting the opportunities would exceed the size bound, so the process stops at a cover. The empty sphere is covered immediately.
-/

theorem cfRadiusNet (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (size : (1 + 2/ρ)^finrank ℝ E ≤ (N : ℝ)) :
    ∃ s : Finset E, s.card ≤ N ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ ρ := by
  classical
  let onSphere := fun s : Finset E => ∀ x ∈ s, ‖x‖ = (1:ℝ)
  let apart := fun s : Finset E =>
    (s : Set E).Pairwise fun x y => ρ < dist x y
  have cap (s : Finset E) (hs : onSphere s) (ha : apart s) :
      s.card ≤ N := by
    have h := (C26.cfVolumePacking s ρ hρ hs ha).trans size
    exact_mod_cast h
  have extend (fuel : ℕ) :
      ∀ s : Finset E, onSphere s → apart s → N < s.card + fuel →
        ∃ t : Finset E, t.card ≤ N ∧ onSphere t ∧
          ∀ x : E, ‖x‖ = 1 → ∃ y ∈ t, dist x y ≤ ρ := by
    induction fuel with
    | zero =>
      intro s hs ha h
      exact ((by simpa using h : N < s.card).not_ge (cap s hs ha)).elim
    | succ fuel ih =>
      intro s hs ha room
      by_cases covers : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ ρ
      · exact ⟨s, cap s hs ha, hs, covers⟩
      · push Not at covers
        obtain ⟨x, hx, distance⟩ := covers
        have fresh : x ∉ s := by
          intro mem
          have bad := distance x mem
          rw [dist_self] at bad
          exact (not_lt_of_ge hρ.le) bad
        have largerSphere : onSphere (insert x s) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · exact hs y hy
        have largerApart : apart (insert x s) := by
          intro y hy z hz different
          change y ∈ insert x s at hy
          change z ∈ insert x s at hz
          rcases Finset.mem_insert.mp hy with hyEq | hyMem
          · subst y
            rcases Finset.mem_insert.mp hz with hzEq | hzMem
            · subst z
              exact (different rfl).elim
            · exact distance z hzMem
          · rcases Finset.mem_insert.mp hz with hzEq | hzMem
            · subst z
              rw [dist_comm]
              exact distance y hyMem
            · exact ha hyMem hzMem different
        apply ih (insert x s) largerSphere largerApart
        rw [Finset.card_insert_of_notMem fresh]
        omega
  exact extend (N+1) ∅ (by simp [onSphere]) (by simp [apart]) (by simp)

/-!
**Corollary 12.7 · The quarter-net.** A sphere of dimension parameter r as in Proposition 12.6 has a quarter-net of at most 9ʳ points.

**Proof.** Take ρ=1/4 and N=9ʳ in Proposition 12.6. The packing factor 1+2/ρ is exactly nine.
-/

theorem cfQuarterNet :
    ∃ s : Finset E, s.card ≤ 9 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4 := by
  apply cfRadiusNet (1/4) (by norm_num)
  norm_num

end

/-!
## Amplifying the net bound

For a linear operator T on a real inner-product space, write q(x)=⟨Tx,x⟩. It is self-adjoint when ⟨Tx,y⟩=⟨x,Ty⟩ for all x,y. Its operator norm ‖T‖ is the least nonnegative D such that ‖Tx‖≤D‖x‖. Here is the Rayleigh identity used below. Let M be the maximum of |q| on the nonempty unit sphere. Homogeneity gives |q(z)|≤M‖z‖² for every z. For unit u and v, symmetry gives 4⟨Tu,v⟩=q(u+v)−q(u−v). The parallelogram identity gives ‖u+v‖²+‖u−v‖²=4, so |⟨Tu,v⟩|≤M. If Tu is nonzero, take v=Tu/‖Tu‖. Thus ‖Tu‖≤M for every unit u, which gives ‖T‖≤M by homogeneity. Conversely Cauchy–Schwarz gives M≤‖T‖. In Lean the Rayleigh identity comes from Mathlib's polarization and parallelogram proof, and compactness supplies the maximizer.
-/

section

open Set Metric Module InnerProductSpace
open scoped ENNReal InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-!
**Lemma 12.8 · Quarter-net controls the operator norm.** In a nonzero finite-dimensional real inner-product space let T be self-adjoint. If |q(y)|≤a for each point y of a quarter-net on the unit sphere, then ‖T‖≤2a.

**Proof.** Continuity of q and compactness of the nonempty unit sphere give a unit x at which |q| attains its maximum. The Rayleigh quotient identity gives ‖T‖≤|q(x)|. In that identity nonzero inputs may be normalized because the numerator and the squared norm scale by the same factor, and the zero input gives no larger value. Let y be a net point with ‖x−y‖≤1/4. Expanding once in each argument gives q(x)=q(y)+⟨T(x−y),x⟩+⟨Ty,x−y⟩. Cauchy–Schwarz bounds the absolute value of each added term by ‖T‖/4 because x and y both have norm one. We find ‖T‖≤a+‖T‖/2. Subtract the final term and multiply by two. □
-/

theorem cfQuarterCapture [Nontrivial F] (T : F →L[ℝ] F)
    (hT : IsSelfAdjoint T)
    (s : Finset F) (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4)
    (α : ℝ) (tested : ∀ y ∈ s, |⟪T y, y⟫_ℝ| ≤ α) : ‖T‖ ≤ 2*α := by
  let q := fun x : F => |⟪T x, x⟫_ℝ|
  have sphereNonempty : (sphere (0:F) 1).Nonempty := by
    obtain ⟨z,hz⟩ := exists_ne (0:F)
    refine ⟨NormedSpace.normalize z, ?_⟩
    simpa using NormedSpace.norm_normalize hz
  have qcont : Continuous q := by dsimp [q]; fun_prop
  obtain ⟨x, hxs, maxQ⟩ :=
    (isCompact_sphere (0:F) 1).exists_isMaxOn
      sphereNonempty qcont.continuousOn
  have hx : ‖x‖ = 1 := by simpa using hxs
  have normAt : ‖T‖ ≤ q x := by
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    apply ciSup_le
    intro v
    by_cases hv : v = 0
    · subst v
      simp [q, abs_nonneg]
    · obtain ⟨u, hu, same⟩ := (Set.ext_iff.mp
          (T.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one) _).mp
        (show T.rayleighQuotient v ∈ T.rayleighQuotient '' {0}ᶜ from
          ⟨v, by simpa, rfl⟩)
      have one : ‖u‖ = 1 := by simpa using hu
      rw [← same]
      simpa [q, ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply, one] using maxQ hu
  obtain ⟨y, hy, close⟩ := cover x hx
  have hy1 := unit y hy
  have near : ‖x-y‖ ≤ (4:ℝ)⁻¹ := by
    simpa only [dist_eq_norm, one_div] using close
  have first : |⟪T (x-y), x⟫_ℝ| ≤ ‖T‖/4 := calc
    _ ≤ ‖T (x-y)‖ * ‖x‖ :=
      abs_real_inner_le_norm (T (x-y)) x
    _ ≤ ‖T‖/4 := by
      rw [hx, mul_one, div_eq_mul_inv]
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left near (norm_nonneg _))
  have second : |⟪T y, x-y⟫_ℝ| ≤ ‖T‖/4 := calc
    _ ≤ ‖T y‖ * ‖x-y‖ :=
      abs_real_inner_le_norm (T y) (x-y)
    _ ≤ ‖T‖ * ‖x-y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa [hy1] using T.le_opNorm y
    _ ≤ ‖T‖/4 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left near (norm_nonneg _)
  have exactDifference :
      ⟪T x,x⟫_ℝ = ⟪T y,y⟫_ℝ + ⟪T (x-y),x⟫_ℝ + ⟪T y,x-y⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have expand : q x ≤ q y + |⟪T (x-y),x⟫_ℝ| + |⟪T y,x-y⟫_ℝ| := by
    dsimp [q]
    rw [exactDifference]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have bound : q y ≤ α := tested y hy
  linarith

/-!
## From a Gaussian draw to a uniform bound

Represent a fixed subspace by a linear isometry Q from an r-dimensional real inner-product space F. Choose Q before drawing the rows. For one outcome with rows gᵢ, let aᵢ=Q† gᵢ, where Q† is the adjoint determined by ⟨Qv,g⟩=⟨v,Q†g⟩. The rank-one operator a⊗a sends v to ⟨a,v⟩ a. The error operator is T=(1/m)∑ᵢ aᵢ⊗aᵢ−I.
-/

variable {Ω : Type*} {m d : ℕ}

noncomputable def cfSubspaceError
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : F →L[ℝ] F :=
  let a := fun i => Q.toContinuousLinearMap.adjoint (row i ω)
  (m:ℝ)⁻¹ • (∑ i, rankOne ℝ (a i) (a i)) - ContinuousLinearMap.id ℝ F

/-!
**Lemma 12.9 · Self-adjointness of the error operator.** For any realized rows and a linear isometry Q, the operator T defined above is self-adjoint.

**Proof.** The inner product of (a⊗a)v against w equals ⟨a,v⟩⟨a,w⟩, which is symmetric in v and w. It follows that each rank-one operator equals its adjoint. Taking adjoints commutes with real scalar multiplication, finite sums and differences, and the identity is its own adjoint. Apply these rules to the definition of T. □
-/

theorem cfSubspaceSelfAdjoint (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    IsSelfAdjoint (cfSubspaceError Q row ω) := by
  change star (cfSubspaceError Q row ω) = cfSubspaceError Q row ω
  simp [cfSubspaceError, star_smul, star_sum,
    ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_id

/-!
**Lemma 12.10 · Quadratic form of the error operator.** For every v in F, ⟨Tv,v⟩=E(Qv)−‖v‖².

**Proof.** Expand the finite sum in T and distribute the inner product over it. Each rank-one term contributes ⟨aᵢ,v⟩². The adjoint identity and symmetry of the real inner product turn this into ⟨Qv,gᵢ⟩². Dividing the sum by m gives E(Qv), and the identity subtracts ⟨v,v⟩=‖v‖². □
-/

theorem cfSubspaceEnergy (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (x : F) :
    ⟪cfSubspaceError Q row ω x, x⟫_ℝ =
      cfSketchEnergy row (Q x) ω - ‖x‖^2 := by
  simp only [cfSubspaceError, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, sum_apply, rankOne_apply,
    inner_sub_left, real_inner_smul_left, sum_inner,
    real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left,
    LinearIsometry.coe_toContinuousLinearMap,
    cfSketchEnergy, innerSL_apply_apply, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply congrArg (fun t : ℝ => t * (m:ℝ)⁻¹)
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (row i ω) (Q x), sq]

variable [MeasurableSpace Ω]
section
omit [FiniteDimensional ℝ F]

/-!
**Lemma 12.11 · Measurability of uniform failure.** If every row is measurable, the event that some v in F has |E(Qv)−‖v‖²|>ε‖v‖² is measurable.

**Proof.** For a fixed v, treat the tuple of rows as a variable in the finite product of Euclidean spaces. The absolute error is continuous in that tuple because the row inner products, squares, finite sum and absolute value are continuous. The strict failure inequality defines an open set for each v. The union over all v is open, including when the union is uncountable. The random tuple of rows is measurable by coordinate measurability, so the inverse image of the open union is measurable. □
-/

theorem cfSubspaceFailureMeasurable
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i)) (e : ℝ) :
    MeasurableSet {ω | ∃ v : F,
      e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} := by
  let test (v : F) (g : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
    |(∑ i, (innerSL ℝ (Q v) (g i))^2) / (m:ℝ) - ‖v‖^2|
  let cut (v : F) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {g | e*‖v‖^2 < test v g}
  have cont (v) : Continuous (test v) := by
    unfold test
    fun_prop
  have openCut (v) : IsOpen (cut v) :=
    isOpen_lt continuous_const (cont v)
  have openUnion : IsOpen (⋃ v, cut v) := isOpen_iUnion openCut
  have measured : Measurable (fun ω i => row i ω) :=
    Measurable.of_eval meas
  convert openUnion.measurableSet.preimage measured using 1
  ext ω
  simp only [mem_preimage, mem_iUnion, mem_ofPred_eq,
    cut, test, cfSketchEnergy]

end
set_option maxHeartbeats 800000

/-!
**Theorem 12.12 · One draw for the whole subspace.** Let m>0 and 0<ε<1. Under the measurable independent standard Gaussian row model of Chapter 11, the probability of any v∈F for which |E(Qv)−‖v‖²|>ε‖v‖² is at most 2·9ʳ exp(−mε²/32).

**Proof.** For the zero space the failure event is empty. Otherwise fix the quarter-net before the draw. Apply Lemma 11.8 with tolerance ε/2 to Qy for each net point y. Each Qy has norm one by isometry, and the per-point failure probability is at most 2 exp(−mε²/32). If no net point fails, the operator just constructed has |⟨Ty,y⟩|≤ε/2 on the net. The capture lemma bounds its norm by ε. Now |E(Qv)−‖v‖²|=|⟨Tv,v⟩|≤‖Tv‖‖v‖≤ε‖v‖² for every v. The whole-subspace failure event is thus contained in the union of net failures. Apply the finite union bound on the shared draw and use the size bound of the net. □
-/

theorem cfGaussianSubspace {μ : Measure Ω} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ≤
      2 * (↑(9 ^ finrank ℝ F : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/32)) := by
  classical
  rcases subsingleton_or_nontrivial F with small | large
  · have empty :
        {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} =
          (∅ : Set Ω) := by
      ext ω
      simp [Subsingleton.elim (_ : F) 0, cfSketchEnergy]
    rw [empty, measure_empty]
    exact zero_le
  obtain ⟨s, card, unit, cover⟩ := (cfQuarterNet (E := F))
  let bad : F → Set Ω := fun y => {ω | (e/2)*‖Q y‖^2 <
    |cfSketchEnergy row (Q y) ω - ‖Q y‖^2|}
  let p := ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/32))
  have containment : {ω | ∃ v : F, e*‖v‖^2 <
      |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y := by
    intro ω hω
    by_contra absent
    have good (y) (hy : y ∈ s) :
        |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2 := by
      apply le_of_not_gt
      intro failure
      exact absent (mem_iUnion₂.mpr ⟨y, hy, failure⟩)
    let T := cfSubspaceError Q row ω
    have tested (y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2 := by
      rw [show T = cfSubspaceError Q row ω from rfl, cfSubspaceEnergy]
      simpa [unit y hy] using good y hy
    have normLe := cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω)
      s unit cover (e/2) tested
    have normLe' : ‖T‖ ≤ e := by linarith
    obtain ⟨v,hv⟩ := hω
    have check : |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2 := calc
      _ = |⟪T v,v⟫_ℝ| := by
        rw [show T = cfSubspaceError Q row ω from rfl,
          cfSubspaceEnergy]
      _ ≤ ‖T v‖*‖v‖ :=
        abs_real_inner_le_norm (T v) v
      _ ≤ (‖T‖*‖v‖)*‖v‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ ≤ e*‖v‖^2 := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right normLe' (sq_nonneg _)
    exact (not_lt_of_ge check) hv
  have eventBound (y : F) : μ (bad y) ≤ 2*p := by
    have tail := cfGaussianRelative hm row meas independent law (Q y)
      (e/2) (by positivity) (by linarith)
    have rate : -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32 := by ring
    rw [rate] at tail
    exact tail
  apply (measure_mono containment).trans
  calc
    μ (⋃ y ∈ s, bad y) ≤ ∑ y ∈ s, μ (bad y) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s, 2*p := Finset.sum_le_sum fun y _ => eventBound y
    _ = (s.card : ENNReal)*(2*p) := by simp
    _ ≤ (↑(9 ^ finrank ℝ F : ℕ) : ENNReal)*(2*p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card) zero_le
    _ = _ := by dsimp [p]; ac_rfl

/-!
**Corollary 12.13 · A sufficient row threshold for a subspace.** Under Theorem 12.12, let δ>0. If mε²/32 ≥ r log 9 + log(2/δ), the probability of uniform failure is at most δ. For a confidence statement take δ<1.

**Proof.** Put t=mε²/32. Exponentiate the row inequality. The exponential turns the sum into a product, gives 9ʳ from r log 9 and gives 2/δ from its logarithm since δ>0. Thus 9ʳ(2/δ)≤exp(t). Multiply by δ exp(−t). The right side becomes δ and the left side is the bound of Theorem 12.12. □
-/

theorem cfGaussianSubspaceBudget {μ : Measure Ω} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) (δ : ℝ) (hδ : 0 < δ)
    (budget : (finrank ℝ F : ℝ)*Real.log 9 + Real.log (2/δ) ≤
      (m:ℝ)*e^2/32) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ≤
      ENNReal.ofReal δ := by
  have h := cfGaussianSubspace hm Q row meas independent law e he hlt
  refine h.trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let k := finrank ℝ F
  let t := (m:ℝ)*e^2/32
  have ratio : (9:ℝ)^k*(2/δ) ≤ Real.exp t := by
    have expBudget := Real.exp_le_exp.mpr budget
    rw [Real.exp_add, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<9),
      Real.exp_log (div_pos (by norm_num) hδ)] at expBudget
    exact expBudget
  have opp : -(m:ℝ)*e^2/32 = -t := by dsimp [t]; ring
  push_cast
  rw [opp]
  calc
    2*9^k*Real.exp (-t) = (9^k*(2/δ))*Real.exp (-t)*δ := by
      field_simp [hδ.ne']
    _ ≤ Real.exp t * Real.exp (-t) * δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ratio (Real.exp_pos _).le) hδ.le
    _ = δ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end

/-!
# 13. Exponential accuracy from binary randomness

A Gaussian entry involves a continuous distribution. Can independent fair bits give an entire subspace guarantee with the same order of sketch dimension? The fourth moment argument of Chapter 8 by itself only gave a reciprocal tail. We will exploit more information for the upper tail and reuse that fourth moment in a different way for the lower tail.

## The linear form before squaring

For a unit vector x let Z be the unscaled signed sum of Chapter 8. The key bound compares E exp(tZ) with exp(t²/2), the corresponding moment of a standard normal. The full argument appears in Propositions 13.5–13.7. The first step is a comparison of factorials.
-/

def cfEvenProd : Nat → Nat
  | 0 => 1
  | k+1 => (2*(k+1))*cfEvenProd k

def cfFact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*cfFact k

/-!

**Lemma 13.1 · The discarded odd factors.** The product of the positive even integers through 2k is no larger than the factorial of 2k.

**Proof.** On passing from k to k+1 multiply the old product by 2k+2. The factorial gains both that factor and 2k+1. Since the extra factor is at least one, the comparison is preserved.
-/

theorem cfCosh (k : Nat) : cfEvenProd k ≤ cfFact (2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cfEvenProd,show 2*(k+1) = 2*k+1+1 by omega]
    rw [cfFact,cfFact]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

/-!
## A Gaussian assistant for the upper tail

A linear moment bound describes exp(tZ), while the energy in a sketch uses Z². Theorem 13.9 passes between them by integrating the linear exponential against a Gaussian variable. The resulting upper-tail proof uses a positive tilt. For the lower tail we instead exploit the fourth moment of the sign model.


## Choosing a negative tilt

A negative tilt makes unusually small energies expensive in an exponential average. The fourth moment gives a quadratic bound on the exponent. The next identity chooses the tilt. The full proof with independent real sign readings appears below. The companion module Binary gives an alternative scalar argument over an ordered field with the Archimedean property.

**Proposition 13.2 · Choose the lower tilt.** Six times the expression −λε+3λ²/2 is (3λ−ε)²−ε². The minimum at λ equal to ε/3 is therefore minus ε²/6 for positive ε.

**Proof.** Expand the square and cancel ε². The minimizing choice is feasible and makes the nonnegative square vanish. After clearing denominators the identity applies directly to integer coordinates representing λ and ε in the same units.
-/

theorem cfLowerTilt (l e : Int) :
    -6*l*e+9*l^2 = (3*l-e)^2-e^2 := by
  grind

/-!

**Exercise 13.3 · The sparse input test.** For x a coordinate vector, compare the true lower-tail probability with the exponential estimate proved below. Which step in the derivation loses information even about a single row?

**Solution.** Every row has Z² equal to one and the true probability is zero for positive ε. Replacing the exact fourth moment one by three enlarges the bound by λ² before exponentiation. The second-order exponential inequality also loses information for positive λ. The check isolates the moment loss in doubled units.
-/

theorem cfMomentLoss (l : Int) :
    (2-2*l+3*l^2)-(2-2*l+l^2) = 2*l^2 := by
  grind

/-!

**Exercise 13.4 · Buy a subspace guarantee.** Use the net radius one quarter for a rank-eight design and no additional response direction. With ε equal to one half and δ equal to one sixteenth, certify a sufficient row count using 9 < 16 and log 2 < 7/10.

**Solution.** The uniform sign estimate proved below has the same row threshold as the Gaussian estimate in Chapter 12. The exponent must dominate log of 32 times 9⁸, which is below 37 log 2. It suffices to take the ceiling of 128 times 37 times 7/10, giving 3316. Corollary 13.27 gives the corresponding probability statement for the sign model.
-/

theorem cfSignRows :
    32*9^8 < 2^37 ∧
    3315*10 < 128*37*7 ∧ 128*37*7 ≤ 3316*10 := by
  decide

/-!
## Complete moment bounds for real sign rows

The remaining results connect the earlier coefficient comparison to a probability bound for the actual independent-sign model. A fair sign takes the values 1 and −1 with probability one half each. Fix a real coefficient vector x and write Z for the random sum ∑ xᵢ Sᵢ. For a real tilt t, write M(Z,t) for E exp(tZ) when the integrand is integrable. The following proofs first handle Z and then pass to its square.
-/

section

open scoped ENNReal
set_option maxHeartbeats 400000

noncomputable def cfFairHalf : Set.Icc (0:ℝ) 1 :=
  ⟨1/2, by norm_num⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
**Proposition 13.5 · Integrating one sign.** For one fair sign S and real a,t, E exp(taS)=cosh(ta).

**Proof.** The sign law assigns weight one half to each of −1 and 1. The average is (exp(ta)+exp(−ta))/2, the defining formula for the hyperbolic cosine. □
-/

theorem cfFairSignMGF (S : Ω → ℝ)
    (h : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (a t : ℝ) :
    mgf (fun ω => a*S ω) μ t = Real.cosh (t*a) := by
  let g (z : ℝ) := Real.exp (t*(a*z))
  have hg : Continuous g := by dsimp [g]; fun_prop
  change (∫ ω, (g ∘ S) ω ∂μ) = _
  rw [h.integral_comp hg.measurable.aestronglyMeasurable,
    integral_bernoulliMeasure]
  simp [cfFairHalf, g, mul_neg, Real.cosh_eq, smul_eq_mul]
  ring

/-!
**Proposition 13.6 · Multiplication of moments.** For the independent signs above, M(Z,t)=∏ cosh(txᵢ), and exp(tZ) is integrable.

**Proof.** Set Wᵢ=xᵢSᵢ. Multiplying individual signs by fixed coefficients preserves independence. The exponential of a finite sum is a product, and independence turns its integral into the product of the integrals. Each factor is integrable because it has a finite two-point law. Applying the one-sign calculation gives the product formula, with empty product one. □
-/

theorem cfSignLinearMGF {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (t : ℝ) :
    (mgf (fun ω => ∑ i, x i * S i ω) μ t =
      ∏ i, Real.cosh (t*x i)) ∧
    Integrable (fun ω => Real.exp (t*(∑ i, x i*S i ω))) μ := by
  let W := fun i ω => x i*S i ω
  have wMeas (i) : Measurable (W i) := (meas i).const_mul (x i)
  have wInd : iIndepFun W μ := ind.comp
    (fun i z => x i*z) (fun i => measurable_const.mul measurable_id)
  have hprob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have expInt (i : Fin n) :
      Integrable (fun ω => Real.exp (t*W i ω)) μ :=
    (law i).integrable_comp
      (integrable_bernoulliMeasure _ _ _
        (fun z => Real.exp (t*(x i*z))))
  have applySum (ω : Ω) : (∑ i, W i) ω = ∑ i, x i*S i ω :=
    Finset.sum_apply ω Finset.univ W
  constructor
  · rw [← funext applySum, wInd.mgf_sum wMeas]
    exact Finset.prod_congr rfl fun i _ =>
      cfFairSignMGF (S i) (law i) (x i) t
  · have hInt := iIndepFun.integrable_exp_mul_sum
        (t := t) (X := W) wInd wMeas (s := Finset.univ)
          (fun i _ => expInt i)
    simpa only [applySum] using hInt

/-!
**Lemma 13.7 · A Gaussian bound on the product.** The product is at most exp(t² ∑ xᵢ²/2).

**Proof.** Both series cosh u=∑ u²ᵏ/(2k)! and exp(u²/2)=∑ u²ᵏ/(2ᵏ k!) converge. The even factors in (2k)! multiply to 2ᵏ k!, and the omitted odd factors are all at least one. Termwise comparison therefore gives cosh u≤exp(u²/2). All factors are nonnegative, so multiply the coordinate inequalities and add the exponents. This gives the claim. □
-/

theorem cfSignCoshProduct {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∏ i, Real.cosh (t*x i)) ≤ Real.exp (t^2*(∑ i, (x i)^2)/2) := by
  classical
  have prod (u : Finset (Fin n)) :
      (∏ i ∈ u, Real.cosh (t*x i)) ≤
        ∏ i ∈ u, Real.exp ((t*x i)^2/2) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (Real.cosh_le_exp_half_sq _) ih
        (by positivity) (Real.exp_pos _).le
  calc
    _ ≤ ∏ i, Real.exp ((t*x i)^2/2) := prod Finset.univ
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring

/-!
**Corollary 13.8 · Two one-sided tails.** If ∑ xᵢ²=1 and a>0, then each of P(Z≥a) and P(Z≤−a) is at most exp(−a²/2).

**Proof.** For the upper event use Markov on exp(a Z). Its expectation is bounded by exp(a²/2) and its value on the event is at least exp(a²). Divide by the latter. The lower event is bounded by the same calculation using exp(−a Z), since the bound on its expectation uses the square of the tilt. □
-/

theorem cfSignLinearTails {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a ≤ ∑ i, x i*S i ω} ≤ Real.exp (-(a^2)/2) ∧
    μ.real {ω | (∑ i, x i*S i ω) ≤ -a} ≤ Real.exp (-(a^2)/2) := by
  have hprob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  constructor
  · obtain ⟨eq, int⟩ := cfSignLinearMGF S meas ind law x a
    have h := measure_ge_le_exp_mul_mgf a ha.le int
    rw [eq] at h
    refine h.trans ?_
    have bound := cfSignCoshProduct x a
    rw [unit, mul_one] at bound
    calc
      _ ≤ Real.exp (-a*a)*Real.exp (a^2/2) :=
        mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · obtain ⟨eq, int⟩ := cfSignLinearMGF S meas ind law x (-a)
    have h := measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr ha.le) int
    rw [eq] at h
    refine h.trans ?_
    have bound := cfSignCoshProduct x (-a)
    rw [unit, mul_one, neg_sq] at bound
    calc
      _ ≤ Real.exp (-(-a)*(-a))*Real.exp (a^2/2) :=
        mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-!
## Averaging over a Gaussian auxiliary variable
-/

/-!
**Theorem 13.9 · Gaussian averaging.** Suppose Z is measurable and every real exponential tilt exp(tZ) is integrable, with E exp(tZ)≤exp(t²/2). For 0≤λ<1/2, the function exp(λZ²) is integrable and has expectation at most (1−2λ) raised to minus one half.

**Proof.** Put a=√(2λ), and use an independent standard Gaussian integration variable g. For any fixed value z of Z, the standard normal linear moment gives that the average of exp(agz) over g is exp((az)²/2)=exp(λz²). This Gaussian identity follows by completing the square and translating the density integral. The integrand exp(agZ) is jointly measurable and nonnegative. Tonelli's theorem exchanges the two integrations, even before integrability of the joint integrand has been proved. In the exchanged order, the inner expectation over Z is at most exp((ag)²/2)=exp(λg²). Its Gaussian expectation, computed in Proposition 10.5, is finite and equals (1−2λ) raised to minus one half. Hence the original nonnegative integral is finite and satisfies the bound. □
-/

theorem cfSquareFromLinear [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (meas : Measurable Z)
    (int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Z ω)) μ)
    (bounded : ∀ t : ℝ, mgf Z μ t ≤ Real.exp (t^2/2))
    (l : ℝ) (hl : 0 ≤ l) (hlt : l < 1/2) :
    Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ ∧
      mgf (fun ω => (Z ω)^2) μ l ≤ (Real.sqrt (1-2*l))⁻¹ := by
  let a := Real.sqrt (2*l)
  let ν := gaussianReal 0 1
  let f (ω : Ω) (g : ℝ) := ENNReal.ofReal (Real.exp ((a*g)*Z ω))
  have aSq : a^2 = 2*l := Real.sq_sqrt (by positivity)
  have exponent (z : ℝ) : (a*z)^2/2 = l*z^2 := by
    rw [mul_pow, aSq]
    ring
  have row (ω : Ω) :
      (∫⁻ g, f ω g ∂ν) = ENNReal.ofReal (Real.exp (l*(Z ω)^2)) := by
    have shape (g : ℝ) : (a*g)*Z ω = (a*Z ω)*g := by ring
    simp_rw [f, shape]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_gaussianReal (a*Z ω))
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    change ENNReal.ofReal (mgf id (gaussianReal 0 1) (a*Z ω)) = _
    rw [mgf_id_gaussianReal]
    simp [exponent]
  have col (g : ℝ) :
      (∫⁻ ω, f ω g ∂μ) ≤ ENNReal.ofReal (Real.exp (l*g^2)) := by
    dsimp [f]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (int (a*g)) (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    rw [← exponent g]
    exact bounded (a*g)
  have square := cfSquareGaussian l hlt
  have swapped : AEMeasurable (Function.uncurry f) (μ.prod ν) := by
    apply Measurable.aemeasurable
    unfold Function.uncurry f
    fun_prop
  have hbound :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (l*(Z ω)^2)) ∂μ) ≤
        ENNReal.ofReal ((Real.sqrt (1-2*l))⁻¹) := calc
    _ = ∫⁻ ω, ∫⁻ g, f ω g ∂ν ∂μ :=
      lintegral_congr (fun ω => (row ω).symm)
    _ = ∫⁻ g, ∫⁻ ω, f ω g ∂μ ∂ν := lintegral_lintegral_swap swapped
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (l*g^2)) ∂ν :=
      lintegral_mono col
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal square.1
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
      exact congrArg ENNReal.ofReal square.2
  have hIntegrable : Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hIntegrable, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable
    (ae_of_all _ (fun _ => (Real.exp_pos _).le))] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound

/-!
**Theorem 13.10 · Independent rows.** Let Z₁,…,Zₘ be independent measurable real row readings, each satisfying the integrability and linear moment hypotheses in the preceding theorem. Write Y=∑ Zᵢ². For 0<ε<1, P(Y≥m(1+ε))≤exp(−mε²/8).

**Proof.** Choose λ=ε/(2(1+ε)). It lies strictly between zero and one half. Independence survives squaring, so exp(λY) is integrable and its expectation is at most the m-th power of 1/√(1−2λ). Markov at the threshold m(1+ε) bounds the probability by this product times exp(−λm(1+ε)). Now 1−2λ=1/(1+ε) and λm(1+ε)=mε/2. The logarithm of the resulting bound is m(log(1+ε)−ε)/2, which is at most −mε²/8 by Lemma 10.7. □
-/

theorem cfSquareSumUpper {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (int : ∀ i (t : ℝ), Integrable (fun ω => Real.exp (t*Z i ω)) μ)
    (bounded : ∀ i (t : ℝ), mgf (Z i) μ t ≤ Real.exp (t^2/2))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | (m:ℝ)*(1+e) ≤ ∑ i, (Z i ω)^2} ≤
      Real.exp (-(m:ℝ)*e^2/8) := by
  let X := fun (i : Fin m) ω => (Z i ω)^2
  let Y := ∑ i, X i
  let u : ℝ := e/(2*(1+e))
  let a := (Real.sqrt (1-2*u))⁻¹
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have hX (i) : Measurable (X i) := (meas i).pow_const 2
  have iX : iIndepFun X μ :=
    ind.comp _ (fun _ => measurable_id.pow_const 2)
  have hp : 0 < 1+e := by linarith
  have up : 1-2*u = (1+e)⁻¹ := by
    dsimp [u]
    field_simp [hp.ne']
    ring
  have zu : 0 ≤ u := div_nonneg he.le (by positivity)
  have ut : u < 1/2 := by
    have pos : 0 < (1+e)⁻¹ := inv_pos.mpr hp
    linarith
  have ha : 0 < a := by dsimp [a]; rw [up]; positivity
  have rows (i : Fin m) := cfSquareFromLinear (Z i) (meas i)
    (int i) (bounded i) u zu ut
  have total : Integrable (fun ω => Real.exp (u*Y ω)) μ :=
    iX.integrable_exp_mul_sum hX (fun i _ => (rows i).1)
  have eachNonneg (i : Fin m) : 0 ≤ mgf (X i) μ u :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have prod (s : Finset (Fin m)) :
      (∏ i ∈ s, mgf (X i) μ u) ≤ ∏ _ ∈ s, a := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (rows i).2 ih
        (Finset.prod_nonneg fun j _ => eachNonneg j) ha.le
  have mgfLe : mgf Y μ u ≤ a^m := by
    change mgf (∑ i, X i) μ u ≤ _
    rw [iX.mgf_sum hX]
    simpa using prod Finset.univ
  have aEq : a^m = Real.exp ((m:ℝ)/2 * Real.log (1+e)) := by
    rw [← Real.exp_log ha, ← Real.exp_nat_mul]
    congr 1
    dsimp [a]
    rw [up, Real.log_inv, Real.log_sqrt (by positivity), Real.log_inv]
    ring
  have ux : -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2 := by
    dsimp [u]
    field_simp [hp.ne']
  have evalY (ω : Ω) : Y ω = ∑ i, (Z i ω)^2 :=
    Finset.sum_apply ω Finset.univ X
  simp_rw [← evalY]
  have t := measure_ge_le_exp_mul_mgf ((m:ℝ)*(1+e)) zu total
  apply t.trans
  rw [ux]
  calc
    _ ≤ Real.exp (-(m:ℝ)*e/2)*a^m :=
      mul_le_mul_of_nonneg_left mgfLe (Real.exp_pos _).le
    _ = Real.exp ((m:ℝ)/2 * (Real.log (1+e)-e)) := by
      rw [aEq, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have rate := (cfGaussianRates e he.le hlt).1
      have mass : 0 ≤ (m:ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left rate mass]

/-!
**Corollary 13.11 · The actual fair-sign row law.** Fix a unit coefficient vector x. Within each row let entries be independent measurable fair signs. Suppose also that the row vectors are independent of one another. Then Y=∑ⱼ(∑ᵢ xᵢ Sⱼᵢ)² obeys the independent-row upper bound.

**Proof.** Each reading is a measurable function of its own row vector, so the readings are independent. The first half of the chapter establishes its integrability and the bound for every real tilt. Apply the independent-row theorem to these readings. □
-/

theorem cfFairSignUpper {m n : ℕ} (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i, HasLaw (fun ω => S j ω i)
      (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | (m:ℝ)*(1+e) ≤ ∑ j, (∑ i, x i*S j ω i)^2} ≤
      Real.exp (-(m:ℝ)*e^2/8) := by
  let z := fun j ω => ∑ i, x i*S j ω i
  have zMeas (j) : Measurable (z j) := by
    dsimp [z]
    fun_prop
  have zInd : iIndepFun z μ := rows.comp
    (fun _ v => ∑ i, x i*v i) (fun _ => by fun_prop)
  have zInt (j) (t : ℝ) :
      Integrable (fun ω => Real.exp (t*z j ω)) μ :=
    (cfSignLinearMGF (fun i ω => S j ω i) (meas j)
      (coord j) (law j) x t).2
  have zBound (j) (t : ℝ) : mgf (z j) μ t ≤ Real.exp (t^2/2) := by
    change mgf (fun ω => ∑ i, x i*S j ω i) μ t ≤ _
    rw [(cfSignLinearMGF (fun i ω => S j ω i) (meas j)
      (coord j) (law j) x t).1]
    simpa [unit] using cfSignCoshProduct x t
  exact cfSquareSumUpper z zMeas zInd zInt zBound e he hlt

end

/-!
## The lower tail on the same probability space

The fair-sign law used for the upper tail also determines the quadratic and fourth moments that we need for a negative tilt. We will work directly with the row readings on that probability space. The two-point law and independence give an expectation recurrence without changing the random experiment.
-/

section

open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 600000

/-!
**Proposition 13.12 · The law of one weighted sign.** If a real random variable S is a fair sign, then aS takes each of the values a and −a with mass one half, with both masses at the same point when a=0.

**Proof.** Apply the measurable map s ↦ as to the sign law. Its image sends the atom at 1 to the atom at a and the atom at −1 to the atom at −a. The map preserves the weights, including when two atoms coincide. □
-/

theorem cfWeightedSignLaw (S : Ω → ℝ)
    (hs : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) (a : ℝ) :
    HasLaw (fun ω => a*S ω)
      (bernoulliMeasure a (-a) cfFairHalf) μ := by
  have scaleMeas : Measurable (fun x : ℝ => a*x) := by fun_prop
  have ht : (bernoulliMeasure (1:ℝ) (-1) cfFairHalf).map
      (fun x => a*x) =
      bernoulliMeasure a (-a) cfFairHalf := by
    rw [map_bernoulliMeasure' _ _ scaleMeas]
    simp
  refine ⟨scaleMeas.aemeasurable.comp_aemeasurable hs.aemeasurable, ?_⟩
  calc
    μ.map (fun ω => a*S ω) =
        (μ.map S).map (fun x => a*x) :=
      (scaleMeas.aemeasurable.map_map_of_aemeasurable
        hs.aemeasurable).symm
    _ = _ := by rw [hs.map_eq, ht]

/-!
**Proposition 13.13 · Adding an independent weighted sign.** Let U and V be independent measurable real variables on a probability space and suppose U has the fair law at a and −a. The law of U+V is the average of the laws of a+V and −a+V.

**Proof.** Independence gives the product of the two laws as their joint law. Take its image under addition. This operation is called convolution. It distributes over the two weighted atoms of U. For the atom at a, addition translates the law of V by a, and the other atom translates it by −a. □
-/

theorem cfSignSumLaw [IsProbabilityMeasure μ] (U V : Ω → ℝ) (a : ℝ)
    (hs : HasLaw U (bernoulliMeasure a (-a) cfFairHalf) μ)
    (uMeas : Measurable U) (vMeas : Measurable V)
    (ind : IndepFun U V μ) :
    μ.map (fun ω => U ω + V ω) =
      (1/2:ℝ≥0) • μ.map (fun ω => a+V ω) +
        (1/2:ℝ≥0) • μ.map (fun ω => -a+V ω) := by
  change μ.map (U+V) = _
  rw [ind.map_add_eq_map_conv_map uMeas vMeas, hs.map_eq,
    bernoulliMeasure_def, Measure.add_conv]
  have hp : unitInterval.toNNReal cfFairHalf = (1/2:ℝ≥0) := by
    ext
    change (1/2:ℝ) = ((1/2:ℝ≥0):ℝ)
    norm_num
  have hn : unitInterval.toNNReal (unitInterval.symm cfFairHalf) =
      (1/2:ℝ≥0) := by
    ext
    change (1-(1/2:ℝ)) = ((1/2:ℝ≥0):ℝ)
    norm_num
  rw [hp, hn]
  let w : ENNReal := ((1/2:ℝ≥0):ENNReal)
  change (w • Measure.dirac a) ∗ (μ.map V) +
      (w • Measure.dirac (-a)) ∗ (μ.map V) =
    w • μ.map (fun ω => a+V ω) + w • μ.map (fun ω => -a+V ω)
  have plus : Measurable (fun t : ℝ => a+t) := by fun_prop
  have minus : Measurable (fun t : ℝ => -a+t) := by fun_prop
  rw [Measure.conv_smul_left, Measure.conv_smul_left,
    Measure.dirac_conv, Measure.dirac_conv, Measure.map_map plus vMeas,
    Measure.map_map minus vMeas]
  rfl

/-!
**Corollary 13.14 · The expectation recurrence.** Under the preceding hypotheses, suppose f is measurable and both f(a+V) and f(−a+V) are integrable. Then f(U+V) is integrable and its expectation is the average of the two translated expectations.

**Proof.** Push each translated variable forward to obtain its law. The two integrability hypotheses mean that f is integrable under each law. By the convolution identity it is integrable under their average. Linearity of integration in the measure gives the stated average. □
-/

theorem cfSignExpectation [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (a : ℝ)
    (hs : HasLaw U (bernoulliMeasure a (-a) cfFairHalf) μ)
    (uMeas : Measurable U) (vMeas : Measurable V)
    (ind : IndepFun U V μ)
    (f : ℝ → ℝ) (fMeas : Measurable f)
    (plus : Integrable (fun ω => f (a+V ω)) μ)
    (minus : Integrable (fun ω => f (-a+V ω)) μ) :
    Integrable (fun ω => f (U ω+V ω)) μ ∧
    (∫ ω, f (U ω+V ω) ∂μ) =
      ((∫ ω, f (a+V ω) ∂μ)+(∫ ω, f (-a+V ω) ∂μ))/2 := by
  let P := fun ω => a+V ω
  let N := fun ω => -a+V ω
  let T := fun ω => U ω+V ω
  have pMeas : Measurable P := measurable_const.add vMeas
  have nMeas : Measurable N := measurable_const.add vMeas
  have tMeas : Measurable T := uMeas.add vMeas
  have pInt : Integrable f (μ.map P) :=
    (integrable_map_measure fMeas.aestronglyMeasurable
      pMeas.aemeasurable).2 plus
  have nInt : Integrable f (μ.map N) :=
    (integrable_map_measure fMeas.aestronglyMeasurable
      nMeas.aemeasurable).2 minus
  have ht : μ.map T = (1/2:ℝ≥0) • μ.map P + (1/2:ℝ≥0) • μ.map N :=
    cfSignSumLaw U V a hs uMeas vMeas ind
  constructor
  · apply (integrable_map_measure fMeas.aestronglyMeasurable
      tMeas.aemeasurable).1
    rw [ht]
    exact pInt.smul_measure_nnreal.add_measure nInt.smul_measure_nnreal
  · change ∫ ω, f (T ω) ∂μ = _
    rw [← integral_map tMeas.aemeasurable
      fMeas.aestronglyMeasurable, ht,
      integral_add_measure pInt.smul_measure_nnreal
        nInt.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_map pMeas.aemeasurable fMeas.aestronglyMeasurable,
      integral_map nMeas.aemeasurable fMeas.aestronglyMeasurable]
    change (1/2:ℝ≥0) • (∫ ω, f (a+V ω) ∂μ) +
      (1/2:ℝ≥0) • (∫ ω, f (-a+V ω) ∂μ) = _
    simp [NNReal.smul_def]
    ring

/-!
For the next three results, a partial row sum uses the coordinates in a given finite set. Each coordinate already carries its fixed scalar weight.
-/

section

variable {n : ℕ} (U : Fin n → Ω → ℝ) (x : Fin n → ℝ)
    (meas : ∀ i, Measurable (U i)) (ind : iIndepFun U μ)
    (law : ∀ i, HasLaw (U i)
      (bernoulliMeasure (x i) (-x i) cfFairHalf) μ)

noncomputable def cfPartialRow (s : Finset (Fin n)) : Ω → ℝ :=
  ∑ i ∈ s, U i

include meas

/-!
**Lemma 13.15 · A partial row is measurable.** A finite sum of measurable weighted entries on the same probability space is measurable.

**Proof.** Addition is measurable on the product of two real lines. A finite sum is formed by repeatedly adding measurable functions, beginning with the measurable zero function. □
-/

theorem cfPartialRowMeas (s : Finset (Fin n)) :
    Measurable (cfPartialRow U s) := by
  have pointwise (ω : Ω) : cfPartialRow U s ω = ∑ i ∈ s, U i ω :=
    Finset.sum_apply ω s U
  rw [funext pointwise]
  exact Finset.measurable_sum _ fun i _ => meas i

include ind law

/-!
**Lemma 13.16 · Integrability on a finite row.** Let Uᵢ be independent measurable weighted signs with the fair laws at xᵢ and −xᵢ. If V is their sum over a finite set and f is measurable and real-valued, then f(V) is integrable.

**Proof.** Induct on the finite set. The empty sum is zero, so f(V) is constant on a probability space. At an insertion the new entry is independent of the previous sum, since that sum uses only the other entries. The induction hypothesis applies to the two functions t ↦ f(xᵢ+t) and t ↦ f(−xᵢ+t). The expectation recurrence now gives integrability. □
-/

theorem cfPartialRowIntegral (s : Finset (Fin n))
    (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun ω => f (cfPartialRow U s ω)) μ := by
  classical
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp [cfPartialRow]
  | insert i s hi ih =>
    have hmeas := cfPartialRowMeas U meas s
    have hiDep : IndepFun (U i) (cfPartialRow U s) μ :=
      (ind.indepFun_finsetSum_of_notMem meas hi).symm
    have p := ih (fun t => f (x i+t))
      (hf.comp (measurable_const.add measurable_id))
    have q := ih (fun t => f (-x i+t))
      (hf.comp (measurable_const.add measurable_id))
    have h := (cfSignExpectation (U i) (cfPartialRow U s) (x i) (law i)
      (meas i) hmeas hiDep f hf p q).1
    simpa only [cfPartialRow, Finset.sum_insert hi, Pi.add_apply]
      using h

/-!
**Theorem 13.17 · Second and fourth moments of a sign row.** Under the preceding hypotheses, put H=∑ xᵢ² and K=∑ xᵢ⁴ over the partial row. Its sum V satisfies E V²=H and E V⁴=3H²−2K.

**Proof.** Both identities hold for the zero sum. For an insertion of weight a, average the two polynomial branches. The average of (a+V)² and (−a+V)² is V²+a². The average of the fourth powers is V⁴+6a²V²+a⁴. The preceding lemma justifies integrating every term. Using the old moments, the second moment becomes H+a². The fourth becomes 3H²−2K+6a²H+a⁴, which is 3(H+a²)²−2(K+a⁴), as required. □
-/

theorem cfSignRowMoments (s : Finset (Fin n)) :
    (∫ ω, (cfPartialRow U s ω)^2 ∂μ) = ∑ i ∈ s, (x i)^2 ∧
    (∫ ω, (cfPartialRow U s ω)^4 ∂μ) =
      3*(∑ i ∈ s, (x i)^2)^2 - 2*(∑ i ∈ s, (x i)^4) := by
  classical
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty => simp [cfPartialRow]
  | insert i s hi ih =>
    let V := cfPartialRow U s
    let a := x i
    have hV := cfPartialRowMeas U meas s
    have hInd : IndepFun (U i) V μ :=
      (ind.indepFun_finsetSum_of_notMem meas hi).symm
    have ea (k : ℕ) :
        (∫ ω, (U i ω+V ω)^k ∂μ) =
          ∫ ω, ((a+V ω)^k + (-a+V ω)^k)/2 ∂μ := by
      have fp : Measurable (fun t : ℝ => t^k) := by fun_prop
      have hplus : Integrable (fun ω => (a+V ω)^k) μ :=
        cfPartialRowIntegral U x meas ind law s _
          (fp.comp (measurable_const.add measurable_id))
      have hminus : Integrable (fun ω => (-a+V ω)^k) μ :=
        cfPartialRowIntegral U x meas ind law s _
          (fp.comp (measurable_const.add measurable_id))
      rw [integral_div, integral_add hplus hminus]
      exact (cfSignExpectation (U i) V a (law i) (meas i) hV hInd
        (fun t => t^k) fp hplus hminus).2
    have p2 (ω : Ω) :
        ((a+V ω)^2 + (-a+V ω)^2)/2 = (V ω)^2+a^2 := by ring
    have p4 (ω : Ω) : ((a+V ω)^4 + (-a+V ω)^4)/2 =
        (V ω)^4 + 6*a^2*(V ω)^2 + a^4 := by ring
    have e2 : Integrable (fun ω => (V ω)^2) μ :=
      cfPartialRowIntegral U x meas ind law s
        (fun t => t^2) (by fun_prop)
    have e4 : Integrable (fun ω => (V ω)^4) μ :=
      cfPartialRowIntegral U x meas ind law s
        (fun t => t^4) (by fun_prop)
    have one : μ.real Set.univ = 1 := by simp
    simp only [cfPartialRow, Finset.sum_insert hi, Pi.add_apply]
    constructor
    · change (∫ ω, (U i ω+V ω)^2 ∂μ) = _
      simp_rw [ea 2, p2]
      rw [integral_add e2 (integrable_const _), integral_const, one,
        one_smul, show (∫ ω, (V ω)^2 ∂μ) = _ from ih.1]
      exact add_comm _ _
    · change (∫ ω, (U i ω+V ω)^4 ∂μ) = _
      simp_rw [ea 4, p4]
      have mid : Integrable (fun ω => 6*a^2*(V ω)^2) μ :=
        e2.const_mul (6*a^2)
      have upper : Integrable (fun ω => (V ω)^4 + 6*a^2*(V ω)^2) μ :=
        e4.add mid
      rw [integral_add upper (integrable_const (a^4)),
        integral_add e4 mid,
        integral_const_mul, integral_const,
        one, one_smul, show (∫ ω, (V ω)^4 ∂μ) = _ from ih.2,
        show (∫ ω, (V ω)^2 ∂μ) = _ from ih.1]
      dsimp [a]
      ring

end

/-!
## Negative tilts and two-sided concentration
-/

/-!
**Lemma 13.18 · A quadratic bound for a negative exponential.** For u≥0, exp(−u)≤1−u+u²/2.

**Proof.** The first three nonnegative terms of the exponential series give 1+u+u²/2≤exp(u). The factor 1−u+u²/2 is nonnegative since twice that factor equals 1+(1−u)². Multiply by this factor. The product of the two polynomials is 1+u⁴/4, which is at least one. Division by exp(u)>0 and the reciprocal identity for the exponential give the claim. □
-/

theorem cfNegativeExpQuadratic (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1-u+u^2/2 := by
  have hp : 0 ≤ 1-u+u^2/2 := by nlinarith [sq_nonneg (u-1)]
  have h := mul_le_mul_of_nonneg_left
    (Real.quadratic_le_exp_of_nonneg hu) hp
  have hprod : (1-u+u^2/2)*(1+u+u^2/2) = 1+u^4/4 := by ring
  rw [hprod] at h
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by nlinarith [sq_nonneg (u^2)])

/-!
**Proposition 13.19 · The negative square tilt.** Let Z be measurable on a probability space, with integrable second and fourth powers, E Z²=1 and E Z⁴≤3. For λ≥0, exp(−λZ²) is integrable and has expectation at most exp(−λ+3λ²/2).

**Proof.** The exponential is bounded by one, so it is integrable. Apply the quadratic bound with u=λZ² and integrate the resulting polynomial. The given moments bound its integral by 1−λ+3λ²/2. The tangent inequality exp(w)≥1+w at w=−λ+3λ²/2 gives the exponential form. □
-/

theorem cfNegativeSquareTilt [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (meas : Measurable Z) (moment2 : ∫ ω, (Z ω)^2 ∂μ = 1)
    (moment4 : ∫ ω, (Z ω)^4 ∂μ ≤ 3)
    (int2 : Integrable (fun ω => (Z ω)^2) μ)
    (int4 : Integrable (fun ω => (Z ω)^4) μ)
    (l : ℝ) (hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-(l*(Z ω)^2))) μ ∧
      mgf (fun ω => (Z ω)^2) μ (-l) ≤ Real.exp (-l+3*l^2/2) := by
  let F := fun ω => Real.exp (-(l*(Z ω)^2))
  let G := fun ω => 1 - l*(Z ω)^2 + (l^2/2)*(Z ω)^4
  have bnd (ω) : F ω ≤ 1 := by
    dsimp [F]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hl (sq_nonneg _)))
  have fInt : Integrable F μ := (integrable_const (1:ℝ)).mono'
    (by dsimp [F]; fun_prop) (ae_of_all _ (fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact bnd ω))
  refine ⟨fInt, ?_⟩
  have gInt : Integrable G μ :=
    ((integrable_const (1:ℝ)).sub (int2.const_mul l)).add
      (int4.const_mul (l^2/2))
  have tangent (ω) : F ω ≤ G ω := by
    have z := cfNegativeExpQuadratic (l*(Z ω)^2) (by positivity)
    dsimp [F,G]
    convert z using 1
    ring
  simp only [mgf, neg_mul]
  calc
    _ ≤ ∫ ω, G ω ∂μ := integral_mono fInt gInt tangent
    _ = 1-l+(l^2/2)*(∫ ω, (Z ω)^4 ∂μ) := by
      dsimp [G]
      have one : μ.real Set.univ = 1 := by simp
      have p2 : Integrable (fun ω => l*(Z ω)^2) μ := int2.const_mul l
      have p4 : Integrable (fun ω => (l^2/2)*(Z ω)^4) μ :=
        int4.const_mul _
      have p : Integrable (fun ω => 1-l*(Z ω)^2) μ :=
        (integrable_const (1:ℝ)).sub p2
      rw [integral_add p p4, integral_sub (integrable_const (1:ℝ)) p2,
        integral_const_mul, integral_const_mul, integral_const,
        one, one_smul, moment2, mul_one]
    _ ≤ 1-l+3*l^2/2 := by
      nlinarith [mul_le_mul_of_nonneg_left moment4
        (show 0 ≤ l^2/2 by positivity)]
    _ ≤ _ := by
      have h := Real.add_one_le_exp (-l+3*l^2/2)
      linarith

/-!
**Theorem 13.20 · Independent readings with a negative tilt.** Suppose m independent measurable readings each satisfy the moment and integrability hypotheses of the preceding proposition. If Y is the sum of their squares and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

**Proof.** The squared readings remain independent. For λ≥0, their product of integrable tilted factors has expectation at most exp(m(−λ+3λ²/2)). On the event Y≤m(1−ε), the exponential exp(−λY) is at least exp(−λm(1−ε)). Apply exponential Markov and simplify to get exp(m(−λε+3λ²/2)). Choose λ=ε/3 and evaluate the exponent. □
-/

theorem cfIndependentSignLower {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (moment2 : ∀ i, ∫ ω, (Z i ω)^2 ∂μ = 1)
    (moment4 : ∀ i, ∫ ω, (Z i ω)^4 ∂μ ≤ 3)
    (int2 : ∀ i, Integrable (fun ω => (Z i ω)^2) μ)
    (int4 : ∀ i, Integrable (fun ω => (Z i ω)^4) μ)
    (e : ℝ) (he : 0 < e) :
    μ.real {ω | (∑ i, (Z i ω)^2) ≤ (m:ℝ)*(1-e)} ≤
      Real.exp (-(m:ℝ)*e^2/6) := by
  let X := fun (i : Fin m) ω => (Z i ω)^2
  let Y := ∑ i, X i
  let l : ℝ := e/3
  let b : ℝ := -l+3*l^2/2
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have hX (i) : Measurable (X i) := (meas i).pow_const 2
  have iX : iIndepFun X μ :=
    ind.comp _ (fun _ => measurable_id.pow_const 2)
  have tilted (i : Fin m) :=
    cfNegativeSquareTilt (Z i) (meas i) (moment2 i)
    (moment4 i) (int2 i) (int4 i) l hl
  have eInt (i : Fin m) :
      Integrable (fun ω => Real.exp (-l*X i ω)) μ := by
    simpa only [X, neg_mul] using (tilted i).1
  have total : Integrable (fun ω => Real.exp (-l*Y ω)) μ :=
    iX.integrable_exp_mul_sum hX (fun i _ => eInt i)
  have eachNonneg (i : Fin m) : 0 ≤ mgf (X i) μ (-l) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have prod (s : Finset (Fin m)) :
      (∏ i ∈ s, mgf (X i) μ (-l)) ≤ ∏ _ ∈ s, Real.exp b := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (tilted i).2 ih
        (Finset.prod_nonneg fun j _ => eachNonneg j)
        (Real.exp_pos _).le
  have mgfLe : mgf Y μ (-l) ≤ Real.exp ((m:ℝ)*b) := by
    change mgf (∑ i, X i) μ (-l) ≤ _
    rw [iX.mgf_sum hX, Real.exp_nat_mul]
    simpa using prod Finset.univ
  have evalY (ω : Ω) : Y ω = ∑ i, (Z i ω)^2 :=
    Finset.sum_apply ω Finset.univ X
  simp_rw [← evalY]
  have bound := measure_le_le_exp_mul_mgf ((m:ℝ)*(1-e))
    (neg_nonpos.mpr hl) total
  apply bound.trans
  calc
    _ ≤ Real.exp (l*((m:ℝ)*(1-e)))*Real.exp ((m:ℝ)*b) := by
      rw [neg_neg]
      exact mul_le_mul_of_nonneg_left mgfLe (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b,l]
      ring

/-!
**Corollary 13.21 · The lower tail for fair-sign rows.** Fix a unit coefficient vector x. Let signs be independent within each row, with fair marginal laws, and suppose the row vectors are independent of one another. If Y is the sum of the squared row readings and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

**Proof.** A row reading is a measurable function of its own row, so the readings are independent. Applying the weighted-sign recurrence to each row gives integrable powers and the second and fourth moments of Theorem 13.17. For a unit vector these are one and at most three. Apply Theorem 13.20. □
-/

theorem cfFairSignLower {m n : ℕ} (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i, HasLaw (fun ω => S j ω i)
      (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (e : ℝ) (he : 0 < e) :
    μ.real {ω | (∑ j, (∑ i, x i*S j ω i)^2) ≤ (m:ℝ)*(1-e)} ≤
      Real.exp (-(m:ℝ)*e^2/6) := by
  let W := fun j i ω => x i*S j ω i
  let Z := fun j => cfPartialRow (W j) Finset.univ
  have wMeas (j i) : Measurable (W j i) := (meas j i).const_mul (x i)
  have wInd (j) : iIndepFun (W j) μ := (coord j).comp
    (fun i z => x i*z) (fun i => measurable_const.mul measurable_id)
  have wLaw (j i) :
      HasLaw (W j i) (bernoulliMeasure (x i) (-x i) cfFairHalf) μ :=
    cfWeightedSignLaw _ (law j i) (x i)
  have eZ (j ω) : Z j ω = ∑ i, x i*S j ω i :=
    Finset.sum_apply ω Finset.univ (W j)
  have zMeas (j) : Measurable (Z j) :=
    cfPartialRowMeas (W j) (wMeas j) _
  have zInd : iIndepFun Z μ := by
    have eq : Z = (fun j ω => ∑ i, x i*S j ω i) := by
      funext j ω; exact eZ j ω
    rw [eq]
    exact rows.comp (fun _ v => ∑ i, x i*v i) (fun _ => by fun_prop)
  have zInt (j) (k : ℕ) : Integrable (fun ω => (Z j ω)^k) μ :=
    cfPartialRowIntegral (W j) x (wMeas j) (wInd j) (wLaw j) _
      (fun t => t^k) (by fun_prop)
  have zMom (j) :=
    cfSignRowMoments (W j) x (wMeas j) (wInd j) (wLaw j) Finset.univ
  have zTwo (j) : (∫ ω, (Z j ω)^2 ∂μ) = 1 :=
    (zMom j).1.trans unit
  have zFour (j) : (∫ ω, (Z j ω)^4 ∂μ) ≤ 3 := by
    change ∫ ω, (cfPartialRow (W j) Finset.univ ω)^4 ∂μ ≤ 3
    rw [(zMom j).2, unit]
    have p : 0 ≤ ∑ i, (x i)^4 :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  simpa only [eZ] using cfIndependentSignLower Z zMeas zInd zTwo zFour
    (fun j => zInt j 2) (fun j => zInt j 4) e he

/-!
**Corollary 13.22 · The inclusive two-sided estimate.** In the fair-sign row model, for m>0 and 0<ε<1, the event ε≤|Y/m−1| has probability at most 2 exp(−mε²/8).

**Proof.** The inclusive error event is the union of Y≥m(1+ε) and Y≤m(1−ε), by multiplying by the positive row count. The upper and lower estimates give probabilities at most exp(−mε²/8) and exp(−mε²/6). The latter is at most the former. Apply the union bound. A strict error event is contained in this inclusive event. □
-/

theorem cfFairSignTails {m n : ℕ} (hm : 0 < m)
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i, HasLaw (fun ω => S j ω i)
      (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    let Y := fun ω => ∑ j, (∑ i, x i*S j ω i)^2
    μ.real {ω | e ≤ |Y ω/(m:ℝ)-1|} ≤
      2*Real.exp (-(m:ℝ)*e^2/8) := by
  let Y := fun ω => ∑ j, (∑ i, x i*S j ω i)^2
  have prob : IsProbabilityMeasure μ := rows.isProbabilityMeasure
  have mass : 0 < (m:ℝ) := by exact_mod_cast hm
  have upper := cfFairSignUpper S meas coord rows law x unit e he hlt
  have lower := cfFairSignLower S meas coord rows law x unit e he
  have lo : Real.exp (-(m:ℝ)*e^2/6) ≤ Real.exp (-(m:ℝ)*e^2/8) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg mass.le (sq_nonneg e)]
  have event : {ω | e ≤ |Y ω/(m:ℝ)-1|} =
      {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union,
      abs_eq_max_neg, le_max_iff]
    constructor
    · rintro (h | h)
      · left; rw [mul_comm]; exact (le_div_iff₀ mass).1 (by linarith)
      · right; rw [mul_comm]; exact (div_le_iff₀ mass).1 (by linarith)
    · rintro (h | h)
      · left; rw [mul_comm] at h; linarith [(le_div_iff₀ mass).2 h]
      · right; rw [mul_comm] at h; linarith [(div_le_iff₀ mass).2 h]
  change μ.real {ω | e ≤ |Y ω/(m:ℝ)-1|} ≤ _
  rw [event]
  exact (measureReal_union_le _ _).trans
    ((add_le_add upper (lower.trans lo)).trans (by rw [two_mul]))

/-!
## A uniform guarantee for the sign sketch
-/

section

open Set Module
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

set_option maxHeartbeats 600000

/-!
**Theorem 13.23 · The quarter-net transfer.** Fix a linear isometry Q from a real r-dimensional inner-product space F into the ambient space. If a fixed ambient unit vector fails the strict energy test at tolerance ε/2 with measure at most p, then the event that some vector in F fails the strict relative energy test at tolerance ε has measure at most 9ʳp.

**Proof.** Choose a quarter-net of F before the draw. The zero space has no failure because its energy error is zero. For positive dimension, if no net point fails, the quadratic form of the error operator is bounded by ε/2 on the net. Chapter 12 captures its norm by ε. Cauchy–Schwarz then bounds its quadratic form at v by ε‖v‖². Thus any failure is in the union of the net failures. Each is covered by the fixed-unit-vector bound because Q preserves norm. Add their measures and use the bound 9ʳ on the size of the net. □
-/

theorem cfQuarterNetTransfer {m n : ℕ}
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin n))
    (e : ℝ) (p : ENNReal)
    (cut : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      μ {ω | e/2 < |cfSketchEnergy row u ω - 1|} ≤ p) :
    μ {ω | ∃ v : F, e*‖v‖^2 <
      |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ≤
        (↑(9 ^ finrank ℝ F : ℕ) : ENNReal)*p := by
  classical
  rcases subsingleton_or_nontrivial F with small | large
  · have empty :
        {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} =
          (∅ : Set Ω) := by
      ext ω
      simp [Subsingleton.elim (_ : F) 0, cfSketchEnergy]
    rw [empty, measure_empty]
    exact zero_le
  obtain ⟨s, card, unit, cover⟩ := (cfQuarterNet (E := F))
  let bad : F → Set Ω := fun y => {ω | (e/2)*‖Q y‖^2 <
    |cfSketchEnergy row (Q y) ω - ‖Q y‖^2|}
  have containment : {ω | ∃ v : F, e*‖v‖^2 <
      |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆
        ⋃ y ∈ s, bad y := by
    intro ω hω
    by_contra absent
    have good (y) (hy : y ∈ s) :
        |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2 := by
      apply le_of_not_gt
      intro failure
      exact absent (mem_iUnion₂.mpr ⟨y, hy, failure⟩)
    let T := cfSubspaceError Q row ω
    have tested (y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2 := by
      rw [show T = cfSubspaceError Q row ω from rfl, cfSubspaceEnergy]
      simpa [unit y hy] using good y hy
    have normLe := cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω)
      s unit cover (e/2) tested
    have normLe' : ‖T‖ ≤ e := by linarith
    obtain ⟨v,hv⟩ := hω
    have check :
        |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2 := calc
      _ = |⟪T v,v⟫_ℝ| := by
        rw [show T = cfSubspaceError Q row ω from rfl,
          cfSubspaceEnergy]
      _ ≤ ‖T v‖*‖v‖ :=
        abs_real_inner_le_norm (T v) v
      _ ≤ (‖T‖*‖v‖)*‖v‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ ≤ e*‖v‖^2 := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right normLe' (sq_nonneg _)
    exact (not_lt_of_ge check) hv
  have eventBound (y : F) (hy : y ∈ s) : μ (bad y) ≤ p := by
    have one : ‖Q y‖ = 1 := by simpa using unit y hy
    simpa [bad, unit y hy] using cut (Q y) one
  apply (measure_mono containment).trans
  calc
    μ (⋃ y ∈ s, bad y) ≤ ∑ y ∈ s, μ (bad y) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s, p := Finset.sum_le_sum eventBound
    _ = (s.card : ENNReal)*p := by simp
    _ ≤ (↑(9 ^ finrank ℝ F : ℕ) : ENNReal)*p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card) zero_le

/-!
**Lemma 13.24 · A single direction in Euclidean coordinates.** In the fair-sign row model, for a fixed Euclidean unit vector u, the measure of the strict energy error event ε<|E(u)−1| is at most 2 exp(−mε²/8), when m>0 and 0<ε<1.

**Proof.** The Euclidean inner product with a sign row equals the sum of the coordinate products. The norm identity gives unit coefficient sum of squares. Thus E(u) is Y/m in the inclusive estimate, which contains the strict event. The probability measure is finite, so the bound for the real value of the measure also bounds its extended nonnegative value. □
-/

theorem cfSignUnitVector {m n : ℕ} (hm : 0 < m)
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | e < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|} ≤
      2*ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8)) := by
  have prob : IsProbabilityMeasure μ := rows.isProbabilityMeasure
  have unit : ∑ i, (u i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have energy (ω : Ω) :
      cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω =
        (∑ j, (∑ i, u i * S j ω i)^2)/(m:ℝ) := by
    unfold cfSketchEnergy
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let B : Set Ω := {ω | e < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|}
  let D : Set Ω := {ω | e ≤ |(∑ j, (∑ i, u i * S j ω i)^2)/(m:ℝ)-1|}
  have subset : B ⊆ D := by
    intro ω hω
    exact (show e < |cfSketchEnergy
      (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1| from hω).le.trans_eq
        (by rw [energy])
  have tail : μ.real D ≤ 2*Real.exp (-(m:ℝ)*e^2/8) :=
    cfFairSignTails hm S meas coord rows law
      (fun i => u i) unit e he hlt
  refine (measure_mono subset).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (by positivity)).2 tail

/-!
**Theorem 13.25 · A fair-sign embedding of a fixed subspace.** In the preceding fair-sign model, fix an r-dimensional subspace before the draw. For m>0 and 0<ε<1, the chance that some vector violates the closed relative energy band at tolerance ε is at most 2·9ʳ exp(−mε²/32).

**Proof.** Take a linear isometry Q from an r-dimensional inner-product space onto the chosen subspace. Apply the fixed-direction lemma with ε/2 to each ambient direction used by the quarter-net transfer. Its rate becomes mε²/32. The transfer multiplies the fixed-vector bound by 9ʳ. The uniform event is measurable by Lemma 12.11, since the finite tuple of sign entries in each row is measurable. □
-/

theorem cfSignEmbedding {m n : ℕ} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) (Q v) ω - ‖v‖^2|} ≤
      2 * (↑(9 ^ finrank ℝ F : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/32)) := by
  let p : ENNReal := 2*ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/32))
  have cut (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
      μ {ω | e/2 < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|} ≤ p := by
    have h := cfSignUnitVector hm S meas coord rows law u hu (e/2)
      (by positivity) (by linarith)
    have rate : -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32 := by ring
    rw [rate] at h
    exact h
  refine (cfQuarterNetTransfer Q _ e p cut).trans_eq ?_
  dsimp [p]
  ac_rfl

/-!
**Corollary 13.26 · A logarithmic row count.** With the preceding hypotheses and δ>0, if mε²/32≥r log 9+log(2/δ), the relative energy band fails with probability at most δ.

**Proof.** Set t=mε²/32 and exponentiate the row condition. It gives 9ʳ(2/δ)≤exp(t). Multiplying by δ exp(−t) and cancelling the exponentials bounds the probability estimate by δ. □
-/

theorem cfSignEmbeddingBudget {m n : ℕ} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) (δ : ℝ) (hδ : 0 < δ)
    (budget : (finrank ℝ F : ℝ)*Real.log 9 + Real.log (2/δ) ≤
      (m:ℝ)*e^2/32) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) (Q v) ω - ‖v‖^2|} ≤
      ENNReal.ofReal δ := by
  refine (cfSignEmbedding hm Q S meas coord rows law e he hlt).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let k := finrank ℝ F
  let t := (m:ℝ)*e^2/32
  have ratio : (9:ℝ)^k*(2/δ) ≤ Real.exp t := by
    have expBudget := Real.exp_le_exp.mpr budget
    rw [Real.exp_add, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<9),
      Real.exp_log (div_pos (by norm_num) hδ)] at expBudget
    exact expBudget
  have opp : -(m:ℝ)*e^2/32 = -t := by dsimp [t]; ring
  push_cast
  rw [opp]
  calc
    2*9^k*Real.exp (-t) = (9^k*(2/δ))*Real.exp (-t)*δ := by
      field_simp [hδ.ne']
    _ ≤ Real.exp t * Real.exp (-t) * δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ratio (Real.exp_pos _).le) hδ.le
    _ = δ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-!
**Corollary 13.27 · The eight-dimensional budget.** For a fixed eight-dimensional subspace, 3316 independent fair-sign rows suffice for tolerance one half and failure probability at most one sixteenth.

**Proof.** Here the logarithmic requirement is 8 log 9+log 32. Because 9<2⁴ and 32=2⁵, it is at most 37 log 2. The first four terms of the exponential series at 7/10 sum to more than 2. The other terms are nonnegative, so log 2<7/10. The sufficient number of rows is at most 128·37·7/10=3315.2 before rounding. Hence 3316 satisfies the bound, and the preceding corollary gives the probability claim. □
-/

theorem cfSign3316 {n : ℕ} (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (dimension : finrank ℝ F = 8)
    (S : Fin 3316 → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i)
        (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    μ {ω | ∃ v : F, (1/2:ℝ)*‖v‖^2 < |cfSketchEnergy
      (fun j ω => WithLp.toLp 2 (S j ω)) (Q v) ω - ‖v‖^2|} ≤
      ENNReal.ofReal (1/16) := by
  apply cfSignEmbeddingBudget (by norm_num) Q S meas coord rows law
    (1/2) (by norm_num) (by norm_num) (1/16) (by norm_num)
  have expGt : (2:ℝ) < Real.exp (7/10) := calc
    _ < ∑ i ∈ Finset.range 4, (7/10:ℝ)^i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by norm_num) 4
  have logTwo : Real.log 2 < (7/10:ℝ) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 expGt
  have logNine : Real.log 9 ≤ 4*Real.log 2 := by
    have h : Real.log 9 ≤ Real.log ((2:ℝ)^4) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h
  have log32 : Real.log ((2:ℝ)/(1/16)) = 5*Real.log 2 := by
    rw [show (2:ℝ)/(1/16) = 2^5 by norm_num, Real.log_pow]
    norm_num
  rw [dimension, log32]
  norm_num
  linarith

end

end

/-!
## A tie that changes the risk by a factor of nearly four

Consider the unnormalized vector (1,1) and twelve independent sign rows. The expected energy of a row is two. Its actual energy is four if the signs agree and zero otherwise. Among the four possible rows, two lead to each value. The mean energy is at most one exactly when there are at most three matching rows.

There are two ways to record an adverse outcome. If equality counts, the first four binomial counts are 1, 12, 66 and 220. Their sum gives probability 299/4096. With a strict inequality the last term disappears. The probability falls to 79/4096. The difference is larger than the second probability itself. A change of inequality that costs nothing for a continuous random variable can dominate the error report for a finite sketch.

The computation in Binary.twelve starts with all four row choices. It combines outcomes of the same energy before recursing on the number of rows left. The experiment distributed with the book instead carries the full histogram of partial energies forward. The two calculations agree, down to the mass on the boundary.

Try one more input, (3,4). The two energies are one and forty-nine. If k of the twelve rows agree, the total is 12+48k. Half the expected total is 150. The inequality permits k at most two and there is no tie. What feature of a proposed input makes an equality event possible at a given sample count?

# 14. Spread the mass before taking samples

Applying a dense sign matrix to n entries for one right-hand side takes mn signed additions up to lower order terms. Suppose instead that n is a power of two. We can mix the entries by an orthogonal transform with about n log₂ n additions and sample some of the resulting coordinates. The output distribution is different. In particular the mixed entries are linked by an exact energy identity. The independent-row proof of Chapter 13 cannot be reused for the entire transform.

**Figure 14 · Mixing before sampling.** The diagonal sign matrix randomizes the input before a fast orthogonal transform. Only a subset of output coordinates survives.

## The normalized Hadamard transform

Start with the one by one matrix containing one. Given an orthogonal H of order k, form a matrix of order 2k with top blocks H,H and bottom blocks H,−H, then divide by √2. Denote the result after iterating by Hₙ. On an input composed of two halves, transform each half and combine their outputs by sums and differences. The two outputs of one such combination before scaling are a+b and a−b.

The sum of their squares is twice the incoming energy. Consequently each normalized stage is orthogonal. By induction all entries have magnitude 1/√n. At each stage the n/2 pairs require one addition and one subtraction per pair. There are log₂ n stages. The identical scalar normalizations can be postponed to the end in exact arithmetic. In floating point arithmetic the decision also depends on possible overflow.
-/

def cfButterfly (a b : Int) := (a+b,a-b)

/-!

**Lemma 14.1 · Energy and inversion.** The two outputs of one unnormalized pair transformation have twice the incoming energy. Applying the operation a second time gives twice each original coordinate.

**Proof.** Adding the two output squares cancels the mixed terms. Adding the outputs themselves gives twice a and subtracting gives twice b. Scaling each operation by 1/√2 therefore makes the pair transformation its own inverse.
-/

theorem cfPairStage (a b : Int) :
    let p := cfButterfly a b
    p.1^2+p.2^2 = 2*(a^2+b^2) ∧
    cfButterfly p.1 p.2 = (2*a,2*b) := by
  simp only [cfButterfly,Prod.mk.injEq]
  grind

def cfStages : Nat → Nat
  | 0 => 0
  | k+1 => 2*cfStages k+2^(k+1)

/-!

**Exercise 14.2 · Count additions exactly.** For n equal to 2 raised to k, let C(k) count all the additions and subtractions performed by the complete recursion, with C(0) zero. Derive a closed formula and evaluate it for n equal to 1024.

**Solution.** Two smaller transforms account for 2C(k) operations when the next order is doubled. The additional stage costs 2 raised to k+1. Induction gives k times 2 raised to k. For n equal to 1024 we pay 10240 additions or subtractions, excluding normalization and data movement.
-/

theorem cfStageCost (k : Nat) :
    cfStages k = k*2^k ∧ cfStages 10 = 10240 := by
  constructor
  · induction k with
    | zero => decide
    | succ k ih =>
      rw [cfStages,ih,Nat.pow_succ]
      grind
  · decide

/-!
## Why a sign diagonal goes first

The first row of Hₙ has identical entries. A constant unit input therefore maps to the first coordinate vector, because the first output already accounts for the entire norm. Uniformly sampling rows after this deterministic mixing can still miss the whole signal. Choose an independent random diagonal D of fair signs before applying Hₙ. For a fixed unit vector x and a specified row i, √n times the i-th coordinate of HₙDx is a signed sum with coefficient squares summing to one. Lemma 14.5 gives the resulting tail bound. This argument would fail if D were applied after Hₙ, since such a final sign change leaves all magnitudes unchanged.

For a fixed n by r orthonormal matrix Q, put W = HₙDQ. Apply the linear tail estimate to each of the nr entries. With probability at least 1−γ, all entries squared are at most 2 log(2nr/γ)/n. The squared length of each row is then at most 2r log(2nr/γ)/n. This simple flattening of row lengths comes from a scalar union bound. We have used no independence between the nr events.

**Proposition 14.3 · From entries to a row.** If a row of r squared entries has each scaled entry bounded by B, its scaled row energy is at most rB. Thus a simultaneous entry event suffices for a row bound without further probability loss.

**Proof.** Multiply all entries by the common positive denominator first. Sum the r individual bounds on this event using the energy comparison in Chapter 4.
-/

theorem cfMixedRow (xs : List Nat) (B r : Nat)
    (h : ∀ x ∈ xs, x ≤ B) (g : xs.length = r) :
    cfEnergy xs ≤ r*B := by
  rw [← g]
  exact cfEnergyBound xs B h

/-!
## What limits a row?

Since W still has orthonormal columns, every row has squared length at most one. Proposition 14.12 proves the cap by applying the matrix to the transpose of the row. The sum of the squared row lengths is r, obtained by summing the unit column energies. Their average is r/n. For any chosen failure level γ the preceding argument controls the worst row by a logarithmic multiple of that average, capped by one. A large dimension or very small γ may make the deterministic cap more informative.

**Exercise 14.4 · An exactly flat family.** Take a subspace generated by r distinct coordinate axes. Compute every row energy of HₙDQ exactly for this Q, and compare with the all-ones input in the absence of D.

**Solution.** Multiplication by Q selects r columns of the signed Hadamard matrix. Every surviving entry has square 1/n, so every row has energy r/n. The random signs have no effect on this conclusion. For the constant direction without D one output row instead has energy one while the remaining rows have zero. In scaled units of 1/n the two energy lists at n equal to eight and rank one have identical sums and very different peaks.
-/

theorem cfPeak :
    cfEnergy [1,1,1,1,1,1,1,1] = cfEnergy [8,0,0,0,0,0,0,0] ∧
    1 < 8 := by
  decide

/-!
## A probability bound for the actual mixed matrix

Use one diagonal of independent fair real signs for all the entries. Set Wᵢⱼ to the sum over k of Hᵢₖ sₖ Qₖⱼ. The general estimates below assume a flat matrix H and unit columns of Q. Those are the only facts from the Hadamard construction needed by the probability argument.
-/

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n r : ℕ} (S : Fin n → Ω → ℝ)

noncomputable def cfMixedEntry (H : Fin n → Fin n → ℝ)
    (Q : Fin n → Fin r → ℝ) (i : Fin n) (j : Fin r) (ω : Ω) : ℝ :=
  ∑ k, H i k * (S k ω * Q k j)

variable (meas : ∀ k, Measurable (S k)) (ind : iIndepFun S μ)
    (law : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (flat : ∀ i k, (H i k)^2 = 1 / (n : ℝ))
    (unit : ∀ j, ∑ k, (Q k j)^2 = 1)

include meas ind law flat unit

/-!
**Lemma 14.5 · Control one mixed entry.** For n>0 let H be a flat real matrix of order n, so that every entry has square 1/n. Let Q have unit columns. For one row i and column j, the probability that nWᵢⱼ² exceeds a² is at most 2 exp(−a²/2) for a>0.

**Proof.** Put xₖ=√n HᵢₖQₖⱼ. Flatness gives xₖ²=Qₖⱼ², so the coefficient squares sum to one. The variable Y=√n Wᵢⱼ is the signed sum with these coefficients. If nWᵢⱼ²>a², then either Y≥a or Y≤−a. Apply the two one-sided bounds of Corollary 13.8 and add them. Equality at either boundary is allowed in the bounding events. □
-/

theorem cfMixEntryTail (hn : 0 < n) (i : Fin n) (j : Fin r)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ 2 * Real.exp (-(a^2) / 2) := by
  have : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let d := Real.sqrt (n : ℝ)
  let x := fun k => d * H i k * Q k j
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have dsq : d^2 = (n : ℝ) := Real.sq_sqrt npos.le
  have xsq (k : Fin n) : (x k)^2 = (Q k j)^2 := by
    simp only [x, mul_pow, dsq, flat]
    field_simp
  have xunit : ∑ k, (x k)^2 = 1 := by
    simp_rw [xsq]
    exact unit j
  let Y := fun ω => ∑ k, x k * S k ω
  have y_eq (ω : Ω) : Y ω = d * cfMixedEntry S H Q i j ω := by
    unfold cfMixedEntry
    simp only [Y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by dsimp [x]; ring
  have y_sq (ω : Ω) :
      (Y ω)^2 = (n : ℝ) * (cfMixedEntry S H Q i j ω)^2 := by
    rw [y_eq, mul_pow, dsq]
  let U : Set Ω := {ω | a ≤ Y ω}
  let L : Set Ω := {ω | Y ω ≤ -a}
  have sub : {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} ⊆
      U ∪ L := by
    intro ω hw
    change a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2 at hw
    rw [← y_sq] at hw
    by_contra outside
    have hU : Y ω < a := lt_of_not_ge fun h => outside (Or.inl h)
    have hL : -a < Y ω := lt_of_not_ge fun h => outside (Or.inr h)
    have habs : |Y ω| < a := abs_lt.mpr ⟨hL, hU⟩
    have hs := (sq_lt_sq₀ (abs_nonneg _) ha.le).2 habs
    rw [sq_abs] at hs
    exact (not_lt_of_ge hw.le) hs
  obtain ⟨hu, hl⟩ := C26.cfSignLinearTails S meas ind law x xunit a ha
  calc
    _ ≤ μ.real (U ∪ L) := measureReal_mono sub
    _ ≤ μ.real U + μ.real L := measureReal_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add hu hl

/-!
**Proposition 14.6 · Control all entries on one draw.** In the model of Lemma 14.5 with r columns, the probability that at least one scaled square exceeds a² is at most 2nr exp(−a²/2).

**Proof.** Index the individual entry events by the nr ordered row and column pairs. Finite subadditivity bounds the measure of their union by the sum of their measures. Insert Lemma 14.5 for each. The same diagonal is used for every entry. □
-/

theorem cfMixAllEntries (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ (2 * n * r : ℝ) * Real.exp (-(a^2) / 2) := by
  have : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let E (p : Fin n × Fin r) : Set Ω :=
    {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q p.1 p.2 ω)^2}
  have eql :
      {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} =
        ⋃ p, E p := by
    ext ω
    simp [E]
  rw [eql]
  calc
    _ ≤ ∑ p, μ.real (E p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin n × Fin r, 2 * Real.exp (-(a^2) / 2) := by
      exact Finset.sum_le_sum fun p _ =>
        cfMixEntryTail S meas ind law H Q flat unit hn p.1 p.2 a ha
    _ = _ := by simp [Fintype.card_prod]; ring

/-!
**Theorem 14.7 · The largest mixed row.** If n,r>0 and 0<γ<1, the probability that any scaled row energy n∑ⱼWᵢⱼ² exceeds 2r log(2nr/γ) is at most γ.

**Proof.** Set a=√(2 log(2nr/γ)). The logarithm is positive because 2nr/γ>1. If every scaled square is at most a², summing its r terms bounds each scaled row energy by ra². Thus any row failure implies an entry failure. Substitute a² in Proposition 14.6 to obtain exp(−a²/2)=γ/(2nr). The entry bound becomes γ. □
-/

theorem cfMixRowBudget (hn : 0 < n) (hr : 0 < r) (γ : ℝ) (hg : 0 < γ)
    (hg1 : γ < 1) :
    μ.real {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) <
      (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ≤ γ := by
  have : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have rpos : (0 : ℝ) < r := by exact_mod_cast hr
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let N : ℝ := 2 * n * r
  have Npos : 0 < N := by dsimp [N]; positivity
  have hN : 1 < N / γ := by
    rw [lt_div_iff₀ hg, one_mul]
    have : (2 : ℝ) ≤ N := calc
      2 = 2 * 1 * 1 := by ring
      _ ≤ N := by dsimp [N]; gcongr
    linarith
  let a := Real.sqrt (2 * Real.log (N / γ))
  have log_pos := Real.log_pos hN
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha_sq : a^2 = 2 * Real.log (N / γ) :=
    Real.sq_sqrt (by positivity)
  have sub : {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) <
                  (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ⊆
      {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} := by
    intro ω hw
    obtain ⟨i, hi⟩ := hw
    by_contra h
    have each (j : Fin r) :
        (n : ℝ) * (cfMixedEntry S H Q i j ω)^2 ≤ a^2 :=
      le_of_not_gt fun hj => h ⟨i, j, hj⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => each j)
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ha_sq] at hsum
    apply (not_lt_of_ge _) hi
    dsimp [N] at hsum
    simpa [mul_assoc, mul_left_comm] using hsum
  have Htail := cfMixAllEntries S meas ind law H Q flat unit hn a ha
  have exp_eq : Real.exp (-(a^2) / 2) = (N / γ)⁻¹ := by
    have exponent : -(2 * Real.log (N / γ)) / 2 =
        -Real.log (N / γ) := by ring
    rw [ha_sq, exponent, Real.exp_neg, Real.exp_log (div_pos Npos hg)]
  refine (measureReal_mono sub).trans (Htail.trans_eq ?_)
  change N * _ = γ
  rw [exp_eq]
  field_simp

end

/-!
## Orthogonality and the row energy identity

Now assume H has orthonormal columns. The sign law implies that multiplying by the diagonal preserves column inner products on a single event of probability one. Once the mixed columns are orthonormal, each row may be large only at the expense of the others.
-/

section

variable {n r : ℕ}

/-!
**Lemma 14.8 · The support of a fair sign.** A real random variable with the fair two-point law at 1 and −1 has square one almost surely.

**Proof.** Apply the law to the measurable event on which the square differs from one. Neither atom belongs to this event, so its measure is zero. □
-/

theorem cfMixSignsSquare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Ω → ℝ)
    (law : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    ∀ᵐ ω ∂μ, (S ω)^2 = 1 := by
  classical
  have sq_meas : Measurable (fun x : ℝ => x^2) :=
    measurable_id.pow_const 2
  have good : MeasurableSet {x : ℝ | x^2 = 1} :=
    measurableSet_eq_fun sq_meas measurable_const
  apply (law.ae_iff (measurableSet_setOfPred.1 good)).2
  rw [ae_iff]
  change bernoulliMeasure (1 : ℝ) (-1) cfFairHalf
    {x : ℝ | x^2 = 1}ᶜ = 0
  rw [bernoulliMeasure_apply _ good.compl]
  norm_num

/-!
**Proposition 14.9 · Preserve all column inner products.** Let the columns of H be orthonormal and let every sign sₖ satisfy sₖ²=1. The column Gram matrix of H D Q is the column Gram matrix of Q. The claim holds for any real input matrix Q.

**Proof.** Expand the two sums in the inner product of mixed columns a and b. Sum first over the output coordinate i. The term indexed by k and l is multiplied by the inner product of columns k and l of H. This factor is zero for k≠l and one for k=l. In the surviving terms the two factors sₖ multiply to one. The remaining sum is the inner product of columns a and b of Q. □
-/

theorem cfMixGram (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (s : Fin n → ℝ) (sign : ∀ k, (s k)^2 = 1)
    (orth : ∀ a b : Fin n, ∑ i, H i a * H i b = if a = b then 1 else 0)
    (a b : Fin r) :
    let W := fun i j => ∑ k, H i k * (s k * Q k j)
    ∑ i, W i a * W i b = ∑ k, Q k a * Q k b := by
  let q := fun (k : Fin n) (j : Fin r) => s k * Q k j
  change ∑ i, (∑ k, H i k * q k a) * (∑ k, H i k * q k b) = _
  calc
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (q k a * q l b) * (H i k * H i l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k : Fin n, ∑ l : Fin n, (q k a * q l b) *
        (if k = l then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.mul_sum, orth k l]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · have diag : (if k = k then (1 : ℝ) else 0) = 1 := by simp
        rw [diag, mul_one]
        change (s k * Q k a) * (s k * Q k b) = _
        calc
          _ = (s k)^2 * (Q k a * Q k b) := by ring
          _ = _ := by rw [sign, one_mul]
      · intro l _ hl
        simp [Ne.symm hl]
      · simp

/-!
**Corollary 14.10 · Isometry on the same random draw.** If every diagonal entry has the fair sign law and H has orthonormal columns, the mixed column Gram matrix equals the original one almost surely.

**Proof.** By Lemma 14.8 a given coordinate is square-one outside a null event. There are only finitely many coordinates, so all signs are square-one outside the union of those null events. Apply Proposition 14.9 on this common event. □
-/

theorem cfMixGramAE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Fin n → Ω → ℝ)
    (law : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin n,
      ∑ i, H i a * H i b = if a = b then 1 else 0) :
    ∀ᵐ ω ∂μ, ∀ a b : Fin r,
      (∑ i, (∑ k, H i k * (S k ω * Q k a)) *
            (∑ k, H i k * (S k ω * Q k b))) = ∑ k, Q k a * Q k b := by
  have squares : ∀ᵐ ω ∂μ, ∀ k, (S k ω)^2 = 1 :=
    ae_all_iff.2 fun k => cfMixSignsSquare (S k) (law k)
  filter_upwards [squares] with ω sign a b
  exact cfMixGram H Q (fun k => S k ω) sign orth a b

/-!
**Lemma 14.11 · The sum of squared readings.** If W has orthonormal columns, the sum of the squares of its readings on any real vector v equals the sum of the squares of the coordinates of v.

**Proof.** Expand the square of each row reading and sum first over the rows. The coefficient of vₐvᵦ is the inner product of columns a and b, which is zero for distinct columns and one for identical columns. Only the squared coordinates remain.
-/

theorem cfSampleFrameEnergy {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (v : Fin r → ℝ) :
    ∑ i, (∑ j, W i j * v j)^2 = ∑ j, (v j)^2 := by
  classical
  calc
    _ = ∑ k : Fin n, ∑ a : Fin r, ∑ b : Fin r,
        (v a * v b) * (W k a * W k b) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : Fin r, ∑ b : Fin r, (v a * v b) *
        (if a = b then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.mul_sum, orth a b]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp [sq]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

/-!
**Proposition 14.12 · A deterministic cap.** Every row of a real matrix with orthonormal columns has squared length at most one.

**Proof.** Let v be row i of W and let E be its squared length. Put p=Wv. Expand the squared length of p and first sum over output coordinates. The resulting inner products of columns of W are zero off the diagonal and one on it, so the squared length of p equals E. But pᵢ=E and its square is one nonnegative term of the full squared length. Hence E²≤E. If E>1 then E(E−1)>0, a contradiction. □
-/

theorem cfMixRowCap (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : ∑ j, (W i j)^2 ≤ 1 := by
  classical
  let v := W i
  let E := ∑ j : Fin r, (v j)^2
  let p := fun k : Fin n => ∑ a : Fin r, v a * W k a
  have p_energy : ∑ k, (p k)^2 = E := by
    simpa only [p, E, mul_comm] using cfSampleFrameEnergy W orth v
  have self : p i = E :=
    Finset.sum_congr rfl (fun j _ => by simp [sq, v])
  have hsquare : E^2 ≤ E := by
    calc
      _ = (p i)^2 := by rw [self]
      _ ≤ ∑ k : Fin n, (p k)^2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (p k))
          (Finset.mem_univ i)
      _ = _ := p_energy
  by_contra h
  have hE : 1 < E := lt_of_not_ge h
  have hmul := mul_pos (show 0 < E by linarith)
    (show 0 < E - 1 by linarith)
  nlinarith

/-!
**Corollary 14.13 · How much energy is available.** If W has r unit columns, the sum of the squared lengths of its rows is r.

**Proof.** The total of the same finite array of squared entries can be summed by column. Every column contributes one. □
-/

theorem cfMixTotalEnergy (W : Fin n → Fin r → ℝ)
    (unit : ∀ j, ∑ i, (W i j)^2 = 1) :
    ∑ i, ∑ j, (W i j)^2 = (r : ℝ) := by
  rw [Finset.sum_comm]
  simp_rw [unit]
  simp

/-!
**Proposition 14.14 · Coordinate columns have constant row energy.** Let H have order n and every entry square 1/n. Select r distinct coordinate columns and multiply each selected column by a sign with square one. For every row the squared length is r/n.

**Proof.** Each selected entry has square 1/n, since its sign disappears under squaring. Sum these r identical terms. □
-/

theorem cfMixCoordinateFlat (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1 / (n : ℝ)) (pick : Fin r ↪ Fin n)
    (s : Fin n → ℝ) (sign : ∀ j, (s j)^2 = 1) (i : Fin n) :
    ∑ j, (H i (pick j) * s (pick j))^2 = (r : ℝ) / n := by
  calc
    _ = ∑ _ : Fin r, (1 : ℝ) / n := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, flat, sign, mul_one]
    _ = _ := by simp [div_eq_mul_inv]

end

/-!
# 15. A complete transform followed by a short read

After HₙD mixes the columns of Q, choose m rows independently and uniformly with replacement. Repeated rows are repeated observations. Scale each selected row by √(n/m). This is the version of the subsampled randomized Hadamard transform used here. The choice with replacement specifies which variables are independent.

Write W=HₙDQ, and write wᵢ for the transpose of its i-th row. Chapter 14 shows that W has orthonormal columns almost surely. We will bound the largest row before sampling. We will then hold W fixed for the conditional probability estimate and put the two stages together.

## Two elementary checks
-/

/-!
**Lemma 15.1 · A linear functional on a coarse net.** Suppose u,v are nonnegative reals and u−v≤u/2. Then u²≤4v². For a row reading, u is the row norm and v is the absolute reading in the chosen nearby direction.

**Proof.** The supplied estimate gives u ≤ 2v. Square the inequality on nonnegative numbers. In the application u is the row length and v comes from the unit vector approximating its direction.
-/

theorem cfLinearNet (u v : ℝ) (hu : 0 ≤ u) (h : u-v ≤ u/2) :
    u^2 ≤ 4*v^2 := by
  have hle : u ≤ 2*v := by linarith
  have hsq := (sq_le_sq₀ hu (hu.trans hle)).2 hle
  nlinarith

/-!
**Exercise 15.2 · Catch a missing factor.** Let W have one column with four entries all equal to 1/2. For a positive number m of reads with replacement, compute the squared sketch norm on the unit coefficient 1, first with √(4/m) and then with √(1/m).

**Solution.** Each reading is 1/2 regardless of its index. With scale √(c/m) its square is c/(4m). Summing m copies gives c/4. The two norms squared are therefore one and one quarter.
-/

theorem cfNormalization {m : ℕ} (hm : 0 < m) (pick : Fin m → Fin 4) :
    let row : Fin 4 → ℝ := fun _ => 1/2
    (∑ k, (Real.sqrt (4/(m:ℝ)) * row (pick k))^2) = 1 ∧
    (∑ k, (Real.sqrt (1/(m:ℝ)) * row (pick k))^2) = 1/4 := by
  have mh : 0 < (m:ℝ) := by exact_mod_cast hm
  have constant (c : ℝ) (hc : 0 ≤ c) :
      (∑ _k : Fin m, (Real.sqrt (c/(m:ℝ)) * (1/2))^2) = c/4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_pow, Real.sq_sqrt (div_nonneg hc mh.le)]
    field_simp
    ring
  exact ⟨by simpa using constant 4 (by norm_num), constant 1 (by
    norm_num)⟩

/-!
**Proposition 15.3 · A conditional count.** Among q first-stage labels and t continuations per label, suppose h first-stage labels are bad. For each remaining label at most b of its continuations fail. The total count is at most ht+(q−h)b, which is at most ht+qb.

**Proof.** Split the finite sum of failure counts into the bad labels and their complement. Every count in the first group is at most t since it counts a subset of the t continuations. In the other group use the assumed bound b. The group sizes are h and q−h. Finally q−h≤q, so replacing it by q can only increase the budget.
-/

theorem cfConditional {q t : ℕ} (bad : Finset (Fin q)) (b : ℕ)
    (F : Fin q → Finset (Fin t)) (good : ∀ i ∉ bad, (F i).card ≤ b) :
    (∑ i, (F i).card) ≤ bad.card*t+(q-bad.card)*b ∧
      bad.card*t+(q-bad.card)*b ≤ bad.card*t+q*b := by
  classical
  have hsub : bad ⊆ Finset.univ := Finset.subset_univ _
  have bad_sum : (∑ i ∈ bad, (F i).card) ≤ bad.card*t := by
    calc
      _ ≤ ∑ _i ∈ bad, t := Finset.sum_le_sum fun i _ => by
        simpa using Finset.card_le_univ (F i)
      _ = _ := by simp
  have good_sum : (∑ i ∈ Finset.univ \ bad, (F i).card) ≤
      (q-bad.card)*b := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ \ bad, b :=
        Finset.sum_le_sum fun i hi => good i (Finset.mem_sdiff.mp hi).2
      _ = _ := by simp [Finset.card_sdiff_of_subset hsub]
  constructor
  · rw [← Finset.sum_sdiff hsub, add_comm]
    exact add_le_add bad_sum good_sum
  · gcongr
    exact Nat.sub_le _ _

/-!
**Exercise 15.4 · Compare two confidence budgets.** For γ=β=1/100 compute γ+(1−γ)β and compare it with 1/50.

**Solution.** The first term is 100/10000. The other is 99/10000. Their sum is 199/10000, one ten-thousandth below 1/50.
-/

theorem cfTwoFailures :
    (1/100:ℝ)+(1-(1/100:ℝ))*(1/100:ℝ) = 199/10000 ∧
      (199/10000:ℝ) < 1/50 := by
  norm_num

/-!
## Control the largest mixed row

The half-radius net will be used for a linear functional. Its geometry gives a sharper constant than the coarse inequality of Lemma 15.1.
-/

/-!
**Lemma 15.5 · The scale of the largest row.** If W has n>0 rows and r orthonormal columns, a row attains the maximum squared length. Write B for n times this maximum. Then r≤B≤n.

**Proof.** Choose a maximizing index from the nonempty finite row set. By Corollary 14.13 all row energies sum to r. Replacing each term by their maximum bounds the sum by B. Proposition 14.12 bounds the maximum by one, giving B≤n.
-/

theorem cfSampleMaximumNormalizedRow {n r : ℕ} (hn : 0 < n)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
      :
    ∃ i : Fin n, (∀ k : Fin n, (∑ j, (W k j)^2) ≤ ∑ j, (W i j)^2) ∧
      (r:ℝ) ≤ (n:ℝ)*∑ j, (W i j)^2 ∧ (n:ℝ)*∑ j, (W i j)^2 ≤ n := by
  let energy := fun i => ∑ j, (W i j)^2
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩,
    Finset.mem_univ _⟩
  obtain ⟨i, _, maximal⟩ := Finset.exists_max_image Finset.univ energy
    nonempty
  refine ⟨i, fun k => maximal k (Finset.mem_univ _), ?_, ?_⟩
  · have columns (j : Fin r) : ∑ i, (W i j)^2 = 1 := by
      simpa [sq] using orth j j
    calc
      _ = ∑ k, energy k := (C26.cfMixTotalEnergy W columns).symm
      _ ≤ ∑ _ : Fin n, energy i := Finset.sum_le_sum maximal
      _ = _ := by simp [energy]
  · have cap := C26.cfMixRowCap W orth i
    simpa only [mul_one] using mul_le_mul_of_nonneg_left cap
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)

section

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-!
**Corollary 15.6 · A half-net of controlled size.** In an r-dimensional real normed space a half-net on the unit sphere exists with at most 5ʳ members.

**Proof.** Use ρ=1/2 in Proposition 12.6. The packing factor 1+2/ρ becomes five.
-/

theorem cfHalfNet :
    ∃ s : Finset E, s.card ≤ 5 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2 := by
  apply cfRadiusNet (1/2) (by norm_num)
  norm_num

end

section

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-!
**Lemma 15.7 · A nearby unit vector.** If x and y are unit vectors in a real inner-product space and d(x,y)≤1/2, then ⟨x,y⟩≥7/8.

**Proof.** Expand the squared norm of x−y as 2−2⟨x,y⟩. Distance is nonnegative, so the squared distance is at most 1/4. Rearrange.
-/

theorem cfSampleUnitInner (x y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (near : dist x y ≤ 1/2) : 7/8 ≤ ⟪x,y⟫_ℝ := by
  have h := norm_sub_sq_real x y
  rw [hx, hy] at h
  rw [dist_eq_norm] at near
  have hsq := (sq_le_sq₀ (norm_nonneg (x-y)) (by norm_num)).2 near
  nlinarith

/-!
**Proposition 15.8 · Capture a row by one reading.** For each nonzero vector w and each half-net on the unit sphere, a member y has 49‖w‖²≤64⟨w,y⟩².

**Proof.** Normalize w to x=w/‖w‖ and choose a net member within distance 1/2. Apply the preceding lemma, rescale by the positive norm of w, and square the nonnegative comparison.
-/

theorem cfSampleHalfCapture (v : F) (hv : v ≠ 0) (s : Finset F)
    (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2) :
    ∃ y ∈ s, 49 * ‖v‖^2 ≤ 64 * ⟪v,y⟫_ℝ^2 := by
  let x := NormedSpace.normalize v
  have hx : ‖x‖ = 1 := NormedSpace.norm_normalize hv
  obtain ⟨y, hy, hxy⟩ := cover x hx
  refine ⟨y, hy, ?_⟩
  have h := cfSampleUnitInner x y hx (unit y hy) hxy
  have scale : ‖v‖ • x = v := NormedSpace.norm_smul_normalize v
  have inner_scale : ⟪v,y⟫_ℝ = ‖v‖ * ⟪x,y⟫_ℝ := by
    conv_lhs => rw [← scale]
    rw [real_inner_smul_left]
  rw [inner_scale]
  have lower : (7/8)*‖v‖ ≤ ‖v‖ * ⟪x,y⟫_ℝ := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right h
      (norm_nonneg v)
  have left_nonneg : 0 ≤ (7/8:ℝ)*‖v‖ := by positivity
  have hs := (sq_le_sq₀ left_nonneg (left_nonneg.trans lower)).2 lower
  nlinarith

/-!
**Example 15.9 · Equality for a pair.** In five dimensions there are two unit vectors at distance 1/2 whose inner product is 7/8.

**Proof.** Take x=(1,0,0,0,0) and y=(7,3,2,1,1)/8. The sum of the squared numerators of y is 64, and the first coordinate gives the inner product. The distance squared is 2−2·7/8=1/4. The nonnegative distance is 1/2.
-/

theorem cfSampleHalfCaptureSharp :
    ∃ x y : EuclideanSpace ℝ (Fin 5),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ dist x y = 1/2 ∧ ⟪x,y⟫_ℝ = 7/8 := by
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i => if i = 0
    then 1 else 0)
  let y : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (fun i =>
      if i = 0 then 7/8 else if i = 1 then 3/8 else if i = 2 then 2/8
        else 1/8)
  have hx : ‖x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg x) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [x, Fin.sum_univ_succ]
  have hy : ‖y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg y) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_succ]
  have hin : ⟪x,y⟫_ℝ = 7/8 := by
    rw [PiLp.inner_apply]
    norm_num [x, y, Fin.sum_univ_succ]
  refine ⟨x, y, hx, hy, ?_, hin⟩
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg (x-y)) (by norm_num)).1
  rw [norm_sub_sq_real, hx, hy, hin]
  norm_num

end

section

open Set Metric Module
open scoped InnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
**Theorem 15.10 · A directional bound for all mixed rows.** Let n>0. Let H be flat with entry squares 1/n, let Q have r orthonormal columns, and form W=HDQ with the independent fair signs of Chapter 14. For 0<γ<1 the probability that some scaled row energy exceeds (128/49)log(2n5ʳ/γ) is at most γ.

**Proof.** Choose a half-net before drawing the signs. For a net point y, the reading of row i against y is the i-th mixed entry for the fixed unit column Qy, by distributing the two finite sums. Apply Lemma 14.5 at a positive threshold a to each squared reading scaled by n. If a scaled row energy exceeds (64/49)a², the row is nonzero and the capture proposition yields a reading exceeding a² on that same draw. There are at most n5ʳ tests. Their union has measure at most 2n5ʳ exp(−a²/2). Substitute a=√(2 log(2n5ʳ/γ)); its logarithm is positive and the bound is γ.
-/

theorem cfSampleMixedRowsHalfnet {X : Type*} [MeasurableSpace X] {μ :
  Measure X}
    {n r : ℕ} (hn : 0 < n)
    (S : Fin n → X → ℝ) (sm : ∀ k, Measurable (S k)) (si : iIndepFun S
      μ)
    (sl : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) C26.cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (flat : ∀ i k, (H i k)^2 = 1/(n:ℝ))
    (orthQ : ∀ a b : Fin r, ∑ i, Q i a * Q i b = if a = b then 1 else
      0)
    (γ : ℝ) (hg : 0 < γ) (hg1 : γ < 1) :
    μ.real {x | ∃ i,
      (128/49:ℝ)*Real.log (2*n*5^r/γ) <
        (n:ℝ) * ∑ j, (C26.cfMixedEntry S H Q i j x)^2} ≤ γ := by
  classical
  have prob : IsProbabilityMeasure μ := si.isProbabilityMeasure
  let F := EuclideanSpace ℝ (Fin r)
  obtain ⟨s, sz, unit, cover⟩ := cfHalfNet (E := F)
  have card : s.card ≤ 5^r := by simpa [F] using sz
  let D : ℝ := 2*n*5^r
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p1 : (1:ℝ) ≤ 5^r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5)
  have hD : 1 < D/γ := by
    rw [lt_div_iff₀ hg, one_mul]
    have d2 : (2:ℝ) ≤ D := calc
      (2:ℝ) = 2*1*1 := by ring
      _ ≤ _ := by dsimp [D]; gcongr
    linarith
  have logpos := Real.log_pos hD
  let a := Real.sqrt (2 * Real.log (D/γ))
  have a0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have asq : a^2 = 2 * Real.log (D/γ) := Real.sq_sqrt (by positivity)
  let w (x : X) (i : Fin n) : F := WithLp.toLp 2
    (fun j => C26.cfMixedEntry S H Q i j x)
  let coeff (y : F) (k : Fin n) (_ : Fin 1) := ∑ j, Q k j * y j
  have reading (x i y) :
      ⟪w x i,y⟫_ℝ = C26.cfMixedEntry S H (coeff y) i 0 x := by
    calc
      _ = ∑ j, C26.cfMixedEntry S H Q i j x * y j := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ => Real.inner_apply _ _
      _ = _ := by
        simp only [coeff, C26.cfMixedEntry, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  let A (i : Fin n) (y : F) : Set X := {x | a^2 < (n:ℝ) * ⟪w x
    i,y⟫_ℝ^2}
  have each (i) (y) (hy : y ∈ s) :
      μ.real (A i y) ≤ 2*Real.exp (-(a^2)/2) := by
    have single (_ : Fin 1) : ∑ k, (coeff y k 0)^2 = 1 := by
      rw [show (∑ k, (coeff y k 0)^2) = ∑ j, (y j)^2 from
        cfSampleFrameEnergy Q orthQ y,
          ← EuclideanSpace.real_norm_sq_eq, unit y hy, one_pow]
    have h := C26.cfMixEntryTail S sm si sl H (coeff y) flat single hn
      i 0 a a0
    simpa only [A, reading] using h
  have sub : {x | ∃ i,
      (128/49:ℝ)*Real.log (2*n*5^r/γ) <
        (n:ℝ) * ∑ j, (C26.cfMixedEntry S H Q i j x)^2} ⊆
      ⋃ i, ⋃ y ∈ s, A i y := by
    intro x hx
    obtain ⟨i,hi⟩ := hx
    have energy : ‖w x i‖^2 = ∑ j, (C26.cfMixedEntry S H Q i j x)^2 :=
      EuclideanSpace.real_norm_sq_eq _
    rw [← energy] at hi
    have hi' : (64/49:ℝ)*a^2 < (n:ℝ)*‖w x i‖^2 := by
      rw [asq]
      dsimp [D]
      linarith
    have wn : w x i ≠ 0 := by
      intro z
      rw [z, norm_zero] at hi'
      nlinarith [sq_nonneg a]
    obtain ⟨y,hy,hyn⟩ := cfSampleHalfCapture (w x i) wn s unit cover
    have h := mul_le_mul_of_nonneg_left hyn (Nat.cast_nonneg n : (0:ℝ)
      ≤ n)
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨y, hy, by
      change a^2 < (n:ℝ) * ⟪w x i,y⟫_ℝ^2
      nlinarith⟩⟩
  have exp_eq : Real.exp (-(a^2)/2) = (D/γ)⁻¹ := by
    rw [asq, show -(2 * Real.log (D/γ)) / 2 = -Real.log (D/γ) by ring,
      Real.exp_neg, Real.exp_log (by linarith)]
  calc
    _ ≤ μ.real (⋃ i, ⋃ y ∈ s, A i y) := measureReal_mono sub
    _ ≤ ∑ i, μ.real (⋃ y ∈ s, A i y) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin n, ∑ y ∈ s, 2*Real.exp (-(a^2)/2) := by
      apply Finset.sum_le_sum
      intro i _
      exact (measureReal_biUnion_finset_le s (A i)).trans
        (Finset.sum_le_sum (each i))
    _ = (n:ℝ)*(s.card:ℝ)*(2*Real.exp (-(a^2)/2)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ D * Real.exp (-(a^2)/2) := by
      have castcard : (s.card:ℝ) ≤ (5:ℝ)^r := by exact_mod_cast card
      calc
        _ ≤ (n:ℝ)*(5:ℝ)^r*(2*Real.exp (-(a^2)/2)) := by gcongr
        _ = _ := by dsimp [D]; ring
    _ = γ := by
      rw [exp_eq]
      have Dne : D ≠ 0 := by dsimp [D]; positivity
      field_simp

/-!
## The model for conditional sampling

Fix a realized frame W with orthonormal columns. The next two identities identify the scale and mean of a single uniform read.
-/

/-!
**Lemma 15.11 · Integrate a uniform row index.** For a uniformly distributed index I among n labels, the expectation of any real reading f(I) is the sum of the n readings divided by n. The formal identity also uses zero for both sides under the zero measure at n=0.

**Proof.** Push the integral forward along I. The uniform measure on all labels is counting measure divided by n. Integrating against counting measure gives the finite sum, and scaling the measure divides the sum by n.
-/

theorem cfSampleUniformAverage {n : ℕ}
    (I : Ω → Fin n) (law : HasLaw I (uniformOn Set.univ) μ)
    (f : Fin n → ℝ) :
    (∫ ω, f (I ω) ∂μ) = (∑ i, f i) / (n:ℝ) := by
  have fmeas : Measurable f := measurable_of_countable _
  have law_eq : (uniformOn (Set.univ : Set (Fin n))) =
      (n:ENNReal)⁻¹ • Measure.count := by
    ext s hs
    rw [uniformOn_univ, Fintype.card_fin, smul_apply, smul_eq_mul]
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  rw [← integral_map law.aemeasurable fmeas.aestronglyMeasurable,
    law.map_eq,
    law_eq, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-!
**Lemma 15.12 · The sample scale.** For m reads fₖ, the sum of the squares of √(n/m)fₖ equals the sum of n fₖ² divided by m. Here n and m are nonnegative integers, and at m=0 the empty sum is zero.

**Proof.** Square the factor using the nonnegativity of n/m. Then collect the common denominator outside the sum.
-/

theorem cfSampleNormalizedSampleEnergy {n m : ℕ}
    (f : Fin m → ℝ) :
    ∑ k, (Real.sqrt ((n:ℝ)/m) * f k)^2 =
      (∑ k, (n:ℝ)*(f k)^2)/(m:ℝ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-!
**Lemma 15.13 · A bounded exponential chord.** For B>0, 0≤y≤B and real s, exp(sy/B)≤1+(exp(s)−1)y/B.

**Proof.** Set u=y/B. This lies between zero and one. The exponential is convex, so its value at the convex combination of zero and s with weights 1−u and u is at most 1−u+u exp(s). Regroup.
-/

theorem cfSampleChord (B : ℝ) (hB : 0 < B) (s y : ℝ)
    (hy : 0 ≤ y) (hyB : y ≤ B) :
    Real.exp (s*y/B) ≤ 1 + (Real.exp s - 1)/B*y := by
  let u := y/B
  have hu : 0 ≤ u := div_nonneg hy hB.le
  have huv : u ≤ 1 := (div_le_one hB).2 hyB
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
    (show 0 ≤ 1-u by linarith) hu (show 1-u+u = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one]
    at h
  calc
    _ = Real.exp (u*s) := by congr 1; dsimp [u]; ring
    _ ≤ 1-u + u*Real.exp s := h
    _ = _ := by dsimp [u]; ring

/-!
## Exponential moments of bounded readings

The boundedness constant enters through an exponential chord. Independence is used for the reads after the mixed matrix is fixed.
-/

/-!
**Proposition 15.14 · One bounded reading.** If Y is measurable, lies between zero and B almost surely with B>0, and has expectation one on a probability space, then exp(sY/B) is integrable and its expectation is at most exp((exp(s)−1)/B) for every real s.

**Proof.** The chord is bounded by 1+exp(s). It is an integrable upper bound for the nonnegative exponential. The variable Y itself is integrable by the bound B. Integrate the chord and replace E Y by one. Apply 1+t≤exp(t) at t=(exp(s)−1)/B.
-/

theorem cfSampleBoundedMgf [IsProbabilityMeasure μ] (B : ℝ) (hB : 0 <
  B)
    (Y : Ω → ℝ) (meas : Measurable Y)
    (aeb : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ B)
    (mean : ∫ ω, Y ω ∂μ = 1) (s : ℝ) :
    Integrable (fun ω => Real.exp (s*Y ω/B)) μ ∧
      (∫ ω, Real.exp (s*Y ω/B) ∂μ) ≤ Real.exp ((Real.exp s-1)/B) := by
  let c := (Real.exp s-1)/B
  let F := fun ω => Real.exp (s*Y ω/B)
  have Fmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have intY : Integrable Y μ := (integrable_const B).mono'
    meas.aestronglyMeasurable (by
      filter_upwards [aeb] with ω hw
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact hw.2)
  have intF : Integrable F μ := (integrable_const (1+Real.exp s)).mono'
    Fmeas.aestronglyMeasurable (by
      filter_upwards [aeb] with ω hw
      have b := cfSampleChord B hB s (Y ω) hw.1 hw.2
      have u0 : 0 ≤ Y ω/B := div_nonneg hw.1 hB.le
      have u1 : Y ω/B ≤ 1 := (div_le_one hB).2 hw.2
      have p := mul_le_mul_of_nonneg_right u1 (Real.exp_pos s).le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      refine b.trans ?_
      calc
        _ = 1 - Y ω / B + (Y ω / B) * Real.exp s := by ring
        _ ≤ 1 + Real.exp s := by linarith)
  refine ⟨intF, ?_⟩
  have intc : Integrable (fun ω => c*Y ω) μ := intY.const_mul c
  calc
    _ ≤ ∫ ω, (1 + c*Y ω) ∂μ := integral_mono_ae intF
      ((integrable_const (1:ℝ)).add intc) (by
        filter_upwards [aeb] with ω hw
        exact cfSampleChord B hB s (Y ω) hw.1 hw.2)
    _ = 1 + c := by
      rw [integral_add (integrable_const (1:ℝ)) intc,
        integral_const_mul,
        integral_const, mean]
      simp [measureReal_def]
    _ ≤ _ := by simpa [c, add_comm] using Real.add_one_le_exp c

/-!
**Proposition 15.15 · Independent readings.** For m independent measurable readings satisfying the preceding range and mean assumptions with the same B, the exponential tilt of their sum at s/B is integrable and has expectation at most exp(m(exp(s)−1)/B).

**Proof.** The exponential of the sum is the product of the tilted readings. The integrability of the factors and independence give integrability and factor the moment. Compare the product of nonnegative moments with the product of m identical bounds from the preceding proposition.
-/

theorem cfSampleBoundedSumMgf {m : ℕ} (B : ℝ) (hB : 0 < B)
    (Y : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y μ)
    (range : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ B)
    (mean : ∀ i, ∫ ω, Y i ω ∂μ = 1) (s : ℝ) :
    Integrable (fun ω => Real.exp ((s/B)*(∑ i, Y i) ω)) μ ∧
      mgf (∑ i, Y i) μ (s/B) ≤ Real.exp ((m:ℝ)*((Real.exp s-1)/B)) :=
        by
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let cap := (Real.exp s-1)/B
  have one (i : Fin m) := cfSampleBoundedMgf B hB (Y i) (meas i) (range
    i) (mean i) s
  have integral (i : Fin m) : Integrable (fun ω => Real.exp ((s/B)*Y i
    ω)) μ := by
    simpa only [div_mul_eq_mul_div] using (one i).1
  refine ⟨ind.integrable_exp_mul_sum meas (fun i _ => integral i), ?_⟩
  have bound (u : Finset (Fin m)) :
      (∏ i ∈ u, mgf (Y i) μ (s/B)) ≤ ∏ _ ∈ u, Real.exp cap := by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi hu =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have single : mgf (Y i) μ (s/B) ≤ Real.exp cap := by
        simpa only [mgf, div_mul_eq_mul_div, cap] using (one i).2
      exact mul_le_mul single hu
        (Finset.prod_nonneg fun j _ => integral_nonneg fun _ =>
          (Real.exp_pos _).le)
        (Real.exp_pos cap).le
  rw [ind.mgf_sum meas, Real.exp_nat_mul]
  simpa [cap] using bound Finset.univ

/-!
**Lemma 15.16 · The logarithmic tilt maximizes the rate.** For d>−1, the rate s(1+d)−(exp(s)−1) is at most (1+d)log(1+d)−d, attained when s=log(1+d).

**Proof.** Put t=log(1+d), so exp(t)=1+d. Apply 1+s−t≤exp(s−t) and multiply by exp(t). Then exp(s)≥(1+d)(1+s−t). Rearrange. At s=t the tangent bound is equality.
-/

theorem cfSampleLogTilt (d : ℝ) (hd : -1 < d) (s : ℝ) :
    s*(1+d)-(Real.exp s-1) ≤ (1+d)*Real.log (1+d)-d ∧
      Real.log (1+d)*(1+d)-(Real.exp (Real.log (1+d))-1) =
        (1+d)*Real.log (1+d)-d := by
  have hp : 0 < 1+d := by linarith
  let t := Real.log (1+d)
  have et : Real.exp t = 1+d := Real.exp_log hp
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (s-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, show t+(s-t)=s by ring, et] at h
  dsimp [t] at h
  refine ⟨by nlinarith, ?_⟩
  rw [Real.exp_log hp]
  ring

/-!
## Compare two choices of tilt

The logarithmic tilt s=log(1+d) in the Markov calculation has rate (1+d)log(1+d)−d. We check the rate by differentiation and then get the same bound with the simpler fixed tilt s=d/2.
-/

/-!
**Lemma 15.17 · A lower bound for log(1+d).** If 0≤d≤1, then log(1+d)≥d/2.

**Proof.** Use log t≤t−1 at t=1/(1+d), and negate. This gives the lower bound d/(1+d). The latter is at least d/2 since 1+d≤2 and d≥0.
-/

theorem cfSampleLogOnePlusLower (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    d/2 ≤ Real.log (1+d) := by
  have xpos : 0 < 1+d := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr xpos)
  rw [Real.log_inv] at hinv
  have bound : d/2 ≤ d/(1+d) := by
    apply (le_div_iff₀ xpos).2
    nlinarith [mul_nonneg d0 (sub_nonneg.2 d1)]
  have eq : d/(1+d) = 1-(1+d)⁻¹ := by
    field_simp
    ring
  rw [eq] at bound
  linarith

/-!
**Lemma 15.18 · Differentiate the logarithmic rate.** For d>−1 the derivative of the function t ↦ (1+t)log(1+t)−t at d is log(1+d).

**Proof.** The chain rule differentiates log(1+t) to 1/(1+t). The product rule produces log(1+d)+(1+d)/(1+d). Differentiating the subtraction removes the added one.
-/

theorem cfSampleLogRateDeriv (d : ℝ) (hd : 0 < 1+d) :
    HasDerivAt (fun t => (1+t)*Real.log (1+t)-t) (Real.log (1+d)) d :=
      by
  have l : HasDerivAt (fun t : ℝ => 1+t) 1 d := (hasDerivAt_id
    d).const_add 1
  have logD := (Real.hasDerivAt_log hd.ne').comp d l
  have h := (l.mul logD).sub (hasDerivAt_id d)
  have eq : Real.log (1+d) + (1+d)*(1+d)⁻¹ - 1 = Real.log (1+d) := by
    rw [mul_inv_cancel₀ hd.ne', add_sub_cancel_right]
  have form : (fun t : ℝ => (1+t)*Real.log (1+t)-t) =
      (fun t : ℝ => 1+t) * (Real.log ∘ fun t : ℝ => 1+t) - id := by
    funext t
    rfl
  rw [form]
  simpa only [Function.comp_apply, mul_one, one_mul, eq] using h

/-!
**Lemma 15.19 · Differentiate the quadratic comparison.** The derivative of t ↦ t²/4 at d equals d/2.

**Proof.** The power rule gives 2d. Divide by four.
-/

theorem cfSampleSquareQuarterDeriv (d : ℝ) :
    HasDerivAt (fun t : ℝ => t^2/4) (d/2) d := by
  have h := ((hasDerivAt_id d).pow 2).div_const 4
  have eq : (2:ℝ)*d/4 = d/2 := by ring
  simpa [id, eq] using h

/-!
**Corollary 15.20 · The upper logarithmic rate.** For 0≤a≤1, the expression (1+a)log(1+a)−a is at least a²/4.

**Proof.** Subtract the quadratic. At zero the difference is zero. From zero to a its derivative is log(1+t)−t/2≥0, by the logarithm bound. The mean value theorem gives the monotonicity used to compare the endpoints.
-/

theorem cfSampleLogUpperRate (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    a^2/4 ≤ (1+a)*Real.log (1+a)-a := by
  let f := fun t : ℝ => (1+t)*Real.log (1+t)-t-t^2/4
  have fd (t : ℝ) (ht : t ∈ Icc 0 a) :
      HasDerivAt f (Real.log (1+t)-t/2) t :=
    (cfSampleLogRateDeriv t (by linarith [ht.1])).sub
      (cfSampleSquareQuarterDeriv t)
  have diff : DifferentiableOn ℝ f (Icc 0 a) :=
    fun t ht => (fd t ht).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
    diff.continuousOn (diff.mono interior_subset) (by
      intro t ht
      have h : t ∈ Icc 0 a := interior_subset ht
      rw [(fd t h).deriv]
      exact sub_nonneg.2 (cfSampleLogOnePlusLower t h.1 (h.2.trans
        a1)))
  have h := mono (left_mem_Icc.2 a0) (right_mem_Icc.2 a0) a0
  have zero : f 0 = 0 := by simp [f]
  rw [zero] at h
  exact sub_nonneg.1 h

/-!
**Corollary 15.21 · The lower logarithmic rate.** For 0≤a<1, the expression (1−a)log(1−a)+a is at least a²/4.

**Proof.** Apply the rate derivative to −t and the chain rule. After subtracting the quadratic the derivative is −log(1−t)−t/2. It is nonnegative from zero to a because log(1−t)≤−t. Compare the endpoints as above.
-/

theorem cfSampleLogLowerRate (a : ℝ) (a0 : 0 ≤ a) (a1 : a < 1) :
    a^2/4 ≤ (1-a)*Real.log (1-a)+a := by
  let f := fun t : ℝ => (1-t)*Real.log (1-t)+t-t^2/4
  have pos (t : ℝ) (ht : t ∈ Icc 0 a) : 0 < 1-t := by linarith [ht.2]
  have fd (t : ℝ) (ht : t ∈ Icc 0 a) :
      HasDerivAt f (-Real.log (1-t)-t/2) t := by
    have hpos : 0 < 1 + -t := by simpa [sub_eq_add_neg] using pos t ht
    have D := (cfSampleLogRateDeriv (-t) hpos).comp
      t (hasDerivAt_id t).neg
    have D' : HasDerivAt (fun x => (1-x)*Real.log (1-x)+x)
        (-Real.log (1-t)) t := by
      simpa [Function.comp_def, sub_eq_add_neg] using D
    exact D'.sub (cfSampleSquareQuarterDeriv t)
  have diff : DifferentiableOn ℝ f (Icc 0 a) :=
    fun t ht => (fd t ht).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
    diff.continuousOn (diff.mono interior_subset) (by
      intro t ht
      have h : t ∈ Icc 0 a := interior_subset ht
      rw [(fd t h).deriv]
      linarith [Real.log_le_sub_one_of_pos (pos t h), h.1])
  have h := mono (left_mem_Icc.2 a0) (right_mem_Icc.2 a0) a0
  have zero : f 0 = 0 := by simp [f]
  rw [zero] at h
  exact sub_nonneg.1 h

/-!
**Lemma 15.22 · A polynomial bound for the fixed tilt.** For −1≤d≤1 we have exp(d/2)≤1+d/2+d²/4.

**Proof.** Write P=1+d/2+d²/4 and u=1−d. Both P and 1−d/6 are nonnegative. Cubing the inequality 1−d/6≤exp(−d/6) gives (1−d/6)³≤exp(−d/2). Expanding P(1−d/6)³−1 gives d²(11+47u+13u²+u³)/864, which is nonnegative. Thus 1≤P exp(−d/2). Multiply by exp(d/2).
-/

theorem cfSampleTiltPolynomial (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
    Real.exp (d/2) ≤ 1+d/2+d^2/4 := by
  let P := 1+d/2+d^2/4
  have hP : 0 ≤ P := by dsimp [P]; nlinarith [sq_nonneg d]
  have base : 0 ≤ 1-d/6 := by linarith
  have tangent : 1-d/6 ≤ Real.exp (-d/6) := by
    linarith [Real.add_one_le_exp (-d/6)]
  have cube := pow_le_pow_left₀ base tangent 3
  rw [← Real.exp_nat_mul] at cube
  have scale : (3:ℕ) * (-d/6) = -(d/2) := by norm_num; ring
  rw [scale] at cube
  let u := 1-d
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have identity : P * (1-d/6)^3 - 1 =
      d^2 * (11+47*u+13*u^2+u^3)/864 := by
    dsimp [P,u]
    ring
  have nonneg : 0 ≤ d^2 * (11+47*u+13*u^2+u^3)/864 := by positivity
  have lower : 1 ≤ P * (1-d/6)^3 := by linarith [identity]
  have h := lower.trans (mul_le_mul_of_nonneg_left cube hP)
  rw [Real.exp_neg, ← div_eq_mul_inv] at h
  simpa [P] using (le_div_iff₀ (Real.exp_pos (d/2))).1 h

/-!
**Corollary 15.23 · The rate at the fixed tilt.** For −1≤d≤1, putting s=d/2 gives s(1+d)−(exp(s)−1)≥d²/4.

**Proof.** Substitute the polynomial upper bound and simplify. The linear terms cancel, and d²/2−d²/4=d²/4.
-/

theorem cfSampleTiltRate (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
    d^2/4 ≤ d/2*(1+d)-(Real.exp (d/2)-1) := by
  linarith [cfSampleTiltPolynomial d lo hi]

/-!
## From a fixed direction to the product space

The probability of a large error on one direction is a conditional statement about the second stage. To use it for the entire space we first fix a net, then integrate a bound for each sign outcome.
-/

/-!
**Theorem 15.24 · Both inclusive tails.** If m independent measurable readings lie almost surely between zero and B, with B>0 and each of mean one, then for 0<a<1 each of the events ∑Yᵢ≥m(1+a) and ∑Yᵢ≤m(1−a) has probability at most exp(−ma²/(4B)).

**Proof.** On the upper event take d=a, and on the lower event take d=−a. In either case the tilted exponential with s=d/2 is at least exp(sm(1+d)/B) on the relevant event. Markov and the product moment yield exp(−m(s(1+d)−(exp(s)−1))/B). Apply the fixed-tilt comparison.
-/

theorem cfSampleBoundedSumTails {m : ℕ} (B : ℝ) (hB : 0 < B)
    (Y : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y μ)
    (range : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ B)
    (mean : ∀ i, ∫ ω, Y i ω ∂μ = 1) (ε : ℝ) (he : 0 < ε) (hlt : ε < 1)
      :
    μ.real {ω | (m:ℝ)*(1+ε) ≤ ∑ i, Y i ω} ≤ Real.exp (-(m:ℝ)*ε^2/(4*B))
      ∧
    μ.real {ω | (∑ i, Y i ω) ≤ (m:ℝ)*(1-ε)} ≤ Real.exp
      (-(m:ℝ)*ε^2/(4*B)) := by
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have eval (ω : Ω) : (∑ i, Y i) ω = ∑ i, Y i ω :=
    Finset.sum_apply ω Finset.univ Y
  have exp_bound (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
      Real.exp (-(d/2/B)*((m:ℝ)*(1+d))) *
      Real.exp ((m:ℝ)*((Real.exp (d/2)-1)/B))
        ≤ Real.exp (-(m:ℝ)*d^2/(4*B)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have factor : 0 ≤ (m:ℝ)/B := by positivity
    have h := mul_le_mul_of_nonneg_left (cfSampleTiltRate d lo hi)
      factor
    calc
      _ = -((m:ℝ)/B)*(d/2*(1+d)-(Real.exp (d/2)-1)) := by ring
      _ ≤ -((m:ℝ)/B)*(d^2/4) := by linarith
      _ = _ := by ring
  simp_rw [← eval]
  constructor
  · obtain ⟨int, cap⟩ := cfSampleBoundedSumMgf B hB Y meas ind range
      mean (ε/2)
    have pos : 0 ≤ ε/2/B := by positivity
    exact (measure_ge_le_exp_mul_mgf ((m:ℝ)*(1+ε)) pos int).trans
      ((mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le).trans
        (exp_bound ε (by linarith) hlt.le))
  · obtain ⟨int, cap⟩ := cfSampleBoundedSumMgf B hB Y meas ind range
      mean (-ε/2)
    have neg : -ε/2/B ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (by
          norm_num)) hB.le
    have bound := (measure_le_le_exp_mul_mgf ((m:ℝ)*(1-ε)) neg
      int).trans
      (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le)
    exact bound.trans (by simpa only [sub_eq_add_neg, neg_sq] using
      (exp_bound (-ε) (by linarith) (by linarith)))

/-!
**Theorem 15.25 · Uniform reads of a fixed frame.** Fix n,m>0 and a matrix W with orthonormal columns and scaled row energies at most B>0. Draw m independent uniform rows with replacement. For a unit coefficient vector and 0<a<1, the probability of absolute squared sketch error at least a is at most 2 exp(−ma²/(4B)). The sketch scales each read by √(n/m).

**Proof.** For a unit coefficient vector z, the reading Y at index i is n⟨wᵢ,z⟩². Cauchy–Schwarz bounds it by B. The uniform average and the sum of squared readings give its mean one. The readings are measurable functions of independent indices. The normalization lemma identifies the empirical mean with the squared sketch norm. An inclusive absolute deviation lies in the union of the upper and lower inclusive tails, so add their bounds.
-/

theorem cfSampleFixedSamplingTails {n r m : ℕ} (hn : 0 < n) (hm : 0 <
  m)
    (B : ℝ) (hB : 0 < B) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (rows : ∀ i, (n:ℝ) * ∑ j, (W i j)^2 ≤ B)
    (I : Fin m → Ω → Fin n) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (z : Fin r → ℝ) (unit : ∑ j, (z j)^2 = 1)
    (ε : ℝ) (he : 0 < ε) (hlt : ε < 1) :
    μ.real {ω | ε ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) *
        (∑ j, W (I k ω) j * z j))^2) - 1|}
      ≤ 2 * Real.exp (-(m:ℝ)*ε^2/(4*B)) := by
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let g (i : Fin n) := (n:ℝ)*(∑ j, W i j*z j)^2
  let X := fun k ω => g (I k ω)
  have gmeas : Measurable g := measurable_of_countable _
  have mx : ∀ k, Measurable (X k) := fun k => gmeas.comp (meas k)
  have ix : iIndepFun X μ := ind.comp _ (fun _ => gmeas)
  have bounds (k : Fin m) : ∀ᵐ ω ∂μ, 0 ≤ X k ω ∧ X k ω ≤ B := by
    apply Filter.Eventually.of_forall
    intro ω
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W (I k ω)) z
    rw [unit, mul_one] at c
    exact ⟨by dsimp [X,g]; positivity,
      (mul_le_mul_of_nonneg_left c (by positivity)).trans (rows (I k
        ω))⟩
  have avg (k : Fin m) : (∫ ω, X k ω ∂μ) = 1 := by
    have npos : (0:ℝ) < n := by exact_mod_cast hn
    calc
      _ = (∑ i, g i)/(n:ℝ) := cfSampleUniformAverage (I k) (law k) g
      _ = _ := by
        simp only [g, ← Finset.mul_sum, cfSampleFrameEnergy W orth z,
          unit, mul_one]
        exact div_self npos.ne'
  obtain ⟨upper, lower⟩ := cfSampleBoundedSumTails B hB X mx ix bounds
    avg ε he hlt
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  let U : Set Ω := {ω | (m:ℝ)*(1+ε) ≤ ∑ k, X k ω}
  let L : Set Ω := {ω | (∑ k, X k ω) ≤ (m:ℝ)*(1-ε)}
  have sub : {ω | ε ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) *
      (∑ j, W (I k ω) j * z j))^2) - 1|} ⊆ U ∪ L := by
    intro ω hw
    change ε ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) *
      (∑ j, W (I k ω) j * z j))^2) - 1| at hw
    rw [cfSampleNormalizedSampleEnergy] at hw
    change ε ≤ |(∑ k, X k ω)/(m:ℝ) - 1| at hw
    rcases le_abs.mp hw with a | b
    · apply Or.inl
      change (m:ℝ)*(1+ε) ≤ ∑ k, X k ω
      rw [mul_comm]
      exact (le_div_iff₀ mpos).1 (by linarith)
    · apply Or.inr
      change (∑ k, X k ω) ≤ (m:ℝ)*(1-ε)
      rw [mul_comm]
      exact (div_le_iff₀ mpos).1 (by linarith)
  calc
    _ ≤ μ.real (U ∪ L) := measureReal_mono sub
    _ ≤ μ.real U + μ.real L := measureReal_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add upper lower

/-!
**Theorem 15.26 · One sample for every coefficient vector.** Under the fixed-frame model with n,m>0, bound B>0 and 0<ε<1, the probability that any vector violates the closed relative squared-energy band is at most 2·9ʳ exp(−mε²/(16B)).

**Proof.** Use rows √n wᵢ and divide their total reading energy by m. The normalization lemma identifies this with the actual sketch energy. At each fixed unit test, strict failure at ε/2 lies in the inclusive event just bounded. Theorem 13.23 with the identity isometry transfers the half-tolerance estimate, multiplying it by 9ʳ. The exponent divides by four when the tolerance is halved.
-/

theorem cfSampleFixedSamplingUniform {n r m : ℕ} (hn : 0 < n) (hm : 0 <
  m)
    (B : ℝ) (hB : 0 < B) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (rows : ∀ i, (n:ℝ) * ∑ j, (W i j)^2 ≤ B)
    (I : Fin m → Ω → Fin n) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (ε : ℝ) (he : 0 < ε) (hlt : ε < 1) :
    let row := fun k ω => WithLp.toLp 2 (fun j => Real.sqrt (n:ℝ) * W
      (I k ω) j)
    μ {ω | ∃ u : EuclideanSpace ℝ (Fin r),
      ε * ‖u‖^2 < |C26.cfSketchEnergy row u ω - ‖u‖^2|} ≤
      (↑(9^r : ℕ) : ENNReal) * ENNReal.ofReal (2 * Real.exp
        (-(m:ℝ)*ε^2/(16*B))) := by
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let row := fun k ω => WithLp.toLp 2 (fun j => Real.sqrt (n:ℝ) * W (I
    k ω) j)
  have energy (u : EuclideanSpace ℝ (Fin r)) (ω : Ω) :
      C26.cfSketchEnergy row u ω = ∑ k, (Real.sqrt ((n:ℝ)/m) *
        (∑ j, W (I k ω) j * u j))^2 := by
    rw [cfSampleNormalizedSampleEnergy, C26.cfSketchEnergy]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have reading : innerSL ℝ u (row k ω) =
        Real.sqrt (n:ℝ) * ∑ j, W (I k ω) j * u j := by
      simp only [innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, star_trivial, row]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [reading, mul_pow, Real.sq_sqrt (by positivity)]
  let P := ENNReal.ofReal (2 * Real.exp (-(m:ℝ)*ε^2/(16*B)))
  have cut (u : EuclideanSpace ℝ (Fin r)) (h : ‖u‖ = 1) :
      μ {ω | ε/2 < |C26.cfSketchEnergy row u ω - 1|} ≤ P := by
    have unit : ∑ j, (u j)^2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, h, one_pow]
    have tail := cfSampleFixedSamplingTails hn hm B hB W orth rows I
      meas ind law
      (fun j => u j) unit (ε/2) (by positivity) (by linarith)
    let D : Set Ω := {ω | ε/2 ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) *
        (∑ j, W (I k ω) j * u j))^2) - 1|}
    have sub : {ω | ε/2 < |C26.cfSketchEnergy row u ω - 1|} ⊆ D := by
      intro ω hω
      change ε/2 ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) *
        (∑ j, W (I k ω) j * u j))^2) - 1|
      rw [← energy]
      exact (show ε/2 < |C26.cfSketchEnergy row u ω - 1| from hω).le
    have rate : -(m:ℝ)*(ε/2)^2/(4*B) = -(m:ℝ)*ε^2/(16*B) := by ring
    rw [rate] at tail
    exact (measure_mono sub).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
        positivity)).2 tail)
  have q := C26.cfQuarterNetTransfer (μ := μ) (LinearIsometry.id :
    EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    row ε P cut
  simpa [row, P] using q

/-!
**Lemma 15.27 · Translate a tail bound into a row budget.** For β>0, if t≥r log 9+log(2/β), then 2·9ʳ exp(−t)≤β.

**Proof.** Exponentiate the threshold and use the exponential addition and integer power laws. This gives 9ʳ(2/β)≤exp(t). Multiply by β exp(−t).
-/

theorem cfSampleLogBudget (r : ℕ) (t β : ℝ) (β0 : 0 < β)
    (budget : (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ t) :
    (9:ℝ)^r*(2*Real.exp (-t)) ≤ β := by
  have h := Real.exp_le_exp.mpr budget
  rw [Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<9),
    Real.exp_log (div_pos (by norm_num) β0)] at h
  calc
    _ = ((9:ℝ)^r*(2/β))*Real.exp (-t)*β := by field_simp
    _ ≤ Real.exp t * Real.exp (-t) * β :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) β0.le
    _ = β := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-!
**Proposition 15.28 · Combine two randomness budgets.** On a product of probability spaces let E be a measurable failure event. If the first-stage good set G is measurable with complement of measure at most γ, and every fiber of E over G has measure at most β with 0≤β≤1, then E has measure at most γ+(1−γ)β.

**Proof.** The product-measure integral of the fiber measures is bounded by one on the complement of G and by β on G. Integrate the two indicators. If p is the measure of the complement, the resulting bound is p+(1−p)β. This is increasing in p for β≤1, so use p≤γ.
-/

theorem cfSampleCombinedBudget (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (X × Y)) (Emeas : MeasurableSet E)
    (G : Set X) (Gmeas : MeasurableSet G)
    (γ β : ℝ) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (first : μ.real Gᶜ ≤ γ)
    (fiber : ∀ x ∈ G, ν.real (Prod.mk x ⁻¹' E) ≤ β) :
    (μ.prod ν).real E ≤ γ + (1-γ)*β := by
  let b := ENNReal.ofReal β
  let bad := Gᶜ.indicator (fun _ => (1:ENNReal))
  let good := G.indicator (fun _ => b)
  have mbad : Measurable bad := measurable_const.indicator Gmeas.compl
  have bound : μ.prod ν E ≤ μ Gᶜ + b*μ G := calc
    _ = ∫⁻ x, ν (Prod.mk x ⁻¹' E) ∂μ := Measure.prod_apply Emeas
    _ ≤ ∫⁻ x, bad x + good x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ G
      · simp [bad, good, hx]
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          β0).2 (fiber x hx)
      · simp [bad, good, hx]
        simpa using (measure_mono (μ := ν) (Set.subset_univ (Prod.mk x
          ⁻¹' E)))
    _ = _ := by
      rw [lintegral_add_left mbad]
      simp [bad, good, lintegral_indicator Gmeas.compl,
        lintegral_indicator Gmeas,
        lintegral_const]
  have hbad : μ Gᶜ ≠ ∞ := measure_ne_top _ _
  have hgood : b * μ G ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)
  have real_bound := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hbad,hgood⟩) bound
  rw [ENNReal.toReal_add hbad hgood, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal β0] at real_bound
  have good_eq : μ.real G = 1-μ.real Gᶜ := by
    have h := measureReal_compl (μ := μ) Gmeas.compl
    simpa [measureReal_def] using h
  calc
    _ ≤ μ.real Gᶜ + β*μ.real G := real_bound
    _ = μ.real Gᶜ + (1-μ.real Gᶜ)*β := by rw [good_eq, mul_comm]
    _ ≤ _ := by
      nlinarith [mul_nonneg (sub_nonneg.2 first) (sub_nonneg.2 β1)]

/-!
**Theorem 15.29 · A measurable two-stage sampling model.** Let W be a random matrix with measurable entries, n>0 rows and r columns that are orthonormal almost surely. Suppose the chance that any scaled row energy exceeds B>0 is at most γ. On a separate probability space draw m>0 independent uniform row indices, and give the two stages their product law. If 0<ε<1, 0<β≤1 and mε²/(16B)≥r log 9+log(2/β), the probability of uniform strict failure is at most γ+(1−γ)β.

**Proof.** The good first-stage set requires the column Gram equalities and the row inequalities. These are finitely many measurable conditions. Its complement is contained in the union of the row failure and the null Gram exception. Each sampled row entry is a finite sum of the measurable candidate entries restricted to the events selecting their respective indices. Lemma 12.11 gives measurability of the uniform strict failure. For a good first-stage outcome the fiber is exactly the fixed-frame sampling event. The quarter-net estimate and the logarithmic threshold bound that fiber by β. Apply the product-budget proposition.
-/

theorem cfSampleSampleAfterMixing (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n r m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (W : X → Fin n → Fin r → ℝ) (wm : ∀ i j, Measurable (fun x => W x i
      j))
    (orth : ∀ᵐ x ∂μ, ∀ a b : Fin r,
      ∑ i, W x i a * W x i b = if a = b then 1 else 0)
    (B : ℝ) (hB : 0 < B) (γ : ℝ)
    (first : μ.real {x | ∃ i, B < (n:ℝ) * ∑ j, (W x i j)^2} ≤ γ)
    (I : Fin m → Y → Fin n) (im : ∀ k, Measurable (I k))
    (ind : iIndepFun I ν) (law : ∀ k, HasLaw (I k) (uniformOn Set.univ)
      ν)
    (ε : ℝ) (he : 0 < ε) (hlt : ε < 1)
    (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1)
    (budget : (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ (m:ℝ)*ε^2/(16*B)) :
    let row := fun k (p : X × Y) => WithLp.toLp 2
      (fun j => Real.sqrt (n:ℝ) * W p.1 (I k p.2) j)
    (μ.prod ν).real {p | ∃ u : EuclideanSpace ℝ (Fin r),
      ε * ‖u‖^2 < |C26.cfSketchEnergy row u p - ‖u‖^2|} ≤ γ + (1-γ)*β
        := by
  classical
  let isFrame (x : X) : Prop := ∀ a b : Fin r,
    ∑ i, W x i a * W x i b = if a = b then 1 else 0
  let G : Set X := {x | isFrame x ∧ ∀ i, (n:ℝ) * ∑ j, (W x i j)^2 ≤ B}
  let row := fun k (p : X × Y) => WithLp.toLp 2
    (fun j => Real.sqrt (n:ℝ) * W p.1 (I k p.2) j)
  let E : Set (X × Y) := {p | ∃ u : EuclideanSpace ℝ (Fin r),
    ε * ‖u‖^2 < |C26.cfSketchEnergy row u p - ‖u‖^2|}
  have Gmeas : MeasurableSet G := by
    simp only [G, isFrame, Set.ofPred_and, Set.ofPred_forall]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => (wm i
          a).mul (wm i b))
          measurable_const
    · apply MeasurableSet.iInter
      intro i
      have mrow : Measurable (fun x => ∑ j : Fin r, (W x i j)^2) :=
        Finset.measurable_sum Finset.univ fun j _ => (wm i j).pow_const
          2
      exact measurableSet_le (measurable_const.mul mrow)
        measurable_const
  have row_meas (k) : Measurable (row k) := by
    apply (WithLp.measurable_toLp 2 (Fin r → ℝ)).comp
    apply Measurable.of_eval
    intro j
    apply measurable_const.mul
    have eq : (fun p : X × Y => W p.1 (I k p.2) j) =
        (fun p => ∑ i : Fin n, if I k p.2 = i then W p.1 i j else 0) :=
          by
      funext p
      simp
    rw [eq]
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite
      (measurableSet_eq_fun ((im k).comp measurable_snd)
        measurable_const)
      ((wm i j).comp measurable_fst) measurable_const
  have Emeas : MeasurableSet E :=
    C26.cfSubspaceFailureMeasurable
      (LinearIsometry.id : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin r))
      row row_meas ε
  have null_bad : μ.real {x | ¬ isFrame x} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (ae_iff.1 orth)
  let F : Set X := {x | ∃ i, B < (n:ℝ) * ∑ j, (W x i j)^2}
  have sub : Gᶜ ⊆ F ∪ {x | ¬isFrame x} := by
    intro x hx
    by_cases hxO : isFrame x
    · apply Or.inl
      by_contra absent
      exact hx (show x ∈ G from ⟨hxO, fun i => le_of_not_gt (fun t =>
        absent ⟨i,t⟩)⟩)
    · exact Or.inr hxO
  have first_le : μ.real Gᶜ ≤ γ := calc
    _ ≤ μ.real (F ∪ {x | ¬isFrame x}) := measureReal_mono sub
    _ ≤ μ.real F + μ.real {x | ¬isFrame x} := measureReal_union_le _ _
    _ ≤ γ := by rw [null_bad, add_zero]; exact first
  have βbound : (↑(9^r : ℕ):ENNReal) *
      ENNReal.ofReal (2 * Real.exp (-(m:ℝ)*ε^2/(16*B))) ≤
        ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    apply ENNReal.ofReal_le_ofReal
    simpa only [neg_div, neg_mul] using cfSampleLogBudget r
      ((m:ℝ)*ε^2/(16*B)) β β0 budget
  have section_bound (x : X) (hx : x ∈ G) : ν.real (Prod.mk x ⁻¹' E) ≤
    β := by
    have h := cfSampleFixedSamplingUniform hn hm B hB (W x) hx.1 hx.2
      I im ind law ε he hlt
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      β0.le).1 (h.trans βbound)
  exact cfSampleCombinedBudget μ ν E Emeas G Gmeas γ β β0.le β1
    first_le section_bound

/-!
**Theorem 15.30 · Mix, then sample with the smaller budget.** Let n,r,m>0, let Q have orthonormal columns and let H be a flat orthogonal matrix of order n. Use an independent fair sign diagonal on the first probability space and independent uniform row indices on the second. Choose B as the smaller of 2r log(2nr/γ) and (128/49)log(2n5ʳ/γ) before either draw, with 0<γ<1. If 0<ε<1, 0<β≤1 and mε²/(16B)≥r log 9+log(2/β), some coefficient vector fails the closed relative squared-energy band with probability at most γ+(1−γ)β.

**Proof.** Both logarithms are positive. Form W=HDQ. Its entries are measurable finite sums, and Corollary 14.10 gives orthonormal columns almost surely. The smaller budget is fixed by n, r and γ alone. If it is the entry budget use Theorem 14.7. Otherwise use the directional row bound. In either case the row failure probability is at most γ. Apply the preceding two-stage theorem with that B.
-/

theorem cfSampleSignedMixingAndSamplingBest {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν :
      Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n r m : ℕ} (hn : 0 < n) (hr : 0 < r) (hm : 0 < m)
    (S : Fin n → X → ℝ) (sm : ∀ k, Measurable (S k))
    (si : iIndepFun S μ)
    (sl : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) C26.cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (flat : ∀ i k, (H i k)^2 = 1/(n:ℝ))
    (orthH : ∀ a b : Fin n, ∑ i, H i a * H i b = if a = b then 1 else
      0)
    (orthQ : ∀ a b : Fin r, ∑ i, Q i a * Q i b = if a = b then 1 else
      0)
    (I : Fin m → Y → Fin n) (im : ∀ k, Measurable (I k))
    (ind : iIndepFun I ν) (law : ∀ k, HasLaw (I k) (uniformOn Set.univ)
      ν)
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (γ : ℝ) (hg : 0 < γ) (hg1 : γ < 1)
    (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1)
    (budget :
      let B := min ((2*r:ℝ)*Real.log (2*n*r/γ))
        ((128/49:ℝ)*Real.log (2*n*5^r/γ))
      (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ (m:ℝ)*ε^2/(16*B)) :
    let row := fun k (p : X × Y) => WithLp.toLp 2
      (fun j => Real.sqrt (n:ℝ) * C26.cfMixedEntry S H Q (I k p.2) j
        p.1)
    (μ.prod ν).real {p | ∃ u : EuclideanSpace ℝ (Fin r),
      ε * ‖u‖^2 < |C26.cfSketchEnergy row u p - ‖u‖^2|} ≤ γ + (1-γ)*β
        := by
  let W := fun x i j => C26.cfMixedEntry S H Q i j x
  let entry := (2*r:ℝ)*Real.log (2*n*r/γ)
  let net := (128/49:ℝ)*Real.log (2*n*5^r/γ)
  let B := min entry net
  have logpos (u : ℝ) (hu : 1 ≤ u) : 0 < Real.log (2*n*u/γ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hg, one_mul]
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have two : (2:ℝ) ≤ 2*n*u := calc
      (2:ℝ) = 2*1*1 := by ring
      _ ≤ _ := by gcongr
    linarith
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have p1 : (1:ℝ) ≤ 5^r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5)
  have entry_pos : 0 < entry := by
    dsimp [entry]
    exact mul_pos (by positivity) (logpos r r1)
  have net_pos : 0 < net := by
    dsimp [net]
    exact mul_pos (by norm_num) (logpos (5^r) p1)
  have hB : 0 < B := lt_min entry_pos net_pos
  have wm (i j) : Measurable (fun x => W x i j) := by
    unfold W C26.cfMixedEntry
    exact Finset.measurable_sum Finset.univ fun k _ =>
      measurable_const.mul ((sm k).mul measurable_const)
  have orth : ∀ᵐ x ∂μ, ∀ a b : Fin r,
      ∑ i, W x i a * W x i b = if a = b then 1 else 0 := by
    filter_upwards [C26.cfMixGramAE S sl H Q orthH] with x hx a b
    exact (hx a b).trans (orthQ a b)
  have unit (j : Fin r) : ∑ k, (Q k j)^2 = 1 := by
    simpa [sq] using orthQ j j
  have first : μ.real {x | ∃ i, B < (n:ℝ) * ∑ j, (W x i j)^2} ≤ γ := by
    by_cases smaller : entry ≤ net
    · simpa only [B, min_eq_left smaller] using
        C26.cfMixRowBudget S sm si sl H Q flat unit hn hr γ hg hg1
    · simpa only [B, min_eq_right (le_of_not_ge smaller)] using
        cfSampleMixedRowsHalfnet hn S sm si sl H Q flat orthQ γ hg hg1
  exact cfSampleSampleAfterMixing μ ν hn hm W wm orth B hB γ first I im
    ind law
    ε he he1 β β0 β1 budget

/-!
**Example 15.31 · An exact two-stage count.** With 100 labels at each stage, declare the first row bad and all its outcomes failures. In every other row let the continuation fail exactly when its label matches the row label. There are 199 failures.

**Proof.** The first row contributes all 100 continuations. The remaining 99 rows each contribute exactly one. Those groups share no first-stage label, so their counts add. Thus the failure probability is 199/10000 for uniform choices.
-/

theorem cfSampleAttainCount :
    (∑ i : Fin 100, ((if i = 0 then Finset.univ else {i}) : Finset (Fin
      100)).card)
      = 199 := by
  classical
  have hsub : ({0} : Finset (Fin 100)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub]
  rw [Finset.sum_singleton]
  have h : (∑ i ∈ (Finset.univ : Finset (Fin 100)) \ {0},
      ((if i = 0 then Finset.univ else {i}) : Finset (Fin 100)).card) =
        99 := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin 100)) \ {0}, 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        have ne : i ≠ 0 := by simpa using (Finset.mem_sdiff.mp hi).2
        simp [ne]
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ
        _)]
  rw [h]
  norm_num

end

/-!
## What this bound buys

The elementary proof pays for a second net with 9ʳ points. Chapter 20 will develop a matrix concentration alternative. Also, a sufficient row threshold larger than the original row count gives no guarantee of compression, though sampling with replacement remains well defined. The next chapter studies how the original row energies can guide a different choice of sampling distribution.

# 16. A row seen from the column space

Consider a table with one observation in a small region and a thousand observations elsewhere. For a fit with a separate mean in each region, the solitary row determines an entire fitted value. Multiplying its column by a tiny number makes that row tiny in the design matrix. Yet losing it still makes one of the two means unidentifiable. We want a score that survives such a change of units.

**Figure 16 · A diagonal of the projector.** The projection of a coordinate axis onto the column space has squared length equal to that row’s leverage score.

## Directional sensitivity

Write y = Wz for a vector in the range of an n-by-r matrix W with orthonormal columns. Write wᵢ for its i-th row treated as a coefficient vector, and ℓᵢ = ‖wᵢ‖² for the row score. A nonnegative constant c is admissible at i when yᵢ² ≤ c‖y‖² for every represented output y. This definition also makes sense for a zero-dimensional range.

**Lemma 16.1 · Two coordinates of sensitivity.** For a row (a,b) and a coefficient direction (x,y), the deficit in the squared Cauchy–Schwarz bound equals the square of ay−bx. Verify the identity over integers, which also checks the cleared formula on a rational grid.

**Proof.** Expanding the two squares produces opposite mixed terms. The four remaining terms factor into the product of the two squared lengths. The deficit vanishes when the row and direction are parallel.
-/

theorem rsPlane (a b x y : Int) :
    (a*x+b*y)*(a*x+b*y) + (a*y-b*x)*(a*y-b*x) =
      (a*a+b*b)*(x*x+y*y) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  rw [show a*x*(b*y) = a*y*(b*x) by ac_rfl,
      show b*y*(a*x) = b*x*(a*y) by ac_rfl]
  rw [show a*x*(a*x) = a*a*(x*x) by ac_rfl,
      show b*y*(b*y) = b*b*(y*y) by ac_rfl,
      show a*y*(a*y) = a*a*(y*y) by ac_rfl,
      show b*x*(b*x) = b*b*(x*x) by ac_rfl]
  omega

/-!
-/

section

variable {n r : ℕ}

def rsEval (W : Fin n → Fin r → ℝ) (z : Fin r → ℝ) (i : Fin n) : ℝ :=
  ∑ j, W i j * z j

def rsScore (W : Fin n → Fin r → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (W i j)^2

def rsAdmissible (A : Set (Fin n → ℝ)) (i : Fin n) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ y ∈ A, (y i)^2 ≤ c * ∑ k, (y k)^2}

/-!

**Theorem 16.2 · The sharp coordinate constant.** For an orthonormal-column frame W the least admissible constant at row i is ℓᵢ.

**Proof.** The Gram identity gives ‖Wz‖² = ‖z‖². The reading at i is the inner product of wᵢ and z, so squared Cauchy–Schwarz makes ℓᵢ admissible. If ℓᵢ is zero, admissibility already requires c ≥ ℓᵢ. Otherwise choose z = wᵢ. Both the reading and the output energy then equal ℓᵢ. The inequality becomes ℓᵢ² ≤ cℓᵢ, and division by its positive factor gives ℓᵢ ≤ c.
-/

theorem rsLeastScore (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : IsLeast (rsAdmissible (Set.range (rsEval W)) i)
      (rsScore W i) := by
  have ss : 0 ≤ rsScore W i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have energy (z : Fin r → ℝ) :
      ∑ k, (rsEval W z k)^2 = ∑ j, (z j)^2 := C26.cfSampleFrameEnergy W
        orth z
  constructor
  · refine ⟨ss, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [energy]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W i) z
  · intro c hc
    obtain ⟨c0, h⟩ := hc
    rcases ss.eq_or_lt with zero | pos
    · rwa [← zero]
    · have reading : rsEval W (W i) i = rsScore W i := by simp [rsEval,
      rsScore, sq]
      have v := h (rsEval W (W i)) ⟨W i, rfl⟩
      rw [energy, reading] at v
      exact le_of_mul_le_mul_right (show rsScore W i * rsScore W i ≤ c
        * rsScore W i by
        simpa [sq, rsScore] using v) pos

/-!

**Corollary 16.3 · The largest visible fraction.** If W has at least one column and its columns are orthonormal, the largest ratio yᵢ²/‖y‖² for nonzero range vectors y is ℓᵢ.

**Proof.** A nonzero y has a nonzero coordinate, whose positive square bounds ‖y‖² from below. Dividing the admissible bound by ‖y‖² proves the upper estimate. For ℓᵢ positive take y = Wwᵢ, giving the ratio ℓᵢ²/ℓᵢ. If ℓᵢ is zero, use the first unit coefficient vector. Its output has energy one and the upper estimate forces its numerator to vanish.
-/

theorem rsGreatestRatio (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (hr : 0 < r) (i : Fin n) :
    IsGreatest {q | ∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧
      q = (y i)^2 / (∑ k, (y k)^2)} (rsScore W i) := by
  classical
  have cap := (rsLeastScore W orth i).1
  have energy (z : Fin r → ℝ) :
      ∑ k, (rsEval W z k)^2 = ∑ j, (z j)^2 := C26.cfSampleFrameEnergy W
        orth z
  constructor
  · rcases cap.1.eq_or_lt with zero | pos
    · let a : Fin r := ⟨0, hr⟩
      let z : Fin r → ℝ := fun j => if a = j then 1 else 0
      have eu : ∑ k, (rsEval W z k)^2 = 1 := by
        rw [energy]
        simp [z, eq_comm]
      refine ⟨rsEval W z, ⟨z, rfl⟩, ?_, ?_⟩
      · intro h
        simp [h] at eu
      · have le := cap.2 (rsEval W z) ⟨z, rfl⟩
        rw [← zero, zero_mul] at le
        rw [eu, div_one, ← zero]
        exact le_antisymm (sq_nonneg _) le
    · have at_i : rsEval W (W i) i = rsScore W i := by simp [rsEval,
      rsScore, sq]
      refine ⟨rsEval W (W i), ⟨W i, rfl⟩, ?_, ?_⟩
      · intro h
        have at_zero : rsEval W (W i) i = 0 := congrFun h i
        rw [at_i] at at_zero
        exact (ne_of_gt pos) at_zero
      · rw [at_i, energy, ← rsScore]
        field_simp
  · rintro q ⟨y, in_range, nz, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 :=
      not_forall.mp (fun h => nz (funext h))
    have pos : 0 < ∑ k, (y k)^2 :=
      (sq_pos_of_ne_zero hk).trans_le (Finset.single_le_sum
        (fun j _ => sq_nonneg (y j)) (Finset.mem_univ k))
    exact (div_le_iff₀ pos).2 (cap.2 y in_range)

/-!

**Proposition 16.4 · Nested ranges.** If two orthonormal frames U and V have nested ranges, with the range of U contained in that of V, then ℓᵢ(U) ≤ ℓᵢ(V) at every row i.

**Proof.** Every admissible constant on the larger range remains admissible on the smaller range. Take the least constant on the larger range and apply the least-constant characterization on the smaller one.
-/

theorem rsNestedScore {s : ℕ} (U : Fin n → Fin r → ℝ)
    (V : Fin n → Fin s → ℝ)
    (uo : ∀ a b : Fin r, ∑ i, U i a * U i b = if a = b then 1 else 0)
    (vo : ∀ a b : Fin s, ∑ i, V i a * V i b = if a = b then 1 else 0)
    (h : Set.range (rsEval U) ⊆ Set.range (rsEval V)) (i : Fin n) :
    rsScore U i ≤ rsScore V i := by
  have bv := (rsLeastScore V vo i).1
  exact (rsLeastScore U uo i).2 ⟨bv.1, fun y hy => bv.2 y (h hy)⟩

/-!

**Corollary 16.5 · Equal ranges.** Two orthonormal frames with the same range have the same score in every row.

**Proof.** Apply the nested-range estimate in both directions. In an application, all that matters is the set of attainable fitted outputs. Rescaling a column by a nonzero factor can be undone on its coefficient. Appending columns gives inclusion of ranges, so the preceding proposition applies to frames representing those ranges.
-/

theorem rsEqualRangeScore {s : ℕ} (U : Fin n → Fin r → ℝ)
    (V : Fin n → Fin s → ℝ)
    (uo : ∀ a b : Fin r, ∑ i, U i a * U i b = if a = b then 1 else 0)
    (vo : ∀ a b : Fin s, ∑ i, V i a * V i b = if a = b then 1 else 0)
    (h : Set.range (rsEval U) = Set.range (rsEval V)) (i : Fin n) :
    rsScore U i = rsScore V i :=
  le_antisymm (rsNestedScore U V uo vo h.le i) (rsNestedScore V U vo uo
    h.ge i)

/-!

**Proposition 16.6 · Read the projector diagonal.** For a real matrix W, the i-th diagonal entry of WWᵀ is the squared length ℓᵢ of row i.

**Proof.** Apply Wᵀ to the coordinate vector with value one at i and zero elsewhere. Its coefficient at a is Wᵢₐ because every other term vanishes. Apply W and read coordinate i to obtain the sum of Wᵢₐ² over a. With orthonormal columns, the row cap and total energy in Chapter 14 give 0 ≤ ℓᵢ ≤ 1 and sum ℓᵢ = r.
-/

theorem rsProjectionDiagonal (W : Fin n → Fin r → ℝ) (i : Fin n) :
    rsEval W (fun a => ∑ j, W j a * (if j = i then 1 else 0)) i =
      rsScore W i := by
  classical
  simp [rsEval, rsScore, sq, Finset.sum_ite_eq']

/-!

## A table that distinguishes size from influence

Let m count the ordinary rows, besides a single solitary row. In the normalized frame the first column has entry one only in that solitary row. The second has entry 1/√m in each ordinary row and zero in the solitary row.
-/

noncomputable def rsTwoRegion (m : ℕ) (i : Fin (m + 1)) (j : Fin 2) : ℝ
  :=
  if i = 0 then (if j = 0 then 1 else 0)
  else (if j = 0 then 0 else (Real.sqrt (m:ℝ))⁻¹)

/-!

**Lemma 16.7 · Two disjoint regions.** For m > 0 the two normalized columns form an orthonormal frame.

**Proof.** The disjoint supports give zero mixed products. The first column has energy one. The positive m lets us square the square root and cancel m against the m equally weighted ordinary rows. The second column also has energy one.
-/

theorem rsRegionGram (m : ℕ) (hm : 0 < m) (a b : Fin 2) :
    ∑ i, rsTwoRegion m i a * rsTwoRegion m i b = if a = b then 1 else 0
      := by
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hs : Real.sqrt (m:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hmR)
  have eq : (m:ℝ) * ((Real.sqrt (m:ℝ))⁻¹ * (Real.sqrt (m:ℝ))⁻¹) = 1 :=
    by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hmR.le, mul_inv_cancel₀
      hmR.ne']
  fin_cases a <;> fin_cases b <;>
    simp [rsTwoRegion, Fin.sum_univ_succ, Fin.succ_ne_zero, eq]

/-!

**Proposition 16.8 · The two regional scores.** For m > 0 the solitary row has score one and the ordinary rows have score 1/m.

**Proof.** At the solitary row only the first column contributes, and it contributes one. At any other row only the second column contributes. Its square is 1/m.
-/

theorem rsRegionScores (m : ℕ) (hm : 0 < m) (i : Fin (m+1)) :
    rsScore (rsTwoRegion m) i = if i = 0 then 1 else (m:ℝ)⁻¹ := by
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  by_cases h0 : i = 0
  · simp [rsScore, rsTwoRegion, h0]
  · simp [rsScore, rsTwoRegion, h0, Fin.sum_univ_two, inv_pow,
    Real.sq_sqrt h.le]

/-!

For the raw design use the value 1/100 in the solitary column and replace the entries in the other column by ones on the ordinary rows.
-/

noncomputable def rsTwoRegionDesign (m : ℕ) (i : Fin (m+1)) (j : Fin 2)
  : ℝ :=
  if i = 0 then (if j = 0 then 1/100 else 0) else (if j = 0 then 0 else
    1)

/-!

**Lemma 16.9 · An explicit change of units.** For m > 0 the raw design and the normalized frame have the same range.

**Proof.** To reproduce a raw output with frame coefficients divide the first raw coefficient by 100 and multiply the second by √m. For the reverse direction multiply the first by 100 and divide the second by √m. Substitute in the solitary and ordinary rows, where respectively only the first and only the second coefficient contributes. The outputs agree on all rows in both directions.
-/

theorem rsRegionRange (m : ℕ) (hm : 0 < m) :
    Set.range (rsEval (rsTwoRegionDesign m)) = Set.range (rsEval
      (rsTwoRegion m)) := by
  have h : Real.sqrt (m:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2
    (Nat.cast_pos.mpr hm))
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    let c : Fin 2 → ℝ := fun j => if j = 0 then z 0 / 100 else
      Real.sqrt m * z 1
    refine ⟨c, ?_⟩
    funext i
    by_cases hi : i = 0
    · norm_num [rsEval, rsTwoRegion, rsTwoRegionDesign,
      Fin.sum_univ_two, hi, c, div_eq_mul_inv, mul_comm]
    · simp [rsEval, rsTwoRegion, rsTwoRegionDesign, Fin.sum_univ_two,
      hi, c, ← mul_assoc, h]
  · rintro ⟨z, rfl⟩
    let c : Fin 2 → ℝ := fun j => if j = 0 then 100 * z 0 else
      (Real.sqrt m)⁻¹ * z 1
    refine ⟨c, ?_⟩
    funext i
    by_cases hi : i = 0
    · norm_num [rsEval, rsTwoRegion, rsTwoRegionDesign,
      Fin.sum_univ_two, hi, c, ← mul_assoc]
    · simp [rsEval, rsTwoRegion, rsTwoRegionDesign, Fin.sum_univ_two,
      hi, c]

/-!

**Exercise 16.10 · A small entry with a large vote.** Take m = 1000 in the raw design. Compare the probabilities of choosing its solitary row by squared raw row lengths and by leverage.

**Solution.** The raw solitary weight is 1/10000 and the 1000 ordinary weights are each one. Divide the solitary weight by their sum to get 1/10000001. The normalized frame has the same range, hence the same leverage scores. Its solitary score is one and the sum of its scores is two, so the leverage probability is 1/2.
-/

theorem rsRareRow :
    rsScore (rsTwoRegionDesign 1000) 0 / (∑ i, rsScore
      (rsTwoRegionDesign 1000) i) =
        1/10000001 ∧
    rsScore (rsTwoRegion 1000) 0 / (∑ i, rsScore (rsTwoRegion 1000) i)
      = 1/2 := by
  have trace : (∑ i, rsScore (rsTwoRegion 1000) i) = 2 :=
    C26.cfMixTotalEnergy (rsTwoRegion 1000) (fun j => by
      simpa [sq] using rsRegionGram 1000 (by decide) j j)
  have norms (i : Fin (1000+1)) : rsScore (rsTwoRegionDesign 1000) i =
      if i = 0 then 1/10000 else 1 := by
    by_cases h : i = 0 <;> norm_num [rsScore, rsTwoRegionDesign, h,
      Fin.sum_univ_two]
  constructor
  · simp only [norms]
    rw [Fin.sum_univ_succ]
    simp only [Fin.succ_ne_zero, ite_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · rw [trace, rsRegionScores 1000 (by decide)]
    simp

/-!

## Removing an observation

Delete row i by retaining every coordinate j different from i. In the frame, the Gram sum is now over retained rows, and the column coefficient space stays the same.

**Lemma 16.11 · The Gram entries after deletion.** For an orthonormal-column frame, the entry at a,b of the Gram matrix after deleting row i is the corresponding identity entry minus WᵢₐWᵢᵦ.

**Proof.** Add back the omitted summand. The recovered sum is the original column inner product, which is the identity entry. Subtract the omitted product.
-/

theorem rsDeletionGram (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (a b : Fin r) :
    ∑ j ∈ Finset.univ.erase i, W j a * W j b =
      (if a = b then 1 else 0) - W i a * W i b := by
  have h := Finset.sum_erase_add Finset.univ (fun j => W j a * W j b)
    (Finset.mem_univ i)
  rw [orth] at h
  linarith

/-!

**Proposition 16.12 · The action of the Gram downdate.** Under the same frame hypothesis, the action of the new Gram matrix on z has coordinate a equal to zₐ minus Wᵢₐ times the i-th reading of Wz.

**Proof.** Multiply the entry formula by the coefficients of z and sum. The identity contribution selects zₐ. Factor Wᵢₐ out of the second sum to obtain the row reading.
-/

theorem rsDeletionAction (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (z : Fin r → ℝ) (a : Fin r) :
    ∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * z b =
      z a - W i a * rsEval W z i := by
  classical
  simp only [rsDeletionGram W orth, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true,
    rsEval, Finset.mul_sum, mul_assoc]

/-!

**Corollary 16.13 · The row and its perpendicular directions.** The new Gram matrix maps wᵢ to (1−ℓᵢ)wᵢ and fixes every coefficient vector whose i-th reading vanishes.

**Proof.** The reading of wᵢ at its own row is ℓᵢ. Substitute that value in the action formula. For a coefficient vector perpendicular to wᵢ, the reading vanishes, so each coordinate is unchanged. When wᵢ is zero every coefficient vector has zero reading. When it is nonzero, wᵢ gives an eigenvector and the remaining action is the identity on its orthogonal complement.
-/

theorem rsDeletionDirections (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (a : Fin r) :
    (∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * W i b =
      (1 - rsScore W i) * W i a) ∧
    (∀ z : Fin r → ℝ, rsEval W z i = 0 →
      ∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * z b = z a) :=
        by
  have reading : rsEval W (W i) i = rsScore W i := by simp [rsEval,
    rsScore, sq]
  constructor
  · rw [rsDeletionAction W orth, reading]
    ring
  · intro z orthogonal
    rw [rsDeletionAction W orth, orthogonal, mul_zero, sub_zero]

/-!

**Proposition 16.14 · A deletion determinant.** In two dimensions the determinant of the rank one downdate with diagonal base tI and vector (a,b) is t times t−a²−b² in parentheses.

**Proof.** Multiply the diagonal terms and subtract the squared off-diagonal entry. The two quartic terms cancel. Taking t equal to one gives the deletion test in the plane.
-/

theorem rsDeletion (t a b : Int) :
    (t-a*a)*(t-b*b) - (a*b)*(a*b) = t*(t-a*a-b*b) := by
  simp only [Int.sub_mul, Int.mul_sub]
  rw [show a*a*(b*b) = a*b*(a*b) by ac_rfl,
      show a*a*t = t*(a*a) by ac_rfl]
  omega

/-!

**Theorem 16.15 · An output supported on the deleted row.** For an orthonormal-column frame the range contains a nonzero output supported only at i exactly when ℓᵢ = 1.

**Proof.** For such an output y, its squared energy is yᵢ² > 0. The admissible bound gives 1 ≤ ℓᵢ after cancellation, and the row cap gives equality. Conversely let ℓᵢ = 1 and take y = Wwᵢ. Its reading at i equals one and the frame identity gives total squared energy one. All other squared coordinates are nonnegative and sum to zero. Thus they vanish, and the retained reading at i witnesses y ≠ 0.
-/

theorem rsDeletionSupport (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) :
    (∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧ ∀ j, j ≠ i → y j = 0) ↔
      rsScore W i = 1 := by
  classical
  have cap : rsScore W i ≤ 1 := C26.cfMixRowCap W orth i
  constructor
  · rintro ⟨y, hy, yn, hyi⟩
    have nz : y i ≠ 0 := by
      intro zero
      apply yn
      funext j
      by_cases eq : j = i
      · subst j
        exact zero
      · exact hyi j eq
    have e : (∑ j, (y j)^2) = (y i)^2 := by
      rw [Finset.sum_eq_single i]
      · intro j _ ne
        rw [hyi j ne, zero_pow (by decide : (2:ℕ) ≠ 0)]
      · simp
    have h := (rsLeastScore W orth i).1.2 y hy
    rw [e, ← one_mul ((y i)^2)] at h
    have c : 1 ≤ rsScore W i :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using h)
        (sq_pos_of_ne_zero nz)
    exact le_antisymm cap c
  · intro one
    let y := rsEval W (W i)
    have yi : y i = 1 := by simpa [y, rsEval, rsScore, sq] using one
    have e : ∑ j, (y j)^2 = 1 := (C26.cfSampleFrameEnergy W orth (W
      i)).trans one
    have rest : ∑ j ∈ Finset.univ.erase i, (y j)^2 = 0 := by
      have sum := Finset.sum_erase_add Finset.univ (fun j => (y j)^2)
        (Finset.mem_univ i)
      rw [e, yi] at sum
      nlinarith
    refine ⟨y, ⟨W i, rfl⟩, ?_, ?_⟩
    · intro h
      have zero : y i = 0 := congrFun h i
      linarith
    · intro j ne
      have nonneg : ∀ k ∈ Finset.univ.erase i, 0 ≤ (y k)^2 := fun _ _
        => sq_nonneg _
      have hj := Finset.single_le_sum nonneg (Finset.mem_erase.mpr ⟨ne,
        Finset.mem_univ j⟩)
      rw [rest] at hj
      nlinarith [sq_nonneg (y j)]

/-!

**Corollary 16.16 · Indistinguishable retained readings.** For an orthonormal-column frame two distinct outputs agree on every retained coordinate exactly when ℓᵢ = 1.

**Proof.** Subtract two distinct outputs that agree on the retained coordinates. The difference is in the range by linearity and is supported only at i. Conversely a nonzero output supported there has the same retained coordinates as the zero output. Apply the preceding equivalence.
-/

theorem rsRestrictionLoses (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) :
    (∃ x ∈ Set.range (rsEval W), ∃ y ∈ Set.range (rsEval W),
        x ≠ y ∧ ∀ j, j ≠ i → x j = y j) ↔ rsScore W i = 1 := by
  rw [← rsDeletionSupport W orth i]
  have sub (a b : Fin r → ℝ) : rsEval W (a - b) = rsEval W a - rsEval W
    b
    := by
    funext j
    simp [rsEval, mul_sub, Finset.sum_sub_distrib]
  have zero : rsEval W 0 = 0 := by funext j; simp [rsEval]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ne, eq⟩
    refine ⟨rsEval W (a - b), ⟨a - b, rfl⟩, ?_, ?_⟩
    · rw [sub]
      exact sub_ne_zero.mpr ne
    · intro j hj
      simpa [sub] using sub_eq_zero.mpr (eq j hj)
  · rintro ⟨y, hy, nz, support⟩
    exact ⟨y, hy, 0, ⟨0, zero⟩, nz, support⟩

/-!

Let A denote the original linear design, whose coefficient space may have redundant columns. Let D delete coordinate i on the output space. The rank of a map is the dimension of its range. To compare ranks, restrict D to the range of A. Its kernel consists of represented outputs that vanish on every retained coordinate.
-/

def rsFrame (W : Fin n → Fin r → ℝ) :
    (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := rsEval W
  map_add' x y := by
    funext i
    simp [rsEval, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp [rsEval, Finset.mul_sum, mul_left_comm]

def rsDelete (i : Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] ({j : Fin n // j ≠ i} → ℝ) where
  toFun y j := y j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-!

**Theorem 16.17 · When deleting a row lowers rank.** Suppose the linear design A and the orthonormal-column frame W have the same output range. The rank of D composed with A is strictly less than the rank of A exactly when ℓᵢ = 1.

**Proof.** The image of D restricted to the range of A equals the image of the composite, since each input to that restriction is an output of A. By rank-nullity, the dimension drops exactly when the restricted kernel has positive dimension, or equivalently has a nonzero vector. In the common range this is a nonzero output of W supported only at i. Apply the preceding support criterion. A coefficient vector killed by A already represents zero and therefore contributes nothing to this restricted kernel.
-/

theorem rsColumnRankDrop {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (same : LinearMap.range A = LinearMap.range (rsFrame W)) (i : Fin
      n) :
    (Module.finrank ℝ (LinearMap.range ((rsDelete i).comp A)) <
      Module.finrank ℝ (LinearMap.range A)) ↔ rsScore W i = 1 := by
  let F := (rsDelete i).comp (LinearMap.range A).subtype
  have images : LinearMap.range F = LinearMap.range ((rsDelete i).comp
    A) := by
    change LinearMap.range ((rsDelete i).comp (LinearMap.range
      A).subtype) = _
    rw [LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype]
  have loss : (Module.finrank ℝ (LinearMap.range F) <
      Module.finrank ℝ (LinearMap.range A)) ↔ LinearMap.ker F ≠ ⊥ := by
    have relation := F.finrank_range_add_finrank_ker
    constructor
    · intro lt bot
      rw [bot, finrank_bot, add_zero] at relation
      omega
    · intro ne
      have pos : 0 < Module.finrank ℝ (LinearMap.ker F) :=
        Nat.pos_of_ne_zero (fun eq => ne (Submodule.finrank_eq_zero.mp
          eq))
      omega
  have supported : LinearMap.ker F ≠ ⊥ ↔
      ∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧ ∀ j, j ≠ i → y j = 0 := by
    rw [ne_eq, Submodule.eq_bot_iff]
    push Not
    constructor
    · rintro ⟨x, hx, nx⟩
      have hx0 : F x = 0 := LinearMap.mem_ker.mp hx
      have frame : x.val ∈ LinearMap.range (rsFrame W) := same ▸
        x.property
      refine ⟨x.val, frame, fun h => nx (Subtype.ext h), ?_⟩
      intro j hj
      exact congrFun hx0 ⟨j, hj⟩
    · rintro ⟨y, hy, ny, vanish⟩
      have frame : y ∈ LinearMap.range (rsFrame W) := hy
      let x : LinearMap.range A := ⟨y, same.symm ▸ frame⟩
      refine ⟨x, LinearMap.mem_ker.mpr ?_, fun h => ny (congrArg
        Subtype.val h)⟩
      funext j
      exact vanish j j.property
  rw [← images, loss, supported, rsDeletionSupport W orth i]

/-!

**Exercise 16.18 · An obligation to several rows.** Suppose three scores, scaled by a common denominator d, have numerators a,b,c summing to twice d. Show that removing two designated rows leaves a total score at most d in the remaining row. Deduce a lower bound for the removed mass. Does this assert that the two rows span?

**Solution.** Since c is at most d, a+b is at least d. This is a trace bound. The first two rows could be identical after normalization, each carrying one half, with the third row carrying a full unit in the other direction. Their total score alone says nothing about independence.
-/

theorem rsRemoved (a b c d : Nat)
    (h : a+b+c = 2*d) (hc : c ≤ d) :
    d ≤ a+b := by
  omega

/-!

To check the counterexample in the exercise, put (1/√2, 0) in the first two rows and (0, 1) in the third.
-/

noncomputable def rsRepeatedPair (i : Fin 3) (j : Fin 2) : ℝ :=
  if i = 2 then (if j = 1 then 1 else 0)
  else (if j = 0 then (Real.sqrt 2)⁻¹ else 0)

/-!

**Lemma 16.19 · The repeated-row frame.** The two columns of this three-row example are orthonormal.

**Proof.** Their supports are disjoint. The first column has two entries with square 1/2. The second column has one entry with square one. These give the two unit diagonal entries and zero mixed entries in the column Gram matrix.
-/

theorem rsRepeatedGram (a b : Fin 2) :
    ∑ i, rsRepeatedPair i a * rsRepeatedPair i b = if a = b then 1 else
      0 := by
  have h : Real.sqrt (2:ℝ) * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have q : (Real.sqrt (2:ℝ))⁻¹ * (Real.sqrt 2)⁻¹ = 1/2 := by
    rw [← mul_inv, h, one_div]
  fin_cases a <;> fin_cases b <;> norm_num [rsRepeatedPair,
    Fin.sum_univ_three, q]

/-!

**Counterexample 16.20 · A full unit of mass can miss a direction.** The first two rows carry leverage mass one but have a common nonzero vector in their nullspace.

**Proof.** The squared lengths are 1/2, 1/2 and one. Evaluate each of the first two rows on the coefficient vector (0, 1). Both readings are zero although the second coordinate of that vector is nonzero. Their total score therefore gives no spanning certificate.
-/

theorem rsMassCounterexample :
    rsScore rsRepeatedPair 0 = 1/2 ∧ rsScore rsRepeatedPair 1 = 1/2 ∧
      rsScore rsRepeatedPair 2 = 1 ∧
    ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ rsEval rsRepeatedPair z 0 = 0 ∧ rsEval
      rsRepeatedPair z 1 = 0 := by
  have h : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, fun j => if j = 1 then 1 else 0, ?_, ?_, ?_⟩
  · norm_num [rsScore, rsRepeatedPair, Fin.sum_univ_two, inv_pow, h]
  · norm_num [rsScore, rsRepeatedPair, Fin.sum_univ_two, inv_pow, h]
  · norm_num [rsScore, rsRepeatedPair, Fin.sum_univ_two]
  · intro hzero
    have eq := congrFun hzero 1
    norm_num at eq
  · norm_num [rsEval, rsRepeatedPair, Fin.sum_univ_two]
  · norm_num [rsEval, rsRepeatedPair, Fin.sum_univ_two]

/-!
-/

end

/-!

# 17. Uniform sampling and coherence

A uniform sample is easy to request from a database. It also permits a diagnostic before any probability calculation. Compare the largest fraction of a unit output that a single row can hold with the fraction expected at an average row.

## Two scales

Let W be a real frame with n rows and r orthonormal columns, and let ℓᵢ be the squared length of its i-th row. For positive n and r, normalize the largest score to μ = n maxᵢ ℓᵢ / r. Some authors use the maximum leverage itself as coherence. The normalization here makes one the coherence of a frame with equal scores. If s is the positive number of draws, the sampled rows are multiplied by √(n/s), so a single read at k contributes (n/s)yₖ² to the squared energy of a fixed output y.

-/

section

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!

**Theorem 17.1 · Coherence controls a single read.** For positive n, r and s and an orthonormal-column frame, a maximizing row exists. Its normalized coherence lies between 1 and n/r. For each unit output in the range and each row k, the scaled squared reading is at most μr/s.

**Proof.** Choose a maximizing row i in the finite nonempty set. The trace identity gives total score r, which is at most nℓᵢ by maximality and gives the lower bound after division by r. The row cap ℓᵢ ≤ 1 gives the upper bound. For a unit output the sharp coordinate bound from Chapter 16 gives yₖ² ≤ ℓₖ ≤ ℓᵢ. Multiply by the positive n/s and substitute the coherence.
-/

theorem rsUniformCoherence {n r s : ℕ} (hn : 0 < n) (hr : 0 < r) (hs :
  0 < s)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
      :
    ∃ i : Fin n, (∀ k, rsScore W k ≤ rsScore W i) ∧
      let c := (n:ℝ) * rsScore W i / r
      1 ≤ c ∧ c ≤ (n:ℝ)/r ∧
      ∀ y ∈ Set.range (rsEval W), (∑ j, (y j)^2) = 1 →
        ∀ k, (n:ℝ)/s * (y k)^2 ≤ c*r/s := by
  obtain ⟨i, largest, total, cap⟩ := cfSampleMaximumNormalizedRow hn W
    orth
  have r0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  refine ⟨i, largest, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ r0).mpr
    rw [one_mul, rsScore]
    exact total
  · exact div_le_div_of_nonneg_right cap r0.le
  · intro y hy unit k
    have visible := (rsLeastScore W orth k).1.2 y hy
    rw [unit,mul_one] at visible
    have dom : (y k)^2 ≤ rsScore W i := visible.trans (largest k)
    calc
      _ ≤ (n:ℝ)/s * rsScore W i :=
        mul_le_mul_of_nonneg_left dom (by positivity)
      _ = _ := by
        have sn : (s:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hs)
        field_simp

/-!

**Proposition 17.2 · The sampled energy has mean one.** Let each of the s positive draws have the uniform law on the n positive rows. For a fixed unit vector y, the expected sum of its scaled squared readings equals one.

**Proof.** The squared coordinates sum to one, so their uniform average is 1/n. They are integrable on the finite row set, and using each marginal law transfers that average to the corresponding draw. Multiplying by n/s gives an expected contribution of 1/s. Sum the s integrals. The argument uses only the marginal laws.
-/

theorem rsUniformEnergy {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (I : Fin s → Ω → Fin n) (law : ∀ i, HasLaw (I i) (uniformOn
      Set.univ) μ)
    (y : Fin n → ℝ) (unit : (∑ j, (y j)^2) = 1) :
    (∫ ω, ∑ k, (n:ℝ)/s * (y (I k ω))^2 ∂μ) = 1 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g (j : Fin n) := (y j)^2
  have gi : Integrable g (uniformOn (Set.univ : Set (Fin n))) := by
    exact integrableOn_univ.mp (IntegrableOn.of_finite (f := g)
      (μ := uniformOn (Set.univ : Set (Fin n))) Set.finite_univ)
  have each (k) : Integrable (fun ω => (n:ℝ)/s * (y (I k ω))^2) μ :=
    ((law k).integrable_comp gi).const_mul _
  have value (k) : (∫ ω, (n:ℝ)/s * (y (I k ω))^2 ∂μ) = 1/(s:ℝ) := by
    rw [integral_const_mul]
    change (n:ℝ)/s * (∫ ω, g (I k ω) ∂μ) = _
    rw [cfSampleUniformAverage (I k) (law k)]
    change (n:ℝ)/s * ((∑ j, (y j)^2)/(n:ℝ)) = _
    rw [unit]
    have hnr : (n:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
    have hsr : (s:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hs)
    field_simp
  rw [integral_finsetSum _ (fun k _ => each k)]
  simp only [value, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (ne_of_gt (Nat.cast_pos.mpr hs))

/-!

**Lemma 17.3 · Charging an exceptional row.** For positive s and d, a single scaled contribution (n/s)(h/d) is at most b/d exactly when nh ≤ sb.

**Proof.** Rewrite the contribution as (nh/s)/d. Clear the positive common denominator d, then multiply both sides by the positive s.
-/

theorem rsChargeReal (n s d h b : ℝ) (hs : 0 < s) (hd : 0 < d) :
    n/s*(h/d) ≤ b/d ↔ n*h ≤ s*b := by
  have eq : n/s*(h/d) = (n*h/s)/d := by rw [div_mul_div_comm, div_div]
  rw [eq, div_le_div_iff_of_pos_right hd]
  rw [div_le_iff₀ hs, mul_comm b s]

/-!

For integer budgets, let the feasibility test be the comparison nh ≤ sb on natural counts.
-/

def rsDrawFits (n h s b : Nat) := n*h ≤ s*b

/-!

**Corollary 17.4 · The rounded budget.** For a positive natural b the integer feasibility test is equivalent to s being at least the integer floor of (nh+b−1)/b.

**Proof.** The floor is at most s precisely when the quotient is strictly less than s+1. Since b is positive, the division rule gives nh+b−1 < (s+1)b. Expand the right side and use the exact subtraction of one from nh+b. The resulting natural inequality is nh ≤ sb.
-/

theorem rsDrawCutoff (n h s b : Nat) (hb : 0 < b) :
    rsDrawFits n h s b ↔ (n*h+b-1)/b ≤ s := by
  unfold rsDrawFits
  rw [show (n*h+b-1)/b ≤ s ↔ (n*h+b-1)/b < s+1 by omega,
      Nat.div_lt_iff_lt_mul hb,Nat.succ_mul]
  omega

/-!

## A rank failure with a known probability

Consider the normalized frame with m ordinary rows and one solitary row from Chapter 16. The two kinds of rows read different coefficients. Repeated observations of just one kind therefore cannot determine both coefficients.

**Lemma 17.5 · All draws in a fixed subset.** For s independent draws, each uniform on n labels, the probability that all draws fall in a subset Q is (|Q|/n)ˢ. The assertion applies to a nonempty set of labels when draws are made, and the empty product equals one.

**Proof.** Write the event as an intersection of the inverse images of Q. Its individual probabilities are the cardinality fraction by the uniform marginal laws. Independence multiplies these factors over the finite index set. Taking the real value of the probability gives the stated power.
-/

theorem rsAllReadsIn {n s : ℕ} (I : Fin s → Ω → Fin n)
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (Q : Finset (Fin n)) :
    μ.real {ω | ∀ i, I i ω ∈ Q} = ((Q.card : ℝ) / n)^s := by
  classical
  have sets_eq : {ω | ∀ i, I i ω ∈ Q} =
      ⋂ i ∈ (Finset.univ : Finset (Fin s)), I i ⁻¹' (Q : Set (Fin n))
        := by
    ext ω
    simp
  have one_draw (i : Fin s) :
    μ (I i ⁻¹' (Q : Set (Fin n))) = (Q.card : ℝ≥0∞) / n := by
    calc
      _ = uniformOn Set.univ (Q : Set (Fin n)) :=
        (law i).measure_eq (p := fun z => z ∈ (Q : Set (Fin n)))
          Q.measurableSet
      _ = _ := by
        simpa using uniformOn_apply_finset (s := Finset.univ) (t := Q)
  rw [sets_eq, Measure.real, ind.measure_inter_preimage_eq_mul
    Finset.univ
    (fun _ _ => Q.measurableSet)]
  simp [one_draw, ENNReal.toReal_div]

/-!

For a deterministic sequence I of row labels, the sampling map takes a full output y to the tuple of readings y at the labels I. The sampled two-region design composes this map with the normalized two-region frame.
-/

def rsSampleCoordinates {m s : ℕ} (I : Fin s → Fin (m+1)) :
    (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin s → ℝ) where
  toFun y i := y (I i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rsRegionSample {m s : ℕ} (I : Fin s → Fin (m+1)) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
  (rsSampleCoordinates I).comp (rsFrame (rsTwoRegion m))

/-!

**Theorem 17.6 · Both regions are necessary and sufficient.** When m is positive, the sampled two-region design has rank two exactly when it samples both kinds of rows.

**Proof.** A solitary reading returns the first coefficient and an ordinary reading returns the second coefficient multiplied by 1/√m. This multiplier is nonzero. Given both readings, equality of two sampled outputs forces equality of each coefficient. If the solitary row is absent, the first unit coefficient vector is killed. If the ordinary rows are absent, the second one is killed. Thus the sampled map is injective exactly when both kinds occur. Rank–nullity in a two-dimensional coefficient space equates injectivity with rank two.
-/

theorem rsRegionSampleRank {m s : ℕ} (hm : 0 < m) (I : Fin s → Fin
  (m+1)) :
    Module.finrank ℝ (LinearMap.range (rsRegionSample I)) = 2 ↔
      ((∃ i, I i = 0) ∧ ∃ i, I i ≠ 0) := by
  let F := rsRegionSample I
  have fz (z : Fin 2 → ℝ) (i : Fin s) (h : I i = 0) : (F z) i = z 0 :=
    by
    change rsEval (rsTwoRegion m) z (I i) = _
    simp [rsEval, rsTwoRegion, h]
  have fn (z : Fin 2 → ℝ) (i : Fin s) (h : I i ≠ 0) :
      (F z) i = (Real.sqrt (m:ℝ))⁻¹ * z 1 := by
    change rsEval (rsTwoRegion m) z (I i) = _
    simp [rsEval, rsTwoRegion, h, Fin.sum_univ_two]
  have rn := F.finrank_range_add_finrank_ker
  have fd : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp [Module.finrank_fintype_fun_eq_card]
  rw [fd] at rn
  have step : Module.finrank ℝ (LinearMap.range F) = 2 ↔
    Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    constructor
    · intro h
      exact Submodule.finrank_eq_zero.mp (by omega)
    · intro h
      rw [h, finrank_bot, add_zero] at rn
      exact rn
  change Module.finrank ℝ (LinearMap.range F) = 2 ↔ _
  rw [step]
  constructor
  · intro hinj
    classical
    constructor
    · by_contra! h
      let e : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
      have killed : F e = F 0 := by
        funext i
        rw [fn e i (h i), fn 0 i (h i)]
        simp [e]
      have z := congrFun (hinj killed) 0
      simp [e] at z
    · by_contra! h
      let e : Fin 2 → ℝ := fun j => if j = 1 then 1 else 0
      have killed : F e = F 0 := by
        funext i
        rw [fz e i (h i), fz 0 i (h i)]
        simp [e]
      have z := congrFun (hinj killed) 1
      simp [e] at z
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ x y h
    have x0 := congrFun h i
    rw [fz x i hi, fz y i hi] at x0
    have x1 := congrFun h j
    rw [fn x j hj, fn y j hj] at x1
    have nz : (Real.sqrt (m:ℝ))⁻¹ ≠ 0 := by positivity
    have x1' := mul_left_cancel₀ nz x1
    funext k
    fin_cases k
    · exact x0
    · exact x1'

/-!

**Lemma 17.7 · Common row scaling preserves injectivity.** Multiplying the sampled reading map by a nonzero common scalar preserves injectivity on the coefficient space.

**Proof.** If the scaled readings of two inputs are equal, cancel the nonzero scalar at every coordinate and use injectivity of the unscaled map. Conversely equal unscaled readings give equal scaled readings by multiplication, so injectivity of the scaled map implies injectivity of the original.
-/

theorem rsRegionSampleScale {m s : ℕ} (I : Fin s → Fin (m+1))
    (c : ℝ) (hc : c ≠ 0) :
    Function.Injective (fun z => c • rsRegionSample I z) ↔
      Function.Injective (rsRegionSample I) := by
  constructor
  · intro h x y eq
    exact h (congrArg (fun out => c • out) eq)
  · intro h x y eq
    apply h
    funext k
    exact mul_left_cancel₀ hc (congrFun eq k)

/-!

**Lemma 17.8 · Two disjoint monochromatic events.** For a positive number s of independent uniform draws, the probability that they are all ordinary or all solitary is (mˢ+1)/(m+1)ˢ.

**Proof.** The two events are disjoint because the first draw cannot have both labels. The all-solitary event is measurable as an intersection of inverse images of a singleton. Apply the subset formula to the m ordinary labels and to the singleton. Add their probabilities using disjointness and combine the denominators.
-/

theorem rsRegionFailureUnion {m s : ℕ} (hs : 0 < s)
    (I : Fin s → Ω → Fin (m+1)) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ) :
    μ.real ({ω | ∀ i, I i ω ≠ 0} ∪ {ω | ∀ i, I i ω = 0}) =
      ((m:ℝ)^s + 1) / (m+1:ℝ)^s := by
  classical
  have hp : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have dis : Disjoint {ω | ∀ i, I i ω ≠ 0} {ω | ∀ i, I i ω = 0} :=
    Set.disjoint_left.mpr fun ω hn hy => hn ⟨0,hs⟩ (hy ⟨0,hs⟩)
  have sm : MeasurableSet {ω | ∀ i, I i ω = 0} := by
    have eq : {ω | ∀ i, I i ω = 0} = ⋂ i, I i ⁻¹' ({0} : Set (Fin
      (m+1))) := by
      ext ω
      simp
    rw [eq]
    exact MeasurableSet.iInter fun i => (meas i)
      (measurableSet_singleton 0)
  have out_eq : {ω | ∀ i, I i ω ≠ 0} =
      {ω | ∀ i, I i ω ∈ (Finset.univ.erase 0 : Finset (Fin (m+1)))} :=
        by
    ext ω
    simp
  have in_eq : {ω | ∀ i, I i ω = 0} =
      {ω | ∀ i, I i ω ∈ ({0} : Finset (Fin (m+1)))} := by
    ext ω
    simp
  rw [measureReal_union dis sm, out_eq, in_eq,
    rsAllReadsIn I ind law, rsAllReadsIn I ind law]
  simp [Finset.card_erase_of_mem, div_pow, add_div, one_div]

/-!

**Corollary 17.9 · The exact rank-failure probability.** For positive m and s under the independent uniform law, the probability that the sampled design has rank different from two is (mˢ+1)/(m+1)ˢ.

**Proof.** By the rank criterion, failure means that one kind of row is absent. In a table with only two kinds this is exactly the union of the all-ordinary and all-solitary events. Take its probability by the preceding lemma.
-/

theorem rsRegionRankFailure {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (I : Fin s → Ω → Fin (m+1)) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ) :
    μ.real {ω | Module.finrank ℝ (LinearMap.range
      (rsRegionSample (fun i => I i ω))) ≠ 2} =
      ((m:ℝ)^s + 1) / (m+1:ℝ)^s := by
  have events : {ω | Module.finrank ℝ (LinearMap.range
      (rsRegionSample (fun i => I i ω))) ≠ 2} =
      {ω | ∀ i, I i ω ≠ 0} ∪ {ω | ∀ i, I i ω = 0} := by
    ext ω
    change Module.finrank ℝ (LinearMap.range (rsRegionSample (fun i =>
      I i ω))) ≠ 2 ↔
      (∀ i, I i ω ≠ 0) ∨ (∀ i, I i ω = 0)
    rw [ne_eq, rsRegionSampleRank hm, not_and_or, not_exists,
      not_exists]
    simp only [not_not]
  rw [events, rsRegionFailureUnion hs I meas ind law]

/-!

**Exercise 17.10 · Four rows.** For three ordinary rows and one solitary row, determine whether eight independent uniform draws meet a failure tolerance of one tenth. Find the first successful positive sample count.

**Solution.** The formula is (3/4)ˢ+(1/4)ˢ. Both bases are in (0,1), so the sum is nonincreasing in s. At eight draws the fraction 6562/65536 exceeds one tenth. At nine draws 19684/262144 is at most one tenth. Monotonicity shows that all smaller positive counts fail and all larger counts pass.
-/

theorem rsFourRowsFirst (s : ℕ) :
    ((3:ℝ)^s + 1) / 4^s ≤ 1/10 ↔ 9 ≤ s := by
  let miss (k : ℕ) := (3/4:ℝ)^k + (1/4:ℝ)^k
  have form (k : ℕ) : ((3:ℝ)^k + 1)/4^k = miss k := by
    simp [miss, add_div, div_pow]
  have anti : Antitone miss := by
    intro a b hab
    apply add_le_add
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have miss8 : (1/10:ℝ) < miss 8 := by norm_num [miss]
  have miss9 : miss 9 ≤ (1/10:ℝ) := by norm_num [miss]
  rw [form]
  constructor
  · intro v
    by_contra! h
    have e := anti (show s ≤ 8 by omega)
    exact (not_lt_of_ge (e.trans v)) miss8
  · exact fun le => (anti le).trans miss9

/-!

## How much can replacement cost?

The event of missing a designated row makes sense for any table, whether or not missing it changes the rank. Consider first a uniformly chosen subset of a specified size.

**Theorem 17.11 · A uniformly chosen subset.** Among N = n+1 rows choose uniformly a subset of size s ≤ N. The probability of missing a designated row is (N−s)/N.

**Proof.** A missing subset is precisely a size-s subset of the remaining n labels. Thus the probability is the binomial count for n labels divided by that for n+1 labels. To relate the counts, count pairs consisting of a chosen size-s subset and one label outside it. Count the subset first to get (N−s) times the total number of subsets. Count the excluded label first to get N times the number of subsets of the other n rows. The denominator is positive when s ≤ N, so division gives the formula, including s=N.
-/

theorem rsUniformSubsetMiss {n s : ℕ}
    [MeasurableSpace (Finset (Fin (n+1)))] [MeasurableSingletonClass
      (Finset (Fin (n+1)))]
    (a : Fin (n+1)) (hs : s ≤ n+1) :
    (uniformOn ((Finset.univ.powersetCard s :
      Finset (Finset (Fin (n+1)))) : Set (Finset (Fin (n+1))))).real
        {Q | a ∉ Q} = ((n+1:ℝ)-s) / (n+1) := by
  classical
  let space := (Finset.univ : Finset (Fin (n+1))).powersetCard s
  let miss := ((Finset.univ : Finset (Fin (n+1))).erase a).powersetCard
    s
  have inter : space.filter (a ∉ ·) = miss := by
    ext Q
    simp only [space, miss, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hQ, hn⟩
      exact ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, hn⟩, hQ⟩
    · rintro ⟨hQ, hcard⟩
      exact ⟨hcard, (Finset.subset_erase.mp hQ).2⟩
  have measured : (uniformOn (space : Set (Finset (Fin (n+1))))).real
       {Q | a ∉ Q} = (miss.card : ℝ) / space.card := by
    have eq : (space : Set (Finset (Fin (n+1)))) ∩ {Q | a ∉ Q} =
        (miss : Set (Finset (Fin (n+1)))) := by
      rw [← inter]
      ext Q
      simp
    rw [Measure.real, uniformOn, cond_apply space.measurableSet, eq,
      Measure.count_apply_finset, Measure.count_apply_finset,
        ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_inv_mul]
    simp
  change (uniformOn (space : Set (Finset (Fin (n+1))))).real {Q | a ∉
    Q} = _
  rw [measured]
  have count₀ : space.card = (n+1).choose s := by
    simp [space, Finset.card_powersetCard]
  have count₁ : miss.card = n.choose s := by
    simp [miss, Finset.card_powersetCard, Finset.card_erase_of_mem]
  rw [count₀, count₁]
  have p : (0:ℝ) < ((n+1).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos hs
  have b : (0:ℝ) < (n:ℝ)+1 := by positivity
  apply (div_eq_div_iff p.ne' b.ne').2
  have eq := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n
    s)
  push_cast [Nat.cast_sub hs] at eq
  simpa only [mul_comm ((n:ℝ)+1-(s:ℝ))] using eq

/-!

**Corollary 17.12 · The finite population threshold.** For a nonempty population of n rows and an allowed size s ≤ n, risk at most one twentieth is equivalent to the cleared bound 19n ≤ 20s.

**Proof.** Multiply the fraction (n−s)/n by the positive denominator and by twenty. Expand twenty times n−s using s ≤ n, then collect terms.
-/

theorem rsWithout (s n : Nat) (h : s ≤ n) :
    20*(n-s) ≤ n ↔ 19*n ≤ 20*s := by
  omega

/-!

For independent sampling with replacement, omitting a designated row is the event that all draws lie in the complement of its singleton. The following calculation connects that event with a logarithmic budget.

**Lemma 17.13 · A designated row is missed.** With s independent uniform draws on n+1 labels, the probability of missing a fixed label is (n/(n+1))ˢ.

**Proof.** Apply the subset formula to the complement of the designated label. Its cardinality is n, obtained by subtracting one from the total.
-/

theorem rsDesignatedMiss {n s : ℕ} (I : Fin s → Ω → Fin (n+1))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (a : Fin (n+1)) :
    μ.real {ω | ∀ i, I i ω ≠ a} = ((n:ℝ)/(n+1))^s := by
  classical
  have eq : {ω | ∀ i, I i ω ≠ a} =
      {ω | ∀ i, I i ω ∈ (Finset.univ.erase a : Finset (Fin (n+1)))} :=
        by
    ext ω
    simp
  rw [eq, rsAllReadsIn I ind law]
  simp [Finset.card_erase_of_mem]

/-!

**Lemma 17.14 · Bounding the logarithm by integration.** For real n>1, the logarithm L = log(n/(n−1)) lies between 1/n and 1/(n−1).

**Proof.** On the closed interval from n−1 to n, the reciprocal is continuous and decreasing. Bound it pointwise between the values at the two ends. Integrate the constant bounds across an interval of length one. The integral of the reciprocal is the stated logarithm.
-/

theorem rsMissLogIntegral (n : ℝ) (hn : 1 < n) :
    1/n ≤ Real.log (n/(n-1)) ∧ Real.log (n/(n-1)) ≤ 1/(n-1) := by
  have le : n-1 ≤ n := by linarith
  have h₁ : 0 < n-1 := by linarith
  have h₂ : 0 < n := by linarith
  have pos (x : ℝ) (hx : x ∈ Set.Icc (n-1) n) : 0 < x := h₁.trans_le
    hx.1
  have integ : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (n-1) n :=
    by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le le]
    exact continuousOn_inv₀.mono fun x hx => (pos x hx).ne'
  have exactLog := integral_inv_of_pos h₁ h₂
  have lower := intervalIntegral.integral_mono_on le
    (intervalIntegrable_const (c := (1/n:ℝ))) integ
    (fun x hx => by
      simpa only [one_div] using inv_anti₀ (pos x hx) hx.2)
  have upper := intervalIntegral.integral_mono_on le integ
    (intervalIntegrable_const (c := (1/(n-1):ℝ)))
    (fun x hx => by simpa only [one_div] using inv_anti₀ h₁ hx.1)
  have width : n-(n-1)=1 := by ring
  rw [exactLog] at lower upper
  rw [intervalIntegral.integral_const, width, one_smul] at lower upper
  exact ⟨lower,upper⟩

/-!

## A second proof using the exponential

The exponential tangent inequality also bounds the logarithm, with a strict lower bound. Strictness will matter at equality in a sufficient budget.

**Lemma 17.15 · A strict lower endpoint.** For n>1, the same logarithm L satisfies 1/n < L ≤ 1/(n−1).

**Proof.** The two exponential identities are exp(L)=n/(n−1) and exp(−L)=(n−1)/n. Since exp(L) ≥ 1+L, the first identity gives the upper bound. For the lower bound, L is positive. If L ≥ 1, positivity gives exp(−L)>1−L. Otherwise the tangent inequality at −L/2 gives exp(−L/2) ≥ 1−L/2 > 0. Square to get exp(−L) ≥ 1−L+L²/4 > 1−L. Substitute the second exponential identity and multiply by n.
-/

theorem rsMissLogTangent (n : ℝ) (hn : 1 < n) :
    let L := Real.log (n/(n-1))
    1/n < L ∧ L ≤ 1/(n-1) := by
  let L := Real.log (n/(n-1))
  have d : 0 < n-1 := sub_pos.mpr hn
  have n0 : 0 < n := by linarith
  have r : 1 < n/(n-1) := (lt_div_iff₀ d).mpr (by linarith)
  have L0 : 0 < L := Real.log_pos r
  have p : Real.exp L = n/(n-1) := Real.exp_log (div_pos n0 d)
  have q : Real.exp (-L) = (n-1)/n := by rw [Real.exp_neg,p,inv_div]
  have strict : 1-L < Real.exp (-L) := by
    by_cases h : L < 1
    · have l : 0 ≤ 1 - L/2 := by linarith
      have b : 1 - L/2 ≤ Real.exp (-L/2) := by
        linarith [Real.add_one_le_exp (-L/2)]
      have square := mul_le_mul b b l (Real.exp_pos _).le
      have ee : Real.exp (-L/2) * Real.exp (-L/2) = Real.exp (-L) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [ee] at square
      nlinarith [sq_pos_of_pos L0]
    · linarith [Real.exp_pos (-L)]
  constructor
  · have d₁ : (1-L)*n < n-1 := (lt_div_iff₀ n0).mp (q ▸ strict)
    apply (div_lt_iff₀ n0).mpr
    nlinarith
  · have d₂ : (L+1)*(n-1) ≤ n :=
      (le_div_iff₀ d).mp (p ▸ Real.add_one_le_exp L)
    apply (le_div_iff₀ d).mpr
    nlinarith

/-!

**Proposition 17.16 · The exact feasibility test.** For n>1 and δ>0, write D=log(1/δ). The test ((n−1)/n)ˢ ≤ δ is equivalent to D ≤ sL.

**Proof.** The base is exp(−L), so its s-th power is exp(−sL). Write δ as exp(log δ). Monotonicity of the exponential gives −sL ≤ log δ, or D ≤ sL.
-/

theorem rsMissLogTest (n δ : ℝ) (hn : 1 < n) (hd : 0 < δ) (s : ℕ) :
    ((n-1)/n)^s ≤ δ ↔ Real.log (1/δ) ≤ (s:ℝ) * Real.log (n/(n-1)) := by
  have n0 : 0 < n := by linarith
  have h : 0 < n/(n-1) := div_pos n0 (sub_pos.mpr hn)
  have hx : (n-1)/n = Real.exp (-Real.log (n/(n-1))) := by
    rw [Real.exp_neg,Real.exp_log h,inv_div]
  calc
    _ ↔ (s:ℝ) * -Real.log (n/(n-1)) ≤ Real.log δ := by
      have e := Real.exp_le_exp (x := (s:ℝ) * -Real.log (n/(n-1)))
        (y := Real.log δ)
      rw [Real.exp_log hd, Real.exp_nat_mul, ← hx] at e
      exact e
    _ ↔ _ := by
      rw [one_div, Real.log_inv]
      constructor <;> intro h' <;> linarith

/-!

**Corollary 17.17 · Necessary and sufficient budget bounds.** For n>1 and 0<δ<1, passing the exact test requires s ≥ (n−1)D. The stronger budget s ≥ nD gives miss probability strictly less than δ.

**Proof.** From D ≤ sL and L ≤ 1/(n−1), multiply through by n−1 to obtain the necessary bound. Under the stronger budget, D is positive and s/n ≥ D. The strict lower bound on L now gives sL > s/n ≥ D. Applying the increasing exponential to −sL < −D proves the strict miss bound. These estimates concern a single missing row, while rank failure in the two-region design counts both monochromatic events.
-/

theorem rsMissLogBudget (n δ : ℝ) (hn : 1 < n) (hd : 0 < δ)
    (hd1 : δ < 1) (s : ℕ) :
    (((n-1)/n)^s ≤ δ → (n-1) * Real.log (1/δ) ≤ (s:ℝ)) ∧
      (n * Real.log (1/δ) ≤ (s:ℝ) → ((n-1)/n)^s < δ) := by
  let L := Real.log (n/(n-1))
  let D := Real.log (1/δ)
  have n0 : 0 < n := by linarith
  have d0 : 0 < n-1 := sub_pos.mpr hn
  have D0 : 0 < D := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have ⟨lo, hi⟩ : 1/n < L ∧ L ≤ 1/(n-1) := rsMissLogTangent n hn
  constructor
  · intro h
    have h' : D ≤ (s:ℝ)*L := (rsMissLogTest n δ hn hd s).mp h
    have bound := h'.trans (mul_le_mul_of_nonneg_left hi
      (Nat.cast_nonneg s))
    rw [mul_one_div] at bound
    exact mul_comm D (n-1) ▸ (le_div_iff₀ d0).mp bound
  · intro budget
    have sp : 0 < (s:ℝ) := (mul_pos n0 D0).trans_le budget
    have b : D < (s:ℝ)*L := by
      have e : D ≤ (s:ℝ)/n :=
        (le_div_iff₀ n0).mpr (by simpa only [mul_comm D n] using
          budget)
      exact e.trans_lt (by simpa only [mul_one_div] using
        mul_lt_mul_of_pos_left lo sp)
    have h : 0 < n/(n-1) := div_pos n0 d0
    have hx : (n-1)/n = Real.exp (-L) := by dsimp [L]; rw
      [Real.exp_neg, Real.exp_log h, inv_div]
    have Deq : D = -Real.log δ := by dsimp [D]; rw [one_div,
      Real.log_inv]
    rw [hx, ← Real.exp_nat_mul, ← Real.exp_log hd, Real.exp_lt_exp]
    rw [Deq] at b
    linarith

/-!

## Flattening the scores

A normalized Hadamard matrix spreads a coordinate direction evenly because each entry has magnitude 1/√n. To see what an adversary can do with a fixed rotation, choose the input after the rotation is known.

**Proposition 17.18 · A coordinate under a flat matrix.** If every matrix entry has square 1/n, applying the matrix to any unit coordinate vector produces an output with each squared entry equal to 1/n.

**Proof.** The matrix-vector sum has one surviving term at every output row. It is the matrix entry in the column selected by the input coordinate. Square and use flatness.
-/

theorem rsFlatRotationCoordinate {n : ℕ} (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1/(n:ℝ)) (a : Fin n) (i : Fin n) :
    (rsEval H (fun j => if j = a then 1 else 0) i)^2 = 1/(n:ℝ) := by
  have entry : rsEval H (fun j => if j = a then 1 else 0) i = H i a :=
    by
    classical
    simp [rsEval, Finset.sum_ite_eq']
  rw [entry, flat]

/-!

**Counterexample 17.19 · A unit input concentrated by a fixed rotation.** For any square real matrix with orthonormal rows and any chosen row a, there is a unit input whose output is the coordinate vector at a.

**Proof.** Take row a itself as the coefficient vector. Its squared length is one by row orthonormality. Applying the matrix takes its inner product with each row i. This is one at a and zero at all other rows.
-/

theorem rsFixedRotationConcentrates {n : ℕ} (H : Fin n → Fin n → ℝ)
    (orth : ∀ i j, ∑ k, H i k * H j k = if i = j then 1 else 0)
    (a : Fin n) :
    ∃ z : Fin n → ℝ, (∑ j, (z j)^2) = 1 ∧
      ∀ i, rsEval H z i = if i = a then 1 else 0 := by
  refine ⟨H a, ?_, ?_⟩
  · simpa [sq] using orth a a
  · exact fun i => orth i a

/-!

**Exercise 17.20 · A two-row rotation.** Verify that dividing the output of (a,b) ↦ (a+b,a−b) by √2 preserves squared length. Compute the normalized readings for the input (1,1).

**Solution.** Expand both squares. The mixed terms cancel, and each pure term appears twice. The positive square root of two has square two, so dividing the readings by it removes this common factor. Substitution of (1,1) gives normalized readings (√2,0).
-/

theorem rsRotationReal (a b : ℝ) :
    ((a+b)/Real.sqrt 2)^2+((a-b)/Real.sqrt 2)^2 = a^2+b^2 ∧
      (1+1:ℝ)/Real.sqrt 2 = Real.sqrt 2 ∧ (1-1:ℝ)/Real.sqrt 2 = 0 := by
  have v : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have nz : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  constructor
  · rw [div_pow,div_pow,v]
    ring
  · constructor
    · apply (div_eq_iff nz).2
      rw [← pow_two, v]
      norm_num
    · simp

/-!
-/

end

/-!

# 18. Which sampling law buys the smallest bound?

In the two-region table of Chapter 16, a uniform draw gives a solitary row the same chance as one ordinary row. A draw that first chooses either region with probability one half gives the solitary row half the total chance. Changing the sampling law can bias the Gram estimate if we keep the old weights.

## A law on a finite table

Let W have n rows and r orthonormal columns. Its row scores ℓᵢ are the squared row lengths. A proposal is a list p of nonnegative weights with sum one. Its categorical law puts the weight pᵢ on the single label i. Whenever we speak of an actual draw with this law, its measurable label has the given law as its distribution.

-/

section

open scoped ENNReal InnerProductSpace
open InnerProductSpace

noncomputable def rsCategorical {n : ℕ} (p : Fin n → ℝ) : Measure (Fin
  n) :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-!

**Lemma 18.1 · A normalized law on labels.** Nonnegative weights with sum one define a probability measure on the labels.

**Proof.** Each point mass has total mass one. Evaluation of the finite sum of weighted point masses on all labels gives the sum of the weights, which is one.
-/

theorem rsCategoricalProbability {n : ℕ} (p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    IsProbabilityMeasure (rsCategorical p) := by
  constructor
  rw [rsCategorical, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => nonneg i), total,
    ENNReal.ofReal_one]

/-!

**Lemma 18.2 · Finite readings are integrable.** Every real reading on the finite labels is integrable for the categorical measure built from real weights.

**Proof.** Under a point mass its absolute integral is the finite absolute value at that point. A finite measure multiplier preserves integrability. Adding the finitely many scaled point masses preserves it as well.
-/

theorem rsCategoricalIntegrable {n : ℕ} (p f : Fin n → ℝ) :
    Integrable f (rsCategorical p) := by
  unfold rsCategorical
  exact integrable_finsetSum_measure.2 fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-!

**Proposition 18.3 · Integrate by weighting the readings.** Under nonnegative weights, the integral of a reading f is the sum of pᵢf(i).

**Proof.** Integrate against the finite sum of scaled point masses, using the previous integrability proof. The integral on each point mass evaluates f at its label. Scaling that measure multiplies the value by the weight, since the weight is nonnegative.
-/

theorem rsCategoricalAverage {n : ℕ} (p f : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) :
    (∫ i, f i ∂rsCategorical p) = ∑ i, p i * f i := by
  unfold rsCategorical
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (nonneg i),
    smul_eq_mul]

/-!

## Scaling and coalescing rows

Let s be a positive number of reads. When position k observes label i with pᵢ>0, it returns row i divided by √(spᵢ). We use the zero row when a label of zero probability enters an algebraic formula. The sampling matrix S implements these readings, so the Gram matrix of the sampled frame SW contains the sum of the products of pairs of returned entries.

-/

noncomputable def rsWeightedRow {n r : ℕ} (s : ℕ) (W : Fin n → Fin r →
  ℝ)
    (p : Fin n → ℝ) (i : Fin n) (a : Fin r) : ℝ :=
  (Real.sqrt ((s:ℝ)*p i))⁻¹ * W i a

/-!

**Lemma 18.4 · One weighted Gram entry.** The product of entries a and b of one weighted row is WᵢₐWᵢᵦ/(spᵢ), using zero at a zero denominator.

**Proof.** Take out the two copies of the same reciprocal square root. Squaring the reciprocal gives the reciprocal of spᵢ because spᵢ is nonnegative. The convention on the inverse of zero gives the same identity at a zero denominator.
-/

theorem rsWeightedEntry {n r : ℕ} (s : ℕ)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (i : Fin n) (a b : Fin r) :
    rsWeightedRow s W p i a * rsWeightedRow s W p i b = W i a * W i b /
      (s*p i) := by
  unfold rsWeightedRow
  calc
    _ = ((Real.sqrt ((s:ℝ)*p i))⁻¹)^2 * (W i a * W i b) := by ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (nonneg
        i))]
      ring

/-!

**Theorem 18.5 · Group all repeated labels.** Fix the sampled labels and let cᵢ count the reads of label i. Replacing the cᵢ copies by one row of weight √(cᵢ/(spᵢ)) preserves every Gram entry.

**Proof.** Partition the read positions into fibers of their label. Each fiber contributes cᵢ times the same product of scaled entries. By the single-entry identity this is WᵢₐWᵢᵦ times cᵢ/(spᵢ). This factor is nonnegative. It is the square of the proposed new multiplier, so the coalesced row gives the same product. Sum over labels. Labels of zero count contribute zero.
-/

theorem rsGroupWeightedRows {n r s : ℕ} (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (I : Fin s → Fin n) (a b : Fin r) :
    let c (i : Fin n) := (Finset.univ.filter fun k => I k = i).card
    let u (i : Fin n) := Real.sqrt ((c i:ℝ)/((s:ℝ)*p i))
    (∑ k, rsWeightedRow s W p (I k) a * rsWeightedRow s W p (I k) b) =
      ∑ i, (u i * W i a) * (u i * W i b) := by
  let c (i : Fin n) := (Finset.univ.filter fun k => I k = i).card
  let u (i : Fin n) := Real.sqrt ((c i:ℝ)/((s:ℝ)*p i))
  let f (i : Fin n) := rsWeightedRow s W p i a * rsWeightedRow s W p i
    b
  have grouping : (∑ i : Fin n, ∑ k ∈ Finset.univ with I k = i, f i) =
      ∑ k, f (I k) :=
    Finset.sum_fiberwise_of_maps_to' (fun _ _ => Finset.mem_univ _) f
  change (∑ k, f (I k)) = ∑ i, (u i * W i a) * (u i * W i b)
  rw [← grouping]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_const, nsmul_eq_mul]
  change (c i:ℝ) * f i = (u i * W i a) * (u i * W i b)
  dsimp [f]
  rw [rsWeightedEntry s W p nonneg]
  calc
    _ = ((c i:ℝ)/((s:ℝ)*p i)) * (W i a * W i b) := by ring
    _ = (u i)^2 * (W i a * W i b) := by
      dsimp [u]
      rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (nonneg i)))]
    _ = _ := by ring

/-!

## Why the Gram matrix is unbiased

First suppose that every row with pᵢ=0 vanishes. Each read has the categorical marginal. Its law may be coupled with the other reads. Expectation here is entrywise, which will let us use the weaker hypothesis of matching marginals.


**Theorem 18.6 · The expected sampled Gram matrix is the identity.** If s>0, columns of W are orthonormal, every zero-probability row vanishes and every read has the law p, the expected product sum in entry a,b is the corresponding identity entry.

**Proof.** Each product is integrable by the finite law. Transport its integral to the row labels and expand the categorical average. On pᵢ>0 the weight cancels pᵢ in the single-entry formula. On pᵢ=0 the row is zero, so the canceled formula gives the same zero value. The column Gram identity now gives the identity entry divided by s for one read. Sum the s expectations to recover the identity.
-/

theorem rsWeightedGramMean {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, p i = 0 → ∀ a, W i a = 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ)
    (a b : Fin r) :
    (∫ ω, ∑ k, rsWeightedRow s W p (I k ω) a *
      rsWeightedRow s W p (I k ω) b ∂μ) = if a = b then 1 else 0 := by
  let f (i : Fin n) := rsWeightedRow s W p i a * rsWeightedRow s W p i
    b
  have fi : Integrable f (rsCategorical p) := rsCategoricalIntegrable p
    f
  have each k : Integrable (fun ω => f (I k ω)) μ :=
    (law k).integrable_comp fi
  change (∫ ω, ∑ k, f (I k ω) ∂μ) = _
  rw [integral_finsetSum _ (fun k _ => each k)]
  have m : Measurable f := measurable_of_countable _
  have eq (k : Fin s) : (∫ ω, f (I k ω) ∂μ) = (if a = b then 1 else 0)
    / (s:ℝ) := by
    change (∫ ω, (f ∘ I k) ω ∂μ) = _
    rw [(law k).integral_comp m.aestronglyMeasurable,
      rsCategoricalAverage p f nonneg,
      ← orth, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    rw [rsWeightedEntry s W p nonneg]
    by_cases z : p i = 0
    · simp [z, support i z a]
    · have s0 : (s:ℝ) ≠ 0 := by positivity
      field_simp
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have sn : (s:ℝ) ≠ 0 := by positivity
  field_simp

/-!

**Lemma 18.7 · Zero score means a zero row.** A row whose score vanishes has every coordinate zero.

**Proof.** The squared coordinates are nonnegative and have sum zero. A positive summand would make the sum positive, so every square is zero. A real coordinate with square zero vanishes.
-/

theorem rsZeroScoreRow {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (hz : rsScore W i = 0) (a : Fin r) : W i a = 0 := by
  unfold rsScore at hz
  have sqz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg
    _)).mp hz
    a (Finset.mem_univ _)
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp sqz

/-!

**Corollary 18.8 · Positive scores are enough for support.** The same Gram expectation holds if every positive-score row has positive proposal weight.

**Proof.** Suppose pᵢ=0. Its score cannot be positive by the support assumption. The score is a sum of squares and is therefore nonnegative, so it is zero. The row then vanishes. This gives the zero-row hypothesis of the preceding Gram expectation theorem.
-/

theorem rsWeightedGramSupport {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ)
    (a b : Fin r) :
    (∫ ω, ∑ k, rsWeightedRow s W p (I k ω) a *
      rsWeightedRow s W p (I k ω) b ∂μ) = if a = b then 1 else 0 := by
  apply rsWeightedGramMean hs W p nonneg orth _ I law
  intro i h a'
  apply rsZeroScoreRow W i _ a'
  apply le_antisymm _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_contra! positive
  exact (ne_of_gt (support i positive)) h

/-!

The identity concerns the Gram matrix before solving a fit. A response vector can still have energy on a row that has no role in the column space.


**Counterexample 18.9 · A response on an unobserved row.** Take the one-column frame (1,0) and response (0,1). A proposal concentrated on the first label preserves the frame Gram but observes no response energy.

**Proof.** The frame and the response each have squared norm one. The second row has score zero, so omitting it is allowed. At the only possible label the scaled frame entry is 1/√s and the scaled response is zero. The s frame squares add to one and the s response squares add to zero.
-/

theorem rsBlindResponse (s : ℕ) (hs : 0 < s) :
    let W : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
    let p : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    rsCategorical p = Measure.dirac 0 ∧
      (∑ i, (W i 0)^2) = 1 ∧
      (∑ i, (b i)^2) = 1 ∧
      (∑ _k : Fin s, (rsWeightedRow s W p 0 0)^2) = 1 ∧
      (∑ _k : Fin s, ((Real.sqrt ((s:ℝ)*p 0))⁻¹ * b 0)^2) = 0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [rsCategorical, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · have sn : (s:ℝ) ≠ 0 := by positivity
    simp [rsWeightedRow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg s), sn]
  · simp

/-!

## The operator contributed by one row

Use a coefficient vector z in the r-dimensional Euclidean space. For a fixed label with positive weight p, write v for the row viewed as a vector in that space. Its Gram operator sends z to v times the inner product of v and z, divided by sp. A real linear operator is positive if it is symmetric and all its quadratic readings are nonnegative.

-/

noncomputable def rsWeightedOuter {r : ℕ} (v : EuclideanSpace ℝ (Fin
  r)) (s p : ℝ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (s*p)⁻¹ • rankOne ℝ v v

/-!

**Lemma 18.10 · Quadratic readings of the weighted row.** The quadratic reading of a weighted row on z is the square of its row reading divided by sp.

**Proof.** Apply the operator to z. The inner product with z pulls out both the factor 1/(sp) and the first inner product with v. The second inner product is the same by real symmetry. Express the row reading in coordinates and combine the two factors into a square.
-/

theorem rsWeightedOperatorForm {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
    ⟪z,rsWeightedOuter v s p z⟫_ℝ = (∑ a, W i a*z a)^2/(s*p) := by
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
  have read : ⟪v,z⟫_ℝ = ∑ a, W i a*z a := by
    simp [PiLp.inner_apply, v, mul_comm]
  have flip : ⟪z,v⟫_ℝ = ⟪v,z⟫_ℝ := real_inner_comm _ _
  change ⟪z,rsWeightedOuter v s p z⟫_ℝ = _
  rw [rsWeightedOuter, smul_apply, rankOne_apply, smul_smul,
    inner_smul_right, flip, read]
  ring

/-!

**Proposition 18.11 · One weighted row is positive.** The rank-one operator for v with nonnegative s and p is positive.

**Proof.** The unscaled outer product is symmetric because the associated bilinear form is the product of two real readings. Its quadratic form is a square. The scalar 1/(sp) is nonnegative, so it preserves symmetry and the sign of every quadratic reading, including the zero operator at a zero denominator.
-/

theorem rsWeightedOuterPositive {r : ℕ} (v : EuclideanSpace ℝ (Fin r))
  (s p : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) : (rsWeightedOuter v s p).IsPositive :=
      by
  exact (isPositive_rankOne_self v).smul_of_nonneg (inv_nonneg.mpr
    (mul_nonneg hs hp))

/-!

**Proposition 18.12 · The row direction and its perpendicular space.** The operator sends v to ‖v‖²v/(sp) and vanishes on all directions perpendicular to v.

**Proof.** At v its inner product is the squared norm. At a perpendicular vector the inner product is zero. Substitute these two readings into the formula for the operator. If v is nonzero and sp is positive, this gives its nonzero eigendirection and the action on the perpendicular complement.
-/

theorem rsWeightedOuterAction {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (s
  p : ℝ) :
    rsWeightedOuter v s p v = (‖v‖^2/(s*p)) • v ∧
      ∀ z, ⟪v,z⟫_ℝ = 0 → rsWeightedOuter v s p z = 0 := by
  constructor
  · rw [rsWeightedOuter, smul_apply, rankOne_apply, smul_smul,
      real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm]
  · intro z h
    rw [rsWeightedOuter, smul_apply, rankOne_apply, h, zero_smul,
      smul_zero]

/-!

**Lemma 18.13 · Exact norm of one weighted row.** For nonnegative s and p the operator norm is ‖v‖²/(sp).

**Proof.** For the unscaled rank-one map, Cauchy–Schwarz bounds the output norm by the product of ‖v‖² and the input norm. If v is nonzero, using a unit vector in its direction attains the bound. If v is zero, the map vanishes. Multiply this exact norm by the absolute value of 1/(sp), which equals 1/(sp).
-/

theorem rsWeightedOuterNorm {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (s p
  : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) :
    ‖rsWeightedOuter v s p‖ = ‖v‖^2/(s*p) := by
  rw [rsWeightedOuter, norm_smul, norm_rankOne, ← sq, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hs hp)), div_eq_mul_inv,
      mul_comm]

/-!

**Proposition 18.14 · A scalar budget bounds every quadratic reading.** For positive s and p, if ℓᵢ≤Bp, the quadratic reading of the weighted row lies between zero and (B/s) times the squared coefficient norm.

**Proof.** The reading is nonnegative by the square formula. Cauchy–Schwarz on the row coordinates bounds its numerator by ℓᵢ times the input energy. Substitute ℓᵢ≤Bp and cancel the positive p in the denominator.
-/

theorem rsWeightedDirectionalCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (p s B : ℝ) (hp : 0 < p) (hs : 0 < s)
    (budget : rsScore W i ≤ B*p) (z : Fin r → ℝ) :
    let q := (∑ a, W i a * z a)^2 / (s*p)
    0 ≤ q ∧ q ≤ (B/s) * ∑ a, (z a)^2 := by
  dsimp
  have den : 0 < s*p := mul_pos hs hp
  constructor
  · exact div_nonneg (sq_nonneg _) den.le
  · apply (div_le_iff₀ den).mpr
    calc
      _ ≤ rsScore W i * ∑ a, (z a)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W i) z
      _ ≤ (B*p)*(∑ a, (z a)^2) :=
        mul_le_mul_of_nonneg_right budget (Finset.sum_nonneg fun _ _ =>
          sq_nonneg _)
      _ = _ := by field_simp






open InnerProductSpace

/-!

**Theorem 18.15 · From the score budget to the operator norm.** For a selected row i with p>0 and s>0, if ℓᵢ≤Bp, its Gram operator is positive and has norm ℓᵢ/(sp)≤B/s.

**Proof.** Put the actual row into the Euclidean coefficient space. Its squared norm is the sum of its coordinate squares, exactly ℓᵢ. Apply positivity and the norm computation. Dividing the budget comparison by the positive sp gives the upper bound.
-/

theorem rsWeightedOperatorCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p B : ℝ) (hs : 0 < s) (hp : 0 < p)
    (budget : rsScore W i ≤ B*p) :
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
    let T := rsWeightedOuter v s p
    T.IsPositive ∧ ‖T‖ = rsScore W i/(s*p) ∧ ‖T‖ ≤ B/s := by
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
  have score : ‖v‖^2 = rsScore W i := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [rsScore, v, Real.norm_eq_abs, sq_abs]
  change (rsWeightedOuter v s p).IsPositive ∧
    ‖rsWeightedOuter v s p‖ = rsScore W i/(s*p) ∧
    ‖rsWeightedOuter v s p‖ ≤ B/s
  refine ⟨rsWeightedOuterPositive v s p hs.le hp.le, ?_, ?_⟩
  · rw [rsWeightedOuterNorm v s p hs.le hp.le, score]
  · rw [rsWeightedOuterNorm v s p hs.le hp.le, score]
    apply (div_le_iff₀ (mul_pos hs hp)).mpr
    calc
      _ ≤ B*p := budget
      _ = _ := by field_simp

/-!

**Corollary 18.16 · Every eigenvalue obeys the same bound.** Under the same assumptions, the absolute value of a real eigenvalue with a nonzero eigenvector is at most B/s.

**Proof.** Take norms in the eigenvector equation. Its left side is bounded by the operator norm times the norm of the eigenvector. Its right side is the absolute eigenvalue times that same vector norm. Cancel the positive vector norm and apply the operator bound.
-/

theorem rsWeightedEigenvalueCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p B : ℝ) (hs : 0 < s) (hp : 0 < p)
    (budget : rsScore W i ≤ B*p) (z : EuclideanSpace ℝ (Fin r))
    (hz : z ≠ 0) (eigenvalue : ℝ)
    (he : rsWeightedOuter (WithLp.toLp 2 (W i)) s p z = eigenvalue • z)
      :
    |eigenvalue| ≤ B/s := by
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
  have action := (rsWeightedOuter v s p).le_opNorm z
  change rsWeightedOuter v s p z = eigenvalue • z at he
  rw [he, norm_smul, Real.norm_eq_abs] at action
  exact (le_of_mul_le_mul_right action (norm_pos_iff.mpr hz)).trans
    (rsWeightedOperatorCap W i s p B hs hp budget).2.2

/-!

## A minimax calculation

Call B feasible if every score satisfies ℓᵢ≤Bpᵢ. For positive-score labels this compares B with the ratio ℓᵢ/pᵢ. The constraint formulation also handles labels where both numbers vanish.


**Lemma 18.17 · Add the budget constraints.** For any finite real scores and weights with sum one, feasibility gives ∑ℓᵢ≤B. At equality every individual constraint is tight.

**Proof.** Sum the individual inequalities and factor out B. If equality holds, the sum of the nonnegative slacks Bpᵢ−ℓᵢ is zero. Thus each slack is zero.
-/

theorem rsScoreBudget {n : ℕ} (l p : Fin n → ℝ) (B : ℝ)
    (psum : ∑ i, p i = 1) (dom : ∀ i, l i ≤ B*p i) :
    (∑ i, l i) ≤ B ∧ ((∑ i, l i) = B → ∀ i, l i = B*p i) := by
  have bsum : ∑ i, B*p i = B := by rw [← Finset.mul_sum, psum, mul_one]
  constructor
  · simpa only [bsum] using Finset.sum_le_sum (s := Finset.univ) (fun i
    _ => dom i)
  · intro total i
    have zero : ∑ j, (B*p j - l j) = 0 := by
      rw [Finset.sum_sub_distrib, bsum, total, sub_self]
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (dom j))).mp zero i (Finset.mem_univ
        _))).symm

/-!

**Theorem 18.18 · The unique optimal law is normalized leverage.** For r>0 and an orthonormal-column frame, the weights ℓᵢ/r are nonnegative, sum to one and attain B=r. Every feasible proposal has B≥r, and attaining r forces these weights on every label.

**Proof.** The sum of the scores is the sum of the squared column norms after interchanging two finite sums, hence r. Divide by r to obtain normalized weights and equality in each feasibility constraint. The preceding lower bound gives B≥r for any proposal. If equality holds, every score equals r times its probability, so division by r fixes the whole law.
-/

theorem rsLeverageOptimal {n r : ℕ} (hr : 0 < r)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    let p₀ : Fin n → ℝ := fun i => rsScore W i / (r:ℝ)
    (∀ i, 0 ≤ p₀ i) ∧ (∑ i, p₀ i) = 1 ∧
      (∀ i, rsScore W i = (r:ℝ)*p₀ i) ∧
      ∀ (p : Fin n → ℝ) (B : ℝ), (∑ i, p i) = 1 →
        (∀ i, rsScore W i ≤ B*p i) →
          (r:ℝ) ≤ B ∧ (B = (r:ℝ) → p = p₀) := by
  have R : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have total : ∑ i, rsScore W i = (r:ℝ) := by
    unfold rsScore
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a : Fin r, (1:ℝ) := Finset.sum_congr rfl fun a _ => by
        simpa [pow_two] using orth a a
      _ = _ := by simp
  dsimp
  refine ⟨fun i => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg
    _) R.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, total, div_self R.ne']
  · intro i
    field_simp
  · intro p B psum dom
    obtain ⟨low, tight⟩ := rsScoreBudget (rsScore W) p B psum dom
    rw [total] at low tight
    refine ⟨low, ?_⟩
    intro eq
    funext i
    have h := tight eq.symm i
    rw [eq] at h
    exact (eq_div_iff R.ne').2 (by rw [mul_comm, h])

/-!
-/

def rsPairBudget (p B : ℝ) := 1 ≤ B*p ∧ 1/9 ≤ B*((1-p)/9)

/-!

**Exercise 18.19 · Two attempts at balance.** Take a table with one solitary row and nine ordinary rows. Compare the least feasible budget when the solitary probability is 1/10, 1/2 or 1/4 and the ordinary probability is divided equally among the nine rows.

**Solution.** The solitary score is one and the ordinary score is one ninth. Dividing by the two probabilities gives ratios 10 and 10/9 for uniform sampling, 2 and 2 for leverage sampling, and 4 and 4/3 for the last proposal. For each proposal a budget is feasible precisely when it dominates both ratios. Their respective maxima are 10, 2 and 4.
-/

theorem rsTwoMassesReal :
    (1:ℝ)/(1/10) = 10 ∧ (1:ℝ)/9/((1-1/10)/9) = 10/9 ∧
    (1:ℝ)/(1/2) = 2 ∧ (1:ℝ)/9/((1-1/2)/9) = 2 ∧
    (1:ℝ)/(1/4) = 4 ∧ (1:ℝ)/9/((1-1/4)/9) = 4/3 ∧
    ∀ B, (rsPairBudget (1/10) B ↔ 10 ≤ B) ∧
      (rsPairBudget (1/2) B ↔ 2 ≤ B) ∧
      (rsPairBudget (1/4) B ↔ 4 ≤ B) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num,
    by norm_num, ?_⟩
  intro B
  unfold rsPairBudget
  grind

/-!

## A support safeguard

A low-cost proposal can miss a row. To maintain a positive chance of seeing every label, use a fraction γ of uniform draws mixed with the proposal.


**Theorem 18.20 · Uniform mixing insures support.** For n>0, 0<γ<1 and scores at most one, the mixture qᵢ=(1−γ)pᵢ+γ/n sums to one and has floor γ/n. It transfers a nonnegative feasible B to B/(1−γ) and always gives the independent bound n/γ.

**Proof.** Sum the weights using the normalization of p. The old term is nonnegative, so the uniform term gives the floor. The mixture is also at least (1−γ)pᵢ. Multiply that inequality by B/(1−γ) to obtain the transferred constraints. Separately, multiplying the floor by n/γ gives one, which dominates every score.
-/

theorem rsUniformSafeguard {n : ℕ} (hn : 0 < n) (p l : Fin n → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (cap : ∀ i, l i ≤ 1) (γ : ℝ) (hg : 0 < γ) (hg1 : γ < 1) :
    let q : Fin n → ℝ := fun i => (1-γ)*p i + γ/(n:ℝ)
    (∑ i, q i) = 1 ∧
      (∀ i, γ/(n:ℝ) ≤ q i) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ i, l i ≤ B*p i) →
        ∀ i, l i ≤ (B/(1-γ))*q i) ∧
      ∀ i, l i ≤ ((n:ℝ)/γ)*q i := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have g0 : 0 < 1-γ := sub_pos.mpr hg1
  dsimp
  refine ⟨?_, fun i => le_add_of_nonneg_left (mul_nonneg g0.le (p0 i)),
    ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, p1, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  · intro B hB dom i
    calc
      l i ≤ B*p i := dom i
      _ = (B/(1-γ))*((1-γ)*p i) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by
        positivity))
        (div_nonneg hB g0.le)
  · intro i
    calc
      l i ≤ 1 := cap i
      _ = ((n:ℝ)/γ)*(γ/(n:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg g0.le (p0 i))) (by
          positivity)

/-!

**Exercise 18.21 · One quarter for insurance.** Use one quarter uniform. Show that six as an old budget implies eight as a new budget. Give a new bound without assuming the old budget.

**Solution.** The transferred factor is 1/(1−1/4), so six becomes eight. The uniform floor is 1/(4n). Multiplying that floor by 4n covers every score under the unit cap, regardless of the old proposal.
-/

theorem rsMixQuarter {n : ℕ} (hn : 0 < n) (p l : Fin n → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (cap : ∀ i, l i ≤ 1) :
    let q : Fin n → ℝ := fun i => (1-1/4)*p i + (1/4)/(n:ℝ)
    (∀ i, l i ≤ (4*(n:ℝ))*q i) ∧
      ((∀ i, l i ≤ 6*p i) → ∀ i, l i ≤ 8*q i) := by
  have res := rsUniformSafeguard hn p l p0 p1 cap (1/4) (by norm_num)
    (by norm_num)
  dsimp
  constructor
  · intro i
    convert res.2.2.2 i using 1; ring
  · intro h i
    convert res.2.2.1 6 (by norm_num) h i using 1; norm_num

/-!
-/

end

/-!

## From weights to observed matrices

Here are the probability and matrix identities behind the chapter's examples. The draw lives on its original probability space. Its law on labels tells us how to transfer an integral or an event to the finite table.

-/

section
open scoped ENNReal

/-!

**Theorem 18.22 · The weight of a single label.** The categorical measure of a singleton is the nonnegative part of the weight at its label.

**Proof.** Evaluate the weighted sum of point masses on that singleton. Every point mass at a different label contributes zero, and the one at the named label contributes its weight.

-/

theorem categorical_singleton {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    rsCategorical p {i} = ENNReal.ofReal (p i) := by
  classical
  rw [rsCategorical, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (measurableSet_singleton i)]
  simp [Pi.single_apply, mul_ite]

/-!

**Theorem 18.23 · Uniform treatment of labels.** Uniform weights assign equal singleton masses to any two labels in a table with m+1 rows.

**Proof.** The singleton identity gives the same weight 1/(m+1) at each label.

-/

theorem uniform_region_label {m : ℕ} (i j : Fin (m+1)) :
    let p : Fin (m+1) → ℝ := fun _ => 1/(m+1:ℝ)
    rsCategorical p {i} = rsCategorical p {j} := by
  dsimp
  rw [categorical_singleton, categorical_singleton]

/-!

In a two-region table with one solitary label and m ordinary ones, the following weights split the mass equally between the regions and share the ordinary mass equally.

-/

noncomputable def halfRegionWeights (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i = 0 then 1/2 else 1/(2*(m:ℝ))

/-!

**Theorem 18.24 · Equal treatment of the two regions.** For m>0, the half-region weights give a probability law that puts mass one half on the solitary label.

**Proof.** The individual weights are nonnegative. The m ordinary labels contribute m copies of 1/(2m), whose sum is one half. Add the solitary half to get one. The singleton formula gives the stated mass.

-/

theorem half_region_law {m : ℕ} (hm : 0 < m) :
    let p := halfRegionWeights m
    IsProbabilityMeasure (rsCategorical p) ∧ rsCategorical p {0} = 1/2
      := by
  dsimp
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨rsCategoricalProbability _ ?_ ?_, ?_⟩
  · intro i
    unfold halfRegionWeights
    split <;> positivity
  · rw [Fin.sum_univ_succ]
    simp [halfRegionWeights, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  · rw [categorical_singleton]
    simp only [halfRegionWeights, ite_true]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num

/-!

**Counterexample 18.25 · Changing the law can change the Gram mean.** Take the one-column frame (1,0). Use a single draw concentrated on the first row and keep the scale from the uniform two-row law. The original Gram entry is one and the expected sampled entry is two.

**Proof.** Squaring the nonzero frame entry gives one. The new law always selects that row. Dividing by the square root of its old probability, one half, multiplies the squared entry by two. The categorical expectation therefore equals two.

-/

theorem stale_uniform_scaling_bias :
    let W : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
    let p : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun _ => 1/2
    (∑ i, (W i 0)^2) = 1 ∧
      (∫ i, (rsWeightedRow 1 W u i 0)^2 ∂rsCategorical p) = 2 := by
  dsimp
  constructor
  · norm_num [Fin.sum_univ_two]
  · rw [rsCategoricalAverage _ _ (by intro i; split <;> norm_num)]
    norm_num [Fin.sum_univ_two, rsWeightedRow, mul_pow, inv_pow,
      Real.sq_sqrt]

/-!

**Theorem 18.26 · The algebraic zero convention.** A zero probability gives a zero scaled row in the formula for every draw count and coordinate.

**Proof.** The square root of s times zero is zero. Lean uses the total inverse, whose value at zero is zero. Multiplying by the row entry leaves zero.

-/

theorem weighted_row_for_zero_probability {n r s : ℕ} (p : Fin n → ℝ)
    (W : Fin n → Fin r → ℝ) (i : Fin n) (a : Fin r) (h : p i = 0) :
    rsWeightedRow s W p i a = 0 := by
  simp [rsWeightedRow, h]

/-!

**Theorem 18.27 · Realized labels have positive weights almost surely.** For a finite tuple of reads with the given categorical marginal, almost surely every observed label has positive weight.

**Proof.** The set of nonpositive weights has categorical mass zero. A point mass at a label outside that set contributes zero, and a label in the set has zero measure multiplier. Transfer this event through each marginal law, then intersect the finitely many probability-one events. Independence is unnecessary.

-/

theorem draws_in_support {n s : ℕ} (p : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ) :
    ∀ᵐ ω ∂μ, ∀ k, 0 < p (I k ω) := by
  rw [ae_all_iff]
  intro k
  rw [← ae_map_iff (p := fun i => 0 < p i) (law k).aemeasurable (by
    exact MeasurableSet.of_discrete), (law k).map_eq]
  rw [ae_iff, rsCategorical, FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
    MeasurableSet.of_discrete]
  by_cases hi : 0 < p i
  · simp [hi]
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hi)]

/-!

For a fixed label sequence I, define S by setting entry k,i to the reciprocal square-root weight when i=I(k), and to zero at every other label.

-/

noncomputable def samplingMatrix {n s : ℕ} (p : Fin n → ℝ)
    (I : Fin s → Fin n) : Matrix (Fin s) (Fin n) ℝ :=
  fun k i => if i = I k then (Real.sqrt ((s:ℝ)*p i))⁻¹ else 0

/-!

**Theorem 18.28 · The sample matrix implements the read.** Row k of SW has precisely the scaled entries at label I(k).

**Proof.** In the finite matrix product all terms except the selected label vanish. Its multiplier is the reciprocal square root in the definition of the weighted row.

-/

theorem sampling_matrix_apply {n r s : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (k : Fin s) (a : Fin r) :
    (samplingMatrix p I * W) k a = rsWeightedRow s W p (I k) a := by
  rw [Matrix.mul_apply]
  unfold samplingMatrix rsWeightedRow
  simp

/-!

**Theorem 18.29 · The sample matrix gives the claimed Gram.** Every entry of (SW)ᵀ(SW) is the sum of the products of the two corresponding returned entries.

**Proof.** Use the matrix product formula, then the transpose entry formula. Substitute the preceding identity for each factor in every summand.

-/

theorem sampling_matrix_gram {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (a b : Fin r) :
    let A := samplingMatrix p I * W
    (A.transpose * A) a b =
      ∑ k, rsWeightedRow s W p (I k) a * rsWeightedRow s W p (I k) b :=
        by
  dsimp
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, sampling_matrix_apply]

/-!

**Theorem 18.30 · The budget constraint covers both cases.** For a nonnegative score and weight, the constraint ℓ≤Bp is equivalent to either p=0 with ℓ=0, or p>0 with ℓ/p≤B.

**Proof.** At p=0 the right side of the original inequality is zero, so nonnegativity forces ℓ=0. At p>0 division by p preserves the relation. Each argument is reversible.

-/

theorem feasible_at_label {l p B : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) :
    l ≤ B*p ↔ (p = 0 ∧ l = 0) ∨ (0 < p ∧ l/p ≤ B) := by
  rcases hp.eq_or_lt with e | pos
  · subst p
    simp [le_antisymm_iff, hl]
  · simp [pos, pos.ne', div_le_iff₀]

/-!

**Theorem 18.31 · Mixing proposals mixes their laws.** For nonnegative weights and 0≤γ≤1, the categorical measure of the mixed weights is the corresponding mixture of the original and uniform measures.

**Proof.** The two terms in each mixed weight are nonnegative. Split the point-mass contribution using addition of scalars, then distribute the sum over labels. Pull the constant factors out of the two sums. This gives the stated identity. For n>0 and an original probability proposal both component measures are probabilities.

-/

theorem categorical_mix {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (γ : ℝ) (hg : 0 ≤ γ) (hg1 : γ ≤ 1) :
    rsCategorical (fun i => (1-γ)*p i + γ/n) =
      ENNReal.ofReal (1-γ) • rsCategorical p +
      ENNReal.ofReal γ • rsCategorical (fun _ => 1/(n:ℝ)) := by
  have hc : 0 ≤ 1-γ := sub_nonneg.mpr hg1
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  simp only [rsCategorical, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_add (mul_nonneg hc (hp i)) (div_nonneg hg hn'),
    div_eq_mul_inv, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hg,
    add_smul, smul_smul, smul_smul, one_div]

/-!

-/

end

/-!

# 19. The variance of a sampled Gram matrix

Two sampling rules can have the same Gram mean and very different errors. We will calculate the expected squared Frobenius error, optimize it over proposals, and turn it into a bound on spectral error. The independent draws in this chapter all have the categorical law of Chapter 18.

## Center the readings

The population reading is any real function f on the row labels. Its first and second moments are the sums of pᵢ f(i) and pᵢ f(i)². The sample average divides the sum of the readings by the positive draw count s.

-/

section
open scoped ProbabilityTheory

/-!

**Lemma 19.1 · Center two equally likely values.** Four times the centered second moment of an equally likely pair a,b equals (a−b)².

**Proof.** The mean is (a+b)/2 and the second moment is (a²+b²)/2. Subtract the squared mean and multiply by four. Expansion leaves (a−b)². The displayed code checks the cleared identity for integer inputs.

-/

theorem rsTwoVariance (a b : Int) :
    2*(a*a+b*b) - (a+b)*(a+b) = (a-b)*(a-b) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

/-!

**Theorem 19.2 · Mean and variance of an independent sample average.** With identical categorical marginals and independent draws, the sample average has the population mean. Its variance is the population second moment minus the squared mean, divided by s.

**Proof.** The finite law makes each reading and its square integrable. Transport their integrals through the marginal maps and use the categorical averaging formula. The variance of each reading is its second moment minus the square of its mean. The readings are independent because they are measurable functions of independent draws. The variance of their sum is the sum of their variances: the centered mixed products have zero expectation by independence. Multiplication by 1/s multiplies variance by 1/s². The s equal terms give the stated result.

-/

theorem categorical_sample_average_variance {n s : ℕ} (hs : 0 < s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p f : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    let first := ∑ i, p i*f i
    let second := ∑ i, p i*(f i)^2
    let average := fun ω => (s:ℝ)⁻¹ * ∑ k, f (I k ω)
    (∫ ω, average ω ∂μ) = first ∧
      Var[average; μ] = (second-first^2)/(s:ℝ) := by
  have probability : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let first := ∑ i, p i*f i
  let second := ∑ i, p i*(f i)^2
  let reads (k : Fin s) (ω : Ω) := f (I k ω)
  have m : Measurable f := measurable_of_countable _
  have msq : Measurable (fun i => (f i)^2) := m.pow_const _
  have eachMean (k : Fin s) : (∫ ω, reads k ω ∂μ) = first := by
    change (∫ ω, (f ∘ I k) ω ∂μ) = _
    rw [(law k).integral_comp m.aestronglyMeasurable,
      rsCategoricalAverage p f np]
  have eachSecond (k : Fin s) : (∫ ω, (reads k ω)^2 ∂μ) = second := by
    change (∫ ω, ((fun i => (f i)^2) ∘ I k) ω ∂μ) = _
    rw [(law k).integral_comp msq.aestronglyMeasurable,
      rsCategoricalAverage p (fun i => (f i)^2) np]
  have eachInt (k : Fin s) : Integrable (reads k) μ :=
    (law k).integrable_comp (rsCategoricalIntegrable p f)
  have eachLp (k : Fin s) : MemLp (reads k) 2 μ := by
    rw [memLp_two_iff_integrable_sq (eachInt k).aestronglyMeasurable]
    exact (law k).integrable_comp (rsCategoricalIntegrable p fun i =>
      (f i)^2)
  have independentReads : iIndepFun reads μ := ind.comp (fun _ => f)
    (fun _ => m)
  have eachVar (k : Fin s) : Var[reads k; μ] = second-first^2 := by
    rw [variance_eq_sub (eachLp k)]
    change (∫ ω, (reads k ω)^2 ∂μ) - (∫ ω, reads k ω ∂μ)^2 = _
    rw [eachMean, eachSecond]
  have s0 : (s:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hs)
  constructor
  · change (∫ ω, (s:ℝ)⁻¹ * ∑ k, reads k ω ∂μ) = first
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => eachInt
      k)]
    simp only [eachMean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ s0, one_mul]
  · have swap : (fun ω => ∑ k, reads k ω) = ∑ k, reads k := by
      funext ω
      simp [Finset.sum_apply]
    change Var[fun ω => (s:ℝ)⁻¹ * ∑ k, reads k ω; μ] = _
    rw [variance_const_mul, swap, IndepFun.variance_sum (fun k _ =>
      eachLp k)
      (fun a _ b _ h => independentReads.indepFun h)]
    simp only [eachVar, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rfl

/-!

**Theorem 19.3 · The centered loss is integrable.** If u is the population mean, the squared difference between the sample average and u is integrable. Its integral equals the variance from the preceding theorem.

**Proof.** The readings are square integrable. A finite sum, multiplication by a scalar and subtraction of a constant preserve square integrability on the probability space. Thus the square of the difference is integrable. Its integral is the variance because the mean of the sample average is u.

-/

theorem categorical_centered_square {n s : ℕ} (hs : 0 < s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p f : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) (u : ℝ)
    (first : ∑ i, p i*f i = u) :
    let err := fun ω => ((s:ℝ)⁻¹ * (∑ k, f (I k ω)) - u)^2
    Integrable err μ ∧ (∫ ω, err ω ∂μ) =
      ((∑ i, p i*(f i)^2)-u^2)/(s:ℝ) := by
  let prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let read (k : Fin s) (ω : Ω) := f (I k ω)
  let avg (ω : Ω) := (s:ℝ)⁻¹ * ∑ k, read k ω
  have each (k) : MemLp (read k) 2 μ := by
    have h : Integrable (read k) μ := (law k).integrable_comp
      (rsCategoricalIntegrable p f)
    rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
    exact (law k).integrable_comp (rsCategoricalIntegrable p fun i =>
      (f i)^2)
  have hsum : MemLp (fun ω => ∑ k, read k ω) 2 μ :=
    memLp_finsetSum Finset.univ (fun k _ => each k)
  have havg : MemLp avg 2 μ := hsum.const_mul _
  have hdiff : MemLp (fun ω => avg ω-u) 2 μ := havg.sub (memLp_const u)
  have hz := (memLp_two_iff_integrable_sq
    hdiff.aestronglyMeasurable).mp hdiff
  have res := categorical_sample_average_variance hs p f np I ind law
  change (∫ ω, avg ω ∂μ) = _ ∧ Var[avg;μ] = _ at res
  rw [first] at res
  refine ⟨hz, ?_⟩
  change (∫ ω, (avg ω-u)^2 ∂μ) = _
  rw [← res.1, ← variance_eq_integral havg.aemeasurable, res.2, res.1]

/-!

## Compute the expected matrix loss

Write W for the orthonormal-column frame. For row i and coordinates a,b, define the single reading as WᵢₐWᵢᵦ/pᵢ, with the total inverse at zero as in Chapter 18. The matrix G takes the sample average entry by entry. The squared Frobenius norm of a matrix is the sum of the squares of its entries.

-/

noncomputable def gramRead {n r : ℕ} (W : Fin n → Fin r → ℝ) (p : Fin n
  → ℝ)
    (a b : Fin r) (i : Fin n) : ℝ :=
  W i a * W i b / p i

noncomputable def meanGram {n r s : ℕ} (W : Fin n → Fin r → ℝ) (p : Fin
  n → ℝ)
    {Ω : Type*} (I : Fin s → Ω → Fin n) (ω : Ω) : Matrix (Fin r) (Fin
      r) ℝ :=
  fun a b => (s:ℝ)⁻¹ * ∑ k, gramRead W p a b (I k ω)

/-!

**Theorem 19.4 · The mean of the reads is the weighted Gram entry.** For nonnegative proposal weights, every entry of G is the sum of the corresponding weighted products of Chapter 18.

**Proof.** Distribute 1/s over the finite sum in the entry. The factor 1/s times 1/pᵢ equals 1/(spᵢ), also for zero denominators in the total-inverse convention. The weighted-entry identity of Chapter 18 gives each product.

-/

theorem mean_gram_entry_eq_scaled {n r s : ℕ}
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    {Ω : Type*} (I : Fin s → Ω → Fin n) (ω : Ω) (a b : Fin r) :
    meanGram W p I ω a b =
      ∑ k, rsWeightedRow s W p (I k ω) a * rsWeightedRow s W p (I k ω)
        b := by
  unfold meanGram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rsWeightedEntry s W p np]
  unfold gramRead
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-!

**Theorem 19.5 · Identify the actual sampled Gram matrix.** For S built from the realized labels at ω, G is exactly (SW)ᵀ(SW).

**Proof.** Fix two entry indices. The sample matrix identity from Chapter 18 makes the Gram entry the sum of weighted products. The preceding lemma gives the same sum for the entry of G. All matrix entries therefore agree.

-/

theorem actual_gram_eq_mean {n r s : ℕ}
    (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i) {Ω : Type*} (I : Fin s → Ω → Fin n)
    (ω : Ω) :
    let A := samplingMatrix p (fun k => I k ω) * W
    A.transpose * A = meanGram W p I ω := by
  dsimp
  ext a b
  rw [sampling_matrix_gram, mean_gram_entry_eq_scaled W p np I ω]

/-!

**Theorem 19.6 · The total second moment is a score sum.** Summing the second moments of all single readings gives ∑ᵢℓᵢ²/pᵢ.

**Proof.** Interchange the finite sums so that the label is fixed first. For positive pᵢ the factor pᵢ cancels one factor of pᵢ in the squared denominator, and both sides are zero when pᵢ=0. The sum of Wᵢₐ²Wᵢᵦ² over both coordinates is the product of two copies of the squared row length, giving ℓᵢ².

-/

theorem gram_second_frob {n r : ℕ} (W : Fin n → Fin r → ℝ) (p : Fin n →
  ℝ) :
    (∑ a, ∑ b, ∑ i, p i*(gramRead W p a b i)^2) =
      ∑ i, (rsScore W i)^2/(p i) := by
  have flip :
      (∑ a, ∑ b, ∑ i, p i*(gramRead W p a b i)^2) =
        ∑ i, ∑ a, ∑ b, p i*(gramRead W p a b i)^2 := by
    calc
      _ = ∑ a, ∑ i, ∑ b, p i*(gramRead W p a b i)^2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [flip]
  refine Finset.sum_congr rfl fun i _ => ?_
  have scalar (a b : Fin r) : p i*(gramRead W p a b i)^2 = (W i a*W i
    b)^2/p i := by
    unfold gramRead
    by_cases h : p i = 0
    · simp [h]
    · field_simp
  simp_rw [scalar, ← Finset.sum_div]
  congr 1
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two,
    rsScore]

/-!

**Theorem 19.7 · Exact expected squared Frobenius loss.** Assume s>0, the columns of W are orthonormal, and positive-score rows have positive weight. With independent draws of the categorical law and nonnegative weights, the loss ‖G−I‖² in Frobenius norm is integrable and has expectation (∑ᵢℓᵢ²/pᵢ−r)/s.

**Proof.** The first moment of each single reading is the identity entry. Indeed positive weights cancel and zero weights have zero rows by the support condition; the remaining column product is the orthonormality identity. Apply the centered-square result at every entry and add the integrals. The second moments sum to the score expression of the preceding theorem. The squares of the identity entries sum to r, one for each diagonal coordinate. Subtract this value and divide by the common s.

-/

theorem expected_gram_frobenius_error {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    let loss := fun ω => ∑ a : Fin r, ∑ b : Fin r,
      (meanGram W p I ω a b - (if a = b then 1 else 0))^2
    Integrable loss μ ∧ (∫ ω, loss ω ∂μ) =
      ((∑ i, (rsScore W i)^2/p i) - (r:ℝ))/(s:ℝ) := by
  classical
  let δ (a b : Fin r) : ℝ := if a = b then 1 else 0
  let Z (a b : Fin r) := gramRead W p a b
  let L (a b : Fin r) (ω : Ω) := (meanGram W p I ω a b - δ a b)^2
  have first (a b : Fin r) : ∑ i, p i*Z a b i = δ a b := by
    rw [show δ a b = ∑ i, W i a * W i b from (orth a b).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Z gramRead
    by_cases zero : p i = 0
    · have score : rsScore W i = 0 := by
        apply le_antisymm _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        by_contra! h
        exact (ne_of_gt (support i h)) zero
      simp [zero, rsZeroScoreRow W i score a]
    · field_simp
  have centered (a b : Fin r) : Integrable (L a b) μ ∧
      (∫ ω, L a b ω ∂μ) = ((∑ i, p i*(Z a b i)^2) - (δ a b)^2)/(s:ℝ) :=
        by
    exact categorical_centered_square hs p (Z a b) np I ind law (δ a b)
      (first a b)
  have innerInt (a : Fin r) : Integrable (fun ω => ∑ b, L a b ω) μ :=
    integrable_finsetSum _ fun b _ => (centered a b).1
  change Integrable (fun ω => ∑ a, ∑ b, L a b ω) μ ∧
    (∫ ω, ∑ a, ∑ b, L a b ω ∂μ) = _
  refine ⟨integrable_finsetSum _ fun a _ => innerInt a, ?_⟩
  rw [integral_finsetSum _ (fun a _ => innerInt a)]
  have integrated (a : Fin r) : (∫ ω, ∑ b, L a b ω ∂μ) =
      ∑ b, ((∑ i, p i*(Z a b i)^2) - (δ a b)^2)/(s:ℝ) := by
    rw [integral_finsetSum _ (fun b _ => (centered a b).1)]
    exact Finset.sum_congr rfl fun b _ => (centered a b).2
  simp_rw [integrated, ← Finset.sum_div, Finset.sum_sub_distrib]
  dsimp [Z]
  rw [gram_second_frob]
  have count : (∑ a : Fin r, ∑ b : Fin r, (δ a b)^2) = (r:ℝ) := by
    simp [δ, ite_pow]
  rw [count]

/-!

## Which proposal minimizes the loss?

The quantity to minimize is ∑ᵢℓᵢ²/pᵢ. The same identity works for any finite list of scores, so we first prove the optimization without assuming an orthonormal frame.

**Proposition 19.8 · Two blocks.** For positive relative weights p,q on two blocks with scores a,b, the excess second moment multiplied by pq equals (aq−bp)².

**Proof.** Use the probabilities p/(p+q) and q/(p+q), then multiply through by pq. Expansion of the two squared expressions leaves the displayed difference square. The code checks the cleared identity over integers.

-/

theorem rsImbalance (a b p q : Int) :
    (p+q)*(a*a*q+b*b*p) - p*q*((a+b)*(a+b)) =
      (a*q-b*p)*(a*q-b*p) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  rw [show p*(a*a*q) = p*q*(a*a) by ac_rfl,
      show q*(b*b*p) = p*q*(b*b) by ac_rfl,
      show q*(a*a*q) = a*q*(a*q) by ac_rfl,
      show p*(b*b*p) = b*p*(b*p) by ac_rfl,
      show p*q*(a*b) = a*q*(b*p) by ac_rfl,
      show p*q*(b*a) = b*p*(a*q) by ac_rfl]
  omega

/-!

**Theorem 19.9 · The excess is a sum of squared slacks.** Let L be the score sum. For normalized weights and zero scores at zero weights, the difference ∑ᵢℓᵢ²/pᵢ−L² equals ∑ᵢ(ℓᵢ−Lpᵢ)²/pᵢ.

**Proof.** At a nonzero weight expand the difference square and divide through. At a zero weight the score vanishes, so the same identity holds by the total inverse. Summing gives the original second moment minus 2L times the score sum plus L² times the weight sum. Substitute L and one.

-/

theorem moment_excess {n : ℕ} (l p : Fin n → ℝ)
    (one : ∑ i, p i = 1) (support : ∀ i, p i = 0 → l i = 0) :
    let L := ∑ i, l i
    (∑ i, (l i)^2/(p i)) - L^2 = ∑ i, (l i - L*p i)^2/(p i) := by
  let L := ∑ i, l i
  have expand (i : Fin n) :
      (l i - L*p i)^2/(p i) = (l i)^2/(p i)-2*L*l i+L^2*p i := by
    by_cases h : p i = 0
    · simp [h,support i h]
    · field_simp
      ring
  change _ - L^2 = ∑ i, (l i - L*p i)^2/(p i)
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ←
    Finset.mul_sum, one]
  change _ - L^2 = _ - 2*L*L + L^2*1
  ring

/-!

**Theorem 19.10 · The lowest second moment and equality.** Under the preceding support and normalization conditions, nonnegative weights give second moment at least L². Equality holds exactly when every score equals L times its weight.

**Proof.** Each squared slack divided by its weight is nonnegative. Hence their sum is nonnegative. If it is zero, each term is zero. At positive weights multiply by the denominator and take the zero square; at zero weights use the support premise. Conversely the claimed equalities make every slack zero.

-/

theorem moment_minimum {n : ℕ} (l p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (support : ∀ i, p i = 0 → l i = 0) :
    let L := ∑ i, l i
    L^2 ≤ ∑ i, (l i)^2/(p i) ∧
      ((∑ i, (l i)^2/(p i)) = L^2 ↔ ∀ i, l i = L*p i) := by
  let L := ∑ i, l i
  have id : (∑ i, (l i)^2/(p i)) - L^2 = ∑ i, (l i-L*p i)^2/(p i) :=
    moment_excess l p one support
  have each (i : Fin n) : 0 ≤ (l i-L*p i)^2/(p i) :=
    div_nonneg (sq_nonneg _) (nonneg i)
  constructor
  · exact sub_nonneg.mp (id.symm ▸ (Finset.sum_nonneg fun i _ => each
    i))
  · constructor
    · intro h i
      have s0 : ∑ i, (l i-L*p i)^2/(p i) = 0 := id.symm.trans (by rw
        [h, sub_self])
      by_cases z : p i = 0
      · simp only [z, mul_zero, support i z]
      · have sel := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => each
        j)).mp
          s0 i (Finset.mem_univ i)
        have zz := (div_eq_zero_iff.mp sel).resolve_right z
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
          zz)
    · intro h
      have zero (i : Fin n) : (l i-L*p i)^2/(p i) = 0 := by
        rw [h i, sub_self]
        simp
      apply sub_eq_zero.mp
      simpa [zero] using id

/-!

**Theorem 19.11 · Normalized scores attain the minimum.** If scores are nonnegative and L>0, weights ℓᵢ/L are nonnegative, sum to one, satisfy the support condition and give second moment L².

**Proof.** Divide the nonnegative scores by L. Their sum is L/L=1, and a zero quotient forces the score to vanish. Every score equals L times its assigned weight, so the equality characterization proves attainment.

-/

theorem leverage_moment_attained {n : ℕ} (l : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ l i) (pos : 0 < ∑ i, l i) :
    let L := ∑ i, l i
    let p (i : Fin n) := l i/L
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, p i = 0 → l i = 0) ∧ (∑ i, (l i)^2/p i) = L^2 := by
  let L := ∑ i, l i
  let p (i : Fin n) := l i/L
  have pn i : 0 ≤ p i := div_nonneg (nonneg i) pos.le
  have p1 : ∑ i, p i = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, div_self (ne_of_gt pos)]
  have ps i (h : p i = 0) : l i = 0 :=
    (div_eq_zero_iff.mp h).resolve_right (ne_of_gt pos)
  refine ⟨pn, p1, ps, (moment_minimum l p pn p1 ps).2.mpr ?_⟩
  intro i
  change l i = L * (l i/L)
  rw [mul_comm L, div_mul_cancel₀ _ (ne_of_gt pos)]

/-!

**Theorem 19.12 · The sum of the frame scores is the rank.** For an orthonormal-column frame with r columns the score sum is r.

**Proof.** Interchange the row and column sums of squared entries. Each column has squared length one. Adding the r contributions gives r.

-/

theorem frame_score_total {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    ∑ i, rsScore W i = (r:ℝ) := by
  unfold rsScore
  rw [Finset.sum_comm]
  calc
    _ = ∑ _a : Fin r, (1:ℝ) := Finset.sum_congr rfl fun a _ => by
      simpa [pow_two] using orth a a
    _ = _ := by simp

/-!

For a matrix A, write frobSquare A for its squared Frobenius norm. The Euclidean operator associated with A simply multiplies vectors by A.

-/

noncomputable def matrixOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin.toContinuousLinearMap

def frobSquare {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

/-!

**Theorem 19.13 · A lower bound for every supported law.** For the independent draws of the exact loss theorem, assume also normalized proposal weights. Then the expected squared Frobenius loss is at least r(r−1)/s.

**Proof.** At a zero weight the support condition and nonnegativity force its score to vanish. The minimum second moment theorem then gives at least r², since the frame score sum is r. Subtract r and divide by the positive sample count in the exact loss identity.

-/

theorem gram_frobenius_loss_minimum_bound {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    (r:ℝ)*((r:ℝ)-1)/(s:ℝ) ≤
      ∫ ω, frobSquare (meanGram W p I ω - 1) ∂μ := by
  classical
  have zero (i) (z : p i = 0) : rsScore W i = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_contra! h
    exact (ne_of_gt (support i h)) z
  have low := (moment_minimum (rsScore W) p np one zero).1
  rw [frame_score_total W orth] at low
  have eq := (expected_gram_frobenius_error hs W p np orth support I
    ind law).2
  have same (ω) :
      frobSquare (meanGram W p I ω - 1) = ∑ a, ∑ b,
        (meanGram W p I ω a b - (if a = b then 1 else 0))^2 := by
    simp [frobSquare, Matrix.one_apply]
  simp_rw [same]
  rw [eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith

/-!

**Theorem 19.14 · The exact loss at leverage sampling.** When r,s are positive and the proposal uses normalized leverage, the squared Frobenius loss is integrable and has expectation r(r−1)/s.

**Proof.** The frame score sum is r, so the leverage weights are nonnegative and positive on all positive scores. They attain second moment r² by the normalization theorem. Insert that value in the exact loss identity and factor the numerator.

-/

theorem leverage_gram_moments {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W
      i/(r:ℝ))) μ) :
    let p := fun i => rsScore W i/(r:ℝ)
    let E := fun ω => meanGram W p I ω - 1
    Integrable (fun ω => frobSquare (E ω)) μ ∧
      (∫ ω, frobSquare (E ω) ∂μ) = (r:ℝ)*((r:ℝ)-1)/(s:ℝ) := by
  classical
  let p := fun i => rsScore W i/(r:ℝ)
  have r0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have nscore (i) : 0 ≤ rsScore W i :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have np (i) : 0 ≤ p i := div_nonneg (nscore i) r0.le
  have support (i) (h : 0 < rsScore W i) : 0 < p i := div_pos h r0
  have total := frame_score_total W orth
  have pos : 0 < ∑ i, rsScore W i := total ▸ r0
  have opt := (leverage_moment_attained (rsScore W) nscore pos).2.2.2
  rw [total] at opt
  change (∑ i, (rsScore W i)^2/p i) = (r:ℝ)^2 at opt
  have same (ω) :
      frobSquare (meanGram W p I ω - 1) = ∑ a, ∑ b,
        (meanGram W p I ω a b - (if a = b then 1 else 0))^2 := by
    simp [frobSquare, Matrix.one_apply]
  have eq := expected_gram_frobenius_error hs W p np orth support I ind
    law
  change Integrable (fun ω => frobSquare (meanGram W p I ω - 1)) μ ∧
    (∫ ω, frobSquare (meanGram W p I ω - 1) ∂μ) = (r:ℝ)*((r:ℝ)-1)/(s:ℝ)
  simp_rw [same]
  refine ⟨eq.1, ?_⟩
  rw [eq.2, opt]
  congr 1
  ring

/-!

**Theorem 19.15 · Rank one is exact almost surely.** For independent leverage samples of a one-column frame and s>0, the sampled Gram equals the identity almost surely.

**Proof.** The exact leverage loss formula gives integral zero at r=1. A nonnegative integrable function with zero integral vanishes almost surely. At each such outcome the finite sum of squared entry errors is zero, so every entry error is zero.

-/

theorem rank_one_leverage_gram_exact {n s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin 1 → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W i)) μ)
      :
    (fun ω => meanGram W (rsScore W) I ω) =ᵐ[μ] (fun _ => 1) := by
  let E (ω : Ω) := meanGram W (rsScore W) I ω - 1
  have law' : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W
    i/(1:ℝ))) μ := by
    simpa [div_one] using law
  have moments := leverage_gram_moments (r:=1) (by decide) hs W orth I
    ind
    (by simpa using law')
  have intAndZero : Integrable (fun ω => frobSquare (E ω)) μ ∧
      (∫ ω, frobSquare (E ω) ∂μ) = 0 := by
    simpa [E, div_one] using moments
  have nonneg : 0 ≤ (fun ω => frobSquare (E ω)) :=
    fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  have ae0 := (integral_eq_zero_iff_of_nonneg nonneg intAndZero.1).mp
    intAndZero.2
  filter_upwards [ae0] with ω h
  change frobSquare (E ω) = 0 at h
  have E0 : E ω = 0 := by
    ext a b
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h a
        (Finset.mem_univ a)
    have hab := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg
      _)).mp
      hrow b (Finset.mem_univ b)
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hab
  exact sub_eq_zero.mp E0

/-!

**Theorem 19.16 · Rank two has positive expected error.** For an orthonormal two-column frame and any supported normalized proposal, finitely many positive independent draws have strictly positive expected squared Frobenius loss.

**Proof.** The lower bound for every supported law gives 2/s, which is strictly positive. Thus exactness almost surely is impossible under these hypotheses.

-/

theorem rank_two_gram_positive_loss {n s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin 2 → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    0 < ∫ ω, frobSquare (meanGram W p I ω - 1) ∂μ := by
  have bound := gram_frobenius_loss_minimum_bound hs W p np one orth
    support I ind law
  exact (show (0:ℝ) < (↑(2:ℕ):ℝ)*((↑(2:ℕ):ℝ)-1)/(s:ℝ) by
    positivity).trans_le bound

/-!

**Exercise 19.17 · When the positive-rank bound vanishes.** For a positive natural rank, the numerator r(r−1) is zero precisely when r=1.

**Solution.** A product of two natural numbers vanishes only if one factor vanishes. The rank is positive, so the predecessor vanishes. Conversely at rank one the predecessor is zero.

-/

theorem rsNoVariance (r : Nat) (h : 0 < r) :
    r*(r-1) = 0 ↔ r = 1 := by
  rw [Nat.mul_eq_zero]
  omega

/-!

## From matrix loss to a failure probability

When a sketch will be used in a least-squares problem, operator error is the relevant condition because it controls every coefficient direction at once. The Frobenius loss is easier to average and gives an elementary bound.

**Theorem 19.18 · Operator norm is bounded by Frobenius norm.** For a real matrix the norm of its Euclidean operator is at most the square root of its squared Frobenius norm.

**Proof.** For any vector x, the square of each output coordinate is at most the squared length of the corresponding row times ‖x‖² by Cauchy–Schwarz. Sum over rows and take the nonnegative square roots. The resulting bound on every vector implies the operator norm bound.

-/

theorem matrix_operator_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin
  n) ℝ) :
    ‖matrixOp A‖ ≤ Real.sqrt (frobSquare A) := by
  have f0 : 0 ≤ frobSquare A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg
      _
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt f0, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, frobSquare, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [matrixOp, LinearMap.coe_toContinuousLinearMap',
    Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

/-!

**Theorem 19.19 · Markov control of operator error.** On a finite measure space with integrable squared Frobenius loss, the measure of operator error greater than ε>0 is at most the integral of that loss divided by ε².

**Proof.** An operator norm above ε forces the squared Frobenius norm to be at least ε² by the preceding comparison and nonnegativity. The operator event is contained in the resulting loss event. Apply Markov’s inequality to the nonnegative integrable loss and divide by the positive ε².

-/

theorem matrix_operator_markov {m n : ℕ} {Ω : Type*} [MeasurableSpace
  Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (A : Ω → Matrix (Fin m) (Fin n)
      ℝ)
    (int : Integrable (fun ω => frobSquare (A ω)) μ) (ε : ℝ) (he : 0 <
      ε) :
    μ.real {ω | ε < ‖matrixOp (A ω)‖} ≤
      (∫ ω, frobSquare (A ω) ∂μ)/ε^2 := by
  have nonneg (ω : Ω) : 0 ≤ frobSquare (A ω) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg
      _
  have incl : {ω | ε < ‖matrixOp (A ω)‖} ⊆ {ω | ε^2 ≤ frobSquare (A ω)}
    := by
    intro ω h
    have up : ε ≤ Real.sqrt (frobSquare (A ω)) :=
      (show ε < ‖matrixOp (A ω)‖ from h).le.trans
        (matrix_operator_le_frobenius (A ω))
    have squared := (sq_le_sq₀ he.le (Real.sqrt_nonneg _)).mpr up
    change ε^2 ≤ frobSquare (A ω)
    simpa only [Real.sq_sqrt (nonneg ω)] using squared
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nonneg) int
    (ε^2)
  have eps2 : 0 < ε^2 := sq_pos_of_pos he
  rw [mul_comm] at m
  exact (measureReal_mono incl).trans ((le_div_iff₀ eps2).mpr m)

/-!

**Theorem 19.20 · Failure probability at the optimal proposal.** With positive rank and draw count and independent leverage sampling, the probability of operator error greater than ε>0 is at most r(r−1)/(sε²).

**Proof.** Use Markov control with the actual Gram error matrix G−I. It applies because the exact leverage theorem also proves integrability. Substitute its expectation and combine the two positive denominators.

-/

theorem leverage_gram_operator_risk {n r s : ℕ} (hr : 0 < r) (hs : 0 <
  s)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W
      i/(r:ℝ))) μ)
    (ε : ℝ) (he : 0 < ε) :
    let p := fun i => rsScore W i/(r:ℝ)
    μ.real {ω | ε < ‖matrixOp (meanGram W p I ω - 1)‖} ≤
      (r:ℝ)*((r:ℝ)-1)/((s:ℝ)*ε^2) := by
  let probability : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let p := fun i => rsScore W i/(r:ℝ)
  let E (ω : Ω) := meanGram W p I ω - 1
  have moments := leverage_gram_moments hr hs W orth I ind law
  change Integrable (fun ω => frobSquare (E ω)) μ ∧ _ = _ at moments
  change μ.real {ω | ε < ‖matrixOp (E ω)‖} ≤ _
  have bound := matrix_operator_markov E moments.1 ε he
  rw [moments.2, div_div] at bound
  exact bound

/-!

**Exercise 19.21 · The elementary bill.** For r=100, ε=1/4 and risk tolerance 1/100, find the least integer sample count certified by this estimate.

**Solution.** The numerator is 9900. Requiring it divided by s/16 to be at most 1/100 means s≥9900·16·100. Multiplication gives 15,840,000. This count is necessary and sufficient for the bound to meet the tolerance. It is a certificate, and the actual risk may be smaller.

-/

theorem rsMarkov (s : Nat) :
    100*(100-1)*16*100 ≤ s ↔ 15840000 ≤ s := by
  omega

/-!

-/

end

/-!

# 20. A simultaneous bound from matrix Chernoff

A direction chosen after the sample may align with the largest error. Controlling errors on a list of coordinate vectors cannot rule out this possibility. We instead control the extreme eigenvalues of the sampled Gram matrix. The trace of a matrix exponential detects either extreme in the appropriate direction, and the expected trace can be bounded because the sampled outer products are independent and positive semidefinite.

We prove the specialization of Tropp's matrix Chernoff bounds for independent draws with a common finite categorical law and an orthonormal frame. The proof begins with a scalar exponential chord, lifts it to positive matrices and iterates a trace bound. The sample may contain repeated labels. Independence concerns the draws, so repetitions are compatible with the calculation. Throughout this chapter I denotes the identity on the coordinate space of the frame. That space has positive dimension in the probability bounds. The zero space is embedded exactly by every sketch.

## From a scalar chord to a trace bound

-/

section

open Matrix Unitary
open MathlibExt.LinearAlgebra.Matrix.GoldenThompsonWanted
open scoped ENNReal InnerProductSpace Matrix

/-!

**Theorem 20.1 · The scalar exponential chord.** For any real tilt θ, positive R, and 0≤x≤R, exp(θx)≤1+x(exp(θR)−1)/R.

**Proof.** Put b=x/R. The number θx is the weighted average of 0 and θR with weights 1−b and b. Convexity of the exponential gives the weighted average of their exponentials as an upper bound. Substituting b gives the displayed expression. This argument applies to a negative tilt as well.

-/

theorem exp_chord (θ R x : ℝ) (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R)
  :
    Real.exp (θ*x) ≤ 1 + ((Real.exp (θ*R) - 1)/R)*x := by
  let b := x/R
  have b0 : 0 ≤ b := div_nonneg hx0 hR.le
  have b1 : b ≤ 1 := (div_le_one hR).2 hxR
  have hb : b*R = x := div_mul_cancel₀ x hR.ne'
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (θ*R))
    (sub_nonneg.mpr b1) b0 (sub_add_cancel 1 b)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one]
    at h
  have arg : b*(θ*R) = θ*x := by rw [← mul_left_comm θ b R, hb]
  rw [arg] at h
  calc
    Real.exp (θ*x) ≤ 1-b+b*Real.exp (θ*R) := h
    _ = 1 + ((Real.exp (θ*R) - 1)/R)*x := by dsimp [b]; ring

/-!

**Theorem 20.2 · Exponentiate in an eigenbasis.** For a real symmetric matrix A, the matrix exponential of θA is diagonal in an orthonormal eigenbasis of A, with entries exp(θλᵢ).

**Proof.** Write A as UDUᵀ. The change of basis commutes with scalar multiplication and with matrix powers. It therefore commutes with their convergent exponential series. In the diagonal matrix the series acts entry by entry.

-/

theorem exp_in_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (θ • A) =
      conjStarAlgAut ℝ _ h.eigenvectorUnitary
        (diagonal (fun i => Real.exp (θ*h.eigenvalues i))) := by
  let F := conjStarAlgAut ℝ (Matrix n n ℝ) h.eigenvectorUnitary
  have diag : F (diagonal h.eigenvalues) = A := by
    simpa only [F, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      using
      h.spectral_theorem.symm
  change NormedSpace.exp (θ • A) =
    F (diagonal (fun i => Real.exp (θ*h.eigenvalues i)))
  have sd : θ • A = F (diagonal (fun i => θ*h.eigenvalues i)) := by
    calc
      θ • A = θ • F (diagonal h.eigenvalues) := congrArg (θ • ·)
        diag.symm
      _ = F (θ • diagonal h.eigenvalues) := (map_smul F θ _).symm
      _ = _ := by rw [← diagonal_smul]; rfl
  calc
    NormedSpace.exp (θ • A) = NormedSpace.exp (F (diagonal (fun i =>
      θ*h.eigenvalues i))) :=
      congrArg NormedSpace.exp sd
    _ = F (NormedSpace.exp (diagonal (fun i => θ*h.eigenvalues i))) :=
      Matrix.exp_units_conj (Unitary.toUnits h.eigenvectorUnitary) _
    _ = F (diagonal (fun i => Real.exp (θ*h.eigenvalues i))) := by
      rw [Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]

/-!

**Theorem 20.3 · The trace is the sum of exponentials.** The trace of exp(θA) is ∑ᵢ exp(θλᵢ).

**Proof.** Use the previous diagonalization. Cyclic permutation of factors in the trace brings Uᵀ next to U. Their product is the identity, so we are left with the diagonal sum.

-/

theorem trace_exp_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ i, Real.exp (θ*h.eigenvalues i)
      := by
  rw [exp_in_eigenbasis A h θ, conjStarAlgAut_apply, trace_mul_cycle,
    coe_star_mul_self, one_mul, trace_diagonal]

/-!

**Theorem 20.4 · One eigenvalue detects a violation.** If θt≤θλᵢ for one eigenvalue, then exp(θt)≤tr exp(θA).

**Proof.** Apply monotonicity of the real exponential to the given comparison. The resulting individual exponential is at most the full sum, because every other term is nonnegative.

-/

theorem trace_exp_bounds_eigenvalue {n : Type*} [Fintype n]
  [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ threshold : ℝ)
    (i : n) (hi : θ*threshold ≤ θ*h.eigenvalues i) :
    Real.exp (θ*threshold) ≤ (NormedSpace.exp (θ • A)).trace := by
  rw [trace_exp_eigenvalues A h θ]
  exact (Real.exp_le_exp.mpr hi).trans
    (Finset.single_le_sum (f := fun j => Real.exp (θ*h.eigenvalues j))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i))

/-!

**Theorem 20.5 · Lift the chord to symmetric matrices.** If A is real symmetric with eigenvalues between 0 and R, the difference I+(exp(θR)−1)A/R−exp(θA) is positive semidefinite.

**Proof.** In an orthonormal eigenbasis the three terms are diagonal. The scalar chord says every entry of their difference is nonnegative. Its quadratic readings are therefore sums of nonnegative terms. The orthogonal coordinate change preserves that property.

-/

theorem exp_chord_psd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ R : ℝ) (hR : 0 < R)
    (lo : ∀ i, 0 ≤ h.eigenvalues i) (hi : ∀ i, h.eigenvalues i ≤ R) :
    (1 + ((Real.exp (θ*R)-1)/R) • A - NormedSpace.exp (θ •
      A)).PosSemidef := by
  let c := (Real.exp (θ*R)-1)/R
  let F := conjStarAlgAut ℝ (Matrix n n ℝ) h.eigenvectorUnitary
  let d (i : n) := 1 + c*h.eigenvalues i - Real.exp (θ*h.eigenvalues i)
  have diag : F (diagonal h.eigenvalues) = A := by
    simpa only [F, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      using
      h.spectral_theorem.symm
  have hed := exp_in_eigenbasis A h θ
  change NormedSpace.exp (θ • A) = F (diagonal (fun i => Real.exp
    (θ*h.eigenvalues i))) at hed
  have form : 1 + c • A - NormedSpace.exp (θ • A) = F (diagonal d) :=
    by
    calc
      _ = F (1 + c • diagonal h.eigenvalues - diagonal (fun i =>
        Real.exp (θ*h.eigenvalues i))) := by
        rw [map_sub, map_add, map_one, map_smul, diag, ← hed]
      _ = _ := by
        congr 1
        ext i j
        by_cases e : i=j
        · subst j
          simp [d, smul_eq_mul]
        · simp [e, smul_eq_mul]
  have hd : (diagonal d).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (exp_chord θ R
      _ hR (lo i) (hi i))
  change (1 + c • A - NormedSpace.exp (θ • A)).PosSemidef
  rw [form]
  simpa only [F, conjStarAlgAut_apply, star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix n n ℝ)

/-!

**Theorem 20.6 · Positivity of the matrix exponential.** The exponential of any real multiple of a real symmetric matrix is positive semidefinite.

**Proof.** Its diagonal entries in the eigenbasis are real exponentials, all strictly positive. A quadratic reading in that basis is the sum of those entries times squared coordinates. In particular it is nonnegative, also in dimension zero.

-/

theorem exp_is_psd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).PosSemidef := by
  rw [exp_in_eigenbasis A h θ]
  have hp : (diagonal (fun i => Real.exp (θ*h.eigenvalues
    i))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => (Real.exp_pos (θ*h.eigenvalues
      i)).le
  simpa only [conjStarAlgAut_apply, star_eq_conjTranspose] using
    hp.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix n n ℝ)

/-!

**Theorem 20.7 · Trace of a product of two positive matrices.** For positive semidefinite A and B, tr(AB)≥0.

**Proof.** Diagonalize A with an orthogonal U and rotate B into the same basis. The diagonal entries of UᵀBU are its quadratic values on coordinate vectors, hence nonnegative. Cyclic permutation identifies tr(AB) with the sum of these diagonal entries times the nonnegative eigenvalues of A.

-/

theorem trace_product_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  let D := diagonal hA.isHermitian.eigenvalues
  let C := star U * B * U
  have hC : C.PosSemidef := by
    simpa only [C, star_eq_conjTranspose] using
      hB.conjTranspose_mul_mul_same U
  have spectral : A = U*D*star U := by
    simpa only [U, D, conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq]
      using hA.isHermitian.spectral_theorem
  calc
    0 ≤ ∑ i, hA.isHermitian.eigenvalues i * C i i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hA.eigenvalues_nonneg i)
        (hC.diag_nonneg)
    _ = (D*C).trace := by simp [Matrix.trace, D, diagonal_mul]
    _ = ((U*D)*(star U*B)).trace := by
      symm
      change ((U*D)*(star U*B)).trace = (D*(star U*B*U)).trace
      rw [Matrix.mul_assoc U D, Matrix.trace_mul_comm U,
        Matrix.mul_assoc D]
    _ = (A*B).trace := by rw [spectral]; simp only [Matrix.mul_assoc]

/-!

**Theorem 20.8 · Compare traces against a positive factor.** If A and C−B are positive semidefinite, then tr(AB)≤tr(AC).

**Proof.** Apply the trace product result to A and C−B, then expand the product and use linearity of trace.

-/

theorem trace_product_mono {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℝ) (hA : A.PosSemidef) (h : (C-B).PosSemidef) :
    (A*B).trace ≤ (A*C).trace := by
  have lower := trace_product_nonneg A (C-B) hA h
  rw [mul_sub, Matrix.trace_sub] at lower
  exact sub_nonneg.mp lower

/-!

**Theorem 20.9 · Average the exponential chord.** For a finite table of symmetric matrices with spectrum between 0 and R, take nonnegative weights summing to one. If their weighted mean is mI, the weighted mean of exp(θX) is bounded in quadratic form order by (1+m(exp(θR)−1)/R)I.

**Proof.** Sum the positive semidefinite chord differences with the stated nonnegative weights. The constant terms sum to I, and the linear terms give the scalar coefficient times mI. The resulting difference is positive semidefinite.

-/

theorem weighted_exponential_chord {n ι : Type*} [Fintype n]
  [DecidableEq n] [Fintype ι]
    (X : ι → Matrix n n ℝ) (w : ι → ℝ) (θ R mean : ℝ) (hR : 0 < R)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hX : ∀ i, (X i).IsHermitian)
    (lo : ∀ i j, 0 ≤ (hX i).eigenvalues j)
    (hi : ∀ i j, (hX i).eigenvalues j ≤ R)
    (iso : ∑ i, w i • X i = mean • (1 : Matrix n n ℝ)) :
    (((1 + (Real.exp (θ*R)-1)/R * mean) : ℝ) • (1 : Matrix n n ℝ) -
      ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef := by
  let c := (Real.exp (θ*R)-1)/R
  have total :
      (∑ i, w i • (1 + c • X i - NormedSpace.exp (θ • X i))).PosSemidef
        :=
    posSemidef_sum Finset.univ fun i _ =>
      (exp_chord_psd (X i) (hX i) θ R hR (lo i) (hi i)).smul (w0 i)
  have const : (∑ i, w i • (1 : Matrix n n ℝ)) = 1 := by
    rw [← Finset.sum_smul, w1, one_smul]
  have lin : (∑ i, w i • (c • X i)) = (c*mean) • (1 : Matrix n n ℝ) :=
    by
    simp_rw [smul_comm (w _) c]
    rw [← Finset.smul_sum, iso, smul_smul]
  change ((1+c*mean) • (1 : Matrix n n ℝ) -
    ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at total
  rw [add_smul, one_smul]
  simpa only [const, lin] using total

/-!

**Theorem 20.10 · One trace step.** For fixed symmetric H, assume the weighted exponential mean is at most αI in quadratic form order. Assume also the Golden–Thompson trace comparison for H and each θXᵢ. The weighted trace after one draw is at most α tr exp(H).

**Proof.** Multiply the individual Golden–Thompson inequalities by the nonnegative weights and sum. Move the sum into the second factor by linearity of trace. The first factor exp(H) is positive, so the trace product comparison gives the desired bound.

-/

theorem trace_step_of_exponential_chord {n ι : Type*} [Fintype n]
  [DecidableEq n] [Fintype ι]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (X : ι → Matrix n n ℝ)
    (w : ι → ℝ) (θ α : ℝ) (w0 : ∀ i, 0 ≤ w i)
    (moment : (α • (1 : Matrix n n ℝ) -
      ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef)
    (gt : ∀ i, (NormedSpace.exp (H+θ • X i)).trace ≤
      (NormedSpace.exp H * NormedSpace.exp (θ • X i)).trace) :
    (∑ i, w i * (NormedSpace.exp (H+θ • X i)).trace) ≤
      α * (NormedSpace.exp H).trace := by
  let E := NormedSpace.exp H
  have epos : E.PosSemidef := by simpa [E] using exp_is_psd H hH 1
  have h := trace_product_mono E _ _ epos moment
  calc
    _ ≤ ∑ i, w i * (E * NormedSpace.exp (θ • X i)).trace :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gt i) (w0
        i)
    _ = (E*(∑ i, w i • NormedSpace.exp (θ • X i))).trace := by
      simp [Finset.mul_sum, Matrix.trace_sum, Matrix.trace_smul]
    _ ≤ (E*(α • (1 : Matrix n n ℝ))).trace := h
    _ = _ := by simp [E, Matrix.trace_smul]

/-!

Define a recursive expected trace. Start with the trace exponential of the current sum. Each recursive step averages the value after one further read, using its categorical weights. The argument of the recursion counts the number of reads still to make.

-/

noncomputable def traceReadAverage {n ι : Type*} [Fintype n]
  [DecidableEq n] [Fintype ι]
    (w : ι → ℝ) (X : ι → Matrix n n ℝ) (θ : ℝ) :
    ℕ → Matrix n n ℝ → ℝ
  | 0, H => (NormedSpace.exp H).trace
  | k+1, H => ∑ i, w i * traceReadAverage w X θ k (H + θ • X i)

/-!

**Theorem 20.11 · Iterate the trace step.** For symmetric summands, nonnegative weights, α≥0 and the preceding one-step hypotheses at each symmetric partial sum, the depth-k recursive average is at most αᵏ tr exp(H).

**Proof.** At depth zero the recursive average is the initial trace. At a successor depth, apply induction to every extended partial sum. These sums remain symmetric. Factor αᵏ out of their weighted sum using nonnegativity, and apply the one-step estimate. The result is αᵏ⁺¹ times the initial trace.

-/

theorem trace_read_average_bound {n ι : Type*} [Fintype n] [DecidableEq
  n] [Fintype ι]
    (w : ι → ℝ) (X : ι → Matrix n n ℝ) (θ α : ℝ) (hα : 0 ≤ α)
    (w0 : ∀ i, 0 ≤ w i) (hX : ∀ i, (X i).IsHermitian)
    (moment : (α • (1 : Matrix n n ℝ) -
      ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef)
    (gt : ∀ (H : Matrix n n ℝ), H.IsHermitian → ∀ i,
      (NormedSpace.exp (H+θ • X i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • X i)).trace)
    (k : ℕ) (H : Matrix n n ℝ) (hH : H.IsHermitian) :
    traceReadAverage w X θ k H ≤ α^k * (NormedSpace.exp H).trace := by
  induction k generalizing H with
  | zero => simp [traceReadAverage]
  | succ k ih =>
    have hh (i) : (H+θ • X i).IsHermitian :=
      hH.add ((hX i).smul (show IsSelfAdjoint θ from rfl))
    calc
      _ ≤ ∑ i, w i * (α^k * (NormedSpace.exp (H+θ • X i)).trace) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _
          (hh i)) (w0 i)
      _ = α^k * ∑ i, w i * (NormedSpace.exp (H+θ • X i)).trace := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ ≤ α^k * (α * (NormedSpace.exp H).trace) :=
        mul_le_mul_of_nonneg_left (trace_step_of_exponential_chord H hH
          X w θ α w0
          moment (gt H hH)) (pow_nonneg hα _)
      _ = _ := by rw [pow_succ, mul_assoc]

/-!

**Theorem 20.12 · Bound the scalar multiplier.** For a positive sample count s and R>0 with sR≥1, α=1+(exp(θR)−1)/(sR) is positive and αˢ≤exp((exp(θR)−1)/R).

**Proof.** The numerator after multiplying α by sR is sR−1+exp(θR), which is positive. Put q=(exp(θR)−1)/(sR). The tangent bound 1+q≤exp(q) and positivity allow raising to the s-th power. Since sq=(exp(θR)−1)/R, this gives the result.

-/

theorem trace_growth_scalar_bound (θ R : ℝ) (s : ℕ)
    (hR : 0 < R) (hs : 0 < s) (hsize : 1 ≤ (s:ℝ)*R) :
    let α := 1+(Real.exp (θ*R)-1)/((s:ℝ)*R)
    0 < α ∧ α^s ≤ Real.exp ((Real.exp (θ*R)-1)/R) := by
  let t := Real.exp (θ*R)-1
  let q := t/((s:ℝ)*R)
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have den : 0 < (s:ℝ)*R := mul_pos sp hR
  have qp : 0 < 1+q := by
    dsimp [q]
    rw [← div_self den.ne', ← add_div]
    apply div_pos _ den
    dsimp [t]
    linarith [Real.exp_pos (θ*R)]
  have ex : 1+q ≤ Real.exp q := by
    simpa only [add_comm] using Real.add_one_le_exp q
  have move : (s:ℝ)*q = t/R := by
    dsimp [q]
    field_simp
  change 0 < 1+q ∧ (1+q)^s ≤ Real.exp (t/R)
  refine ⟨qp, (pow_le_pow_left₀ qp.le ex s).trans_eq ?_⟩
  rw [← Real.exp_nat_mul, move]

/-!

## The law and scale of a single read

Let W be an n by r real matrix with orthonormal columns. For each row index i write wᵢ for its row as a column vector and let pᵢ be the probability of that label. For s draws define the contribution at a positive weight by X(i)=wᵢwᵢᵀ/(spᵢ). The Lean definition uses total division, giving zero when pᵢ=0. The hypothesis that every omitted row vanishes is needed for isotropy.

-/

noncomputable def rowContribution {n r : ℕ} (s : ℕ)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (i : Fin n) : Matrix (Fin
      r) (Fin r) ℝ :=
  vecMulVec (C26.rsWeightedRow s W p i) (C26.rsWeightedRow s W p i)

/-!

**Theorem 20.13 · Each weighted outer product is positive.** The row contribution formed from the square-root-scaled row is positive semidefinite.

**Proof.** Its quadratic reading is the square of the scalar product with the scaled row. This square is nonnegative, and the outer product is symmetric.

-/

theorem row_psd {n r : ℕ} (s : ℕ) (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (i : Fin n) :
    (rowContribution s W p i).PosSemidef := by
  simpa [rowContribution] using posSemidef_vecMulVec_self_star
    (C26.rsWeightedRow s W p i)

/-!

**Theorem 20.14 · The sum is the sampled Gram.** For a fixed tuple of row labels, the sum of their row contribution matrices is (SW)ᵀ(SW).

**Proof.** Compare entries. The entry of the outer product is the product of the two corresponding scaled coordinates. Summing over positions gives exactly the entry of (SW)ᵀ(SW), by the sampling matrix calculation in Chapter 18.

-/

theorem sum_rows_is_gram {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) :
    let A := C26.samplingMatrix p I * W
    ∑ k, rowContribution s W p (I k) = A.transpose * A := by
  dsimp
  ext a b
  rw [C26.sampling_matrix_gram]
  simp [rowContribution, Matrix.sum_apply, vecMulVec_apply]

/-!

**Theorem 20.15 · The mean of one contribution.** With orthonormal columns, a positive draw count s, nonnegative weights and support on every positive-score row, the weighted mean of one row contribution is I/s.

**Proof.** At positive weight pᵢ the probability cancels the factor pᵢ in the denominator spᵢ. A zero weight has zero score and hence a zero row by support. The surviving sum of the entry products is the corresponding entry of WᵀW divided by s.

-/

theorem mean_single_row {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0) :
    ∑ i, p i • rowContribution s W p i =
      ((s:ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext a b
  simp only [rowContribution, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul,
    vecMulVec_apply, Matrix.one_apply]
  rw [← orth, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C26.rsWeightedEntry s W p np]
  by_cases h : p i=0
  · have score : C26.rsScore W i=0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      by_contra! above
      exact (ne_of_gt (support i above)) h
    simp [h, C26.rsZeroScoreRow W i score a]
  · have spos : (s:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hs)
    field_simp

/-!

**Theorem 20.16 · The trace reads the row score.** With nonnegative weights, the trace of one row contribution is ℓᵢ/(spᵢ), using the total inverse convention.

**Proof.** Each diagonal entry is one scaled coordinate squared. By the scaling identity the common divisor is spᵢ, so the sum over coordinates is the squared row length divided by that number. The zero denominator contributes zero by the same convention.

-/

theorem row_trace {n r : ℕ} (s : ℕ) (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) (i : Fin n) :
    (rowContribution s W p i).trace = C26.rsScore W i/((s:ℝ)*p i) := by
  unfold Matrix.trace C26.rsScore
  simp only [Matrix.diag, rowContribution, vecMulVec_apply,
    C26.rsWeightedEntry s W p np]
  rw [Finset.sum_div]
  simp [pow_two]

/-!

**Theorem 20.17 · Every row eigenvalue obeys the budget.** If s>0, B≥0 and ℓᵢ≤Bpᵢ, each eigenvalue of the row contribution is at most B/s.

**Proof.** Every eigenvalue is nonnegative and their sum is the trace. Thus each is at most the trace computed above. At positive weight, divide ℓᵢ≤Bpᵢ by spᵢ. At zero weight the trace is zero, which is at most B/s.

-/

theorem row_eigenvalue_cap {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (B : ℝ) (hB : 0 ≤ B) (i : Fin n) (bound : C26.rsScore W i ≤ B*p i)
    (j : Fin r) :
    (row_psd s W p i).isHermitian.eigenvalues j ≤ B/(s:ℝ) := by
  let h := row_psd s W p i
  have one : h.isHermitian.eigenvalues j ≤ (rowContribution s W p
    i).trace := by
    rw [h.isHermitian.trace_eq_sum_eigenvalues]
    simpa using Finset.single_le_sum (f := h.isHermitian.eigenvalues)
      (fun k _ => h.eigenvalues_nonneg k) (Finset.mem_univ j)
  refine one.trans ?_
  rw [row_trace s W p np]
  rcases (np i).eq_or_lt with zero | pos
  · rw [← zero, mul_zero, div_zero]
    exact div_nonneg hB (Nat.cast_nonneg s)
  · have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
    apply (div_le_iff₀ (mul_pos sp pos)).mpr
    calc
      C26.rsScore W i ≤ B*p i := bound
      _ = (B/(s:ℝ))*((s:ℝ)*p i) := by field_simp

/-!

## From mixtures to the experiment

The probability statements concern measured draws on their original probability space. The finite product law lets us check the expectation by summing over label sequences. All labels, including those of weight zero, may occur in the written sum. Their zero mass removes them.

**Theorem 20.18 · The joint law is a product.** A finite tuple of independent measurable reads with categorical marginals has their product law.

**Proof.** The joint pushforward is the product of the individual pushforwards by independence. Each marginal law identifies its pushforward with the categorical measure. The tuple is measurable up to a null set because each component is.

-/

theorem independent_tuple_law {n s : ℕ} (p : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ) :
    HasLaw (fun ω k => I k ω) (Measure.pi (fun _ : Fin s =>
      C26.rsCategorical p)) μ := by
  refine ⟨AEMeasurable.of_eval (fun k => (law k).aemeasurable), ?_⟩
  rw [ind.map_fun_eq_pi_map (fun k => (law k).aemeasurable)]
  congr 1
  funext k
  exact (law k).map_eq

/-!

**Theorem 20.19 · Multiply the weights on a tuple.** For normalized nonnegative weights, the product measure of a singleton tuple is the product of its coordinate weights.

**Proof.** A singleton tuple is the Cartesian product of its singleton coordinates. The product measure formula multiplies their masses, and each categorical singleton has its specified weight.

-/

theorem product_atom_mass {n s : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i=1) (x : Fin s → Fin n) :
    (Measure.pi (fun _ : Fin s => C26.rsCategorical p)) {x} =
      ∏ k, ENNReal.ofReal (p (x k)) := by
  let probability : IsProbabilityMeasure (C26.rsCategorical p) :=
    C26.rsCategoricalProbability p hp h1
  rw [Measure.pi_singleton]
  simp only [C26.categorical_singleton]

/-!

**Theorem 20.20 · Integrate over finite atoms.** On a finite space with measurable singletons and finite measure, the integral of any real function is the sum of its values times the singleton masses.

**Proof.** Write the measure as the finite sum of point masses scaled by their atom masses. At each point mass the function is integrable, also after scaling by a finite mass. Linearity in the measure gives the finite weighted sum.

-/

theorem finite_integral_atoms {E : Type*} [Fintype E] [MeasurableSpace
  E]
    [MeasurableSingletonClass E] (ν : Measure E) [IsFiniteMeasure ν] (f
      : E → ℝ) :
    (∫ x, f x ∂ν) = ∑ x, (ν {x}).toReal * f x := by
  classical
  have whole : ν = ∑ x : E, ν {x} • Measure.dirac x :=
    (Measure.ae_mem_finset_iff (μ := ν) (s := Finset.univ)).mp (by
      simp)
  have int (x : E) : Integrable f (ν {x} • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top ν {x})
  calc
    _ = ∫ x, f x ∂(∑ y : E, ν {y} • Measure.dirac y) :=
      congrArg (fun m => ∫ x, f x ∂m) whole
    _ = ∑ x, (ν {x}).toReal * f x := by
      rw [integral_finsetSum_measure (fun i _ => int i)]
      simp only [integral_smul_measure, integral_dirac, smul_eq_mul]

/-!

**Theorem 20.21 · Integrate a function of actual reads.** For independent reads with normalized categorical weights, the integral of a real function of the read tuple equals its finite sum with product weights.

**Proof.** Transport the integral through the joint law. Expand the integral over atoms of the product measure, and substitute the product of the singleton weights. All masses are finite, so their real values commute with multiplication.

-/

theorem integrate_independent_tuple {n s : ℕ}
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i=1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ) (F : (Fin s → Fin
      n) → ℝ) :
    (∫ ω, F (fun k => I k ω) ∂μ) = ∑ x, (∏ k, p (x k)) * F x := by
  let probability : IsProbabilityMeasure (C26.rsCategorical p) :=
    C26.rsCategoricalProbability p hp h1
  have joint := independent_tuple_law p I ind law
  have fm : Measurable F := measurable_of_countable _
  change (∫ ω, (F ∘ fun ω k => I k ω) ω ∂μ) = _
  rw [joint.integral_comp fm.aestronglyMeasurable,
    finite_integral_atoms]
  simp_rw [product_atom_mass p hp h1, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (hp _)]

/-!

**Theorem 20.22 · Identify the recursive expectation.** The recursive trace average equals the finite sum over complete read tuples weighted by the product of their weights.

**Proof.** Induct on the tuple length. The empty tuple gives the trace of the initial exponential. At a successor length split a tuple into its first label and its tail. Its probability factor and matrix sum split accordingly. Apply induction with the initial matrix extended by the first tilted term, then sum over the first label.

-/

theorem trace_read_average_eq_sum {n r : ℕ} (w : Fin n → ℝ)
    (X : Fin n → Matrix (Fin r) (Fin r) ℝ) (θ : ℝ) (s : ℕ)
    (H : Matrix (Fin r) (Fin r) ℝ) :
    traceReadAverage w X θ s H =
      ∑ labels : Fin s → Fin n, (∏ k, w (labels k)) *
        (NormedSpace.exp (H + θ • ∑ k, X (labels k))).trace := by
  induction s generalizing H with
  | zero =>
    simp [traceReadAverage]
  | succ s ih =>
    let F (v : Fin (s+1) → Fin n) : ℝ :=
      (∏ k, w (v k)) * (NormedSpace.exp (H + θ • ∑ k, X (v k))).trace
    have reidx := (Fin.consEquiv (fun _ : Fin (s+1) => Fin n)).sum_comp
      F
    change _ = ∑ v, F v
    rw [← reidx, Fintype.sum_prod_type]
    simp only [traceReadAverage, ih]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [F, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, smul_add, add_assoc, mul_assoc]

/-!

## Rates and spectral events

For distortion ε in (0,1), the lower and upper rates are respectively ε+(1−ε)log(1−ε) and (1+ε)log(1+ε)−ε. Their bounds by multiples of ε² will make the count formula explicit.

**Lemma 20.23 · The numerator after clearing denominators.** For integer x, the expression (2+x)²−4(1+x) is x².

**Proof.** Expand both expressions. Their constant and linear terms cancel, leaving the square.

-/

theorem rsDerivative (x : Int) :
    (2+x)*(2+x)-4*(1+x) = x*x := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_one,Int.mul_comm x 2]
  omega

/-!

**Theorem 20.24 · The upper logarithmic comparison.** For x≥0, log(1+x)≥2x/(2+x).

**Proof.** Differentiate the difference. With common denominator (1+x)(2+x)² its numerator is x². The derivative is therefore nonnegative on the interval from zero to x. Integrate the derivative over that interval, using that the original difference is zero at the left endpoint.

-/

theorem upper_log_by_derivative (e : ℝ) (he : 0 ≤ e) :
    2*e/(2+e) ≤ Real.log (1+e) := by
  let f (x : ℝ) := Real.log (1+x) - 2*x/(2+x)
  let g (x : ℝ) := x^2/((1+x)*(2+x)^2)
  have p₁ (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x := by
    rw [Set.uIcc_of_le he] at hx
    linarith [hx.1]
  have p₂ (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 2+x := by
    linarith [p₁ x hx]
  have deriv (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : HasDerivAt f (g x) x :=
    by
    have a := ((hasDerivAt_id x).const_add 1).log (p₁ x hx).ne'
    have b := ((hasDerivAt_id x).const_mul (2:ℝ)).div
      ((hasDerivAt_id x).const_add 2) (p₂ x hx).ne'
    convert a.sub b using 1
    · rfl
    · simp only [id_eq, mul_one, g]
      field_simp [(p₁ x hx).ne', (p₂ x hx).ne']
      ring
  have cont : ContinuousOn g (Set.uIcc 0 e) := by
    exact (continuous_id.pow 2).continuousOn.div
      ((continuous_const.add continuous_id).mul
        ((continuous_const.add continuous_id).pow 2)).continuousOn (fun
          x hx =>
          (mul_pos (p₁ x hx) (sq_pos_of_pos (p₂ x hx))).ne')
  have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt
    deriv
    cont.intervalIntegrable
  have nonneg : 0 ≤ ∫ x in 0..e, g x := by
    apply intervalIntegral.integral_nonneg he
    intro x hx
    have hu : x ∈ Set.uIcc (0:ℝ) e := by simpa [Set.uIcc_of_le he]
      using hx
    exact div_nonneg (sq_nonneg _) (mul_nonneg (p₁ x hu).le (sq_nonneg
      _))
  rw [fundamental] at nonneg
  simpa [f, sub_nonneg] using nonneg

/-!

**Theorem 20.25 · Simplify the two scalar rates.** For 0≤ε<1, the lower-tail rate ε+(1−ε)log(1−ε) is at least ε²/2, and the upper-tail rate (1+ε)log(1+ε)−ε is at least ε²/3.

**Proof.** The rates vanish at zero. Their derivatives at x are −log(1−x) and log(1+x). For 0≤x≤ε, the first is at least x by the logarithm tangent bound, and the second is at least 2x/(2+x)≥2x/3 by the preceding comparison. Integrating these lower bounds proves both inequalities.

-/

theorem chernoff_rates (e : ℝ) (he : 0 ≤ e) (h1 : e < 1) :
    e^2/2 ≤ e+(1-e)*Real.log (1-e) ∧
      e^2/3 ≤ (1+e)*Real.log (1+e)-e := by
  have plus (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x := by
    rw [Set.uIcc_of_le he] at hx
    linarith [hx.1]
  have minus (x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x := by
    rw [Set.uIcc_of_le he] at hx
    linarith [hx.2]
  have ip : IntervalIntegrable (fun x => Real.log (1+x)) volume 0 e :=
    ((continuous_const.add continuous_id).continuousOn.log
      (fun x h => (plus x h).ne')).intervalIntegrable
  have im : IntervalIntegrable (fun x => -Real.log (1-x)) volume 0 e :=
    ((continuous_const.sub continuous_id).continuousOn.log
      (fun x h => (minus x h).ne')).neg.intervalIntegrable
  have ep := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (1+x)*Real.log (1+x)-x)
    (fun x hx => by
      have a := (hasDerivAt_id x).const_add 1
      have b := a.log (plus x hx).ne'
      convert (a.mul b).sub (hasDerivAt_id x) using 1
      · rfl
      · simp only [id_eq, one_mul]
        field_simp [(plus x hx).ne']
        ring) ip
  have em := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x+(1-x)*Real.log (1-x))
    (fun x hx => by
      have a := (hasDerivAt_id x).const_sub 1
      have b := a.log (minus x hx).ne'
      convert (hasDerivAt_id x).add (a.mul b) using 1
      · rfl
      · simp only [id_eq]
        field_simp [(minus x hx).ne']
        ring) im
  constructor
  · have h := intervalIntegral.integral_mono_on he
      (continuous_id.intervalIntegrable 0 e) im (fun x hx => by
        have hu : x ∈ Set.uIcc (0:ℝ) e := by simpa [Set.uIcc_of_le he]
          using hx
        exact show x ≤ -Real.log (1-x) by
          linarith [Real.log_le_sub_one_of_pos (minus x hu)])
    simpa [integral_id, em] using h
  · have h := intervalIntegral.integral_mono_on he
      ((continuous_id.const_mul (2:ℝ)).div_const 3
        |>.intervalIntegrable 0 e)
      ip (fun x hx => by
        have denom : 0 < 2+x := by linarith [hx.1]
        have le : 2*x/3 ≤ 2*x/(2+x) := by
          apply (le_div_iff₀ denom).2
          nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith [hx.2])]
        exact le.trans (upper_log_by_derivative x hx.1))
    have twice : (∫ x : ℝ in 0..e, 2*x) = e^2 := by
      rw [intervalIntegral.integral_const_mul]
      change 2*(∫ x : ℝ in 0..e, x) = _
      rw [integral_id]
      ring
    simp only [id_eq, intervalIntegral.integral_div, twice, ep,
      add_zero,
      Real.log_one, mul_zero, sub_zero] at h
    exact h

/-!

**Theorem 20.26 · Combine the two events.** Given the two spectral-rate bounds with common positive R and nonnegative dimension factor r, the union has measure at most 2r exp(−ε²/(3R)).

**Proof.** Each rate dominates ε²/3. Divide by R, negate and use monotonicity of the exponential to bound each individual risk by the same expression. Add them using measure subadditivity.

-/

theorem combine_chernoff_tails {Ω : Type*} [MeasurableSpace Ω] {μ :
  Measure Ω}
    (L U : Set Ω) (r R e : ℝ) (hr : 0 ≤ r) (hR : 0 < R) (he : 0 ≤ e)
      (he1 : e < 1)
    (lower : μ.real L ≤ r * Real.exp (-(e+(1-e)*Real.log (1-e))/R))
    (upper : μ.real U ≤ r * Real.exp (-((1+e)*Real.log (1+e)-e)/R)) :
    μ.real (L ∪ U) ≤ 2*r*Real.exp (-e^2/(3*R)) := by
  obtain ⟨left, right⟩ := chernoff_rates e he he1
  have a : μ.real L ≤ r*Real.exp (-e^2/(3*R)) := by
    refine lower.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ?_) hr)
    rw [← div_div, div_le_div_iff_of_pos_right hR]
    nlinarith [sq_nonneg e]
  have b : μ.real U ≤ r*Real.exp (-e^2/(3*R)) := by
    refine upper.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ?_) hr)
    rw [← div_div, div_le_div_iff_of_pos_right hR]
    linarith
  calc
    _ ≤ μ.real L + μ.real U := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-!

**Theorem 20.27 · Solve the draw-count inequality.** For positive r, B, δ and ε, a draw count at least 3B log(2r/δ)/ε² makes 2r exp(−sε²/(3B)) at most δ.

**Proof.** Multiply by ε² and divide by 3B, both positive. Negate the result, apply exponential monotonicity and use exp(−log(2r/δ))=δ/(2r). Multiplying by 2r gives δ.

-/

theorem chernoff_budget (r B s e δ : ℝ) (hr : 0 < r) (hB : 0 < B)
    (he : 0 < e) (hd : 0 < δ)
    (hs : 3*B*Real.log (2*r/δ)/e^2 ≤ s) :
    2*r*Real.exp (-(s*e^2)/(3*B)) ≤ δ := by
  have ep : 0 < e^2 := sq_pos_of_pos he
  have den : 0 < 3*B := by positivity
  have er : 0 < 2*r/δ := by positivity
  have h := (div_le_iff₀ ep).mp hs
  have logBound : Real.log (2*r/δ) ≤ s*e^2/(3*B) := by
    apply (le_div_iff₀ den).mpr
    simpa only [mul_comm (Real.log (2*r/δ)) (3*B)] using h
  have negBound : -(s*e^2)/(3*B) ≤ -Real.log (2*r/δ) := by
    rw [neg_div]
    exact neg_le_neg logBound
  calc
    _ ≤ 2*r * Real.exp (-Real.log (2*r/δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr negBound) (by
        positivity)
    _ = _ := by rw [Real.exp_neg, Real.exp_log er, inv_div]; field_simp

/-!

**Theorem 20.28 · A strict logarithmic check.** The natural logarithm of 20,000 is less than 10.

**Proof.** The first six nonnegative terms of the exponential series at one already sum to more than 27/10. Raising to the tenth power yields exp(10)>(27/10)¹⁰>20,000, where the last comparison is exact integer arithmetic. Apply the increasing logarithm.

-/

theorem log_twenty_thousand_lt_ten : Real.log (20000:ℝ) < 10 := by
  have lowerSeries := Real.sum_le_exp_of_nonneg (x:=1) (by positivity)
    6
  norm_num [Finset.sum_range_succ] at lowerSeries
  have h : (27/10:ℝ) < Real.exp 1 := by linarith
  have h10 : (27/10:ℝ)^10 ≤ (Real.exp 1)^10 :=
    pow_le_pow_left₀ (by norm_num) h.le _
  have exp10 : Real.exp 10 = (Real.exp 1)^10 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul (1:ℝ)
      10
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : 0 < (20000:ℝ)),
    exp10]
  exact (show (20000:ℝ) < (27/10)^10 by norm_num).trans_le h10

/-!

**Theorem 20.29 · Read quadratic values in the eigenbasis.** If every eigenvalue of a symmetric operator lies between 1−ε and 1+ε, every quadratic reading differs from the vector's squared norm by at most ε times that norm.

**Proof.** Express the vector in an orthonormal eigenbasis. The difference of the two quadratic values is the sum of the squared coordinates times the shifted eigenvalues λᵢ−1. Bound the absolute value using the triangle inequality and |λᵢ−1|≤ε. The sum of coordinate squares is the original squared norm.

-/

theorem spectral_band_controls_quadratic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ
      E]
    {n : ℕ} (dim : Module.finrank ℝ E = n)
    (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric)
    (e : ℝ) (band : ∀ i, 1-e ≤ sym.eigenvalues dim i ∧
                         sym.eigenvalues dim i ≤ 1+e) (z : E) :
    |⟪z,T z⟫_ℝ-‖z‖^2| ≤ e*‖z‖^2 := by
  let b := sym.eigenvectorBasis dim
  let c (i : Fin n) := b.repr z i
  let eigenvalues := sym.eigenvalues dim
  have energy : (∑ i, (c i)^2) = ‖z‖^2 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (b.repr z)
    rw [b.repr.norm_map] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  have quad : ⟪z,T z⟫_ℝ = ∑ i, eigenvalues i * (c i)^2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    have eq : b.repr (T z) i = eigenvalues i * c i :=
      sym.eigenvectorBasis_apply_self_apply dim z i
    rw [eq, Real.inner_apply]
    change c i * (eigenvalues i * c i) = _
    ring
  rw [quad, ← energy, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |eigenvalues i*(c i)^2-(c i)^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [show eigenvalues i*(c i)^2-(c i)^2 = (eigenvalues i-1)*(c
        i)^2 by ring,
        abs_mul, abs_of_nonneg (sq_nonneg (c i))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact abs_le.mpr ⟨by linarith [(band i).1], by linarith [(band
        i).2]⟩

/-!

**Theorem 20.30 · A Gram matrix is symmetric.** The Euclidean linear map associated with AᵀA is symmetric.

**Proof.** The conjugate transpose of AᵀA is itself, since the entries are real and conjugation is trivial. Hermitian symmetry corresponds to symmetry of the associated Euclidean operator.

-/

theorem gram_symmetric {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ*A).toEuclideanLin.IsSymmetric := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  have h : Aᴴ = Aᵀ := by ext i j; simp
  simpa only [h] using Matrix.isHermitian_conjTranspose_mul_self A

/-!

**Theorem 20.31 · A spectral band embeds the column range.** For a frame W with orthonormal columns and sketch S, the closed spectral band from 1−ε to 1+ε for (SW)ᵀ(SW) implies the same squared-length factors for every vector in the column range of W.

**Proof.** Write a range vector as Wz. Orthonormality gives ‖Wz‖²=‖z‖², while the Gram quadratic form at z is ‖SWz‖². Substitute both identities in the quadratic spectral-band estimate.

-/

theorem gram_band_embeds_range {m n r : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (S : Matrix (Fin m) (Fin n) ℝ)
    (e : ℝ) (band : ∀ i,
      let eig := (gram_symmetric (S*W)).eigenvalues
        finrank_euclideanSpace_fin i
      1-e ≤ eig ∧ eig ≤ 1+e) :
    ∀ y ∈ Set.range (W.mulVec), (1-e)*(∑ j, (y j)^2) ≤
      ∑ i, ((S.mulVec y) i)^2 ∧
      (∑ i, ((S.mulVec y) i)^2) ≤ (1+e)*(∑ j, (y j)^2) := by
  intro y hy
  obtain ⟨z,rfl⟩ := hy
  let A := S*W
  let u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 z
  have energy : ‖u‖^2 = ∑ j, ((W.mulVec z) j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (C26.cfSampleFrameEnergy W orth z).symm
  have form : ⟪u,(Aᵀ*A).toEuclideanLin u⟫_ℝ =
      ∑ i, ((S.mulVec (W.mulVec z)) i)^2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    change dotProduct ((Aᵀ*A).mulVec z) (star z) = _
    rw [show star z = z by ext; simp, dotProduct_comm,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    simp only [A, ← Matrix.mulVec_mulVec, dotProduct, pow_two]
  have c := spectral_band_controls_quadratic finrank_euclideanSpace_fin
    (Aᵀ*A).toEuclideanLin (gram_symmetric A) e band u
  rw [form, energy, abs_le] at c
  constructor <;> linarith [c.1,c.2]

/-!

**Theorem 20.32 · A spectral band controls operator error.** A symmetric operator with all eigenvalues between 1−ε and 1+ε and ε≥0 differs from the identity by at most ε in operator norm.

**Proof.** In an orthonormal eigenbasis, each coordinate of the difference applied to z is (λᵢ−1) times that coordinate of z. Sum their squares and bound each multiplier squared by ε². Taking nonnegative square roots gives the norm bound for every z.

-/

theorem spectral_band_controls_operator {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ
      E]
    {n : ℕ} (dim : Module.finrank ℝ E = n)
    (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric)
    (e : ℝ) (he : 0 ≤ e) (band : ∀ i, 1-e ≤ sym.eigenvalues dim i ∧
                                     sym.eigenvalues dim i ≤ 1+e) :
    ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ e := by
  let b := sym.eigenvectorBasis dim
  have energy (z : E) : ‖z‖^2 = ∑ i, (b.repr z i)^2 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (b.repr z)
    rw [b.repr.norm_map] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro z
  change ‖T z-z‖ ≤ e*‖z‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
  rw [mul_pow, energy (T z-z), energy z, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have eq : b.repr (T z) i = sym.eigenvalues dim i * b.repr z i :=
    sym.eigenvectorBasis_apply_self_apply dim z i
  have h : |sym.eigenvalues dim i-1| ≤ e :=
    abs_le.mpr ⟨by linarith [(band i).1], by linarith [(band i).2]⟩
  have hs : (sym.eigenvalues dim i-1)^2 ≤ e^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) he).mpr h
  rw [map_sub]
  change (b.repr (T z) i - b.repr z i)^2 ≤ _
  rw [eq, ← sub_one_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-!

**Theorem 20.33 · Failure is in one of the two tails.** For a random sampled matrix with the stated strict spectral-tail bounds, operator error greater than ε has measure at most 2r exp(−ε²/(3R)).

**Proof.** Outside the union every eigenvalue is in the closed band. The preceding result rules out operator error above ε there. Apply measure monotonicity to this inclusion and then the union bound for the rates.

-/

theorem gram_operator_risk_from_spectral_tails {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r : ℕ} (A : Ω → Matrix (Fin m) (Fin r) ℝ)
    (e R : ℝ) (he : 0 ≤ e) (he1 : e < 1) (hR : 0 < R)
    (lower : μ.real {ω | ∃ i,
      (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i <
        1-e} ≤
        (r:ℝ)*Real.exp (-(e+(1-e)*Real.log (1-e))/R))
    (upper : μ.real {ω | ∃ i,
      1+e < (gram_symmetric (A ω)).eigenvalues
        finrank_euclideanSpace_fin i} ≤
        (r:ℝ)*Real.exp (-((1+e)*Real.log (1+e)-e)/R)) :
    μ.real {ω | e < ‖(((A ω)ᵀ*(A
      ω)).toEuclideanLin).toContinuousLinearMap
      - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤
      2*(r:ℝ)*Real.exp (-e^2/(3*R)) := by
  let L := {ω | ∃ i, (gram_symmetric (A ω)).eigenvalues
    finrank_euclideanSpace_fin i < 1-e}
  let U := {ω | ∃ i, 1+e < (gram_symmetric (A ω)).eigenvalues
    finrank_euclideanSpace_fin i}
  have incl : {ω | e < ‖(((A ω)ᵀ*(A
    ω)).toEuclideanLin).toContinuousLinearMap
      - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ⊆ L ∪ U
        := by
    intro ω h
    by_contra hbad
    have band (i) :
        1-e ≤ (gram_symmetric (A ω)).eigenvalues
          finrank_euclideanSpace_fin i ∧
        (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i
          ≤ 1+e := by
      constructor
      · exact le_of_not_gt fun h' => hbad (Or.inl ⟨i,h'⟩)
      · exact le_of_not_gt fun h' => hbad (Or.inr ⟨i,h'⟩)
    exact (not_lt_of_ge (spectral_band_controls_operator
      finrank_euclideanSpace_fin
      _ (gram_symmetric (A ω)) e he band)) h
  exact (measureReal_mono incl).trans
    (combine_chernoff_tails L U r R e (Nat.cast_nonneg _) hR he he1
      lower upper)

/-!

**Theorem 20.34 · A dominated proposal buys a score budget.** If r,β>0 and βℓ/r≤p, then ℓ≤(r/β)p.

**Proof.** Multiply by r and divide by β, preserving the order because both are positive.

-/

theorem coverage_implies_budget (r β l p : ℝ) (hr : 0 < r) (hb : 0 < β)
    (h : β*l/r ≤ p) : l ≤ (r/β)*p := by
  have h' := (div_le_iff₀ hr).mp h
  calc
    l ≤ (p*r)/β := (le_div_iff₀ hb).2 (by linarith [mul_comm l β])
    _ = _ := by ring

/-!

**Theorem 20.35 · The coherence budget for uniform reads.** For a nonempty orthonormal-column frame of positive rank, uniform weights satisfy the score budget B=cr, where c=n times the maximum score divided by rank.

**Proof.** Choose a maximizing row on the nonempty finite set. Each score is at most this maximum, and multiplying cr by the uniform weight 1/n gives precisely that maximum.

-/

theorem uniform_law_score_budget {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    ∃ i : Fin n, (∀ k, C26.rsScore W k ≤ C26.rsScore W i) ∧
      let c := (n:ℝ)*C26.rsScore W i/r
      ∀ k, C26.rsScore W k ≤ (c*r)*(1/(n:ℝ)) := by
  obtain ⟨i, largest, _⟩ := C26.rsUniformCoherence (s:=1) hn hr (by
    decide) W orth
  refine ⟨i,largest,?_⟩
  dsimp
  intro k
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have r0 : (r:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ C26.rsScore W i := largest k
    _ = _ := by field_simp

/-!

**Theorem 20.36 · Evaluate the exponential certificate.** At r=B=100, ε=1/4, and s=48,000, the upper risk bound is at most 1/100.

**Proof.** Substitute the values in the count condition. The logarithm is log(20,000)<10, and 3·100·10·16=48,000. Apply the draw-count inequality.

-/

theorem forty_eight_thousand_budget :
    2*(100:ℝ)*Real.exp (-(48000*(1/4)^2)/(3*100)) ≤ 1/100 := by
  apply chernoff_budget 100 100 48000 (1/4) (1/100) <;> norm_num
  nlinarith [log_twenty_thousand_lt_ten]

/-!

**Theorem 20.37 · Use a target failure tolerance.** If a random sampled Gram satisfies the two rate bounds with R=B/s and s meets the logarithmic budget, operator error greater than ε has measure at most δ.

**Proof.** Use the spectral-to-operator conversion and union estimate. Substituting R=B/s rewrites its exponent as −sε²/(3B). The scalar budget then bounds the expression by δ.

-/

theorem gram_target_risk_given_matrix_tails {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r : ℕ} (A : Ω → Matrix (Fin m) (Fin r) ℝ) (hr : 0 < r)
    (e B s δ : ℝ) (he : 0 < e) (he1 : e < 1)
    (hB : 0 < B) (hs : 0 < s) (hd : 0 < δ)
    (budget : 3*B*Real.log (2*(r:ℝ)/δ)/e^2 ≤ s)
    (lower : μ.real {ω | ∃ i,
      (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i <
        1-e} ≤
        (r:ℝ)*Real.exp (-(e+(1-e)*Real.log (1-e))/(B/s)))
    (upper : μ.real {ω | ∃ i,
      1+e < (gram_symmetric (A ω)).eigenvalues
        finrank_euclideanSpace_fin i} ≤
        (r:ℝ)*Real.exp (-((1+e)*Real.log (1+e)-e)/(B/s))) :
    μ.real {ω | e < ‖(((A ω)ᵀ*(A
      ω)).toEuclideanLin).toContinuousLinearMap
      - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤ δ := by
  have q := gram_operator_risk_from_spectral_tails A e (B/s) he.le he1
    (div_pos hB hs) lower upper
  have algebra : -e^2/(3*(B/s)) = -(s*e^2)/(3*B) := by field_simp
  rw [algebra] at q
  exact q.trans (chernoff_budget r B s e δ (Nat.cast_pos.mpr hr) hB he
    hd budget)

/-!

**Theorem 20.38 · Markov at an exponential threshold.** Let μ be a finite measure. If a nonnegative integrable f is at least exp(a) on a set A and its integral is at most r exp(b), then μ(A)≤r exp(b−a).

**Proof.** The event lies in the level set where f is at least exp(a). Markov bounds its measure by the integral divided by that positive number. Substitute the moment upper bound and divide the exponentials.

-/

theorem bounded_trace_moment_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} (f : Ω → ℝ)
    (nonneg : ∀ ω, 0 ≤ f ω) (fi : Integrable f μ) (a b r : ℝ)
    (major : ∀ ω ∈ A, Real.exp a ≤ f ω)
    (moment : (∫ ω, f ω ∂μ) ≤ r*Real.exp b) :
    μ.real A ≤ r*Real.exp (b-a) := by
  have sub : A ⊆ {ω | Real.exp a ≤ f ω} := major
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nonneg) fi
    (Real.exp a)
  calc
    _ ≤ μ.real {ω | Real.exp a ≤ f ω} := measureReal_mono sub
    _ ≤ (r*Real.exp b)/(Real.exp a) := by
      apply (le_div_iff₀ (Real.exp_pos a)).mpr
      simpa only [mul_comm (μ.real {ω | Real.exp a ≤ f ω}) (Real.exp
        a)]
        using m.trans moment
    _ = _ := by rw [Real.exp_sub, mul_div_assoc]

/-!

**Theorem 20.39 · Optimize the upper tilt.** Let μ be finite, with R>0 and ε≥0. For each real θ suppose fθ is nonnegative and integrable, and its integral is at most r exp((exp(θR)−1)/R). On a set U suppose fθ≥exp(θ(1+ε)) for θ≥0. Then μ(U)≤r exp(−((1+ε)log(1+ε)−ε)/R).

**Proof.** Choose θ=log(1+ε)/R, which is nonnegative. Markov gives the exponent (exp(θR)−1)/R−θ(1+ε). Since exp(θR)=1+ε, simplification gives the stated rate.

-/

theorem optimized_trace_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Set Ω} (f : ℝ → Ω → ℝ)
    (nonneg : ∀ θ ω, 0 ≤ f θ ω) (integ : ∀ θ, Integrable (f θ) μ)
    (r R e : ℝ) (hR : 0 < R) (he : 0 ≤ e)
    (major : ∀ θ ≥ 0, ∀ ω ∈ U, Real.exp (θ*(1+e)) ≤ f θ ω)
    (moment : ∀ θ, (∫ ω, f θ ω ∂μ) ≤ r*Real.exp ((Real.exp (θ*R)-1)/R))
      :
    μ.real U ≤ r*Real.exp (-((1+e)*Real.log (1+e)-e)/R) := by
  let θ := Real.log (1+e)/R
  have p : 0 < 1+e := by linarith
  have θ0 : 0 ≤ θ :=
    div_nonneg (Real.log_nonneg (by linarith)) hR.le
  have q := bounded_trace_moment_event (f θ) (nonneg θ) (integ θ)
    (θ*(1+e)) ((Real.exp (θ*R)-1)/R) r (major θ θ0) (moment θ)
  have exp : Real.exp (θ*R) = 1+e := by
    dsimp [θ]
    rw [div_mul_cancel₀ _ hR.ne',Real.exp_log p]
  rw [exp] at q
  have exponent : ((1+e-1)/R)-θ*(1+e) = -((1+e)*Real.log (1+e)-e)/R :=
    by
    dsimp [θ]
    ring
  rw [exponent] at q
  exact q

/-!

**Theorem 20.40 · Optimize the lower tilt.** Keep the hypotheses of Theorem 20.39 on μ, R and the family fθ. Take 0≤ε<1. On a set L suppose fθ≥exp(θ(1−ε)) for every θ≤0. Then μ(L)≤r exp(−(ε+(1−ε)log(1−ε))/R).

**Proof.** Choose θ=log(1−ε)/R, which is nonpositive because 1−ε is positive and at most one. Markov gives exponent (exp(θR)−1)/R−θ(1−ε). Replace exp(θR) by 1−ε and simplify.

-/

theorem optimized_trace_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {L : Set Ω} (f : ℝ → Ω → ℝ)
    (nonneg : ∀ θ ω, 0 ≤ f θ ω) (integ : ∀ θ, Integrable (f θ) μ)
    (r R e : ℝ) (hR : 0 < R) (he : 0 ≤ e) (he1 : e < 1)
    (major : ∀ θ ≤ 0, ∀ ω ∈ L, Real.exp (θ*(1-e)) ≤ f θ ω)
    (moment : ∀ θ, (∫ ω, f θ ω ∂μ) ≤ r*Real.exp ((Real.exp (θ*R)-1)/R))
      :
    μ.real L ≤ r*Real.exp (-(e+(1-e)*Real.log (1-e))/R) := by
  let θ := Real.log (1-e)/R
  have p : 0 < 1-e := sub_pos.mpr he1
  have θ0 : θ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos p.le (by linarith))
      hR.le
  have q := bounded_trace_moment_event (f θ) (nonneg θ) (integ θ)
    (θ*(1-e)) ((Real.exp (θ*R)-1)/R) r (major θ θ0) (moment θ)
  have exp : Real.exp (θ*R) = 1-e := by
    dsimp [θ]
    rw [div_mul_cancel₀ _ hR.ne',Real.exp_log p]
  rw [exp] at q
  have exponent : ((1-e-1)/R)-θ*(1-e) = -(e+(1-e)*Real.log (1-e))/R :=
    by
    dsimp [θ]
    ring
  rw [exponent] at q
  exact q

/-!

## Apply the trace calculation to the sampled Gram

For each real tilt, the expected trace is a finite categorical average. The chord bound uses a cap R=B/s and the expectation I/s of each contribution. The resulting trace bound retains the dimension factor r.

**Theorem 20.41 · The moment of the actual Gram trace.** Under the independent supported sampling law, positive rank and draw count, and the score budget, assume Golden–Thompson for each partial sum and possible row. For R=B/s the integral of the trace of the tilted Gram exponential is at most r exp((exp(θR)−1)/R).

**Proof.** The per-row spectrum lies between 0 and R and its mean is I/s, so the averaged chord gives multiplier α=1+(exp(θR)−1)/(sR). Summing all score inequalities gives B≥r and hence sR≥1. Starting the trace recursion at zero gives αˢ times r. Identify this recursion with the integral over the actual independent draws, using the joint product law and the sum of row contributions. Finally apply the scalar multiplier bound.

-/

theorem trace_moment_of_weighted_gram {n r s : ℕ} (hr : 0 < r) (hs : 0
  < s)
    (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B θ : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian → ∀ i,
      (NormedSpace.exp (H + θ • rowContribution s W p i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • rowContribution s W p
          i)).trace) :
    let R := B/(s:ℝ)
    (∫ ω, (NormedSpace.exp (θ • C26.meanGram W p I ω)).trace ∂μ) ≤
      (r:ℝ) * Real.exp ((Real.exp (θ*R)-1)/R) := by
  let R := B/(s:ℝ)
  let X := rowContribution s W p
  let α := 1+(Real.exp (θ*R)-1)/((s:ℝ)*R)
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have rb : (r:ℝ) ≤ B := (C26.rsLeverageOptimal hr W orth).2.2.2 p B p1
    budget |>.1
  have hB : 0 < B := (Nat.cast_pos.mpr hr).trans_le rb
  have R0 : 0 < R := div_pos hB sp
  have size : 1 ≤ (s:ℝ)*R := by
    dsimp [R]
    rw [mul_comm, div_mul_cancel₀ _ sp.ne']
    exact le_trans (by exact_mod_cast hr) rb
  have hX (i) : (X i).IsHermitian := (row_psd s W p i).isHermitian
  have lo (i j) : 0 ≤ (hX i).eigenvalues j := (row_psd s W p
    i).eigenvalues_nonneg j
  have hi (i j) : (hX i).eigenvalues j ≤ R :=
    row_eigenvalue_cap hs W p np B hB.le i (budget i) j
  have iso : ∑ i, p i • X i = ((s:ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r)
    ℝ) :=
    mean_single_row hs W p np support orth
  have mgf := weighted_exponential_chord X p θ R ((s:ℝ)⁻¹) R0 np p1 hX
    lo hi iso
  have coefficient :
      1+(Real.exp (θ*R)-1)/R * (s:ℝ)⁻¹ = α := by
    dsimp [α]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [coefficient] at mgf
  have ag := trace_growth_scalar_bound θ R s R0 hs size
  change 0 < α ∧ α^s ≤ Real.exp ((Real.exp (θ*R)-1)/R) at ag
  have htree := trace_read_average_bound p X θ α ag.1.le np hX mgf gt s
    (0 : Matrix (Fin r) (Fin r) ℝ) isHermitian_zero
  have trace0 : (NormedSpace.exp (0 : Matrix (Fin r) (Fin r) ℝ)).trace
    = (r:ℝ) := by
    rw [NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin]
  rw [trace0] at htree
  let F (labels : Fin s → Fin n) := (NormedSpace.exp (θ • ∑ k, X
    (labels k))).trace
  have agree (ω : Ω) : C26.meanGram W p I ω = ∑ k, X (I k ω) :=
    (C26.actual_gram_eq_mean W p np I ω).symm.trans (sum_rows_is_gram W
      p (fun k => I k ω)).symm
  have joint := integrate_independent_tuple p np p1 I ind law F
  have recover := trace_read_average_eq_sum p X θ s (0 : Matrix (Fin r)
    (Fin r) ℝ)
  simp only [zero_add] at recover
  change (∫ ω, (NormedSpace.exp (θ • C26.meanGram W p I ω)).trace ∂μ) ≤
    _
  simp_rw [agree]
  change (∫ ω, F (fun k => I k ω) ∂μ) ≤ _
  rw [joint, ← recover]
  calc
    _ ≤ α^s*(r:ℝ) := htree
    _ = (r:ℝ)*α^s := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ag.2 (Nat.cast_nonneg r)

/-!

**Theorem 20.42 · Finite real readings are integrable.** Every real function on a finite space with measurable singletons is integrable for a finite measure.

**Proof.** Decompose the measure into the finite sum of scaled point masses. The integral of the absolute value at a single point is finite. A finite multiplier and a finite sum preserve integrability.

-/

theorem finite_integrable_atoms {E : Type*} [Fintype E]
  [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : Measure E) [IsFiniteMeasure ν]
    (f : E → ℝ) : Integrable f ν := by
  classical
  have whole : ν = ∑ x : E, ν {x} • Measure.dirac x :=
    (Measure.ae_mem_finset_iff (μ := ν) (s := Finset.univ)).mp (by
      simp)
  rw [whole]
  exact integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_dirac (by simp)).smul_measure (measure_ne_top ν {i})

/-!

**Theorem 20.43 · The sampled Gram is positive.** The actual Gram for the specified nonnegative weights is positive semidefinite on every realized draw tuple.

**Proof.** It is the sum of the corresponding weighted row outer products. Each has a nonnegative quadratic form, so their sum has one as well.

-/

theorem mean_gram_psd {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) {Ω : Type*}
    (I : Fin s → Ω → Fin n) (ω : Ω) : (C26.meanGram W p I ω).PosSemidef
      := by
  have sum := (sum_rows_is_gram W p (fun k => I k ω)).trans
    (C26.actual_gram_eq_mean W p np I ω)
  rw [← sum]
  exact posSemidef_sum Finset.univ fun k _ => row_psd s W p (I k ω)

/-!

**Theorem 20.44 · Both tails for the actual draw.** Assume the hypotheses of Theorem 20.41 for all real tilts. For 0≤ε<1, the probability that the minimum eigenvalue of the sampled Gram is at most 1−ε is bounded by r exp(−(ε+(1−ε)log(1−ε))/R). The probability that its maximum eigenvalue is at least 1+ε is bounded by r exp(−((1+ε)log(1+ε)−ε)/R).

**Proof.** The trace exponential is nonnegative. It is integrable because it depends on a finite tuple of labels with a finite product measure. On an upper violation, a nonnegative tilt makes at least one exponential term exceed the upper threshold. A nonpositive tilt does the same at a lower violation, with the inequality reversed when multiplying the eigenvalue by the tilt. The optimized scalar bounds give the two rates.

-/

theorem conditional_weighted_gram_spectral_tails {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian → ∀ (θ : ℝ)
      (i : Fin n),
      (NormedSpace.exp (H + θ • rowContribution s W p i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • rowContribution s W p
          i)).trace)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let R := B/(s:ℝ)
    let eigs (ω : Ω) := (mean_gram_psd W p np I
      ω).isHermitian.eigenvalues
    μ.real {ω | ∃ j, eigs ω j ≤ 1-ε} ≤
        (r:ℝ)*Real.exp (-(ε+(1-ε)*Real.log (1-ε))/R) ∧
      μ.real {ω | ∃ j, 1+ε ≤ eigs ω j} ≤
        (r:ℝ)*Real.exp (-((1+ε)*Real.log (1+ε)-ε)/R) := by
  let probability : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let categorical : IsProbabilityMeasure (C26.rsCategorical p) :=
    C26.rsCategoricalProbability p np p1
  let R := B/(s:ℝ)
  let G := C26.meanGram W p I
  let g (ω : Ω) : (G ω).IsHermitian := (mean_gram_psd W p np I
    ω).isHermitian
  let f (θ : ℝ) (ω : Ω) := (NormedSpace.exp (θ • G ω)).trace
  have R0 : 0 < R := div_pos ((Nat.cast_pos.mpr hr).trans_le
    ((C26.rsLeverageOptimal hr W orth).2.2.2 p B p1 budget).1)
      (Nat.cast_pos.mpr hs)
  have nonneg (θ ω) : 0 ≤ f θ ω := (exp_is_psd (G ω) (g ω)
    θ).trace_nonneg
  have integ (θ) : Integrable (f θ) μ := by
    let eval (labels : Fin s → Fin n) :=
      (NormedSpace.exp (θ • (C26.meanGram W p (fun k (_ : Unit) =>
        labels k) ()))).trace
    exact (independent_tuple_law p I ind law).integrable_comp
      (finite_integrable_atoms (Measure.pi (fun _ : Fin s =>
        C26.rsCategorical p)) eval)
  have moment (θ) : (∫ ω, f θ ω ∂μ) ≤ (r:ℝ)*Real.exp ((Real.exp
    (θ*R)-1)/R) :=
    trace_moment_of_weighted_gram hr hs W p np p1 orth support B θ
      budget I ind law
      (fun H hH i => gt H hH θ i)
  refine ⟨optimized_trace_lower f nonneg integ r R ε R0 he he1 ?_
    moment,
    optimized_trace_upper f nonneg integ r R ε R0 he ?_ moment⟩
  · intro θ hθ ω ho
    obtain ⟨j,hj⟩ := ho
    exact trace_exp_bounds_eigenvalue (G ω) (g ω) θ (1-ε) j
      (mul_le_mul_of_nonpos_left hj hθ)
  · intro θ hθ ω ho
    obtain ⟨j,hj⟩ := ho
    exact trace_exp_bounds_eigenvalue (G ω) (g ω) θ (1+ε) j
      (mul_le_mul_of_nonneg_left hj hθ)

/-!

**Theorem 20.45 · Equal symmetric matrices have equal spectra.** When symmetric matrices are equal, their eigenvalue functions agree at each index.

**Proof.** Substitute one matrix for the other. Both eigenvalue functions are now computed from the same matrix; the two proofs of symmetry are identified by proof irrelevance.

-/

theorem matrix_eigenvalues_congr {r : ℕ} {A B : Matrix (Fin r) (Fin r)
  ℝ}
    (same : A=B) (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin r)
      :
    ha.eigenvalues i = hb.eigenvalues i := by
  subst B
  rfl

/-!

**Theorem 20.46 · Transfer an eigenvalue to matrix indexing.** Every real eigenvalue in the Euclidean map's indexed list occurs in the Hermitian matrix's indexed list.

**Proof.** The chosen real scalar is an eigenvalue of the Euclidean map. The matrix's indexed list is obtained from this same symmetric map using the cardinality of the row index type. In that list the spectral theorem gives an index for the scalar. Transport it through the indexing equivalence.

-/

theorem euclidean_eigenvalues_correspond {r : ℕ} (A : Matrix (Fin r)
  (Fin r) ℝ)
    (h : A.toEuclideanLin.IsSymmetric) (i : Fin r) :
    ∃ j, (isSymmetric_toEuclideanLin_iff.mp h).eigenvalues j =
      h.eigenvalues finrank_euclideanSpace_fin i := by
  let e : Fin (Fintype.card (Fin r)) ≃ Fin r :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig := h.hasEigenvalue_eigenvalues finrank_euclideanSpace_fin i
  obtain ⟨k,hk⟩ := h.exists_eigenvalues_eq finrank_euclideanSpace heig
  refine ⟨e k, ?_⟩
  change h.eigenvalues finrank_euclideanSpace (e.symm (e k)) = _
  simpa only [Equiv.symm_apply_apply, RCLike.ofReal_real_eq_id, id_eq]
    using hk

/-!

**Theorem 20.47 · Operator risk with the matrix comparison supplied.** Under the independent supported sampling model and Golden–Thompson comparison, the operator error above ε has probability at most 2r exp(−sε²/(3B)).

**Proof.** Identify the actual Gram with the matrix used in the trace proof. The Euclidean operator has the corresponding eigenvalues, so its strict spectral events lie in the inclusive events already bounded. Apply the spectral-to-operator union estimate and replace R by B/s.

-/

theorem conditional_weighted_gram_operator_risk {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian → ∀ (θ : ℝ)
      (i : Fin n),
      (NormedSpace.exp (H + θ • rowContribution s W p i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • rowContribution s W p
          i)).trace)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | ε < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤
      2*(r:ℝ)*Real.exp (-(s:ℝ)*ε^2/(3*B)) := by
  let probability : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let R := B/(s:ℝ)
  let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have B0 : 0 < B := (Nat.cast_pos.mpr hr).trans_le
    ((C26.rsLeverageOptimal hr W orth).2.2.2 p B p1 budget).1
  have R0 : 0 < R := div_pos B0 sp
  have eqeigs (ω) (i : Fin r) :
      ∃ j, (mean_gram_psd W p np I ω).isHermitian.eigenvalues j =
        (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i
          := by
    obtain ⟨j,hj⟩ := euclidean_eigenvalues_correspond ((A ω)ᵀ*(A ω))
      (gram_symmetric (A ω)) i
    refine ⟨j, ?_⟩
    rw [← hj]
    exact matrix_eigenvalues_congr (C26.actual_gram_eq_mean W p np I
      ω).symm _ _ j
  obtain ⟨lower,upper⟩ := conditional_weighted_gram_spectral_tails hr
    hs W p np p1
    orth support B budget I ind law gt ε he he1
  have L :
      μ.real {ω | ∃ j, (gram_symmetric (A ω)).eigenvalues
        finrank_euclideanSpace_fin j < 1-ε} ≤
        (r:ℝ)*Real.exp (-(ε+(1-ε)*Real.log (1-ε))/R) := by
    refine (measureReal_mono ?_).trans lower
    intro ω h
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := eqeigs ω i
    exact ⟨j,hj.le.trans hi.le⟩
  have U :
      μ.real {ω | ∃ j, 1+ε < (gram_symmetric (A ω)).eigenvalues
        finrank_euclideanSpace_fin j} ≤
        (r:ℝ)*Real.exp (-((1+ε)*Real.log (1+ε)-ε)/R) := by
    refine (measureReal_mono ?_).trans upper
    intro ω h
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := eqeigs ω i
    exact ⟨j,hi.le.trans hj.symm.le⟩
  have risk := gram_operator_risk_from_spectral_tails (μ:=μ) A ε R he
    he1 R0 L U
  have ex : -ε^2/(3*R) = -(s:ℝ)*ε^2/(3*B) := by
    dsimp [R]
    field_simp
  rw [ex] at risk
  exact risk

/-!

**Theorem 20.48 · The sampling certificate with the comparison supplied.** For rank 100 and 48,000 independent leverage draws, the probability of Gram operator error above 1/4 is at most 1/100 under the same matrix comparison.

**Proof.** Normalized leverage has full support on positive scores and attains B=r. Substitute this budget, rank and draw count into the preceding result, then use the real exponential certificate.

-/

theorem conditional_leverage_risk_48000 {n r s : ℕ} (rank : (r:ℝ)=100)
  (rows : (s:ℝ)=48000)
    (W : Matrix (Fin n) (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical (fun i => C26.rsScore W
      i/(r:ℝ))) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian →
      ∀ (θ : ℝ) (i : Fin n),
      (NormedSpace.exp (H + θ • rowContribution s W (fun i =>
        C26.rsScore W i/(r:ℝ)) i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp
          (θ • rowContribution s W (fun i => C26.rsScore W i/(r:ℝ))
            i)).trace) :
    let p := fun i => C26.rsScore W i/(r:ℝ)
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | (1:ℝ)/4 < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤ 1/100
          := by
  let p := fun i => C26.rsScore W i/(r:ℝ)
  have rp : 0 < (r:ℝ) := by rw [rank]; norm_num
  have hr : 0 < r := Nat.cast_pos.mp rp
  have opt := C26.rsLeverageOptimal hr W orth
  have np : ∀ i, 0 ≤ p i := by simpa [p] using opt.1
  have p1 : ∑ i, p i=1 := by simpa [p] using opt.2.1
  have covered (i) (hi : 0 < C26.rsScore W i) : 0 < p i := div_pos hi
    rp
  have bound (i) : C26.rsScore W i ≤ (r:ℝ)*p i := by
    simpa [p] using (opt.2.2.1 i).le
  have hs : 0 < s := by
    apply (Nat.cast_pos : (0:ℝ) < s ↔ 0 < s).mp
    rw [rows]
    norm_num
  have q := conditional_weighted_gram_operator_risk
    hr hs W p np p1 orth covered (r:ℝ) bound I ind law gt
    (1/4) (by norm_num) (by norm_num)
  rw [rank, rows] at q
  refine q.trans ?_
  simpa only [Nat.cast_ofNat, neg_mul] using
    forty_eight_thousand_budget

/-!

## Supply the matrix comparison

For the Golden–Thompson step, the companion sources include the ATLAS complex proof as ported to Lean 4.36 by the Palomar project. The proof uses Schur triangularization, a dyadic trace inequality and the Lie–Trotter product formula. The argument immediately below transfers that theorem to real symmetric matrices. The source inventory records attribution and the exact proof dependencies.

**Theorem 20.49 · Golden–Thompson over the reals.** For real symmetric A and B, tr exp(A+B)≤tr(exp(A)exp(B)).

**Proof.** View the matrices as complex matrices. Entrywise scalar inclusion preserves the Hermitian identities, products, finite trace sums, and the convergent series for the exponential. Apply complex Golden–Thompson to these two Hermitian matrices and take the real parts of the trace inequality. This yields exactly the two real expressions. The imported complex proof is credited with its full Lean sources in the companion ATLAS directory.

-/

theorem real_golden_thompson {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A+B)).trace ≤ (NormedSpace.exp A *
      NormedSpace.exp B).trace := by
  let f : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have hc : Continuous f := continuous_id.matrix_map
    Complex.continuous_ofReal
  have herm (M : Matrix n n ℝ) (hM : M.IsHermitian) : (f M).IsHermitian
    := by
    ext i j
    change star ((M j i : ℝ) : ℂ) = ((M i j : ℝ) : ℂ)
    have eq : star (M j i) = M i j := congr_fun (congr_fun hM.eq i) j
    simpa using congrArg (fun x : ℝ => (x : ℂ)) eq
  have h := golden_thompson
    (herm A hA) (herm B hB)
  have exp_map (M : Matrix n n ℝ) :
      f (NormedSpace.exp M) = NormedSpace.exp (f M) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp f hc M
  rw [← map_add f, ← exp_map] at h
  rw [← exp_map A, ← exp_map B, ← map_mul f] at h
  have trace_cast (M : Matrix n n ℝ) : (f M).trace = (M.trace : ℂ) :=
    (AddMonoidHom.map_trace Complex.ofRealHom M).symm
  rw [trace_cast, trace_cast] at h
  simpa only [Complex.ofReal_re] using (Complex.le_def.mp h).1

/-!

**Theorem 20.50 · The weighted Gram concentration theorem.** Let W have r>0 orthonormal columns and sample s>0 rows independently with common probabilities pᵢ. Assume pᵢ>0 at each positive row score ℓᵢ and ℓᵢ≤Bpᵢ at every index. For 0≤ε<1, the probability that the Euclidean operator norm of (SW)ᵀ(SW)−I exceeds ε is at most 2r exp(−sε²/(3B)).

**Proof.** Each row contribution and each partial sum of its real multiples is symmetric. Apply real Golden–Thompson to the partial sum and the tilted row to supply the remaining comparison in the trace argument. The operator-risk result now applies to the sample law itself.

-/

theorem weighted_gram_operator_risk {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | ε < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤
      2*(r:ℝ)*Real.exp (-(s:ℝ)*ε^2/(3*B)) :=
  conditional_weighted_gram_operator_risk hr hs W p np p1 orth support
    B budget I ind law
    (fun _ hH θ i => real_golden_thompson hH
      ((row_psd s W p i).isHermitian.smul (show IsSelfAdjoint θ from
        rfl))) ε he he1

/-!

**Theorem 20.51 · The actual 48,000-draw guarantee.** For independent leverage sampling at rank 100, 48,000 rows suffice to make the probability of Gram operator error exceeding 1/4 at most 1/100.

**Proof.** Each real symmetric partial sum and tilted contribution meets real Golden–Thompson. The leverage sampling certificate then gives the desired numerical risk with no additional matrix comparison premise. The variance certificate in Chapter 19 required 15,840,000 draws for the same tolerance and risk, which is 330 times as many.

-/

theorem leverage_risk_48000 {n r s : ℕ} (rank : (r:ℝ)=100) (rows :
  (s:ℝ)=48000)
    (W : Matrix (Fin n) (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical (fun i => C26.rsScore W
      i/(r:ℝ))) μ) :
    let p := fun i => C26.rsScore W i/(r:ℝ)
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | (1:ℝ)/4 < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤ 1/100
          :=
  conditional_leverage_risk_48000 rank rows W orth I ind law
    (fun _ hH θ i => real_golden_thompson hH
      ((row_psd s W (fun j => C26.rsScore W j/(r:ℝ))
        i).isHermitian.smul
        (show IsSelfAdjoint θ from rfl)))

/-!

**Theorem 20.52 · Operator error controls every represented vector.** If (SW)ᵀ(SW) differs from the identity by at most ε in Euclidean operator norm, the sketch preserves squared lengths on the column range of W within the factors 1−ε and 1+ε.

**Proof.** Write y=Wz. The difference between the sampled and original squared lengths is the quadratic reading of the centered Gram at z. By Cauchy–Schwarz its absolute value is at most the operator error times ‖z‖². Use ‖z‖²=‖Wz‖² from orthonormality to obtain the two factors.

-/

theorem gram_operator_band_embeds_range {m n r : ℕ} (W : Matrix (Fin n)
  (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (S : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (h : ‖(((S*W)ᵀ*(S*W)).toEuclideanLin).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖ ≤ ε) :
    ∀ y ∈ Set.range W.mulVec, (1-ε)*(∑ j, (y j)^2) ≤
      ∑ i, ((S.mulVec y) i)^2 ∧
      (∑ i, ((S.mulVec y) i)^2) ≤ (1+ε)*(∑ j, (y j)^2) := by
  intro y hy
  obtain ⟨z,rfl⟩ := hy
  let A := S*W
  let u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 z
  let d := (Aᵀ*A).toEuclideanLin.toContinuousLinearMap -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))
  have energy : ‖u‖^2 = ∑ j, (W.mulVec z j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (C26.cfSampleFrameEnergy W orth z).symm
  have form : ⟪u,(Aᵀ*A).toEuclideanLin u⟫_ℝ =
      ∑ i, ((S.mulVec (W.mulVec z)) i)^2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    change dotProduct ((Aᵀ*A).mulVec z) (star z) = _
    rw [show star z = z by ext; simp, dotProduct_comm,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    simp only [A, ← Matrix.mulVec_mulVec, dotProduct, pow_two]
  have dh : ‖d u‖ ≤ ε*‖u‖ :=
    (d.le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg
      _))
  have dform : ⟪u,d u⟫_ℝ =
      (∑ i, (S.mulVec (W.mulVec z) i)^2) - ∑ j, (W.mulVec z j)^2 := by
    change ⟪u,(Aᵀ*A).toEuclideanLin u-u⟫_ℝ = _
    rw [inner_sub_right, real_inner_self_eq_norm_sq, form, energy]
  have bound : |⟪u,d u⟫_ℝ| ≤ ε*‖u‖^2 := by
    calc
      _ ≤ ‖u‖*‖d u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖*(ε*‖u‖) := mul_le_mul_of_nonneg_left dh (norm_nonneg u)
      _ = _ := by ring
  rw [dform, energy, abs_le] at bound
  constructor <;> linarith [bound.1,bound.2]

/-!

**Theorem 20.53 · The probability of any range violation.** Under the hypotheses of Theorem 20.50, the probability that there exists a vector y in the column range of W with ‖Sy‖² strictly below (1−ε)‖y‖² or strictly above (1+ε)‖y‖² is at most 2r exp(−sε²/(3B)).

**Proof.** At every outcome outside the Gram operator failure event, the preceding deterministic argument works for every vector in the range. Thus any range violation implies Gram operator failure. Taking measures and applying the concentration theorem gives the bound.

-/

theorem weighted_embedding_failure {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let S (ω : Ω) := C26.samplingMatrix p (fun k => I k ω)
    μ.real {ω | ¬ ∀ y ∈ Set.range W.mulVec,
      (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S ω).mulVec y i)^2 ∧
        (∑ i, ((S ω).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)} ≤
      2*(r:ℝ)*Real.exp (-(s:ℝ)*ε^2/(3*B)) := by
  let probability : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (weighted_gram_operator_risk hr hs W p np p1 orth support B budget
      I ind law ε he he1)
  intro ω failure
  by_contra! outside
  exact failure (gram_operator_band_embeds_range W orth _ ε
    (le_of_not_gt outside))

/-!

## Exercises and design choices

At leverage probabilities the ratio of score to probability is r wherever the score is positive. At uniform probabilities the maximum ratio is μr, where μ is the largest row score divided by the average score. A proposal dominating the leverage law by β transports the upper budget r/β from Theorem 20.34.

**Proposition 20.54 · A cleared coverage comparison.** For natural grid numerators a,d,r,l,p with a·l≤d·(r·p), the inequality l·a≤d·r·p holds.

**Proof.** Commute the factors on the left and reassociate the product on the right. This is the integer clearing used in the score-budget check.

-/

theorem rsDominance (a d r l p : Nat)
    (h : a*l ≤ d*(r*p)) : l*a ≤ d*r*p := by
  rw [Nat.mul_comm l, Nat.mul_assoc]
  exact h

/-!

**Exercise 20.55 · Reproduce the numerical comparison.** Check the exact arithmetic behind the logarithm test, the 48,000-row certificate and its ratio to 15,840,000.

**Solution.** Compute 27¹⁰ and compare it to 20,000·10¹⁰. Multiplying 3·100·10·16 gives 48,000. Multiplying that count by 330 gives the older number.

-/

theorem rsChernoffCount :
    20000*10^10 < 27^10 ∧
    3*100*10*16 = 48000 ∧ 48000*330 = 15840000 := by
  decide

/-!

## A pilot-dependent sampling law

Treat the pilot and the fresh random values as two coordinates of a product space. The selected law depends on the first coordinate. We require independence of the second-stage draws at every fixed pilot value. The joint failure event must also be measurable before we integrate over the pilot.

-/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-!

**Theorem 20.56 · The selected weighted row is measurable.** Let each pilot weight pᵢ(x) be measurable and each label Iₖ(x,y) be jointly measurable. For a fixed frame W, the resulting scaled row of the second-stage sample is a measurable Euclidean vector.

**Proof.** At a fixed coordinate, express the selected row entry as a sum over all possible labels. In the term for label i, multiply the fixed frame entry by the inverse square root of spᵢ(x) on the measurable event that Iₖ(x,y)=i. Put zero elsewhere. The inverse and the square root are measurable on the reals, including the zero convention. The finite sum is measurable. Apply coordinatewise measurability in the Euclidean space.

-/

theorem weightedRead_measurable {n r s : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k)) (k : Fin
      s) :
    Measurable (fun z : X × Y =>
      WithLp.toLp 2 (C26.rsWeightedRow s W (p z.1) (I k z))) := by
  classical
  apply (WithLp.measurable_toLp 2 (Fin r → ℝ)).comp
  apply Measurable.of_eval
  intro j
  have rewrite : (fun z : X × Y => C26.rsWeightedRow s W (p z.1) (I k
    z) j) =
      (fun z => ∑ i : Fin n, if I k z = i then C26.rsWeightedRow s W (p
        z.1) i j else 0) := by
    funext z
    simp
  rw [rewrite]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite (measurableSet_eq_fun (im k) measurable_const) _
    measurable_const
  unfold C26.rsWeightedRow
  exact ((Real.continuous_sqrt.measurable.comp (measurable_const.mul
    ((pm i).comp measurable_fst))).inv).mul measurable_const

/-!

**Theorem 20.57 · The two readings of strict range failure.** For an orthonormal frame and a fixed tuple of weighted reads, a coefficient vector with absolute squared-energy error greater than ε times its squared norm exists exactly when some vector in the column range violates the closed band with multipliers 1−ε and 1+ε.

**Proof.** Write the represented vector as Wz, with z the coefficient vector. Orthonormality gives ‖Wz‖²=‖z‖². The squared read energy is the sum of squared inner products of z with the returned rows. The entry formula for SW identifies it with ‖SWz‖². The absolute error test is equivalent to the disjunction of the two strict inequalities outside the closed band. Apply this equivalence to every coefficient vector and to a representative of each range vector.

-/

theorem weightedRangeFailure_iff {n r s : ℕ} (W : Matrix (Fin n) (Fin
  r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (ε : ℝ) :
    let S := C26.samplingMatrix p I
    (∃ u : EuclideanSpace ℝ (Fin r), ε * ‖u‖^2 <
      |(∑ k, ⟪u, WithLp.toLp 2 (C26.rsWeightedRow s W p (I k))⟫_ℝ^2) -
        ‖u‖^2|) ↔
      ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S.mulVec y) i)^2 ∧
        (∑ i, ((S.mulVec y) i)^2) ≤ (1+ε)*(∑ j, (y j)^2) := by
  dsimp only
  have energy (z : Fin r → ℝ) :
      ‖WithLp.toLp 2 z‖^2 = ∑ j, (W.mulVec z j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (C26.cfSampleFrameEnergy W orth z).symm
  have sampled (u : EuclideanSpace ℝ (Fin r)) :
      (∑ k, ⟪u, WithLp.toLp 2 (C26.rsWeightedRow s W p (I k))⟫_ℝ^2) =
      ∑ i, ((C26.samplingMatrix p I).mulVec (W.mulVec u.ofLp) i)^2 :=
        by
    apply Finset.sum_congr rfl
    intro k _
    rw [show (C26.samplingMatrix p I).mulVec (W.mulVec u.ofLp) =
        (C26.samplingMatrix p I * W).mulVec u.ofLp by
      rw [← Matrix.mulVec_mulVec]]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change (∑ j, C26.rsWeightedRow s W p (I k) j * u.ofLp j) =
      ∑ j, (C26.samplingMatrix p I * W) k j * u.ofLp j
    exact Finset.sum_congr rfl (fun j _ => by rw
      [C26.sampling_matrix_apply])
  classical
  constructor
  · rintro ⟨u,hu⟩ h
    have eq := h (W.mulVec u.ofLp) ⟨u.ofLp,rfl⟩
    rw [sampled, energy u.ofLp] at hu
    rw [lt_abs] at hu
    rcases hu with hu | hu <;> nlinarith only [hu,eq.1,eq.2]
  · intro h
    by_contra nh
    apply h
    rintro y ⟨z,rfl⟩
    have hz := le_of_not_gt (fun bad => nh ⟨WithLp.toLp 2 z,bad⟩)
    rw [sampled, energy z, abs_le] at hz
    exact ⟨by nlinarith only [hz.1], by nlinarith only [hz.2]⟩

/-!

**Theorem 20.58 · The joint range failure event is measurable.** Under the measurability hypotheses of Theorem 20.56 and orthonormality of W, the joint event of strict range failure is measurable on the product of the pilot and fresh randomness spaces.

**Proof.** For any fixed coefficient vector, the error test is a continuous function of the finite tuple of returned Euclidean rows. Its strict failure set is open. The union of these open sets over all coefficients is open. The measurable tuple of returned rows pulls this set back to a measurable event. Theorem 20.57 identifies the pullback with range failure.

-/

theorem weightedRangeFailure_measurable {n r s : ℕ} (W : Matrix (Fin n)
  (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k)) (ε : ℝ) :
    let S (z : X × Y) := C26.samplingMatrix (p z.1) (fun k => I k z)
    MeasurableSet {z | ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S z).mulVec y i)^2 ∧
        (∑ i, ((S z).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)} := by
  let row (z : X × Y) (k : Fin s) :=
    WithLp.toLp 2 (C26.rsWeightedRow s W (p z.1) (I k z))
  let test (u : EuclideanSpace ℝ (Fin r)) (g : Fin s → EuclideanSpace ℝ
    (Fin r)) :=
    |(∑ k, ⟪u, g k⟫_ℝ^2) - ‖u‖^2|
  let cut (u : EuclideanSpace ℝ (Fin r)) := {g | ε*‖u‖^2 < test u g}
  have isOpen (u) : IsOpen (cut u) := by
    apply isOpen_lt continuous_const
    unfold test
    fun_prop
  have openUnion : IsOpen (⋃ u, cut u) := isOpen_iUnion isOpen
  have measured : Measurable row :=
    Measurable.of_eval (weightedRead_measurable W p pm I im)
  convert openUnion.measurableSet.preimage measured using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, cut,
    test, row]
  exact (weightedRangeFailure_iff W orth (p z.1) (fun k => I k z)
    ε).symm

/-!

**Theorem 20.59 · Use the selected proposal on a fresh pass.** Let 0<δ≤1 and 0<ε<1, take positive rank r and s>0, and suppose all pilot proposals are supported on the positive row scores. On each fixed pilot history let the fresh draws be independent with the selected common law. Require the proposal weights and the draw labels to be measurable as in Theorem 20.56. If the pilot probability of violating any inequality ℓᵢ≤2rpᵢ is at most δ/3 and s≥6r log(3r/δ)/ε², the probability of strict range failure on the product space is at most δ.

**Proof.** The good pilot set is the intersection of the finitely many measurable score inequalities. On each good fiber use B=2r in the weighted range theorem. Its exponential bound is at most 2δ/3 by the draw-count inequality, since 2r divided by 2δ/3 equals 3r/δ. The joint event is measurable by Theorem 20.58. The product-budget proposition gives δ/3+(1−δ/3)·2δ/3, at most δ. The fresh coordinates are independent at each fixed pilot history.

-/

theorem weightedTwoPassBudget {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν]
    (W : Matrix (Fin n) (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (np : ∀ x i, 0 ≤ p x i) (p1 : ∀ x, ∑ i, p x i=1)
    (support : ∀ x i, 0 < C26.rsScore W i → 0 < p x i)
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k))
    (ind : ∀ x, iIndepFun (fun k y => I k (x,y)) ν)
    (law : ∀ x k, HasLaw (fun y => I k (x,y)) (C26.rsCategorical (p x))
      ν)
    (ε δ : ℝ) (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (first : μ.real {x | ∃ i, 2*(r:ℝ)*p x i < C26.rsScore W i} ≤ δ/3)
    (budget : 3*(2*(r:ℝ))*Real.log (2*(r:ℝ)/(2*δ/3))/ε^2 ≤ (s:ℝ)) :
    let S (z : X × Y) := C26.samplingMatrix (p z.1) (fun k => I k z)
    (μ.prod ν).real {z | ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S z).mulVec y i)^2 ∧
        (∑ i, ((S z).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)} ≤ δ := by
  let S (z : X × Y) := C26.samplingMatrix (p z.1) (fun k => I k z)
  let E := {z | ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S z).mulVec y i)^2 ∧
        (∑ i, ((S z).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)}
  let G : Set X := {x | ∀ i, C26.rsScore W i ≤ 2*(r:ℝ)*p x i}
  have gm : MeasurableSet G := by
    simp only [G, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le measurable_const (measurable_const.mul (pm i)))
  have em : MeasurableSet E := weightedRangeFailure_measurable W orth p
    pm I im ε
  have fg : μ.real Gᶜ ≤ δ/3 := by
    rw [show Gᶜ = {x | ∃ i, 2*(r:ℝ)*p x i < C26.rsScore W i} by
      ext x
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_le]]
    exact first
  have pr : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have target := C26.chernoff_budget r (2*(r:ℝ)) s ε (2*δ/3) pr
    (by positivity) he (by positivity) budget
  have sectionBound (x) (hx : x ∈ G) : ν.real (Prod.mk x ⁻¹' E) ≤ 2*δ/3
    := by
    exact (C26.weighted_embedding_failure hr hs W (p x) (np x) (p1 x)
      orth
      (support x) (2*(r:ℝ)) hx (fun k y => I k (x,y)) (ind x) (law x) ε
        he.le he1).trans (by simpa only [neg_mul] using target)
  have all := C26.cfSampleCombinedBudget μ ν E em G gm (δ/3) (2*δ/3)
    (by positivity) (by linarith) fg sectionBound
  exact all.trans (by nlinarith only [sq_nonneg δ])

/-!

**Exercise 20.60 · Allocate risk after a random first pass.** A first pass selects a proposal of budget at most 2r except with probability δ/3. What conditional failure allowance on that good event suffices for total failure at most δ?

**Solution.** Condition on all first-pass choices and draw independently from the selected proposal on the second pass. An allowance of 2δ/3 on each good fiber is sufficient. Integrating over good fibers gives at most 2δ/3 since their first-pass probability is at most one. Add the bad first-pass probability. The code verifies the exact cleared additive comparison; the actual conditional weighted law and fiber bound are proved in Theorem 20.59.

-/

theorem rsAllocate (bad good d : Nat)
    (h : 3*bad ≤ d) (k : 3*good ≤ 2*d) : bad+good ≤ d := by
  omega

/-!

-/

end

/-!

# 21. The price of seeing every direction

The logarithm of the rank in the preceding estimate might look like a technical loss from a matrix inequality. There is a family of perfectly balanced tables on which a logarithm is necessary just to avoid a singular sample. This is a limitation of independent row selection. Mixing rows by an orthogonal transform changes the problem.

**Figure 21 · The last missing direction.** Each column is a coordinate direction and each mark records one sampled row. A repeated direction cannot replace an absent one.

## Equal blocks

Take r at least two. Make m copies of each coordinate row of the r by r identity, with m positive, and divide every entry by √m. The columns are orthonormal and every leverage score is 1/m. The coherence is one. Uniform sampling and leverage sampling agree. Draw s rows independently and uniformly with replacement, with s positive. Let Nᵢ count occurrences of block i. Multiply the sampled rows by √(rm/s). Their Gram matrix is diagonal with entries rNᵢ/s. The lower embedding inequality with ε less than one forces every count to be positive.

In fact success requires every count to lie between (1−ε)s/r and (1+ε)s/r. Seeing each direction once is weaker. A long sample may see all blocks and still greatly overrepresent one. At the critical sample size s=r, covering every block requires a permutation of the r labels. There are r factorial such words among r raised to r possible words.
-/

def rsBand (r s k : Nat) := 3*s ≤ 4*r*k ∧ 4*r*k ≤ 5*s

/-!

**Exercise 21.1 · Coverage without accuracy.** For four blocks and twelve samples with tolerance one quarter determine every acceptable individual integer count. Give a list covering all blocks but failing the embedding.

**Solution.** The interval runs from 2.25 to 3.75, so each count must be exactly three. The list (1,3,4,4) sums to twelve and misses no block. The first and the last two counts violate the band.
-/

theorem rsBands (k : Nat) :
    (rsBand 4 12 k ↔ k = 3) ∧ 1+3+4+4 = 12 ∧
    ¬ rsBand 4 12 1 ∧ ¬ rsBand 4 12 4 := by
  unfold rsBand
  omega

/-!
## A second moment without independence of the misses

Let W be the number of missing blocks. Each has miss probability p equal to (1−1/r) raised to s, so E W = rp. Two different specified blocks are both missed with probability (1−2/r) raised to s. This is at most p², since 1−2/r ≤ (1−1/r)². Missing events are thus pairwise nonpositively correlated. Expand the square of the indicator sum. There are r diagonal terms and r(r−1) off-diagonal terms. We obtain

E W² ≤ rp + r(r−1)p² ≤ E W + (E W)².

By Cauchy–Schwarz applied to W times the indicator of W positive, the probability of at least one miss is at least (E W)² divided by E W². Put a = E W, which is positive for the stated finite parameters. The resulting lower bound is a/(1+a). A union bound gives the upper bound a. These agree to first order when a is small.

**Lemma 21.2 · Pairwise misses.** The one-draw comparison after clearing denominators is r(r−2) ≤ (r−1)². It remains valid after taking the same natural power of both sides.

**Proof.** For r at least two, expanding gives a difference of exactly one. The two sides are nonnegative, so the power map is increasing in the weak sense.
-/

theorem rsMissPair (r s : Nat) (h : 2 ≤ r) :
    (r*(r-2))^s ≤ ((r-1)*(r-1))^s := by
  apply Nat.pow_le_pow_left
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  rw [Nat.mul_one,Nat.one_mul,Nat.mul_two]
  omega

/-!
## Inverting the lower bound

For embedding failure at most δ, necessarily a ≤ δ/(1−δ). When r(1−δ)/δ exceeds one, taking logarithms gives the necessary condition

s ≥ log(r(1−δ)/δ) / log(r/(r−1)).

Using the upper logarithm bound of Chapter 17 shows s must be at least (r−1) log(r(1−δ)/δ). For fixed risk this grows as r log r. This proof only obstructs coverage and makes no claim that the dependence on ε has also been matched.

**Proposition 21.3 · Inverting a rational risk.** Suppose the expected missing count is represented by a/b and the permitted risk is 1/d. The lower bound a/(a+b) fits that risk precisely when (d−1)a ≤ b for positive denominators.

**Proof.** Clear denominators to get da ≤ a+b. Subtract a using d positive. The resulting test has no division and is valid at equality.
-/

theorem rsMissBudget (a b d : Nat) (h : 0 < d) :
    d*a ≤ a+b ↔ (d-1)*a ≤ b := by
  rw [Nat.sub_mul,Nat.one_mul]
  have e := Nat.mul_le_mul_right a h
  rw [Nat.one_mul] at e
  omega

/-!
## An independent clock calculation

The logarithmic scale also appears in the mean time to full rank. Once j labels have appeared, a fresh draw reaches a new direction with probability (r−j)/r. The proof later in this chapter makes this step precise at the random prefix where the jth label first appears.

This argument concerns a random stopping time. It does not give the same kind of information as a probability guarantee at a prescribed s. Markov's inequality applied to the stopping time would introduce the reciprocal risk in the count. The indicator calculation instead spends a logarithm on risk. The choice of random variable to concentrate can matter as much as the tail inequality.

**Exercise 21.4 · Six independent labels.** At s=r=6 compute the exact probability of full rank and compare with one fiftieth. Would drawing the six distinct indices of a six-row identity without replacement give the same answer?

**Solution.** The success probability is 720 divided by 46656, less than one fiftieth. Without replacement from the identity, all six rows appear and the rescaled Gram matrix is the identity. Equal one-draw marginals do not fix a joint coverage probability.
-/

theorem rsSixLabels :
    1*2*3*4*5*6 = 720 ∧ 50*720 < 6^6 := by
  decide

/-!
## What a missing direction costs

The six-letter example lets us check the second moment argument against an exact answer. Count words before forming probabilities. Let S be the number of words, A the total number of missing letters across all words and Z the number of words with at least one missing letter. A letter missing from a word contributes one to A. A word missing three letters contributes three to A and just one to Z.

For six independent draws on six labels there are 46656 words. Each letter is absent from 15625 words. Thus A equals 93750. The union estimate cannot improve on probability one here. The lower estimate gives failure probability at least 93750/140406, about 0.668. The exact answer is 45936/46656, about 0.985. The large gap has a simple cause. We are trying to detect a rare success by estimating a common failure.

Consider instead the success event directly. At this sample length every successful word uses each letter once. Group the words by their first letter. A successful continuation must avoid that letter and cover all the others. Repeat the argument until only one possible continuation remains. This counts the successful words by the product of the remaining alphabet sizes.

There is a stronger statement hiding in that count. Generate all words in a fixed dictionary order and delete the failures. Now start again, deleting each letter from the alphabet as soon as you use it. The two procedures give exactly the same ordered list. Consequently conditioning independent sampling on coverage at the critical length produces the law of sampling without replacement. The sample length matters. With seven draws on six labels, success requires a repetition, and deleting every chosen letter would make the seventh draw impossible.


## The coverage time under the sampling law

When the block frame has full rank exactly after all directions are seen, the number of samples to reach full rank is the coverage clock. We now prove its mean on the space of the draws themselves. First compute how long a fixed history waits for a new label. Then identify that wait on each possible first-hit history and sum the stage means.

-/

open scoped ENNReal

/-!

## The sampling law and finite histories

Take independent uniform draws from a finite alphabet with r labels. A prefix of length n uses indices from zero through n−1. The remaining draws start at index n. We will multiply probabilities only for functions of disjoint sets of independent draw indices.

**Theorem 21.5 · The probability of a finite block.** Let every draw have the uniform law on a finite alphabet and let the draws be mutually independent. For a finite set of draw indices T and a set of labels A, the probability that all those draws land in A is (card(A)/r) raised to card(T).

**Proof.** A single draw has mass card(A)/r on A by counting the labels in A and dividing by the alphabet size r. The event is the intersection of the membership events at the selected indices. Those events depend on independent coordinates, so multiply their masses. For an empty set of indices the empty product is one.

-/

theorem uniformFiniteBlock {α ι Ω : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ι → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (T : Finset ι) (A : Finset α) :
    μ {ω | ∀ j ∈ T, I j ω ∈ A} =
      ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ T.card := by
  classical
  let E (j : ι) := (I j) ⁻¹' (A : Set α)
  have marginal (j : ι) : μ (E j) =
      (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
    change μ {ω | I j ω ∈ A} = _
    rw [(law j).measure_eq (p := fun a => a ∈ A) A.measurableSet]
    change uniformOn (Set.univ : Set α) (A : Set α) = _
    simpa only [Finset.coe_univ, Finset.univ_inter, Finset.card_univ]
      using
      (uniformOn_apply_finset (s := (Finset.univ : Finset α)) (t := A))
  have intersection := ind.meas_biInter (S := T) (s := E) (fun j _ =>
    ⟨(A : Set α), A.measurableSet, rfl⟩)
  have sets : {ω | ∀ j ∈ T, I j ω ∈ A} = ⋂ j ∈ T, E j := by
    ext ω
    simp [E]
  rw [sets, intersection]
  simp_rw [marginal, Finset.prod_const]

/-!

**Theorem 21.6 · Read the block probability as a real number.** In the same model the real-valued probability of the block event is (card(A)/r) raised to card(T).

**Proof.** Take the real value of the nonnegative extended probability. Conversion preserves powers and the quotient of the two finite counts, so the expression has the claimed real value.

-/

theorem uniformFiniteBlockReal {α ι Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ι → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (T : Finset ι) (A : Finset α) :
    μ.real {ω | ∀ j ∈ T, I j ω ∈ A} =
      ((A.card : ℝ) / (Fintype.card α : ℝ)) ^ T.card := by
  rw [measureReal_def, uniformFiniteBlock I ind law T A,
      ENNReal.toReal_pow, ENNReal.toReal_div]
  simp

/-!

**Theorem 21.7 · A fresh block after a history.** Let P and T be disjoint finite sets of indices. The probability of a specified measurable history on P and of all the T draws landing in A is the probability of the history times (card(A)/r) raised to card(T).

**Proof.** Separate the random tuples on the two sets of indices. Independence of the draws makes these tuples independent. The history selects a measurable subset of the first tuple space. For the second, intersect the measurable coordinate membership conditions. Multiply the probabilities of the two inverse images and use the finite-block formula for the second factor.

-/

theorem uniformBlockAfterHistory {α ι Ω : Type*} [Fintype α]
  [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ι → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (P T : Finset ι) (disjoint : Disjoint P T) (A : Finset α)
    (H : Set (↥P → α)) (hm : MeasurableSet H) :
    μ ((fun ω (j : P) => I j ω) ⁻¹' H ∩ {ω | ∀ j ∈ T, I j ω ∈ A}) =
      μ ((fun ω (j : P) => I j ω) ⁻¹' H) *
        ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ T.card := by
  let K : Set (↥T → α) := {x | ∀ j : T, x j ∈ A}
  have km : MeasurableSet K := by
    simp only [K, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => A.measurableSet.preimage
      (measurable_pi_apply j))
  have pullback : (fun ω (j : T) => I j ω) ⁻¹' K = {ω | ∀ j ∈ T, I j ω
    ∈ A} := by
    ext ω
    change (∀ j : T, I j ω ∈ A) ↔ ∀ j ∈ T, I j ω ∈ A
    exact ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h j j.2⟩
  rw [← pullback, (ind.indepFun_finset P T disjoint
    im).measure_inter_preimage_eq_mul H K hm km,
    pullback, uniformFiniteBlock I ind law T A]

/-!

**Theorem 21.8 · The next k draws.** For a prefix of length n, the probability of a measurable history and of remaining in A for the next k draws is the mass of the history times (card(A)/r) raised to k.

**Proof.** The past indices are smaller than n. The window starts at n and ends just before n+k. Its k indices are disjoint from the prefix, so the previous result applies.

-/

theorem uniformWindowAfterPrefix {α Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (n k : ℕ) (A : Finset α) (H : Set (↥(Finset.range n) → α)) (hm :
      MeasurableSet H) :
    μ ((fun ω (j : Finset.range n) => I j ω) ⁻¹' H ∩
      {ω | ∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A}) =
      μ ((fun ω (j : Finset.range n) => I j ω) ⁻¹' H) *
        ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ k := by
  have apart : Disjoint (Finset.range n) (Finset.Ico n (n+k)) := by
    refine Finset.disjoint_left.mpr (fun x h₁ h₂ => ?_)
    have a := Finset.mem_range.mp h₁
    have b := (Finset.mem_Ico.mp h₂).1
    omega
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using
    uniformBlockAfterHistory I ind im law (Finset.range n) (Finset.Ico
      n (n+k)) apart A H hm

/-!

**Theorem 21.9 · The real draw-count inequality.** Let r>1 and 0<δ<1. If r(1−1/r) raised to s is at most δ/(1−δ), then s is at least log(r(1−δ)/δ) divided by log(r/(r−1)). It is also at least (r−1) log(r(1−δ)/δ).

**Proof.** Divide by r and take logarithms of the positive expressions. The base 1−1/r is the reciprocal of r/(r−1), so negating the inequality yields log(r(1−δ)/δ) ≤ s log(r/(r−1)). Divide by the positive logarithm to obtain the first bound. The inequality log x ≤ x−1 bounds log(r/(r−1)) by 1/(r−1). Multiply the resulting inequality by r−1.

-/

theorem necessaryLogarithmicRows (r δ : ℝ) (s : ℕ) (hr : 1 < r)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (miss : r * (1-1/r)^s ≤ δ/(1-δ)) :
    Real.log (r*(1-δ)/δ)/Real.log (r/(r-1)) ≤ (s:ℝ) ∧
      (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ) := by
  have r0 : 0 < r := by linarith
  have rm : 0 < r - 1 := by linarith
  have dm : 0 < 1 - δ := by linarith
  have hq : 0 < 1 - 1/r := sub_pos.mpr ((div_lt_iff₀ r0).2 (by
    linarith))
  have rr : 1 < r/(r-1) := (lt_div_iff₀ rm).2 (by linarith)
  have diff : 1-1/r = (r/(r-1))⁻¹ := by
    rw [inv_div]
    field_simp
  have cleaned : (1-1/r)^s ≤ δ/(r*(1-δ)) := by
    apply (le_div_iff₀ (mul_pos r0 dm)).2
    apply (le_div_iff₀ dm).1 at miss
    nlinarith only [miss]
  have logged := Real.log_le_log (pow_pos hq s) cleaned
  have inverse : δ/(r*(1-δ)) = (r*(1-δ)/δ)⁻¹ := by rw [inv_div]
  rw [Real.log_pow, diff, Real.log_inv] at logged
  rw [inverse, Real.log_inv] at logged
  have rearranged : Real.log (r*(1-δ)/δ) ≤ (s:ℝ)*Real.log (r/(r-1)) :=
    by
    linarith
  constructor
  · exact (div_le_iff₀ (Real.log_pos rr)).2 rearranged
  · have cap : Real.log (r/(r-1)) ≤ 1/(r-1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos r0 rm)
      convert h using 1
      field_simp
      ring
    have product := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg s)
    have result := (le_div_iff₀ rm).1 (show Real.log (r*(1-δ)/δ) ≤
      (s:ℝ)/(r-1) from
      rearranged.trans (by simpa [div_eq_mul_inv] using product))
    simpa only [mul_comm] using result

/-!

## The waiting time after a fixed history

Fix a set A of labels already seen. A new label arrives on the first draw outside A. The count of initial windows that stay in A gives the number of draws to that arrival.

Define the window wait as a sum of indicators. The summand at k is one when each of the next k labels belongs to the seen set A. This definition counts the successful draw by including the empty window.

-/

noncomputable def geometricWaiting {α Ω : Type*} (I : ℕ → Ω → α)
    (n : ℕ) (A : Finset α) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, ({x | ∀ j ∈ Finset.Ico n (n+k), I j x ∈ A} : Set
    Ω).indicator 1 ω

/-!

**Theorem 21.10 · The number of failed windows plus the first success.** If the first draw outside A after a prefix of length n occurs at offset q, the sum of the indicators of staying in A for the next k draws is q+1.

**Proof.** A window of length k stays in A exactly when k≤q. For a longer window the first outside draw belongs to the window. In a shorter window every offset is smaller than q and belongs to A by minimality. There are precisely q+1 qualifying windows starting with the empty window.

-/

theorem geometricWaiting_find {α Ω : Type*} [DecidableEq α] (I : ℕ → Ω
  → α)
    (n : ℕ) (A : Finset α) (ω : Ω) (eventual : ∃ k, I (n+k) ω ∉ A) :
    geometricWaiting I n A ω = (Nat.find eventual + 1 : ℕ) := by
  classical
  let q := Nat.find eventual
  have eq (k : ℕ) : (∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A) ↔ k ≤ q := by
    constructor
    · intro keep
      by_contra! less
      exact Nat.find_spec eventual (keep (n+q) (Finset.mem_Ico.mpr
        ⟨Nat.le_add_right n q, Nat.add_lt_add_left less n⟩))
    · intro h j hj
      have h₁ := (Finset.mem_Ico.mp hj).1
      have h₂ := (Finset.mem_Ico.mp hj).2
      have smaller : j-n < q := by omega
      have a : I (n+(j-n)) ω ∈ A := by
        by_contra hn
        exact Nat.find_min eventual smaller hn
      rwa [Nat.add_sub_of_le h₁] at a
  unfold geometricWaiting
  conv_lhs =>
    congr
    ext k
    simp only [Set.indicator, Set.mem_ofPred_eq, eq, Pi.one_apply]
  rw [tsum_eq_sum (s := Finset.range (q+1)) (fun k hk => by
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hk
    exact ite_eq_right (Nat.not_le_of_lt hk))]
  calc
    _ = ∑ _ ∈ Finset.range (q+1), (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl (fun k hk => ite_eq_left (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)))
    _ = _ := by simp [q]

/-!

**Theorem 21.11 · A path that stays in A forever.** If all subsequent draws belong to A, the waiting variable equals infinity.

**Proof.** Every finite window stays in A. All summands of the defining series are one, so its partial sums are unbounded.

-/

theorem geometricWaiting_never {α Ω : Type*} (I : ℕ → Ω → α)
    (n : ℕ) (A : Finset α) (ω : Ω) (never : ∀ k, I (n+k) ω ∈ A) :
    geometricWaiting I n A ω = ∞ := by
  classical
  unfold geometricWaiting
  have keep k : ∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A := by
    intro j hj
    simpa only [Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1] using never
      (j-n)
  calc
    _ = ∑' _ : ℕ, (1 : ℝ≥0∞) := by
      apply tsum_congr
      intro k
      exact Set.indicator_of_mem (keep k) (1 : Ω → ℝ≥0∞)
    _ = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-!

**Theorem 21.12 · Integrate the wait over a prefix history.** For any measurable history of the first n draws, the integral of the waiting variable over that history is its probability times the reciprocal of 1−card(A)/r, with the extended nonnegative convention at zero.

**Proof.** Integrate the nonnegative series term by term. The integral of a window indicator over the history is the probability of the history intersected with that window event. By the disjoint-window calculation, the term is the history mass times (card(A)/r) raised to the window length. Factor out the history mass and sum the geometric series.

-/

theorem geometricWaiting_average {α Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (n : ℕ) (A : Finset α) (H : Set (↥(Finset.range n) → α)) (hm :
      MeasurableSet H) :
    (∫⁻ ω in (fun x (j : Finset.range n) => I j x) ⁻¹' H,
      geometricWaiting I n A ω ∂μ) =
       μ ((fun x (j : Finset.range n) => I j x) ⁻¹' H) *
         (1 - ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)))⁻¹ := by
  let past := (fun x (j : Finset.range n) => I j x) ⁻¹' H
  let E (k : ℕ) : Set Ω := {ω | ∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A}
  have em (k : ℕ) : MeasurableSet (E k) := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      A.measurableSet.preimage (im j)))
  change (∫⁻ ω in past, ∑' k : ℕ, (E k).indicator 1 ω ∂μ) = _
  have hf (k : ℕ) : AEMeasurable ((E k).indicator (1 : Ω → ℝ≥0∞))
    (μ.restrict past) :=
    ((measurable_const : Measurable (fun _ : Ω => (1 :
      ℝ≥0∞))).indicator (em k)).aemeasurable
  rw [lintegral_tsum hf]
  calc
    _ = ∑' k : ℕ, μ past * ((A.card : ℝ≥0∞) / (Fintype.card α :
      ℝ≥0∞))^k := by
      apply tsum_congr
      intro k
      rw [lintegral_indicator_one (em k), Measure.restrict_apply (em
        k), Set.inter_comm]
      exact uniformWindowAfterPrefix I ind im law n k A H hm
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-!

**Theorem 21.13 · Measurability of a wait.** If the draws are measurable and label singletons are measurable, the waiting variable is measurable.

**Proof.** Each window event is a finite intersection of measurable coordinate tests. Its indicator is measurable. The countable sum of these nonnegative functions is measurable.

-/

theorem geometricWaiting_measurable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] (I : ℕ → Ω → α)
    (im : ∀ j, Measurable (I j)) (n : ℕ) (A : Finset α) :
    Measurable (geometricWaiting I n A) := by
  apply Measurable.tsum
  intro k
  apply (measurable_const : Measurable (fun _ : Ω =>
    (1:ℝ≥0∞))).indicator
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
    A.measurableSet.preimage (im j)))

/-!

**Theorem 21.14 · Every proper seen set is left almost surely.** If A has uniform mass strictly below one, almost surely a later draw lies outside A.

**Proof.** Integrate over the entire history space. The geometric sum is finite when card(A)/r<1. A nonnegative function of finite integral is finite almost surely, and a path that never leaves A would have an infinite wait.

-/

theorem geometricWaiting_eventual {α Ω : Type*} [Fintype α]
  [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) (n : ℕ) (A :
      Finset α)
    (hA : (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) < 1) :
    ∀ᵐ ω ∂μ, ∃ k, I (n+k) ω ∉ A := by
  let probability : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have ave := geometricWaiting_average I ind im law n A Set.univ
    MeasurableSet.univ
  simp only [Set.preimage_univ, Measure.restrict_univ, measure_univ,
    one_mul] at ave
  have finite : (∫⁻ ω, geometricWaiting I n A ω ∂μ) ≠ ∞ := by
    rw [ave]
    exact ENNReal.inv_ne_top.2 (ne_of_gt (tsub_pos_iff_lt.2 hA))
  filter_upwards [ae_lt_top (geometricWaiting_measurable I im n A)
    finite] with ω good
  by_contra absent
  have never (k) : I (n+k) ω ∈ A := by
    by_contra hk
    exact absent ⟨k,hk⟩
  exact good.ne (geometricWaiting_never I n A ω never)

/-!

**Theorem 21.15 · A finite prefix covers the alphabet almost surely.** With independent uniform draws from a finite alphabet, almost surely some finite prefix contains every label.

**Proof.** For each label use the preceding result with A its complement. The probability-one statements for all labels hold together because the alphabet is finite. On that event choose one occurrence of each label. The sum of one plus the selected indices is a prefix length strictly greater than every selected index.

-/

theorem uniformCoverage_eventual {α Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, ∀ a, ∃ j < n, I j ω = a := by
  classical
  have hitEach (a : α) : ∀ᵐ ω ∂μ, ∃ k, I k ω = a := by
    let A := Finset.univ.erase a
    have card0 : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    have hcard : A.card < Fintype.card α := by
      simpa only [A, Finset.card_univ] using
        Finset.card_erase_lt_of_mem (Finset.mem_univ a)
    have hA : (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) < 1 := by
      have ne : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast
        card0.ne'
      rw [ENNReal.div_lt_iff (.inl ne) (.inl (ENNReal.natCast_ne_top
        (Fintype.card α))), one_mul]
      exact_mod_cast hcard
    filter_upwards [geometricWaiting_eventual I ind im law 0 A hA] with
      ω h
    simpa [A] using h
  filter_upwards [ae_all_iff.2 hitEach] with ω h
  choose j hj using h
  refine ⟨∑ a : α, (j a+1), fun a => ⟨j a, ?_, hj a⟩⟩
  exact (Nat.lt_succ_self _).trans_le (Finset.single_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset α)) => Nat.zero_le (j i+1))
      (Finset.mem_univ a))

/-!

**Theorem 21.16 · Express the wait by the number seen.** If j<r, the real value of the geometric factor 1/(1−j/r) is r/(r−j).

**Proof.** Since j<r, the nonnegative difference 1−j/r is positive and the truncation in extended nonnegative subtraction is inactive. Convert to the reals, write the difference as (r−j)/r and take the reciprocal.

-/

theorem geometricWaiting_factor {j r : ℕ} (hj : j < r) :
    ((1 - ((j : ℝ≥0∞) / (r : ℝ≥0∞)))⁻¹).toReal = (r : ℝ) / ((r : ℝ) -
      j) := by
  have rn : r ≠ 0 := by omega
  have r0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast rn
  have hq : (j : ℝ≥0∞) / (r : ℝ≥0∞) ≤ 1 := by
    apply le_of_lt
    rw [ENNReal.div_lt_iff (.inl r0) (.inl (ENNReal.natCast_ne_top r)),
      one_mul]
    exact_mod_cast hj
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hq (by simp),
    ENNReal.toReal_div]
  simp only [ENNReal.toReal_one, ENNReal.toReal_natCast]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast rn
  have identity : 1-(j : ℝ)/(r : ℝ) = ((r : ℝ)-j)/(r : ℝ) := by
    field_simp
  rw [identity, inv_div]

/-!

**Theorem 21.17 · Sum the stage means.** Summing r/(r−j) over j from zero through r−1 gives r times the rth harmonic number.

**Proof.** Reverse the order of summation. The denominator r−j visits each of 1 through r exactly once. Pull out the common factor r.

-/

theorem clockMeans_sum (r : ℕ) :
    (∑ j ∈ Finset.range r, (r:ℝ)/((r:ℝ)-j)) = (r:ℝ)*(harmonic r : ℝ) :=
      by
  let f (j : ℕ) := (r:ℝ)*(((j+1:ℕ):ℝ)⁻¹)
  calc
    _ = ∑ j ∈ Finset.range r, f (r-1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have bound := Finset.mem_range.mp hj
      have reverse : r-1-j+1 = r-j := by omega
      simp only [f, reverse, Nat.cast_sub (Nat.le_of_lt bound),
        div_eq_mul_inv]
    _ = ∑ j ∈ Finset.range r, f j := Finset.sum_range_reflect f r
    _ = _ := by
      simp only [f, harmonic, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast, Finset.mul_sum]

/-!

**Theorem 21.18 · Compare the sum with logarithms.** For r≥1 the sum of the stage means lies between r log(r+1) and r(1+log r). At r=0 the sum and the scaled bounds are defined to be zero.

**Proof.** The integral of 1/t from 1 to r+1 is a lower bound for the harmonic sum because the integral on each interval from d to d+1 is bounded above by 1/d. For r≥1 retain the first term 1 and bound each later reciprocal 1/d by the integral from d−1 to d. Multiply the resulting bounds by r. At r=0 both scaled bounds are zero.

-/

theorem clockMeans_bounds (r : ℕ) :
    (r:ℝ)*Real.log ((r+1:ℕ):ℝ) ≤ (∑ j ∈ Finset.range r,
      (r:ℝ)/((r:ℝ)-j)) ∧
    (∑ j ∈ Finset.range r, (r:ℝ)/((r:ℝ)-j)) ≤ (r:ℝ)*(1+Real.log r) :=
      by
  rw [clockMeans_sum]
  exact ⟨mul_le_mul_of_nonneg_left (log_add_one_le_harmonic r)
    (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log r)
      (Nat.cast_nonneg r)⟩

/-!

-/

section

/-!

-/

variable {α Ω : Type*} [DecidableEq α]

/-!

## From a fixed prefix to a random first hit

The start of a stage is the first prefix reaching j distinct labels. Its length and its seen set are random. Partition paths by these two pieces of information to use the fixed-history computation.

Write the seen set of a prefix of length n as the set of labels observed at indices smaller than n.

-/

def seenLabels (I : ℕ → Ω → α) (ω : Ω) (n : ℕ) : Finset α :=
  (Finset.range n).image (fun i => I i ω)

/-!

**Theorem 21.19 · Longer prefixes retain labels.** The set of labels in a prefix is monotone in the prefix length.

**Proof.** An index smaller than the shorter length is also smaller than the longer length. Taking the image under the draw sequence preserves this inclusion.

-/

theorem seenLabels_mono (I : ℕ → Ω → α) (ω : Ω) :
    Monotone (seenLabels I ω) := by
  intro m n h
  exact Finset.image_subset_image (Finset.range_mono h)

/-!

**Theorem 21.20 · Append a single draw.** Appending draw n to the prefix of length n inserts its label in the seen set.

**Proof.** The indices less than n+1 are the indices less than n together with n. Take their image under the draw sequence.

-/

theorem seenLabels_step (I : ℕ → Ω → α) (ω : Ω) (n : ℕ) :
    seenLabels I ω (n+1) = insert (I n ω) (seenLabels I ω n) := by
  simp only [seenLabels, Finset.range_add_one, Finset.image_insert]

/-!

A prefix is the first hit of j when it reaches at least j labels and each shorter prefix has fewer than j.

-/

def ClockHit (I : ℕ → Ω → α) (ω : Ω) (j n : ℕ) : Prop :=
  j ≤ (seenLabels I ω n).card ∧ ∀ m < n, (seenLabels I ω m).card < j

/-!

**Theorem 21.21 · A first hit is unique.** Two prefix lengths that both satisfy the first-hit condition for j must be equal.

**Proof.** If one length were earlier, it would already have at least j labels and violate the requirement that every prefix before the later length has fewer than j.

-/

theorem clockHit_unique {I : ℕ → Ω → α} {ω : Ω} {j m n : ℕ}
    (hm : ClockHit I ω j m) (hn : ClockHit I ω j n) : m = n := by
  exact le_antisymm
    (le_of_not_gt (fun h => (not_lt_of_ge hn.1) (hm.2 n h)))
    (le_of_not_gt (fun h => (not_lt_of_ge hm.1) (hn.2 m h)))

/-!

**Theorem 21.22 · A first hit sees exactly j labels.** At the first prefix length reaching j labels, the seen set has cardinality j.

**Proof.** The set has at least j labels by the first-hit condition. A prefix of length zero sees no labels. At a positive first hit the previous prefix has fewer than j and the next draw inserts at most one new label. This gives the other inequality.

-/

theorem clockHit_card {I : ℕ → Ω → α} {ω : Ω} {j n : ℕ}
    (h : ClockHit I ω j n) : (seenLabels I ω n).card = j := by
  apply le_antisymm _ h.1
  cases n with
  | zero => simp [seenLabels]
  | succ n =>
    rw [seenLabels_step]
    have lower := h.2 n (Nat.lt_succ_self n)
    have upper := Finset.card_insert_le (a := I n ω) (s := seenLabels I
      ω n)
    omega

/-!

Use the least prefix reaching j labels whenever it exists. For a path with no eligible prefix the Lean definition uses zero. The almost sure coverage result ensures that this convention has no effect on the expectation for stages up to r.

-/

noncomputable def clockTime (I : ℕ → Ω → α) (ω : Ω) (j : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, j ≤ (seenLabels I ω n).card then Nat.find h else 0

/-!

**Theorem 21.23 · The least eligible prefix realizes the first hit.** If a prefix containing at least j labels exists, the defined clock time satisfies the first-hit condition.

**Proof.** Choose the least eligible length by well-ordering the natural numbers. It reaches the threshold, and every smaller length fails the threshold by minimality.

-/

theorem clockTime_hit {I : ℕ → Ω → α} {ω : Ω} {j : ℕ}
    (h : ∃ n, j ≤ (seenLabels I ω n).card) :
    ClockHit I ω j (clockTime I ω j) := by
  rw [clockTime, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun m hm => Nat.lt_of_not_ge (Nat.find_min h
    hm)⟩

/-!

**Theorem 21.24 · The clock starts at zero.** The first prefix reaching zero distinct labels has length zero.

**Proof.** The empty prefix reaches the threshold and has no earlier prefix. Apply uniqueness of the first hit.

-/

theorem clockTime_zero (I : ℕ → Ω → α) (ω : Ω) :
    clockTime I ω 0 = 0 :=
  clockHit_unique (clockTime_hit ⟨0, Nat.zero_le _⟩) ⟨Nat.zero_le _, by
    simp⟩

/-!

**Theorem 21.25 · A stage wait equals the difference of two hit times.** If n is the first hit of j and m is the first hit of j+1, the waiting variable starting at n with the labels already seen equals m−n.

**Proof.** Monotonicity of label sets and the first-hit conditions give n<m. Between n and m−1 the seen sets contain the set at n and have at most j labels. They therefore coincide with that set. The draw at m−1 must leave the set to reach j+1, so the first successful offset after n is m−1−n. The waiting-time formula includes this successful draw.

-/

theorem clockWait_eq {I : ℕ → Ω → α} {ω : Ω} {j n m : ℕ}
    (hn : ClockHit I ω j n) (hm : ClockHit I ω (j+1) m) :
    geometricWaiting I n (seenLabels I ω n) ω = (m-n : ℕ) := by
  have lt : n < m := by
    by_contra! c
    have sub := Finset.card_le_card (seenLabels_mono I ω c)
    have card := clockHit_card hn
    have upper := hm.1
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
    (Nat.zero_lt_of_lt lt))
  have hnt : n ≤ t := by omega
  have same (q : ℕ) (hq : n ≤ q) (ht : q ≤ t) :
      seenLabels I ω q = seenLabels I ω n := by
    symm
    apply Finset.eq_of_subset_of_card_le (seenLabels_mono I ω hq)
    have u := Finset.card_le_card (seenLabels_mono I ω ht)
    have v := hm.2 t (Nat.lt_succ_self t)
    have w := clockHit_card hn
    omega
  have fresh : I t ω ∉ seenLabels I ω n := by
    intro mem
    have eq := clockHit_card hm
    rw [seenLabels_step, same t hnt le_rfl, Finset.insert_eq_of_mem
      mem, clockHit_card hn] at eq
    omega
  have exit : ∃ k, I (n+k) ω ∉ seenLabels I ω n :=
    ⟨t-n, by simpa only [Nat.add_sub_of_le hnt] using fresh⟩
  have exactFind : Nat.find exit = t-n := by
    apply le_antisymm (Nat.find_min' exit (show I (n+(t-n)) ω ∉
      seenLabels I ω n by
      simpa only [Nat.add_sub_of_le hnt] using fresh))
    apply le_of_not_gt
    intro earlier
    have iq : n + Nat.find exit + 1 ≤ t := by omega
    have eq := same (n + Nat.find exit + 1) (by omega) iq
    apply Nat.find_spec exit
    have member : I (n + Nat.find exit) ω ∈ seenLabels I ω (n +
      Nat.find exit + 1) := by
      rw [seenLabels_step]
      exact Finset.mem_insert_self _ _
    exact (congrArg (fun S : Finset α => I (n + Nat.find exit) ω ∈ S)
      eq).mp member
  rw [geometricWaiting_find I n _ ω exit, exactFind, show t-n+1 = t+1-n
    by omega]

/-!

-/

end

/-!

-/

section

/-!

-/

variable {α Ω : Type*} [DecidableEq α]

/-!

**Theorem 21.26 · Prefix agreement determines every earlier seen set.** If two paths agree at every index less than n, their seen sets agree at every prefix length m≤n.

**Proof.** Each index less than m is less than n, so the two maps agree on the finite index range used to form the image. Their images are equal.

-/

theorem seenLabels_prefix {I : ℕ → Ω → α} {ω η : Ω} {n m : ℕ}
    (agree : ∀ k < n, I k ω = I k η) (hm : m ≤ n) :
    seenLabels I ω m = seenLabels I η m := by
  apply Finset.image_congr
  intro k hk
  exact agree k ((Finset.mem_range.mp hk).trans_le hm)

/-!

At stage j, index histories by a prefix length and a set of exactly j labels.

-/

abbrev ClockIndex (α : Type*) (j : ℕ) := ℕ × {A : Finset α // A.card =
  j}

/-!

On the history indexed by n and A, the first hit of j occurs at n and A is the seen set at that time.

-/

def clockHistory (I : ℕ → Ω → α) (j : ℕ) (p : ClockIndex α j) : Set Ω
  :=
  {ω | ClockHit I ω j p.1 ∧ seenLabels I ω p.1 = p.2.val}

/-!

**Theorem 21.27 · A first-hit history depends on its finite prefix.** For a length n and a set A of size j, the event of first reaching j at n with seen set A is the inverse image of a subset of the prefix tuple space.

**Proof.** Take the image of that event under the prefix map. Every member of the event maps into the image. If a path has the same prefix as a member, their seen sets agree at n and at each earlier length. The path therefore has the same first-hit status and seen set, giving the reverse inclusion.

-/

theorem clockHistory_prefix (I : ℕ → Ω → α) (j : ℕ) (p : ClockIndex α
  j) :
    ∃ H : Set (↥(Finset.range p.1) → α),
      clockHistory I j p = (fun ω (k : Finset.range p.1) => I k ω) ⁻¹'
        H := by
  refine ⟨(fun ω (k : Finset.range p.1) => I k ω) '' clockHistory I j
    p, ?_⟩
  ext ω
  constructor
  · intro h
    exact ⟨ω,h,rfl⟩
  · rintro ⟨η, hη, eq⟩
    have agree (m : ℕ) (hm : m ≤ p.1) : seenLabels I η m = seenLabels I
      ω m :=
      seenLabels_prefix (fun k hk => congrFun eq ⟨k,
        Finset.mem_range.mpr hk⟩) hm
    have h := agree p.1 le_rfl
    change ClockHit I η j p.1 ∧ seenLabels I η p.1 = p.2.val at hη
    exact ⟨⟨by rw [← h]; exact hη.1.1, fun m hm => by
      rw [← agree m hm.le]; exact hη.1.2 m hm⟩, h.symm.trans hη.2⟩

/-!

**Theorem 21.28 · Histories at a given stage form disjoint events.** At a fixed stage j, different pairs of first-hit length and seen set have disjoint histories.

**Proof.** A path in both events would force the lengths to agree by first-hit uniqueness. The seen sets at the common length would also agree, so the pairs would be equal.

-/

theorem clockHistory_disjoint (I : ℕ → Ω → α) (j : ℕ) :
    Pairwise (fun p q => Disjoint (clockHistory I j p) (clockHistory I
      j q)) := by
  intro p q ne
  apply Set.disjoint_left.mpr
  intro ω hp hq
  apply ne
  have hn := clockHit_unique hp.1 hq.1
  apply Prod.ext hn
  apply Subtype.ext
  rw [← hp.2, ← hq.2, hn]

/-!

Define the stage variable as a sum over histories. Each history contributes the wait starting at its own prefix length and seen set, multiplied by the indicator of that history.

-/

noncomputable def clockStage [Fintype α] (I : ℕ → Ω → α) (j : ℕ) (ω :
  Ω) : ℝ≥0∞ :=
  ∑' p : ClockIndex α j, (clockHistory I j p).indicator
    (geometricWaiting I p.1 p.2.val) ω

/-!

**Theorem 21.29 · The stage variable on its own history.** On a specified history the stage variable equals the waiting variable for that history's prefix and seen set.

**Proof.** The stage is a sum over histories. The specified history contributes its wait. Every other indicator vanishes by disjointness, leaving a single summand.

-/

theorem clockStage_on [Fintype α] {I : ℕ → Ω → α} {j : ℕ} {ω : Ω}
    {p : ClockIndex α j} (h : ω ∈ clockHistory I j p) :
    clockStage I j ω = geometricWaiting I p.1 p.2.val ω := by
  classical
  unfold clockStage
  rw [tsum_eq_single p (fun q ne =>
    Set.indicator_of_notMem (fun hq => Set.disjoint_left.mp
      (clockHistory_disjoint I j ne) hq h) _), Set.indicator_of_mem h]

/-!

**Theorem 21.30 · Coverage supplies all earlier hits.** On any path with a finite covering prefix, each threshold j≤r is reached by some prefix.

**Proof.** At the covering length every label occurs, so the seen set equals the alphabet and has size r. This same length is eligible for each smaller threshold.

-/

theorem covered_hit [Fintype α] {I : ℕ → Ω → α} {ω : Ω}
    (covers : ∃ n : ℕ, ∀ a, ∃ k < n, I k ω = a) {j : ℕ} (hj : j ≤
      Fintype.card α) :
    ∃ n, j ≤ (seenLabels I ω n).card := by
  obtain ⟨n,h⟩ := covers
  refine ⟨n,?_⟩
  have eq : seenLabels I ω n = Finset.univ := by
    ext a
    simp only [Finset.mem_univ, iff_true, seenLabels, Finset.mem_image,
      Finset.mem_range]
    exact h a
  simpa only [eq, Finset.card_univ] using hj

/-!

-/

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω]

/-!

**Theorem 21.31 · First-hit histories are measurable.** With measurable draws on a finite alphabet with measurable singletons, each first-hit history is measurable.

**Proof.** The event is a prefix inverse image. Every subset of the finite tuple space is measurable, since it is a finite union of measurable singletons. The prefix map is measurable coordinate by coordinate.

-/

theorem clockHistory_measurable (I : ℕ → Ω → α) (im : ∀ k, Measurable
  (I k))
    (j : ℕ) (p : ClockIndex α j) : MeasurableSet (clockHistory I j p)
      := by
  obtain ⟨H,h⟩ := clockHistory_prefix I j p
  rw [h]
  exact H.toFinite.measurableSet.preimage (measurable_pi_iff.mpr (fun k
    => im k))

/-!

**Theorem 21.32 · The stage variable is measurable.** With measurable draws, the stage waiting variable is measurable.

**Proof.** Each history piece is the product of an indicator and a measurable wait on that history's window. The pairs indexing the histories form a countable set. Sum the nonnegative measurable functions indexed by the pairs.

-/

theorem clockStage_measurable (I : ℕ → Ω → α) (im : ∀ k, Measurable (I
  k)) (j : ℕ) :
    Measurable (clockStage I j) := by
  exact Measurable.tsum (fun p => (geometricWaiting_measurable I im p.1
    p.2.val).indicator
    (clockHistory_measurable I im j p))

/-!

-/

section
set_option maxHeartbeats 800000

/-!

**Theorem 21.33 · Average over the actual hit history.** For stage j≤r, the nonnegative integral of the stage variable is the reciprocal of 1−j/r. We use the finite values for j<r.

**Proof.** Almost sure coverage gives an eligible prefix for j and hence a first hit. Its length and seen set identify a history in the partition. The history masses sum to one by disjoint countable additivity. Integrate the stage sum term by term. Each restricted wait has integral equal to its history mass times the geometric factor, and the factor is common because every indexed history has j labels. Sum the masses.

-/

theorem clockStage_average {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ)
    (j : ℕ) (hj : j ≤ Fintype.card α) :
    (∫⁻ ω, clockStage I j ω ∂μ) =
      (1 - ((j : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)))⁻¹ := by
  let inst : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  have all : ∀ᵐ ω ∂μ, ω ∈ ⋃ p, clockHistory I j p := by
    filter_upwards [uniformCoverage_eventual I ind im law] with ω h
    let n := clockTime I ω j
    have hit : ClockHit I ω j n := clockTime_hit (covered_hit h hj)
    exact Set.mem_iUnion.mpr ⟨(n,⟨seenLabels I ω n, clockHit_card
      hit⟩),hit,rfl⟩
  have mass : (∑' p, μ (clockHistory I j p)) = 1 := by
    rw [← measure_iUnion (clockHistory_disjoint I j)
      (clockHistory_measurable I im j)]
    have ae : (⋃ p, clockHistory I j p) =ᵐ[μ] (Set.univ : Set Ω) :=
      all.mono (fun x hx => iff_of_true hx (Set.mem_univ x))
    exact (measure_congr ae).trans measure_univ
  let f (p : ClockIndex α j) :=
    (clockHistory I j p).indicator (geometricWaiting I p.1 p.2.val)
  have mf (p : ClockIndex α j) : AEMeasurable (f p) μ :=
    ((geometricWaiting_measurable I im p.1 p.2.val).indicator
      (clockHistory_measurable I im j p)).aemeasurable
  change (∫⁻ ω, ∑' p, f p ω ∂μ) = _
  rw [lintegral_tsum mf]
  calc
    _ = ∑' p : ClockIndex α j, μ (clockHistory I j p) *
      (1 - ((j : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)))⁻¹ := by
      apply tsum_congr
      intro p
      dsimp only [f]
      rw [lintegral_indicator (clockHistory_measurable I im j p)]
      obtain ⟨H, h⟩ := clockHistory_prefix I j p
      rw [h, geometricWaiting_average I ind im law p.1 p.2.val H
        H.toFinite.measurableSet,
        p.2.property]
    _ = _ := by rw [ENNReal.tsum_mul_right, mass, one_mul]

/-!

-/

end

/-!

-/

end

/-!

-/

section

/-!

-/

variable {α Ω : Type*} [DecidableEq α] [Fintype α]

/-!

**Theorem 21.34 · Add the actual waits along a path.** On a path with a finite covering prefix, summing the first j stage waits for j≤r yields the time of the first j-label hit.

**Proof.** At every stage the actual hit length and seen set select the corresponding history piece. Its wait is the next hit time minus the present hit time. The present time is at most the next time, since reaching the larger threshold reaches the smaller one. The finite sum telescopes from the zero hit.

-/

theorem clockStage_telescope {I : ℕ → Ω → α} {ω : Ω}
    (h : ∃ n : ℕ, ∀ a, ∃ k < n, I k ω = a) (j : ℕ) (hj : j ≤
      Fintype.card α) :
    (∑ k ∈ Finset.range j, clockStage I k ω) = (clockTime I ω j : ℝ≥0∞)
      := by
  induction j with
  | zero => rw [Finset.range_zero, Finset.sum_empty, clockTime_zero,
    Nat.cast_zero]
  | succ j ih =>
    let n := clockTime I ω j
    let m := clockTime I ω (j+1)
    have hn : ClockHit I ω j n := clockTime_hit (covered_hit h (by
      omega))
    have hm : ClockHit I ω (j+1) m := clockTime_hit (covered_hit h hj)
    let p : ClockIndex α j := (n, ⟨seenLabels I ω n, clockHit_card hn⟩)
    have onPart : ω ∈ clockHistory I j p := ⟨hn,rfl⟩
    have waiting := clockStage_on onPart
    change clockStage I j ω = geometricWaiting I n (seenLabels I ω n) ω
      at waiting
    have le : n ≤ m := by
      by_contra! early
      exact Nat.not_lt_of_ge (Nat.le_of_succ_le hm.1) (hn.2 m early)
    rw [Finset.sum_range_succ, ih (by omega), waiting, clockWait_eq hn
      hm]
    change (n : ℝ≥0∞) + ((m-n : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞)
    rw [← Nat.cast_add, Nat.add_sub_of_le le]

/-!

-/

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω]

/-!

**Theorem 21.35 · The full clock is measurable up to a null set.** Under the stated measurable independent uniform draws, the first covering time is almost everywhere measurable as a nonnegative extended variable.

**Proof.** The finite sum of measurable stage variables is measurable. Almost sure coverage and the pathwise telescope identify this sum with the clock outside a null set.

-/

theorem coverageClock_aemeasurable {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    AEMeasurable (fun ω => (clockTime I ω (Fintype.card α) : ℝ≥0∞)) μ
      := by
  have sumMeas : Measurable (fun ω => ∑ j ∈ Finset.range (Fintype.card
    α), clockStage I j ω) :=
    Finset.measurable_fun_sum _ (fun j _ => clockStage_measurable I im
      j)
  exact sumMeas.aemeasurable.congr ((uniformCoverage_eventual I ind im
    law).mono
    (fun _ h => clockStage_telescope h _ le_rfl))

/-!

## The mean time to coverage

The preceding results give the mean by integrating one actual waiting stage at a time. Only stages below r enter the sum. No independence assumption between stage lengths is needed for linearity of the integral.

**Theorem 21.36 · The full coverage clock has mean r times the harmonic number.** For independent uniform draws from a finite alphabet with r labels, the expected first covering time is r times the rth harmonic number.

**Proof.** Coverage occurs almost surely, so the pathwise telescope holds up to a null set with j=r. Integrate that finite sum of measurable stage variables. The stage integrals are the geometric factors, and all are finite because j<r in the sum. Convert the finite sum to real values, substitute r/(r−j) at each stage, and reverse the sum as above.

-/

theorem coverageClock_mean {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    let r := Fintype.card α
    (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ).toReal = (r:ℝ)*(harmonic r : ℝ)
      := by
  let r := Fintype.card α
  have formula : (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ) =
      ∑ j ∈ Finset.range r, (1 - ((j : ℝ≥0∞)/(r : ℝ≥0∞)))⁻¹ := by
    calc
      _ = ∫⁻ ω, ∑ j ∈ Finset.range r, clockStage I j ω ∂μ :=
        lintegral_congr_ae ((uniformCoverage_eventual I ind im
          law).mono
          (fun _ h => (clockStage_telescope h r le_rfl).symm))
      _ = _ := by
        rw [lintegral_finsetSum _ (fun j _ => clockStage_measurable I
          im j)]
        apply Finset.sum_congr rfl
        intro j hj
        exact clockStage_average I ind im law j (Finset.mem_range.mp
          hj).le
  change (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ).toReal = _
  rw [formula, ENNReal.toReal_sum]
  · rw [← clockMeans_sum r]
    apply Finset.sum_congr rfl
    exact fun j hj => geometricWaiting_factor (Finset.mem_range.mp hj)
  · intro j hj
    have lt : j < r := Finset.mem_range.mp hj
    have r0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have q : (j : ℝ≥0∞)/(r : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (.inl r0) (.inl (ENNReal.natCast_ne_top
        r)), one_mul]
      exact_mod_cast lt
    exact ENNReal.inv_ne_top.2 (ne_of_gt (tsub_pos_iff_lt.2 q))

/-!

**Theorem 21.37 · Logarithmic bounds for the actual clock.** The mean time to cover r labels is at least r log(r+1) and at most r(1+log r).

**Proof.** Substitute the proved expression for the clock mean and apply the lower and upper harmonic bounds. These are expectation bounds for the stopping time.

-/

theorem coverageClock_bounds {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    let r := Fintype.card α
    (r:ℝ)*Real.log ((r+1:ℕ):ℝ) ≤ (∫⁻ ω, (clockTime I ω r : ℝ≥0∞)
      ∂μ).toReal ∧
    (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ).toReal ≤ (r:ℝ)*(1+Real.log r)
      := by
  dsimp only
  rw [coverageClock_mean I ind im law, ← clockMeans_sum]
  exact clockMeans_bounds _

/-!

-/

end

/-!

## Return to a fixed budget

A mean waiting time and a high probability guarantee answer different questions. A purchasing team that must reserve all s row reads before the experiment cannot stop at the random cover time. For that team the relevant question is how often a fixed number of reads misses a direction. We now derive the input to Theorem 21.9 from the lower embedding inequality itself.

Use the same independent uniform sequence as before. Let r be the number of labels. Write Aₐ for the event that the first s draws miss label a. Each such event has an indicator. Their sum W counts missing labels. The mass of a union counts an outcome only once, whereas W can count it repeatedly. We will control that multiplicity by integrating W².
-/

section

variable {α Ω : Type*} [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {μ : Measure Ω}

def absent (I : ℕ → Ω → α) (s : ℕ) (a : α) : Set Ω :=
  {ω | ∀ j ∈ Finset.range s, I j ω ≠ a}

section
omit [Fintype α] [DecidableEq α]

/-!

**Lemma 21.38 · A missing label is observable.** For a measurable sequence of draws into a space with measurable singletons, the event Aₐ is measurable for every prefix length s.

**Proof.** For a fixed draw j the event that the draw equals a is the inverse image of the singleton containing a. Take the complement and intersect over j less than s. Every event in this finite intersection is measurable. For s equal to zero the intersection is the entire space.
-/

theorem absent_measurable (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (s : ℕ) (a : α) : MeasurableSet (absent I s a) := by
  have ev : absent I s a = ⋂ j ∈ Finset.range s, ((I j) ⁻¹'
    ({a} : Set α))ᶜ := by
    ext ω
    simp [absent]
  rw [ev]
  exact MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ((measurableSet_singleton
      a).preimage (im j)).compl

end

/-!

**Lemma 21.39 · The chance of missing one specified label.** Under independent uniform draws the probability of Aₐ is p=(1−1/r) raised to s.

**Proof.** Delete a from the alphabet. The remaining set has r−1 labels. Avoidance means that each prescribed draw belongs to this set. Apply the real finite-block formula in Theorem 21.6 to the prefix. The presence of a implies r is positive, so dividing r−1 by r gives 1−1/r. The calculation also covers the empty prefix.
-/

theorem absent_mass (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (a : α) :
    μ.real (absent I s a) = (1 - 1 / (Fintype.card α : ℝ)) ^ s := by
  let r : ℝ := Fintype.card α
  let A := (Finset.univ : Finset α).erase a
  have hr : r ≠ 0 := by
    let : Nonempty α := ⟨a⟩
    dsimp [r]
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have ev : absent I s a = {ω | ∀ j ∈ Finset.range s, I j ω ∈ A} := by
    ext ω
    simp [absent, A]
  have count : (A.card : ℝ) = r - 1 := by
    have size : A.card + 1 = Fintype.card α := by
      exact (Finset.card_erase_add_one
        (Finset.mem_univ a)).trans Finset.card_univ
    have sizeR : (A.card : ℝ) + 1 = r := by
      dsimp [r]
      exact_mod_cast size
    linarith
  rw [ev, uniformFiniteBlockReal I ind law, Finset.card_range, count]
  congr 1
  change (r - 1) / r = 1 - 1 / r
  rw [sub_div, div_self hr]

/-!

**Lemma 21.40 · The chance of missing a pair.** For different labels a and b the probability of Aₐ intersected with Aᵦ is (1−2/r) raised to s.

**Proof.** After deleting a, the label b remains. Removing it decreases the size by one more. A draw misses both labels just when it lies in the resulting set. The prefix event is therefore a block event with r−2 admissible labels. Apply Theorem 21.6 and simplify its base. When r is two the base vanishes, and the empty prefix still has probability one.
-/

theorem double_absent_mass (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (a b : α) (ab : a ≠ b) :
    μ.real (absent I s a ∩ absent I s b) = (1 - 2 /
      (Fintype.card α : ℝ)) ^ s := by
  let r : ℝ := Fintype.card α
  let A := ((Finset.univ : Finset α).erase a).erase b
  have hr : r ≠ 0 := by
    let : Nonempty α := ⟨a⟩
    dsimp [r]
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have ev : absent I s a ∩ absent I s b = {ω | ∀ j ∈ Finset.range s,
    I j ω ∈ A} := by
    ext ω
    simp only [Set.mem_inter_iff, absent, Set.mem_ofPred_eq, A,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h j hj => ⟨h.2 j hj, h.1 j hj⟩,
      fun h => ⟨fun j hj => (h j hj).2,
      fun j hj => (h j hj).1⟩⟩
  have hb : b ∈ (Finset.univ : Finset α).erase a := by simp [ab.symm]
  have count : (A.card : ℝ) = r - 2 := by
    have size₁ : ((Finset.univ : Finset α).erase a).card + 1 =
      Fintype.card α :=
      (Finset.card_erase_add_one (Finset.mem_univ a)).trans
        Finset.card_univ
    have size₂ : A.card + 1 = ((Finset.univ : Finset α).erase a).card
      :=
      Finset.card_erase_add_one hb
    have sizeR₁ : (((Finset.univ : Finset α).erase a).card : ℝ) + 1 =
      r := by
      dsimp [r]
      exact_mod_cast size₁
    have sizeR₂ : (A.card : ℝ) + 1 = (((Finset.univ : Finset α).erase
      a).card : ℝ) := by
      exact_mod_cast size₂
    linarith
  rw [ev, uniformFiniteBlockReal I ind law, Finset.card_range, count]
  congr 1
  change (r - 2) / r = 1 - 2 / r
  rw [sub_div, div_self hr]

noncomputable def oneOn (E : Set Ω) : Ω → ℝ :=
  E.indicator (fun _ => 1)

section
omit [MeasurableSpace Ω]

/-!

**Lemma 21.41 · The lower indicator bound.** The real indicator of any event is nonnegative at every outcome.

**Proof.** At a member of the event its value is one. Elsewhere it is zero. Both values are nonnegative. This pointwise comparison uses no measurability assumption.
-/

theorem oneOn_nonneg (E : Set Ω) (ω : Ω) : 0 ≤ oneOn E ω := by
  by_cases h : ω ∈ E <;> simp [oneOn, h]

end

section
omit [MeasurableSpace Ω]

/-!

**Lemma 21.42 · The upper indicator bound.** The indicator of any event is at most one at every outcome.

**Proof.** Inside the event equality holds. Outside, the required inequality is zero at most one. This is the upper bound that applies to a single missing label, even though several labels may be missing together.
-/

theorem oneOn_le_one (E : Set Ω) (ω : Ω) : oneOn E ω ≤ 1 := by
  by_cases h : ω ∈ E <;> simp [oneOn, h]

end

section
omit [MeasurableSpace Ω]

/-!

**Lemma 21.43 · Where two indicators contribute.** The product of two event indicators equals the indicator of their intersection, including when both events coincide.

**Proof.** When the outcome belongs to both sets the product is one. If it lies only in the first, only in the second or in neither, at least one factor is zero. These three cases are precisely the complement of the intersection.
-/

theorem oneOn_mul (E F : Set Ω) (ω : Ω) :
    oneOn E ω * oneOn F ω = oneOn (E ∩ F) ω := by
  by_cases h : ω ∈ E <;> by_cases k : ω ∈ F <;> simp [oneOn, h, k]

end

/-!

**Lemma 21.44 · Finite mass and summable readings.** The indicator of a measurable set is integrable under any finite measure.

**Proof.** The constant function one has absolute integral equal to the total mass, which is finite. Restrict it to the measurable set and extend it by zero on the complement. This preserves integrability and produces the required indicator.
-/

theorem oneOn_integrable [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E) :
    Integrable (oneOn E) μ :=
  (integrable_const (1 : ℝ)).indicator mE

/-!

**Lemma 21.45 · The mass read by an indicator.** The integral of a measurable event indicator under a finite measure is the real mass of that event.

**Proof.** Outside the set the integrand contributes zero. On the set it is the constant one, with integral one times the mass of the set. We use the real-valued integral under a finite measure here. Lean invokes the library formula, whose totalized convention for infinite mass is immaterial for probability measures.
-/

theorem oneOn_mean {E : Set Ω} (mE : MeasurableSet E) :
    (∫ ω, oneOn E ω ∂μ) = μ.real E :=
  integral_indicator_one mE

noncomputable def missingCount (I : ℕ → Ω → α) (s : ℕ) (ω : Ω) : ℝ :=
  ∑ a : α, oneOn (absent I s a) ω

/-!

**Proposition 21.46 · The first moment counts labels.** With measurable independent uniform draws, the expected missing count is m=rp.

**Proof.** Write W as the finite sum over all labels of their missing-event indicators. Each term is integrable by measurability and finiteness of the probability law. Integrate term by term. Every summand contributes p by the indicator identity and the one-label calculation. There are r terms. Linearity is used on the indicators, which need not be independent.
-/

theorem missingCount_mean (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ) (s : ℕ) :
    (∫ ω, missingCount I s ω ∂μ) =
      (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s := by
  let : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  unfold missingCount
  rw [integral_finsetSum _ (fun a _ => oneOn_integrable
    (absent_measurable I im s a))]
  simp_rw [oneOn_mean (absent_measurable I im s _),
    absent_mass I ind law s]
  simp [nsmul_eq_mul]

/-!

**Lemma 21.47 · A negative correlation estimate.** For r at least two and distinct a and b, the probability of missing both is at most p².

**Proof.** The one-draw base 1−2/r is nonnegative. The square of 1−1/r exceeds this base by 1/r². Raise the comparison to the natural power s, which preserves it on nonnegative numbers. The right side becomes the square of p. Use the pair formula for the left side.
-/

theorem double_absent_bound (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) (s : ℕ)
    (hr : 2 ≤ Fintype.card α) (a b : α) (ab : a ≠ b) :
    μ.real (absent I s a ∩ absent I s b) ≤ ((1 - 1 /
      (Fintype.card α : ℝ)) ^ s)^2 := by
  let r : ℝ := Fintype.card α
  have r2 : 2 ≤ r := by
    dsimp [r]
    exact_mod_cast hr
  have rp : 0 < r := by linarith
  have hnon : 0 ≤ 1 - 2/r := by
    rw [sub_nonneg, div_le_iff₀ rp, one_mul]
    exact r2
  have hcompare : 1 - 2/r ≤ (1 - 1/r)^2 := by
    have hsq := sq_nonneg (1/r)
    rw [div_eq_mul_inv 2, one_div] at *
    nlinarith only [hsq]
  rw [double_absent_mass I ind law s a b ab, ← pow_mul,
    Nat.mul_comm s 2, pow_mul]
  exact pow_le_pow_left₀ hnon hcompare s

/-!

**Proposition 21.48 · The diagonal costs just one mean.** For r at least two the second moment of W is at most m+m².

**Proof.** Expand W² as a sum over ordered pairs of labels. The product identity converts each summand to a measurable intersection indicator, so both finite sums can be integrated. Fix one label. Its diagonal term has mass p. Each of the r−1 other terms is bounded by p². Adding the row bounds gives rp+r(r−1)p². This falls short of m+m² by rp², a nonnegative quantity. The distinction between r diagonal terms and the other ordered pairs is what preserves the linear contribution m.
-/

theorem missingCount_second (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) :
    let m := (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s
    (∫ ω, (missingCount I s ω)^2 ∂μ) ≤ m + m^2 := by
  let : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let p := (1 - 1 / (Fintype.card α : ℝ)) ^ s
  let r : ℝ := Fintype.card α
  change (∫ ω, (missingCount I s ω)^2 ∂μ) ≤ r*p + (r*p)^2
  have product (a b : α) : Integrable (oneOn
    (absent I s a ∩ absent I s b)) μ :=
    oneOn_integrable ((absent_measurable I im s a).inter
      (absent_measurable I im s b))
  have point (ω : Ω) :
      (missingCount I s ω)^2 = ∑ a : α, ∑ b : α, oneOn
        (absent I s a ∩ absent I s b) ω := by
    simp only [missingCount, pow_two, Finset.sum_mul, Finset.mul_sum,
      oneOn_mul]
    exact Finset.sum_comm
  simp only [point]
  rw [integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ (fun b _ => product a b))]
  simp_rw [integral_finsetSum _ (fun b _ => product _ b),
    oneOn_mean ((absent_measurable I im s _).inter
      (absent_measurable I im s _))]
  have boundRow (a : α) :
      (∑ b : α, μ.real (absent I s a ∩ absent I s b)) ≤ p +
        (r-1)*p^2 := by
    have eqRow := Finset.sum_erase_add (s := (Finset.univ : Finset α))
      (f := fun b => μ.real (absent I s a ∩ absent I s b))
        (Finset.mem_univ a)
    have eqDiag : μ.real (absent I s a ∩ absent I s a) = p := by
      rw [Set.inter_self, absent_mass I ind law s a]
    rw [eqDiag] at eqRow
    rw [← eqRow, add_comm p]
    apply add_le_add_left
    calc
      _ ≤ ∑ _b ∈ (Finset.univ : Finset α).erase a, p^2 :=
        Finset.sum_le_sum (fun b hb =>
          double_absent_bound I ind law s hr a b
            (Finset.ne_of_mem_erase hb).symm)
      _ = (r - 1)*p^2 := by
        have hcard : (((Finset.univ : Finset α).erase a).card : ℝ) +
          1 = r := by
          dsimp [r]
          exact_mod_cast (Finset.card_erase_add_one
            (Finset.mem_univ a)).trans Finset.card_univ
        rw [Finset.sum_const, nsmul_eq_mul, show
          (((Finset.univ : Finset α).erase a).card : ℝ) =
            r-1 by linarith]
  calc
    _ ≤ ∑ _ : α, (p + (r-1)*p^2) := Finset.sum_le_sum
      (fun a _ => boundRow a)
    _ = r * (p + (r-1)*p^2) := by simp [r, nsmul_eq_mul, mul_add]
    _ ≤ _ := by
      have r0 : 0 ≤ r := Nat.cast_nonneg _
      nlinarith only [mul_nonneg r0 (sq_nonneg p)]

section
omit [DecidableEq α]

/-!

**Lemma 21.49 · Justifying the squared comparison.** The square of the missing count is integrable for every finite measure and every measurable sequence on the finite alphabet.

**Proof.** Expand the square pointwise into the same double sum of intersection indicators. Each intersection is measurable and each indicator is integrable. Two applications of closure under finite sums prove the claim. This conclusion needs neither uniformity nor independence.
-/

theorem missingCount_square_integrable [IsFiniteMeasure μ]
    (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j)) (s : ℕ) :
    Integrable (fun ω => (missingCount I s ω)^2) μ := by
  have point (ω : Ω) :
      (missingCount I s ω)^2 = ∑ a : α, ∑ b : α, oneOn
        (absent I s a ∩ absent I s b) ω := by
    simp only [missingCount, pow_two, Finset.sum_mul, Finset.mul_sum,
      oneOn_mul]
    exact Finset.sum_comm
  simp only [point]
  exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ =>
    oneOn_integrable ((absent_measurable I im s a).inter
      (absent_measurable I im s b))))

end

section
omit [Fintype α] [DecidableEq α]

/-!

**Theorem 21.50 · Price of a support set.** Let an integrable real W with integrable square vanish off a measurable set E in a finite measure space. Suppose its integral is m≥0 and the integral of W² is at most m+m². Then E has mass at least m/(1+m).

**Proof.** On E, expanding the nonnegative square of W−(1+m) gives 2(1+m)W ≤ W²+(1+m)². Outside E both W and the indicator of E vanish, so one inequality holds everywhere after multiplying the final constant by that indicator. Integrate it. Substituting the two moment bounds gives 2(1+m)m ≤ m+m²+(1+m)²μ(E), writing μ(E) for the mass of E. Subtract m+m² and divide by the positive square of 1+m. This argument also works for m=0 and never divides by m.
-/

theorem riskFromSquare [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E)
    {W : Ω → ℝ} (hW : Integrable W μ) (h2 : Integrable
      (fun ω => (W ω)^2) μ)
    (support : ∀ ω ∉ E, W ω = 0) {m : ℝ} (hm : 0 ≤ m)
    (mean : (∫ ω, W ω ∂μ) = m) (second : (∫ ω, (W ω)^2 ∂μ) ≤ m + m^2)
      :
    m / (1 + m) ≤ μ.real E := by
  have pos : 0 < 1 + m := by linarith
  have bound (ω : Ω) :
      (2*(1+m))*W ω ≤ (W ω)^2 + (1+m)^2 * oneOn E ω := by
    by_cases h : ω ∈ E
    · have he : oneOn E ω = 1 := by simp [oneOn, h]
      rw [he]
      nlinarith only [sq_nonneg (W ω - (1+m))]
    · simp [oneOn, h, support ω h]
  have ie := (oneOn_integrable (μ := μ) mE).const_mul ((1+m)^2)
  have hi := integral_mono (hW.const_mul (2*(1+m))) (h2.add ie) bound
  change (∫ ω, (2*(1+m))*W ω ∂μ) ≤ ∫ ω, (W ω)^2 +
    (1+m)^2 * oneOn E ω ∂μ at hi
  rw [integral_const_mul, mean, integral_add h2 ie,
    integral_const_mul, oneOn_mean mE] at hi
  apply (div_le_iff₀ pos).2
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [hi, second]

end

/-!

**Corollary 21.51 · Turn a failure allowance into a mean allowance.** Let r≥2. Suppose the draws are measurable, independent and uniform. Outside a measurable exception set E of probability at most δ<1, every label occurs in the first s draws. Then the expected number of missing labels, r times (1−1/r) raised to s, is at most δ/(1−δ).

**Proof.** Fix an outcome outside E. Each label occurs at some index of the prefix. Every indicator in W is therefore zero. The first and second moments just computed meet the hypotheses of the support bound. Hence m/(1+m) ≤ δ. Multiplying by 1+m gives m ≤ δ+δm. Move the term δm to the left and divide by the positive number 1−δ. This produces the expected-miss premise without assuming that coverage is sufficient for an embedding.
-/

theorem missBudgetFromFailure (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) {E : Set Ω}
      (mE : MeasurableSet E)
    (hit : ∀ ω ∉ E, ∀ a, ∃ j ∈ Finset.range s, I j ω = a)
    {δ : ℝ} (hd : δ < 1) (risk : μ.real E ≤ δ) :
    (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s ≤ δ /
      (1-δ) := by
  let : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let r : ℝ := Fintype.card α
  let m := r * (1-1/r)^s
  have r2 : 2 ≤ r := by
    dsimp [r]
    exact_mod_cast hr
  have rp : 0 < r := by linarith
  have hm : 0 ≤ m := mul_nonneg rp.le (pow_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ rp).2 (by linarith))) s)
  have integ : Integrable (missingCount I s) μ :=
    integrable_finsetSum _ (fun a _ => oneOn_integrable
      (absent_measurable I im s a))
  have vanish (ω : Ω) (hω : ω ∉ E) : missingCount I s ω = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨j,hj,h⟩ := hit ω hω a
    have hn : ω ∉ absent I s a := fun e => e j hj h
    simp [oneOn, hn]
  have lower := riskFromSquare mE integ
    (missingCount_square_integrable I im s)
    vanish hm (missingCount_mean I im ind law s)
      (missingCount_second I im ind law s hr)
  have upper := (div_le_iff₀ (show 0 < 1 + m by linarith)).1
    (lower.trans risk)
  change m ≤ δ / (1-δ)
  apply (le_div_iff₀ (sub_pos.mpr hd)).2
  nlinarith only [upper]

/-!

**Theorem 21.52 · A necessary budget for the balanced block embedding.** Suppose r≥2 and the block labels are independent, uniform and measurable. On the complement of a measurable event of probability at most δ, assume that for every vector x the rescaled sampled energy r/s times the sum of its sampled coordinate squares is at least (1−ε) times its squared norm. For s positive, ε<1 and 0<δ<1, both lower bounds of Theorem 21.9 follow.

**Proof.** Fix a successful outcome and any label a. Test the lower inequality at the vector that equals one at a and zero elsewhere. Its squared norm is one. If a had been missed, every sampled square would be zero. The lower inequality would give 1−ε ≤ 0, contradicting ε<1. Thus every label occurs at every successful outcome. Apply the preceding corollary, then Theorem 21.9. Explicitly, s is at least log(r(1−δ)/δ) divided by log(r/(r−1)), and also at least (r−1)log(r(1−δ)/δ). The upper embedding inequality has played no part. The formal implication remains true with totalized division at s=0 because the stated success premise is then impossible.
-/

theorem blockSampleNecessary (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) {E : Set Ω}
      (mE : MeasurableSet E)
    {ε δ : ℝ} (he : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) (risk : μ.real E
      ≤ δ)
    (good : ∀ ω ∉ E, ∀ x : α → ℝ,
      (1-ε) * (∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)/(s:ℝ) *
         ∑ j ∈ Finset.range s, (x (I j ω))^2) :
    let r : ℝ := Fintype.card α
    Real.log (r*(1-δ)/δ) / Real.log (r/(r-1)) ≤ (s:ℝ) ∧
      (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ) := by
  have hit (ω : Ω) (hω : ω ∉ E) (a : α) : ∃ j ∈ Finset.range s,
    I j ω = a := by
    by_contra hn
    have miss (j : ℕ) (hj : j ∈ Finset.range s) : I j ω ≠ a :=
      fun h => hn ⟨j,hj,h⟩
    let x (b : α) : ℝ := if b = a then 1 else 0
    have zero : (∑ j ∈ Finset.range s, (x (I j ω))^2) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [x, miss j hj]
    have unit : (∑ b, (x b)^2) = 1 := by simp [x, ite_pow]
    have g := good ω hω x
    rw [zero, unit, mul_zero, mul_one] at g
    exact (sub_pos.mpr he).not_ge g
  have two : (2:ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hr
  exact necessaryLogarithmicRows _ δ s (by linarith) hd hd1
    (missBudgetFromFailure I im ind law s hr mE hit hd1 risk)

end

section

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def repeatedAxis {m : ℕ} (u : α × Fin m)
    (a : α) : ℝ :=
  if u.1 = a then 1 / Real.sqrt m else 0

/-!

## Returning from counts to rows

The preceding bound concerns a sequence of labels. We now check why those labels suffice for the repeated identity matrix. Write a row as a pair consisting of a label and a copy number. For a fixed label a, its column has the value 1/√m at every copy of a and zero elsewhere.

**Lemma 21.53 · Column inner products.** With m positive copies per label, the inner product of columns a and b is one if the labels agree and zero otherwise.

**Proof.** Sum first over labels and then over copy numbers. Only the label a can contribute. If b differs from a, the second factor vanishes there. If b equals a, each of the m surviving terms is the square of 1/√m, hence 1/m. The column has squared length one. The calculation uses positivity of m when cancelling the denominator.
-/

theorem repeatedAxisGram {m : ℕ} (hm : 0 < m) (a b : α) :
    (∑ u : α × Fin m, repeatedAxis u a * repeatedAxis u b) =
      if a = b then (1:ℝ) else 0 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have e : (1 / Real.sqrt (m:ℝ))^2 = 1 / (m:ℝ) := by
    rw [div_pow, Real.sq_sqrt hp.le, one_pow]
  rw [Fintype.sum_prod_type_right]
  have per (j : Fin m) :
      (∑ i : α, repeatedAxis (i,j) a * repeatedAxis (i,j) b) =
        if a = b then 1 / (m:ℝ) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b
      · subst b
        simpa [repeatedAxis, sq] using e
      · simp [repeatedAxis, h]
    · intro i _ ha
      simp [repeatedAxis, ha]
    · simp
  simp_rw [per]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin]
  split <;> simp [hp.ne']

/-!

**Lemma 21.54 · The law of one row.** Suppose r and m are positive. Every row has squared length 1/m. Its length squared divided by r equals the uniform row mass 1/(rm). Its length squared multiplied by the number of rows and divided by r equals one.

**Proof.** Only one coordinate of the row is nonzero. Square its entry and use the square root identity. There are rm rows. Substituting 1/m into the two ratios gives the claimed probability and normalized score. Since the latter is one at every row, the maximum defining coherence equals one.
-/

theorem repeatedAxisWeights {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) (u : α × Fin m) :
    let r : ℝ := Fintype.card α
    let l := ∑ a : α, (repeatedAxis u a)^2
    l = 1 / (m:ℝ) ∧ l / r = 1 / (r * m) ∧
      (r * m) * l / r = 1 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have rp : (0:ℝ) < Fintype.card α := by exact_mod_cast hr
  have val : (∑ a : α, (repeatedAxis u a)^2) = 1 / (m:ℝ) := by
    rw [Finset.sum_eq_single u.1]
    · simp [repeatedAxis, Real.sq_sqrt hp.le]
    · intro i _ hi
      simp [repeatedAxis, Ne.symm hi]
    · simp
  dsimp only
  rw [val]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp

/-!

**Theorem 21.55 · Energy of the actual sample.** For any list of s sampled rows, the squared response energy rescaled by rm/s equals r/s times the sum of the squared coordinates at the chosen labels. The sample may contain repetitions.

**Proof.** In each inner product only the observed label survives. Its squared response is the squared coordinate divided by m. Move that common denominator outside the finite sum. It cancels the multiplicity m in the rescaling factor. The calculation holds separately for each input vector and each sample.
-/

theorem repeatedAxisEnergy {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (J : Fin s → α × Fin m) (x : α → ℝ) :
    let r : ℝ := Fintype.card α
    r * m / s *
      (∑ j, (∑ a : α, repeatedAxis (J j) a * x a)^2) =
      r / s * ∑ j, (x (J j).1)^2 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have read (j : Fin s) :
      (∑ a : α, repeatedAxis (J j) a * x a)^2 =
        (x (J j).1)^2 / (m:ℝ) := by
    rw [Finset.sum_eq_single (J j).1]
    · simp [repeatedAxis, mul_pow, Real.sq_sqrt hp.le,
        div_eq_mul_inv, mul_comm]
    · intro i _ hi
      simp [repeatedAxis, Ne.symm hi]
    · simp
  simp_rw [read]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  field_simp

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!

## The two bounds on one probability space

The square in Theorem 21.50 gives a useful answer without dividing by a moment. For a positive mean a, retaining the exact second moment q improves the lower bound whenever 0 < q < a+a². Proposition 21.69 proves the strict comparison. We first prove the support inequality directly on the space of draws.

**Lemma 21.56 · Cauchy–Schwarz on the support.** In a finite measure space suppose W and its square are integrable. If W vanishes outside a measurable set E, the square of its integral is at most the mass of E times the integral of W².

**Proof.** Write b for the mass of E and m for the integral of W. If b vanishes, W is zero almost everywhere. Now suppose b is positive. Apply the proof of Cauchy–Schwarz by expanding the square of bW minus m times the indicator of E. The cross term uses W times this indicator, which is W even outside E. The indicator squared is itself. Integrating gives 2bm² ≤ b²∫W² + m²b. Subtract m²b and divide by b. No positivity assumption on W is needed.
-/

theorem supportCauchy [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E) {W : Ω → ℝ} (hW : Integrable W μ)
    (h2 : Integrable (fun ω => (W ω)^2) μ)
    (hs : ∀ ω ∉ E, W ω = 0) :
    (∫ ω, W ω ∂μ)^2 ≤ μ.real E * ∫ ω, (W ω)^2 ∂μ := by
  let b := μ.real E
  let m := ∫ ω, W ω ∂μ
  rcases (measureReal_nonneg (μ := μ) (s := E)).eq_or_lt with h | h
  · have null : μ E = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm
    have ae : W =ᵐ[μ] fun _ => (0:ℝ) := by
      apply ae_iff.mpr
      refine measure_mono_null ?_ null
      intro ω hn
      by_contra e
      exact hn (hs ω e)
    rw [integral_congr_ae ae, integral_zero, ← h]
    simp
  have point (ω : Ω) :
      2*b*m*W ω ≤ b^2 * (W ω)^2 + m^2 * oneOn E ω := by
    by_cases hw : ω ∈ E
    · have he : oneOn E ω = 1 := by simp [oneOn, hw]
      rw [he]
      nlinarith only [sq_nonneg (b*W ω - m)]
    · simp [oneOn, hw, hs ω hw]
  have hw := h2.const_mul (b^2)
  have he := (oneOn_integrable (μ := μ) mE).const_mul (m^2)
  have H := integral_mono (hW.const_mul (2*b*m))
    (hw.add he) point
  change (∫ ω, 2*b*m*W ω ∂μ) ≤
    ∫ ω, b^2 * (W ω)^2 + m^2 * oneOn E ω ∂μ at H
  rw [integral_const_mul, integral_add hw he, integral_const_mul,
    integral_const_mul, oneOn_mean mE] at H
  apply le_of_mul_le_mul_left _ h
  dsimp only [b, m] at H
  nlinarith only [H]

/-!

**Theorem 21.57 · The chance of a missing direction.** Take s independent uniform draws on r≥2 labels. Write a for r times (1−1/r) raised to s. The probability of missing at least one label lies between a/(1+a) and a.

**Proof.** Let E be the union of the individual miss events. Each has probability (1−1/r) raised to s. The union bound therefore gives a. For the other direction the missing count is zero off E and has mean a. Its second moment is at most a+a². The preceding lemma gives a² ≤ Pr(E)·(a+a²). Since r≥2 and s is finite, a is positive, so cancelling a gives a ≤ Pr(E)·(1+a). Divide by 1+a.
-/

theorem missingSandwich {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) :
    let r : ℝ := Fintype.card α
    let a := r * (1-1/r)^s
    let E := ⋃ i, absent I s i
    a / (1 + a) ≤ μ.real E ∧ μ.real E ≤ a := by
  let : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let r : ℝ := Fintype.card α
  let a := r * (1-1/r)^s
  let E := ⋃ i, absent I s i
  have r2 : 2 ≤ r := by
    dsimp [r]
    exact_mod_cast hr
  have rp : 0 < r := by linarith
  have ha : 0 < a := mul_pos rp (pow_pos
    (sub_pos.mpr ((div_lt_iff₀ rp).mpr (by linarith))) s)
  have mE : MeasurableSet E :=
    MeasurableSet.iUnion (absent_measurable I im s)
  have integrable : Integrable (missingCount I s) μ :=
    integrable_finsetSum _ (fun i _ =>
      oneOn_integrable (absent_measurable I im s i))
  have support (ω : Ω) (hω : ω ∉ E) :
      missingCount I s ω = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : ω ∉ absent I s i :=
      fun h => hω (Set.mem_iUnion.mpr ⟨i, h⟩)
    simp [oneOn, hi]
  have cs := supportCauchy mE integrable
    (missingCount_square_integrable I im s) support
  rw [missingCount_mean I im ind law s] at cs
  have bound : a^2 ≤ μ.real E * (a + a^2) :=
    cs.trans (mul_le_mul_of_nonneg_left
      (missingCount_second I im ind law s hr) measureReal_nonneg)
  change a / (1+a) ≤ μ.real E ∧ μ.real E ≤ a
  constructor
  · apply (div_le_iff₀ (show 0 < 1+a by linarith)).mpr
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [bound]
  · have h := measureReal_iUnion_fintype_le
      (μ := μ) (absent I s)
    simp_rw [absent_mass I ind law s] at h
    simpa [a, r] using h

/-!

**Corollary 21.58 · Quantifying agreement at small risk.** If a is nonnegative, the gap between the two bounds is a²/(1+a) and is at most a².

**Proof.** Put the two quantities over the common positive denominator 1+a. The linear terms cancel. Dividing the remaining square by a number at least one can only reduce it.
-/

theorem missingBoundGap (a : ℝ) (ha : 0 ≤ a) :
    a - a/(1+a) = a^2/(1+a) ∧ a - a/(1+a) ≤ a^2 := by
  have hp : 0 < 1 + a := by linarith
  have e : a - a/(1+a) = a^2/(1+a) := by
    field_simp
    ring
  exact ⟨e, e.le.trans
    (div_le_self (sq_nonneg _) (by linarith))⟩

end

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-!

## Recovering the rank from the record of draws

There are two distinct tests here. To be of full column rank the observed rows need only determine the input. To preserve lengths they must also weight the coordinates appropriately. Write a sampled row as its original pair of indices. The positive common normalization leaves the kernel unchanged, as Theorem 21.66 will verify.

**Theorem 21.59 · Rank and coverage.** For a positive copy count, the unscaled rectangular sample has trivial kernel if and only if every label is present. This includes a sample of length zero.

**Proof.** If the label a is absent, use the vector that is one at a and zero elsewhere. Every measured inner product vanishes, yet its value at a is one. Conversely, for any coordinate a, choose a row with label a. Its inner product with x is the value at a divided by the positive square root of the copy count. A zero observation forces that coordinate to vanish. Apply this to every coordinate.
-/

theorem repeatedAxisRank {m s : ℕ} (hm : 0 < m)
    (J : Fin s → α × Fin m) :
    (∀ x : α → ℝ,
      (∀ j, (∑ a, repeatedAxis (J j) a * x a) = 0) → x = 0) ↔
      ∀ a : α, ∃ j, (J j).1 = a := by
  have hp := Real.sqrt_pos.2 (show (0:ℝ) < m by exact_mod_cast hm)
  constructor
  · intro test a
    by_contra miss
    let x (b : α) : ℝ := if b = a then 1 else 0
    have hz (j : Fin s) : (∑ b, repeatedAxis (J j) b * x b) = 0 := by
      have ne : (J j).1 ≠ a := fun e => miss ⟨j,e⟩
      simp [x, repeatedAxis, ne]
    have eq := congrFun (test x hz) a
    simp [x] at eq
  · intro see x hx
    funext a
    obtain ⟨j, hj⟩ := see a
    have eq := hx j
    simpa [repeatedAxis, hj, hp.ne'] using eq

/-!

**Proposition 21.60 · The sampled Gram entries.** Suppose the copy count and sample size are both positive. The inner product of two sample columns, multiplied by the number of rows of the original table divided by the sample size, is zero off the diagonal. At a diagonal label a it equals the number of occurrences of a times the rank divided by the sample size.

**Proof.** Two different coordinates cannot be supported on the same observed row. For two copies of the same column a, each row with label a contributes 1/m and all other rows contribute zero. Filter the sample indices by this label and sum the constant 1/m. The rescaling cancels m. Filtering indices counts repeated observations separately.
-/

theorem repeatedAxisSampleGram {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (J : Fin s → α × Fin m) (a b : α) :
    let r : ℝ := Fintype.card α
    let N := (Finset.univ.filter fun j => (J j).1 = a).card
    r * m / s *
        (∑ j, repeatedAxis (J j) a * repeatedAxis (J j) b) =
      if a = b then r * N / s else 0 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  dsimp only
  split
  next h =>
      subst b
      have per (j : Fin s) :
          repeatedAxis (J j) a * repeatedAxis (J j) a =
            if (J j).1 = a then 1 / (m:ℝ) else 0 := by
        by_cases ha : (J j).1 = a
        · rw [← sq]
          simp [repeatedAxis, ha, Real.sq_sqrt hp.le]
        · simp [repeatedAxis, ha]
      simp_rw [per]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      field_simp
  next h =>
      have per (j : Fin s) :
          repeatedAxis (J j) a * repeatedAxis (J j) b = 0 := by
        by_cases ha : (J j).1 = a
        · simp [repeatedAxis, ha, h]
        · simp [repeatedAxis, ha]
      simp [per]

end

/-!

## What fixed risk means quantitatively

**Corollary 21.61 · An explicit rank threshold.** Suppose 0 < δ < 1 and r is at least two and at least the square of δ/(1−δ). Then the necessary bound from Theorem 21.52 implies a sample size of at least r log r divided by four.

**Proof.** Set q equal to δ/(1−δ). Since q is positive and its square is at most r, the square of r/q is at least r. Taking logarithms yields log(r/q) at least half of log r. Also r−1 is at least r/2. Multiply the two nonnegative lower bounds and apply the necessary bound. The threshold may depend on the risk, but the factor one quarter does not.
-/

theorem fixedRiskThreshold (r δ : ℝ) (s : ℕ)
    (hr : 2 ≤ r) (hd : 0 < δ) (hd1 : δ < 1)
    (size : (δ / (1-δ))^2 ≤ r)
    (lower : (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ)) :
    r * Real.log r / 4 ≤ (s:ℝ) := by
  have rp : 0 < r := by linarith
  have dm : 0 < 1-δ := by linarith
  let q := δ / (1-δ)
  have qp : 0 < q := div_pos hd dm
  have bound : r ≤ (r/q)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos qp 2)).mpr
    simpa only [sq] using mul_le_mul_of_nonneg_left size rp.le
  have log := Real.log_le_log rp bound
  rw [Real.log_pow, show r/q = r*(1-δ)/δ by
    dsimp [q]
    field_simp] at log
  norm_num at log
  have u : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  calc
    _ = (r/2)*(Real.log r/2) := by ring
    _ ≤ (r-1)*Real.log (r*(1-δ)/δ) :=
      mul_le_mul (by linarith) (by linarith)
        (by linarith) (by linarith)
    _ ≤ _ := lower

section

variable {α Ω : Type*} [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {μ : Measure Ω}

/-!

## Two ways of choosing a sample size

A bound on the time T until coverage can be used to select a sample size in advance. We compare this route with counting missing labels. Both calculations below concern the same event.

**Lemma 21.62 · Locating the deadline.** Almost surely at least one label is absent from the first s draws exactly when the covering time is at least s+1.

**Proof.** Work on the event of eventual coverage, which has probability one. The first covering prefix exists there. If its length is at most s, monotonicity of the seen set puts all labels in the prefix of length s. Conversely, if no label is absent, that prefix itself reaches the threshold, so the first covering prefix cannot have length greater than s. Negate the two statements and use the discreteness of time. The almost sure qualifier handles the zero fallback on paths that never cover the alphabet.
-/

theorem deadlineEvent (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) :
    (⋃ a, absent I s a) =ᵐ[μ]
      {ω | s+1 ≤ clockTime I ω (Fintype.card α)} := by
  filter_upwards [uniformCoverage_eventual I ind im law] with ω h
  let r := Fintype.card α
  let T := clockTime I ω r
  have hit : ClockHit I ω r T := clockTime_hit (covered_hit h le_rfl)
  change ω ∈ (⋃ a, absent I s a) ↔ s+1 ≤ T
  constructor
  · intro hm
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
    by_contra ht
    have le : T ≤ s := by omega
    have eq : seenLabels I ω T = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
        hit.1)
    have mem : a ∈ seenLabels I ω s :=
      seenLabels_mono I ω le (by rw [eq]; exact Finset.mem_univ _)
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp mem
    exact ha j hj hja
  · intro ht
    by_contra absentNone
    have eq : seenLabels I ω s = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true, seenLabels,
        Finset.mem_image]
      by_contra no
      exact absentNone (Set.mem_iUnion.mpr
        ⟨a, fun j hj e => no ⟨j,hj,e⟩⟩)
    have small := hit.2 s ht
    rw [eq, Finset.card_univ] at small
    exact (lt_irrefl r) small

/-!

**Theorem 21.63 · Using the mean clock.** For a nonempty finite alphabet the probability of missing a label in the first s draws is at most r(1+log r)/(s+1).

**Proof.** The nonnegative clock has finite integral. Indeed its real mean is bounded below by the strictly positive r log(r+1), whereas an infinite extended integral would have real projection zero. On the event in Lemma 21.62 the clock is at least s+1. Markov's inequality bounds the product of s+1 and the probability of this event by the clock mean. Apply Theorem 21.37 and divide by s+1. Thus even when s is zero the formula is defined.
-/

theorem coverageByMarkov (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 0 < Fintype.card α) :
    let r : ℝ := Fintype.card α
    μ.real (⋃ a, absent I s a) ≤ r*(1+Real.log r)/((s:ℝ)+1) := by
  let r := Fintype.card α
  let f (ω : Ω) : ℝ≥0∞ := clockTime I ω r
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have lp : 0 < Real.log ((r+1:ℕ):ℝ) := by
    apply Real.log_pos
    push_cast
    linarith
  have b := coverageClock_bounds I ind im law
  have finite : (∫⁻ ω, f ω ∂μ) ≠ ∞ := by
    have pos : 0 < (∫⁻ ω, f ω ∂μ).toReal :=
      lt_of_lt_of_le (mul_pos rp lp) b.1
    intro e
    rw [e, ENNReal.toReal_top] at pos
    exact (lt_irrefl _) pos
  have hf : AEMeasurable f μ :=
    coverageClock_aemeasurable I ind im law
  have t := mul_meas_ge_le_lintegral₀ hf ((s+1:ℕ):ℝ≥0∞)
  have m := (ENNReal.toReal_mono finite t).trans b.2
  have event : {ω | ((s+1:ℕ):ℝ≥0∞) ≤ f ω} =
      {ω | s+1 ≤ clockTime I ω r} := by
    ext ω
    change ((s+1:ℕ):ℝ≥0∞) ≤ (clockTime I ω r : ℝ≥0∞) ↔
      s+1 ≤ clockTime I ω r
    exact Nat.cast_le
  rw [event, ENNReal.toReal_mul, ENNReal.toReal_natCast] at m
  rw [measureReal_congr (deadlineEvent I ind im law s)]
  apply (le_div_iff₀ (by positivity : 0 < (s:ℝ)+1)).mpr
  rw [mul_comm]
  simpa only [Measure.real, Nat.cast_add, Nat.cast_one] using m

/-!

**Theorem 21.64 · Two sufficient budgets for coverage.** Take r at least two and 0 < δ < 1. Each of the following conditions suffices to make the probability of at least one missing label at most δ. The clock condition is s+1 ≥ r(1+log r)/δ. The counting condition is s ≥ r log(r/δ).

**Proof.** Under the clock condition multiply by δ and divide by s+1 in Theorem 21.63. For the other condition give each label a miss allowance of δ/r. This lies strictly between zero and one. Corollary 17.17 applied with this allowance puts the miss probability of each label strictly below δ/r. The upper bound from Theorem 21.57 adds the r probabilities. Their sum is less than δ. Neither bound controls the spread of the nonzero Gram entries.
-/

theorem eitherCoverageBudget (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) :
    let r : ℝ := Fintype.card α
    r*(1+Real.log r)/δ ≤ (s:ℝ)+1 ∨
      r*Real.log (r/δ) ≤ (s:ℝ) →
      μ.real (⋃ a, absent I s a) ≤ δ := by
  let r : ℝ := Fintype.card α
  have two : 2 ≤ r := by
    dsimp [r]
    exact_mod_cast hr
  have rp : 0 < r := by linarith
  dsimp only
  rintro (clock | count)
  · apply (coverageByMarkov I ind im law s (by omega)).trans
    apply (div_le_iff₀ (by positivity : 0 < (s:ℝ)+1)).mpr
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp clock
  · have dp := div_pos hd rp
    have du : δ/r < 1 := (div_lt_iff₀ rp).mpr (by linarith)
    have h := (rsMissLogBudget r (δ/r) (by linarith) dp du s).2
    rw [one_div, inv_div] at h
    have miss : (1-1/r)^s < δ/r := by
      rw [show 1-1/r = (r-1)/r by field_simp]
      exact h count
    apply (missingSandwich I im ind law s hr).2.trans
    have bound := (lt_div_iff₀ rp).mp miss
    simpa only [mul_comm] using bound.le

end

section

variable {α Ω : Type*} [Fintype α] [DecidableEq α]

/-!

## Returning to the original sampling space

The experiment on labels discards the copy index of a sampled row. The next steps check that this simplification preserves the hypotheses of the probability calculation.

**Lemma 21.65 · Coherence of the repeated frame.** On a nonempty alphabet with a positive copy count, the supremum of the normalized leverage scores is one.

**Proof.** By Lemma 21.54 the normalized score at every row is one. A row exists since there is both a label and a copy. The supremum of the constant family over these rows is its common value.
-/

theorem repeatedAxisCoherence {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) :
    let r : ℝ := Fintype.card α
    (⨆ u : α × Fin m, r*m*(∑ a, (repeatedAxis u a)^2)/r) = 1 := by
  let : Nonempty α := Fintype.card_pos_iff.mp hr
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have point (u : α × Fin m) :
      (Fintype.card α : ℝ)*m*(∑ a, (repeatedAxis u a)^2) /
        Fintype.card α = 1 :=
    (repeatedAxisWeights hm hr u).2.2
  dsimp only
  simp_rw [point]
  exact ciSup_const

/-!

**Theorem 21.66 · Rescaling and the kernel.** For any nonzero real multiplier c, the sample with all rows multiplied by c has full column rank if and only if every label is present.

**Proof.** For each input vector, distributivity pulls c out of each observed sum. A product with this multiplier is zero exactly when the other factor is zero. Hence the two kernel tests agree for every input vector. Apply Theorem 21.59.
-/

theorem scaledAxisRank {m s : ℕ} (hm : 0 < m)
    (J : Fin s → α × Fin m) {c : ℝ} (hc : c ≠ 0) :
    (∀ x : α → ℝ,
      (∀ j, (∑ a, c * repeatedAxis (J j) a * x a) = 0) → x = 0) ↔
      ∀ a : α, ∃ j, (J j).1 = a := by
  rw [← repeatedAxisRank hm J]
  have point (x : α → ℝ) (j : Fin s) :
      (∑ a, c * repeatedAxis (J j) a * x a) = 0 ↔
      (∑ a, repeatedAxis (J j) a * x a) = 0 := by
    simp_rw [mul_assoc c]
    rw [← Finset.mul_sum]
    simp [hc]
  simp_rw [point]

variable [MeasurableSpace α] [MeasurableSingletonClass α]
omit [DecidableEq α]

/-!

**Lemma 21.67 · A projected uniform row.** A row drawn uniformly among all pairs projects to a uniform label if the label type is nonempty and the copy count is positive.

**Proof.** Compare the measures on singletons. The inverse image of the singleton containing a is the set of all pairs with first coordinate a. There are exactly m of these among rm equiprobable rows, so the inverse image has mass 1/r. This agrees with the uniform measure on the label singleton. Since every set of labels is a finite union of disjoint singletons, the measures agree on all sets.
-/

theorem uniformRowLabel {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) :
    HasLaw (Prod.fst : α × Fin m → α)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  classical
  let : Nonempty α := Fintype.card_pos_iff.mp hr
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have rp : (0:ℝ) < Fintype.card α := by exact_mod_cast hr
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  let S : Finset (α × Fin m) :=
    ({a} : Finset α) ×ˢ (Finset.univ : Finset (Fin m))
  have fibre : (Prod.fst : α × Fin m → α) ⁻¹' {a} =
      (S : Set (α × Fin m)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, S,
      Finset.mem_coe, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true]
  rw [Measure.real, Measure.map_apply measurable_fst
    (measurableSet_singleton a), fibre, uniformOn_univ,
    Measure.count_apply_finset, Measure.real, uniformOn_univ,
    Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_div]
  simp only [S, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
    one_mul, ENNReal.toReal_natCast, ENNReal.toReal_one,
    Nat.cast_mul, ENNReal.toReal_mul]
  field_simp

/-!

**Theorem 21.68 · The experiment after forgetting the copy.** For independent measurable uniform row draws, the sequence of first coordinates consists of independent measurable uniform labels.

**Proof.** Projection is measurable. Compose each random row with this map. Independence is preserved by applying a measurable function separately to each draw. Composition of the row law with Lemma 21.67 identifies each projected law. There is no conditioning on how often a label appears.
-/

theorem projectedRows {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α)
    [MeasurableSpace Ω] {μ : Measure Ω}
    (J : ℕ → Ω → α × Fin m) (meas : ∀ j, Measurable (J j))
    (ind : iIndepFun J μ)
    (law : ∀ j, HasLaw (J j) (uniformOn Set.univ) μ) :
    let I := fun j ω => (J j ω).1
    (∀ j, Measurable (I j)) ∧ iIndepFun I μ ∧
      ∀ j, HasLaw (I j) (uniformOn Set.univ) μ := by
  refine ⟨fun j => (meas j).fst, ?_, ?_⟩
  · exact ind.comp (γ := fun _ => α) (fun _ => Prod.fst)
      (fun _ => measurable_fst)
  · exact fun j => (uniformRowLabel hm hr).fun_comp (law j)

end

/-!

**Proposition 21.69 · Keeping the second moment.** Suppose the first moment a and second moment q are positive, q is strictly below a+a² and the support inequality a² ≤ bq holds for an event of mass b. Then a/(1+a) is strictly smaller than a²/q, which is at most b.

**Proof.** Multiply the strict moment bound by a. Expanding the right side gives a² times 1+a. Divide by the two positive denominators. For the other comparison divide the support inequality by q. Thus an exact second moment can improve the lower estimate.
-/

theorem exactSupportImprovement (a q b : ℝ)
    (ha : 0 < a) (hq : 0 < q) (sharp : q < a+a^2)
    (support : a^2 ≤ b*q) :
    a/(1+a) < a^2/q ∧ a^2/q ≤ b := by
  refine ⟨?_, (div_le_iff₀ hq).mpr support⟩
  apply (div_lt_div_iff₀ (by linarith : 0 < 1+a) hq).mpr
  nlinarith only [mul_lt_mul_of_pos_left sharp ha]

/-!

## A lower bound stated for the sampled matrix

**Theorem 21.70 · The logarithm survives perfect balance.** Take r at least two and a positive number m of copies of each scaled coordinate row. Take the first s draws of an independent sequence of uniform rows, with s positive. Each draw uses replacement. Fix 0 < δ < 1 and ε < 1. Outside a measurable exceptional event of probability at most δ, suppose that for every x the observed squared energy multiplied by rm/s is at least (1−ε) times its original squared norm. If r is at least the square of δ/(1−δ), then s is at least r log r divided by four.

**Proof.** Forget the copy index on every draw. By Theorem 21.68 the resulting labels are measurable, independent and uniform. Keep the same exceptional event. Fix one outcome outside it and one vector. Theorem 21.55 writes the normalized energy as r/s times the sum of its squared coordinates at the observed labels. Indexing the s draws by the integers from zero through s−1 gives exactly the lower inequality of Theorem 21.52. Its second conclusion bounds s below by (r−1) log(r(1−δ)/δ). Apply Corollary 21.61. This argument lets the tested vector depend on the outcome precisely because the lower inequality holds simultaneously for all vectors on each good outcome.
-/

theorem balancedFrameLowerBound {α Ω : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {μ : Measure Ω} {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hr : 2 ≤ Fintype.card α)
    (J : ℕ → Ω → α × Fin m) (jm : ∀ j, Measurable (J j))
    (ind : iIndepFun J μ)
    (law : ∀ j, HasLaw (J j) (uniformOn Set.univ) μ)
    {E : Set Ω} (mE : MeasurableSet E)
    {ε δ : ℝ} (he : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (risk : μ.real E ≤ δ)
    (threshold : (δ/(1-δ))^2 ≤ (Fintype.card α : ℝ))
    (good : ∀ ω ∉ E, ∀ x : α → ℝ,
      (1-ε) * (∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)*m/s *
        ∑ j : Fin s, (∑ a, repeatedAxis (J j ω) a * x a)^2) :
    let r : ℝ := Fintype.card α
    r * Real.log r / 4 ≤ (s:ℝ) := by
  let I := fun j ω => (J j ω).1
  obtain ⟨meas, iid, marginal⟩ :=
    projectedRows hm (by omega) J jm ind law
  have transfer (ω : Ω) (hω : ω ∉ E) (x : α → ℝ) :
      (1-ε)*(∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)/s *
        ∑ j ∈ Finset.range s, (x (I j ω))^2 := by
    have e := repeatedAxisEnergy hm hs (fun j => J j ω) x
    have index := Fin.sum_univ_eq_sum_range
      (fun j => (x (I j ω))^2) s
    rw [← index]
    exact (good ω hω x).trans_eq e
  have lower := (blockSampleNecessary I meas iid marginal s hr
    mE he hd hd1 risk transfer).2
  exact fixedRiskThreshold _ δ s (by exact_mod_cast hr)
    hd hd1 threshold lower

/-!

# 22. Estimating leverage before sampling

Computing a full thin QR factorization to decide which rows to keep can consume the work we hoped to save. There is a less direct route. First find any useful change of column coordinates. Then estimate the squared lengths of the transformed rows all at once. This is the principle behind the fast leverage algorithms of Drineas, Magdon-Ismail, Mahoney and Woodruff.

## A rough change of basis

For clarity assume A has full column rank d. Draw a first sketch T that embeds its range with squared-norm distortion θ less than one. Compute a thin QR factorization TA = QR, taking R square and nonsingular. The embedding implies nonsingularity because a vector in the null space of TA would also belong to that of A. Put B = A times the inverse of R. For every z,

(1−θ) ‖Bz‖² ≤ ‖z‖² ≤ (1+θ) ‖Bz‖².

Indeed TB has orthonormal columns. If U spans the range with orthonormal columns, write B = UC with C square. The eigenvalues of CᵀC and CCᵀ coincide because C is invertible. They lie between 1/(1+θ) and 1/(1−θ). Applying the CCᵀ bound to each uᵢ shows that the squared row norms of B lie between ℓᵢ/(1+θ) and ℓᵢ/(1−θ). In particular the inequalities are relative even on a row of very small positive leverage. A zero row stays zero.

**Lemma 22.1 · From a rough basis to safe weights.** With θ at most one third, each squared row norm lies between three quarters and three halves of its score. If a second map preserves these squared row norms within one third, the final weights lie between one half and twice the scores.

**Proof.** Multiply the lower factors 3/4 and 2/3 and the upper factors 3/2 and 4/3. The same comparison on integer-scaled readings requires only linear arithmetic.
-/

theorem rsTwoMaps (l b w : Nat) (a : 3*l ≤ 4*b)
    (c : 2*b ≤ 3*l) (e : 2*b ≤ 3*w) (f : 3*w ≤ 4*b) :
    l ≤ 2*w ∧ w ≤ 2*l := by
  omega

/-!
## Compress on the right

Explicitly forming B by n triangular solves still costs order nd² operations on a dense table. Instead use a d by k random matrix Ω, independent of the first sketch, whose transpose preserves the squared norms of a fixed list of n vectors to relative error γ. For instance take independent Gaussian entries of variance 1/k and k of order γ⁻² log(n/δ). The fixed-vector tail estimate followed by a union bound suffices. Condition on T to make the rows of B a fixed list before applying this argument.

Solve RW = Ω once for k right sides, form AW, and compute the squared row norms wᵢ of AW. This expression equals BΩ in exact arithmetic. Its main arithmetic beyond the first factorization is of order d²k plus k times the number of nonzero entries of A, together with the output cost of reading nk entries. Rows of AW can be handled in blocks and discarded after accumulating their norms. When k exceeds d, the second compression may be an unnecessary expense.

**Proposition 22.2 · Normalize after taking both bounds.** If every score is between zero and one, the scores sum to a positive d, and the weights satisfy the conclusion of Lemma 22.1, sampling proportional to the weights yields B at most 4d in the notation of Chapter 18.

**Proof.** The total weight W lies between d/2 and 2d by summing the two pointwise bounds. It is positive, so the normalized weights sum to one. If d were zero, all weights would vanish and proportional sampling would be undefined. For positive d, every positive-score row has probability at least ℓᵢ divided by 4d. The symbol B in this conclusion denotes the maximum sampling ratio. The matrix of transformed coordinates was used only to construct the weights.
-/

theorem rsNormalize (l w d W : Nat) (a : l ≤ 2*w)
    (b : W ≤ 2*d) : l*W ≤ 4*d*w := by
  calc
    l*W ≤ 2*w*(2*d) := Nat.mul_le_mul a b
    _ = 2*2*d*w := by ac_rfl
    _ = 4*d*w := rfl

/-!

**Exercise 22.3 · A hidden dependence.** Suppose k is less than d. Can a fixed realization of the right map preserve the squared norm of every row chosen after seeing it, with relative error γ strictly below one? Give the two-dimensional version.

**Solution.** The transpose of the map has a nonzero null vector by dimension. For a single column (a,b) with at least one nonzero entry, the perpendicular row (−b,a) is annihilated. Thus a fixed-list guarantee must be applied before allowing a choice of rows that depends on the same randomness.
-/

theorem rsNullRow (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    (-b)*a+a*b = 0 ∧ (-b ≠ 0 ∨ a ≠ 0) := by
  rw [Int.neg_mul, Int.mul_comm b a]
  omega

/-!

## Construct a missing row

Here is a way to find the obstruction, without knowing the rank in advance. Think of the transpose of the sketch as a linear map from d inputs to k outputs. If there is no output, take any coordinate vector. Otherwise write f for the first output. Insert a leading zero into a shorter vector x to obtain Ux. If f vanishes on all padded vectors, use these as the reduced inputs. Otherwise find a pivot v whose first entry is one with f(v) nonzero. Try the first unit vector. If its reading is zero, add a padded vector with nonzero reading.

Send x to f(v) Ux minus f(Ux) v. The first output cancels. If the constructed vector vanishes, its first coordinate forces f(Ux) to be zero and then f(v) Ux forces x to be zero. The remaining system has d−1 free inputs and k−1 outputs. A nonzero solution of that smaller problem therefore lifts to a nonzero solution of the original problem. This is the induction used in Dimension.kernel. Once a nonzero erased row is available, every lower guarantee with γ below one requires a strictly positive squared output. The erased row contradicts all those guarantees at once.

**Exercise 22.4 · Counting the work.** In an idealized model charge nd² for forming the full transformed table and (d²+nd)k for the compressed alternative. For n equal to ten thousand and d equal to two hundred, determine the greatest integer k with a strict saving. Which costs are being held fixed?

**Solution.** The ratio is 400000000 divided by 2040000, just above 196. Thus k can be at most 196. Both choices use the same pilot sketch and QR. This arithmetic comparison omits communication, the generation of Ω and the constants in a finite-sample probability guarantee.
-/

theorem rsCompressWork (k : Nat) :
    (200^2+10000*200)*k < 10000*200^2 ↔ k ≤ 196 := by
  omega

/-!
# 23. The cross term the embedding misses

A small subspace distortion controls how a least squares objective curves along the model. A fit also depends on its slope at the true minimizer. In an inconsistent problem, that slope after sketching need not vanish. Its size is the second quantity to estimate.

## Write the fit in orthogonal coordinates

Take A of positive rank r with range basis U as before. Write the fixed response as b = Uy⋆ + e with y⋆ = Uᵀb and Uᵀe = 0. Optimizing over y is equivalent to optimizing over fitted values Ax, including when x itself is not identifiable. For the sampled problem put

G = UᵀSᵀSU,       g = UᵀSᵀSe.

If G is positive definite then the sampled minimizer in these coordinates is unique. The normal equation for h = ŷ−y⋆ reads Gh = g. It follows by expanding ‖S(Uh−e)‖², whose variable terms are hᵀGh−2hᵀg. On the original data the orthogonality of the residual gives the different expression

‖Uŷ−b‖² = ‖e‖² + ‖h‖².

The constant ‖Se‖² in the sampled objective does not appear in the normal equation. Estimating it well can matter when reporting the objective value. It is unnecessary for locating the minimizer once G and g have been controlled.

## Why the normal equation has a solution

Assume the sketched energy is positive on every nonzero coefficient vector. Can we obtain a minimizer without taking existence of an inverse for granted? For this paragraph let M be the sketched basis SU. Its Gram operator G has zero kernel. Indeed, if Gu vanishes then the squared norm of Mu is zero, which forces u to vanish.

Append an extra scalar t to the unknown coefficient vector u and consider the map

(t,u) ↦ Gu−tg.

The target dimension is r and the domain dimension is r+1. Eliminating r homogeneous equations in r+1 unknowns leaves at least one free variable. Give that variable the value one and any remaining free variables the value zero. Back substitution produces a nonzero vector in the kernel. Its first coordinate cannot vanish. Otherwise Gu would vanish, giving the zero vector once more. Dividing the other coordinates by t therefore gives a solution to the normal equation. Subtract two solutions to see uniqueness. If h solves the equation, the residual Mh−Se is orthogonal to every Mv. Thus moving from h to h+v increases the sampled squared loss by exactly the squared norm of Mv. This proves optimality.

**Lemma 23.1 · Curvature and tilt.** For a scalar quadratic Gu²−2gu with Gh=g, the excess over its value at h is G times the square of u−h.

**Proof.** Replace g by Gh in both values and expand. The identity is independent of the sign of G, while positivity is what turns it into a minimization certificate.
-/

theorem rsTilt (G g h u : Int) (a : G*h = g) :
    G*u*u-2*g*u-(G*h*h-2*g*h) = G*(u-h)*(u-h) := by
  subst g
  simp only [Int.sub_mul,Int.mul_sub]
  rw [show G*u*h = G*h*u by ac_rfl]
  rw [Int.mul_assoc 2, Int.mul_assoc 2]
  omega

/-!
## A moment for the tilt

Write g as the mean of s independent copies of v = uᵢ eᵢ / pᵢ. Every positive-score row has positive sampling probability and all other uᵢ are zero. The mean of v is Uᵀe = 0. Thus by expanding the square and eliminating the independent cross terms we have

E ‖g‖² = (1/s) Σ ℓᵢ eᵢ² / pᵢ ≤ (B/s) ‖e‖²,

with the sum restricted to positive probabilities. At leverage probabilities the exact answer is r/s times the residual energy on positive-score rows. If the entire residual is on zero-score rows, the tilt vanishes identically. A fitted value can then be correct even if the sampled problem appears consistent and the original one is inconsistent.

**Proposition 23.2 · A weighted energy test.** In a two-block model suppose the two sampling ratios are bounded by B. Then their residual-weighted sum is at most B times the total residual energy for any nonnegative block energies.

**Proof.** Multiply each upper bound by its block energy and add. This is also the induction step used when accumulating a longer list of contributions. Omitting a block with zero ratio causes no loss in the exact sum.
-/

theorem rsResidualMass (x y u v B : Nat) (h : u ≤ B) (j : v ≤ B) :
    u*x + v*y ≤ B*(x+y) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right x h)
    (Nat.mul_le_mul_right y j)

/-!
## Exact embedding, wrong answer

Let U be the normalized column (1,1) and e the normalized column (1,−1). Draw one row uniformly and scale by √2. The Gram scalar is always one. The sampled g equals one or minus one with equal probability. For b=e the full optimum in the range is zero. Either sampled fit has squared residual two on the full problem, exactly twice optimal.

**Exercise 23.3 · Several draws in the same example.** Let s be positive and k the number of first-row draws. Find the fitted coordinate and characterize when its square is at most one quarter.

**Solution.** The coordinate is (2k−s)/s. Its magnitude is at most one half exactly when k lies between s/4 and 3s/4. Even though no draw ever changes G, imbalance in the signs can change the fit.
-/

theorem rsSignBalance (s k : Int) :
    (-s ≤ 2*(2*k-s) ∧ 2*(2*k-s) ≤ s) ↔
      (s ≤ 4*k ∧ 4*k ≤ 3*s) := by
  omega

/-!
## Unbiased slope, biased fit

To isolate the inverse in the normal equation, use the same normalized U and e but choose the first row with probability p and the second with probability 1−p, both positive. For a single draw the first outcome gives G=g=1/(2p). The second gives G=1/(2(1−p)) and g equal to minus this number. The mean G is one and the mean g is zero, exactly as the theory requires. Nevertheless the fitted displacement g/G is one on the first outcome and minus one on the second. Its expectation is 2p−1. Even an arbitrarily large collection of independently computed one-row fits averaged with equal weights will retain this bias when p differs from one half.

Pooling the sampled normal equations is a different operation. With s draws the pooled displacement is a ratio of two sample means. By the strong law of large numbers its numerator tends to zero and its denominator tends to one almost surely, so the ratio tends to zero. The distinction matters when workers are permitted to transmit a fitted coefficient but cannot transmit their local curvature. The missing quantity determines how their fits should be weighted.

## Which experiment does the response belong to?

There is a distinction between averaging fitted coefficients and pooling equations. In the two-row example let p be the probability of drawing the first row and let q = 1−p be the probability of drawing the second. Suppose that both probabilities are positive. After a total of s draws with k occurrences of the first row, multiply the summed objective by 2pq. This factor is positive, so the minimizer does not change. The result is

kq(x−1)² + (s−k)p(x+1)².

Write A = kq and B = (s−k)p. If (A+B)h = A−B, the difference between the objective at x and at h is (A+B)(x−h)². In particular, two draws of the first row give h = 1, two of the second give h = −1, and one of each gives h = 1−2p. That last value is zero only for the uniform law.

With two independent draws the three cases have probabilities p², q² and 2pq. The expected pooled coefficient is (2p−1)(1−2pq). The expected average of two separately fitted coefficients is 2p−1. Pooling has already reduced the magnitude of the bias, although it has not eliminated it for unequal probabilities. For p equal to three quarters the mean of the local fits is one half. The expected pooled fit is five sixteenths. Computing only the expected slope would not reveal this distinction.

**Exercise 23.4 · An adaptive response.** Return to the uniform draws in Exercise 23.3 and set s equal to two. Write down the three possible fitted coordinates and their probabilities for the fixed residual. Then explain why selecting a response after observing a general sketch is outside the preceding moment proof.

**Solution.** The ordered words have sign sums two, zero, zero and minus two, giving coordinates one and minus one each with probability one quarter and zero with probability one half. The mean square is one half. In the proof of the moment formula the residual vector was fixed while summing over the draws. Choosing its entries as functions of the whole sample can destroy both centering and independence of the contributions.
-/

theorem rsPairEnergy (x : Int) :
    (x+x)*(x+x)+(x-x)*(x-x)+(x-x)*(x-x)+(-x-x)*(-x-x) =
      8*(x*x) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.neg_mul,Int.mul_neg]
  omega

/-!
## A response chosen after the sketch

Return to uniform sampling with two draws. Keep the residual e except on the word consisting of two second-row draws. On that word use −e. The new response is still perpendicular to the fitted column for every outcome. In dictionary order the two signed contributions are now (+,+), (+,−), (−,+), (+,+).

Either coordinate is positive on three of the four words. Both are positive on two of the four. Their joint probability is one half, while the product of their marginal probabilities is nine sixteenths. Neither contribution is centered. The selection rule used an outcome of the experiment to choose which experiment to report.

The fitted coefficients are now 1, 0, 0 and 1. Their mean changed from zero to one half. Their mean square did not change. This is a useful warning about numerical tests of proofs. A moment identity can survive the failure of the assumptions used to derive it.

## Which message should a worker send?

In the two-row experiment one number can suffice, provided its meaning is agreed in advance. Each worker can report the fraction of draws of the first row. Knowing the sample sizes and p, the coordinator can reassemble both terms in the normal equation. A report of a local minimizer used as a vote has a different interpretation. The distinction survives even when each worker sees just one observation.

Write tₙ for the frequency of the first row in n draws. Let uₙ = tₙ/(2p) and vₙ = (1−tₙ)/(2(1−p)). The mean curvature is Gₙ = uₙ+vₙ and the mean tilt is gₙ = uₙ−vₙ. These expressions use inverse probabilities once. Squaring the weights again would describe another estimator.
-/

section
open Filter

noncomputable def rsFrequency {Ω : Type*} (A : ℕ → Set Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, (A i).indicator
    (fun _ => (1:ℝ)) ω) / (n:ℝ)

noncomputable def rsCurvature (p t : ℝ) :=
  t / (2*p) + (1-t) / (2*(1-p))

noncomputable def rsTiltMean (p t : ℝ) :=
  t / (2*p) - (1-t) / (2*(1-p))

/-!

**Proposition 23.5 · Two limits on the same sequence of draws.** Suppose the first-row indicators are pairwise independent and identically distributed with first-row probability p strictly between zero and one. Almost surely Gₙ tends to one, gₙ tends to zero, the pooled displacement gₙ/Gₙ tends to zero and the average 2tₙ−1 of the one-draw fits tends to 2p−1.

**Proof.** The first indicator is integrable because it is bounded on a probability space. Its integral is p. The strong law for identically distributed pairwise independent variables gives a single event of probability one on which tₙ tends to p. Work on this event. The two weighted frequencies tend to one half each, so their sum tends to one and their difference tends to zero. Division is continuous at the limiting pair since the limiting denominator is one. Finally the affine map t ↦ 2t−1 gives the fourth limit on the very same event. □
-/

theorem rsStrongLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (ha : MeasurableSet (A 0))
    (ind : ∀ i j, i ≠ j → IndepFun
      ((A i).indicator (fun _ => (1:ℝ)))
      ((A j).indicator (fun _ => (1:ℝ))) μ)
    (law : ∀ i, IdentDistrib
      ((A i).indicator (fun _ => (1:ℝ)))
      ((A 0).indicator (fun _ => (1:ℝ))) μ μ)
    (p : ℝ) (prob : μ.real (A 0) = p)
    (pos : 0 < p) (small : p < 1) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => rsCurvature p (rsFrequency A n ω))
        atTop (nhds 1) ∧
      Tendsto (fun n => rsTiltMean p (rsFrequency A n ω))
        atTop (nhds 0) ∧
      Tendsto (fun n => rsTiltMean p (rsFrequency A n ω) /
        rsCurvature p (rsFrequency A n ω)) atTop (nhds 0) ∧
      Tendsto (fun n => 2*rsFrequency A n ω-1)
        atTop (nhds (2*p-1)) := by
  let X := fun i => (A i).indicator (fun _ => (1:ℝ))
  have hx : Integrable (X 0) μ :=
    (integrable_const (1:ℝ)).indicator ha
  have mean : (∫ x, X 0 x ∂μ) = p := by
    simp [X, integral_indicator ha, prob]
  have freq : ∀ᵐ ω ∂μ, Tendsto
      (fun n => rsFrequency A n ω) atTop (nhds p) := by
    have q := strong_law_ae_real X hx
      (fun {i j} hij => ind i j hij) law
    rw [mean] at q
    exact q
  filter_upwards [freq] with ω hω
  have t : Tendsto (fun n => rsFrequency A n ω / (2*p))
      atTop (nhds (1/2)) := by
    have h := hω.div_const (2*p)
    rw [show p/(2*p) = 1/2 by field_simp] at h
    exact h
  have z : Tendsto (fun n =>
      (1-rsFrequency A n ω) / (2*(1-p)))
      atTop (nhds (1/2)) := by
    have nz : 0 < 1-p := by linarith
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hω
    have q := h.div_const (2*(1-p))
    rw [show (1-p)/(2*(1-p)) = 1/2 by field_simp] at q
    exact q
  have g := t.add z
  have b := t.sub z
  rw [show (1:ℝ)/2+1/2 = 1 by norm_num] at g
  rw [sub_self] at b
  have ratio := b.div g (by norm_num)
  rw [zero_div] at ratio
  exact ⟨g,b,ratio,(hω.const_mul 2).sub_const 1⟩


end

/-!
# 24. Two tolerances for least squares

Fix a relative excess τ between zero and one for the squared full residual. Applying a single embedding to the range enlarged by b is convenient, but the distortion needed by the simplest ratio argument is of order τ. The sample count in a squared-inverse distortion bound then grows as 1/τ². We can separate the curvature test from the tilt test and spend less precision on the first one.

## A deterministic implication

Retain the notation G, g, e and h of Chapter 23. Require the minimum eigenvalue of G to be at least one half. For the tilt require 4‖g‖² ≤ τ‖e‖². Inverting G in the normal equation gives ‖h‖ ≤ 2‖g‖. Thus the full squared residual at the sampled solution is at most (1+τ)‖e‖². If the optimal residual is zero, the tilt is identically zero and positive curvature suffices for exact fitting in exact arithmetic. This case needs no division by residual energy.

**Theorem 24.1 · A cleared certificate.** Let E be the optimal squared residual, H the squared displacement of the fit, and D an upper bound on the squared tilt. With τ represented by a/d, assume H ≤ 4D and 4dD ≤ aE. Then the full error clears the desired target.

**Proof.** Scale the displacement inequality by d and use the second hypothesis. Adding dE to both sides proves the claim. The statement concerns measured energies after scaling to a common grid.
-/

theorem rsFit (E H D a d : Nat)
    (h : H ≤ 4*D) (g : 4*d*D ≤ a*E) :
    d*(E+H) ≤ (d+a)*E := by
  have m := Nat.mul_le_mul_left d h
  rw [← Nat.mul_assoc, Nat.mul_comm d 4] at m
  rw [Nat.mul_add, Nat.add_mul]
  omega

/-!
## A displacement bound without inversion

At the sampled optimum the normal equation gives the identity ⟨h,g⟩ = ‖SUh‖². Our curvature requirement therefore implies ‖h‖² ≤ 2⟨h,g⟩. Subtract twice the tilt from the displacement and expand its squared norm.

0 ≤ ‖h−2g‖² = ‖h‖²−4⟨h,g⟩+4‖g‖² ≤ 4‖g‖²−‖h‖².

This proves the factor four directly. The argument applies even at zero displacement, and makes no demand on the size of the optimal residual. What matters is that the normal equation is exact. With an iterative solve, the missing equation residual would enter the cross term and require its own error allowance.

## Probability budget

For a fixed response use the leverage-dominated distribution of Chapter 18 with maximum ratio B. The two-sided estimate of Chapter 20 with distortion one half meets failure δ/2 when s is at least 12B log(4r/δ). By the second moment in Chapter 23 and Markov's inequality, the tilt requirement fails with probability at most 4B/(sτ) if e is nonzero. To make this at most δ/2 require s ≥ 8B/(τδ). Take the ceiling of the maximum of the two requirements. The same S is used for both events. No independence between G and g is invoked.

**Exercise 24.2 · A budget for a fixed response.** Let r and B be 50, τ equal to 0.01 and δ equal to 0.1. Use the bound log 2000 less than eight. Which term dominates and by how much does the sufficient count change if τ halves?

**Solution.** The curvature count is bounded by 4800 and the tilt count is 400000. Halving τ doubles the active constraint, yielding 800000. The comparison illustrates a 1/τ dependence at fixed risk, with a large price for confidence under Markov's inequality.
-/

theorem rsFitBudget :
    2000 * 10^8 < 27^8 ∧
    max (12*50*8) (8*50*100*10) = 400000 ∧
    max (12*50*8) (8*50*200*10) = 800000 := by
  decide

/-!
## Confidence by selection

A way to avoid the inverse dependence on δ is to solve multiple independent problems with constant failure probability, and evaluate their true residuals. For example choose s to give failure at most one quarter on each trial. Let r be the rank of A. Mark a trial as failed if SU has rank less than r, or equivalently if SA loses rank relative to A. Among the remaining trials return one minimizing the original residual, or report failure if the list is empty. One good trial suffices. With k independent trials the chance all fail is at most four raised to minus k. Evaluating the candidates requires another pass over A and b, but the residuals can be accumulated together on that pass.

-/

def rsBest (b : Nat) : List Nat → Nat
  | [] => b
  | x :: xs => rsBest (min b x) xs

/-!

**Proposition 24.3 · A minimum preserves one success.** If some energy in a list is at most a threshold, the running minimum initialized with any energy finishes at most that threshold.

**Proof.** The running value is nonincreasing at every step. If the first candidate is the witness, all subsequent values remain small enough. Otherwise the suffix still contains the witness. The disjunction in the proof permits the current minimum itself to be the witness.
-/

theorem rsWitness (b t : Nat) (xs : List Nat)
    (h : b ≤ t ∨ ∃ x ∈ xs, x ≤ t) : rsBest b xs ≤ t := by
  induction xs generalizing b with
  | nil =>
    simp at h
    exact h
  | cons a xs ih =>
    rw [rsBest]
    apply ih
    rcases h with h | ⟨x,hx,ht⟩
    · exact Or.inl (by omega)
    · rcases List.mem_cons.mp hx with e | e
      · exact Or.inl (by omega)
      · exact Or.inr ⟨x,e,ht⟩

/-!

**Exercise 24.4 · The cost of a shared pilot.** Suppose a common pilot for estimating the probabilities fails with probability at most one thousandth. Given a good pilot, each of five independent trials fails with probability at most one quarter. Is total risk at most two thousandths certified?

**Solution.** Condition on the pilot and add its failure probability to the fifth power of one quarter. Since 4⁵ is 1024, this sum is strictly below two thousandths. Raising the unconditional single-trial failure bound to the fifth power would ignore the common source of failure.
-/

theorem rsSharedPilot :
    4^5 + 1000 < 2*4^5 := by
  decide

/-!
## A pilot that fails on every retry

Independence given the pilot permits different failure probabilities. For a fixed good pilot write them as q₁ through q₅. Their product is at most (1/4)⁵, by multiplying the bounds one at a time. For a bad pilot use the bound one. Average only after taking this product. Nothing in the calculation requires two trials to have the same distribution.

Suppose the pilot is bad with probability 1/1000. On that event every trial fails. Otherwise the trials fail independently with probability one quarter. An isolated trial has failure probability 1003/4000, a little above one quarter. Raising this fraction to the fifth power gives a number below 1/1000. That is already impossible for the true failure probability of five retries. The bad pilot alone consumes 1/1000.

Conditioning on the pilot gives the exact risk 1/1000+(999/1000)(1/4)⁵ = 2023/1024000. This value is below 2/1000, close to the conservative certificate in the exercise. A practitioner comparing ways to improve the algorithm should first ask how much risk could possibly be removed by additional trials that share the same pilot.

# 25. A sketch as a change of coordinates

Suppose the application asks for a highly accurate solution and can afford a few passes over the original matrix. An attractive use of a modest sketch is to choose coordinates in which those passes reduce the error rapidly. This separates the accuracy requested by the user from the distortion requested of the sketch.

**Figure 25 · A sketched triangular factor.** A small QR decomposition supplies a change of variables. The final solve still uses the original operator.

## The right factor

Let A be n by d of full column rank and let S embed its range with distortion ε in squared norm. Compute a thin QR factorization SA = QR with R invertible. Set B = A times the inverse of R and solve the original least squares problem in coordinates y = Rx. The residual by definition equals By−b. Returning to x after solving in y preserves the fitted value. In particular the response b need not appear in the sketch.

As in Chapter 22, for all y we have (1−ε)‖By‖² ≤ ‖y‖² ≤ (1+ε)‖By‖². Thus every eigenvalue of H = BᵀB is between a = 1/(1+ε) and c = 1/(1−ε). The spectral condition number of H is at most c/a. The condition number of B is at most the square root of that ratio. A poor condition number of R itself remains possible. For example when S is the identity and A is diagonal with entries one and a tiny positive number, a valid choice is R=A and B=I.

**Proposition 25.1 · Designing for a condition number.** To guarantee a condition number for B of at most K by this bound, it suffices that ε ≤ (K²−1)/(K²+1). Under the stated estimate these tests are equivalent after clearing the positive denominators.

**Proof.** Multiply the squared condition test by 1−ε and move the terms involving ε to one side. The checked comparison uses ε equal to h/d and a general integer bound M for K².
-/

theorem rsCondition (h d M : Int) :
    d+h ≤ M*(d-h) ↔ (M+1)*h ≤ (M-1)*d := by
  rw [Int.mul_sub,Int.add_mul,Int.sub_mul,Int.one_mul,Int.one_mul]
  omega

/-!

**Exercise 25.2 · Two distortions.** Compare ε equal to three fifths with ε equal to one third. Determine the smallest certified integer bound for the condition number of H in each case, and say what this implies for B.

**Solution.** The first ratio is four, giving a condition number at most two for B. The second ratio is two, giving at most √2. Both statements concern the transformed design and its Gram matrix. Neither is a relative error estimate for the original coefficients.
-/

theorem rsConditionTargets (M : Nat) :
    (5+3 ≤ M*(5-3) ↔ 4 ≤ M) ∧
    (3+1 ≤ M*(3-1) ↔ 2 ≤ M) := by
  omega

/-!
## The cost of an application

A product By is obtained by solving Rz=y followed by the product Az. A product Bᵀw is obtained by first multiplying by Aᵀ and then solving Rᵀv=Aᵀw. Reversing this order would change the adjoint and may even give incompatible dimensions. A pair of products uses about two sparse matrix applications and two triangular solves. One can accumulate Aᵀ(Az−b) in a row stream if a dense accumulator of length d is available. Accumulating the full Gram matrix would instead require storage quadratic in d in addition to R.

The order of the two operations matters for parallel communication. A distributed product Az can keep the rows of A on separate workers. The adjoint application must sum their contributions to each parameter. On a machine where reductions dominate computation, a method with fewer iterations may be faster despite a more expensive initial sketch. Counting individual floating point operations misses this effect.

**Lemma 25.3 · The adjoint order in two dimensions.** Let R have rows (1,t) and (0,1). For a row (a,b) of A and a vector (x,y), applying the row after the triangular solve equals applying the transformed row directly.

**Proof.** Solving gives (x−ty,y). The transformed row has coordinates (a,b−at). Equality of the two scalar products follows by distribution. The same calculation identifies the corresponding column in the adjoint.
-/

theorem rsRightSolve (t a b x y : Int) :
    a*(x-t*y)+b*y = a*x+(b-a*t)*y := by
  rw [Int.mul_sub,Int.sub_mul,Int.mul_assoc a t y]
  omega

/-!
## An initialization

A natural starting point in y is QᵀSb. It is the exact solution of the sketched problem expressed in the new coordinates, since the sketched design there is Q. It can be poor even with an excellent embedding of the model range, as the cross term in Chapter 23 demonstrates. A convergence guarantee must either control the initial error separately or express the final error as a reduction of it.

**Exercise 25.4 · Reusing a factor.** A setup costs 120 time units. Each transformed solve costs 15 and a direct alternative costs 39 per response. At how many responses is the setup strictly profitable? State the assumption on the design.

**Solution.** Each response saves 24 after setup. Five responses break even and six give a strict saving. The same A is required throughout, with an embedding valid for this common range. The condition estimate then holds for all right sides simultaneously, even if their initial residual qualities differ.
-/

theorem rsAmortize (m : Nat) :
    120+15*m < 39*m ↔ 6 ≤ m := by
  omega

/-!
## A perfect embedding with an arbitrarily poor start

How poor can the reused starting point be? Take a single design column (1,0), response (0,1) and sketch row (1,t). The transformed design in the sketch is the scalar one, so both factors can be one. Every model vector keeps its norm, whatever the value of t. Yet the starting coefficient is t. On the original rows it incurs loss 1+t² against the attainable minimum one.

Now try two corrections with step one. A correction computed entirely in the sketch returns t, since the sampled residual already vanishes. A correction using the original residual returns zero. Both methods use exactly the same triangular factor. The difference is which residual the correction reads.

# 26. Refinement with the true residual

After changing coordinates we may repeatedly compute the residual on the original rows and solve a small correction problem. The correction has two distinct ingredients. Its gradient uses all rows. Its metric comes from the earlier sketch. A single fixed sketch suffices for the following deterministic convergence argument.

## A spectral interval

Retain the notation H = BᵀB and a,c from Chapter 25. Consider an update y′ = y + ωBᵀ(b−By) with positive scalar ω. If y⋆ minimizes the original problem, its normal residual Bᵀ(b−By⋆) vanishes. Subtracting this equation gives

y′−y⋆ = (I−ωH)(y−y⋆).

In an orthonormal eigenbasis each error coordinate is multiplied by 1−ωλ for its eigenvalue λ. The largest possible magnitude on the interval from a to c occurs at an endpoint. The same bound applies to the norm of the fitted error B(y−y⋆), since the squared norm weights each coordinate by λ before and after the update. Thus a contraction factor for these two norms is

ρ(ω) = max of |1−ωa| and |1−ωc|.

Choose ω = 2/(a+c). The first endpoint is then the negative of the second and the common magnitude is (c−a)/(c+a). Any smaller ω increases the first endpoint above this value. Any larger ω makes the second endpoint more negative. For our interval this optimal constant step is 1−ε² and the contraction factor is ε. The result is deterministic conditional on the embedding. Iterating does not compound a failure probability because no new sketch is drawn.

**Lemma 26.1 · Equioscillation.** For positive a ≤ c, after clearing the denominator a+c the two optimal endpoint multipliers are c−a and a−c. A trial step whose cleared endpoint magnitudes are both at most this radius must equal the balancing step.

**Proof.** With a common positive denominator D, write the step numerator as w and let h be the proposed upper bound for the two signed errors in these units. Multiply D−wa by c and wc−D by a. Their sum is D(c−a), forcing (a+c)h to be at least this amount. Equality forces both bounds tight by positivity. The check below verifies the lower bound algebra.
-/

theorem rsBalance (a c D w h : Int)
    (p : c*(D-w*a) ≤ c*h) (q : a*(w*c-D) ≤ a*h) :
    D*(c-a) ≤ (a+c)*h := by
  rw [Int.mul_sub] at p q
  rw [Int.mul_sub,Int.add_mul]
  rw [Int.mul_comm c D, show c*(w*a) = a*(w*c) by ac_rfl] at p
  rw [Int.mul_comm a D] at q
  omega

/-!

**Exercise 26.2 · The undamped correction.** With ω equal to one, derive the worst contraction factor as a function of ε. At which distortion does the bound cease to guarantee strict contraction? Construct a scalar example showing the boundary can occur.

**Solution.** The endpoint magnitudes are ε/(1+ε) and ε/(1−ε), with the latter larger. The second is below one exactly for ε less than one half. At one half take A equal to one and let S multiply by 1/√2. Then B is √2, H equals two and the error simply changes sign at every step.
-/

theorem rsUndamped (h d : Nat) (u : h < d) :
    (h < d-h ↔ 2*h < d) ∧ (1-2 : Int) = -1 := by
  omega

/-!
## Back in the original coordinates

Expressing the step in x coordinates gives x′ = x + ω times the inverse of R applied to the inverse transpose of R applied to Aᵀ(b−Ax). Thus the metric for the correction is the inverse sampled Gram matrix. Forming that Gram matrix explicitly and factoring it would lose the numerical advantages of triangular solves. This equivalence is an exact-arithmetic identity, useful for reasoning about the step.

Replacing the true residual by S(b−Ax) and using the corresponding sketched adjoint would instead correct toward the sampled minimizer. In transformed coordinates the sketched Gram matrix is exactly the identity. At ω equal to one a single such correction goes to QᵀSb and all further corrections vanish. This explains why repeated use of the cheap residual cannot by itself repair the tilt error.

## Contraction without diagonalization

There is a direct proof that the same rate controls both errors. It also explains why a change between two norms need not cost an extra condition number at every iteration.

Write w = 1−ε² and T = I−wH. The range bounds give

−ε‖z‖² ≤ ⟨z,Tz⟩ ≤ ε‖z‖².

Fix a coordinate error v and put u = Tv. Test the upper bound at u+tv and the lower bound at u−tv. Subtract. Symmetry of T makes the difference of the quadratic readings equal to 4t‖u‖², so

4t‖u‖² ≤ 2ε(‖u‖²+t²‖v‖²).

For positive ε take t = ε and cancel. For zero ε take t = 1. Either way we get ‖Tv‖² ≤ ε²‖v‖².

To pass to predictions, introduce P = 2H−I−wH². Expanding T² gives wP = ε²I−T². Thus P has nonnegative quadratic readings. The desired prediction inequality would follow if HP also had nonnegative readings. For this particular product a direct certificate is available.

2HP = P + wHPH + P².

Indeed, H commutes with P, and I+wH²+P equals 2H. Test the identity at v. The three contributions on the right are the reading of P at v, the reading of P at Hv multiplied by w, and the squared length of Pv. Each is nonnegative. Finally, w times the reading of HP at v is exactly ε²‖Bv‖²−‖BTv‖². This argument uses only finite inner products and the two range bounds.

**Proposition 26.3 · A geometric certificate.** Suppose the initial error is at most E, and every certified output error times m is bounded by the preceding error. After k steps the error times m raised to k is at most E.

**Proof.** Induct on k. Multiply the latest one-step inequality by the previous power of m. Associate the factors and invoke the induction hypothesis. The integer model applies to errors represented exactly on a common scale.
-/

theorem rsGeometric (x : Nat → Nat) (m E : Nat) (h : x 0 ≤ E)
    (d : ∀ k, m*x (k+1) ≤ x k) (k : Nat) : m^k*x k ≤ E := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (d k)) ih

/-!

**Exercise 26.4 · Norm versus objective.** With ε equal to one third and the optimal constant step, determine the first iteration at which the bound certifies a reduction by a million in the excess over the minimum squared loss. Does the same count suffice for a millionfold reduction of the fitted error norm?

**Solution.** The excess in squared loss contracts by one ninth per step. Six steps give a denominator 531441, too small, and seven suffice. The norm contracts by one third, so twelve steps fall short and thirteen suffice. The optimal residual itself is unchanged.
-/

theorem rsPrecision :
    9^6 < 1000000 ∧ 1000000 ≤ 9^7 ∧
    3^12 < 1000000 ∧ 1000000 ≤ 3^13 := by
  decide

/-!
# 27. What a small computed residual certifies

The preceding analysis used a fixed matrix R and exact applications of its inverse. A practical iteration uses rounded products, triangular solves and an update to a stored vector. Even if the distortion event occurs, the actual recurrence can depart from the spectral model. We separate a deterministic error budget from the harder task of proving such a budget for a given implementation.

## A perturbed recurrence

Let vₖ be the nonnegative norm of the error we care about. Suppose one complete iteration satisfies v at k+1 at most ρvₖ + ξₖ, where 0 ≤ ρ < 1 and ξₖ bounds the effect of all perturbations in the same norm. This follows from the triangle inequality if the exact step contracts and its implementation differs by a vector of norm at most ξₖ. Iteration gives a weighted sum of all past perturbations with weight ρ raised to the number of subsequent steps. A bound ξ on every perturbation gives

vₖ ≤ ρᵏ v₀ + (1−ρᵏ) ξ/(1−ρ).

In particular the interval from zero to F = ξ/(1−ρ) is invariant. Above F, the excess over F contracts by ρ. A bound of this type can explain a plateau. It does not establish that the plateau is necessary on the data at hand. Perturbations may cancel, or the asserted ξ may be too pessimistic.

**Proposition 27.1 · Contract the excess.** In integer units take a contraction factor one third and a noise budget two thirds of F. The excess of the new error over F, capped below by zero, times three is bounded by the previous capped excess.

**Proof.** If the new error is at most F there is nothing to prove. Otherwise subtract three times F from the recurrence. The right side becomes the old error minus F, necessarily positive. Natural subtraction implements the cap in both branches.
-/

theorem rsPlateau (v w F : Nat) (h : 3*w ≤ v+2*F) :
    3*(w-F) ≤ v-F := by
  omega

/-!
## Residual versus gradient

For the exact transformed problem define r(y)=b−By and g(y)=Bᵀr(y). The residual norm at the optimum can be large. Requiring it to approach zero is inappropriate when the system is inconsistent. The gradient residual g vanishes at the optimum. In the eigenbasis of H its squared norm weights the squared error coordinates by λ². The squared fitted error weights them by λ. Hence

‖g(y)‖²/c ≤ ‖B(y−y⋆)‖² ≤ ‖g(y)‖²/a.

This yields an absolute error certificate from a computed gradient provided we can also bound its evaluation error. If the measured value is ĝ and ‖ĝ−g‖ ≤ η, use (‖ĝ‖+η)²/a for the upper bound. A small measured value has little force when η is large. One can also use the lower estimate with the positive part of ‖ĝ‖−η.

**Exercise 27.2 · A safe stop.** Suppose a is at least one half. The computed gradient norm is three units and its evaluation error is at most one. Can one certify squared fitted error at most thirty? What if the error bound drops to one half?

**Solution.** The first upper bound is 2 times 4², equal to 32. This does not certify thirty. With the smaller error bound we obtain 2 times (7/2)², equal to 24.5. Only the second certificate meets the threshold. These comparisons are sufficient tests, so failure of a test does not imply failure of the fit.
-/

theorem rsStop :
    30 < 2*(3+1)^2 ∧ 2*7^2 ≤ 30*4 := by
  decide

/-!
## Can the first stopping test be improved?

The number 32 in Exercise 27.2 might look like an artifact of using several inequalities in succession. To see how much room the hypotheses leave, choose a matrix with a single column, both entries equal to one half, and a response with both entries zero. Its Gram matrix is the scalar one half. At a coefficient y the exact gradient residual is −y/2 and the squared prediction error is y²/2.

Suppose the reported gradient is three. The coefficient −8 has true gradient four. Its measurement error is one and its squared prediction error is 32. The coefficient −7 has true gradient 7/2. Its measurement error is one half and its squared prediction error is 49/2. In particular a reported three together with an error bar of one is compatible with either side of the threshold thirty. A rule that uses only the reported gradient, that error bar and the spectral bounds cannot safely accept both fits. Shrinking the error bar to one half rules out the first fit and leaves the second exactly at the new ceiling.

The value 32 is sharp under the gain hypothesis of the exercise alone. The construction of Chapter 25 with ε strictly below one imposes the stronger lower bound 1/(1+ε) on the squared gain. It excludes a gain of exactly one half. Does that restriction make a report of three safe?

Take a scalar design A = 5/7 and sketch S = 7/5. Then R = SA = 1 and the distortion of squared lengths is 24/25. The transformed Gram entry is 25/49, strictly above one half. Keep the response zero. At y = −196/25 the gradient is four and the squared prediction error is 784/25, above thirty. At y = −343/50 the gradient is 7/2 and the squared prediction error is 2401/100, below thirty. Both gradients can still be reported as three within an error of one.

The example also suggests a way to check the general bound without computing an eigenbasis. Let z be the optimal coefficient minus the current one. The normal equations give g = BᵀBz. Pairing this equation with z gives the squared prediction error. Pairing it with g gives the squared gradient norm. Apply Cauchy–Schwarz to the first pairing in coefficient space and to the second in observation space. The lower gain bound on B controls the first calculation, and the upper gain bound controls the second. When z or g vanishes, the corresponding pairing is zero and requires no division.

## Relative accuracy without the optimal value

Write J for the true squared residual at the current iterate and D for the excess over its minimum. If we have a reliable upper bound U on D and a lower bound L on J, then the minimum is at least L−U. Whenever L exceeds U, the ratio D divided by the minimum is at most U/(L−U). This comparison uses an independently controlled full residual. A sketched residual used to select the iterate may be biased downward and cannot simply be substituted for L.

**Lemma 27.3 · Relative stopping test.** If J equals the optimal value O plus D, and D is at most U while J is at least L, the cleared comparison 101U ≤ L guarantees 100D ≤ O.

**Proof.** Use 101D ≤ 101U ≤ L ≤ O+D and cancel one D. This remains sound even if O is zero, though the required test can then hold only with a zero excess.
-/

theorem rsRelativeStop (J O D U L : Nat)
    (h : J = O+D) (u : D ≤ U) (l : L ≤ J)
    (e : 101*U ≤ L) : 100*D ≤ O := by
  omega

/-!
## Where numerical analysis enters

In an actual solver, multiplying by the inverse of a triangular factor is implemented by a solve. A small backward error of that solve can correspond to a large perturbation in its answer when R is ill-conditioned. Moreover, repeatedly updating a residual by subtraction can let the stored residual drift away from the residual computed from the current x. Recomputing b−Ax and, where possible, evaluating sensitive quantities at higher precision are design choices to analyze. The work of Epperly, Meier and Nakatsukasa on stable randomized least squares gives specific algorithms and conditions for backward stability. The recurrence above alone proves no such implementation theorem.

**Exercise 27.4 · A residual that drifts.** Suppose exact scalar residual updates subtract a correction c, while stored updates subtract the same c and introduce an additive perturbation h. Show how the discrepancy evolves and decide whether a fixed positive h can accumulate even if the exact residual stays fixed.

**Solution.** Subtract the two recurrences. The correction disappears and the discrepancy increases by h. Taking c zero at each step gives a constant exact residual while the error of the stored one grows linearly. Recomputing resets this accumulation subject to the error of the new evaluation.
-/

theorem rsDrift (saved actual c h : Int) :
    (saved-c+h)-(actual-c) = saved-actual+h := by
  omega

/-!
# 28. Leverage at a chosen resolution

An ordinary leverage score gives a weak singular direction the same status as a strong one. That is appropriate when any nonzero fitted vector must survive with small relative error. In a regularized fit the cost of obtaining the vector also depends on the size of its coefficients. We now measure a row against that larger cost.

## A different denominator

Let λ be positive. Put H = AᵀA + λI and let aᵢ denote the transpose of row i of A. Define the ridge leverage score τᵢ as the maximum over nonzero x of

(aᵢᵀx)² / (‖Ax‖² + λ‖x‖²).

We allow A to have deficient rank. The denominator is always positive. By changing variables to z = H raised to the power one half applied to x, the denominator becomes the squared length of z and the numerator uses the transformed row H raised to the power minus one half applied to aᵢ. The same directional argument as in Chapter 16 gives

τᵢ = aᵢᵀ H⁻¹ aᵢ.

A maximizing direction is H⁻¹aᵢ for a nonzero row. For a zero row the score is zero. The ridge leverage never exceeds ordinary leverage, and it decreases with increasing λ. Both facts follow by comparing denominators direction by direction. Changing the scale of a column now matters because the penalty is expressed in coefficient coordinates.

**Lemma 28.1 · The direction of monotonicity.** A squared singular value t contributes t/(t+λ) to a quantity studied below. Increasing λ from a to b with 0 < a ≤ b decreases this fraction. Determine when equality can occur.

**Proof.** Multiply by the positive denominators and subtract. The difference of the cross products is t(b−a). Thus equality holds if and only if t is zero or the parameter did not change. The integer computation models rational inputs after a common scaling.
-/

theorem rsShrink (t a b : Nat) (h : a ≤ b) :
    t*(t+a) ≤ t*(t+b) ∧
    (t*(t+a) = t*(t+b) ↔ t = 0 ∨ a = b) := by
  constructor
  · exact Nat.mul_le_mul_left _ (by omega)
  · by_cases u : t = 0
    · simp [u]
    · have ht : 0 < t := by omega
      constructor
      · intro k
        have e := Nat.eq_of_mul_eq_mul_left ht k
        omega
      · intro k
        have e : a = b := by omega
        rw [e]

/-!
## Two ways to see the same score

Augment A with d additional rows forming √λ times the identity. The Gram matrix of the augmented design is H. In a full-column-rank design M, the projector M(MᵀM)⁻¹Mᵀ has as its diagonal the leverage scores. This follows either by thin QR or by checking symmetry, idempotence and the range directly. Thus the first n leverage scores of the augmented design are exactly the ridge scores. The remaining d rows account for the rest of the trace d. They represent a known penalty that can be retained deterministically.

Alternatively write a compact singular value decomposition with left vectors uⱼ and positive singular values σⱼ. By multiplying in the right singular basis the matrix AH⁻¹Aᵀ is a sum of projectors uⱼuⱼᵀ weighted by σⱼ²/(σⱼ²+λ). The scores are the diagonal entries. As λ decreases to zero, each weight tends to one. As λ increases without bound, λ times the score tends to the squared row norm, including any zero rows. The regularization parameter traces a continuous family of sensitivity measures.

**Exercise 28.2 · A direction made cheap to ignore.** Revisit Chapter 16 with one solitary observation, 100 ordinary observations, first-column entry 1/10 and all nonzero second-column entries one. Set λ equal to one. Compare the ridge score of the solitary row with that of a single ordinary row.

**Solution.** The squared singular values are 1/100 and 100. The solitary score is 1/101. Each ordinary row gets one hundredth of 100/101, also 1/101. At this resolution uniform sampling is exactly proportional to the statistical scores of the data rows. Ordinary leverage at λ equal to zero would put equal total mass on the two regions instead.
-/

theorem rsRidgePair :
    (100+1)*1 = 101 ∧ (100+1)*100 = 101*100 ∧
    1+100 = 101 := by
  decide

/-!
## Deleting data with a penalty

After dropping row i, the normalized augmented Gram matrix becomes I minus a rank one term with squared vector norm τᵢ. Since the remaining penalty is positive definite, τᵢ is strictly less than one. A quantitative bound uses the fact that the original denominator is at least the sum of the squared single-row reading and the penalty. By Cauchy–Schwarz,

τᵢ ≤ ‖aᵢ‖² / (‖aᵢ‖²+λ).

Equality is possible when the other rows vanish in the direction aᵢ. This is useful when a coarse upper bound is required before any factorization.

**Proposition 28.3 · A local ceiling.** Suppose the unregularized energy is at least the measured row energy h, and h ≤ tc with t an upper bound on squared row norm and c the squared coefficient norm. Show that the regularized fraction cannot exceed t/(t+λ).

**Proof.** Clear the denominators. The target difference is the sum of t times the unmeasured data energy and λ times the slack in h ≤ tc. Both contributions are nonnegative.
-/

theorem rsCeiling (h D c t l : Nat) (a : h ≤ D) (b : h ≤ t*c) :
    h*(t+l) ≤ t*(D+l*c) := by
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm h t]
  have z := Nat.mul_le_mul_right l b
  rw [show t*c*l = t*(l*c) by ac_rfl] at z
  exact Nat.add_le_add (Nat.mul_le_mul_left t a) z

/-!

**Exercise 28.4 · A row of many copies.** For m identical scalar rows of value one and penalty λ, find the total ridge leverage of the data and the leverage of the single added penalty row.

**Solution.** Each data score is 1/(m+λ). The augmented column has squared norm m+λ, so the penalty row gets λ/(m+λ). Together the masses sum to one. For a rational λ = p/q the numerators after clearing are mq and p.
-/

theorem rsPenalty (m p q : Nat) :
    m*q+p = p+q*m := by
  ac_rfl

/-!
# 29. An effective dimension for sampling

Add the data scores from Chapter 28. Their sum is the trace of AH⁻¹Aᵀ, or equivalently

D = Σ σⱼ²/(σⱼ²+λ).

We call D the effective dimension at λ. It is at most the rank and at most the squared Frobenius norm of A divided by λ. A hundred singular values with square λ together contribute fifty. Replacing every contribution by the indicator of being above λ can therefore give a misleading count.

## A head and a tail

Choose a target k smaller than the rank and let T be the sum of squared singular values after the first k. Each head term is at most one and each tail term is at most σⱼ²/λ. Hence D ≤ k+T/λ. Choosing λ = T/k for positive k gives D ≤ 2k. This scale is central in the ridge sampling work of Cohen, Musco and Musco. When T vanishes, this particular formula for a positive penalty no longer applies. The matrix then has rank at most k and the ordinary scores already sum to at most k.

**Lemma 29.1 · A coarse tail estimate.** Suppose the scale λ is represented indirectly by a positive estimate E of T and λ=E/k. If E is at least half the true T then the bound becomes D ≤ 3k.

**Proof.** Clear the denominator E in k+kT/E. The inequality T ≤ 2E exactly pays for the extra 2k. The check works with integer estimates in common units.
-/

theorem rsTailScale (E T k : Nat) (h : T ≤ 2*E) :
    k*E+k*T ≤ 3*k*E := by
  have a := Nat.mul_le_mul_left k h
  rw [show k*(2*E) = 2*(k*E) by ac_rfl] at a
  rw [Nat.mul_assoc 3 k E]
  omega

/-!
## Keep the penalty deterministic

Suppose D is positive and draw data rows independently with probabilities τᵢ/D. Write vᵢ = H raised to minus one half applied to aᵢ. The single-draw matrix Z = vᵢvᵢᵀ/pᵢ has operator norm D. Its expectation is the normalized data Gram matrix K. The deterministic penalty term L = λH⁻¹ satisfies K+L=I. The normalized sampled regularized Gram matrix is the average of the Z draws plus L.

We can directly invoke Chapter 20 by using independent summands (Z+L)/s. They are positive semidefinite, sum to the identity in expectation, and each has largest eigenvalue at most (D+1)/s because L lies between zero and I. Thus s ≥ 3(D+1) log(2d/δ) / ε² suffices for squared distortion ε with failure at most δ. With D zero there are no nonzero rows and the penalty alone is exact. This argument retains the ambient dimension in the logarithm and pays an extra one in the summand bound. It makes no claim of sharpness in a regime of tiny D.

Conjugating the resulting inequalities by H raised to one half gives a simultaneous comparison for all x of the sampled expression ‖SAx‖² + λ‖x‖² with the original one. Subtracting the common penalty gives an error bound ε times the original regularized expression for the unregularized data term. This is a relative guarantee with an additive allowance, which can dominate the original data energy along small singular directions.

**Proposition 29.2 · A penalty does not cancel from a relative error.** If the sampled regularized energy lies within one quarter of the original regularized energy then the absolute data error times four is at most the sum of the data energy and the penalty.

**Proof.** Clear denominators in the regularized lower and upper inequalities. Removing four copies of the penalty on both sides leaves one copy in the error budget. Both signs of the data discrepancy must be included.
-/

theorem rsPenaltyError (f g p : Int)
    (l : 3*(f+p) ≤ 4*(g+p)) (u : 4*(g+p) ≤ 5*(f+p)) :
    4*(f-g) ≤ f+p ∧ 4*(g-f) ≤ f+p := by
  omega

/-!

**Exercise 29.3 · A hidden large error.** Give a nonnegative scalar example where a sampled energy vanishes and the regularized comparison with distortion one quarter still holds. Find the smallest penalty relative to the nonzero original energy permitting this.

**Solution.** With the sampled data energy zero, a quarter distortion in the lower inequality requires 3f ≤ p. The upper inequality is immediate. For f equal to one choose p equal to three. The entire data contribution has been lost although the augmented comparison succeeds.
-/

theorem rsHidden (f p : Nat) :
    (3*(f+p) ≤ 4*p ∧ 4*p ≤ 5*(f+p)) ↔ 3*f ≤ p := by
  omega

/-!
## If the parameter is chosen later

For a fixed sample and fixed distortion, the data discrepancy for each x is independent of λ. If the regularized guarantee holds at λ₀, it holds simultaneously at every λ at least λ₀ by enlarging the allowance. This observation can justify a search over larger penalties without new sketches. It concerns the quadratic data term only. Solving a full regression with response still requires controlling the associated linear term.

**Exercise 29.4 · A one-sided regularization path.** A certificate controls both signs of the data discrepancy at penalty p. Transfer the guarantee to a larger penalty q with the same tolerance. Why can the direction not be reversed?

**Solution.** Both right sides increase with the penalty. For the reverse take the zero sampled energy from Exercise 29.3, with true energy one. The certificate at penalty three fails at penalty two. Drawing a sample at a large penalty and later reducing the penalty can expose previously hidden directions.
-/

theorem rsPath (f g p q : Int) (a : p ≤ q)
    (h : 4*(g-f) ≤ f+p) (e : 4*(f-g) ≤ f+p) :
    4*(g-f) ≤ f+q ∧ 4*(f-g) ≤ f+q := by
  omega

/-!
# 30. From one direction to a projection cost

A rank k approximation asks for a whole subspace. Use orthogonal projectors P of rank k in the d-dimensional input space of A. For each candidate define C(P) = ‖A(I−P)‖² in the Frobenius norm. Choosing the first k right singular vectors minimizes this cost, with minimum T equal to the sum of squared tail singular values. The sample SA has the same number of columns, so we can evaluate a candidate on the sampled rows and then use the selected right subspace on all rows.

## The best possible benchmark

Put H=AᵀA and let vⱼ be an orthonormal eigenbasis with eigenvalues tⱼ in decreasing order. The captured energy tr(PH) equals the sum of tⱼ times wⱼ = ‖Pvⱼ‖². The weights lie between zero and one and sum to k. Moving any available weight from a smaller eigenvalue to a larger one never decreases this sum. Thus it is at most the sum of the top k eigenvalues, with equality for their span. Finally, C(P) = tr H − tr(PH) by idempotence and cyclicity of the trace. This gives the claimed benchmark, including equality for any admissible choice in a tied eigenspace.

**Lemma 30.1 · Exchanging captured mass.** Two weights x and y are attached to values a ≥ b. Moving h from y to x increases the captured sum by h(a−b). For h nonnegative this is nonnegative.

**Proof.** Distribute both products. The old terms cancel and leave the signed difference. The identity holds on any integer grid. In the geometric application h is chosen to keep both weights in the unit interval.
-/

theorem rsExchange (a b x y h : Int) (p : b ≤ a) (q : 0 ≤ h) :
    a*x+b*y ≤ a*(x+h)+b*(y-h) := by
  have e := Int.mul_le_mul_of_nonneg_right p q
  rw [Int.mul_add,Int.mul_sub]
  omega

/-!
## What follows from a regularized Gram comparison?

Write the data discrepancy matrix as M = AᵀSᵀSA − H. Chapter 29 implies that for every unit vector v the absolute value of vᵀMv is at most ε times vᵀHv + ελ. Summing over an orthonormal basis of the complement of P gives the cost error bound

ε C(P) + ελ(d−k).

At λ = T/k the additional term can be much larger than εT. Summing instead on the k-dimensional range of P gives ε tr(PH) + ελk for the captured discrepancy. This can be far too large when captured energy dominates the residual. Both are valid inequalities. Neither automatically proves a uniform small relative error for all projection costs.

**Exercise 30.2 · Two poor estimates on one instance.** Let k equal one, d equal 101, the top squared singular value equal 10000 and the remaining hundred values each equal one. At λ = T/k and the optimal P, compare the two bounds after removing the common factor ε.

**Solution.** The residual is 100 and λ is 100. Summing on the complement gives 100 + 100 times 100, while summing on the range gives 10000 + 100. Both are 101 times the optimum. These are costs of two proof strategies, not lower bounds on actual sample error.
-/

theorem rsTwoCosts :
    100 + 100*(101-1) = 101*100 ∧
    10000+100*1 = 101*100 := by
  decide

/-!
## Two large bounds and zero actual error

Realize Exercise 30.2 with a diagonal data matrix whose entries are 100 followed by a hundred ones. More generally, take a positive integer m and use m as the first entry, followed by m ones. The resulting matrix has m+1 columns. Its top squared singular value is m² and the remaining m values are one. Selecting the first axis attains the largest possible captured energy, so the optimal cost is m. When m equals one there is a tie and this choice still works.

Take the penalty equal to m. A sum over the complement includes the true cost m plus one penalty for each of m directions. A sum over the chosen range includes the captured energy m² plus a single penalty. Both estimates therefore give m²+m after removing the common factor ε. Dividing by the optimal cost gives m+1. By increasing the number of unit entries together with the large entry we can make both ratios arbitrarily large on the same instance.

How large is the actual error? Take the sketch to be the identity. Every direction passes the regularized comparison for any positive tolerance. The two estimates are still m²+m in units of that tolerance. The actual error is zero for every projector. The complement bounds the raw residual discrepancy. The range bounds the captured discrepancy, which up to sign is the residual discrepancy after subtracting the total energy difference. Neither estimate gives a small relative certificate here.

The obstruction has two sources. The complement counts too many copies of the penalty. The range includes a large captured energy even though we care about the discarded energy. A useful alternative is to isolate a contribution to the error that is identical for every candidate. The next comparison explains why such a piece can be removed even when its value is unknown to the search algorithm.

## A common offset is harmless for selection

One useful target, studied by Cohen, Elder, Musco, Musco and Persu, allows a correction c independent of P. Suppose for every admissible P the sampled cost Ĉ(P) plus c lies between (1−ε)C(P) and (1+ε)C(P). Let P̂ minimize the sampled cost and P⋆ minimize the original. Then

(1−ε)C(P̂) ≤ Ĉ(P̂)+c ≤ Ĉ(P⋆)+c ≤ (1+ε)T.

The constant disappears from the comparison of candidates. Exact minimization needs no knowledge of c. In particular if the cost error has a large piece equal to tr M for every P, the identity Ĉ(P)−C(P) = tr M − tr(PM) suggests how a correction might help. Setting c equal to minus tr M leaves the captured discrepancy, which still needs a sufficiently sharp estimate. The example above explains why one commonly separates the leading singular subspace, the tail trace and the cross terms before bounding them. The projection-cost theorems in the cited work and the ridge sampling work of Cohen and the Muscos provide stronger conclusions under their own sampling conditions.

## A sufficient decomposition for a uniform cost bound

Take k positive. To see how the three pieces can cooperate, write A = F + E for its top k singular terms and its tail, so FᵀE vanishes. For a candidate P let J=I−P. Assume the embedding controls ‖SFJ‖² to absolute error at most α‖FJ‖² for all J, with all matrix norms here Frobenius unless indicated otherwise. Assume also that the symmetric tail discrepancy N = EᵀSᵀSE−EᵀE has operator norm at most αT/k. Then its contribution to the discrepancy at J is tr N − tr(PN). Choosing c equal to minus tr N leaves magnitude at most αT, since P has rank k.

For the mixed piece write F = UV, where U is an orthonormal basis of the leading left subspace, UᵀE = 0 and V = UᵀF. Require ‖UᵀSᵀSE‖ ≤ α√T. The absolute mixed inner product of SFJ and SEJ equals the absolute inner product of VJ with UᵀSᵀSEJ. Its double is bounded by 2α‖FJ‖√T, at most α(‖FJ‖²+T) by the elementary square inequality. On the original data the mixed inner product vanishes. Projection on the right cannot increase a Frobenius norm, which justifies dropping J from the second factor of this bound.

Combine the three estimates. The corrected error is at most 2α(‖FJ‖²+T), hence at most 4α C(P), since the original leading and tail pieces are orthogonal and C(P) ≥ T. This proves a uniform cost estimate whenever these three sufficient hypotheses hold. No union bound over candidate projectors has been taken. Each hypothesis is a single statement about the sketch, leaving the separate probabilistic task of establishing them for the sampling design.

**Proposition 30.3 · Allowance for an inexact search.** Suppose a candidate has sampled cost at most the sampled cost of P⋆ plus η. With α = 1/40 and hence ε = 1/10, the above assumptions give nine times its true cost at most eleven times T plus ten times η.

**Proof.** Multiply the comparison of sampled costs by ten, add ten times the same offset and insert the two outer guarantees. The offset need not be positive. A candidate-dependent correction could invalidate the middle inequality.
-/

theorem rsOffset (f g t u c e : Int)
    (a : 9*f ≤ 10*(g+c)) (b : g ≤ u+e)
    (d : 10*(u+c) ≤ 11*t) :
    9*f ≤ 11*t+10*e := by
  omega

/-!

**Exercise 30.4 · A selection trap.** Two candidates have true costs 1 and 100. Their sampled costs are 2 and 1 respectively. Find separate corrections making both corrected costs exact. Show that no single correction even gives ten percent accuracy for both.

**Solution.** The separate corrections are −1 and 99. With one correction c the second lower inequality would force 10(1+c) ≥ 900 while the first upper inequality requires 10(2+c) ≤ 11. They are incompatible. The uncorrected minimizer selects the bad subspace. The contradiction below uses a variable representing ten times the offset.
-/

theorem rsSelectionTrap (z : Int) :
    2+(-1 : Int) = 1 ∧ 1+(99 : Int) = 100 ∧
    ¬ (900 ≤ 10+z ∧ 20+z ≤ 11) := by
  omega

/-!
The right projector above was selected from sampled rows. A different approach constructs a small left subspace directly from a few matrix products and solves a deterministic problem within it. The next question is how to measure what a product with a random test matrix has missed. The distinction between capturing large directions and keeping a small residual will return there.
-/

/-!
# 31. Finding the range before finding the factors

A data center allows two scans through an n by d real matrix A. In the first scan we may multiply A by a narrow block of test vectors. What should we request in the second scan? Asking for more independent images would give a larger basis. Asking for the coordinates of every column in the current basis may already give the desired factorization.

**Figure 31 · Compress the action.** The range basis retains a low-dimensional image. The compressed operator maps a test vector to its coordinates in that basis.

## The output determines the orientation

If a downstream task needs only a basis for the left range, the first pass can be enough. If the task is to recover a map from new d-vectors to n-vectors, a basis alone gives no recipe for its coordinates. Two matrices with the same left range can even annihilate different inputs. For example the two rows (1,0) and (0,1) both have the entire real line as range. Their kernels are perpendicular lines. Applying a rank one surrogate to a query requires knowing which row the surrogate used.

For a matrix with many more rows than columns, a basis for the right range may be much cheaper to hold locally. The calculations below apply after transposition by exchanging the dimensions and the two product interfaces. In a stream of complete sensor rows this change also determines which side can be compressed independently before communication.

## A basis from a sample

Fix a target rank k and an extra width p. Set ℓ = k+p and take a d by ℓ matrix Ω. Form Y = AΩ and find a matrix Q whose columns form an orthonormal basis of the range of Y. In exact arithmetic retain only independent directions. Write r for the resulting width and P = QQᵀ. The second scan forms B = QᵀA, an r by d matrix. Then QB = PA. A singular value decomposition of B lifts to one of PA by multiplying the left singular vectors by Q. Indeed Q preserves their mutual inner products. We can defer the question of truncation to rank k until after this small factorization.

For every coefficient matrix C with r rows the error decomposes into (I−P)A and Q(B−C). Their columns are mutually orthogonal across the two terms. Consequently the squared Frobenius errors add. For the spectral norm apply the same identity on each unit vector before taking the supremum. This proves that B minimizes either error for this basis. It also proves uniqueness for the Frobenius norm. The spectral norm may admit a different minimizer because a smaller singular direction has room to move.

In the next calculation a list stores squared residual energies in orthogonal blocks. It makes the uniqueness argument valid for any number of blocks.
-/

def rfEnergy : List Nat → Nat
  | [] => 0
  | x :: xs => x + rfEnergy xs

/-!

**Lemma 31.1 · No hidden coefficient error.** If the sum of the projection error and a list of nonnegative coefficient errors equals the projection error, every listed coefficient error is zero.

**Proof.** Cancel the common summand. The first element of a nonempty list and the sum over the tail are both nonnegative. If their sum vanishes, each is zero. Repeat on the tail.
-/

theorem rfNoSlack (xs : List Nat) (e : Nat)
    (h : e + rfEnergy xs = e) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [rfEnergy] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · exact ih (by omega) x hm

/-!

**Exercise 31.2 · A second spectral minimizer.** Let A be diagonal with entries three and two. Restrict the approximation to have columns in the first coordinate line. Exhibit two distinct diagonal minimizers for the spectral norm and compare their squared Frobenius errors.

**Solution.** The second column forces error at least two. Diagonals (3,0) and (2,0) have residual diagonals (0,2) and (1,2). Both attain two, while the sums of squares are four and five. Only the first is the orthogonal projection.
-/

theorem rfNonunique :
    max 0 2 = max 1 2 ∧ 0^2+2^2 < 1^2+2^2 := by
  decide

/-!
## How far can the first entry move?

Keep the approximation in the first coordinate line, but let its first row be any pair (a,b). Its second row must be zero. Change the diagonal of A to (s,t), with t nonnegative. The second input axis gives the residual vector (−b,t), of squared length b²+t². Thus every choice of row pays at least t in spectral norm. The row (s,0) reaches that lower bound.

Suppose a colleague reports the same optimal norm for another row. What can we infer about the entries without seeing the row? Testing the second input axis again forces b = 0. The first axis then gives (s−a)² ≤ t², so a lies between s−t and s+t. These two tests suffice here. After we set b to zero the squared residual on an arbitrary input (u,v) becomes

(s−a)²u² + t²v² ≤ t²(u²+v²).

For the original diagonal (3,2) the entire closed interval from one to five is available for a. At each endpoint the residual stretches every unit input to length two. At the midpoint it annihilates the first axis. A diagnostic that checks only the worst error assigns the same score to these very different actions.

The squared Frobenius error records the discrepancy. It equals (s−a)²+b²+t² and has a unique minimizer at (s,0). In the limiting case t = 0 the interval shrinks to one point, and either criterion determines the row exactly.

## Count passes separately

Dense multiplication costs about 2ndℓ scalar operations for the first scan and 2ndr for the second, before counting orthogonalization. For a sparse matrix count nonzeros in place of nd in the products. A scan with many right hand sides can reuse the input. A matrix-vector interface that accepts only one vector at a time may require ℓ+r separate calls. In a row stream one may accumulate the second product by summing outer products of a row of Q and the corresponding row of A. The rows of Q must still be available in the matching order.

Storing Q and B takes r(n+d) real numbers. This figure omits temporary workspaces. In particular storing the original test matrix and Y simultaneously can cost another ℓ(n+d). Randomness does not guarantee a storage saving at every aspect ratio.

**Proposition 31.3 · The storage threshold.** Suppose n = r+a and d = r+b. The two factors take strictly less space than the original exactly when ab exceeds r squared.

**Proof.** Expand the original storage as r²+ra+rb+ab. The factors together occupy 2r²+ra+rb. Cancel the common terms.
-/

theorem rfStorage (r a b : Nat) :
    r*((r+a)+(r+b)) < (r+a)*(r+b) ↔ r*r < a*b := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm a r]
  omega

/-!

**Exercise 31.4 · The last useful width.** For a matrix with 120 rows and 80 columns determine the largest integer width giving a strict saving in this storage model. What if the target is forty and the extra width is eight?

**Solution.** The full array has 9600 entries. Each unit of width costs 200, so width 48 breaks even and 47 is the last saving. With eight extra columns full sample rank leaves no saving until truncation, though the eventual rank forty factors are smaller.
-/

theorem rfLastWidth (r : Nat) :
    (r*(120+80) < 120*80 ↔ r ≤ 47) ∧
    (40+8)*(120+80) = 120*80 := by
  omega

/-!
# 32. A graph inside the sampled space

The random matrix has so far done no mathematical work. We first obtain a deterministic statement for any test block. Its crucial feature is the separation between the small singular values of A and the conditioning of the test restricted to the leading right singular directions.

## Cancel the leading coordinates

Use a compact singular value decomposition of rank ρ, with 0 < k < ρ. Split the left and right bases into U₁,U₂ and V₁,V₂ at k. Write Σ₁ and Σ₂ for the corresponding positive diagonal blocks. In these coordinates Ω gives two blocks W = V₁ᵀΩ and Z = V₂ᵀΩ. Suppose W has full row rank and choose any right inverse H, so WH = I. Then

YH = U₁Σ₁ + U₂Σ₂ZH.

For a vector x write a = V₁ᵀx and b = V₂ᵀx. Approximate Ax by YHa. Its leading coordinates agree exactly. The remaining error is U₂Σ₂(b−ZHa). The orthogonal projection of Ax onto the range of Y does at least as well. As an operator the displayed trial residual has coordinate blocks −Σ₂ZH and Σ₂ on mutually orthogonal parts of its domain. Leftover null coordinates give zero.

Equivalently the range contains the graph of the map F = Σ₂ZHΣ₁⁻¹ from the leading coordinates into the tail. For an error bound the graph construction can avoid dividing by any small leading singular value, since FΣ₁ = Σ₂ZH.
-/

def rfTrial (s t h z a b : Int) :=
  (s*a-s*(h*a),t*b-t*(z*a))

/-!

**Lemma 32.1 · Cancellation before norm bounds.** In one leading coordinate and one tail coordinate, a trial map whose leading action is the identity leaves only the weighted tail discrepancy.

**Proof.** Put h equal to one in the leading block. The two leading outputs coincide. In the second coordinate factor out t. The quantity z already includes the action of the right inverse.
-/

theorem rfTrialResidual (s t h z a b : Int) (e : h = 1) :
    rfTrial s t h z a b = (0,t*(b-z*a)) := by
  simp [rfTrial,e,Int.mul_sub]

/-!
## Two norms, one construction

Write E = (I−P)A and D = Σ₂ZH. For the Frobenius norm, sum the pointwise projection inequality on an orthonormal basis adapted to V₁,V₂. This gives

‖E‖² in Frobenius norm ≤ ‖Σ₂‖² in Frobenius norm + ‖D‖² in Frobenius norm.

For the spectral norm the squared norm of the trial residual is the largest eigenvalue of Σ₂²+DDᵀ, using the product with its transpose. The Rayleigh quotient bounds this by σₖ₊₁²+‖D‖² in spectral norm. These are the deterministic range bounds used by Halko, Martinsson and Tropp. They require no assumptions on the singular gaps. If ρ ≤ k, request full row rank on all ρ active coordinates and the same cancellation recovers A exactly.

**Proposition 32.2 · A cheap relative guarantee.** Given a squared optimal tail T and a certified leakage bound D, suppose the error e satisfies e ≤ T+D and vD ≤ uT with v positive. Then ve ≤ (v+u)T.

**Proof.** Multiply the first comparison by v and use the second on its added term. In applications to the Frobenius norm this proves relative squared error at most 1+u/v. To infer a bound on the norm take the square root.
-/

theorem rfTransfer (e t d u v : Nat) (h : e ≤ t+d)
    (b : v*d ≤ u*t) : v*e ≤ (v+u)*t := by
  have q := Nat.mul_le_mul_left v h
  rw [Nat.mul_add] at q
  rw [Nat.add_mul]
  omega

/-!

**Exercise 32.3 · A tilted line.** Let A have diagonal (4,1) and Ω be the column (1,2). Compute the deterministic squared bound and the actual squared Frobenius projection error. Use only integers after clearing the common denominator.

**Solution.** Here H equals one, so the bound is 1+4 = 5. The image vector is (4,2). A perpendicular vector is (−2,4) of squared length twenty. Its row product with A is (−8,4), of squared length eighty. The residual energy is therefore four. The trial choice is feasible but its error exceeds that of the orthogonal projection.
-/

theorem rfTilted :
    let a := 2^2+4^2
    8^2+4^2 = 4*a ∧ 4*a < (1+2^2)*a := by
  decide

/-!

**Exercise 32.4 · A missing leading coordinate.** For diagonal entries s and t with s larger, take Ω equal to the second coordinate vector. Show that the squared error to squared optimal tail ratio can exceed any fixed positive integer B even when the sampled column is perfectly conditioned on its own span.

**Solution.** The projection leaves the first component unchanged in the residual. Choose t equal to one and s equal to B+1. Its square exceeds B. The restriction W vanishes, so the right inverse assumption fails even though the sampled vector has unit length.
-/

theorem rfMissLeading (B : Nat) : B < (B+1)^2 := by
  rw [Nat.pow_two,Nat.mul_add,Nat.mul_one]
  omega

/-!
# 33. What the extra Gaussian columns buy

Take Ω with independent standard normal entries and keep the notation of Chapter 32. Orthogonal rotation of each column preserves its density, which depends only on the squared length. Completing the right singular vectors to an orthonormal basis therefore shows W and Z are independent standard Gaussian blocks. Each new row of W avoids the span of the preceding rows almost surely when ℓ ≥ k. From now on H denotes Wᵀ(WWᵀ)⁻¹, the right inverse of minimum Frobenius norm.

## Average the leakage in the right order

Condition on W. For a row z of Z the expected squared length of zH is the sum of squares of H. Indeed expanding each squared coordinate leaves only equal indices, since independent centered entries have product mean zero and each variance is one. Multiply by the squared singular value for that row and sum. The conditional expected squared Frobenius norm of D equals the squared Frobenius tail T times ‖H‖² in Frobenius norm.

To average this second factor consider its j-th column. It has inner product one with row j of W and zero with the other rows. Project row j onto the orthogonal complement of the others and call its residual w. Then the minimum length feasible column is w divided by its squared length. Cauchy–Schwarz proves minimality and equality characterizes it. The proposed H has its columns in the row span of W and hence is this minimum choice, since any two feasible columns differ by a vector orthogonal to that span.

Conditionally on the other rows, w has p+1 independent standard normal coordinates in the complement. Its squared length has the chi-squared law with p+1 degrees of freedom. For ν degrees the density is proportional to x raised to ν/2−1 times exp(−x/2) on the positive line. Integrating the derivative of x raised to ν/2−1 times exp(−x/2) gives the reciprocal moment 1/(ν−2) when ν exceeds two. For smaller ν the integral diverges at zero. Thus for p ≥ 2 the expected squared length of each column of H is 1/(p−1).
-/

def rfComplementDim (k p : Nat) := (k+p) - (k-1)

/-!

**Lemma 33.1 · The dimension that controls the pole.** After removing the span of the other k−1 independent rows from k+p coordinates, the remaining dimension exceeds two exactly when p exceeds one.

**Proof.** Subtract k−1 from k+p, retaining the unit belonging to the distinguished row. The result is p+1. This is why a rank argument at p zero cannot replace the moment calculation.
-/

theorem rfReciprocal (k p : Nat) (h : 0 < k) :
    rfComplementDim k p = p+1 ∧
    (2 < rfComplementDim k p ↔ 1 < p) := by
  unfold rfComplementDim
  omega

/-!
## A bound for the whole range

Sum over columns. The expected squared Frobenius residual of the range projection is at most

(1 + k/(p−1)) T.

Although W has full row rank almost surely even at p zero, its smallest singular value can then be so small that the trial residual has infinite expectation in squared norm. The actual orthogonal residual is always bounded in squared norm by the energy of A. An infinite bound for the trial choice says little about that residual. Also the displayed estimate concerns a space of dimension up to k+p, while T is the optimal rank k error. A rank k output needs an extraction argument.

**Proposition 33.2 · Budget conversion.** For integer k, p with p at least two, a sufficient condition for a squared error factor at most 1+1/m, where m is positive, is p ≥ mk+1. It is necessary for this particular bound.

**Proof.** Clear the positive denominator m(p−1). The comparison becomes m times the sum of p−1 and k at most (m+1)(p−1). Cancel the common product.
-/

theorem rfWidth (m k p : Nat) (hp : 2 ≤ p) :
    m*((p-1)+k) ≤ (m+1)*(p-1) ↔ m*k+1 ≤ p := by
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

/-!

**Exercise 33.3 · Expected norm or squared norm?** With k = 12 and p = 10, certify an expected Frobenius norm at most eight fifths of the optimal tail norm. Can the same numerical factor be certified for its square by this estimate?

**Solution.** The factor in squared norm is 21/9. Cauchy–Schwarz bounds the expected norm by the square root of that factor times the tail norm. Compare 21/9 with 64/25 and with 8/5 by cross multiplication. Only the former is an upper bound.
-/

theorem rfTwoScales :
    21*5^2 ≤ 8^2*9 ∧ 21*5 > 8*9 := by
  decide

/-!

**Exercise 33.4 · Cost of a conditioning failure.** Suppose a researcher discards all trials with residual energy above five times the certified expected upper bound. How small is the chance that four independent trials all fail this test when the bound is positive?

**Solution.** Markov's inequality makes each probability at most one fifth. Independence of the test blocks and a fixed input allows multiplication. Thus the chance is at most one in 625. An estimated residual would require its own error analysis.
-/

theorem rfRepeated (x y : Nat) (h : 5*x ≤ y) :
    625*x^4 ≤ y^4 := by
  calc
    _ = (5*x)^4 := by rw [Nat.mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left h 4

/-!
# 34. Spectral error and the shape of a tail

How can singular values far below the desired cutoff affect a spectral norm guarantee? The trial range used a random input with a component in every right singular direction. The many small outputs generated by those components can combine into a single large tilt of the sampled subspace.

## Two simple estimates

Write σ for σₖ₊₁ and assume σ is positive. Set s = T/σ², where T is the sum of the squared singular values after k. This is the stable rank of the tail. It lies between one and ρ−k because the largest summand is σ². The spectral estimate in Chapter 32 and the inequality between spectral and Frobenius norms give an expected squared spectral error at most

σ² + kT/(p−1) = σ²(1 + ks/(p−1)).

This argument uses the Frobenius estimate on D alone. Applying the Frobenius bound to the entire residual would produce T in the leading term, losing the difference T−σ². For a flat tail of length m we have s = m. If successive tail singular values are at most half their predecessors, the geometric series gives s at most four thirds independently of the length.
-/

def rfFlat (m a : Nat) := m*(a*a)

/-!

**Proposition 34.1 · What was saved.** For tail energy T at least a² and extra width p at least two, the numerator saved by bounding only the leakage with its Frobenius norm is (p−1)(T−a²). This is a valid improvement even when the leakage estimate itself is loose.

**Proof.** Multiply both estimates by p−1. Only the first term changes. Decompose T as a² plus T−a² and use distributivity. The integer model takes a as the next singular value.
-/

theorem rfSaved (p k t a : Nat) (h : a*a ≤ t) :
    (p-1)*t+k*t = (p-1)*(a*a)+k*t+(p-1)*(t-a*a) := by
  have e := congrArg (fun z => (p-1)*z) (Nat.add_sub_of_le h)
  simp only [Nat.mul_add] at e
  omega

/-!
## A family where accumulation is real

Take k = 1, a leading entry L larger than one and m unit entries on the diagonal. Use one test column sampled with independent signs. Orthogonal changes of coordinate signs preserve both residual norms, so we may take the column of ones for the calculation. Its image is (L,1,…,1). In the two-dimensional plane spanned by the leading direction and the normalized all-ones tail direction the image has coordinates (L,√m). A unit perpendicular has coordinates (−√m,L) divided by √(L²+m).

On this plane the projected residual has just one nonzero singular value. Its square is the squared length of the row obtained by multiplying that perpendicular by the diagonal (L,1). This gives

L²(m+1)/(L²+m).

The remaining tail directions perpendicular to the all-ones vector retain singular value one. The displayed number exceeds one when m is positive and L exceeds one. As L grows with m fixed it approaches m+1. Thus even an arbitrarily wide leading gap need not rescue a single unfiltered sample. This exact example uses sign tests, so it is separate from the Gaussian moment statement. Its purpose is to isolate a geometric effect.

## Which input suffers the greatest loss?

A sketch reveals its column to the analyst. A spectral error bound must then hold for every input, including one built from those very signs. We can find the worst input without constructing the perpendicular basis.

Write the sampled column after applying the diagonal matrix as (Ls, z), where s is the first sign and z collects the m tail signs. Take an arbitrary input (sa, x). Multiplication by s preserves length and is its own inverse, so this covers the entire input space. Write y for the inner product of z and x, q for the squared length of x and d = L² + m. The loss from fitting coefficient b is

L²(a − b)² + ‖x − bz‖².

Expanding gives a quadratic with leading coefficient d and linear coefficient −2(L²a + y). If b₀ = (L²a + y)/d, the loss at b exceeds its minimum R by d(b − b₀)². The number R is the squared length after orthogonal projection onto the complement of the sampled line.

Subtract dR from the candidate upper bound after clearing its denominator. Completing a second square gives

L²(m + 1)(a² + q) − dR = L²(a + y)² + (L² − 1)(mq − y²).

Cauchy–Schwarz makes the last term nonnegative because z has squared length m. The first square tells us how to choose the leading coordinate. Take x = z, so that q = y = m and the Cauchy–Schwarz gap vanishes. Take a = −m to kill the other square. This input is nonzero for m positive and attains the bound.

For comparison take a = 0 and any tail vector perpendicular to z. Its fitted coefficient is zero and all its energy survives. The additional amplification above one comes from the combination of the leading coordinate with a tail pointing along the realized signs. Averaging the error of a fixed input over signs could miss that combination.
-/

def rfTiltNum (l m : Nat) := l*l*(m+1)
def rfTiltDen (l m : Nat) := l*l+m

/-!

**Lemma 34.2 · Distance from the limiting ratio.** In the sign example the difference between m+1 and the squared residual is m(m+1) divided by L²+m.

**Proof.** Clear the denominator and distribute. The entire L² term is common to the proposed limit and the numerator of the exact ratio.
-/

theorem rfTiltLimit (l m : Nat) :
    rfTiltDen l m * (m+1) = rfTiltNum l m + m*(m+1) := by
  exact Nat.add_mul _ _ _

/-!

**Exercise 34.3 · Which diagnostic fails?** Set L = 100 and m = 99. Show that the spectral norm of the residual exceeds nine while the absolute inner product between the sampled unit vector and the leading direction exceeds 99 hundredths.

**Solution.** Compare the squared error to 81 and the squared correlation L²/(L²+m) to 9801/10000. Both inequalities hold. The angle is small, yet multiplying its sine by the large leading value still creates a large absolute error.
-/

theorem rfTwoDiagnostics :
    rfTiltNum 100 99 > 81*rfTiltDen 100 99 ∧
    100^2*10000 > 9801*rfTiltDen 100 99 := by
  decide

/-!

**Exercise 34.4 · A flat tail with more samples.** Let the tail have m equal singular values a. If the sampled space contains all leading directions and exactly b independent directions in that tail, with b less than m, compute both residual norms. Explain the discrepancy with the large stable rank bound.

**Solution.** Rotation within the tail shows that m−b singular values a remain. The spectral norm is a and the squared Frobenius norm is (m−b)a². Large stable rank allows a loose estimate in Chapter 34. It does not force leakage when the leading space is already included.
-/

theorem rfTailSplit (m b a : Nat) (h : b ≤ m) :
    rfFlat b a + rfFlat (m-b) a = rfFlat m a := by
  unfold rfFlat
  rw [← Nat.add_mul, Nat.add_sub_of_le h]

/-!
# 35. Power iteration without forming a large power

Replace A in the sampling step by B = (AAᵀ) raised to q times A, where q is a nonnegative integer. A singular value x of A becomes x raised to h = 2q+1, while the active singular vectors stay fixed. The orthogonal projector P now comes from the range of BΩ. The approximation is still PA, computed from the original A. We need a reason that finding a good range for B gives a good range for A.

**Figure 35 · Power filtering.** The relative size of a component at half the leading singular value falls from one half to one eighth and then one thirty-second.

## A scalar inequality inside an operator proof

Let R = I−P. For any unit vector u the Rayleigh quotient of RAAᵀR is a weighted sum of squared singular values of A. The weights are the squared components of Ru in the left singular basis. Their sum is at most one since R is a contraction. Complete them to probability weights by assigning the remaining mass to zero. By convexity of the h-th power on the nonnegative axis, the h-th power of this quotient is bounded by the corresponding weighted sum of singular values raised to 2h. That sum is the Rayleigh quotient of RBBᵀR.

Taking suprema and square roots proves ‖RA‖ raised to h is at most ‖RB‖ in spectral norm. This does not assume that the projector commutes with AAᵀ. In fact a projector obtained from one sample will usually fail to commute. The following two-point calculation gives the variance identity underlying the convexity argument when the power is two.
-/

def rfMomentGap (x y : Int) := (x-y)*(x-y)

/-!

**Lemma 35.1 · Why averaging before squaring helps.** For two values with equal weights the square of their sum plus their squared difference equals twice the sum of their squares.

**Proof.** Expand the two products. The mixed terms cancel in pairs. Dividing by four gives the squared mean plus a nonnegative term equal to the mean square.
-/

theorem rfJensenPair (x y : Int) :
    (x+y)*(x+y)+rfMomentGap x y = 2*(x*x+y*y) := by
  unfold rfMomentGap
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

/-!
## Combine with the Gaussian estimate

Assume σ = σₖ₊₁ is positive and p ≥ 2. The spectral bound of Chapter 34 applied to B gives

expected ‖RA‖ raised to 2h ≤ σ raised to 2h times (1 + k sₕ/(p−1)),

where sₕ is the sum over tail values of their ratios to σ raised to 2h. This quantity is nonincreasing in h and at most ρ−k. Taking the power 1/(2h) of the entire right side bounds the expected norm by the power mean inequality. Even if all tail values equal σ, the inflation factor is now under a large root. If σ is zero, full row rank on the active directions yields exact recovery.

**Proposition 35.2 · A root budget.** Suppose an upper bound for the dimensionless moment factor is F ≥ 1. A proposed norm factor a/b with positive b suffices for this estimate if b raised to 2h times F is at most a raised to 2h. Prove the corresponding implication after clearing the scale σ.

**Proof.** Multiply the moment estimate by the power of b. Commute the scalar factors to use the hypothesis, then recombine the power of a with the power of the scale.
-/

theorem rfMomentBudget (a b h f s e : Nat)
    (he : e ≤ s^(2*h)*f) (hf : b^(2*h)*f ≤ a^(2*h)) :
    b^(2*h)*e ≤ (s*a)^(2*h) := by
  rw [Nat.mul_pow]
  calc
    _ ≤ b^(2*h)*(s^(2*h)*f) := Nat.mul_le_mul_left _ he
    _ = s^(2*h)*(b^(2*h)*f) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hf

/-!
## Implement the same subspace in stable coordinates

Start with a basis for AΩ. For each of q rounds orthonormalize Aᵀ applied to the current basis and then orthonormalize A applied to that result. Exact column-span equality survives each basis change, including rank-revealing deletion of zero directions, because a linear map sends equal spans to equal spans. A final pass through A forms the small factor. We have used 2q+2 block products counting that last pass. The proof describes exact arithmetic. In floating point, applying all powers before orthogonalization can erase a direction by driving its relative scale below rounding noise.

**Exercise 35.3 · A concrete choice of q.** Let F = 256. Find the smallest q for which the root test certifies norm factor at most two. Count all block products including the factor extraction.

**Solution.** The test is 256 ≤ 2 raised to 4q+2. At q = 1 the right side is 64, and at q = 2 it is 1024. Monotonicity excludes smaller q. The accepted choice needs six block products.
-/

theorem rfSixProducts :
    2^(4*1+2) < 256 ∧ 256 ≤ 2^(4*2+2) ∧ 2*2+2 = 6 := by
  decide

/-!

**Exercise 35.4 · A relative scale.** A wanted direction has singular value one eighth of the leading value. With q = 9, compare its relative magnitude after one unbroken power with two to the power minus 53. What does this test establish?

**Solution.** The exponent h equals nineteen. The ratio is one over two raised to 57, below the stated threshold. This is a warning about the representation of the block in a common scale. A specific floating point failure still depends on the sampled coordinates and the arithmetic implementation.
-/

theorem rfUnbroken : 2^53 < (8 : Nat)^(2*9+1) := by
  decide

/-!
# 36. Keeping the Krylov history

Power iteration keeps the last block. Suppose instead that we keep every block through round q. The resulting space K is the span of AΩ, (AAᵀ)AΩ and all subsequent powers through q. We may now analyze the output using any polynomial of degree at most q applied to AAᵀ before AΩ. No such polynomial has to be chosen in the implementation. The span already contains its output.

## A filter built for an interval

For x in the interval from minus one to one let Tₕ(x) = cos(h arccos x). The cosine addition formula gives T₀ = 1, T₁ = x and the recurrence Tₕ₊₁ = 2xTₕ−Tₕ₋₁. Thus Tₕ is a polynomial of degree h and parity h. For odd h = 2q+1 the polynomial Tₕ(x/σ) is x times a polynomial of degree q in x² whenever σ is positive. Hence K contains the sample obtained by replacing each active singular value x by Tₕ(x/σ).

On the tail interval from zero to σ this filter is at most one in absolute value. For x/σ = cosh u with u positive the same recurrence gives cosh(hu), at least half exp(hu). This exponential growth outside the interval can be much faster near its edge than ordinary powers. To see the scale, for 0 < δ ≤ 1 one has arcosh(1+δ) ≥ √δ. Indeed for 0 ≤ v ≤ 1 the series for cosh v gives cosh v−1 ≤ v²(cosh 1−1) ≤ v².
-/

def rfCheb (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*rfCheb x (n+1) - rfCheb x n

/-!

**Lemma 36.1 · No loss at the endpoint.** All the filters have value one at x equal to one in the scaled variable.

**Proof.** Both initial terms equal one. If two consecutive terms equal one then the recurrence gives two minus one at the next step. Maintain the pair of equalities in the induction.
-/

theorem rfAtOne (n : Nat) :
    rfCheb 1 n = 1 ∧ rfCheb 1 (n+1) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [rfCheb,ih.2,ih.1]
    decide

/-!
## Why the largest retained value can give the smallest leakage

A large response of the filter is useful only relative to the size of the coordinate we must reproduce. If the singular value is x and the target input coordinate is one, the desired output has size x. The coefficient supplied to the right inverse must therefore be x/Tₕ(x/σ). Where is this ratio largest?

Write t = x/σ and s = t². Eliminate the intervening even terms of the Chebyshev recurrence to obtain

Tₕ(t) = t D(q,s) for h = 2q+1,

where D(0,s) = 1, D(1,s) = 4s−3 and D(q+2,s) = (4s−2)D(q+1,s)−D(q,s). This polynomial factorization remains valid at zero. For s ≥ 1, introduce the forward difference Δ(q) = D(q+1,s)−D(q,s). Subtracting consecutive terms gives

Δ(0) = 4(s−1), Δ(q+1) = Δ(q) + 4(s−1)D(q+1,s).

Start at D(0,s) = 1. To advance one step, add the current difference to the current value, then update the difference. Both operations preserve nonnegativity and preserve order between two runs with parameters 1 ≤ s ≤ s′. It follows that D(q,s) is at least one and is nondecreasing in s. The ratio we need is σ/D(q,s). Among values above a cutoff, the one nearest that cutoff is the dangerous one.

**Worked comparison.** Set σ = 1 and q = 2. For a direction of size two the squared argument is four. The first two differences are 12 and 168, so the successive quotient values are 1, 13 and 181. The fifth degree filter therefore needs a coefficient of 1/181 to reproduce an output of size two. The fifth power needs 1/16. Both filters equal one at the tail endpoint. Thus the comparison measures the change in the coefficient exposed to leakage with the same normalization on the tail.

The same recurrence has a second use. A multiplication by s in singular coordinates means applying AAᵀ and dividing by σ². Starting from AΩ/σ therefore generates the filtered sample using only linear combinations and applications of AAᵀ. Each step increases the highest stored power by at most one. A history through round q contains the filtered sample even if the algorithm never evaluates the filter.

## A deterministic comparison with no required singular gap

Assume σ = σₖ₊₁ > 0 and 0 < δ ≤ 1. Take as leading indices only those with singular values strictly larger than (1+δ)σ. Let their number be j. If j is zero the spectral error is already bounded by this threshold. Otherwise a right inverse on only those j rows would match the large coordinates but would leave a middle band uncontrolled. Rows with tail singular values between σ and (1+δ)σ require care, since the filter can amplify them too.

One way to avoid that difficulty is to use all k leading rows in the cancellation, while requesting a match only for the j large directions. Take W and Z as in Chapter 32 with k rows in W and require WH = I on those k rows. Apply the filtered sample to H times a k-vector supported on the first j indices. On those indices enter the desired output coordinate divided by its filter value. The next k−j coordinates of this trial output vanish. The remaining tail leakage has norm at most ‖ZH‖ times the largest ratio x/Tₕ(x/σ) over the j large values, for unit input.

This ratio is nonincreasing for x ≥ σ. Indeed cosh(hu)/cosh u has logarithmic derivative h tanh(hu)−tanh u ≥ 0. Thus the leakage is at most 2(1+δ)σ exp(−h√δ) ‖ZH‖. The unrepresented input directions contribute at most (1+δ)σ times their input length. Cauchy–Schwarz on the two orthogonal input blocks gives a total spectral bound of (1+δ)σ times the square root of

1 + 4 exp(−2h√δ) ‖ZH‖².

This bounds projection onto the whole Krylov space. Musco and Musco obtain stronger rank k and component guarantees. Their extraction analysis is additional to the range argument here.

**Proposition 36.2 · A leakage target.** Suppose the squared correction under the square root is at most δ. Then the root is at most 1+δ for nonnegative δ. Verify the comparison after writing δ = a/b with a and b nonnegative and b positive.

**Proof.** Clear b² in the comparison 1+δ ≤ (1+δ)². The difference becomes ab+a² and is nonnegative.
-/

theorem rfLeakRoot (a b : Nat) :
    b*b+a*b ≤ (b+a)*(b+a) := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega

/-!

**Exercise 36.3 · See acceleration at a fixed point.** Evaluate T₅ at two. Compare with the fifth power there. Does this gain come with growth at the endpoint one?

**Solution.** The recurrence at two produces 1,2,7,26,97,362. The fifth power is only 32. The normalization at one is identical, so on this simple test the larger separation has no endpoint penalty.
-/

theorem rfFilter :
    rfCheb 2 5 = 362 ∧ 2^5 = 32 ∧ rfCheb 1 5 = 1 := by
  decide

/-!

**Exercise 36.4 · Price the history.** If each block has width ℓ and no direction is discarded, how many candidate columns are stored? Compare this with storing just the last block under a capacity of 192 columns for ℓ = 24.

**Solution.** Including the starting block costs (q+1)ℓ columns. With width 24 the last admissible q is seven. A final block alone fits at any q. Orthogonalization, extra workspaces and saturation of ambient dimension modify the practical comparison.
-/

theorem rfHistory (q : Nat) :
    (q+1)*24 ≤ 192 ↔ q ≤ 7 := by
  omega

/-!
# 37. Return exactly k directions

The storage contract allows k singular triples. Oversampling produced ℓ > k columns, and retaining the Krylov history may have produced many more. A projection bound for that whole space cannot automatically be reported as the error of a rank k factorization. Here the choice of norm matters again.

## The small decomposition

Take a basis Q with r columns, r ≥ k, and let B = QᵀA. Let Bₖ be its truncated singular value decomposition, with zeros allowed. Return X = QBₖ. This is a matrix of rank at most k. Its squared Frobenius error is

‖(I−P)A‖² in Frobenius norm + ‖B−Bₖ‖² in Frobenius norm.

The second term is the sum of the squared singular values of B after k. Chapter 31 gives this orthogonal splitting for every candidate QC. Since Q is injective, the rank restriction on QC is exactly the same restriction on C. The Eckart–Young theorem in Frobenius norm now proves optimality among all such candidates. If the sample has rank less than k, there is no further truncation error and any missing singular triples can be assigned zero coefficients.

Let Aₖ denote an optimal rank k truncation of A. The candidate PAₖ has columns in the sampled space and rank at most k. Its residual is A−Aₖ plus (I−P)Aₖ. These two terms have orthogonal right supports, so their Frobenius inner product vanishes. We conclude that the squared error of X is at most T plus the squared norm of (I−P)Aₖ in Frobenius norm. This last term measures how poorly the range captures just the leading part.
-/

def rfExtract (miss tail : Nat) := miss+tail

/-!

**Lemma 37.1 · Compare two feasible truncations.** Suppose the selected coefficient tail is no larger than the coefficient error of a feasible competitor. If the competitor has total energy equal to the optimal tail plus leakage, the selected energy is bounded by that same sum.

**Proof.** Add the common projection error to the coefficient comparison. The domain decomposition of the competitor gives the desired expression for the right side.
-/

theorem rfCompare (miss tail alt t leak : Nat) (h : tail ≤ alt)
    (e : miss+alt = t+leak) : rfExtract miss tail ≤ t+leak := by
  unfold rfExtract
  omega

/-!
## A sharper trial matrix

When the range contains the original sample AΩ, Chapter 32 offers a second candidate. Use the matrix YHV₁ᵀ. Its rank is at most k because H has k columns. Its squared Frobenius error is exactly T + ‖Σ₂ZH‖² in Frobenius norm. Thus the entire Gaussian bound from Chapter 33 holds for QBₖ itself. This argument also works if the basis covers a larger Krylov space containing that original sample. One may use the simpler trial in the proof even when the implementation chose a larger space.

For spectral norm a basic alternative uses the orthogonality of output errors in the range splitting for X. For every unit input the squared residual is at most the squared spectral projection error plus the square of the next singular value of B. The latter is at most σₖ₊₁² because Qᵀ is a contraction and QᵀAₖ is an admissible low rank approximation. The two maxima can occur on different input vectors. This reasoning permits a factor near √2 even when the projection compares well with the optimal rank k residual. It cannot establish an arbitrarily sharp spectral guarantee by itself.

## A direction the competitor must miss

Why can the next squared singular value of the small matrix never exceed the squared spectral error of a rank k approximation to A? We can locate a test vector before estimating either norm.

Let Z have as columns the first k+1 right singular vectors of B = QᵀA, assuming that many input coordinates exist. Write u for the last of their squared singular values. Every vector Zy satisfies

‖BZy‖² ≥ u ‖y‖².

This follows by weighting the k+1 squared singular values by the squared coordinates of y. The inequality includes ties. Now factor a competing approximation as CF, with F having k rows. The matrix FZ has k+1 columns. Choose a nonzero y in its kernel. On this particular input the competitor returns zero, so

u ‖y‖² ≤ ‖QᵀAZy‖² ≤ ‖AZy‖² = ‖(A−CF)Zy‖².

If v is an upper bound on the squared spectral error of CF, the last quantity is at most v ‖y‖² because Z has orthonormal columns. Cancel the positive factor to obtain u ≤ v. In particular we may take CF to be the original rank k truncation.

There are two different uses of an input direction in this argument. To bound the small tail, one carefully chosen direction suffices. To add that bound to the projection loss, both estimates must hold on every input. A sum of maxima can lose sharpness at this second step. The diagonal example below makes the two maximizing directions visible.

**Exercise 37.2 · A hidden factor of two.** Take A diagonal with entries five, four, three. Let Q contain the first and third coordinate vectors and let k be one. Compute the spectral residual of the projection, that of the small truncation on its domain and the final error. Locate the slack in adding squared maxima.

**Solution.** Projection loses the second component, with norm four. The small truncation drops the third component, with norm three. The final squared spectral error is sixteen since the two losses occupy orthogonal input directions. Adding the squared maxima would give twenty-five.
-/

theorem rfSeparateMax :
    max (4^2) (3^2) = 16 ∧ 4^2+3^2 = 25 ∧
    (4 : Nat)^2 + 3^2 > max (4^2) (3^2) := by
  decide

/-!

**Proposition 37.3 · A score that survives truncation.** Suppose E is the energy of A and s is the sum of the first k squared singular values of B. The squared Frobenius residual e satisfies e+s = E. Hence an implementation can certify a budget b by the comparison E ≤ s+b.

**Proof.** Projection splits E into the discarded range energy and all the energy of B. Truncation splits the latter into s and the discarded tail. Combining the two identities proves the claim. In floating point the comparison needs a tolerance or interval arithmetic near equality.
-/

theorem rfScore (e s t E miss : Nat) (a : E = miss+(s+t))
    (b : e = miss+t) (budget : Nat) :
    e+s = E ∧ (e ≤ budget ↔ E ≤ s+budget) := by
  omega

/-!

**Exercise 37.4 · Choose the first affordable rank.** An array has energy 200 and the squared singular values of the small matrix start with 81, 64, 25 and 9. The budget for squared residual is 30. Determine the minimum number of triples to keep.

**Solution.** The first two retain 145, missing 55. The third raises the retained amount to 170, hitting the budget. Smaller ranks cannot do better because all contributions are nonnegative. The remaining 21 after retaining four is outside those four directions, whether lost in projection or in later small singular values.
-/

theorem rfBudgetChoice :
    81+64+30 < 200 ∧ 81+64+25+30 = 200 ∧
    81+64+25+9+21 = 200 := by
  decide

/-!
# 38. Principal components and ambiguous directions

A biologist receives two unit vectors described as the leading principal components of the same data. The reported reconstruction losses agree to four decimals. Can the vectors be orthogonal? We will see exactly which additional spectral information makes an accuracy statement about the subspace possible.

## Centering is part of the operator

For rows of observations let m be their mean vector in feature space. The centered matrix D subtracts m from each row. To apply D to a vector v, evaluate Av and subtract the constant vector with entries mᵀv. To apply Dᵀ to u, subtract m times the sum of the entries of u from Aᵀu. Both operations can therefore be performed without writing a dense centered array. The sample covariance matrix for n > 1 is DᵀD divided by n−1. Its eigenvectors are the right singular directions and its eigenvalues are the squared singular values divided by n−1.

Take any d by k matrix W with orthonormal columns and let H = WWᵀ. The explained energy is ‖DW‖² in Frobenius norm. The squared reconstruction error is ‖D(I−H)‖² in Frobenius norm, equal to total energy minus explained energy. When W comes from the first k right singular vectors of QᵀD, the explained energy on D is at least the sum of the first k squared singular values of QᵀD. Indeed projection on the left cannot increase the norm of DW. This permits a cheap lower bound on variance explained by the actual returned directions.

## A loss identity

Write λᵢ for the squared singular values of D in descending order, padded to length d with zeros. Work in a full right singular basis vᵢ. Define aᵢ = ‖Hvᵢ‖². Each number lies in the unit interval and their sum is k by the trace identity for H. The captured energy is Σ λᵢaᵢ. Let m₀ be the sum of 1−aᵢ over i at most k. This equals the sum of aᵢ after k. Thus the loss relative to optimal captured energy equals

Σ over i ≤ k of λᵢ(1−aᵢ) minus Σ over i > k of λᵢaᵢ.

If k < d, this is at least (λₖ−λₖ₊₁)m₀. The quantity m₀ is the sum of squared sines of principal angles, since the sum of aᵢ on the leading block is the squared Frobenius norm of WᵀV₁ and its singular values are the cosines of those angles.
-/

def rfMassGap (k hit : Nat) := k-hit

/-!

**Lemma 38.1 · The misplaced mass.** Express all weights in units of a common denominator. When the leading captured mass and the trailing mass sum to the prescribed total, the missing leading mass equals the trailing mass.

**Proof.** The trace equation gives a sum of two nonnegative integers in the chosen units. Cancel the leading term by natural subtraction.
-/

theorem rfMissMass (total hit outside : Nat)
    (h : hit+outside = total) : rfMassGap total hit = outside := by
  unfold rfMassGap
  omega

/-!

**Theorem 38.2 · The gap inequality.** Suppose the missed leading energy is at least λ times m and the captured trailing energy is at most ν times m. Then the positive difference of these energies is at least (λ−ν)m when λ ≥ ν.

**Proof.** Add the trailing energy to the desired lower bound. Replacing it by νm makes the sum at most λm. Use the lower comparison and subtract the trailing energy from both sides.
-/

theorem rfGap (a b m hi lo : Nat)
    (x : hi*m ≤ a) (y : b ≤ lo*m) : (hi-lo)*m ≤ a-b := by
  rw [Nat.sub_mul]
  omega

/-!
## What a guarantee means

A small reconstruction excess implies a small sum of squared sines only after division by the squared singular gap. The excess equals the loss of captured energy because the same total energy occurs in both reconstructions. If the singular gap vanishes, report a captured energy or an invariant subspace for a larger cluster. Even a unique top line has two sign choices for its unit vector. Comparing signed coordinates before aligning signs can suggest a false discrepancy.

**Exercise 38.3 · Orthogonal answers.** Take squared singular values 10001 and 10000. Compare the two coordinate lines as candidates for one principal component. Determine their relative squared reconstruction error and explain equality in the gap inequality.

**Solution.** The leading line misses 10000 and the other misses 10001. The relative factor is 1+1/10000. The lines are orthogonal, so the misplaced mass is one. The squared singular gap is one, giving the exact excess. Such a matrix can be realized after centering with three rows by taking two orthogonal left singular vectors perpendicular to the constant vector.
-/

theorem rfNearTie :
    10001*10000 = (10000+1)*10000 ∧
    (10001-10000)*1 = 1 := by
  decide

/-!

**Exercise 38.4 · A centered scalar stream.** Two batches have sizes two and three with respective means one and six. Each batch is constant. Compute the sum of squared deviations about the global mean and explain the error of adding just the within-batch deviations.

**Solution.** The global mean is four. The two entries in the first batch each contribute nine, and the three in the second each contribute four. The result is thirty. Both local sums vanish, so the whole signal was in the difference between the means. Chapter 43 will account for this effect without rereading observations.
-/

theorem rfCenters :
    2*1+3*6 = (2+3)*4 ∧ 2*(4-1)^2+3*(6-4)^2 = 30 := by
  decide

/-!
# 39. A positive approximation from one block of columns

Now let A be square of order d, real symmetric and positive semidefinite. Kernel matrices and covariances have this structure. A left projection PA need not even be symmetric, and symmetrizing can introduce negative eigenvalues. We want a low rank approximation that preserves both positivity and a useful ordering relative to A.

**Figure 39 · A positive block approximation.** The sampled leading block and the two off-diagonal blocks determine a candidate for the lower right block. Its remainder is the Schur complement in the invertible case.

## Complete the middle factor

Choose Ω with ℓ columns and obtain Y = AΩ. Compute G = ΩᵀY and define the Nyström approximation N by

N = Y G† Yᵀ,

where † denotes the Moore–Penrose inverse. Compute it by diagonalizing G and retaining its positive eigenvalues in exact arithmetic. If G = VΛVᵀ on its positive subspace, form C by scaling each column of YV by the inverse square root of its corresponding eigenvalue. Then N = CCᵀ. A singular value decomposition of C yields an eigendecomposition of N after squaring the singular values. With coordinate columns Ω the sketch Y consists of selected columns and G is the corresponding principal block.

The key identity uses S = A raised to one half, its positive square root. Put B = SΩ. Then Y = SB and G = BᵀB. A compact singular value decomposition of B shows B(BᵀB)†Bᵀ is precisely the orthogonal projector P onto the range of B. Hence

N = SPS,     A−N = S(I−P)S.

The inequalities 0 ≤ N ≤ A follow in the positive semidefinite order, meaning each difference has nonnegative quadratic forms on every real vector. No numerical computation of S was required. A singular G does not invalidate these identities. An implementation must decide which small eigenvalues to treat as numerically zero.
-/

def rfSymForm (a b x y : Int) := 2*a*x*x+2*b*x*y

/-!

**Counterexample 39.1 · Symmetry without positivity.** Use the matrix with every entry one in dimension two, and let P project onto the first coordinate. The symmetrized left projection has a negative quadratic form.

**Proof.** The original form is the square of the sum of the coordinates. Twice the new matrix has rows (2,1) and (1,0). On (1,−2) its quadratic form is minus two, whereas the original matrix gives one on the same vector.
-/

theorem rfSymFailure :
    (1+(-2) : Int)^2 = 1 ∧ rfSymForm 1 1 1 (-2) = -2 := by
  decide

/-!
## A numerical fork

If the smallest positive eigenvalue of G is close to the roundoff level, the exact formula exposes a division that can magnify perturbations in Y. Deleting weak eigenvectors of G changes the problem in a controlled way in exact arithmetic. For a matrix V₀ of selected eigenvectors with positive eigenvalues, use tests ΩV₀ and observations YV₀. Their smaller Gram matrix is exactly the retained diagonal block. This construction still gives an ordered approximation because it is Nyström on a smaller test space. It guarantees agreement on the selected combinations only. An arbitrary correction to the entries of an inverse need not retain that interpretation.

In practice one should distinguish this exact deletion argument from a backward error analysis. If the stored Y and the computed Gram matrix are inconsistent products, the factorization N = SPS may no longer hold for the original A. A check of the smallest eigenvalue of the computed N cannot by itself certify positivity of A−N.

## Agreement on sampled columns

Because PB = B we have NΩ = AΩ. In fact N is the smallest positive semidefinite matrix that agrees on these columns. To see this let M be another such matrix. It gives the same Y and G, so applying the same construction to M gives the same N. By the positive order argument N ≤ M. Thus the data force exactly N as a lower bound on all completions. No corresponding finite upper bound need follow on directions orthogonal to the tests.

In a two by two example select the first coordinate. Let the observed first column be (a,b) with a positive. The completed second diagonal entry is b²/a. A symmetric completion with entry c is positive semidefinite exactly when ac ≥ b² by completing the square in its quadratic form. The difference from N is concentrated in this entry.

**Exercise 39.2 · An interval of completions.** The first column is (4,6). If a positive semidefinite completion has trace at most seventeen, determine every allowed second diagonal value. What if the trace bound is removed?

**Solution.** The determinant constraint gives c ≥ 9 and the trace bound gives c ≤ 13. Every real c in this interval works. Without an upper bound the ray beginning at nine is allowed. The integer calculation identifies the integral members of the same interval.
-/

theorem rfCompletion (c : Int) :
    4*c ≥ 6^2 ∧ 4+c ≤ 17 ↔ 9 ≤ c ∧ c ≤ 13 := by
  omega

/-!

**Lemma 39.3 · Zero pivot.** A positive semidefinite two by two matrix with zero first diagonal must have zero off-diagonal entry. Verify the determinant implication for integer entries.

**Proof.** The determinant is minus the squared off-diagonal entry. Its nonnegativity forces the square to vanish. In general each row of a positive semidefinite matrix with zero diagonal entry vanishes by this argument on every principal pair.
-/

theorem rfZeroPivot (b c : Int) (h : 0*c-b*b ≥ 0) : b = 0 := by
  have he : b*b = 0 := by
    have hs : 0 ≤ b*b := by
      by_cases e : 0 ≤ b
      · exact Int.mul_nonneg e e
      · have u : 0 ≤ -b := by omega
        simpa only [Int.neg_mul_neg] using Int.mul_nonneg u u
    rw [Int.zero_mul] at h
    omega
  exact (Int.mul_eq_zero.mp he).elim id id

/-!

**Exercise 39.4 · A redundant query.** For the matrix with first column (4,6) and second diagonal thirteen, compare the Nyström answer from querying the first coordinate once with that from querying it twice. Why would using an ordinary inverse in the second calculation fail?

**Solution.** The two test blocks generate the same range after applying S, so both approximations have second diagonal nine. The repeated test gives a Gram matrix with all entries four, whose determinant vanishes. The projector proof avoids any assumption of independent columns.
-/

theorem rfDuplicate :
    (4*4-4*4 : Int) = 0 ∧ 4*9 = 6^2 ∧ 4*13 > 6^2 := by
  decide

/-!
## Minimality without a square root

Suppose a numerical library offers several ways to solve a singular middle system. Which exact identities should a replacement solver satisfy? A symmetric matrix H with GHG = G already suffices for the output YHYᵀ. This permits us to prove that the output is independent of the particular generalized inverse. The argument works directly with the observed columns.

First note a property of a positive semidefinite matrix A. If xᵀAx vanishes then Ax vanishes. To see why, choose any vector y, and put a = yᵀAx and c = yᵀAy. Evaluate the quadratic form on (c+1)x−ay. The result is −a²(c+2). Since c is nonnegative, positivity forces a to be zero. Taking coordinate vectors for y proves the assertion.

Now suppose Gz = 0. The quadratic form of A on Ωz is zero, so Yz = 0. In particular z = HGv−v has this property for every v. Thus YHG = Y, precisely the agreement identity for N = YHYᵀ.

Let M be any positive semidefinite completion with MΩ = Y. For a proposed input x set u = HYᵀx and w = Ωu. We have M w = Yu = Nx and also Nw = Nx. Symmetry of N gives wᵀNx = xᵀNw = xᵀNx. We therefore get two certificates from the same vector w.

xᵀNx = wᵀMw,

xᵀ(M−N)x = (x−w)ᵀM(x−w).

Both right sides are nonnegative. Each admissible solver produces a least completion, so any two answers bound one another in the positive order and coincide. This gives a useful distinction for testing an implementation. Two exact solvers can return different coefficient vectors u and still yield the same fitted vector Yu. A discrepancy in the latter calls for a check of the product identities or the retained test space.

# 40. A fixed rank trace guarantee

With a fixed memory budget one may take more than k probes, build N of rank up to ℓ and then keep only its largest k eigenpairs. Denote that truncation by Nₖ. Does it make sense to use one-block Nyström sampling for this purpose when the best rank k comparator is expressed in the eigenvalues of A itself?

## Convert the order into an exact loss

The trace norm of a matrix is the sum of its singular values. For a positive semidefinite matrix this is simply its trace. Since Nₖ ≤ N ≤ A we have

‖A−Nₖ‖ in trace norm = tr A − tr Nₖ.

The difference between these two traces is always nonnegative. Neither commutativity nor simultaneous diagonalization is required. The same shortcut for an arbitrary pair of positive matrices could be wrong because the difference itself must be positive.

Recall P projects onto the range of SΩ with S the positive square root of A. The Gram matrix of PS is S PᵀP S = N. The eigenvalues of N are precisely the squared singular values of PS. Therefore the trace norm error in the display is exactly the squared Frobenius error made by compressing S onto that range and truncating to k as in Chapter 37. Indeed the retained energy there is the sum of the first k eigenvalues of N, and the starting energy is tr A.

This equality transfers the earlier Gaussian estimate. For ℓ = k+p with p ≥ 2 and a standard Gaussian test, the expected trace norm error of Nₖ is at most

(1 + k/(p−1)) times the sum of eigenvalues of A after k.

These eigenvalues give the optimal rank k trace norm error by the unitarily invariant norm form of the Eckart–Young–Mirsky theorem. This is a useful route to the fixed rank Nyström estimate developed by Tropp, Yurtsever, Udell and Cevher. The proof is an analysis through S. The actual sketch uses only AΩ.
-/

def rfDiscard (E kept : Nat) := E-kept

/-!

**Proposition 40.1 · One loss in two languages.** Let E be the total energy of S, equal to the trace of A. Suppose e plus the retained singular energy of PS equals E and the retained energy equals the trace m of Nₖ. Then e is the trace deficit of Nₖ.

**Proof.** Replace the retained singular energy by the equal trace. The equality of totals implies m ≤ E. Subtraction now recovers e.
-/

theorem rfTraceBridge (E kept m e : Nat) (h : e+kept = E)
    (g : kept = m) : rfDiscard E m = e := by
  unfold rfDiscard
  omega

/-!

**Exercise 40.2 · A trace deficit can vanish in the wrong order.** Give two positive diagonal matrices of trace six whose difference has trace norm eight. Explain which assumption in the trace argument fails.

**Solution.** Use (5,1) and (1,5). Their difference has entries four and minus four, so its trace vanishes and its trace norm is eight. The matrices are incomparable in the positive order. Merely checking positivity of the output would miss this problem.
-/

theorem rfWrongOrder :
    (5+1 : Int) = 1+5 ∧
    (5-1 : Int).natAbs + (1-5 : Int).natAbs = 8 := by
  decide

/-!
## A stronger certificate from side information

In a stream of rank one positive updates A ← A + uuᵀ, maintain the trace of A by adding ‖u‖². At termination the eigenvalues of N are available from the small factor. The trace formula gives the realized error exactly in exact arithmetic, even if the test distribution is changed. One may choose a smaller output rank after seeing these numbers. The exact certificate does not inherit a statistical selection penalty, since it is a deterministic identity for every rank.

For signed updates the trace may still be tracked linearly. The final A must be positive semidefinite for the order argument to apply. If the stream suffers cancellation, evaluating a small deficit by subtracting two nearly equal large traces can lose relative accuracy. Upper and lower intervals are safer than clipping a negative computed deficit to zero and declaring success.

**Lemma 40.3 · A robust decision.** If the true trace is at most U and the retained trace at least L, then U ≤ L+b certifies that the true nonnegative deficit is at most b.

**Proof.** Combine the two enclosing bounds. Only the upper endpoint of the total and the lower endpoint of the retained amount can increase the worst deficit.
-/

theorem rfTraceBox (E m U L b : Nat)
    (h : E ≤ U) (g : L ≤ m) (j : U ≤ L+b) :
    rfDiscard E m ≤ b := by
  unfold rfDiscard
  omega

/-!

**Exercise 40.4 · Choose rank with rounding uncertainty.** The measured total is 1000 with absolute uncertainty two. Three retained eigenvalues sum to 970 with absolute uncertainty three on the sum. A fourth is measured as eight with uncertainty one. Which ranks can be certified against a budget of thirty using just these intervals?

**Solution.** At rank three the worst deficit is 1002−967 = 35. At rank four the lower retained amount rises by seven and the worst deficit falls to 28. Rank four is certified and hence every higher available rank by monotonicity. The intervals alone do not certify rank three.
-/

theorem rfTraceRounding :
    1002-967 = 35 ∧ 30 < 1002-967 ∧
    1002-(967+7) = 28 ∧ 1002-(967+7) ≤ 30 := by
  decide

/-!
# 41. A shifted solve with a positive sketch

Consider the system (A+λI)x = b with λ positive and A positive semidefinite. A small trace error is sufficient for a useful preconditioner, yet the system can be easy to precondition even when that error is large. The reason is that convergence can depend on the largest unmodeled direction alone.

## Read a spectrum through two quadratic forms

Let N be the Nyström matrix or a spectral truncation of it. Put M = N+λI. For every nonzero vector x consider the quotient

xᵀ(A+λI)x / xᵀMx = 1 + xᵀ(A−N)x / xᵀMx.

The numerator in the second term is nonnegative and at most e‖x‖² if e bounds the spectral residual. The denominator is at least λ‖x‖². Substituting x = M raised to minus one half applied to a free vector shows that every eigenvalue of the symmetrically preconditioned system lies in the interval from one to 1+e/λ. Thus its spectral condition number is at most 1+e/λ. This estimate is deterministic. It does not require the eigenvectors of A and N to coincide. Positive order was essential for the lower endpoint.

The simple M here illustrates the mechanism behind randomized Nyström preconditioning. Frangella, Tropp and Udell also analyze a rescaled complement and give effective-dimension estimates for their algorithm. Those guarantees concern the specific preconditioner and sample sizes in their work. Our bound assumes a residual estimate e, which must be obtained separately.
-/

def rfQuotNum (m e : Nat) := m+e

/-!

**Theorem 41.1 · A cleared quotient bound.** Let m be the denominator and a the residual quadratic form. If m ≥ λt and a ≤ et for a common squared length t, then λ(m+a) ≤ (λ+e)m.

**Proof.** Multiply the residual comparison by λ and commute e across the resulting product. The lower comparison for m then gives λa ≤ em. Add the common term λm. Positive λ and m are needed to return to quotients.
-/

theorem rfShifted (m a l t e : Nat) (h : l*t ≤ m)
    (g : a ≤ e*t) : l*rfQuotNum m a ≤ (l+e)*m := by
  unfold rfQuotNum
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ l*(e*t) := Nat.mul_le_mul_left _ g
    _ = e*(l*t) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-!
## Apply the inverse cheaply

Suppose the retained decomposition is N = UΛUᵀ with U orthonormal of width r. Split the right hand side into its component along U and its perpendicular part. The former is scaled in coordinates by the reciprocals of Λᵢ+λ. The latter is scaled uniformly by 1/λ. This needs two products with U or Uᵀ and a diagonal operation. The subtraction to form the perpendicular component can be delicate if the right hand side lies almost entirely in the retained subspace.

The preconditioned conjugate gradient method uses this inverse operation and products with A+λI. For an exact symmetric positive definite system with spectral condition number κ, the classical polynomial argument bounds the energy norm error after j iterations by twice the initial error times the j-th power of (√κ−1)/(√κ+1). One way to see the factor is to normalize the Chebyshev polynomial of Chapter 36 on the eigenvalue interval to equal one at zero. Conjugate gradients minimizes the energy norm over the corresponding affine Krylov space, so it can do at least as well as that polynomial. At κ = 1 the system is scalar after symmetric preconditioning and one step suffices.

**Exercise 41.2 · A convergence certificate.** Let e ≤ 3λ and λ positive. Assume the initial error norm is positive. Show that the energy error bound after seven steps is less than one thousandth of the initial norm.

**Solution.** If the initial error is zero the problem is already solved. Otherwise the condition number is at most four. The ratio involving its square root is increasing and at most one third. Compare two divided by three to the seventh power with one thousandth by clearing denominators.
-/

theorem rfSevenSteps (e l : Nat) (h : e ≤ 3*l) :
    l+e ≤ 4*l ∧ 2*1000 < (3 : Nat)^7 := by
  constructor
  · omega
  · decide

/-!

**Lemma 41.3 · The tail can be large in trace.** For m equal omitted eigenvalues λ, the trace certificate would give condition bound 1+m, while the spectral certificate gives two for m positive and λ positive.

**Proof.** The residual is diagonal in the eigenbasis in this example. The trace sums all m entries. The spectral norm picks one. Substitute these values and multiply through by the shift.
-/

theorem rfFlatShift (m l : Nat) :
    l+m*l = (1+m)*l ∧ l+l = 2*l := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-!

**Exercise 41.4 · A failure of a one-sided test.** Let A be zero and choose a candidate N diagonal with entries nine and zero. Take λ equal to one. Compute the preconditioned eigenvalues. What would go wrong with testing only the largest eigenvalue of A−N against zero?

**Solution.** The two quotients on the coordinate axes are one tenth and one. The condition number is ten. The largest eigenvalue of A−N is zero, yet the lower comparison with one fails. N is positive but exceeds A. A valid Nyström approximation of this A must be zero.
-/

theorem rfOverestimate :
    max (-9 : Int) 0 = 0 ∧ (9+1 : Nat) = 10*(0+1) ∧
    (1 : Nat) < 9+1 := by
  decide

/-!
# 42. Recovering coefficients in one pass

A matrix arrives as a sum of updates and cannot be reread. Maintaining Y = AΩ is easy by linearity. At the end one can extract Q, but by then the rows of A needed for QᵀA are gone. One answer is to maintain a second sketch whose job is to recover coordinates in whatever basis the first sketch eventually chooses.

## A conditional regression

Independently of Ω take an s by n matrix Ψ of standard normal entries and maintain W = ΨA alongside Y. Let Q have r columns and suppose s ≥ r+2. Once Q is fixed form the small tall matrix H = ΨQ and compute the least squares coefficient estimate

C = H† W.

Orthogonal conditioning makes H a standard Gaussian matrix given the first sketch. This is where independence enters. Writing E = (I−QQᵀ)A and B = QᵀA gives C = B + H†ΨE almost surely. Complete Q to an orthogonal matrix with additional columns J and write E = JD. Given Q and the fixed input, K = ΨJ is standard Gaussian and independent of H. Therefore

C−B = H†KD.

For fixed H and D the expected squared Frobenius energy of this expression over K equals the product of the squared Frobenius norms of H† and D. Expand each entry, square and use the covariance of K to remove all but matching indices. Chapter 33 applied to Hᵀ gives the remaining expectation r/(s−r−1). Orthogonality of the projection residual and the coefficient error now gives the identity

expected squared Frobenius error of QC given Q = (1+r/(s−r−1)) times the squared Frobenius error of QQᵀA.

The formula includes the r zero case if s ≥ 2. If Q fills the ambient space the residual vanishes identically. This version of two-sketch reconstruction is studied by Tropp, Yurtsever, Udell and Cevher.
-/

def rfExtra (s r : Nat) := s-r-1

/-!

**Lemma 42.1 · A useful cancellation.** The numerator of the coefficient inflation factor over the denominator s−r−1 equals s−1 for every admissible r.

**Proof.** Add r to s−r−1. The hypothesis s ≥ r+2 guarantees that the remaining denominator is at least one and both subtractions are exact.
-/

theorem rfFactor (s r : Nat) (h : r+2 ≤ s) :
    rfExtra s r + r = s-1 ∧ 0 < rfExtra s r := by
  unfold rfExtra
  omega

/-!
## Why an unbiased coefficient can still cost accuracy

Conditional on Q and H, the coordinate error H†KD has mean zero because every entry is linear in centered independent K. Its squared length is positive on average whenever E is nonzero and r is positive. Thus an unbiased recovery of B need not inherit the projection error exactly. Averaging independent recovered coefficients from several core sketches can reduce this part of the error if all use the same basis. If a total of s probe rows is available, stacking them before solving instead gives one regression with the smaller reciprocal-moment factor.

For example, let r be ten and divide 64 probes into two independent batches of 32. Averaging the recovered coefficients halves the extra factor 10/21 to 5/21, since the two centered errors are independent conditional on Q. One regression on all rows gives the smaller extra factor 10/53. Both procedures are unbiased under the model. They correspond to different treatments of the random conditioning in the two small systems.

## Two budgets compete

Fix a Gaussian first block of width ℓ = k+p with p ≥ 2. Provided s ≥ ℓ+2, the conditional coefficient factor is at most (s−1)/(s−ℓ−1), because the actual r can be smaller than ℓ. Average over the first sketch and use Chapter 33. The resulting estimate for the untruncated output relative to the squared rank k Frobenius tail is

(1 + ℓ/(s−ℓ−1)) (1 + k/(ℓ−k−1)).

For fixed s, increasing ℓ improves the range factor but can ruin coefficient recovery. Storing the two sketches costs nℓ + sd entries before workspaces, so even the natural constraint can depend strongly on aspect ratio. A rank k truncation of QC requires additional care since C differs from the exact B.

**Proposition 42.2 · Uniform control over random rank.** Suppose r ≤ ℓ and ℓ+2 ≤ s. For every nonnegative target numerator t the comparison t/(s−r−1) ≤ t/(s−ℓ−1) follows by clearing the two positive denominators.

**Proof.** The denominator for r is no smaller. Multiply this ordering by t and check the two denominators are positive. Applying it with t equal to s−1 gives the announced conditional comparison.
-/

theorem rfRankMonotone (r l s t : Nat)
    (a : r ≤ l) (b : l+2 ≤ s) :
    0 < rfExtra s l ∧ t*rfExtra s l ≤ t*rfExtra s r := by
  unfold rfExtra
  constructor
  · omega
  · exact Nat.mul_le_mul_left _ (by omega)

/-!

**Exercise 42.3 · Allocate a square budget.** For k = 8 and ℓ+s = 64, compare ℓ equal to 12, 16 and 24 using the displayed product estimate. Which candidate wins?

**Solution.** The three estimates are 51 times 11 divided by 39 times 3, then 47 times 15 divided by 31 times 7, then 39 times 23 divided by 15 times 15. Cross multiplication gives the smallest of these at sixteen. This compares three choices for the bound. It does not assert a universal optimum for realized errors.
-/

theorem rfAllocation :
    47*15*(39*3) < 51*11*(31*7) ∧
    47*15*(15*15) < 39*23*(31*7) := by
  decide

/-!

## Searching the entire integer budget

The choice of sixteen columns wins the comparison in the exercise. Could we spend the same memory more effectively under this bound? Keep k equal to eight and assume the two sketches store equally many entries per column or probe row. When the first width is ℓ and the total is 64, the second height is 64−ℓ. The two reciprocal moments require 10 ≤ ℓ ≤ 31.

Substitute those widths into the product bound and cancel within each factor. The quantity to minimize is

(63−ℓ)(ℓ−1) / ((63−2ℓ)(ℓ−9)).

At ℓ = 18 the value is 85/27. Both denominators are positive throughout the feasible interval. To compare all other widths with this one, form the difference of the cross products.

27(63−ℓ)(ℓ−1) − 85(63−2ℓ)(ℓ−9) = (ℓ−18)(143ℓ−2583).

Below eighteen both factors on the right are negative. From nineteen onward both are positive. This makes eighteen the unique integer minimizer and leaves 46 rows for the coefficient regression. The distinction between integer and continuous optimization matters even in this small example. The second factor is still negative just to the right of eighteen. Only an integer choice corresponds to a number of probe columns.

The optimum concerns the stated product of upper bounds. Replacing ℓ in the conditional factor by the actual rank, or changing the relative cost of the two kinds of storage, changes the optimization problem.

**Exercise 42.4 · A reused observation can be blind.** Let a row measurement select the second coordinate of a two-dimensional vector and suppose the chosen basis consists of the first coordinate vector. Show that this measurement cannot recover its coefficient, even for an exactly represented vector.

**Solution.** The measured basis column is zero. Any two multiples of the first coordinate vector produce the same observation. This is the deterministic failure that full column rank of H rules out. For a fixed realized measurement, choosing the basis adaptively inside its kernel defeats it.
-/

theorem rfBlind :
    let observe := fun p : Int × Int => p.2
    ∀ a b : Int, a ≠ b →
      observe (a,0) = observe (b,0) ∧
      ((a,0) : Int × Int) ≠ (b,0) := by
  intro observe a b h
  exact ⟨rfl,fun e => h (congrArg Prod.fst e)⟩

/-!
# 43. Two subspaces and a streaming core

Sometimes the feature dimension is also enormous. The coefficient sketch W of Chapter 42 has d columns. If we already maintain an estimate of the row space, we can use it to compress the reconstruction problem itself. This changes the error decomposition. It also requires fresh randomness beyond the two range sketches.

## Four blocks in fixed coordinates

Let Q of size n by r and V of size d by t have orthonormal columns selected by range sketches of A and Aᵀ respectively. Complete them to orthogonal matrices using J and K. In the corresponding coordinates write the blocks of A as

B = QᵀAV,    C = QᵀAK,    D = JᵀAV,    E = JᵀAK.

An approximation QXVᵀ with a small core X changes only B. Its squared Frobenius residual is the sum of the energies of C,D,E and B−X. The two one-sided projection errors together count C and D once and E twice. Thus their sum is a valid upper bound on the squared error with exact core B. Neither one-sided error alone controls all missing blocks.

Independently of both range sketches, choose standard Gaussian matrices Φ of size a by n and Ψ of size b by d, also independent of each other. Maintain the small core sketch Z = ΦAΨᵀ. Write H = ΦQ, G = ΨV. Once the bases are available, compute X = H†Z(G†)ᵀ. Suppose a ≥ r+2 and b ≥ t+2. With probability one both tall matrices have full column rank. Expanding all four blocks gives

X−B = L D + C Rᵀ + L E Rᵀ,

where L = H†ΦJ and R = G†ΨK. Even perfect left and right basis identification need not give a perfect core if the target has a tail in either direction.
-/

def rfBlockLoss (c d e : Nat) := c+d+e

/-!

**Lemma 43.1 · Which block is counted twice?** The sum of the two one-sided omitted energies exceeds the ideal two-sided residual by exactly the energy of the block outside both spaces.

**Proof.** The left omission contains D,E while the right omission contains C,E. Add the two pairs and regroup. Zero values permit equality in the bound by their sum.
-/

theorem rfBothSides (c d e : Nat) :
    (d+e)+(c+e) = rfBlockLoss c d e + e := by
  unfold rfBlockLoss
  omega

/-!
## Average the core

Condition on the input and the two bases. The random matrices L and R are independent and centered. Each one satisfies the second moment formula of Chapter 42 for a fixed matrix on its right, with factors α = r/(a−r−1) and β = t/(b−t−1). Cross terms in the squared error vanish. For the product term paired with LD, condition on L and average R. For its pairing with CRᵀ, condition on R and average L. Independence also makes the first two terms orthogonal in expectation. Finite second moments justify these inner products by Cauchy–Schwarz.

Successive conditioning gives the energy of the last term as αβ times the energy of E. If c,d,e denote the squared Frobenius energies of C,D,E, the expected total squared residual is therefore

(1+β)c + (1+α)d + (1+αβ)e.

In particular, taking a ≥ 2r+1 and b ≥ 2t+1 along with the earlier moment conditions guarantees at most twice the exact-core error. The two outer subspaces may depend on one another. They must be independent of the core probes for this proof. The construction is related to the streaming sketch of Tropp, Yurtsever, Udell and Cevher.

**Proposition 43.2 · A safe core size.** Suppose each second moment factor is at most one. Write them as x/u and y/v with positive denominators. After clearing uv, the expected extra core error is at most the exact-core error.

**Proof.** The three extra terms after clearing have coefficients uy, xv and xy. Each is bounded by uv. Multiply these comparisons by the nonnegative energies and add.
-/

theorem rfCore (x y u v c d e : Nat) (h : x ≤ u) (g : y ≤ v) :
    u*y*c+x*v*d+x*y*e ≤ u*v*rfBlockLoss c d e := by
  unfold rfBlockLoss
  rw [Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.mul_le_mul_right c (Nat.mul_le_mul_left u g))
      (Nat.mul_le_mul_right d (Nat.mul_le_mul_right v h)))
    (Nat.mul_le_mul_right e (Nat.mul_le_mul h g))

/-!
## Linearity in a distributed stream

Suppose data arrive as rank one updates uvᵀ. Updating the core sketch adds the outer product of Φu with Ψv. The physical update need never be stored as an n by d array. If two workers see additive portions of the same matrix and use the same test maps and global coordinates, add corresponding sketches before choosing bases. Independently chosen local bases have arbitrary coordinates and cannot generally be added as if they were sketches.

Mean subtraction is also a rank one update. For n rows use the all-ones vector as the left factor and the final mean as the right factor, with a minus sign. After maintaining the column totals and row count, adjust every sketch by its response to this single outer product. This removes the global mean even if local batches had very different means. Random maps indexed by row need a common indexing rule on all workers.

**Exercise 43.3 · Center without division.** A linear measurement gives value z on the raw data and u on the outer product of the all-ones vector with the sum of the rows. If z₁,z₂ and u₁,u₂ are additive contributions, show how to form the measurement of n times the centered matrix.

**Solution.** It is nz−u. Use the same global n on both raw contributions and subtract the two local correction measurements. This yields n times the desired result even over integer arithmetic, provided the underlying measurement is integral.
-/

theorem rfMergedCenter (n x y u v : Int) :
    n*(x+y)-(u+v) = (n*x-u)+(n*y-v) := by
  rw [Int.mul_add]
  omega

/-!

**Exercise 43.4 · A mixed term matters.** Suppose both factors α and β equal two and the entire omitted energy lies in E. Compare the expected squared error factor against the ideal core with the factor one would obtain by considering only the LD and CRᵀ terms.

**Solution.** The first two terms vanish, so ignoring the mixed term predicts exact core recovery. The true factor is 1+αβ = 5. Wide sketches on just one side can partly compensate for a small sample on the other in this particular block. Such compensation does not hold for C and D separately.
-/

theorem rfCoupled (e : Nat) (h : 0 < e) :
    (1+2*2)*e = 5*e ∧ e < (1+2*2)*e := by
  omega

/-!
## When equal products give different errors

A team comparing two designs reports that both have αβ = 1. Is that enough to predict their relative performance? To isolate the effect of the test dimensions, keep the two outer bases fixed and normalize the ideal squared error to one. Compare the balanced pair (1,1) with the pair (2,1/2).

If all the missing energy lies in E, both designs have expected squared error two. Now move the unit of energy to D. The error of the balanced design remains two. The second design pays three because D enters through L alone. Put the unit in C instead and the second design pays only three halves, while the balanced design still pays two.

The location of the missing energy can therefore reverse the ranking. For a rectangular stream with different left and right test dimensions, a report listing only the product of the moment factors conceals which side is exposed. Reporting both factors separately permits this comparison even before any estimate of the three individual energies is available.

# 44. Measure a residual with fresh randomness

The reconstruction is ready. Computing a full residual could cost as much as the data movement the algorithm was meant to avoid. We will estimate two different quantities by independent probes. The spectral test gives a one-sided certificate. The Frobenius test gives an unbiased scalar estimate whose precision reflects the spectrum of the error.

**Figure 44 · Separate randomness.** Validation uses a fresh test block after a subspace has been selected. A probe in the selected space may hide every omitted direction.

## An upper bound from a small-ball event

Let E denote a fixed n by d error matrix of spectral norm s. Choose a unit right singular vector v for s when s is nonzero. For a standard Gaussian vector g in d dimensions, ‖Eg‖ ≥ s times the absolute value of vᵀg. The scalar vᵀg is standard normal. Its probability of lying between −t and t is at most t times √(2/π), since its density is everywhere at most the density at zero.

Take m independent probes and let M be the largest observed length ‖Eg‖. For any α > 1, the event

s > α √(2/π) M

requires every corresponding absolute normal to be smaller than √(π/2)/α. Its probability is at most α raised to −m. For s zero the inequality cannot occur. This is the Gaussian residual test used in randomized range finding by Halko, Martinsson and Tropp. It is an upper confidence bound on s. The observations need not be estimates concentrated around s. Indeed high residual stable rank can make them much larger than s.

For a randomized reconstruction choose the validation probes independently of all variables used to construct it. Conditional on those variables the residual is fixed and the proof applies. One can precompute Ag for each probe while the data stream passes and then subtract Xg for the candidate X. Such a probe remains fresh only if no selection decision about X used its value.
-/

def rfMisses (α m : Nat) := α^m

/-!

**Lemma 44.1 · An integer budget for the maximum test.** With α equal to ten and three independent probes, the miss probability bound is one in a thousand. Doubling the number of independent probes squares the bound.

**Proof.** The exponent counts independent small-ball events. Apply the exponent addition identity to the reciprocal probability denominators. This arithmetic presumes independence has already supplied the product estimate.
-/

theorem rfMissBudget (a m : Nat) :
    rfMisses 10 3 = 1000 ∧
    rfMisses a (m+m) = rfMisses a m * rfMisses a m := by
  exact ⟨by decide,Nat.pow_add _ _ _⟩

/-!
## Why reuse can invalidate the bound

Suppose A is the identity in dimension d and the candidate X is the orthogonal projector onto the span of the m validation vectors, with m smaller than d. Every observed residual is zero. Yet I−X has spectral norm one because the orthogonal complement is nonempty. Conditioning on the candidate has removed precisely the distributional fact needed in the proof. An analogous danger occurs when a basis is extended using the residual of a vector and then tested on that same vector.

-/

def rfOutside (p : Int × Int) := ((0 : Int),p.2)

/-!

**Exercise 44.2 · A two-coordinate warning.** Let an observation use just the first coordinate vector. Give a projection that passes the observation perfectly and fails on the second coordinate vector. Verify that its residual is idempotent on every integer pair.

**Solution.** Keep the first coordinate and erase the second. The residual keeps only the second coordinate, so applying it twice does the same thing as applying it once. Its spectral norm is one. This finite calculation illustrates the complement in the previous construction.
-/

theorem rfUnseen (p : Int × Int) :
    rfOutside (1,0) = (0,0) ∧ rfOutside (0,1) = (0,1) ∧
    rfOutside (rfOutside p) = rfOutside p := by
  exact ⟨rfl,rfl,rfl⟩

/-!
## A different target

For Frobenius energy average the squared lengths instead of taking the largest length. In singular coordinates each value ‖Eg‖² is a sum of independent squared standard normals weighted by the squared singular values of E. Its expectation is F, the squared Frobenius norm. A squared standard normal has variance two, since integration by parts against the Gaussian density gives fourth moment three. Thus the variance of the average over m probes is

2 times the sum of fourth powers of singular values divided by m.

For nonzero E define r₂ = F² divided by that sum of fourth powers. Relative variance is 2/(mr₂). This effective count ranges from one to the rank by nonnegativity and Cauchy–Schwarz. A rank one error is the worst case. A flat error over many independent directions is comparatively easy to measure in Frobenius norm. This behavior is nearly the reverse of the problem encountered in spectral validation.

**Proposition 44.3 · Equal weights reduce relative variance.** For r equal nonzero squared singular values a, the effective count is r. Verify the identity after clearing the sum of their squares.

**Proof.** The total F is ra and the fourth-power sum is ra². Multiply the latter by r and commute the two inner factors. The quotient itself requires r and a positive.
-/

theorem rfEffective (r a : Nat) :
    (r*a)*(r*a) = r*(r*(a*a)) := by
  ac_rfl

/-!

**Exercise 44.4 · A variance budget.** For r₂ at least ten, how many probes suffice by Chebyshev's inequality to make a relative error of at least one fifth have probability at most one tenth? Give the least count justified by this particular comparison.

**Solution.** The bound is at most 2 times 25 divided by 10m. Requiring this at most one tenth gives m at least fifty. The estimate is conservative and depends on a lower bound for the effective count. With only the universal bound one, it would require five hundred.
-/

theorem rfVarianceBudget (m : Nat) :
    2*25*10 ≤ 10*m ↔ 50 ≤ m := by
  omega

/-!
## Equal energy in two very different blocks

Suppose one squared singular value equals one and a hundred others equal one hundredth each. Each block contributes one unit of Frobenius energy. Which block makes that energy difficult to estimate?

For the variance we square the weights again. The solitary direction contributes one, while the other hundred together contribute just one hundredth. Thus F = 2 and the sum of fourth powers is 101/100. The effective count is 400/101, slightly below four despite the 101 nonzero directions.

Keep the tolerance and risk in Exercise 44.4. The comparison requires 500 times the fourth power sum to be at most m times F². Here this becomes 505 ≤ 4m. At 126 probes the right side is 504. At 127 it is 508. The extra probe crosses the threshold for this particular guarantee. Treating the two blocks as equally noisy because their energies agree would miss the benefit of spreading the second unit across many directions.

# 45. Stopping on evidence

A program grows a basis by eight columns whenever a validation test fails. It records the first rank at which a tolerance appears to be met. A probability statement for a single fixed approximation does not immediately certify the recorded rank. We need to identify which choices were allowed to depend on each observation.

## A finite menu

Generate an ordered list of J approximations independently of the validation probes. The list can itself be random. For example fix a random sequence of training blocks, compute nested bases and regard the entire sequence of possible outputs as determined before any test, even if the program stops generating them after the first acceptance. Conditional on this sequence, Chapter 44 gives a miss probability at most α raised to −m for each output. By the union bound the probability of any invalid upper certificate is at most J times that number.

The same probes can be evaluated on this whole list. The failure events need not be independent across candidates. On the simultaneous success event the program can choose any index based on the observed values. In particular if it returns the first candidate whose upper bound is at most τ, the returned error is at most τ. If it reaches the end without accepting, the correct report is that no candidate was certified. It would be unjustified to claim none of the true errors met the tolerance.
-/

def rfCap (events : List Nat) := rfEnergy events

/-!

**Proposition 45.1 · Simultaneous budget.** If each candidate has a miss allowance at most a in units of a common probability denominator, the sum of the allowances is at most the number of candidates times a.

**Proof.** Start with zero for an empty list. On adjoining an event add at most a to the earlier bound. The probabilistic union estimate uses this sum even when the candidates share probes.
-/

theorem rfMenu (events : List Nat) (a : Nat)
    (h : ∀ x ∈ events, x ≤ a) :
    rfCap events ≤ events.length*a := by
  unfold rfCap
  induction events with
  | nil => simp [rfEnergy]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by
      intro y hy
      exact h y (by simp [hy]))
    rw [rfEnergy,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-!
## A genuinely adaptive sequence

Suppose the program uses the failed test directions to improve the next basis. The earlier fixed menu may no longer exist independently of the probes. At round j, starting at one, let the entire past determine the next candidate. Obtain a new independent batch, with enough vectors that its conditional miss probability is at most δ divided by two raised to j. The event that round j is reached is part of the past. Averaging the conditional estimate multiplied by this event indicator bounds the probability of a miss at that round by its allowance. Summing the geometric series controls the probability of any miss by δ even without a fixed horizon.

A stream can supply independent reserved probes ahead of time up to a finite resource limit. The controller must keep future probe responses hidden from every current decision. After the reserve is exhausted, obtaining new probes may require another pass or an explicit failure report. Replacing hidden reserve by the unused columns of a factor that was already inspected does not establish independence.

**Lemma 45.2 · Spending half the remainder.** In integer units choose a starting budget and let a round consume at most half of what is left. Define the next remainder by subtraction. Then accumulated spending plus the remainder stays equal to the initial amount and the next allowance fits.

**Proof.** Twice the expenditure is at most the old remainder, so the old remainder minus that expenditure is at least the expenditure. There is no truncation in the subtraction. Add the same amount to the accumulated spending that was subtracted from the remainder.
-/

theorem rfReserve (total spent left take : Nat)
    (e : spent+left = total) (h : 2*take ≤ left) :
    spent+take+(left-take) = total ∧ take ≤ left-take := by
  omega

/-!

**Exercise 45.3 · A fixed menu with a shared batch.** Budget a miss probability of at most one in ten thousand over 32 preselected candidates with α equal to ten. Find the smallest certified common batch size.

**Solution.** We need ten raised to m at least 320000. Five probes give only 100000 and six give a million. The same six stored response vectors suffice for all the candidates because their joint selection did not use validation data.
-/

theorem rfSharedBatch :
    10^5 < 32*10000 ∧ 32*10000 ≤ 10^6 := by
  decide

/-!
## A ledger with two risks

In a complete implementation there may be two distinct confidence statements. A sampling theorem can say that a basis of a certain size attains tolerance with probability at least 1−δ₁. A validation theorem can say that every reported upper bound is valid with probability at least 1−δ₂. Their simultaneous event has probability at least 1−δ₁−δ₂ without any extra independence. Even on that event a successful basis can fail a conservative validation test. A probability bound on returning a certificate requires control of how far the estimated upper bound may exceed the true norm.

Consider residuals whose nonzero singular values are all one. In a large rank r the squared norm of a response has mean r and variance 2r. Chebyshev gives probability at most 8/r that this squared length is below r/2. Thus the maximum test often reports a scale growing as the square root of r although the true spectral norm is one. A rule that stops on a threshold slightly above one can reject many accurate high rank residuals. This observation follows from the same variance formula that made such residuals easy for energy estimation.

## A final design problem

For a matrix of observations, three common tolerances answer different requests. A scientist may care about total unexplained energy. A solver may care about the spectral error relative to a positive shift. A downstream estimator may need angles between subspaces. No fixed number of probes gives an angular guarantee without additional gap information. In the positive streaming case an exact trace deficit may settle the energy question and even give a conservative bound on the spectral question. The arithmetic of Chapter 41 converts that bound into a condition estimate. A very large difference between the trace and spectral estimates can justify investing in a separate spectral test.

**Exercise 45.4 · A conservative stopping rule.** A positive residual has trace bounded above by twelve, and a solver uses a shift of two. A fresh spectral test supplies an upper bound five on an event of the stated confidence. Compare the two upper bounds on condition number. May the solver certify a target of four on that event?

**Solution.** The trace alone gives at most seven. The spectral test gives at most seven halves, which meets the target. This conclusion assumes the positive order and the fresh-test protocol. If the spectral test fails to certify, the deterministic trace estimate remains available.
-/

theorem rfCertifiedShift :
    2+12 = 7*2 ∧ 2+5 < 4*2 ∧ 2+12 > 4*2 := by
  decide

/-!
The quadratic measurement gᵀEᵀEg in Chapter 44 is the squared length of an error response and has mean tr(EᵀE). Many problems give direct access to a symmetric matrix by products, with its trace itself the objective. The distinction between an estimator, a confidence bound and a stopping rule will follow us into that setting.
-/

/-!
## When the menu factor is exact

Imagine n equally likely validation outcomes numbered from zero through n−1. Candidate i gives an invalid upper bound exactly on outcome i. Each candidate then has one bad outcome in n. The failure sets are disjoint and their union is the entire experiment.

Now give every candidate true error one. Let its reported upper bound be zero on its bad outcome and one everywhere else. At threshold zero exactly one candidate passes, and it always has true error above the threshold. Even the rule that takes the first passing candidate returns an invalid certificate on every run. The candidate list was fixed before validation.

This example explains why a report chosen after looking at the whole menu needs simultaneous control. For a single fixed index the exceptional set has size one. For the selected index it has size n. Both counts come from the same validation tape. The example describes the logic of the probability estimate without assuming a particular distribution of matrix probes.

# 46. A trace from a quadratic form

Suppose a symmetric matrix A is available only as a function sending v to Av. Querying every coordinate vector reveals every diagonal entry and hence the trace. It costs n products. Can one product measure something about all the diagonal entries simultaneously?

**Figure 46 · A sign census.** Two sign pairs point along each diagonal of the square. For a symmetric plane matrix, opposite probes return the same measurement.

## Isotropy is the essential identity

Draw a random column z with second moment E zzᵀ equal to the identity. This is the sense of isotropy used here. In particular the second moments exist. The scalar zᵀAz is the trace of Azzᵀ. Linearity of expectation gives E zᵀAz = tr A. The argument needs no independence between coordinates beyond the moment identity. The distribution must have that identity conditional on A if A itself is random. Sampling z first and then designing A around it invalidates the step.

With independent signs, each equally likely to be one or minus one, every diagonal term is measured exactly. Each off-diagonal term has expectation zero. In dimension two a symmetric matrix with diagonal a,d and off-diagonal b gives a+d+2b when the signs agree and a+d−2b when they disagree. Averaging over the four probes produces the trace even if A has a negative eigenvalue.
-/

def trProbe (a b d x y : Int) :=
  a*x*x + b*x*y + b*y*x + d*y*y

/-!

**Theorem 46.1 · An unbiased square.** For an arbitrary integral symmetric two by two matrix, the sum of the four sign measurements equals four times the trace.

**Proof.** The two agreeing probes give the same measurement. The disagreeing probes reverse the sign of both mixed terms. The diagonal terms survive all four choices. This checks the exact average after clearing its denominator.
-/

theorem trFour (a b d : Int) :
    trProbe a b d 1 1 + trProbe a b d 1 (-1) +
    trProbe a b d (-1) 1 + trProbe a b d (-1) (-1) =
      4*(a+d) := by
  simp [trProbe]; omega

/-!
## Isotropy without independent signs

Another possibility is to select a coordinate uniformly and scale its basis vector by the square root of n. The measurement is n times the corresponding diagonal entry. It is exact on constant diagonals. On a single nonzero diagonal entry most observations are zero. The expected value is still exact. A claim about the mean has left the question of reliability open.

**Exercise 46.2 · The two samplers trade places.** Compare the sign and coordinate estimators on the two matrices with diagonal pairs (2,0) and (1,1), with respective off-diagonal entries zero and one. Which is exact in each case?

**Solution.** On the first matrix signs always give two, while the coordinate measurements are four and zero. On the second matrix the coordinate estimator always gives two. The sign measurements are four and zero, each half the time. The two matrices have eigenvalues two and zero, so even the entire spectrum does not determine the relative merits of these samplers.
-/

theorem trTrade :
    trProbe 2 0 0 1 1 = 2 ∧ trProbe 2 0 0 1 (-1) = 2 ∧
    trProbe 1 1 1 1 1 = 4 ∧ trProbe 1 1 1 1 (-1) = 0 ∧
    (2*2,2*0) ≠ (2*1,2*1) := by
  decide

/-!
## An adversarial choice

For an observed n-dimensional sign vector z let P be zzᵀ divided by n. This is the orthogonal projector onto its span. The matrix I−P has trace n−1 and annihilates z. Testing this matrix with the original z gives zero every time. Drawing another independent sign restores conditional unbiasedness. This example will reappear as a failed stopping rule.

**Lemma 46.3 · A blind probe.** Take the two-dimensional sign vector (1,1). The integer matrix equal to twice the complementary projector gives a zero measurement on that vector and four on the orthogonal sign vector.

**Proof.** Its diagonal is (1,1) and its off-diagonal is −1. The equal-sign contribution cancels both diagonal entries. The other mixed sign adds two. The ordinary trace is two.
-/

theorem trBlind :
    trProbe 1 (-1) 1 1 1 = 0 ∧
    trProbe 1 (-1) 1 1 (-1) = 4 := by
  decide

/-!

**Exercise 46.4 · A nonsymmetric input.** Which portion of a real square matrix is visible in a quadratic measurement? Explain why estimating the trace of a nonsymmetric matrix is still possible.

**Solution.** A scalar is equal to its transpose. Thus zᵀAz equals zᵀAᵀz and hence the measurement of the symmetric part. A skew-symmetric matrix has zero diagonal and contributes zero. The trace of the symmetric part is the original trace. For the converse let Q(v) denote the observed scalar. The value Q(eᵢ) gives the diagonal entry at i. Subtract Q(eᵢ) and Q(eⱼ) from Q(eᵢ+eⱼ). The result is the sum of the two transposed entries. Dividing by two recovers their symmetric part. Thus two matrices give identical measurements on all vectors precisely when their symmetric parts coincide.

There is also a direct route to unbiasedness. Expand the reading as a double sum. On averaging, a diagonal term has multiplier one. Each off-diagonal term has multiplier zero because the second moment matrix is the identity. Trace.visible_iff proves the information statement. Trace.sign_trace constructs the fair sign average in every finite dimension and proves the trace formula even for a nonsymmetric input.
-/

theorem trSkew (b x y : Int) : b*x*y - b*y*x = 0 := by
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm x y]
  omega

/-!
# 47. The price of an off-diagonal entry

Write T for the sign measurement on a real symmetric A. Subtract the trace. The error is twice the sum over unordered index pairs i smaller than j of the entry Aᵢⱼ multiplied by zᵢzⱼ. This is an expansion into orthogonal functions on a finite probability space.

## A fourth moment without a tail bound

Two different pairs may share an index. Their product still has at least one coordinate occurring an odd number of times, so its expectation is zero. The product of a pair with itself is always one. Squaring the expansion and taking expectations leaves exactly four times the sum of the squares of the strictly upper triangular entries. Equivalently

Var T = 2(‖A‖²F − Σᵢ Aᵢᵢ²).

Here the F suffix indicates the Frobenius norm. The identity makes no positivity assumption. Four-wise independent balanced signs suffice for this calculation because no product involves more than four different coordinates.

The orthogonality can be seen without any independence language for the full sign cube. Flip one coordinate appearing with odd multiplicity. This pairs each term with another of equal magnitude and opposite sign. Sections 47.8–47.16 give the full proof on the cube. Sections 47.17–47.23 show exactly where the joint laws of four coordinates enter.
-/

def trErr3 (a b c x y : Int) := 2*(a*x + b*y + c*x*y)

/-!

**Lemma 47.1 · Three correlated characters.** On three independent signs, multiply the vector by its first sign to fix that coordinate at one. For off-diagonal entries a,b,c the four remaining errors have sum zero.

**Proof.** The other two coordinates are again a uniform pair of signs, since every reduced pair has two preimages. The three nonconstant factors x, y and xy each have two values of each sign.
-/

theorem trThree (a b c : Int) :
    trErr3 a b c 1 1 + trErr3 a b c 1 (-1) +
      trErr3 a b c (-1) 1 + trErr3 a b c (-1) (-1) = 0 := by
  simp [trErr3]; omega

/-!
## Pairwise independence is insufficient

Take independent signs x,y,z and append xyz. Even the law of every triple is uniform, as we check in Counterexample 47.23. In particular every pair is independent. But the product of all four is one. If the only nonzero upper entries of A are A₁₂ and A₃₄, both equal to one, the two supposedly separate characters are now identical. The trace estimate remains unbiased. Its variance doubles.

**Exercise 47.2 · The cost of a missing fourth moment.** Compute the variance for this matrix under fully independent signs and under the constrained signs.

**Solution.** The independent error is twice a sum of two independent signs. Its four equally likely underlying pairs give errors four, zero, zero and minus four. The mean square is eight. With the constraint the error is four times one sign and its square is always sixteen. This is exactly the missing mixed product in the second moment.
-/

theorem trFourth :
    (4 : Int)^2 + 0^2 + 0^2 + (-4)^2 = 4*8 ∧
    (4 : Int)^2 + (-4)^2 = 2*16 := by
  decide

/-!
## What changes with Gaussians?

For a standard normal vector, orthogonal invariance allows us to work in an eigenbasis. The measurement is a sum of independent squared standard normals weighted by the eigenvalues. A squared standard normal has mean one and variance two by its fourth moment three. Thus Gaussian variance is twice the squared Frobenius norm. Sections 47.24–47.31 establish the moment and matrix formulas. Corollary 47.32 identifies exactly how much the sign probe saves in the chosen coordinates.

For a nonzero positive semidefinite matrix, the sum of squared eigenvalues is at most the square of their sum. The difference consists of twice the sum of products of different eigenvalues. Nonnegativity is doing real work. The ratio of the trace squared to the squared Frobenius norm is an effective count of the eigenvalues contributing to the trace. Sections 47.33–47.35 prove the bounds on this count and relate it to the relative variance of a Gaussian reading.
-/

def trMass : List Nat → Nat
  | [] => 0
  | x :: xs => x*x + trMass xs

/-!

**Proposition 47.3 · A spectral budget.** For a finite list of nonnegative integer eigenvalue units, the sum of squares is bounded by the square of the sum.

**Proof.** Add one eigenvalue to the front of the list. The square of the total rises by its square and two nonnegative cross terms. The sum of squares rises only by its square. Induct on the list.
-/

theorem trPositive (xs : List Nat) : trMass xs ≤ xs.sum*xs.sum := by
  induction xs with
  | nil => simp [trMass]
  | cons a xs ih =>
    simp only [trMass,List.sum_cons,Nat.add_mul,Nat.mul_add]
    omega

/-!

**Exercise 47.4 · An ill-conditioned question.** For a symmetric matrix with zero diagonal and off-diagonal k, compare the trace and the error of a single sign measurement. Can a fixed relative tolerance express the typical uncertainty?

**Solution.** The trace is zero, yet every probe gives either 2k or −2k. A relative error requirement would force exact zero. This happens for every probe when k is zero and for none when k is nonzero. One can instead specify an absolute tolerance scaled by a known norm. Even a tiny nonzero trace near cancellation can make a relative guarantee expensive.
-/

theorem trZeroMean (k : Int) :
    trProbe 0 k 0 1 1 = 2*k ∧ trProbe 0 k 0 1 (-1) = -2*k := by
  simp [trProbe]; omega

def trSign (b : Bool) : ℤ := if b then -1 else 1

def trReduce (z : Bool × Bool × Bool) : Bool × Bool :=
  (z.1 ^^ z.2.1, z.1 ^^ z.2.2)

/-!

**Lemma 47.5 · Counting the fibres.** Under the uniform law on triples of signs, reduction by the first sign gives each pair probability one quarter. Its two coordinates and their product give the three original pair products.

**Proof.** Encode plus one by false and minus one by true. Multiplication of signs becomes exclusive or. Given a reduced pair, choose the first bit freely. Taking its exclusive or with each output bit then forces the remaining bits uniquely. There are two preimages among eight equiprobable triples. Multiplying the two reduced signs cancels the square of the first sign. The finite check below counts each fibre and tests all three identities on every triple.
-/

theorem trReduction :
    (∀ p : Bool × Bool,
      (Finset.univ.filter fun z => trReduce z = p).card = 2) ∧
    ∀ z : Bool × Bool × Bool,
      let p := trReduce z
      trSign p.1 = trSign z.1 * trSign z.2.1 ∧
      trSign p.2 = trSign z.1 * trSign z.2.2 ∧
      trSign p.1 * trSign p.2 =
        trSign z.2.1 * trSign z.2.2 := by
  decide

def trPairNoise (a b c d : Bool) : ℤ :=
  2 * (trSign a * trSign b + trSign c * trSign d)

/-!

**Proposition 47.6 · The two noise laws.** On the uniform cube of four signs the two-edge error in Exercise 47.2 has mean zero and variance eight. On the uniform cube of three signs with the fourth set to their product it has mean zero and variance sixteen.

**Proof.** Write the error as twice the sum of the first and last pair products. In the full cube each of the four possible pairs of products occurs four times. The linear sum cancels and the squared sum is eight times sixteen. In the constrained cube the two products agree. Four errors are four and four are minus four. Their squares sum to eight times sixteen again, now on eight outcomes. Division by each sample count gives the two variances because both means vanish. Lean sums the error functions on the original cubes before dividing.
-/

theorem trPairVariance :
    let full := (Finset.univ : Finset (Bool × Bool × Bool × Bool))
    let dep := (Finset.univ : Finset (Bool × Bool × Bool))
    let f := fun z : Bool × Bool × Bool × Bool =>
      trPairNoise z.1 z.2.1 z.2.2.1 z.2.2.2
    let g := fun z : Bool × Bool × Bool =>
      trPairNoise z.1 z.2.1 z.2.2 (z.1 ^^ z.2.1 ^^ z.2.2)
    full.card = 16 ∧ dep.card = 8 ∧
    (∑ z ∈ full, f z) = 0 ∧ (∑ z ∈ dep, g z) = 0 ∧
    (∑ z ∈ full, (f z)^2) = 16*8 ∧
    (∑ z ∈ dep, (g z)^2) = 8*16 := by
  decide

/-!

**Corollary 47.7 · A vanishing target.** For the real two by two matrix of Exercise 47.4 every sign probe meets a relative tolerance exactly when k is zero.

**Proof.** Its diagonal sums to zero. Expanding the quadratic form gives twice k times the product of the signs. The product has magnitude one. Multiplying any tolerance by the absolute trace gives zero, so the error must vanish. The proof splits the two independent sign choices explicitly. No probability assumption is needed for this pointwise argument.
-/

theorem trZeroRelative (k x y ε : ℝ)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    let t : ℝ := 0 + 0
    let q := x * (0*x + k*y) + y * (k*x + 0*y)
    t = 0 ∧ (q = 2*k ∨ q = -2*k) ∧
      (|q-t| ≤ ε * |t| ↔ k = 0) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [abs_nonpos_iff] <;> ring_nf <;> simp

section

variable {ι : Type} [LinearOrder ι]

noncomputable def trCoordinate (z : ι → Bool) (i : ι) : ℝ :=
  if z i then -1 else 1

noncomputable def trCharacter (z : ι → Bool) (p : ι × ι) : ℝ :=
  trCoordinate z p.1 * trCoordinate z p.2

def trToggle (k : ι) (z : ι → Bool) (i : ι) : Bool :=
  if i = k then !(z i) else z i

/-!

## Orthogonality in arbitrary finite dimension

The checks above explain the discrepancy in a four-coordinate example. Here is the full calculation with real entries. We encode a positive sign by false. For an ordered pair p we call the product of its two signs the character at p. We use only pairs with strictly increasing endpoints when indexing the off-diagonal entries.

**Lemma 47.8 · A single coordinate flip.** Toggling a bit is an involution. It changes the sign at that coordinate to its negative and fixes the signs at all other coordinates. The square of a pair character is one.

**Proof.** At the toggled coordinate each Boolean value becomes the other and then returns to its original state. All other bits remain unchanged. The two possible real signs are opposites and each squares to one. The square of their product is therefore one, even when the indices coincide.
-/

theorem trToggleRules (k : ι) (z : ι → Bool) :
    trToggle k (trToggle k z) = z ∧
    trCoordinate (trToggle k z) k = -trCoordinate z k ∧
    (∀ i, i ≠ k →
      trCoordinate (trToggle k z) i = trCoordinate z i) ∧
    ∀ p : ι × ι, (trCharacter z p)^2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    by_cases h : i = k <;> simp [trToggle, h]
  · cases h : z k <;> simp [trCoordinate, trToggle, h]
  · intro i hi
    simp [trToggle, trCoordinate, hi]
  · have unit (i : ι) : (trCoordinate z i)^2 = 1 := by
      cases h : z i <;> simp [trCoordinate, h]
    intro p
    rw [trCharacter, mul_pow, unit, unit, one_mul]

/-!

**Lemma 47.9 · Choosing the unpaired endpoint.** Given two distinct increasing pairs, there is a coordinate whose flip negates their character product at every vertex.

**Proof.** Compare their smaller endpoints. If these differ, the smaller of the two belongs to just one pair, since the other pair starts strictly later. If they agree, choose the larger endpoint of the first pair. It differs from both endpoints of the second. In every case exactly one of the four factors changes sign by Lemma 47.8.
-/

theorem trOddEndpoint (p q : ι × ι) (hp : p.1 < p.2)
    (hq : q.1 < q.2) (hne : p ≠ q) :
    ∃ k, ∀ z : ι → Bool,
      trCharacter (trToggle k z) p *
        trCharacter (trToggle k z) q =
      -(trCharacter z p * trCharacter z q) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · refine ⟨p.1, fun z => ?_⟩
    obtain ⟨_, a, b, _⟩ := trToggleRules p.1 z
    simp only [trCharacter, a, b _ hp.ne', b _ h.ne',
      b _ (h.trans hq).ne', neg_mul]
  · have d : q.2 ≠ p.2 := fun e => hne (Prod.ext h e.symm)
    have l : q.1 < p.2 := h ▸ hp
    refine ⟨p.2, fun z => ?_⟩
    obtain ⟨_, a, b, _⟩ := trToggleRules p.2 z
    simp only [trCharacter, a, b _ hp.ne, b _ l.ne, b _ d,
      mul_neg, neg_mul]
  · refine ⟨q.1, fun z => ?_⟩
    obtain ⟨_, a, b, _⟩ := trToggleRules q.1 z
    simp only [trCharacter, a, b _ hq.ne', b _ h.ne',
      b _ (h.trans hp).ne', neg_mul, mul_neg]

variable [Fintype ι]

/-!

**Lemma 47.10 · Cancellation on the cube.** If flipping a fixed coordinate changes the sign of a real function at every vertex of the sign cube, its sum over the cube is zero.

**Proof.** The flip is a permutation, since by Lemma 47.8 it is its own inverse. Reindexing leaves the sum unchanged. The sign change also makes the reindexed sum the negative of the original. A real number equal to its negative is zero.
-/

theorem trCancelFlip (k : ι) (f : (ι → Bool) → ℝ)
    (odd : ∀ z, f (trToggle k z) = -f z) :
    ∑ z, f z = 0 := by
  have inv : Function.Involutive (trToggle k) :=
    fun z => (trToggleRules k z).1
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨trToggle k, trToggle k, inv, inv⟩
  have h : (∑ z, f (trToggle k z)) = ∑ z, f z :=
    Equiv.sum_comp e f
  simp only [odd, Finset.sum_neg_distrib] at h
  linarith

/-!

**Theorem 47.11 · Orthogonality with a common scale.** Each increasing pair has character sum zero. The sum of the product of the characters of two increasing pairs is zero for distinct pairs and is the size of the cube for equal pairs.

**Proof.** Flip the smaller endpoint to negate a single character. For two different pairs use Lemma 47.9 to choose the flip. In both cases Lemma 47.10 gives zero. For equal pairs use the square identity of Lemma 47.8 and sum one over the vertices. Keeping the common factor avoids any division until the last step of the variance calculation.
-/

theorem trCubeOrthogonal (p q : ι × ι) (hp : p.1 < p.2)
    (hq : q.1 < q.2) :
    (∑ z : ι → Bool, trCharacter z p) = 0 ∧
    (∑ z : ι → Bool, trCharacter z p * trCharacter z q) =
      if p = q then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  constructor
  · apply trCancelFlip p.1
    intro z
    obtain ⟨_, a, b, _⟩ := trToggleRules p.1 z
    simp only [trCharacter, a, b _ hp.ne', neg_mul]
  · by_cases h : p = q
    · subst q
      rw [ite_eq_left rfl]
      have one (z : ι → Bool) :
          trCharacter z p * trCharacter z p = 1 := by
        rw [← sq]
        exact (trToggleRules p.1 z).2.2.2 p
      simp only [one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ := trOddEndpoint p q hp hq h
      exact trCancelFlip k _ hk

end

section

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-!

## A weighted sum of characters

Let S be any finite set of increasing pairs and let a attach a real weight to each pair. A set of pairs counts each position only once. A missing position has no effect, just as if its coefficient were zero.

**Proposition 47.12 · No drift from the off-diagonal.** The sum over the sign cube of the weighted character sum is zero.

**Proof.** Swap the finite sums. For each pair pull its fixed weight outside the sum over vertices. The remaining character sum vanishes by Theorem 47.11. This also handles an empty set of pairs.
-/

theorem trNoDrift (S : Finset (ι × ι)) (a : ι × ι → ℝ)
    (ord : ∀ p ∈ S, p.1 < p.2) :
    (∑ z : ι → Bool, ∑ p ∈ S, a p * trCharacter z p) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := (trCubeOrthogonal p p (ord p hp) (ord p hp)).1
  rw [← Finset.mul_sum, h, mul_zero]

/-!

**Theorem 47.13 · Summing the cross terms.** For the same weights and pairs, the sum of the squares of the weighted character sum over all vertices is the size of the cube times the sum of the squared weights.

**Proof.** Write the square as a product of two identical sums and distribute. Fix p from the first sum and q from the second. The two weights are constant in the sum over vertices. After taking them out, Theorem 47.11 leaves zero unless q equals p. In the equal case we get the size of the cube multiplied by the square of the weight at p. Sum these surviving terms over p. No step requires the weights to be nonnegative.
-/

theorem trCubeEnergy (S : Finset (ι × ι)) (a : ι × ι → ℝ)
    (ord : ∀ p ∈ S, p.1 < p.2) :
    (∑ z : ι → Bool, (∑ p ∈ S, a p * trCharacter z p)^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ p ∈ S, (a p)^2 := by
  let N : ℝ := Fintype.card (ι → Bool)
  let f := fun (z : ι → Bool) p => a p * trCharacter z p
  have pair (p : ι × ι) (hp : p ∈ S) (q : ι × ι) (hq : q ∈ S) :
      (∑ z, f z p * f z q) =
      if p = q then N * (a p)^2 else 0 := by
    change (∑ z, a p * trCharacter z p *
      (a q * trCharacter z q)) = _
    simp_rw [mul_mul_mul_comm (a p) _ (a q)]
    rw [← Finset.mul_sum, (trCubeOrthogonal p q
      (ord p hp) (ord q hq)).2]
    by_cases h : p = q
    · subst q
      rw [ite_eq_left rfl, ite_eq_left rfl, sq, mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have row (p : ι × ι) (hp : p ∈ S) :
      (∑ z, f z p * ∑ q ∈ S, f z q) = N * (a p)^2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ q ∈ S, if p = q then N * (a p)^2 else 0 :=
        Finset.sum_congr rfl (pair p hp)
      _ = _ := by simp [hp]
  change (∑ z, (∑ p ∈ S, f z p)^2) = N * _
  simp_rw [sq, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by
    simpa only [sq] using row p hp

end

section

def trUpper (ι : Type) [LinearOrder ι] [Fintype ι] :
    Finset (ι × ι) :=
  Finset.univ.filter fun p => p.1 < p.2

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-!

## Returning to the entries of the matrix

**Lemma 47.14 · Summing a symmetric table.** The sum of all entries of a real symmetric table equals its diagonal sum plus twice the sum over the strictly upper triangle.

**Proof.** Split each summand into three terms according to whether its row index equals, precedes or follows its column index. Only a single term contributes. The equality part counts each diagonal entry once. Exchanging the order of the two finite sums and using symmetry turns the last part into another copy of the strictly upper triangle.
-/

theorem trSplitTable (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j) = (∑ i, A i i) +
      2 * ∑ p ∈ trUpper ι, A p.1 p.2 := by
  let t (i j : ι) := if i < j then A i j else 0
  have split (i j : ι) :
      A i j = (if i = j then A i i else 0) +
        t i j + t j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [t, h, h.ne, h.not_gt]
    · subst j
      simp [t]
    · simp [t, h, h.ne', h.not_gt, sym i j]
  have upper : (∑ p ∈ trUpper ι, A p.1 p.2) =
      ∑ i, ∑ j, t i j := by
    rw [trUpper, Finset.sum_filter, Fintype.sum_prod_type]
  have rev : (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j :=
    Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, ((if i = j then A i i else 0) +
        t i j + t j i) :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => split i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, rev, upper]
      ring

noncomputable def trRealProbe (A : ι → ι → ℝ) (z : ι → Bool) :=
  ∑ i, ∑ j, A i j * trCharacter z (i,j)

/-!

**Theorem 47.15 · The centered quadratic reading.** Subtract the trace from the quadratic reading of a sign vector on a real symmetric matrix. The result is twice the weighted character sum on the strictly upper triangle, with weights given by the corresponding matrix entries.

**Proof.** Apply Lemma 47.14 to the table obtained by multiplying each entry by the two signs at its indices. The table stays symmetric because exchanging the factors in the sign product leaves it unchanged. Each diagonal entry is multiplied by the square of a sign and is therefore unchanged. Subtract that diagonal sum.
-/

theorem trRealDeviation (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) (z : ι → Bool) :
    trRealProbe A z - (∑ i, A i i) =
      2 * ∑ p ∈ trUpper ι, A p.1 p.2 * trCharacter z p := by
  let B i j := A i j * trCharacter z (i,j)
  have s (i j) : B i j = B j i := by
    change A i j * (trCoordinate z i * trCoordinate z j) =
      A j i * (trCoordinate z j * trCoordinate z i)
    rw [sym i j, mul_comm (trCoordinate z i)]
  have d (i : ι) : B i i = A i i := by
    cases h : z i <;> simp [B, trCharacter, trCoordinate, h]
  change (∑ i, ∑ j, B i j) - _ = _
  rw [trSplitTable B s]
  simp only [d, add_sub_cancel_left]
  rfl

/-!

**Theorem 47.16 · The sign variance formula.** For a real symmetric matrix the average reading over the full sign cube equals the trace. The average squared error equals twice the difference between the sum of all squared entries and the sum of the squared diagonal entries.

**Proof.** Sum Theorem 47.15 over the cube. Proposition 47.12 makes the error sum zero. Since the cube contains at least the all-positive vertex, division by its size recovers the trace as the average. For the second assertion square Theorem 47.15 before summing. Theorem 47.13 gives four times the cube size times the upper sum of squared entries. Apply Lemma 47.14 to the entrywise squares. Twice their upper sum equals the sum of all squares less the diagonal squares. Dividing by the cube size finishes the calculation. This argument also applies in dimension zero.
-/

theorem trRealSignVariance (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    let N : ℝ := Fintype.card (ι → Bool)
    let T := ∑ i, A i i
    (∑ z, trRealProbe A z) / N = T ∧
    (∑ z, (trRealProbe A z - T)^2) / N =
      2 * ((∑ i, ∑ j, (A i j)^2) - ∑ i, (A i i)^2) := by
  intro N T
  have pos : 0 < N := by
    unfold N
    exact_mod_cast Fintype.card_pos
  let S := trUpper ι
  let a := fun p : ι × ι => A p.1 p.2
  have ord (p) (hp : p ∈ S) : p.1 < p.2 :=
    (Finset.mem_filter.mp hp).2
  have shift (z : ι → Bool) :
      trRealProbe A z - T =
        2 * ∑ p ∈ S, a p * trCharacter z p :=
    trRealDeviation A sym z
  constructor
  · have h : (∑ z, (trRealProbe A z - T)) =
        ∑ z, 2 * ∑ p ∈ S, a p * trCharacter z p :=
      Finset.sum_congr rfl fun z _ => shift z
    rw [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      trNoDrift S a ord, mul_zero] at h
    apply (div_eq_iff pos.ne').mpr
    rw [mul_comm]
    exact sub_eq_zero.mp h
  · have upper :
        (∑ i, ∑ j, (A i j)^2) = (∑ i, (A i i)^2) +
          2 * ∑ p ∈ S, (a p)^2 :=
      trSplitTable (fun i j => (A i j)^2)
        (fun i j => congrArg (fun x : ℝ => x^2) (sym i j))
    apply (div_eq_iff pos.ne').mpr
    simp_rw [shift, mul_pow]
    rw [← Finset.mul_sum, trCubeEnergy S a ord, upper]
    unfold N
    ring

end

section

/-!

## How much randomness does the calculation use?

The last proof averages over every sign vector. Suppose instead that a generator draws a seed and returns a vector. Several seeds may give the same answer. To compare the two experiments, we group seeds by what is visible at a small set of coordinates.

**Lemma 47.17 · Grouping by an observation.** Let each outcome of a finite experiment have weight w. Observe a finite label b and score the observation by f. The weighted sum of scores equals the sum over labels of their total weights times their scores.

**Proof.** Split the term for each outcome across all labels. Give it weight zero in every column except its own and its original weight there. The row sum is thus the original contribution. Exchange the sums. Each column has one common score, which factors out. An impossible label has a column of zeros.
-/

theorem trByLabel {Ω B : Type} [Fintype Ω] [Fintype B]
    [DecidableEq B] (w : Ω → ℝ) (v : Ω → B) (f : B → ℝ) :
    (∑ o, w o * f (v o)) =
      ∑ b, (∑ o, if v o = b then w o else 0) * f b := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simp [ite_mul]

variable {ι Ω : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]

def trLook (S : Finset ι) (z : ι → Bool) : S → Bool :=
  fun i => z i

def trFourFair (w : Ω → ℝ) (x : Ω → ι → Bool) : Prop :=
  ∀ S : Finset ι, S.card ≤ 4 → ∀ u : S → Bool,
    (∑ o, if trLook S (x o) = u then w o else 0) =
      (∑ z, if trLook S z = u then (1 : ℝ) else 0) /
        (Fintype.card (ι → Bool) : ℝ)

def trAgrees (w : Ω → ℝ) (x : Ω → ι → Bool)
    (f : (ι → Bool) → ℝ) : Prop :=
  (∑ o, w o * f (x o)) =
    (∑ z, f z) / (Fintype.card (ι → Bool) : ℝ)

/-!

The observation at a coordinate set S is the restriction of a bit vector to S. In the probability interpretation the seed weights are nonnegative and total one. Call a generator *four-wise fair* when each pattern on any set of at most four coordinates has the same mass as under the uniform cube. This is the joint-law definition of balanced four-wise independence. We allow repeated output vectors.

**Proposition 47.18 · Transfer of a local score.** Suppose a generator is four-wise fair. If the score f of a vector is unchanged whenever two vectors agree on a fixed set S of at most four coordinates, its weighted sum agrees with its uniform mean on the cube.

**Proof.** Extend each pattern on S by setting the unseen bits to false. Score the extension. Every original vector has the score of the extension of its restriction because the two agree on S. Apply Lemma 47.17 first to seeds with their weights and then to cube vertices with unit weights. After division by the cube size the second sum has the same coefficient for each pattern as the first, by the hypothesis. This argument needs only the pattern equations, so the algebra works even for signed weights satisfying them.
-/

theorem trLocalScore (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (S : Finset ι) (size : S.card ≤ 4)
    (f : (ι → Bool) → ℝ)
    (locality : ∀ u v : ι → Bool,
      (∀ i ∈ S, u i = v i) → f u = f v) :
    trAgrees w x f := by
  let extend (b : S → Bool) (i : ι) :=
    if h : i ∈ S then b ⟨i, h⟩ else false
  let g (b : S → Bool) := f (extend b)
  have agree (z : ι → Bool) : f z = g (trLook S z) := by
    apply locality
    intro i hi
    simp [extend, hi, trLook]
  let N : ℝ := Fintype.card (ι → Bool)
  unfold trAgrees
  calc
    _ = ∑ o, w o * g (trLook S (x o)) := by
      exact Finset.sum_congr rfl fun o _ =>
        congrArg (w o * ·) (agree (x o))
    _ = (∑ z, (1 : ℝ) * g (trLook S z)) / N := by
      rw [trByLabel w (fun o => trLook S (x o)) g,
        trByLabel (fun _ => 1) (trLook S) g, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      rw [fair S size b, div_mul_eq_mul_div]
    _ = _ := by
      simp only [N, one_mul, ← agree]

end

section

variable {ι Ω : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]

/-!

**Lemma 47.19 · Adding scores.** If the seed experiment and the uniform cube agree on the mean of each score in a finite list indexed by a finite set K, they agree on the mean of the sum.

**Proof.** Distribute each seed weight over the scores. Interchange the outcome and score sums. Replace the weighted sum at each score by its mean on the cube, move the common denominator outside the sum and interchange sums again. The set K may be empty.
-/

theorem trAddScores {κ : Type} (w : Ω → ℝ)
    (x : Ω → ι → Bool) (K : Finset κ)
    (g : κ → (ι → Bool) → ℝ)
    (ok : ∀ k ∈ K, trAgrees w x (g k)) :
    trAgrees w x (fun z => ∑ k ∈ K, g k z) := by
  unfold trAgrees at *
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
    (t := K), Finset.sum_div]
  exact Finset.sum_congr rfl ok

/-!

**Theorem 47.20 · Why two moments ask for four bits.** Give each pair in a finite set of ordered pairs a score depending only on the two indicated bits. For a four-wise fair generator the mean of the sum of scores, and the mean of its square, equal the respective means on the cube. An index may be repeated in a pair or shared between pairs.

**Proof.** For the mean, the two endpoints form a set of size at most two, so apply Proposition 47.18 term by term and use Lemma 47.19. For the second moment expand the square as a double sum. A product of the scores at p and q is determined by their four endpoints. Repetition only reduces the number of bits required. Transfer that product, then apply the addition lemma to each row and to the outer sum. There is no assumption of independence between scores.
-/

theorem trTwoScores (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (K : Finset (ι × ι))
    (g : ι × ι → (ι → Bool) → ℝ)
    (loc : ∀ (p : ι × ι) (u v : ι → Bool),
      u p.1 = v p.1 → u p.2 = v p.2 →
      g p u = g p v) :
    trAgrees w x (fun z => ∑ p ∈ K, g p z) ∧
    trAgrees w x (fun z => (∑ p ∈ K, g p z)^2) := by
  have two (i j : ι) : ({i,j} : Finset ι).card ≤ 2 :=
    (Finset.card_insert_le i {j}).trans (by simp)
  have four (i j k l : ι) :
      ({i,j,k,l} : Finset ι).card ≤ 4 :=
    (Finset.card_insert_le i {j,k,l}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le j {k,l}).trans
        (Nat.add_le_add_right (two k l) 1)) 1)
  constructor
  · apply trAddScores w x K g
    intro p _
    apply trLocalScore w x fair _ ((two p.1 p.2).trans (by decide))
    intro u v h
    exact loc p u v (h _ (by simp)) (h _ (by simp))
  · simp_rw [sq, Finset.sum_mul_sum]
    apply trAddScores w x K
      (fun p z => ∑ q ∈ K, g p z * g q z)
    intro p _
    apply trAddScores w x K (fun q z => g p z * g q z)
    intro q _
    apply trLocalScore w x fair _ (four p.1 p.2 q.1 q.2)
    intro u v h
    rw [loc p u v (h _ (by simp)) (h _ (by simp)),
      loc q u v (h _ (by simp)) (h _ (by simp))]

end

section

variable {ι Ω : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]

/-!

**Theorem 47.21 · Trace estimation with four-wise signs.** For every real symmetric matrix a four-wise fair generator has weighted mean reading equal to the trace and weighted mean squared error equal to twice the sum of squares of the entries outside the diagonal.

**Proof.** For the mean, score every ordered pair by its matrix entry times its two signs. This includes the diagonal. Their total is the reading, and each summand sees only the two indicated bits. For the squared error, restrict to increasing pairs and double each score. Their total is the error by Theorem 47.15. Theorem 47.20 transfers the first moment of the first sum and the second moment of the second sum to the uniform cube. Apply Theorem 47.16 to both. The diagonal must be removed before squaring the error because its contribution is deterministic.
-/

theorem trFourVariance (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    let T := ∑ i, A i i
    (∑ o, w o * trRealProbe A (x o)) = T ∧
    (∑ o, w o * (trRealProbe A (x o) - T)^2) =
      2 * ((∑ i, ∑ j, (A i j)^2) - ∑ i, (A i i)^2) := by
  intro T
  let g (p : ι × ι) (z : ι → Bool) :=
    A p.1 p.2 * trCharacter z p
  have loc (p : ι × ι) (u v : ι → Bool)
      (a : u p.1 = v p.1) (b : u p.2 = v p.2) :
      g p u = g p v := by
    simp only [g, trCharacter, trCoordinate, a, b]
  obtain ⟨m, s⟩ := trRealSignVariance A sym
  constructor
  · have mean := (trTwoScores w x fair Finset.univ g loc).1
    have e (z : ι → Bool) : (∑ p, g p z) = trRealProbe A z :=
      Fintype.sum_prod_type _
    simp only [trAgrees, e] at mean
    exact mean.trans m
  · have sqr := (trTwoScores w x fair (trUpper ι)
        (fun p z => 2 * g p z)
        (fun p u v a b => congrArg (2 * ·) (loc p u v a b))).2
    have e (z : ι → Bool) :
        (∑ p ∈ trUpper ι, 2 * g p z) = trRealProbe A z - T := by
      rw [← Finset.mul_sum]
      exact (trRealDeviation A sym z).symm
    simp only [trAgrees, e] at sqr
    exact sqr.trans s

end

section

/-!

**Corollary 47.22 · The empty observation.** The pattern equations already force the weights to sum to one, even in dimension zero.

**Proof.** Score every vertex by one. This requires no coordinates. Proposition 47.18 equates the sum of seed weights with the number of cube vertices divided by itself. The all-false assignment exists for every index type, including the empty type, so the divisor is positive.
-/

theorem trWeightsTotal {ι Ω : Type} [LinearOrder ι]
    [Fintype ι] [Fintype Ω] (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) : ∑ o, w o = 1 := by
  have h := trLocalScore w x fair ∅ (by simp)
    (fun _ => 1) (fun _ _ _ => rfl)
  have pos : 0 < (Fintype.card (ι → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simpa only [trAgrees, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, div_self pos.ne'] using h

/-!

**Counterexample 47.23 · Even three bits can mislead.** For the three-bit generator of Proposition 47.6, every choice of three distinct output coordinates is uniform on the eight triples. Yet the four outputs are dependent.

**Proof.** Write the free input bits as a, b and c. The fourth is their exclusive or. Prescribing the first three bits specifies the seed immediately. If the fourth bit is given and one free bit is hidden, the hidden bit is the exclusive or of the three prescribed values. In either case each triple has exactly one preimage. The exclusive or of all four outputs is always false, so no odd pattern occurs. The four independent signs would assign positive probability to such patterns. The two variances computed in Proposition 47.6 therefore separate the two laws even though they agree on every triple.
-/

theorem trTripleFaces :
    let seeds := (Finset.univ : Finset (Bool × Bool × Bool))
    let d := fun z : Bool × Bool × Bool =>
      z.1 ^^ z.2.1 ^^ z.2.2
    (∀ p : Bool × Bool × Bool,
      (seeds.filter fun z => z = p).card = 1 ∧
      (seeds.filter fun z => (z.1,z.2.1,d z) = p).card = 1 ∧
      (seeds.filter fun z => (z.1,z.2.2,d z) = p).card = 1 ∧
      (seeds.filter fun z => (z.2.1,z.2.2,d z) = p).card = 1) ∧
    ∀ z ∈ seeds, (z.1 ^^ z.2.1 ^^ z.2.2 ^^ d z) = false := by
  decide

end

section

/-!

## The diagonal cost of a Gaussian probe

A sign square is constant. A Gaussian square fluctuates, so even a diagonal matrix can give a noisy reading. We first compute the fluctuation in a single coordinate.

**Lemma 47.24 · Differentiating the normal transform.** Let M(t) be the exponential of half the square of t. Its second derivative at zero is one and its fourth derivative at zero is three.

**Proof.** By the chain rule the first derivative is t times M(t). Applying the product rule successively gives the factors 1 + t² and 3t + t³ multiplying M(t) in the second and third derivatives. At zero the last polynomial vanishes, its derivative is three and M(0) is one. Thus the fourth derivative there is three. The second derivative follows by evaluating the first polynomial at zero.
-/

theorem trNormalDerivatives :
    let M := fun t : ℝ => Real.exp (t^2/2)
    iteratedDeriv 2 M 0 = 1 ∧ iteratedDeriv 4 M 0 = 3 := by
  intro M
  have d (t : ℝ) : HasDerivAt M (t * M t) t := by
    have h := (((hasDerivAt_id' t).pow 2).div_const 2).exp
    convert h using 1
    dsimp [M]
    ring
  have a : deriv M = fun t => t * M t := by
    exact funext fun t => (d t).deriv
  have b : iteratedDeriv 2 M = fun t => (1+t^2)*M t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, a]
    funext t
    refine ((hasDerivAt_id' t).mul (d t)).deriv.trans ?_
    ring
  have c : iteratedDeriv 3 M = fun t => (3*t+t^3)*M t := by
    rw [iteratedDeriv_succ, b]
    funext t
    have h := ((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)
    refine (h.mul (d t)).deriv.trans ?_
    norm_num [Pi.pow_apply]
    ring
  constructor
  · rw [b]
    simp [M]
  · rw [iteratedDeriv_succ, c]
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul 3).add
      ((hasDerivAt_id' (0 : ℝ)).pow 3)
    refine (h.mul (d 0)).deriv.trans ?_
    norm_num [Pi.pow_apply, Pi.add_apply, M]

/-!

**Theorem 47.25 · Two moments of one standard normal.** Under the real normal law of mean zero and variance one, the second moment is one and the fourth is three.

**Proof.** Complete the square in the density multiplied by exp(tx). The exponent tx − x²/2 is t²/2 − (x−t)²/2. The translated normal density integrates to one. Thus the moment generating function is M from Lemma 47.24 and is finite on the entire real line. The differentiation theorem for moment generating functions applies at zero, an interior point of this domain. Each derivative there of order k integrates the kth power. Insert the second and fourth derivatives from the lemma.
-/

theorem trNormalMoments :
    (∫ x, x^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x, x^4 ∂gaussianReal 0 1) = 3 := by
  let μ := gaussianReal 0 1
  let M := fun t : ℝ => Real.exp (t^2/2)
  have h : (0 : ℝ) ∈ interior
      (integrableExpSet (fun x : ℝ => x) μ) := by
    simp [μ]
  have mg : mgf (fun x : ℝ => x) μ = M := by
    rw [mgf_fun_id_gaussianReal]
    simp [M]
  have d (n : ℕ) :
      iteratedDeriv n M 0 = ∫ x, x^n ∂μ := by
    rw [← mg]
    exact iteratedDeriv_mgf_zero h n
  exact ⟨(d 2).symm.trans trNormalDerivatives.1,
    (d 4).symm.trans trNormalDerivatives.2⟩

/-!

**Corollary 47.26 · The variance of a squared normal.** The square of a standard normal is square integrable and has variance two.

**Proof.** Finiteness of the transform around zero gives integrability of the fourth power. That power is the square of the squared coordinate. Its mean is three, and the mean of the squared coordinate is one. Subtract the square of the latter from the former.
-/

theorem trNormalSquare :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) ∧
    variance (fun x : ℝ => x^2) (gaussianReal 0 1) = 2 := by
  let μ := gaussianReal 0 1
  have h : (0 : ℝ) ∈ interior
      (integrableExpSet (fun x : ℝ => x) μ) := by
    simp [μ]
  have reduce (x : ℝ) : (x^2)^2 = x^4 := by ring
  have sq : MemLp (fun x : ℝ => x^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (by fun_prop : Measurable (fun x : ℝ => x^2)
      ).aestronglyMeasurable).mpr
    simp_rw [reduce]
    exact integrable_pow_of_mem_interior_integrableExpSet h 4
  refine ⟨sq, ?_⟩
  rw [variance_eq_sub sq]
  change (∫ x, (x^2)^2 ∂gaussianReal 0 1) -
      (∫ x, x^2 ∂gaussianReal 0 1)^2 = 2
  simp_rw [reduce]
  rw [trNormalMoments.1, trNormalMoments.2]
  norm_num

end

section

variable {ι : Type} [Fintype ι]

/-!

**Theorem 47.27 · Gaussian readings in diagonal coordinates.** Take independent standard normal variables indexed by a finite set. Multiply their squares by arbitrary fixed real numbers and add. The resulting reading has mean the sum of the weights and variance twice the sum of their squares.

**Proof.** Each summand is square integrable by Corollary 47.26. Its mean is the weight by Theorem 47.25. Its variance is two times the square of that weight because centering commutes with fixed scaling. Each summand is a measurable function of one coordinate. The distinct coordinates of the product law are independent. Their transformed values are therefore independent too, so every mixed covariance vanishes. Sum the individual means and variances. Zero or negative weights are allowed.
-/

theorem trGaussianSpectrum (a : ι → ℝ) :
    let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let T := fun x : ι → ℝ => ∑ i, a i * (x i)^2
    (∫ x, T x ∂μ) = ∑ i, a i ∧
    variance T μ = 2 * ∑ i, (a i)^2 := by
  intro μ T
  let law := fun _ : ι => gaussianReal 0 1
  let f := fun (i : ι) (x : ℝ) => a i * x^2
  have sq (i : ι) : MemLp (f i) 2 (law i) :=
    trNormalSquare.1.const_mul (a i)
  have each (i : ι) : Integrable
      (fun x : ι → ℝ => f i (x i)) μ :=
    ((sq i).comp_measurePreserving
      (measurePreserving_eval law i)).integrable (by norm_num)
  constructor
  · change (∫ x, ∑ i, f i (x i) ∂μ) = _
    rw [integral_finsetSum _ (fun i _ => each i)]
    apply Finset.sum_congr rfl
    intro i _
    have ev := measurePreserving_eval law i
    have pull := integral_map ev.aemeasurable (f := f i)
      (by rw [ev.map_eq]; exact (sq i).aestronglyMeasurable)
    rw [ev.map_eq] at pull
    refine pull.symm.trans ?_
    change (∫ y, a i * y^2 ∂gaussianReal 0 1) = _
    rw [integral_const_mul, trNormalMoments.1, mul_one]
  · have eq : T = ∑ i, fun x : ι → ℝ => f i (x i) := by
      funext x
      rw [Finset.sum_apply]
    rw [eq, variance_sum_pi sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change variance (fun y : ℝ => a i * y^2)
      (gaussianReal 0 1) = _
    rw [variance_const_mul, trNormalSquare.2, mul_comm]

/-!

**Theorem 47.28 · Moving back to the original space.** Suppose a measurable real reading has the diagonal form of Theorem 47.27 in an orthonormal basis of a finite dimensional real inner product space. Its mean and variance under the standard Gaussian law are the same spectral sums.

**Proof.** Draw independent standard normal coordinates and form their linear combination of the basis vectors. This vector has standard Gaussian law. Indeed each linear functional on it is a sum of independent centered normals, with variance the sum of the squares of its values on the basis. By Parseval this is the squared norm of the functional. This is the basis invariance property of the standard Gaussian. Pull back the integral and the variance along this map. The given expression for the reading in the chosen basis is precisely the weighted sum of squares in Theorem 47.27.
-/

theorem trGaussianBasis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ)
    (Q : E → ℝ) (meas : Measurable Q)
    (diag : ∀ x : ι → ℝ, Q (∑ i, x i • b i) =
      ∑ i, a i * (x i)^2) :
    (∫ y, Q y ∂stdGaussian E) = ∑ i, a i ∧
    variance Q (stdGaussian E) = 2 * ∑ i, (a i)^2 := by
  let U := fun x : ι → ℝ => ∑ i, x i • b i
  have hm : Measurable U :=
    Finset.measurable_sum _ (fun _ _ => by fun_prop)
  have eq : Q ∘ U = fun x => ∑ i, a i * (x i)^2 :=
    funext diag
  have h := trGaussianSpectrum a
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  constructor
  · rw [integral_map hm.aemeasurable
      meas.aestronglyMeasurable]
    change (∫ x, (Q ∘ U) x ∂Measure.pi
      (fun _ : ι => gaussianReal 0 1)) = _
    rw [eq]
    exact h.1
  · rw [variance_map meas.aemeasurable hm.aemeasurable, eq]
    exact h.2

end

section

open Matrix Unitary
open scoped InnerProductSpace Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-!

## Returning from the spectrum to a matrix

**Lemma 47.29 · The quadratic reading in eigenvector coordinates.** Let A be real symmetric. Write a vector as a linear combination of the vectors in an orthonormal eigenbasis of A. Its quadratic reading is the sum of the eigenvalues times the squares of the corresponding coefficients.

**Proof.** Denote the basis vectors by bᵢ and the coefficients by xᵢ. By the spectral theorem we can take the bᵢ orthonormal and A bᵢ equal to λᵢ bᵢ. Linearity sends the combination to one with coefficients λᵢ xᵢ. Express both vectors in the orthonormal basis. Their inner product is unchanged and becomes the sum of the products xᵢ times λᵢ xᵢ. This calculation also works with repeated eigenvalues.
-/

theorem trEigenReading (A : Matrix ι ι ℝ) (h : A.IsHermitian)
    (x : ι → ℝ) :
    let b := h.eigenvectorBasis
    let z := ∑ i, x i • b i
    ⟪z, A.toEuclideanLin z⟫_ℝ = ∑ i, h.eigenvalues i * (x i)^2 := by
  intro b z
  let T := A.toEuclideanLin
  have act (i : ι) : T (b i) = h.eigenvalues i • b i := by
    ext j
    exact congrFun (h.mulVec_eigenvectorBasis i) j
  have coord (y : ι → ℝ) :
      b.repr (∑ i, y i • b i) = WithLp.toLp 2 y := by
    rw [b.sum_repr_symm (WithLp.toLp 2 y)]
    exact b.repr.apply_symm_apply _
  have image : T z = ∑ i, (x i * h.eigenvalues i) • b i := by
    unfold z
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, act, mul_smul]
  change ⟪z, T z⟫_ℝ = _
  rw [← b.repr.inner_map_map, image, coord, coord,
    PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change x i * (x i * h.eigenvalues i) = _
  ring

/-!

**Lemma 47.30 · Counting the squares in two ways.** The sum of the squared entries of a real symmetric matrix is the sum of the squares of its eigenvalues.

**Proof.** Compute the trace of the matrix square. Its ith diagonal entry is the sum of the products of the ith row with the ith column. Symmetry turns each product into a square. In an orthonormal eigenbasis, squaring instead squares the diagonal eigenvalue matrix. Conjugation commutes with multiplication. Cycle the factors of the trace to cancel the change of basis and read off the sum of squared eigenvalues.
-/

theorem trEigenMass (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    (∑ i, ∑ j, (A i j)^2) = ∑ i, (h.eigenvalues i)^2 := by
  let F := conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
  have spec : F (diagonal h.eigenvalues) = A := by
    simpa only [F, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using h.spectral_theorem.symm
  have entries (i j : ι) : A j i = A i j := by
    simpa only [conjTranspose_apply, star_trivial]
      using congrArg (fun M => M i j) h.eq
  calc
    _ = (A * A).trace := by
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j, (A i j)^2) = (A * A) i i
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [entries i j, sq]
    _ = (F (diagonal h.eigenvalues *
        diagonal h.eigenvalues)).trace := by
      rw [map_mul, spec]
    _ = _ := by
      unfold F
      rw [diagonal_mul_diagonal, conjStarAlgAut_apply,
        trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
      simp only [sq]

/-!

**Theorem 47.31 · The Gaussian trace law.** Let A be a real symmetric matrix. Its quadratic reading on a standard Gaussian vector has mean the trace and variance twice the sum of the squares of all entries.

**Proof.** The reading is continuous, being the inner product of the input with its image under a finite-dimensional linear map. Use the spectral theorem to choose an orthonormal eigenbasis. Lemma 47.29 gives the diagonal expression required in Theorem 47.28. Hence the mean is the sum of eigenvalues, which is the trace by invariance under conjugation. The variance is twice the sum of their squares, so Lemma 47.30 gives the claimed entry formula. The diagonal contributes to this variance even when every off-diagonal entry vanishes.
-/

theorem trGaussianMatrix (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let T := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    (∫ z, T z ∂μ) = A.trace ∧
    variance T μ = 2 * ∑ i, ∑ j, (A i j)^2 := by
  intro μ T
  have cont : Continuous T :=
    continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional
  have r := trGaussianBasis h.eigenvectorBasis h.eigenvalues
    T cont.measurable (trEigenReading A h)
  rw [trEigenMass A h, h.trace_eq_sum_eigenvalues]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using r

end

section

open Matrix
open scoped InnerProductSpace

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-!

## The effect of the diagonal

**Corollary 47.32 · What is saved by measuring signs?** For a real symmetric matrix the variance of a Gaussian reading minus the variance of a uniform sign reading is twice the sum of the squares of the diagonal entries. The saving is zero precisely when the whole diagonal is zero.

**Proof.** By Theorem 47.16 the sign mean is the trace, so the mean square of its error is its variance. Subtract the expression there from Theorem 47.31. The two sums of squares over the whole matrix cancel. Since every remaining term is nonnegative, their sum vanishes if and only if each entry on the diagonal vanishes.
-/

theorem trDiagonalSaving (A : Matrix ι ι ℝ)
    (h : A.IsHermitian) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let V := variance Q (stdGaussian (EuclideanSpace ℝ ι))
    let S := (∑ z, (trRealProbe A z - A.trace)^2) /
      (Fintype.card (ι → Bool) : ℝ)
    V - S = 2 * ∑ i, (A i i)^2 ∧
    (V = S ↔ ∀ i, A i i = 0) := by
  intro Q V S
  have sym (i j : ι) : A i j = A j i := by
    simpa using congrArg (fun M => M j i) h.eq
  have gap : V - S = 2 * ∑ i, (A i i)^2 := by
    change variance (fun z => ⟪z, A.toEuclideanLin z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) -
        ((∑ z, (trRealProbe A z - ∑ i, A i i)^2) /
          (Fintype.card (ι → Bool) : ℝ)) = _
    rw [(trGaussianMatrix A h).2, (trRealSignVariance A sym).2]
    ring
  refine ⟨gap, ?_⟩
  rw [← sub_eq_zero, gap, mul_eq_zero]
  simp [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (A i i))]

/-!

**Theorem 47.33 · The spectral budget in real units.** For a positive semidefinite real matrix, the square of the trace is the sum of the squares of all entries plus twice the sum of the products of eigenvalues at strictly increasing index pairs. In particular it bounds the sum of the squared entries from above.

**Proof.** Write the trace as the sum of the eigenvalues. Its square sums every entry of the symmetric table whose entry at i and j is the product of those two eigenvalues. Apply Lemma 47.14 to this table. Its diagonal sum is the sum of squared eigenvalues, equal by Lemma 47.30 to the sum of the squared matrix entries. All eigenvalues are nonnegative by positive semidefiniteness. Each remaining product is therefore nonnegative.
-/

theorem trRealBudget (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    let a := h.isHermitian.eigenvalues
    let B := ∑ i, ∑ j, (A i j)^2
    A.trace^2 = B + 2 * ∑ p ∈ trUpper ι, a p.1 * a p.2 ∧
    B ≤ A.trace^2 := by
  intro a B
  have tr : A.trace = ∑ i, a i := by
    simpa [a] using h.isHermitian.trace_eq_sum_eigenvalues
  have mass : B = ∑ i, (a i)^2 := trEigenMass A h.isHermitian
  have split := trSplitTable (fun i j => a i * a j)
    (fun i j => mul_comm (a i) (a j))
  have eq : A.trace^2 =
      B + 2 * ∑ p ∈ trUpper ι, a p.1 * a p.2 := by
    rw [tr, mass, sq, Finset.sum_mul_sum]
    simpa only [sq] using split
  refine ⟨eq, ?_⟩
  rw [eq]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun p _ =>
      mul_nonneg (h.eigenvalues_nonneg p.1)
        (h.eigenvalues_nonneg p.2)))

/-!

**Lemma 47.34 · When is the energy positive?** A real matrix has positive sum of squared entries if and only if it is nonzero.

**Proof.** If the matrix is zero then every term vanishes. Conversely the sum is nonnegative. Failure of strict positivity therefore gives zero. Apply the zero-sum test for nonnegative terms first to the row totals and then to the entries of each row. Every squared entry vanishes, so every entry vanishes.
-/

omit [LinearOrder ι] in
theorem trEnergyPos (A : Matrix ι ι ℝ) :
    0 < (∑ i, ∑ j, (A i j)^2) ↔ A ≠ 0 := by
  constructor
  · intro h e
    simp [e] at h
  · intro hn
    have row (i : ι) : 0 ≤ ∑ j, (A i j)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => row i)
    intro e
    apply hn
    ext i j
    have r := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => row i)).mp e.symm i (Finset.mem_univ _)
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp r j (Finset.mem_univ _)
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp z

/-!

**Theorem 47.35 · An effective number of eigenvalues.** For a nonzero positive semidefinite real matrix let d be the square of its trace divided by the sum of its squared entries. Then d lies between one and the dimension. The variance of the Gaussian reading divided by the square of its mean is exactly two divided by d.

**Proof.** The denominator is positive by Lemma 47.34. Theorem 47.33 gives the lower bound and also shows that the squared trace is positive. For the upper bound apply Cauchy–Schwarz to the list of eigenvalues and the all-ones list. Their dot product is the trace. Their squared lengths are the sum of the squared entries and the dimension. Divide the inequality by the positive energy. Finally Theorem 47.31 gives the variance as twice the energy and the mean as the trace. Rearrangement gives the ratio.
-/

theorem trEffectiveCount (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (ne : A ≠ 0) :
    let B := ∑ i, ∑ j, (A i j)^2
    let d := A.trace^2 / B
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    1 ≤ d ∧ d ≤ Fintype.card ι ∧
      variance Q μ / (∫ z, Q z ∂μ)^2 = 2 / d := by
  intro B d Q μ
  have pos : 0 < B := (trEnergyPos A).mpr ne
  have le : B ≤ A.trace^2 := (trRealBudget A h).2
  have bound : A.trace^2 ≤ Fintype.card ι * B := by
    unfold B
    rw [trEigenMass A h.isHermitian,
      h.isHermitian.trace_eq_sum_eigenvalues]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1 : ℝ)) h.isHermitian.eigenvalues
  refine ⟨(one_le_div pos).mpr le, (div_le_iff₀ pos).mpr bound, ?_⟩
  have mean : (∫ z, Q z ∂μ) = A.trace :=
    (trGaussianMatrix A h.isHermitian).1
  have var : variance Q μ = 2 * B :=
    (trGaussianMatrix A h.isHermitian).2
  rw [mean, var]
  unfold d
  rw [div_div_eq_mul_div]

end

/-!
# 48. Confidence is a separate resource

Choose a positive integer m. Average m independent copies of one trace probe, either a uniform sign probe or a standard Gaussian probe. The average has the same expectation as a single reading. Its variance is divided by m because the centered cross terms have expectation zero. For a real positive semidefinite matrix A of trace τ greater than zero and a positive tolerance ε, Chapter 47 and Chebyshev give a probability at most 2 divided by mε² of exceeding absolute error ετ. What happens when the requested failure probability is a millionth?

## Group the probes

For fixed ε this bound asks for m proportional to the reciprocal failure probability. Sections 48.6–48.8 give the detailed calculation. Instead take an odd number g of independent groups. Within each group use the mean of at least 16 divided by ε² probes. Its failure probability is at most one eighth. Return the median of the group means. If this median lies outside the target interval, at least half of the groups are bad. For any fixed collection of h groups the probability all are bad is at most one eighth raised to h. For g = 2k+1, take h = k+1. A union bound over at most 2ᵍ subsets gives a failure probability of at most 2ᵍ/8ʰ = 1/(4·2ᵏ).

The proof in Sections 48.9–48.14 uses mutual independence of the group failure events. Lemma 48.15 derives that hypothesis from independent measurable outputs. Proposition 48.16 compares the two budgets. Only the error guarantee enters the median argument. A group can use any procedure that meets it. Sections 48.17–48.18 verify the input hypotheses for Gaussian vectors. Each group must target the same interval. Reusing the same random response across groups defeats the argument, as Exercise 48.4 and Lemma 48.5 show. A common inaccurate preconditioner can make even the conditional error guarantee fail. Counterexample 48.19 gives an eight-seed calculation.
-/

def trGroups (k : Nat) := 2*k+1

/-!

**Theorem 48.1 · An integer amplification rule.** For 2k+1 groups the union estimate with k+1 bad groups is at most one divided by two raised to k. In fact the displayed comparison has fourfold slack.

**Proof.** Multiplying the numerator by two raised to k and by four gives two raised to 3k+3. This equals eight raised to k+1. The arithmetic follows solely from the group failure hypothesis.
-/

theorem trAmplify (k : Nat) :
    4 * (2^k * 2^trGroups k) = 8^(k+1) := by
  change 2^2 * (2^k * 2^trGroups k) = (2^3)^(k+1)
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul]
  congr 1
  unfold trGroups
  omega

/-!

**Exercise 48.2 · A conservative budget.** For ε equal to one quarter choose the group size and the number of groups with k equal to twenty. Verify that the failure estimate is below one millionth.

**Solution.** Each mean uses 256 probes. The forty-one groups require 10496 products in all. The factor two raised to twenty is 1048576. These counts reflect the elementary proof. They are a reason to compare a deflated estimator and to remember the exact fallback using n coordinate vectors.
-/

theorem trBudget : 16*4^2 * trGroups 20 = 10496 ∧
    1000000 < 2^20 := by
  decide

/-!
## A robust interval argument

Suppose at most k of 2k+1 ordered observations fail an interval test. If the middle observation is too low, the first k+1 are all too low. If too high, the last k+1 are all too high. Either conclusion exceeds the budget of bad groups. This ordering argument also works when a bad response is arbitrarily far away.

**Lemma 48.3 · A median of three.** Given x at most y at most z, if at least two observations are in the closed integer interval from l to u, the middle one belongs to that interval.

**Proof.** In two of the three possible good pairs the middle is already included. If the extremes form the good pair, use the ordering to bound the middle from both sides.
-/

theorem trMedian (l u x y z : Int) (a : x ≤ y) (b : y ≤ z)
    (h : (l ≤ x ∧ y ≤ u) ∨ (l ≤ y ∧ z ≤ u) ∨
      (l ≤ x ∧ z ≤ u)) : l ≤ y ∧ y ≤ u := by
  omega

/-!

**Exercise 48.4 · Repeated evidence.** Suppose all groups receive the same random response, which lies outside the requested interval with probability one eighth. For any odd group count find the probability of median failure. Compare with the independent estimate for nine groups.

**Solution.** The median equals that shared response and fails one eighth of the time. For nine independent groups the union calculation gives at most 512 divided by 32768, which is one sixty-fourth. Without independence the probability for a particular set of five failures can be one eighth rather than one eighth to the fifth power.
-/

theorem trRepeat : 8^5 = 64 * 2^trGroups 4 ∧ 8 < 64 := by
  decide
def trIsMedian (k : ℕ) (x : Fin (2*k+1) → ℝ) (y : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin (2*k+1)), Monotone (x ∘ σ) ∧
    x (σ ⟨k,by omega⟩) = y

/-!

**Lemma 48.5 · One draw copied many times.** Let X be a real response and let A be its acceptance set. For any natural k, the median of 2k+1 copies of X is X on every outcome. The median fails on exactly the original failure event. In particular its failure probability remains one eighth when the initial risk is one eighth.

**Proof.** Index the positions from zero. The middle index is k because exactly k positions lie to either side. A candidate median must occur there after some permutation putting the readings in increasing order with ties allowed. Every permutation leaves a constant list unchanged, so any such candidate must equal the common reading. Conversely, the identity permutation puts it in the required order. On any outcome there is therefore a median outside A precisely when the original reading lies outside A. Equality of these two sets preserves their mass under any assignment of masses, with no need for independence or even additivity.
-/

theorem trSharedMedian {Ω : Type*} (k : ℕ)
    (X : Ω → ℝ) (A : Set ℝ) (P : Set Ω → ℝ)
    (h : P {ω | X ω ∉ A} = 1/8) :
    (∀ ω y, trIsMedian k (fun _ => X ω) y ↔ X ω = y) ∧
    P {ω | ∃ y, trIsMedian k (fun _ => X ω) y ∧ y ∉ A} = 1/8 := by
  have median (ω : Ω) (y : ℝ) :
      trIsMedian k (fun _ => X ω) y ↔ X ω = y := by
    constructor
    · rintro ⟨_,_,hy⟩
      exact hy
    · intro hy
      exact ⟨Equiv.refl _,fun _ _ _ => le_rfl,hy⟩
  refine ⟨median, ?_⟩
  have same : {ω | ∃ y, trIsMedian k (fun _ => X ω) y ∧ y ∉ A} =
      {ω | X ω ∉ A} := by
    ext ω
    simp [median]
  rw [same, h]

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m : ℕ}

noncomputable def trBatch (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, X i ω

/-!

## What one group buys

**Theorem 48.6 · Averaging with only pairwise independence.** Take a positive number m of square integrable real readings of common mean t and common variance v. If every two distinct readings are independent, their average is square integrable, has mean t and has variance v divided by m.

**Proof.** Square integrability is preserved by finite sums and scaling. The unscaled sum has mean mt by linearity. In the variance of that sum the contribution from every pair of distinct indices is zero. Indeed their product has expectation equal to the product of their expectations by independence. Only m copies of v remain. Scaling by the reciprocal of m scales the mean by that reciprocal and the variance by its square. Cancel the nonzero factor m.
-/

theorem trBatchLaw (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v) :
    MemLp (trBatch X) 2 μ ∧ (∫ ω, trBatch X ω ∂μ) = t ∧
    variance (trBatch X) μ = v / m := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have L (i : Fin m) : Integrable (X i) μ :=
    (sq i).integrable (by norm_num)
  refine ⟨(memLp_finsetSum Finset.univ
    (fun i _ => sq i)).const_mul _, ?_, ?_⟩
  · unfold trBatch
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => L i)]
    simp only [mean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ pos.ne' t
  · have total : variance (∑ i, X i) μ = (m : ℝ) * v := by
      rw [IndepFun.variance_sum (fun i _ => sq i)
        (fun i _ j _ h => ind h)]
      simp only [var, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have eq : trBatch X =
        fun ω => (m : ℝ)⁻¹ * (∑ i, X i) ω := by
      funext ω
      rw [Finset.sum_apply]
      rfl
    rw [eq, variance_const_mul, total]
    field_simp

/-!

**Theorem 48.7 · The price of a relative tolerance.** Suppose the readings in Theorem 48.6 have positive mean t and variance at most twice t squared. For any positive ε the probability of an error of the average of at least εt is at most two divided by mε².

**Proof.** Use Chebyshev at the positive threshold εt. The variance of the average is v divided by m. Dividing this by the squared threshold and using v at most 2t² leaves the asserted bound. This cancellation is the precise place where a zero trace would invalidate the relative estimate.
-/

theorem trBatchRisk (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v ε : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v)
    (ht : 0 < t) (he : 0 < ε) (cap : v ≤ 2 * t^2) :
    μ.real {ω | ε*t ≤ |trBatch X ω - t|} ≤
      2 / ((m : ℝ)*ε^2) := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨ok, e, r⟩ := trBatchLaw X hm sq ind mean var
  have h := meas_ge_le_variance_div_sq ok (mul_pos he ht)
  rw [e, r] at h
  have bound : v / m / (ε*t)^2 ≤ 2 / ((m : ℝ)*ε^2) := by
    calc
      _ ≤ (2*t^2) / m / (ε*t)^2 :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right cap pos.le) (sq_nonneg (ε*t))
      _ = _ := by field_simp
  have tail := h.trans (ENNReal.ofReal_le_ofReal bound)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top tail).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

/-!

**Corollary 48.8 · Failure probability at most one eighth.** Under the hypotheses of Theorem 48.7 take mε² at least sixteen. The chance of landing outside the closed interval from t minus εt to t plus εt is at most one eighth.

**Proof.** Outside this interval the absolute error is strictly greater than εt. Such outcomes are included in the event of Theorem 48.7, which also counts equality. The denominator in its estimate is at least sixteen. Consequently the probability is at most two sixteenths.
-/

theorem trBatchEighth (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v ε : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v)
    (ht : 0 < t) (he : 0 < ε) (cap : v ≤ 2 * t^2)
    (size : 16 ≤ (m : ℝ)*ε^2) :
    μ.real {ω | trBatch X ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ≤
      1/8 := by
  have bad : {ω | trBatch X ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ⊆
      {ω | ε*t ≤ |trBatch X ω - t|} := by
    intro ω h
    change ε*t ≤ |trBatch X ω - t|
    apply le_of_not_gt
    intro small
    obtain ⟨lo, hi⟩ := abs_lt.mp small
    exact h ⟨by linarith, by linarith⟩
  apply (measureReal_mono (μ := μ) bad).trans
  apply (trBatchRisk X hm sq ind mean var ht he cap).trans
  exact (div_le_iff₀ (by linarith : 0 < (m : ℝ)*ε^2)).mpr
    (by linarith)

end

section
variable {k : ℕ}

/-!

## Witnesses to failure

**Lemma 48.9 · Ties do not create different answers.** Every list of 2k+1 real readings has exactly one median in the sense of Section 48.5. Indices remain distinct even if several readings are equal.

**Proof.** Sort the entries by a permutation and choose the entry at position k, numbering from zero. To see uniqueness, compare two sorted orders at any position j. If the first value there were smaller, its first j+1 indices would all have to appear strictly before j in the other order. Only j such places exist. Interchanging the roles rules out a larger value. Thus the sorted value at each position is unique, including at the middle.
-/

theorem trOneMedian (x : Fin (2*k+1) → ℝ) :
    ∃! y, trIsMedian k x y := by
  let c : Fin (2*k+1) := ⟨k, by omega⟩
  refine ⟨x (Tuple.sort x c),
    ⟨Tuple.sort x, Tuple.monotone_sort x, rfl⟩, ?_⟩
  rintro y ⟨σ, sorted, rfl⟩
  exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr sorted) c

/-!

**Lemma 48.10 · A failing median identifies k+1 bad indices.** If the median is outside a closed interval, there exists a set of exactly k+1 distinct original indices whose readings all lie outside that interval.

**Proof.** Work in an order witnessing the median. If it is below the lower endpoint take positions zero through k. Each value there is at most the median. If the upper endpoint is exceeded take positions k through 2k. Each value there is at least the median. In the first case use the position j for each j from zero to k, and in the second case use k+j. Both maps are injective. The sorting permutation carries these positions back to distinct original indices. This last step matters when the values at several positions coincide.
-/

theorem trBadIndices (x : Fin (2*k+1) → ℝ) {y l u : ℝ}
    (med : trIsMedian k x y) (bad : y ∉ Set.Icc l u) :
    ∃ s : Finset (Fin (2*k+1)), s.card = k+1 ∧
      ∀ i ∈ s, x i ∉ Set.Icc l u := by
  obtain ⟨σ, order, rfl⟩ := med
  let c : Fin (2*k+1) := ⟨k, by omega⟩
  have takeBlock (f : Fin (k+1) → Fin (2*k+1))
      (inj : Function.Injective f)
      (miss : ∀ i, x (σ (f i)) ∉ Set.Icc l u) :
      ∃ s : Finset (Fin (2*k+1)), s.card = k+1 ∧
        ∀ i ∈ s, x i ∉ Set.Icc l u := by
    refine ⟨Finset.univ.image (σ ∘ f), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _
        (σ.injective.comp inj), Finset.card_univ, Fintype.card_fin]
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact miss j
  by_cases low : x (σ c) < l
  · let f := fun j : Fin (k+1) =>
      (⟨j.val, by omega⟩ : Fin (2*k+1))
    apply takeBlock f
    · intro i j e
      exact Fin.ext (congrArg (fun z : Fin (2*k+1) => z.val) e)
    · intro i h
      have le : f i ≤ c := by
        change i.val ≤ k
        omega
      exact low.not_ge (h.1.trans (order le))
  · have high : u < x (σ c) :=
      lt_of_not_ge (fun h => bad ⟨le_of_not_gt low, h⟩)
    let f := fun j : Fin (k+1) =>
      (⟨k+j.val, by omega⟩ : Fin (2*k+1))
    apply takeBlock f
    · intro i j e
      exact Fin.ext (Nat.add_left_cancel
        (show k+i.val = k+j.val from congrArg Fin.val e))
    · intro i h
      have le : c ≤ f i := Nat.le_add_right k i.val
      exact high.not_ge ((order le).trans h.2)

end

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {k : ℕ}

/-!

**Lemma 48.11 · The cost of a specified witness.** For mutually independent failure events of probability at most one eighth, the probability of simultaneous failure at every index of a given finite set s is at most one eighth raised to the size of s.

**Proof.** Independence expresses the probability of the intersection as the product of the individual probabilities. Each factor is nonnegative, so replacing it by its upper bound can only increase the product. For an empty witness the empty intersection has probability one, as required.
-/

omit [IsProbabilityMeasure μ] in
theorem trWitnessRisk {ι : Type} (B : ι → Set Ω)
    (ind : iIndepSet B μ) (cap : ∀ i, μ.real (B i) ≤ 1/8)
    (s : Finset ι) :
    μ.real (⋂ i ∈ s, B i) ≤ (1/8 : ℝ)^s.card := by
  have eq : μ.real (⋂ i ∈ s, B i) = ∏ i ∈ s, μ.real (B i) := by
    simp only [measureReal_def, ind.meas_biInter, ENNReal.toReal_prod]
  rw [eq, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
    (fun i _ => cap i)

/-!

**Theorem 48.12 · A bound for the returned reading.** Let 2k+1 real group responses target the same closed interval. Suppose their failure events are mutually independent and each has probability at most one eighth. The probability that the median misses the interval is at most 1/(4·2ᵏ).

**Proof.** By Lemma 48.10 every failure belongs to the intersection of failures at some k+1 indices. Take the union of these intersections over all sets of that size. The intersections can overlap. The union bound therefore gives an upper bound by the sum of their probabilities, each at most one eighth to the power k+1 by Lemma 48.11. There are at most two to the power 2k+1 such sets because this counts all subsets. Multiply the two estimates and use Theorem 48.1 to cancel powers of two. This is where we use joint independence across groups. Within a group Theorem 48.6 required only pairwise independence.
-/

theorem trMedianRisk (Y : Fin (2*k+1) → Ω → ℝ) (l u : ℝ)
    (ind : iIndepSet (fun i => {ω | Y i ω ∉ Set.Icc l u}) μ)
    (cap : ∀ i, μ.real {ω | Y i ω ∉ Set.Icc l u} ≤ 1/8) :
    μ.real {ω | ∃ y, trIsMedian k (fun i => Y i ω) y ∧
      y ∉ Set.Icc l u} ≤ 1 / (4 * 2^k) := by
  let B := fun i => {ω | Y i ω ∉ Set.Icc l u}
  let U := (Finset.univ : Finset (Fin (2*k+1)))
  let C := U.powersetCard (k+1)
  let hit := fun s : Finset (Fin (2*k+1)) => ⋂ i ∈ s, B i
  have sub : {ω | ∃ y, trIsMedian k (fun i => Y i ω) y ∧
      y ∉ Set.Icc l u} ⊆ ⋃ s ∈ C, hit s := by
    rintro ω ⟨y, med, bad⟩
    obtain ⟨s, size, fail⟩ := trBadIndices _ med bad
    exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, size⟩, Set.mem_iInter₂.mpr fail⟩
  have card : C.card ≤ 2^(2*k+1) := by
    have le : C ⊆ U.powerset := fun _ h =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
    simpa only [Finset.card_powerset, U, Finset.card_univ,
      Fintype.card_fin] using Finset.card_le_card le
  have cast : (C.card : ℝ) ≤ 2^(2*k+1) := by exact_mod_cast card
  apply (measureReal_mono (μ := μ) sub (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le (μ := μ) C hit).trans
  calc
    _ ≤ ∑ _s ∈ C, (1/8 : ℝ)^(k+1) := by
      apply Finset.sum_le_sum
      intro s hs
      have h := trWitnessRisk B ind cap s
      rw [(Finset.mem_powersetCard.mp hs).2] at h
      exact h
    _ ≤ (2 : ℝ)^(2*k+1) * (1/8)^(k+1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cast (by positivity)
    _ = _ := by
      have h : (4 : ℝ) * (2^k * 2^(2*k+1)) = 8^(k+1) := by
        exact_mod_cast trAmplify k
      rw [div_pow, one_pow, ← h]
      field_simp

end

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m k : ℕ}

/-!

## Returning a single answer

**Theorem 48.13 · Median of group averages.** Within each of 2k+1 groups take m pairwise independent readings. Assume all readings are square integrable with the same positive mean t and the same variance at most 2t². Choose a positive tolerance ε with mε² at least sixteen. Assume the events that the individual averages miss the target interval are mutually independent. Then on each outcome the median is unique. The probability of a relative error strictly above ε is at most 1/(4·2ᵏ).

**Proof.** There is at least one reading per group because mε² is positive. Corollary 48.8 therefore supplies the risk bound for each average. Apply Lemma 48.9 pointwise and Theorem 48.12 to the group failures. For a real number y the inequality |y−t| ≤ εt says exactly that y is in the closed interval from t−εt to t+εt. Thus the failure event in Theorem 48.12 is the event in the conclusion.
-/

theorem trMedianOfBatches
    (X : Fin (2*k+1) → Fin m → Ω → ℝ)
    (sq : ∀ i j, MemLp (X i j) 2 μ)
    (ind : ∀ i, Pairwise fun j r => IndepFun (X i j) (X i r) μ)
    {t v ε : ℝ} (mean : ∀ i j, (∫ ω, X i j ω ∂μ) = t)
    (var : ∀ i j, variance (X i j) μ = v)
    (ht : 0 < t) (he : 0 < ε) (cap : v ≤ 2 * t^2)
    (size : 16 ≤ (m : ℝ)*ε^2)
    (groups : iIndepSet (fun i =>
      {ω | trBatch (X i) ω ∉ Set.Icc (t-ε*t) (t+ε*t)}) μ) :
    let Y := fun ω i => trBatch (X i) ω
    (∀ ω, ∃! y, trIsMedian k (Y ω) y) ∧
    μ.real {ω | ∃ y, trIsMedian k (Y ω) y ∧
      ε*t < |y-t|} ≤ 1 / (4 * 2^k) := by
  intro Y
  have hm : 0 < m := by
    by_contra! h
    have e : m = 0 := by omega
    norm_num [e] at size
  have one := fun i => trBatchEighth (X i) hm (sq i)
    (ind i) (mean i) (var i) ht he cap size
  refine ⟨fun ω => trOneMedian (Y ω), ?_⟩
  have event (y : ℝ) :
      ε*t < |y-t| ↔ y ∉ Set.Icc (t-ε*t) (t+ε*t) := by
    rw [← not_le, abs_le, Set.mem_Icc]
    exact not_congr (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith))
  simp_rw [event]
  exact trMedianRisk (fun i => trBatch (X i))
    (t-ε*t) (t+ε*t) groups one

/-!

**Corollary 48.14 · Spending the budget from Exercise 48.2.** Take 41 groups of 256 readings at relative tolerance one quarter. Under the moment and independence hypotheses of Theorem 48.13 the probability of exceeding that tolerance is strictly below one millionth.

**Proof.** Multiplication of the group size by the squared tolerance gives sixteen. With k equal to twenty the bound is one divided by 4,194,304, strictly below one millionth. The 10,496 readings count all groups, including the twenty groups on either side of the median.
-/

theorem trMillionth (X : Fin 41 → Fin 256 → Ω → ℝ)
    (sq : ∀ i j, MemLp (X i j) 2 μ)
    (ind : ∀ i, Pairwise fun j r => IndepFun (X i j) (X i r) μ)
    {t v : ℝ} (mean : ∀ i j, (∫ ω, X i j ω ∂μ) = t)
    (var : ∀ i j, variance (X i j) μ = v)
    (ht : 0 < t) (cap : v ≤ 2 * t^2)
    (groups : iIndepSet (fun i =>
      {ω | trBatch (X i) ω ∉
        Set.Icc (t-(1/4)*t) (t+(1/4)*t)}) μ) :
    μ.real {ω | ∃ y, trIsMedian 20
      (fun i => trBatch (X i) ω) y ∧
      (1/4)*t < |y-t|} < 1 / 1000000 := by
  have h := trMedianOfBatches (k := 20) (ε := 1/4)
    X sq ind mean var ht (by norm_num) cap (by norm_num) groups
  exact lt_of_le_of_lt h.2 (by norm_num)

end

section

/-!

## Reading the assumptions in a sampling plan

**Lemma 48.15 · From independent outputs to independent failures.** Suppose the real outputs of the groups are measurable and mutually independent. Fix one closed target interval. The events that the individual outputs miss this interval are mutually independent.

**Proof.** Each failure event is the inverse image of the complement of the interval under the corresponding output. The complement is open and hence measurable. Given any finite set of indices, apply mutual independence to this same measurable set at every chosen index. This expresses the probability of their simultaneous failure as the product of their individual failure probabilities, which is the independence test for the events.
-/

theorem trIndependentMisses {ι Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (Y : ι → Ω → ℝ)
    (meas : ∀ i, Measurable (Y i)) (ind : iIndepFun Y μ)
    (l u : ℝ) :
    iIndepSet (fun i => {ω | Y i ω ∉ Set.Icc l u}) μ := by
  let B : Set ℝ := (Set.Icc l u)ᶜ
  have hb : MeasurableSet B := measurableSet_Icc.compl
  change iIndepSet (fun i => Y i ⁻¹' B) μ
  apply (iIndepSet_iff_meas_biInter (f := fun i => Y i ⁻¹' B)
    (fun i => (meas i) hb)).mpr
  intro s
  exact ind.measure_inter_preimage_eq_mul s
    (sets := fun _ => B) (fun _ _ => hb)

/-!

**Proposition 48.16 · The price of a single certificate.** At tolerance one quarter the upper bound of Theorem 48.7 for a single average is at most one millionth exactly when the positive integer number of readings is at least 32,000,000. The 10,496 readings in Corollary 48.14 are fewer than one three-thousandth of that budget.

**Proof.** Squaring one quarter gives one sixteenth. The upper bound becomes thirty-two divided by the reading count. Multiply the desired inequality by the positive count and by one million to get the threshold. In the other direction the same multiplications are reversible. The grouped count times three thousand is 31,488,000, strictly below the threshold.

This calculation compares two sufficient certificates. A distribution with smaller tails may meet the target at a much smaller cost even for a single average.
-/

theorem trSingleBudget (m : ℕ) (hm : 0 < m) :
    (2 / ((m : ℝ)*(1/4)^2) ≤ 1/1000000 ↔
      32000000 ≤ m) ∧
    3000 * (16 * 4^2 * trGroups 20) < 32000000 := by
  constructor
  · have pos : 0 < (m : ℝ) := by exact_mod_cast hm
    have threshold : 32000000 ≤ m ↔
        (32000000 : ℝ) ≤ m := by norm_cast
    rw [threshold, div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [trBudget.1]
    decide

end

section
open Matrix
open scoped InnerProductSpace

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-!

## A trace estimate from actual Gaussian vectors

**Lemma 48.17 · Checking the one-probe hypotheses.** Let A be a nonzero real positive semidefinite matrix. Its trace is positive. Its quadratic reading on a standard Gaussian vector is square integrable, has mean the trace and has variance at most twice the squared trace.

**Proof.** By Lemma 47.34 the sum of the squared entries is positive. It is at most the squared trace by Theorem 47.33. Positive semidefiniteness makes the trace nonnegative, so the trace is strictly positive. By Theorem 47.31 the mean is the trace and the variance is exactly twice that sum of squares. This proves the upper bound.

For the integrability check recall how the real-valued variance in Lean handles an infinite second moment. The conversion from the extended nonnegative reals assigns zero to infinity. For a measurable reading a strictly positive real variance thus rules out an infinite second moment on a probability space. Our reading is continuous and its computed variance is positive, so this test applies.
-/

theorem trGaussianInputs (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (ne : A ≠ 0) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let ν := stdGaussian (EuclideanSpace ℝ ι)
    0 < A.trace ∧ MemLp Q 2 ν ∧
    (∫ z, Q z ∂ν) = A.trace ∧ variance Q ν ≤ 2*A.trace^2 := by
  intro Q ν
  let B := ∑ i, ∑ j, (A i j)^2
  have pos : 0 < B := (trEnergyPos A).mpr ne
  have bound : B ≤ A.trace^2 := (trRealBudget A h).2
  have ht : 0 < A.trace := by
    refine lt_of_le_of_ne h.trace_nonneg ?_
    intro z
    have e : 0 < A.trace^2 := pos.trans_le bound
    rw [← z] at e
    norm_num at e
  have cont : Continuous Q :=
    continuous_id.inner
      A.toEuclideanLin.continuous_of_finiteDimensional
  have mean : (∫ z, Q z ∂ν) = A.trace :=
    (trGaussianMatrix A h.isHermitian).1
  have var : variance Q ν = 2*B :=
    (trGaussianMatrix A h.isHermitian).2
  refine ⟨ht, ?_, mean, ?_⟩
  · apply memLp_two_of_variance_ne_zero
      cont.measurable.aestronglyMeasurable
    rw [var]
    exact (mul_pos (by norm_num) pos).ne'
  · rw [var]
    exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-!

**Theorem 48.18 · One Gaussian group from start to finish.** For the same matrix, take m pairwise independent standard Gaussian vectors on any common probability space. If ε is positive and mε² is at least sixteen, the probability that the average quadratic reading misses the closed relative tolerance interval is at most one eighth.

**Proof.** Evaluate the continuous quadratic function on each vector. The standard Gaussian law transfers square integrability, the mean and the variance from Lemma 48.17 to each reading. Applying separate measurable functions to two independent inputs preserves their independence, so the readings are pairwise independent. The group has positive size by the assumed inequality. Corollary 48.8 now applies with the trace for t and the variance from Lemma 48.17 for v. The displayed probability bound needs no additional tail estimate for this matrix.
-/

theorem trGaussianEighth {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    (A : Matrix ι ι ℝ) (h : A.PosSemidef) (ne : A ≠ 0)
    (Z : Fin m → Ω → EuclideanSpace ℝ ι)
    (law : ∀ i, MeasurePreserving (Z i) μ
      (stdGaussian (EuclideanSpace ℝ ι)))
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    {ε : ℝ} (he : 0 < ε) (size : 16 ≤ (m : ℝ)*ε^2) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let X := fun i => Q ∘ Z i
    μ.real {ω | trBatch X ω ∉
      Set.Icc (A.trace-ε*A.trace) (A.trace+ε*A.trace)} ≤
      1/8 := by
  intro Q X
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  have cont : Continuous Q :=
    continuous_id.inner
      A.toEuclideanLin.continuous_of_finiteDimensional
  have hm : 0 < m := by
    by_contra! h0
    have e : m = 0 := by omega
    norm_num [e] at size
  obtain ⟨ht, sq, mean, cap⟩ := trGaussianInputs A h ne
  have each (i : Fin m) : MemLp (X i) 2 μ :=
    sq.comp_measurePreserving (law i)
  have pair : Pairwise fun i j => IndepFun (X i) (X j) μ :=
    fun _ _ e => (ind e).comp cont.measurable cont.measurable
  have e (i : Fin m) : (∫ ω, X i ω ∂μ) = A.trace := by
    change (∫ ω, Q (Z i ω) ∂μ) = _
    rw [← integral_map (law i).aemeasurable
      cont.measurable.aestronglyMeasurable, (law i).map_eq]
    exact mean
  have v (i : Fin m) : variance (X i) μ = variance Q ν :=
    (law i).variance_fun_comp cont.measurable.aemeasurable
  exact trBatchEighth X hm each pair e v ht he cap size

end

section
open scoped Classical

/-!

## What a shared preconditioner can hide

**Counterexample 48.19 · Conditioning can destroy the guarantee.** Estimate the trace of the inverse of the one by one identity. Choose a uniform seed from zero through seven to set a scalar approximate inverse. Seed zero gives the multiplier two and the other seeds give one. Every group applies this same approximate inverse to a unit input and reports its output. Use the acceptance interval from three quarters to five quarters. For any odd number of groups the median has failure probability one eighth. Conditional on the exceptional seed, failure has probability one.

**Proof.** The exact inverse sends the unit input to itself, so the target is one. Multiplying by two instead puts the output above five quarters. Every other seed gives the exact answer. Each group's failure set is thus the singleton containing zero. Lemma 48.5 says that the median has precisely that same failure set. It has one outcome among eight. Its intersection with the exceptional singleton is again that singleton. Dividing by the probability of the conditioning event gives one.

The difficulty is visible with nine groups. Each marginal risk meets the one-eighth requirement. The independent estimate from Exercise 48.4 would give at most one sixty-fourth, strictly below the actual one eighth.
-/

theorem trSharedSeed (k : ℕ) :
    let X := fun s : Fin 8 => (if s = 0 then (2 : ℝ) else 1)*1
    let A := Set.Icc (3/4 : ℝ) (5/4)
    let P := fun E : Set (Fin 8) =>
      (E.toFinset.card : ℝ) / 8
    let B := {s | ∃ y, trIsMedian k (fun _ => X s) y ∧ y ∉ A}
    P {s | X s ∉ A} = 1/8 ∧ B = {0} ∧ P B = 1/8 ∧
      P (B ∩ {0}) / P {0} = 1 ∧ 1/64 < P B := by
  intro X A P B
  have event : {s | X s ∉ A} = ({0} : Set (Fin 8)) := by
    ext s
    by_cases h : s = 0 <;> norm_num [X, A, h, Set.mem_Icc]
  have mass : P {0} = 1/8 := by
    unfold P
    apply congrArg (fun z : ℝ => z / 8)
    rw [Nat.cast_eq_one]
    apply Finset.card_eq_one.mpr
    refine ⟨0, ?_⟩
    ext s
    simp
  have risk : P {s | X s ∉ A} = 1/8 := by rw [event, mass]
  have med := trSharedMedian k X A P risk
  have same : B = {0} := by
    rw [← event]
    ext s
    simp [B, med.1]
  refine ⟨risk, same, med.2, ?_, ?_⟩
  · rw [same, Set.inter_self, mass]
    norm_num
  · rw [same, mass]
    norm_num

end

/-!
# 49. Pay exactly for a subspace

Fix a real square matrix A. Let Q have orthonormal columns and put P equal to QQᵀ. We may have found these columns by sketching A or by a previous run of a solver. Write D for I−P. The trace separates into the trace of the small compression QᵀAQ and the trace of DAD. To see this, insert P+D on each side of A. The mixed blocks have zero trace because the two projectors annihilate one another and the trace is cyclic.

**Figure 49 · A trace split.** One term is evaluated on a basis of the chosen subspace. The remaining term uses probes projected into the complement.

## What has to be computed?

Evaluate A on each column of Q and add its inner product with that column. This is the exact contribution. For a fresh z whose conditional second-moment matrix given Q is the identity, compute u = z−Q(Qᵀz). Return the exact contribution plus uᵀAu. Conditional on Q this is unbiased. Projection is needed on the probe, but a second projection of Au is unnecessary because u already lies in the complementary space. One new matrix product suffices.

For real symmetric A, use a positive number s of independent uniform sign probes with Q fixed. The conditional variance of the mean of s corrections is at most twice the squared Frobenius norm of DAD divided by s. Right multiplication by an orthogonal projector cannot increase that norm. Theorem 49.13 measures the exact loss of squared norm. Thus the one-sided residual DA from range finding already gives a valid upper bound. Theorem 49.22 proves this for the actual measurements.
-/

def trCompression (a b d : Int) := a+2*b+d
def trComplement (a b d : Int) := a-2*b+d

/-!

**Proposition 49.1 · A rotated decomposition.** Compress an integral symmetric plane matrix to the diagonal line and its perpendicular. The two Rayleigh quotients add to the trace.

**Proof.** Representatives (1,1) and (1,−1) have squared length two. Their measurements are a+2b+d and a−2b+d. Add and divide by two. This is a basis change, regardless of whether either vector is an eigenvector.
-/

theorem trRotated (a b d : Int) :
    trCompression a b d + trComplement a b d = 2*(a+d) := by
  unfold trCompression trComplement
  omega

/-!
## A distinction between bounds and actual errors

Consider the identity matrix on a plane. Its sign estimator is exact. Deflate the diagonal line. The exact part costs one and the complementary quadratic form gives zero or two with equal probability. The combined estimator returns one or three. The residual Frobenius norm has decreased while the sign variance has increased. The variance bound lost the fact that a diagonal matrix is special to a sign probe.

**Exercise 49.2 · A smaller residual can have more noise.** Check the two full probe values and the two deflated values for this identity. Compute the resulting variance.

**Solution.** A sign vector has squared length two. The complementary projector has diagonal one half and off-diagonal minus one half. Multiply the estimates by two for integer arithmetic. The original value is always four in those units, whereas the deflated values are two and six. After undoing the scaling the variance is one.
-/

theorem trMoreNoise :
    trProbe 1 0 1 1 1 = 2 ∧ trProbe 1 0 1 1 (-1) = 2 ∧
    2 + trProbe 1 (-1) 1 1 1 = 2 ∧
    2 + trProbe 1 (-1) 1 1 (-1) = 6 := by
  decide

/-!
## Why the pilot need not succeed with high probability

Assume the overall estimate is square integrable and fresh probes are used on each branch. Its conditional mean given the pilot equals the same number τ almost surely. Consequently its mean squared error is the expectation of its conditional variance. Proposition 49.23 gives the calculation for finite pilot laws, and Theorem 49.25 treats arbitrary pilot information. A poor pilot can inflate the conditional variance. It cannot introduce a between-pilot variance term because the conditional means are identical. If a pilot fails numerically, one valid fallback is the empty subspace and independent isotropic probes. Discarding failed runs can hide the entire error, as Exercise 49.27 shows.

**Lemma 49.3 · Mixture with constant mean.** Two experiments have group totals mτ and nτ and are combined without rescaling their observations. The resulting total is exactly (m+n)τ.

**Proof.** Add the two totals and factor out τ. The same calculation applies to centered squared errors when the corresponding conditional moments are weighted by their group sizes.
-/

theorem trMix (m n t a b : Int) (ha : a = m*t) (hb : b = n*t) :
    a+b = (m+n)*t := by
  rw [ha,hb,Int.add_mul]

/-!

**Exercise 49.4 · Count the passes.** A pilot uses h products at once. It returns r columns. An exact compression and s independent corrections are required. How many further products and adaptive batches are necessary for the procedure above?

**Solution.** After forming Q, the r columns and all s projected probes can be sent together in one batch. The total is h+r+s products over two nonempty stages when h and s are positive. If r ≤ h it is at most 2h+s. No second application to the projected responses is needed.
-/

theorem trCost (h r s : Nat) (hr : r ≤ h) :
    h+r+s ≤ 2*h+s := by
  omega

noncomputable def trMean4 (f : ℝ → ℝ → ℝ) : ℝ :=
  (f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1))/4

noncomputable def trPlane (x y : ℝ) := 1 + (x-y)^2/2

noncomputable def trFrob2 (a b c d : ℝ) : ℝ :=
  a^2+b^2+c^2+d^2

/-!

**Example 49.5 · Losing the diagonal advantage.** In the plane identity example, diagonal-line deflation gives the values one and three with probability one half each, mean two and variance one. The original variance is zero. The squared Frobenius norm drops from two to one.

**Proof.** The two unit directions are the sum and the difference of the axes divided by the square root of two. Compression to the sum contributes one. The second direction contributes half the square of the difference of the two signs. On the four equally weighted sign pairs, the differences are zero, two, minus two and zero. Exactly two pairs produce each total. Their deviations from two all have square one, while the full measurement is always two. The identity has two unit entries and two zeros. All four entries of the complementary projection have absolute value one half, so their squared sum is one. The calculation uses squared norms throughout to keep the comparison exact.
-/

theorem trPlaneLaw :
    trMean4 (fun x y => if trPlane x y = 1 then 1 else 0) = 1/2 ∧
    trMean4 (fun x y => if trPlane x y = 3 then 1 else 0) = 1/2 ∧
    trMean4 trPlane = 2 ∧
    trMean4 (fun x y => (trPlane x y - 2)^2) = 1 ∧
    trMean4 (fun x y => (x^2 + y^2 - 2)^2) = 0 ∧
    trFrob2 1 0 0 1 = 2 ∧
    trFrob2 (1/2) (-1/2) (-1/2) (1/2) = 1 := by
  norm_num [trPlane, trMean4, trFrob2]

def trRequest {V : Type*} (A : V → V) {ι : Type*}
    (xs : ι → V) (i : ι) := A (xs i)

/-!

**Proposition 49.6 · The second request contains both contributions.** Suppose h pilot requests determine r basis columns with r at most h. There are s correction probes. If h and s are positive, the procedure can use two nonempty batches with a total of h+r+s requests, at most 2h+s. Both scalar contributions are recoverable from the second response.

**Proof.** Send the pilot and choose the basis from the returned values. At this point the probe vectors and all the data needed to project them are known. Label the second batch by a disjoint sum. Its left labels name the r basis columns and its right labels name the s projected probes. Evaluating the oracle on this family gives exactly the desired responses at the corresponding labels. Pair the left responses with their inputs and sum. Do the same on the right, dividing by s before adding the two contributions. This computation uses no response obtained from another member of the same batch. The disjoint sum has size r+s, even if some input vectors agree. Adding h and using r at most h gives the cost bound. This is a feasible schedule for the stated procedure, without any optimality claim over different algorithms.
-/

theorem trBatched {V : Type*} (A : V → V) (pair : V → V → ℝ)
    (h r s : ℕ) (pilot : Fin h → V)
    (basis : (Fin h → V) → Fin r → V)
    (project : (Fin r → V) → V → V) (z : Fin s → V)
    (hr : r ≤ h) (hh : 0 < h) (hs : 0 < s) :
    let q := basis (trRequest A pilot)
    let w := fun i => project q (z i)
    let batch : Fin r ⊕ Fin s → V := Sum.elim q w
    let y := trRequest A batch
    0 < Fintype.card (Fin h) ∧ 0 < Fintype.card (Fin r ⊕ Fin s) ∧
    Fintype.card (Fin h) + Fintype.card (Fin r ⊕ Fin s) ≤ 2*h+s ∧
    (∑ i, pair (q i) (y (.inl i))) +
      (∑ i, pair (w i) (y (.inr i)))/(s:ℝ) =
    (∑ i, pair (q i) (A (q i))) +
      (∑ i, pair (w i) (A (w i)))/(s:ℝ) := by
  refine ⟨by simpa using hh, ?_, ?_, rfl⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega

section

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

/-!

## Why a rectangular basis gives a square trace identity

The diagonal example used one column. We now allow a basis with any number of columns, including zero. The row labels are indexed by ι and the column labels by κ. The condition QᵀQ = I means that the inner products of like columns are one and those of distinct columns are zero. The identity here acts on the column labels. The identity in D = I−QQᵀ acts on the row labels. Confusing the two identities would make every residual disappear.

**Lemma 49.7 · The two projectors.** Suppose Q is real and QᵀQ = I. Put P = QQᵀ and D = I−P. Each matrix is symmetric and idempotent. Their products in either order vanish, and their sum is the identity.

**Proof.** Transposing the product QQᵀ reverses the order and transposes both factors, leaving the product unchanged. Transposing the difference gives the same conclusion for D. In the square of P the middle product QᵀQ cancels. Thus PD = P−P² = 0 and DP = P−P² = 0. Finally D² = D−DP = D, and adding P to its complement recovers I.
-/

theorem trProjectors (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    Pᵀ = P ∧ Dᵀ = D ∧ P * P = P ∧ D * D = D ∧
      P * D = 0 ∧ D * P = 0 ∧ P + D = 1 := by
  intro P D
  have pt : Pᵀ = P := by
    unfold P
    rw [transpose_mul, transpose_transpose]
  have dt : Dᵀ = D := by
    unfold D
    rw [transpose_sub, transpose_one, pt]
  have pp : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q Qᵀ Q,
      h, Matrix.mul_one]
  have pd : P * D = 0 := by
    rw [show D = 1 - P from rfl, Matrix.mul_sub,
      Matrix.mul_one, pp, sub_self]
  have dp : D * P = 0 := by
    rw [show D = 1 - P from rfl, Matrix.sub_mul,
      Matrix.one_mul, pp, sub_self]
  refine ⟨pt, dt, pp, ?_, pd, dp, ?_⟩
  · change D * (1 - P) = D
    rw [Matrix.mul_sub, Matrix.mul_one, dp, sub_zero]
  · change P + (1 - P) = 1
    rw [add_comm, sub_add_cancel]

/-!

**Theorem 49.8 · Splitting the trace.** For any real square A on the row labels and Q as above, the two mixed blocks PAD and DAP have trace zero. The trace of A equals the trace of QᵀAQ plus the trace of DAD.

**Proof.** For rectangular matrices B and C whose two products are square, the trace of BC sums BᵢⱼCⱼᵢ over all pairs of indices. Exchanging the sums and commuting the scalars gives the trace of CB. We can therefore move the last factor of a product to the front. This places DP or PD at the front of each mixed trace, so both vanish. The same move reduces the trace of PAP to that of PA, since P² = P. Moving the final Q in QᵀAQ to the front also gives PA. Expanding (P+D)A(P+D) and adding the four traces proves the claim. No symmetry of A was used.
-/

theorem trTraceSplit (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    (P * A * D).trace = 0 ∧ (D * A * P).trace = 0 ∧
    A.trace = (Qᵀ * A * Q).trace + (D * A * D).trace := by
  intro P D
  obtain ⟨_, _, pp, _, pd, dp, whole⟩ := trProjectors Q h
  have x : (P * A * D).trace = 0 := by
    rw [trace_mul_cycle, dp, Matrix.zero_mul, trace_zero]
  have y : (D * A * P).trace = 0 := by
    rw [trace_mul_cycle, pd, Matrix.zero_mul, trace_zero]
  have left : (P * A * P).trace = (Qᵀ * A * Q).trace := by
    rw [trace_mul_cycle P A P, pp, trace_mul_cycle Qᵀ A Q]
  refine ⟨x, y, ?_⟩
  calc
    _ = ((P+D) * A * (P+D)).trace := by
      rw [whole, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, trace_add, trace_add, trace_add,
        x, y, left, add_zero, zero_add]

/-!

**Proposition 49.9 · Paying for the columns.** For any real Q, the trace of the compression is the sum over its columns of their inner products with their images under A.

**Proof.** Associate the matrix product as Qᵀ(AQ). Column j of AQ has entries obtained by applying each row of A to column j of Q. Row j of Qᵀ contains precisely that input column. Their dot product is diagonal entry j of the compression. Sum these entries. This calculation still makes sense when the columns are dependent.
-/

omit [DecidableEq ι] [DecidableEq κ] in
theorem trPayColumns (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ) :
    (Qᵀ * A * Q).trace =
      ∑ j, dotProduct (fun i => Q i j) (A *ᵥ (fun i => Q i j)) := by
  rw [Matrix.mul_assoc]
  rfl

/-!

**Proposition 49.10 · One product for a correction.** For Q as in Lemma 49.7 and any real vector z, the residual u = Dz equals z−Q(Qᵀz), and Du = u. The quadratic reading of DAD at z is the dot product of u with Au.

**Proof.** Distribute D = I−QQᵀ over the vector and associate the product from the right. Applying D again does nothing by idempotence. In the scalar reading move the leftmost D across the dot product. This transposes D, which is symmetric. Both occurrences of Dz are now the same vector u. Only Au requires a call to the matrix.
-/

theorem trOneRead (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) (z : ι → ℝ) :
    let D := 1 - Q * Qᵀ
    let u := D *ᵥ z
    u = z - Q *ᵥ (Qᵀ *ᵥ z) ∧ D *ᵥ u = u ∧
      dotProduct z ((D * A * D) *ᵥ z) = dotProduct u (A *ᵥ u) := by
  intro D u
  obtain ⟨_, dt, _, dd, _, _, _⟩ := trProjectors Q h
  refine ⟨?_, ?_, ?_⟩
  · unfold u D
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  · unfold u
    rw [mulVec_mulVec, dd]
  · have move : z ᵥ* D = D *ᵥ z := by
      calc
        _ = z ᵥ* Dᵀ := congrArg (fun M => z ᵥ* M)
          (show Dᵀ = D from dt).symm
        _ = _ := vecMul_transpose D z
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, move]

end

section

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def trEnergy (M : Matrix ι κ ℝ) :=
  ∑ i, ∑ j, (M i j)^2

/-!

## Credit for a one-sided residual

Range finding controls DA. A probe sees DAD. The second D on the right looks like an extra burden on the estimate. To compare the two, write E(M) for the sum of the squares of the entries of M, the squared Frobenius norm. We will account for every lost square without choosing a new basis.

**Lemma 49.11 · Row lengths as a trace.** For any real rectangular matrix M, E(M) is the trace of MMᵀ.

**Proof.** Entry i on the diagonal of MMᵀ is obtained by pairing row i of M with itself. Summing the resulting squared lengths counts every entry once.
-/

theorem trEnergyTrace (M : Matrix ι κ ℝ) :
    trEnergy M = (M * Mᵀ).trace := by
  unfold trEnergy
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, (M i j)^2) = (M * Mᵀ) i i
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => sq (M i j)

/-!

**Lemma 49.12 · A projected row length.** Let B be a symmetric idempotent on the column labels of M. The energy of MB is the trace of MBMᵀ.

**Proof.** Apply Lemma 49.11 to MB. Its transpose is BᵀMᵀ. The two middle factors multiply to BBᵀ, which is B by symmetry and idempotence.
-/

theorem trProjectedEnergy (M : Matrix ι κ ℝ)
    (B : Matrix κ κ ℝ) (sym : Bᵀ = B) (idem : B * B = B) :
    trEnergy (M * B) = (M * B * Mᵀ).trace := by
  rw [trEnergyTrace, transpose_mul, sym, ← Matrix.mul_assoc,
    Matrix.mul_assoc M B B, idem]

variable [DecidableEq ι] [DecidableEq κ]

/-!

**Theorem 49.13 · The exact cost of the second projection.** With Q, P and D as in Lemma 49.7, the difference between E(DA) and E(DAD) is E(DAP). In particular E(DAD) is at most E(DA). Equality holds precisely when DAP vanishes.

**Proof.** Set M = DA. Lemma 49.12 evaluates E(MD) and E(MP). Add their traces and collect the factors M on the left and Mᵀ on the right. The middle sum D+P is the identity, leaving the trace of MMᵀ. This is E(M). The energy E(MP) is nonnegative, and is zero exactly when every entry of MP is zero. This last assertion follows by applying the zero-sum test to the sums of squares in the rows. Equality therefore means that A takes the chosen subspace back into it, even when A is not symmetric.
-/

theorem trComplementLoss (A : Matrix ι ι ℝ)
    (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    let M := D * A
    trEnergy M - trEnergy (M * D) = trEnergy (M * P) ∧
    trEnergy (M * D) ≤ trEnergy M ∧
    (trEnergy (M * D) = trEnergy M ↔ M * P = 0) := by
  intro P D M
  obtain ⟨pt, dt, pp, dd, _, _, whole⟩ := trProjectors Q h
  have split : trEnergy (M * P) + trEnergy (M * D) =
      trEnergy M := by
    rw [trProjectedEnergy M P pt pp, trProjectedEnergy M D dt dd,
      ← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, whole,
      Matrix.mul_one, ← trEnergyTrace]
  have nn : 0 ≤ trEnergy (M * P) :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨by linarith, by linarith, ?_⟩
  have test : 0 < trEnergy (M * P) ↔ M * P ≠ 0 :=
    trEnergyPos (M * P)
  constructor
  · intro eq
    by_contra ne
    have := test.mpr ne
    linarith
  · intro zero
    have z : trEnergy (M * P) = 0 := by simp [zero, trEnergy]
    linarith

/-!

**Corollary 49.14 · Testing invariance with vectors.** The obstruction DAP vanishes if and only if D annihilates A applied to every vector of the form Px. In this case P fixes each such output.

**Proof.** Multiplication by DAP computes D applied to A(Px). If DAP is zero, every output is zero. Conversely test the formula on each coordinate vector. The resulting outputs are exactly the columns of DAP, so all entries vanish. Finally Dy = y−Py, hence Dy vanishes exactly when Py = y.
-/

theorem trInvariant (A P : Matrix ι ι ℝ) :
    (1 - P) * A * P = 0 ↔
      ∀ x : ι → ℝ, P *ᵥ (A *ᵥ (P *ᵥ x)) =
        A *ᵥ (P *ᵥ x) := by
  have test (x : ι → ℝ) :
      ((1 - P) * A * P) *ᵥ x = 0 ↔
        P *ᵥ (A *ᵥ (P *ᵥ x)) = A *ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec,
      one_mulVec, sub_eq_zero, eq_comm]
  constructor
  · intro h x
    apply (test x).mp
    rw [h, zero_mulVec]
  · intro h
    ext i j
    have v := congrFun ((test (Pi.single j 1)).mpr
      (h (Pi.single j 1))) i
    rw [mulVec_single_one] at v
    exact v

end

section

open Matrix

variable {ι : Type} [Fintype ι]

/-!

## A condition on second moments

We say that a real probe z is isotropic when its coordinate products are integrable, each coordinate has second moment one and distinct coordinates have product of mean zero. We do not require the separate means to vanish. Example 49.18 will illustrate this distinction with a coordinate probe.

**Lemma 49.15 · Reading a matrix entry by entry.** For any real square B and vector x, the dot product of x with Bx is the sum of Bᵢⱼ xᵢ xⱼ over all ordered pairs. For a sign vector the formula agrees with the reading used in Chapter 47.

**Proof.** Expand the matrix product row by row. Distribute the factor xᵢ over the sum in row i and rearrange the three real factors. For a sign vector the last two factors multiply to the character of the ordered pair.
-/

theorem trExpandReading (B : Matrix ι ι ℝ) :
    (∀ x : ι → ℝ, dotProduct x (B *ᵥ x) =
      ∑ i, ∑ j, B i j * (x i * x j)) ∧
    (∀ z : ι → Bool, dotProduct (trCoordinate z) (B *ᵥ trCoordinate z) =
      trRealProbe B z) := by
  have expand (x : ι → ℝ) :
      dotProduct x (B *ᵥ x) = ∑ i, ∑ j, B i j * (x i * x j) := by
    rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  exact ⟨expand, fun z => expand (trCoordinate z)⟩

variable [LinearOrder ι]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-!

**Theorem 49.16 · A trace without symmetry.** For any fixed real square B and isotropic Z the reading ZᵀBZ is integrable and its expectation is the trace of B.

**Proof.** In the formula of Lemma 49.15 each term is an integrable coordinate product multiplied by a fixed scalar. There are finitely many terms. Integrate each row separately. The diagonal product contributes Bᵢᵢ, since its expectation before multiplication is one. Every other contribution is zero. Summing the row integrals gives the trace.
-/

theorem trIsotropicMean (B : Matrix ι ι ℝ) (Z : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ)
    (iso : ∀ i j, (∫ ω, Z ω i * Z ω j ∂μ) =
      if i = j then 1 else 0) :
    let T := fun ω => dotProduct (Z ω) (B *ᵥ Z ω)
    Integrable T μ ∧ (∫ ω, T ω ∂μ) = B.trace := by
  intro T
  have each (i j) : Integrable
      (fun ω => B i j * (Z ω i * Z ω j)) μ :=
    (prod i j).const_mul _
  have row (i) : Integrable
      (fun ω => ∑ j, B i j * (Z ω i * Z ω j)) μ :=
    integrable_finsetSum _ fun j _ => each i j
  unfold T
  simp only [(trExpandReading B).1]
  refine ⟨integrable_finsetSum _ fun i _ => row i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => row i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => each i j)]
  change (∑ j, ∫ ω, B i j * (Z ω i * Z ω j) ∂μ) = B i i
  simp_rw [integral_const_mul, iso]
  simp

variable [IsProbabilityMeasure μ] {κ : Type} [Fintype κ]
    [DecidableEq κ]

/-!

**Theorem 49.17 · An unbiased correction for every fixed pilot.** Let Q have orthonormal columns and let Z have the stated isotropic law with Q fixed. Add the trace of the compression to the dot product of DZ with its image under A. This estimate is integrable and has mean equal to the trace of A.

**Proof.** Lemma 49.7 supplies a complementary projector. Proposition 49.10 identifies the second term with a quadratic reading of DAD at Z. By Theorem 49.16 this term has mean the trace of DAD. The first term is constant on this probability space, so integrating it preserves its value. Theorem 49.8 adds the two traces. If the pilot is random, these hypotheses must hold under the probe law for the realized pilot. Isotropy of the marginal probe alone is insufficient.
-/

theorem trFixedPilot (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) (Z : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ)
    (iso : ∀ i j, (∫ ω, Z ω i * Z ω j ∂μ) =
      if i = j then 1 else 0) :
    let D := 1 - Q * Qᵀ
    let u := fun ω => D *ᵥ Z ω
    let T := fun ω => (Qᵀ * A * Q).trace +
      dotProduct (u ω) (A *ᵥ u ω)
    Integrable T μ ∧ (∫ ω, T ω ∂μ) = A.trace := by
  intro D u T
  let c := (Qᵀ * A * Q).trace
  let B := D * A * D
  let Y := fun ω => dotProduct (Z ω) (B *ᵥ Z ω)
  have both : Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = B.trace :=
    trIsotropicMean B Z prod iso
  have eq : T = fun ω => c + Y ω := by
    funext ω
    exact congrArg (c + ·) (trOneRead A Q h (Z ω)).2.2.symm
  rw [eq]
  refine ⟨(integrable_const c).add both.1, ?_⟩
  rw [integral_add (integrable_const c) both.1, both.2]
  rw [integral_const, probReal_univ, one_smul]
  exact (trTraceSplit A Q h).2.2.symm

end

section

open Matrix

variable {n : ℕ}

noncomputable def trSpike (j i : Fin n) : ℝ :=
  if j = i then Real.sqrt (n : ℝ) else 0

/-!

## A probe that chooses its own pilot

**Example 49.18 · Isotropic with a nonzero mean.** In n positive dimensions choose j uniformly and use the jth coordinate vector scaled by the square root of n. Every coordinate has positive mean. The matrix of second moments is the identity.

**Proof.** Fix i. In the sum of the ith coordinate over j only j = i contributes, giving the square root of n. Divide by n to get a positive mean. For the product of coordinates i and k, only j = i can again contribute. Its contribution is zero when i and k differ, and n otherwise. Dividing by n gives the claimed entries. All these finite sums have finite absolute moments.
-/

theorem trSpikeLaw (hn : 0 < n) :
    (∀ i : Fin n, 0 < (∑ j, trSpike j i) / (n : ℝ)) ∧
    (∀ i k : Fin n, (∑ j, trSpike j i * trSpike j k) /
      (n : ℝ) = if i = k then 1 else 0) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro i
    have e : (∑ j, trSpike j i) = Real.sqrt (n : ℝ) := by
      simp [trSpike]
    rw [e]
    exact div_pos (Real.sqrt_pos.mpr pos) pos
  · intro i k
    rw [Finset.sum_eq_single i]
    · by_cases eq : i = k
      · subst k
        simp only [trSpike, ite_true, ← sq, Real.sq_sqrt pos.le,
          div_self pos.ne']
      · simp [trSpike, eq]
    · intro j _ hj
      simp [trSpike, hj]
    · simp

noncomputable def trPilotColumn (j : Fin n) :
    Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ => if j = i then 1 else 0

/-!

**Counterexample 49.19 · An isotropic probe with zero residual.** Estimate the trace of the identity in dimension n greater than one. Use the same j to choose both the coordinate probe of Example 49.18 and the single unscaled basis column. The algorithm returns one for every j. The trace is n.

**Proof.** The chosen column has squared length one, so the compression of the identity is the one by one identity. The probe is a multiple of that column. Its coefficient in the basis is the square root of n. Reconstructing the probe from this coefficient leaves the zero residual. Hence the correction is zero. Summing the diagonal of the identity gives n, strictly larger than one. Even averaging over every pilot outcome cannot repair the discrepancy. The marginal second moments in Example 49.18 survive, but conditioning on the basis reveals j.
-/

theorem trSpikeBias (hn : 1 < n) (j : Fin n) :
    let Q := trPilotColumn j
    let A : Matrix (Fin n) (Fin n) ℝ := 1
    let u := (1 - Q * Qᵀ) *ᵥ trSpike j
    Qᵀ * Q = 1 ∧ u = 0 ∧
    (Qᵀ * A * Q).trace + dotProduct u (A *ᵥ u) = 1 ∧
    A.trace = (n : ℝ) ∧ 1 < A.trace := by
  intro Q A u
  have gram : Qᵀ * Q = 1 := by
    ext a b
    have e : a = b := Subsingleton.elim _ _
    subst b
    simp [Q, trPilotColumn, Matrix.mul_apply]
  have coeff (k : Fin 1) :
      (Qᵀ *ᵥ trSpike j) k = Real.sqrt (n : ℝ) := by
    simp [Q, trPilotColumn, mulVec, dotProduct, trSpike]
  have zero : u = 0 := by
    unfold u
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero]
    funext i
    change trSpike j i =
      ∑ k, Q i k * (Qᵀ *ᵥ trSpike j) k
    simp_rw [coeff]
    simp [Q, trPilotColumn, trSpike]
  have t : A.trace = (n : ℝ) := by
    simp [A, Matrix.trace]
  refine ⟨gram, zero, ?_, t, ?_⟩
  · rw [zero, show A = 1 from rfl, Matrix.mul_one, gram]
    simp [Matrix.trace]
  · rw [t]
    exact_mod_cast hn

end

section

open Matrix

variable {ι : Type} [Fintype ι]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-!

## A variance bound for the actual correction

**Lemma 49.20 · Integrating any reading of the signs.** If Z has the uniform law on the full sign cube, the expectation of any real function of Z is its sum over the cube divided by the number of vertices.

**Proof.** Each singleton of the cube is measurable, so a real function on this finite space is measurable. Pass to the distribution of Z. On every subset its probability is the counting measure of the subset divided by the number of vertices. Pulling that constant out of the integral leaves the ordinary sum. The cube has one vertex even when the index set is empty.
-/

theorem trUniformCube [DecidableEq ι] (Z : Ω → ι → Bool)
    (law : HasLaw Z (uniformOn Set.univ) μ)
    (f : (ι → Bool) → ℝ) :
    (∫ ω, f (Z ω) ∂μ) =
      (∑ z, f z) / (Fintype.card (ι → Bool) : ℝ) := by
  have fm : Measurable f := measurable_of_countable _
  have unif : uniformOn (Set.univ : Set (ι → Bool)) =
      (Fintype.card (ι → Bool) : ENNReal)⁻¹ • Measure.count := by
    ext s hs
    rw [uniformOn_univ, smul_apply, smul_eq_mul]
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  rw [← integral_map law.aemeasurable fm.aestronglyMeasurable,
    law.map_eq, unif, integral_smul_measure, integral_count,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

variable [LinearOrder ι] [IsProbabilityMeasure μ]

/-!

**Proposition 49.21 · Transporting the census.** For a fixed real symmetric matrix B, the quadratic reading of a uniform sign probe on any probability space is square integrable with mean the trace. Its variance is twice E(B) less twice the sum of its squared diagonal entries.

**Proof.** The function on the cube is bounded, because it takes finitely many values. Its composition with the random signs is measurable up to a null set. The bound and the finite mass give square integrability. Apply Lemma 49.20 first to the quadratic reading and then to its squared difference from the trace. Theorem 47.16 evaluates both finite averages. The second average is the variance because the first one was the trace.
-/

theorem trSignsOnSpace (B : Matrix ι ι ℝ) (sym : Bᵀ = B)
    (Z : Ω → ι → Bool) (law : HasLaw Z (uniformOn Set.univ) μ) :
    let T := fun ω => trRealProbe B (Z ω)
    MemLp T 2 μ ∧ (∫ ω, T ω ∂μ) = B.trace ∧
    variance T μ = 2 * (trEnergy B - ∑ i, (B i i)^2) := by
  intro T
  have bm : Measurable (trRealProbe B) := measurable_of_countable _
  have tm : AEMeasurable T μ := bm.comp_aemeasurable law.aemeasurable
  obtain ⟨C, hC⟩ :=
    (Set.finite_range (fun z => ‖trRealProbe B z‖)).bddAbove
  have square : MemLp T 2 μ := by
    apply MemLp.of_bound tm.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun ω => hC ⟨Z ω, rfl⟩
  have entry (i j) : B i j = B j i :=
    congrArg (fun M => M j i) sym
  have mean : (∫ ω, T ω ∂μ) = B.trace :=
    (trUniformCube Z law (trRealProbe B)).trans
      (trRealSignVariance B entry).1
  refine ⟨square, mean, ?_⟩
  rw [variance_eq_integral tm, mean]
  exact (trUniformCube Z law
    (fun z => (trRealProbe B z - B.trace)^2)).trans
    (trRealSignVariance B entry).2

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-!

**Theorem 49.22 · The conditional error of s corrections.** Fix real symmetric A and a basis Q with orthonormal columns. Take s positive, with pairwise independent uniform sign probes. Add the exact trace contribution to the average of the s complementary readings. This estimator is square integrable, its mean is the trace of A and its variance is at most twice E(DA) divided by s.

**Proof.** Put B = DAD. Transposing reverses the order of the three symmetric factors and gives back B. By Lemma 49.15 and Proposition 49.10 the reading on a projected probe is the sign reading for B. Applying this same measurable function separately to independent pairs preserves their independence. Proposition 49.21 gives the common law of the first two moments. Theorem 48.6 therefore divides the variance by s and keeps the mean. The constant contribution completes the trace by Theorem 49.8 and leaves the variance unchanged. Discarding the subtracted diagonal squares and applying Theorem 49.13 gives the claimed upper bound.
-/

theorem trSignCorrections {s : ℕ} (hs : 0 < s)
    (A : Matrix ι ι ℝ) (sym : Aᵀ = A)
    (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1)
    (Z : Fin s → Ω → ι → Bool)
    (law : ∀ i, HasLaw (Z i) (uniformOn Set.univ) μ)
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) μ) :
    let D := 1 - Q * Qᵀ
    let u := fun i ω => D *ᵥ trCoordinate (Z i ω)
    let X := fun i ω => dotProduct (u i ω) (A *ᵥ u i ω)
    let T := fun ω => (Qᵀ * A * Q).trace + trBatch X ω
    MemLp T 2 μ ∧ (∫ ω, T ω ∂μ) = A.trace ∧
      variance T μ ≤ 2 * trEnergy (D * A) / s := by
  intro D u X T
  let c := (Qᵀ * A * Q).trace
  let B := D * A * D
  have dt : Dᵀ = D := (trProjectors Q h).2.1
  have bt : Bᵀ = B := by
    unfold B
    rw [transpose_mul, transpose_mul, sym, dt, Matrix.mul_assoc]
  have eq (i : Fin s) : X i = trRealProbe B ∘ Z i := by
    funext ω
    exact (trOneRead A Q h (trCoordinate (Z i ω))).2.2.symm.trans
      ((trExpandReading B).2 (Z i ω))
  have fm : Measurable (trRealProbe B) := measurable_of_countable _
  have pair : Pairwise fun i j => IndepFun (X i) (X j) μ := by
    intro i j ne
    rw [eq i, eq j]
    exact (ind ne).comp fm fm
  let v := 2 * (trEnergy B - ∑ i, (B i i)^2)
  have moments (i : Fin s) :
      MemLp (X i) 2 μ ∧ (∫ ω, X i ω ∂μ) = B.trace ∧
      variance (X i) μ = v := by
    rw [eq i]
    exact trSignsOnSpace B bt (Z i) (law i)
  obtain ⟨sq, e, var⟩ := trBatchLaw X hs
    (fun i => (moments i).1) pair (fun i => (moments i).2.1)
    (fun i => (moments i).2.2)
  refine ⟨(memLp_const c).add sq, ?_, ?_⟩
  · unfold T
    rw [integral_add (integrable_const c)
      (sq.integrable (by norm_num)), e, integral_const,
      probReal_univ, one_smul]
    exact (trTraceSplit A Q h).2.2.symm
  · unfold T
    rw [variance_const_add sq.aestronglyMeasurable c, var]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact (sub_le_self _ (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _)).trans (trComplementLoss A Q h).2.1

end

section

variable {J : Type} [Fintype J]

/-!

## Returning the pilot to the experiment

**Proposition 49.23 · Finite pilot laws.** Suppose a pilot has finitely many possible outputs with nonnegative probabilities adding to one. For each output take a square-integrable estimate with mean t on its own probe space. The weighted mean of the estimates is t and the mean squared error of the two-stage procedure is the weighted sum of the probe variances.

**Proof.** On each branch, integrating the estimate gives t. Multiply by the probability of that branch and add. Pulling t out of the sum leaves total mass one. On the same branch, subtracting t centers the estimate exactly. Its square is integrable by square integrability of the estimate and of constants on a probability space. Thus the integrated squared error equals the branch variance. Average this second identity using the same weights. There is no contribution from changes in the conditional mean, even when the number of probes varies by branch.
-/

theorem trPilotRisk (w : J → ℝ) (mass : ∑ j, w j = 1)
    {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (T : ∀ j, Ω j → ℝ) (sq : ∀ j, MemLp (T j) 2 (μ j))
    (t : ℝ) (mean : ∀ j, (∫ x, T j x ∂μ j) = t) :
    (∑ j, w j * ∫ x, T j x ∂μ j) = t ∧
    (∀ j, Integrable (fun x => (T j x - t)^2) (μ j)) ∧
    (∑ j, w j * ∫ x, (T j x - t)^2 ∂μ j) =
      ∑ j, w j * variance (T j) (μ j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [mean]
    rw [← Finset.sum_mul, mass, one_mul]
  · intro j
    have e : MemLp (fun x => T j x - t) 2 (μ j) :=
      (sq j).sub (memLp_const t)
    exact (memLp_two_iff_integrable_sq
      e.aestronglyMeasurable).mp e
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [variance_eq_integral (sq j).aemeasurable, mean]

/-!

**Corollary 49.24 · Budget the average residual.** Suppose the hypotheses of Proposition 49.23 hold and the jth variance is at most twice a nonnegative amount eⱼ divided by a fixed positive probe count s. If the weighted average of these amounts is at most L then the unconditional mean squared error is at most 2L/s.

**Proof.** Use Proposition 49.23. Multiplication by nonnegative branch probabilities preserves each variance bound. Add the inequalities and pull the factor 2/s in front of the sum. This factor is nonnegative, so the bound by L applies. With the measurements of Theorem 49.22, eⱼ can be taken as E(DⱼA). Thus a bound on the average residual suffices. The exact variance can be smaller because the diagonal was discarded.
-/

theorem trAverageResidual (w : J → ℝ) (nn : ∀ j, 0 ≤ w j)
    (mass : ∑ j, w j = 1)
    {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (T : ∀ j, Ω j → ℝ) (sq : ∀ j, MemLp (T j) 2 (μ j))
    (t : ℝ) (mean : ∀ j, (∫ x, T j x ∂μ j) = t)
    (s : ℕ) (hs : 0 < s) (e : J → ℝ) (L : ℝ)
    (cap : ∀ j, variance (T j) (μ j) ≤ 2 * e j / s)
    (budget : ∑ j, w j * e j ≤ L) :
    (∑ j, w j * ∫ x, (T j x - t)^2 ∂μ j) ≤ 2 * L / s := by
  rw [(trPilotRisk w mass μ T sq t mean).2.2]
  have pos : 0 < (s : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ ∑ j, w j * (2 * e j / s) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (cap j) (nn j)
    _ = 2 * (∑ j, w j * e j) / s := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left budget (by norm_num)) pos.le

end

section

open scoped MeasureTheory

/-!

## What changes with a continuous pilot?

A list of branch probabilities does not describe a random basis that takes uncountably many values. We can work directly on the joint probability space. Write G for the information revealed by the pilot, meaning the σ-algebra of events observable at that stage. Conditional expectation given G assigns to an integrable reading a G-measurable function whose integral on every event of G agrees with the integral of the reading there. All identities between such functions are understood up to null sets. The conditional variance of T is the conditional expectation of the squared difference between T and its conditional mean.

**Theorem 49.25 · No between-pilot term.** Let T be a square-integrable estimate on a probability space. If its conditional mean given G equals a constant t almost surely, its mean is t and its variance equals the integral of its conditional variance. This is also its mean squared error about t.

**Proof.** The whole space is an event of G. Integrating the conditional mean on this event gives both the original mean and t. The conditional centering agrees almost surely with subtraction of t, so the two squared differences also agree almost surely. They are integrable since T and the constant are square integrable. Integrate the conditional expectation of the squared difference over the whole space. The defining property removes the conditioning, and the almost sure equality gives the ordinary squared error about t. Since t equals the mean, this is the variance.
-/

theorem trJointPilot {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (le : G ≤ m)
    (T : Ω → ℝ) (sq : MemLp T 2 μ) (t : ℝ)
    (fixed : μ[T | G] =ᵐ[μ] fun _ => t) :
    let E := fun ω => (T ω - (μ[T | G]) ω)^2
    let V := μ[E | G]
    (∫ ω, T ω ∂μ) = t ∧ Integrable E μ ∧ Integrable V μ ∧
      (∫ ω, V ω ∂μ) = (∫ ω, (T ω - t)^2 ∂μ) ∧
      variance T μ = ∫ ω, V ω ∂μ := by
  intro E V
  have mean : (∫ ω, T ω ∂μ) = t := by
    rw [← integral_condExp (f := T) le, integral_congr_ae fixed]
    simp
  have agree : E =ᵐ[μ] fun ω => (T ω - t)^2 := by
    filter_upwards [fixed] with ω eq
    change (T ω - (μ[T | G]) ω)^2 = _
    rw [eq]
  have centered : MemLp (fun ω => T ω - t) 2 μ :=
    sq.sub (memLp_const t)
  have int : Integrable E μ :=
    ((memLp_two_iff_integrable_sq
      centered.aestronglyMeasurable).mp centered).congr agree.symm
  have total : (∫ ω, V ω ∂μ) = ∫ ω, (T ω - t)^2 ∂μ :=
    (integral_condExp (μ := μ) (f := E) le).trans
      (integral_congr_ae agree)
  refine ⟨mean, int, integrable_condExp, total, ?_⟩
  rw [variance_eq_integral sq.aemeasurable, mean, total]

end

section

open Matrix

/-!

**Example 49.26 · A pilot returning no columns.** If the pilot fails, use the empty basis. The compression has trace zero and the complementary probe is the original probe. In particular no division by the number of columns is required.

**Proof.** Take the column labels to be the empty type. The Gram matrix agrees with the identity since there are no entries to compare. The product in the other order sums over no columns, so each entry is zero. Consequently D is the identity. The trace of the compression is a sum over no diagonal entries. Theorem 49.17 now applies to a fresh probe on this branch just as on any other branch.
-/

theorem trNoColumns {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    let Q : Matrix ι (Fin 0) ℝ := 0
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 0 ∧ (Qᵀ * A * Q).trace = 0 ∧
      (1 - Q * Qᵀ) *ᵥ z = z := by
  intro Q
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    exact Fin.elim0 i
  · simp [Q]
  · simp [Q]
  · simp [Q]

/-!

**Exercise 49.27 · What disappears with the failures?** A pilot returns the full basis or no basis with equal probabilities. The matrix has both diagonal entries zero and both off-diagonal entries one. Use one fresh uniform sign pair on the empty branch. What mean squared error does one obtain if only full-basis runs are reported? Compare it with the error of the procedure on all runs. Hint. Compute the correction before averaging over the pilot.

**Solution.** The trace is zero. The full basis captures the whole matrix, giving zero error. With no columns the reading is twice the product of the signs. The four values are two, minus two, minus two and two. The mean is still zero and the squared error is always four. The average over both branches is two. Reporting only the full-basis runs would therefore give zero and miss the entire error of the original procedure.
-/

theorem trDroppedRuns :
    let T := fun x y : ℝ => 2 * x * y
    let R := trMean4 (fun x y => (T x y)^2)
    trMean4 T = 0 ∧ R = 4 ∧
      (1/2 : ℝ) * 0 + (1/2 : ℝ) * R = 2 ∧
      (0 : ℝ) < (1/2 : ℝ) * R := by
  norm_num [trMean4]

end

/-!
# 50. An inverse accuracy law for positive matrices

An error bound proportional to the inverse square root of the sample count is natural for an ordinary mean. We can improve it for a positive semidefinite input by spending part of the query budget on the subspace in Chapter 49. The following calculation gives a constant-confidence version of the Hutch++ principle.

**Figure 50 · Two sources of improvement.** Randomized range finding reduces the expected squared residual. Independent averaging reduces its contribution by a second factor.

## Two inverse factors

Let the eigenvalues decrease from largest to smallest and write τ for their sum. For k positive and below the dimension, the eigenvalue at position k+1 is at most τ divided by k+1. Multiply this bound by each tail eigenvalue and sum. The sum of the squared tail is at most τ² divided by k+1. The inequality remains true for an empty tail.

Use a Gaussian pilot of width 2k+1 to sketch the range. The oversampling parameter of Chapter 33 is k+1. The expected squared Frobenius residual is at most twice the squared tail, hence at most 2τ² divided by k+1. If the proposed budget reaches n we can always use the exact coordinate strategy instead. Rank deficiency causes no problem, since Q is a basis of the actual image and the argument bounds its residual.

Apply the independent correction of Chapter 49 with s probes. The unconditional mean squared error is at most 4τ² divided by s(k+1). Both factors in the denominator came from estimates of different objects. One measures a randomized approximation error, the other the variance of an average. No high-probability guarantee on the pilot was needed to multiply these estimates.
-/

def trTail : List Nat → Nat
  | [] => 0
  | x :: xs => x*x + trTail xs

/-!

**Lemma 50.1 · A finite spectral tail estimate.** Suppose every member x of a finite list satisfies hx ≤ t and the sum is at most t. Then h times the sum of squares is at most t squared.

**Proof.** Multiply the hypothesis for x by x and add over the list. This gives t times the tail sum as an intermediate upper bound. Use the remaining hypothesis. The intended application takes h equal to k+1 and t equal to the trace in common integer units.
-/

theorem trTailBound (xs : List Nat) (h t : Nat)
    (a : ∀ x ∈ xs, h*x ≤ t) (b : xs.sum ≤ t) :
    h * trTail xs ≤ t*t := by
  suffices h * trTail xs ≤ t*xs.sum from
    Nat.le_trans this (Nat.mul_le_mul_left t b)
  clear b
  induction xs with
  | nil => simp [trTail]
  | cons x xs ih =>
    simp only [trTail,List.sum_cons,Nat.mul_add]
    rw [← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (a x (by simp)))
      (ih (by intro y hy; exact a y (by simp [hy])))

/-!
## A budget you can use

Take ε equal to the reciprocal of an integer u at least one. Use k = s = 6u. Chebyshev bounds the probability of error exceeding ετ by 4u² divided by s(k+1), at most one ninth. The number of products is at most 30u+2. If the trace vanishes the positive semidefinite matrix is zero and the estimator returns zero exactly. For general accuracy round u up from the reciprocal. Repetition with independent pilots and probes and taking a median yields logarithmic dependence on inverse failure probability by Chapter 48.

**Proposition 50.2 · Clear the probability bound.** With the stated k and s, nine times the numerator of the Chebyshev estimate is at most the denominator. The maximum product count is 30u+2.

**Proof.** The denominator is 36u²+6u. Twice the pilot width plus the number of corrections is twice 12u+1, then another 6u.
-/

theorem trHutch (u : Nat) :
    9*(4*(u*u)) ≤ (6*u)*(6*u+1) ∧
    2*(2*(6*u)+1)+6*u = 30*u+2 := by
  rw [Nat.mul_add,Nat.mul_one]
  have h : 6*u*(6*u) = 36*(u*u) := by
    change 6*u*(6*u) = (6*6)*(u*u)
    ac_rfl
  rw [h]
  omega

/-!

**Exercise 50.3 · A break-even check.** For reciprocal accuracy u compare this conservative budget with the single-group sign bound of Chapter 48. Determine when the displayed linear budget is no larger than the quadratic one for positive integer u.

**Solution.** At one the budgets are 32 and 16. At two they are 62 and 64. For u at least two the quadratic expression 16u² is at least 32u, enough to cover 30u+2. These are upper bounds. The identity example of Chapter 49 still favors signs alone.
-/

theorem trBreakEven (u : Nat) (h : 2 ≤ u) :
    30*u+2 ≤ 16*(u*u) := by
  have e := Nat.mul_le_mul_right u h
  omega

/-!

**Exercise 50.4 · A fixed total budget.** Suppose the available count beyond two is 8k₀ and you can choose k and s with 4k+s = 8k₀. Show that the simplified variance denominator ks is maximized at k equal to k₀.

**Solution.** Substitute s from the constraint. The difference between 4k₀² and ks is four times the square of k−k₀. The exact denominator has k+1 in place of k, so the recommendation is for the simplified model. Scaling a theoretical budget is different from measuring actual run time.
-/

theorem trBalance (k s u : Int) (h : 4*k+s = 8*u) :
    k*s ≤ 4*(u*u) := by
  have p : 0 ≤ (k-u)*(k-u) := by
    cases Int.le_total 0 (k-u) with
    | inl hp => exact Int.mul_nonneg hp hp
    | inr hn =>
      have f : 0 ≤ -(k-u) := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg f f
  have q := congrArg (fun z => k*z) h
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul] at p q
  rw [Int.mul_left_comm k 4 k, Int.mul_left_comm k 8 u] at q
  rw [Int.mul_comm u k] at p
  omega

/-!

**Corollary 50.5 · The complete crossover test.** For positive integer u, the linear count is no larger exactly for u at least two.

**Proof.** The forward direction only has to exclude one. At one the proposed cost exceeds the competing count by sixteen. The reverse implication is the inequality proved in Exercise 50.3. The four evaluated budgets certify both sides of the transition.
-/

theorem trCrossover (u : ℕ) (hu : 0 < u) :
    (30*u+2 ≤ 16*(u*u) ↔ 2 ≤ u) ∧
    30*1+2 = 32 ∧ 16*(1*1) = 16 ∧
    30*2+2 = 62 ∧ 16*(2*2) = 64 := by
  refine ⟨⟨?_, trBreakEven u⟩, by decide⟩
  intro h
  by_contra hn
  have he : u = 1 := by omega
  subst u
  omega

/-!

**Proposition 50.6 · When the maximum is attained.** For a positive integer u and nonnegative integer counts satisfying 4k+s = 8u, the unique maximizer of ks is k = u and s = 4u. This pair also has strictly positive counts.

**Proof.** Substitute 8u−4k for s in 4u²−ks. Completing the square gives 4(k−u)². Compute this difference over the integers so subtraction is exact. The previous inequality proves the bound, and equality forces the square to vanish. The constraint then determines s. Conversely the displayed pair uses 8u units and attains 4u². In Lean the cast back to natural numbers is safe because the products contain no subtractions.
-/

theorem trOptimalSplit (k s u : ℕ) (hu : 0 < u)
    (h : 4*k+s = 8*u) :
    4*(u:ℤ)^2 - (k:ℤ)*s = 4*((k:ℤ)-u)^2 ∧
    0 < 4*u ∧ 4*u+4*u = 8*u ∧ u*(4*u) = 4*u^2 ∧
    k*s ≤ 4*u^2 ∧ (k*s = 4*u^2 ↔ k = u ∧ s = 4*u) := by
  have he : (s:ℤ) = 8*u - 4*k := by omega
  have gap : 4*(u:ℤ)^2 - (k:ℤ)*s = 4*((k:ℤ)-u)^2 := by
    rw [he]
    ring
  refine ⟨gap, by omega, by omega, by ring, ?_, ?_⟩
  · have hb := trBalance k s u (by omega)
    rw [pow_two]
    exact_mod_cast hb
  · constructor
    · intro heq
      have hz : (k:ℤ)*s = 4*(u:ℤ)^2 := by exact_mod_cast heq
      rw [hz, sub_self] at gap
      have hz' : ((k:ℤ)-u)^2 = 0 := by omega
      have hk := sub_eq_zero.mp (sq_eq_zero_iff.mp hz')
      omega
    · rintro ⟨rfl, rfl⟩
      ring

section

open Matrix

/-!

## The two ends of the spectrum

Knowing the trace does not tell us where the eigenvalues are concentrated. Put a mark after the first k of them, starting the numbering at zero. Every value to the right of the mark has a certificate. There are at least k+1 values, including the value itself, that are as large.

**Lemma 50.7 · The price of a place in line.** Let a be a decreasing list of n nonnegative real numbers, allowing ties, with sum t. At every index j at least k, the quantity (k+1)aⱼ is at most t. Hence k+1 times the sum of squares from index k onward is at most t².

**Proof.** The prefix ending at j has j+1 entries, each at least aⱼ. Its sum is at most the sum of the entire list by nonnegativity. Replace j+1 by the smaller k+1. For the second assertion multiply the resulting bound by aⱼ and sum on the tail. The sum of that tail is at most t. When k reaches or exceeds n the tail is empty, so neither part requires a fictitious last eigenvalue.
-/

theorem trSortedCap {n : ℕ} (a : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ a i) (ord : Antitone a) (k : ℕ) :
    let t := ∑ i, a i
    (∀ j : Fin n, k ≤ j.val → ((k : ℝ)+1) * a j ≤ t) ∧
    ((k : ℝ)+1) * (∑ j : Fin n with k ≤ j.val, (a j)^2) ≤ t^2 := by
  intro t
  have sub (S : Finset (Fin n)) : ∑ i ∈ S, a i ≤ t :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun i _ _ => nn i)
  have cap (j : Fin n) (hj : k ≤ j.val) :
      ((k : ℝ)+1) * a j ≤ t := by
    calc
      _ ≤ ((j.val : ℝ)+1) * a j :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.add_le_add_right hj 1) (nn j)
      _ = ∑ _i ∈ Finset.Iic j, a j := by
        rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic]
        simp only [Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ i ∈ Finset.Iic j, a i :=
        Finset.sum_le_sum fun i hi => ord (Finset.mem_Iic.mp hi)
      _ ≤ t := sub _
  refine ⟨cap, ?_⟩
  let S := Finset.univ.filter (fun j : Fin n => k ≤ j.val)
  calc
    _ ≤ t * ∑ j ∈ S, a j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (cap j (Finset.mem_filter.mp hj).2) (nn j)
    _ ≤ t^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (sub S)
        (Finset.sum_nonneg fun i _ => nn i)

variable {ι : Type} [Fintype ι]

/-!

**Theorem 50.8 · A tail bound in trace units.** For a real positive semidefinite matrix let a be the list of its eigenvalues in decreasing order, with multiplicity. The squared tail after k entries is at most the squared trace divided by k+1.

**Proof.** Positive semidefiniteness makes each eigenvalue nonnegative. The spectral theorem gives the trace as their sum. Changing from the original index labels to consecutive ranks only permutes this sum. Apply Lemma 50.7 to that ordered list and divide by k+1.
-/

theorem trSpectralRemainder [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (k : ℕ) :
    let a := h.isHermitian.eigenvalues₀
    (∑ j : Fin (Fintype.card ι) with k ≤ j.val, (a j)^2) ≤
      A.trace^2 / ((k : ℝ)+1) := by
  intro a
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have same (i : ι) : h.isHermitian.eigenvalues i =
      a (e.symm i) := rfl
  have nn (j) : 0 ≤ a j := by
    have le := h.eigenvalues_nonneg (e j)
    rwa [same, e.symm_apply_apply] at le
  have tot : A.trace = ∑ j, a j := by
    calc
      _ = ∑ i, h.isHermitian.eigenvalues i := by
        simpa using h.isHermitian.trace_eq_sum_eigenvalues
      _ = ∑ j, a j := e.symm.sum_comp a
  rw [le_div_iff₀ (by positivity : 0 < (k : ℝ)+1),
    mul_comm, tot]
  exact (trSortedCap a nn h.isHermitian.eigenvalues₀_antitone k).2

/-!

**Corollary 50.9 · No relative scale.** A positive semidefinite real matrix has trace zero if and only if the matrix vanishes.

**Proof.** By Theorem 47.33 a zero trace forces the sum of the squares of the entries to be at most zero. If any entry were nonzero that sum would be positive by Lemma 47.34. Conversely the zero matrix has zero on its diagonal. This settles the case in which a relative error calculation would divide by zero.
-/

theorem trNoScale [LinearOrder ι] (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    A.trace = 0 ↔ A = 0 := by
  constructor
  · intro eq
    by_contra ne
    have cap := (trRealBudget A h).2
    rw [eq, zero_pow (by decide : 2 ≠ 0)] at cap
    exact (not_lt_of_ge cap) ((trEnergyPos A).mpr ne)
  · rintro rfl
    simp

/-!

**Proposition 50.10 · A dimension cap.** For any square matrix A the trace is the sum of the dot products of coordinate vectors with their images under A. In dimension at most 30u+2 this computation uses at most the stated budget of products even if positivity is unavailable.

**Proof.** The coordinate vectors are the columns of the identity. Apply Proposition 49.9 to this basis. Compression by the identity leaves A unchanged. There is one product for each column, hence exactly as many as there are coordinate labels. An empty index set gives an empty sum.
-/

theorem trCoordinatesExact [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u : ℕ) (small : Fintype.card ι ≤ 30*u+2) :
    let Q : Matrix ι ι ℝ := 1
    A.trace = ∑ j, dotProduct (fun i => Q i j)
      (A *ᵥ (fun i => Q i j)) ∧
    (Finset.univ : Finset ι).card ≤ 30*u+2 := by
  intro Q
  constructor
  · simpa only [Q, transpose_one, Matrix.one_mul,
      Matrix.mul_one] using trPayColumns A (1 : Matrix ι ι ℝ)
  · rwa [Finset.card_univ]

end

section

open scoped MeasureTheory

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-!

## From an average residual to a tail probability

A pilot can occasionally choose a poor subspace. How do we account for these outcomes without throwing them away? Let F be the squared Frobenius norm of the one-sided residual. First keep its expectation as a parameter. This separates the guarantee required of the pilot from the work done by the fresh probes.

**Theorem 50.11 · Paying for the residual once.** Let T be a square integrable output whose conditional mean given the pilot information G is t. Suppose that its conditional variance is at most 2F/s almost surely, where s is positive and F is integrable. The unconditional mean is t. Both the variance and the mean squared error about t are at most twice the expected F divided by s.

**Proof.** By Theorem 49.25 the conditional variance is integrable and its integral equals both quantities of interest. Integrate the assumed inequality and move the constants outside the integral. The upper bound from Theorem 49.22 is of exactly the required form on a fixed branch. Here the hypotheses refer to the joint law, so the conclusion requires a conditional variance estimate on that law.
-/

theorem trOneResidual {G : MeasurableSpace Ω} (le : G ≤ m)
    (T F : Ω → ℝ) (sq : MemLp T 2 μ) (ok : Integrable F μ)
    (t s : ℝ) (pos : 0 < s)
    (center : μ[T | G] =ᵐ[μ] fun _ => t)
    (risk : μ[fun ω => (T ω - (μ[T | G]) ω)^2 | G] ≤ᵐ[μ]
      fun ω => 2 * F ω / s) :
    (∫ ω, T ω ∂μ) = t ∧
    variance T μ = (∫ ω, (T ω - t)^2 ∂μ) ∧
    s * variance T μ ≤ 2 * ∫ ω, F ω ∂μ := by
  obtain ⟨mean, _, int, err, var⟩ :=
    trJointPilot (m := m) (μ := μ) le T sq t center
  have bound := integral_mono_ae int
    ((ok.const_mul (2 : ℝ)).div_const s) risk
  rw [integral_div, integral_const_mul] at bound
  refine ⟨mean, var.trans err, ?_⟩
  rw [var, mul_comm]
  exact (le_div_iff₀ pos).mp bound

/-!

**Corollary 50.12 · Two factors in the denominator.** Under the preceding hypotheses with expected F at most 2t²/(k+1), the mean squared error is at most 4t² divided by s(k+1), for any natural k.

**Proof.** Multiply the conclusion of Theorem 50.11 by the positive number k+1. Replace the expected energy by its bound and cancel the matching factor. Divide by the positive product s(k+1). The two factors have different origins. Only s was used in the conditional calculation.
-/

theorem trTwoFactors {G : MeasurableSpace Ω} (le : G ≤ m)
    (T F : Ω → ℝ) (sq : MemLp T 2 μ) (ok : Integrable F μ)
    (t s : ℝ) (pos : 0 < s) (k : ℕ)
    (center : μ[T | G] =ᵐ[μ] fun _ => t)
    (risk : μ[fun ω => (T ω - (μ[T | G]) ω)^2 | G] ≤ᵐ[μ]
      fun ω => 2 * F ω / s)
    (pilot : (∫ ω, F ω ∂μ) ≤ 2*t^2 / ((k : ℝ)+1)) :
    (∫ ω, T ω ∂μ) = t ∧
    variance T μ = (∫ ω, (T ω - t)^2 ∂μ) ∧
    variance T μ ≤ 4*t^2 / (s*((k : ℝ)+1)) := by
  obtain ⟨mean, eq, cap⟩ :=
    trOneResidual (m := m) (μ := μ) le T F sq ok t s pos center risk
  have hk : 0 < (k : ℝ)+1 := by positivity
  have pay := (le_div_iff₀ hk).mp pilot
  refine ⟨mean, eq, (le_div_iff₀ (mul_pos pos hk)).mpr ?_⟩
  calc
    _ = s * variance T μ * ((k : ℝ)+1) := by ring
    _ ≤ 2 * (∫ ω, F ω ∂μ) * ((k : ℝ)+1) :=
      mul_le_mul_of_nonneg_right cap hk.le
    _ ≤ 4*t^2 := by linarith

/-!

**Lemma 50.13 · Choosing a reciprocal.** Given positive real accuracy ε, take the least natural u at least 1/ε. Then u is positive, uε is at least one, and the budget 30u+2 is strictly less than 30/ε+32.

**Proof.** The ceiling of a positive number is at least one. Its lower bound gives uε at least one after multiplication by ε. Its strict upper bound is 1/ε+1. Substitute this into the budget, keeping the strict inequality even for an integral reciprocal.
-/

theorem trReciprocal (ε : ℝ) (he : 0 < ε) :
    let u := ⌈1/ε⌉₊
    0 < u ∧ 1 ≤ (u : ℝ)*ε ∧
      30*(u : ℝ)+2 < 30/ε+32 := by
  intro u
  have p : 0 < 1/ε := by positivity
  have lo : 1/ε ≤ (u : ℝ) := Nat.le_ceil _
  have hi : (u : ℝ) < 1/ε+1 := Nat.ceil_lt_add_one p.le
  refine ⟨by exact_mod_cast p.trans_le lo, (div_le_iff₀ he).mp lo, ?_⟩
  rw [show (30 : ℝ)/ε = 30*(1/ε) by ring]
  linarith

/-!

**Theorem 50.14 · One run at prescribed accuracy.** Suppose a square integrable estimate has mean t positive. Take u positive with uε at least one and ε positive. If its variance satisfies the bound of Corollary 50.12 with k and s both 6u, the probability of absolute error at least εt is at most one ninth.

**Proof.** Chebyshev divides the variance by (εt)². Since uε is at least one, the product 6u(6u+1)ε² is at least 36. Multiply both sides of the proposed bound by the positive denominators. The remaining comparison is 36t² at most 6u(6u+1)ε²t². This last step explains why the trace disappeared from the product count.
-/

theorem trOneNinth (T : Ω → ℝ) (sq : MemLp T 2 μ)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (mean : (∫ ω, T ω ∂μ) = t) (u : ℕ) (hu : 0 < u)
    (rounds : 1 ≤ (u : ℝ)*ε)
    (cap : variance T μ ≤
      4*t^2 / (6*(u : ℝ)*(6*(u : ℝ)+1))) :
    μ.real {ω | ε*t ≤ |T ω - t|} ≤ 1/9 := by
  let d := 6*(u : ℝ)*(6*(u : ℝ)+1)
  have pd : 0 < d := by unfold d; positivity
  have den : 36 ≤ d*ε^2 := by
    have q := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1)
      rounds
    unfold d
    nlinarith only [q, show 0 ≤ (u : ℝ)*ε^2 by positivity]
  have budget : variance T μ / (ε*t)^2 ≤ 1/9 := by
    calc
      _ ≤ (4*t^2/d) / (ε*t)^2 :=
        div_le_div_of_nonneg_right cap (sq_nonneg _)
      _ ≤ 1/9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [div_mul_eq_mul_div, div_le_iff₀ pd]
        linarith only [mul_le_mul_of_nonneg_right den (sq_nonneg t)]
  have prob := meas_ge_le_variance_div_sq sq (mul_pos he ht)
  rw [mean] at prob
  have fin := prob.trans (ENNReal.ofReal_le_ofReal budget)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top fin).trans
    (le_of_eq (ENNReal.toReal_ofReal (by norm_num)))

end

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-!

## A confidence parameter is a second decision

**Theorem 50.15 · Independent repetitions.** Take 2r+1 mutually independent measurable outputs with the same positive mean t. Make each run with the value of u in Theorem 50.14, requiring its second moment and variance hypotheses for each output. The median is unique at each outcome. Its probability of error greater than εt is at most 1/(4·2ʳ).

**Proof.** The complement of the closed acceptance interval is exactly the event of error strictly greater than εt. It lies inside the event with weak inequality in Theorem 50.14. Thus its probability is at most one ninth, hence at most one eighth. Lemma 48.15 gives independence of the failure events. Theorem 48.12 bounds the probability that a median fails. Lemma 48.9 supplies uniqueness even with ties. The independence assumption is on the complete outputs. Generating new corrections while reusing the same pilot need not give this assumption.
-/

theorem trIndependentPilots {r : ℕ}
    (Y : Fin (2*r+1) → Ω → ℝ)
    (meas : ∀ i, Measurable (Y i)) (ind : iIndepFun Y μ)
    (sq : ∀ i, MemLp (Y i) 2 μ)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (mean : ∀ i, (∫ ω, Y i ω ∂μ) = t) (u : ℕ) (hu : 0 < u)
    (rounds : 1 ≤ (u : ℝ)*ε)
    (cap : ∀ i, variance (Y i) μ ≤
      4*t^2 / (6*(u : ℝ)*(6*(u : ℝ)+1))) :
    (∀ ω, ∃! y, trIsMedian r (fun i => Y i ω) y) ∧
    μ.real {ω | ∃ y, trIsMedian r (fun i => Y i ω) y ∧
      ε*t < |y-t|} ≤ 1 / (4 * 2^r) := by
  have event (y : ℝ) :
      ε*t < |y-t| ↔ y ∉ Set.Icc (t-ε*t) (t+ε*t) := by
    rw [← not_le, abs_le, Set.mem_Icc]
    exact not_congr (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith))
  refine ⟨fun ω => trOneMedian (fun i => Y i ω), ?_⟩
  simp_rw [event]
  apply trMedianRisk Y _ _ (trIndependentMisses Y meas ind _ _)
  intro i
  have tail := trOneNinth (Y i) (sq i) ht he (mean i)
    u hu rounds (cap i)
  have incl : {ω | Y i ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ⊆
      {ω | ε*t ≤ |Y i ω - t|} :=
    fun ω bad => ((event (Y i ω)).mpr bad).le
  exact (measureReal_mono (μ := μ) incl).trans
    (tail.trans (by norm_num))

/-!

**Exercise 50.16 · A nonintegral reciprocal.** A matrix of dimension 80,000 is tested at relative accuracy 3/40. You want the confidence estimate of Theorem 50.15 to give failure probability at most one thousandth. Find the smallest r justified by the displayed bound and count the maximum products using that r. Would a single exact sweep be cheaper?

**First hint.** Round the reciprocal before multiplying by six. **Second hint.** For minimality compare the denominator at r with its value one step earlier.

**Solution.** The reciprocal is 40/3. Its ceiling is 14, so k and s are both 84. Each pilot uses 169 products, and at most 169 more are needed for its compression. The 84 fresh probes bring the total to 422. At r equal to seven the denominator is 512. At eight it is 1024. Since the denominator is increasing, the first acceptable choice is eight. Seventeen runs cost at most 7,174 products, fewer than the 80,000 products of a coordinate sweep. This is a comparison of query counts only.
-/

theorem trRoundedExample :
    ⌈1/((3:ℝ)/40)⌉₊ = 14 ∧
    2*(6*14)+1 = (169 : ℕ) ∧
    169+169+84 = (422 : ℕ) ∧
    (∀ r : ℕ, 1 / (4 * (2:ℝ)^r) ≤ 1/1000 ↔ 8 ≤ r) ∧
    (2*8+1)*422 = (7174 : ℕ) ∧ (7174 : ℕ) < 80000 := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide⟩
  · rw [Nat.ceil_eq_iff (by decide : (14 : ℕ) ≠ 0)]
    norm_num
  · intro r
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor
    · intro bound
      by_contra! h
      have small := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show r ≤ 7 by omega)
      linarith
    · intro large
      have big := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) large
      linarith

end

section

open scoped InnerProductSpace

/-!

## What can a single new column accomplish?

The tail estimate of Chapter 33 says more than the trace application requires. For the latter we can work with the residual energy alone. The following argument explains which properties of a fresh column suffice. Its hypotheses are moment inequalities. Checking them for a given sampling law is a separate task.

Fix all columns seen up to the present. In an orthonormal eigenbasis write xᵢ for the part of the image of vector i still outside the sampled range, bᵢ for its length and f for the sum of bᵢ². Each bᵢ is at most the corresponding eigenvalue because projection onto the orthogonal complement is a contraction. Thus the sum of the lengths is at most the trace t. We will compare the next projection with a trial correction that depends on a single fresh column.

**Lemma 50.17 · The cubic sum pays for the square.** If nonnegative lengths bᵢ sum to at most t and the sum of their squares is f, then f² is at most t times the sum of their cubes.

**Proof.** Write s for the sum of the lengths and c for the sum of their cubes. Cauchy–Schwarz applied to the square roots and the lengths times their square roots gives f² at most sc. The desired bound follows from s at most t and the nonnegativity of c. There is no division by f, so this also covers a range already captured.
-/

theorem trCubicGain {ι : Type} [Fintype ι] (b : ι → ℝ)
    (nn : ∀ i, 0 ≤ b i) {t : ℝ} (mass : ∑ i, b i ≤ t) :
    (∑ i, (b i)^2)^2 ≤ t * ∑ i, (b i)^3 := by
  let x := fun i => Real.sqrt (b i)
  have a (i) : x i ^ 2 = b i := Real.sq_sqrt (nn i)
  have p (i) : x i * (x i * b i) = b i ^ 2 := by
    rw [← mul_assoc, ← sq, a, sq]
  have q (i) : (x i * b i)^2 = b i ^ 3 := by
    rw [mul_pow, a]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    x (fun i => x i * b i)
  simp_rw [p, q, a] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right mass
    (Finset.sum_nonneg fun i _ => pow_nonneg (nn i) _))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!

**Lemma 50.18 · A comparison that tolerates a zero column.** Let R be a linear contraction annihilating the new residual column w. For any vector x, scalar c and observed coordinate z, the squared length of Rx is at most

‖x‖² − 2c z⟪x,w⟫ + c² z²‖w‖².

**Proof.** Apply R to x−czw. The result is Rx because Rw vanishes. By contraction, the squared length of Rx does not exceed that of the trial vector. Expand the latter squared length using the real inner product. In particular, when w is zero no normalization of w is needed. The trial coefficient is used for analysis only.
-/

theorem trPilotTrial (R : E →ₗ[ℝ] E)
    (contract : ∀ y, ‖R y‖ ≤ ‖y‖)
    (x w : E) (kill : R w = 0) (c z : ℝ) :
    ‖R x‖^2 ≤ ‖x‖^2 - (2*c)*(z*⟪x,w⟫_ℝ) +
      c^2*(z^2*‖w‖^2) := by
  have le := contract (x - (c*z) • w)
  rw [map_sub, map_smul, kill, smul_zero, sub_zero] at le
  have h := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  exact h.trans_eq (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-!

**Proposition 50.19 · An expected gain from two moments.** Let the old vector x have length b. Write w for a random new column and z for one random real coordinate. Suppose R is a random linear contraction annihilating w. Assume the output squared length is integrable. The two products z⟪x,w⟫ and z²‖w‖² must also be integrable, with first mean b² and second mean at most 3f. For t positive, three times t² times the expected squared length of Rx is at most 3t²b²−2tb³+fb².

**Proof.** In Lemma 50.18 take c equal to b/(3t). Integrate the inequality. The linear term contributes −2cb². The final coefficient c² is nonnegative, so the quadratic term contributes at most 3fc². Multiply by 3t² and cancel the positive denominator. Independence between z and w has not been used. In the intended application the sampled column actually depends on z.
-/

theorem trColumnGain (x : E) (w : Ω → E) (z : Ω → ℝ)
    (R : Ω → E →ₗ[ℝ] E) (contract : ∀ ω y, ‖R ω y‖ ≤ ‖y‖)
    (kill : ∀ ω, R ω (w ω) = 0)
    (ok : Integrable (fun ω => ‖R ω x‖^2) μ)
    {t f : ℝ} (ht : 0 < t)
    (ok1 : Integrable (fun ω => z ω * ⟪x,w ω⟫_ℝ) μ)
    (ok2 : Integrable (fun ω => (z ω)^2 * ‖w ω‖^2) μ)
    (first : (∫ ω, z ω * ⟪x,w ω⟫_ℝ ∂μ) = ‖x‖^2)
    (second : (∫ ω, (z ω)^2 * ‖w ω‖^2 ∂μ) ≤ 3*f) :
    3*t^2 * (∫ ω, ‖R ω x‖^2 ∂μ) ≤
      3*t^2*‖x‖^2 - 2*t*‖x‖^3 + f*‖x‖^2 := by
  let c := ‖x‖ / (3*t)
  have e := (integrable_const (μ := μ) (‖x‖^2)).sub
    (ok1.const_mul (2*c))
  have b := ok2.const_mul (c^2)
  have le := integral_mono ok (e.add b) (fun ω =>
    trPilotTrial (R ω) (contract ω) x (w ω) (kill ω) c (z ω))
  rw [integral_add' e b, integral_sub' (integrable_const _)
    (ok1.const_mul (2*c)), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, first] at le
  have ub := le.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left second (sq_nonneg c)))
  refine (mul_le_mul_of_nonneg_left ub
    (by positivity : 0 ≤ 3*t^2)).trans_eq ?_
  unfold c
  field_simp

end

section

open scoped MeasureTheory

/-!

## How the gain accumulates

**Theorem 50.20 · A step for the whole energy.** Suppose the lengths bᵢ are nonnegative and sum to at most t. Let f be the sum of their squares. If each expected new squared length yᵢ satisfies the conclusion of Proposition 50.19, then 3t² times the sum of the yᵢ is at most 3t²f−f².

**Proof.** Sum the bounds. Their first terms add to 3t²f. Their last terms add to f². The middle terms subtract twice t times the sum of the cubes. By Lemma 50.17 this subtracts at least 2f². The net decrease on this scale is at least f². There is no assumption of independence between the new lengths.
-/

theorem trWholeGain {ι : Type} [Fintype ι] (b y : ι → ℝ)
    {t : ℝ} (nn : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i ≤ t)
    (each : ∀ i, 3*t^2*y i ≤
      3*t^2*(b i)^2 - 2*t*(b i)^3 +
        (∑ j, (b j)^2)*(b i)^2) :
    let f := ∑ i, (b i)^2
    3*t^2*(∑ i, y i) ≤ 3*t^2*f - f^2 := by
  intro f
  have total := Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at total
  unfold f
  linarith only [total, trCubicGain b nn mass]

/-!

**Lemma 50.21 · A stable reciprocal estimate.** Suppose a is positive, r is at least two, rx is at most a and ay is at most ax−x². Then (r+1)y is at most a.

**Proof.** Multiply the recurrence by r². The square (rx−a)² is nonnegative, so r²(ax−x²) is at most a(r−2)rx+a². Only now use rx at most a. Its coefficient is nonnegative and the bound becomes (r−1)a². Multiply by r+1. The factor (r+1)(r−1) is at most r². Cancel the positive factor r²a. This proof works even when x vanishes, and does not assume that the quadratic expression is increasing on the whole real line.
-/

theorem trGainStep {a r x y : ℝ} (ha : 0 < a) (hr : 2 ≤ r)
    (now : r*x ≤ a) (step : a*y ≤ a*x-x^2) :
    (r+1)*y ≤ a := by
  have rp : 0 < r := by linarith
  have bound : r^2*(a*y) ≤ (r-1)*a^2 := by
    calc
      _ ≤ r^2*(a*x-x^2) :=
        mul_le_mul_of_nonneg_left step (sq_nonneg _)
      _ ≤ a*(r-2)*(r*x) + a^2 := by
        linarith only [sq_nonneg (r*x-a)]
      _ ≤ a*(r-2)*a + a^2 :=
        add_le_add (mul_le_mul_of_nonneg_left now
          (mul_nonneg ha.le (sub_nonneg.mpr hr))) le_rfl
      _ = (r-1)*a^2 := by ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2*a)
  linarith only [mul_le_mul_of_nonneg_left bound
    (by positivity : 0 ≤ r+1), sq_nonneg a]

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-!

**Lemma 50.22 · Averaging a conditional step.** Let X be a square integrable current energy and Y an integrable next energy. Suppose that a times the conditional mean of Y given the information G is at most aX−X² almost surely. Then the ordinary means obey the recurrence in Lemma 50.21.

**Proof.** Integrate the conditional inequality. On the left, integrating over the whole space removes the conditioning. On the right, the mean of the square of X is at least the square of its mean by nonnegativity of variance. It is the minus sign on the square that allows the recurrence to pass to ordinary means.
-/

theorem trGainAverage {G : MeasurableSpace Ω} (le : G ≤ m)
    (X Y : Ω → ℝ) (sq : MemLp X 2 μ) (_int : Integrable Y μ)
    (a : ℝ)
    (step : ∀ᵐ ω ∂μ, a * (μ[Y | G]) ω ≤ a * X ω - (X ω)^2) :
    a * (∫ ω, Y ω ∂μ) ≤
      a * (∫ ω, X ω ∂μ) - (∫ ω, X ω ∂μ)^2 := by
  have left : Integrable (μ[Y | G]) μ := integrable_condExp
  have lin := (sq.integrable (by norm_num)).const_mul a
  have quad := (memLp_two_iff_integrable_sq
    sq.aestronglyMeasurable).mp sq
  have h := integral_mono_ae (left.const_mul a)
    (lin.sub quad) step
  rw [integral_const_mul, integral_condExp le,
    integral_sub' lin quad, integral_const_mul] at h
  have nonneg := variance_nonneg X μ
  rw [variance_eq_sub sq] at nonneg
  exact h.trans (sub_le_sub_left (sub_nonneg.mp nonneg) _)

/-!

**Theorem 50.23 · A trace budget without a rank test.** Suppose the energies Xⱼ are square integrable, their initial mean is at most t² with t positive, and each conditional update obeys the bound of Theorem 50.20 with current energy Xⱼ. Then the expected energy after j columns is at most 3t²/(j+3). At j equal to 2k+1 this implies the pilot hypothesis of Corollary 50.12.

**Proof.** Set a equal to 3t². At zero columns the claim is the initial bound. Apply Lemma 50.22 and use Lemma 50.21 with r equal to j+3. This gives the next step of induction. For the stated width it remains to compare 3/(2k+4) with 2/(k+1). The difference after clearing denominators has numerator k+5 and is positive. This argument gives a trace bound. It does not imply the sharper tail-dependent estimate of Chapter 33.
-/

theorem trPilotSchedule (G : ℕ → MeasurableSpace Ω)
    (le : ∀ j, G j ≤ m) (X : ℕ → Ω → ℝ)
    (sq : ∀ j, MemLp (X j) 2 μ) {t : ℝ} (ht : 0 < t)
    (init : (∫ ω, X 0 ω ∂μ) ≤ t^2)
    (step : ∀ j, ∀ᵐ ω ∂μ,
      3*t^2 * (μ[X (j+1) | G j]) ω ≤
        3*t^2 * X j ω - (X j ω)^2) :
    (∀ j, (∫ ω, X j ω ∂μ) ≤ 3*t^2 / ((j : ℝ)+3)) ∧
    (∀ k : ℕ, (∫ ω, X (2*k+1) ω ∂μ) ≤
      2*t^2 / ((k : ℝ)+1)) := by
  have all (j : ℕ) :
      ((j : ℝ)+3) * (∫ ω, X j ω ∂μ) ≤ 3*t^2 := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact mul_le_mul_of_nonneg_left init (by norm_num)
    | succ j ih =>
      have gain := trGainAverage (le j) _ _ (sq j)
        ((sq (j+1)).integrable (by norm_num)) _ (step j)
      have bound := trGainStep (by positivity : 0 < 3*t^2)
        (by linarith [Nat.cast_nonneg (α := ℝ) j] :
          2 ≤ (j : ℝ)+3) ih gain
      rw [Nat.cast_succ, add_right_comm (j : ℝ) 1 3]
      exact bound
  constructor
  · intro j
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact all j
  · intro k
    have h := all (2*k+1)
    push_cast at h
    have pos : 0 < 2*(k : ℝ)+1+3 := by positivity
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ (k : ℝ)+1),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg t),
      sq_nonneg t]

end

/-!
# 51. Exchange the pilot and the test

The first h columns in an independent sample played the role of pilot, and later columns were reserved for correction. These columns may have been identically distributed. Does the arbitrary order of exchangeable observations have to influence the estimate?

**Figure 51 · A leave-one-out split.** Each row shows a different choice of test column. The other two columns train that row’s approximation. Different rows reuse observations.

## Average over a hidden permutation

Generate m independent isotropic probes. Given the probes, select a uniformly random index J and use all columns except J to construct a subspace. For each j let Pⱼ be the projector found without using column j. Form Tⱼ by taking the exact trace on that projector and adding the single observation from its complement using the omitted column. For a fixed j, conditioning on all other probes gives E Tⱼ = τ. This remains true for T indexed by the independent J.

Instead of choosing J, take the average of all Tⱼ. This is the conditional expectation of the single randomly chosen estimate given the data. Its mean squared error cannot increase. Indeed for fixed observations the average squared error about τ equals the squared error of the average plus the average squared deviation about the average. Taking expectations proves the assertion. This symmetrization is central to XTrace. Efficient implementation and normalization of projected probes require additional work. We analyze the unnormalized version.
-/

def trDev (x t : Int) := (x-t)*(x-t)

/-!

**Theorem 51.1 · Symmetrization on a pair.** Four times the squared error of the average of x and y about t, expressed without fractions, plus the squared difference of x and y is twice the sum of their individual squared errors.

**Proof.** Center both observations. Expand the square of their sum and the square of their difference. The two cross products cancel. This is the two-observation instance of the conditional variance decomposition.
-/

theorem trSymmetry (x y t : Int) :
    trDev (x+y) (2*t) + trDev x y =
      2*(trDev x t + trDev y t) := by
  have e : x+y-2*t = (x-t)+(y-t) := by omega
  have f : x-y = (x-t)-(y-t) := by omega
  unfold trDev
  rw [e,f]
  generalize x-t = a
  generalize y-t = b
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm b a]
  omega

/-!
## What exchangeability does not give

The Tⱼ use almost the same pilot data. They are generally correlated. If their variance is v and every distinct pair has covariance c, the variance of their average is (v+(m−1)c) divided by m. To derive it, expand the square of the centered sum and count m diagonal pairs and m(m−1) ordered off-diagonal pairs. Cauchy–Schwarz gives c at most v, consistent with the symmetrization argument. A reduction by m would require a different bound.

For a concrete calculation take the identity on a plane and two independent sign probes. Each pilot spans one diagonal line. If the probes are parallel, each correction vanishes. If they are perpendicular, each correction is two. The estimates agree for every outcome. The symmetrized estimate is unbiased and has variance one, exactly the variance of either constituent. Reporting a standard error from the spread of these two numbers alone would give zero.
-/

def trLeave (parallel : Bool) : Nat := if parallel then 1 else 3

/-!

**Exercise 51.2 · A deceptive error bar.** Verify that rescaling the two equal estimates by subtracting the true trace gives a squared error of one in both cases. Compare with their squared difference.

**Solution.** Parallel probes give the estimate one and perpendicular probes give three. Subtracting two gives minus one and one. In either case exchanging the probes leaves the estimate unchanged. The paired difference gives no information about the remaining error.
-/

theorem trPaired (p : Bool) :
    trDev (trLeave p) 2 = 1 ∧
    trDev (trLeave p) (trLeave p) = 0 := by
  cases p <;> decide

/-!
## Share the expensive products

Form Y = AΩ and choose a thin basis Q for its range. Also form AQ. For a leave-one-out subspace contained in the range of Y, write its basis as Q times a small matrix Uⱼ with orthonormal columns. The exact contribution uses Uⱼᵀ(QᵀAQ)Uⱼ. For the complementary measurement compute the coefficients c of the omitted probe in that subspace. The product of A with the projected probe is the corresponding column of Y minus (AQ)Uⱼc. All m estimates now cost at most 2m products in total. Although Q depends on all probes, the particular projector reconstructed from it must equal the one built from the retained columns alone.

**Lemma 51.3 · Shared product accounting.** For m pilot columns whose joint image has rank r at most m, the initial sketch and the products with the joint basis fit in a budget of 2m.

**Proof.** The two blocks have m and r columns respectively. The remaining formulas use linear combinations of stored columns. Arithmetic and storage for the small matrices are outside this particular count.
-/

theorem trShare (m r : Nat) (h : r ≤ m) : m+r ≤ 2*m := by
  omega

/-!

**Exercise 51.4 · A rank loss.** Supply three columns in a plane for which dropping one distinguished column changes the rank but dropping either other column does not. Why should a program hesitate before inverting all triangular factors?

**Solution.** Use the first basis vector twice and the second once. The two columns left after removing the second basis vector have determinant zero. The other two pairs are bases. A common full-rank assumption would therefore fail for one of the leave-one-out problems. Use a basis for the actual image in each case.
-/

theorem trRankLoss :
    let det := fun a b c d : Int => a*d-b*c
    det 1 1 0 0 = 0 ∧ det 1 0 0 1 = 1 := by
  decide
noncomputable def trRankAfter (C : Fin 3 → ℝ × ℝ) (i : Fin 3) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (C '' {j | j ≠ i}))

/-!

**Example 51.5 · Rank after each deletion.** Number the columns of the plane matrix from zero. If columns zero and one are the first unit vector and column two is the second unit vector, deleting zero, one or two gives ranks two, two and one respectively.

**Proof.** For a deletion at index i, define rank as the dimension of the span of the images of all indices different from i. Deleting either copy of the first unit vector leaves the other copy and the second unit vector. Any pair of real coordinates is the sum of those two vectors scaled by the corresponding coordinates. The span is the whole plane, which has dimension two. Deleting index two leaves a singleton image. Its one nonzero vector spans a line. Recording the two equal columns by their indices is essential here. Removing the vector from an unindexed set would remove both copies at once.
-/

theorem trDeletedRanks :
    let C : Fin 3 → ℝ × ℝ := fun i => if i = 2 then (0,1) else (1,0)
    trRankAfter C 0 = 2 ∧ trRankAfter C 1 = 2 ∧ trRankAfter C 2 =
      1 := by
  intro C
  have full (i : Fin 3) (h : i ≠ 2) : trRankAfter C i = 2 := by
    let S := Submodule.span ℝ (C '' {j | j ≠ i})
    have a : ((1,0) : ℝ × ℝ) ∈ S := by
      apply Submodule.subset_span
      by_cases hi : i = 0
      · exact ⟨1,by simp [hi],by simp [C]⟩
      · exact ⟨0,fun e => hi e.symm,by simp [C]⟩
    have b : ((0,1) : ℝ × ℝ) ∈ S :=
      Submodule.subset_span ⟨2,h.symm,by simp [C]⟩
    have top : S = ⊤ := by
      apply top_unique
      rintro ⟨x,y⟩ _
      simpa using S.add_mem (S.smul_mem x a) (S.smul_mem y b)
    change Module.finrank ℝ S = 2
    rw [top, finrank_top, Module.finrank_prod]
    simp
  refine ⟨full 0 (by decide), full 1 (by decide), ?_⟩
  have image : C '' {j | j ≠ 2} = {((1,0) : ℝ × ℝ)} := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact show C i = (1,0) from ite_eq_right hi
    · rintro (rfl : z = (1,0))
      exact ⟨0,by decide,by simp [C]⟩
  unfold trRankAfter
  rw [image]
  exact finrank_span_singleton (by simp)

/-!
# 52. All questions in one batch

A single matrix call may require a distributed synchronization. In such a system it matters whether the entire query block can be specified before seeing any response. We distinguish a nonadaptive list of questions from an estimator that is linear in the returned answers. The list can be fixed while the computation performed on its answers is nonlinear.

## A two-sided reconstruction

For a real symmetric A draw three independent blocks Ω, Ψ and G. Ask for AΩ, AΨ and AG in one batch. Let Y = AΩ, W = ΨᵀA and M = ΨᵀY. Symmetry supplies W by transposing the second response. Define B = YM†W. This is a data-dependent approximation available before using G. Neither B nor its transpose requires another query. The trace of B equals the trace of M†WY by cyclic permutation of compatible rectangular factors.

Use the columns g of G as fresh sign probes and return the exact trace of B plus the mean of gᵀ(A−B)g. Conditional on the first two blocks the answer is unbiased. The conditional variance is bounded by twice the squared Frobenius norm of A−B divided by the number of corrections. Indeed Chapter 46 replaces the residual by its symmetric part and taking this part is an orthogonal projection in the Frobenius inner product. This gives a nonadaptive estimator even if the approximation is a poor one.

## When is recovery exact?

Let A = UΛUᵀ have rank r, with U orthonormal and Λ invertible. Suppose UᵀΩ has full row rank and ΨᵀU has full column rank. Write L = ΨᵀU and R = ΛUᵀΩ. Then M = LR. From MM†M = M, multiply by a left inverse of L and a right inverse of R to obtain RM†L = I. It follows that B = URM†LΛUᵀ equals A. Independent Gaussian tests with at least r columns each meet these rank conditions almost surely. This exact identity does not bound the effect of a nearly singular core in floating point.
-/

def trOuter (u v : Int) := (u*u,u*v,v*u,v*v)

/-!

**Lemma 52.1 · A rank one check.** If a matrix is the outer product of an integral vector with itself, using its two scalar test responses x and y gives a core xy. The crossed product of the response vectors equals the core times the original matrix.

**Proof.** The components of the two responses are ux,vx and uy,vy. Multiplying one from each and moving the two test factors next to each other leaves the required coordinate of the original outer product. Division is justified only for a nonzero core.
-/

theorem trOuterEntry (u v x y : Int) :
    (u*x)*(v*y) = (x*y)*(trOuter u v).2.1 := by
  unfold trOuter
  change (u*x)*(v*y) = (x*y)*(u*v)
  ac_rfl

/-!

**Exercise 52.2 · An unlucky sign sketch.** For A with all entries one on a plane, let both tests be independent pairs of signs. Find the probability that a scalar core vanishes. What does the pseudoinverse construction return for B in that event?

**Solution.** A test sum is nonzero on two of the four pairs. Both sums must survive, leaving four of sixteen outcomes. The core is zero in the other twelve. Its scalar pseudoinverse is zero and so is B. The independent correction remains valid. A sure recovery statement for continuous Gaussian tests would be wrong for these sign tests.
-/

theorem trCoreFailure :
    let survives := fun a b : Int => a+b ≠ 0
    survives 1 1 ∧ survives (-1) (-1) ∧
    ¬ survives 1 (-1) ∧ ¬ survives (-1) 1 ∧
    4^2-2^2 = 12 := by
  decide

/-!
## Confidence beyond repetition

Jiang, Pham, Woodruff and Zhang prove a high-probability nonadaptive trace bound for positive semidefinite input. In their NA-Hutch++ construction the number of products is of order

√log(1/δ) divided by ε, plus log(1/δ),

for relative accuracy ε and failure probability δ in the usual small-error regime. This is Theorem 1.1 of their paper. The proof uses a particular allocation of Gaussian sketches, a high-probability low-rank estimate and concentration for the remainder. The rank-one calculation here is no substitute for that estimate. In particular choosing three arbitrary small block widths does not confer the advertised guarantee.

For comparison put u equal to inverse accuracy and take log(1/δ) equal to v². The two terms in the published upper bound have scales uv and v². Repeating a constant-confidence inverse-accuracy method gives scale uv². The comparisons below concern these expressions, with no claim about the constants hidden in either theorem.

**Proposition 52.3 · Two confidence regimes.** If v ≤ u, the sum uv+v² is at most 2uv. If u ≤ v, it is at most twice v².

**Proof.** Multiply the ordering by v, which is nonnegative. Bound the smaller term by the larger and add.
-/

theorem trRegimes (u v : Nat) :
    (v ≤ u → u*v+v*v ≤ 2*(u*v)) ∧
    (u ≤ v → u*v+v*v ≤ 2*(v*v)) := by
  constructor <;> intro h <;>
    have e := Nat.mul_le_mul_right v h <;> omega

/-!

**Exercise 52.4 · Exact fallback.** Suppose n equals 5000, u equals 100 and v equals eight. Evaluate uv+v² and uv². Can you conclude that the nonadaptive method will beat exact recovery on this machine?

**Solution.** The scales are 864 and 6400. The exact method uses 5000 queries. Unknown constants, storage and solve costs prevent a run-time conclusion. The comparison can motivate a pilot performance experiment with all three implementations.
-/

theorem trQueryScales :
    100*8+8*8 = 864 ∧ 100*8*8 = 6400 ∧
    864 < 5000 ∧ 5000 < 6400 := by
  decide

/-!

**Corollary 52.5 · Recovery at every coordinate.** For a real vector w and scalar test readings x and y, the outer product of xw and yw is xy times the outer product of w with itself. Division by a nonzero core recovers this last matrix.

**Proof.** Fix any row i and column j. The entry is the product of wᵢx and wⱼy. Commuting the scalar factors gives xy times wᵢwⱼ. Equality of functions of the two indices now gives matrix equality, including zero coordinates. Only the recovery step uses cancellation. This is the role of the nonzero hypothesis in the second conjunct.
-/

theorem trCrossedMatrix {ι : Type*} (w : ι → ℝ) (x y : ℝ) :
    (fun i j => w i*x*(w j*y)) =
      (fun i j => x*y*(w i*w j)) ∧
    (x*y ≠ 0 → (fun i j => (w i*x*(w j*y))/(x*y)) =
      (fun i j => w i*w j)) := by
  have h (i j : ι) : w i*x*(w j*y) = x*y*(w i*w j) := by
    ring
  refine ⟨funext fun i => funext (h i), ?_⟩
  intro hn
  funext i j
  rw [h, mul_div_cancel_left₀ _ hn]

def trTestSum (p : Bool × Bool) : ℤ := trSign p.1 + trSign p.2

/-!

**Example 52.6 · The singular core event.** For the independent plane tests of Exercise 52.2, the chance of a zero core is three quarters. Every entry of the resulting rank one approximation vanishes on this event.

**Proof.** Each of the sixteen ordered pairs of sign pairs has equal weight. Exactly twelve have a vanishing product of sums. The scalar pseudoinverse is the reciprocal away from zero and zero at zero, precisely the total inverse on real numbers in Lean. In the all-ones matrix both entries of each response equal its test sum. Thus the product of the two responses with the intervening inverse has zero in every position when the core vanishes.
-/

theorem trCoreLaw :
    let Ω := (Finset.univ : Finset ((Bool × Bool) × Bool × Bool))
    let bad := Ω.filter fun z => trTestSum z.1 * trTestSum z.2 = 0
    (bad.card : ℚ) / Ω.card = 3/4 ∧
    ∀ x y : ℝ, x*y = 0 →
      (fun _ _ : Fin 2 => x * (x*y)⁻¹ * y) =
      (fun _ _ : Fin 2 => (0 : ℝ)) := by
  constructor
  · change ((12:ℕ) : ℚ) / ((16:ℕ) : ℚ) = 3/4
    norm_num
  · intro x y he
    simp [he]

/-!
# 53. The measure seen by a vector

For a real symmetric matrix A with eigenpairs (λᵢ,uᵢ), put a unit point mass at each eigenvalue and divide the sum by n. Integration of a function f against this empirical spectral measure gives tr f(A) divided by n. The method of Chapter 46 extends to this measurement as soon as we can evaluate a quadratic form involving f(A). Often the only available operation still multiplies by A.

## From a vector to weights

Fix a nonzero z. Put mass (uᵢᵀz)² divided by ‖z‖² at λᵢ. Parseval gives a probability measure. Its integral of f is zᵀf(A)z divided by ‖z‖². Rotating an eigenbasis inside a repeated eigenspace does not affect the total mass at that eigenvalue. It is the squared length of the projection onto the entire eigenspace, divided by ‖z‖².

The distinction between the two measures matters. A single vector can miss an eigenspace entirely. If z is a random sign vector in n dimensions its squared norm is n, so the expected vector measure equals the empirical measure. More generally mere isotropy alone suffices for the unnormalized quadratic measurement. Random division by a variable squared length can introduce bias.
-/

def trMoment (a b x y : Int) := a*x*x+b*y*y

/-!

**Lemma 53.1 · Two spectral masses.** For a diagonal plane operator with eigenvalues a and b and a vector (x,y), the first unnormalized moment is the sum of the eigenvalues times their squared coordinates. For a constant eigenvalue it is that value times the entire mass.

**Proof.** Expand the diagonal quadratic form. There is no mixed term. When the eigenvalues agree, factor out their common value. This verifies independence of the split between coordinates at a repeated eigenvalue.
-/

theorem trEqualMass (a x y : Int) :
    trMoment a a x y = a*(x*x+y*y) := by
  unfold trMoment
  rw [Int.mul_add,Int.mul_assoc,Int.mul_assoc a y y]

/-!

**Exercise 53.2 · Normalization bias.** In a plane choose the first axis with probability one quarter and the second with probability three quarters. Give the chosen vector squared length four or four thirds respectively, with a balanced sign. Check isotropy and evaluate the expected normalized Rayleigh quotient on the projector onto the first axis.

**Solution.** Each diagonal second moment is one. The mixed moment vanishes. After normalization the Rayleigh quotient is one for the first axis and zero for the second. Its expectation is one quarter while the empirical spectral integral is one half. The cleared checks use twelve equally likely axis tickets and lengths squared in thirds. A separate fair sign is chosen after each ticket. Section 53.6 gives a smaller equivalent experiment that records the signs explicitly.
-/

theorem trBiased :
    3*12 = 12*3 ∧ 9*4 = 12*3 ∧ 3*2 ≠ 12 := by
  decide

/-!
## How many moments identify a measure?

Suppose a probability measure is supported on at most k distinct real numbers. If another such measure has matching moments from degree zero through degree 2k−1, the two measures agree. Indeed the union of the supports contains at most 2k points. For a chosen point in that union, interpolate the function one there and zero at all the others by a polynomial of degree at most 2k−1. Equality of its two integrals gives equality of the two masses. Repeat at every point. This is an exact uniqueness statement. Interpolation at nearly coincident points need not be stable.

**Proposition 53.3 · Known nodes.** Two assignments of integer weights to the same pair of distinct integer nodes agree if their total and first moments agree.

**Proof.** Use the total to eliminate the second weight difference. The first moment then says the difference of the nodes times the difference of the first weights is zero. The first factor is nonzero. Substitute back to obtain the other equality.
-/

theorem trTwoNodes (a b x y u v : Int) (hab : a ≠ b)
    (s : x+y = u+v) (r : a*x+b*y = a*u+b*v) :
    x = u ∧ y = v := by
  have e := congrArg (fun t => b*t) s
  simp only [Int.mul_add] at e
  have p : (a-b)*(x-u) = 0 := by
    simp only [Int.sub_mul,Int.mul_sub]
    omega
  rcases Int.mul_eq_zero.mp p with q|q <;> omega

/-!

**Exercise 53.4 · Unknown nodes.** Give two different symmetric pairs of nodes with equal weights whose first moments match and whose second moments differ. Explain the implication for one-step quadrature.

**Solution.** The pairs at plus and minus one and at plus and minus three have first moment zero. Their second moments are one and nine. A single node at the common first moment integrates every linear function on either pair. That property cannot extend to every quadratic.
-/

theorem trMomentTrap :
    (-1 : Int)+1 = -3+3 ∧
    (-1 : Int)^2+1^2 ≠ (-3 : Int)^2+3^2 := by
  decide

noncomputable def trDiagonalAction (a b : ℝ) (u : ℝ × ℝ) :=
  (a*u.1, b*u.2)

/-!

**Lemma 53.5 · A repeated eigenvalue erases the coordinate split.** For the diagonal plane operator with real diagonal entries a and b, the quadratic form at (x,y) is ax²+by². For a=b it depends only on x²+y². Two vectors of equal squared length therefore have the same first moment in this case.

**Proof.** The operator sends (x,y) to (ax,by). Taking the inner product with (x,y) gives x(ax)+y(by). Commute the real factors and collect the two squares. With a repeated eigenvalue, factor out a. Now multiply the equality of the two squared lengths by a and expand each side to recover the corresponding quadratic form. The assertion includes the zero vector because it concerns the unnormalized moment.
-/

theorem trMomentReal (a b x y : ℝ) :
    let dot := fun u v : ℝ × ℝ => u.1*v.1 + u.2*v.2
    let u := (x,y)
    dot u (trDiagonalAction a b u) = a*x^2+b*y^2 ∧
    dot u (trDiagonalAction a a u) = a*dot u u ∧
    ∀ z w : ℝ, x^2+y^2 = z^2+w^2 →
      dot u (trDiagonalAction a a u) =
      dot (z,w) (trDiagonalAction a a (z,w)) := by
  dsimp [trDiagonalAction]
  refine ⟨by ring, by ring, ?_⟩
  intro z w h
  have wgt := congrArg (fun t : ℝ => a*t) h
  nlinarith only [wgt]

noncomputable def trSignedAxis (t : Fin 4) (s : Bool) : ℝ × ℝ :=
  let v : ℝ := if s then -1 else 1
  if t = 0 then (v*2,0) else (0,v*Real.sqrt (4/3))

noncomputable def trAxisAverage (f : ℝ → ℝ → ℝ) : ℝ :=
  let g := fun t s => f (trSignedAxis t s).1 (trSignedAxis t s).2
  ((g 0 true + g 0 false) + (g 1 true + g 1 false) +
   (g 2 true + g 2 false) + (g 3 true + g 3 false))/8

/-!

**Counterexample 53.6 · Isotropy before normalization.** Use four equally likely axis tickets, one for the first axis and three for the second. Flip an independent fair sign. Use length two on the first axis and the square root of four thirds on the second. The resulting vector is centered with identity second moment, but its normalized first-axis reading has mean one quarter.

**Proof.** Keep the sign separate from the axis ticket. This gives eight equally likely outcomes. Each ticket produces opposite vectors with equal weights, so the coordinate means vanish. The first coordinate contributes two squares of four and the second contributes six squares of four thirds. Both sums equal eight. The mixed product is always zero. The squared lengths are positive, so dividing the squared first coordinate by the squared length gives one on exactly the two first-axis outcomes. Its mean is two eighths, whereas the two eigenvalues of the projector have average one half. The twelve-ticket arithmetic in the exercise accounts for axis weights only. A ticket carrying its own fixed sign could not split the three first-axis tickets equally. Adding a separate fair sign removes that obstruction.
-/

theorem trAxisIsotropy :
    (∀ i, trSignedAxis i true = -trSignedAxis i false) ∧
    trAxisAverage (fun x _ => x) = 0 ∧ trAxisAverage (fun _ y => y) =
      0 ∧
    trAxisAverage (fun x _ => x^2) = 1 ∧ trAxisAverage
      (fun _ y => y^2) = 1 ∧
    trAxisAverage (fun x y => x*y) = 0 ∧
    trAxisAverage (fun x y => x^2/(x^2+y^2)) = 1/4 ∧
    (1+0:ℝ)/2 ≠ trAxisAverage (fun x y => x^2/(x^2+y^2)) := by
  have h : Real.sqrt (4/3)^2 = 4/3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro i
    by_cases hi : i = 0 <;> simp [trSignedAxis, hi]
  · rw [Real.sqrt_div (by norm_num)] at h
    norm_num [trAxisAverage, trSignedAxis, h, neg_sq]

noncomputable def trSymmetricMean (a : ℝ) (f : ℝ → ℝ) :=
  (f (-a) + f a)/2

/-!

**Counterexample 53.7 · Two measures that agree on all affine tests.** Put equal masses at minus t and t. Evaluation at zero equals integration for every affine function. For t equal to one and three the two second moments are one and nine. No single evaluation rule at a common node integrates every quadratic on both pairs.

**Proof.** For a test ax+b the contributions at the two points add to 2b. Their mean b is the value at zero. For the square function the two readings are both t². Substitution gives one and nine on the respective pairs. A proposed common evaluation node y exact through degree two must in particular integrate the square function, forcing y² to have both values. This contradiction already uses a single test function. It rules out a degree-two guarantee based only on the common mass and first moment.
-/

theorem trOneNodeObstruction :
    (∀ a b t : ℝ, trSymmetricMean t (fun x => a*x+b) = a*0+b) ∧
    trSymmetricMean 1 (fun x => x^2) = 1 ∧
    trSymmetricMean 3 (fun x => x^2) = 9 ∧
    ¬ ∃ y : ℝ, ∀ t ∈ ({1,3} : Set ℝ),
      ∀ a b c : ℝ, trSymmetricMean t (fun x => a*x^2+b*x+c) =
        a*y^2+b*y+c := by
  refine ⟨?_, by norm_num [trSymmetricMean], by norm_num
    [trSymmetricMean], ?_⟩
  · intro a b t
    unfold trSymmetricMean
    ring
  · rintro ⟨y,h⟩
    have h1 := h 1 (by simp) 1 0 0
    have h3 := h 3 (by simp) 1 0 0
    norm_num [trSymmetricMean] at h1 h3
    linarith

/-!
# 54. Why k steps buy nearly twice as many moments

Normalize the starting vector z to q₁. In exact arithmetic Lanczos produces orthonormal columns Q spanning the Krylov space generated by q₁ through A raised to k−1 times q₁. Assume there has been no earlier termination. Let J = QᵀAQ be the tridiagonal compression and let e be its first coordinate vector.

**Figure 54 · Quadrature in small coordinates.** A tridiagonal compression gives nodes and weights. Exact moments turn uniform polynomial approximation into an error bound.

## Multiplication before and after compression

For every a from zero through k−1 we have A raised to a times q₁ equal to QJ raised to a acting on e, meaning Q times the a-th power of J times e. For a zero this is the choice of the first column. To pass to the next power multiply by A and project onto the Krylov space. The projection changes nothing while that next power is still in the space. Multiplying by Qᵀ identifies the next small vector as J times the preceding one.

Now split any degree j at most 2k−2 into a+b with both exponents at most k−1. Its scalar moment is the inner product of the two represented vectors. Orthonormality removes Q. For degree 2k−1 place a single extra A between the vectors of exponent k−1. In small coordinates that extra factor is J. Thus every polynomial through degree 2k−1 has exactly the same quadratic integral for the original and small moment problems.

If the process terminates with an invariant space, all higher powers are represented. Functional calculus on the finite spectrum, or interpolation of the values of f there, then gives exactness for every function defined on that spectrum.
-/

def trSplitDegree (n d : Nat) := (min n d,d-min n d)

/-!

**Lemma 54.1 · Splitting the degree.** For degree d no greater than twice n, the pair produced by taking the smaller of d and n and assigning the remainder to the other side sums to d and has both entries at most n.

**Proof.** If d is below n the remainder vanishes. Otherwise it is d−n and the hypothesis bounds it by n. Take n equal to k−1 for the first part of the moment argument.
-/

theorem trSplitIndex (d n : Nat) (h : d ≤ 2*n) :
    let p := trSplitDegree n d
    p.1+p.2 = d ∧ p.1 ≤ n ∧ p.2 ≤ n := by
  simp only [trSplitDegree]
  omega

/-!
## Quadrature weights are positive

Diagonalize J. The squares of the first coordinates of its normalized eigenvectors give nonnegative weights adding to one. Each eigenvalue lies in the interval from the smallest to the largest eigenvalue of A, since a Rayleigh quotient of J is a Rayleigh quotient of A on the represented subspace. The small integral is thus a positive rule on the same interval. Multiplying by the squared length of z restores the original scale.

Let p be any polynomial within η of f on this interval and of degree at most 2k−1. In the difference of the two probability integrals, insert p in both. Its contributions cancel by exactness. Each remainder is at most η in absolute value. Thus the error is at most 2η times the original squared norm. This bound does not use the signs of derivatives of f.
-/

def trNear (a b e : Int) := -e ≤ a-b ∧ a-b ≤ e

/-!

**Proposition 54.2 · Two approximation errors.** Suppose two answers are each within e of the same exact polynomial integral. Then they are within 2e of each other.

**Proof.** Subtract the two errors. The most unfavorable choices have opposite signs. In particular comparing one integral only with the polynomial and discarding the second remainder would miss a factor.
-/

theorem trTwoErrors (a b p e : Int)
    (x : trNear a p e) (y : trNear b p e) :
    trNear a b (2*e) := by
  unfold trNear at *
  omega

/-!

**Exercise 54.3 · The first missing moment.** Take a symmetric matrix with two diagonal entries 1,3 and start with equal squared weights. Compare the exact degree two moment with the one-node rule. Identify the difference as a variance.

**Solution.** The first moment is two. A one-node rule uses the node two and thus predicts a second moment four. The true second moment is five. Their difference is half the sum of the squared deviations from two, equal to one. In a Lanczos recurrence this is the square of the first residual norm.
-/

theorem trOneStep :
    (1 : Int)^2 + 3^2 - 2*2^2 =
      (1-2)^2 + (3-2)^2 ∧
    (1 : Int)^2+3^2 = 2*5 := by
  decide

/-!

**Exercise 54.4 · A failure of an implementation test.** A program checks only that the quadrature weights add to one and that the nodes lie in the spectral interval. Construct a rule on the preceding example passing both checks while failing already at degree one.

**Solution.** Put all mass at the left endpoint one. This is a positive probability rule inside the interval, but its first moment is one. Test the first and second moments directly when assessing an implementation, especially after restarting or reducing precision. For k equal to one the degree two comparison measures a residual, not a required equality.
-/

theorem trBadRule :
    (1 : Nat) ≤ 3 ∧ 1+0 = 1 ∧ 2*1 ≠ 1+3 := by
  decide
noncomputable def trTwoNode (f : ℝ → ℝ) : ℝ :=
  (f 1 + f 3) / 2

noncomputable def trSingleNode (a : ℝ) (f : ℝ → ℝ) : ℝ := f a

/-!

**Lemma 54.5 · The first residual.** In Exercise 54.3 the one-node error on the square function equals both the spectral variance and the squared norm of the first Lanczos residual.

**Proof.** The spectral average assigns weight one half to each endpoint. Its mean m is two. Evaluation at m gives four on the square function, one below the exact average five. Each endpoint has squared distance one from m. For a starting vector with coordinates x and y of equal squared weight, subtracting m times this vector from its image gives coordinates minus x and y. Their squared sum is one. The code defines both quadrature functionals before comparing them.
-/

theorem trResidual (x y : ℝ) (hx : x^2 = 1/2) (hy : y^2 = 1/2) :
    let m := trTwoNode id
    let f := fun t : ℝ => t^2
    m = 2 ∧ trTwoNode f = 5 ∧ trSingleNode m f = 4 ∧
    trTwoNode f - trSingleNode m f =
      trTwoNode (fun t => (t-m)^2) ∧
    (x-m*x)^2 + (3*y-m*y)^2 = trTwoNode f - trSingleNode m f := by
  norm_num [trTwoNode, trSingleNode]
  nlinarith

/-!

**Counterexample 54.6 · A positive rule with the wrong mean.** Evaluation at one is positive, normalized and supported in the allowed interval of Exercise 54.4. It fails on the identity function.

**Proof.** Evaluation sends every pointwise nonnegative function to its nonnegative value at one. The constant one is preserved and one belongs to the closed interval from one to three. The identity function has quadrature value one and spectral average two. These unequal numbers refute degree-one exactness.
-/

theorem trFalsePositive :
    trSingleNode 1 (fun _ => 1) = 1 ∧
    (1:ℝ) ∈ Set.Icc (1:ℝ) 3 ∧
    (∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → 0 ≤ trSingleNode 1 f) ∧
    trSingleNode 1 id ≠ trTwoNode id := by
  refine ⟨rfl, ⟨le_rfl, by norm_num⟩, fun _ h => h 1, ?_⟩
  norm_num [trSingleNode, trTwoNode]

/-!
# 55. The logarithm has two error budgets

A positive definite real symmetric matrix K has positive eigenvalues. Their product is its determinant. Taking a natural logarithm turns the product into a sum, which is the trace of log K defined by spectral calculus. Even a well-conditioned K can have determinant one. We aim first for an additive error on the logarithm.

**Figure 55 · Two error budgets.** The stochastic term concerns exact quadratic measurements. The quadrature term is controlled for each realized vector.

## A polynomial we can certify

Suppose every eigenvalue lies between known positive endpoints a and b. At a spectral point λ put x = 1−λ/b. Then x lies between zero and ρ = 1−a/b, which is strictly below one. The degree d polynomial for log λ that we use for analysis is log b minus the sum of x to the j divided by j from j equal to one through d. It is an upper bound, since the omitted terms of the series for minus log(1−x) are nonnegative. Integration of the finite geometric sum from zero to x gives the same statement with a remainder integral.

Bound every denominator in the tail below by d+1 and sum the geometric series. The largest error is at most

ρ raised to d+1, divided by (d+1)(1−ρ).

This elementary estimate deteriorates as a approaches zero. It is suitable for a well-preconditioned problem and can be very pessimistic otherwise. Lanczos itself need not use this polynomial. Its small matrix logarithm inherits a guarantee from any polynomial whose error we can control.
-/

def trTailTest (p q d scale : Nat) :=
  scale*p^(d+1) ≤ (d+1)*(q-p)*q^d

/-!

**Proposition 55.1 · A rational stopping test.** For ρ = p/q with p smaller than q, the condition that the displayed tail bound is at most the reciprocal of a positive scale is equivalent to the integer comparison above. Multiplying both sides by q leaves the test unchanged.

**Proof.** Replace 1−ρ by (q−p)/q and cancel one factor of q. All denominators are positive. The check restores that factor and uses strict positivity to cancel it again, including in the equality case.
-/

theorem trPolyTest (p q d scale : Nat) (h : p < q) :
    trTailTest p q d scale ↔
    scale*p^(d+1)*q ≤ (d+1)*(q-p)*q^(d+1) := by
  unfold trTailTest
  rw [Nat.pow_succ q, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right_iff (by omega : 0 < q)).symm

/-!
## From one vector to the sum

For each of m independent sign vectors run k Lanczos steps or stop earlier on an invariant subspace. Compute the small integral of the logarithm and multiply by n. Compare this answer with the exact quadratic measurement for that same vector. Choosing d = 2k−1 in Chapter 54 gives a deterministic bound 2n times the scalar approximation error. Averaging cannot worsen this bound. It also cannot be assumed to reduce it. A consistent quadrature bias can survive indefinitely many probes.

For the exact random measurements the variance of the mean is at most twice the squared Frobenius norm of log K divided by m. A simple upper bound on this squared norm is n times the larger of the two squared endpoint logarithms. A shift by any scalar multiple of the identity leaves the sign variance unchanged, so one may instead subtract the midpoint of the two endpoint logarithms and add back the known trace shift. The new spectral radius is at most half the logarithm of b/a.

**Exercise 55.2 · A small interval.** For b twice a and k equal to four, certify the scalar tail bound at degree seven. If n equals 64, what is the resulting two-sided quadrature allowance?

**Solution.** With ρ equal to one half the tail bound is 1/1024. Multiplication by twice 64 gives one eighth. A test claiming a strictly smaller bound by this formula would fail at the given parameters.
-/

theorem trLogEight :
    trTailTest 1 2 7 1024 ∧ ¬ trTailTest 1 2 7 1025 ∧
    8*(2*64) = 1024 := by
  unfold trTailTest
  decide

/-!

**Lemma 55.3 · Separate the two errors.** Suppose the computed average is within q units of the exact sample average, and the latter within s units of the true trace. The total error is at most q+s.

**Proof.** Insert the exact sample average and add the two lower bounds and the two upper bounds. This requires no independence between approximation quality and the probe chosen.
-/

theorem trCombine (x y t q s : Int)
    (a : trNear x y q) (b : trNear y t s) :
    trNear x t (q+s) := by
  unfold trNear at *
  omega

/-!

**Exercise 55.4 · A determinant of one.** Use a diagonal matrix with entries four and one quarter. Compare exact sign measurements of its logarithm with the single-node Lanczos answer on those signs.

**Solution.** The exact sum of logarithms is zero. Every single-node compression is the arithmetic mean 17/8, so its estimate is twice the logarithm of 17/8, strictly positive. The approximation bias remains for every sample size. The integer checks use the diagonal entries in quarter units, whose product must be divided by sixteen.
-/

theorem trLogBias : 16*1 = 4^2 ∧ 16+1 = 17 ∧ 17 > 8 := by
  decide

noncomputable def trLogTailMajorant (ρ : ℝ) (d : ℕ) :=
  ρ^(d+1) / (((d:ℝ)+1) * (1-ρ))

/-!

**Theorem 55.5 · Passing from a tolerance to an integer test.** Let p, q and d be natural numbers with p smaller than q and s a positive integer. At ratio p/q the real tail estimate is at most 1/s exactly when the test of Proposition 55.1 succeeds.

**Proof.** The ratio is below one and the denominator of the bound is positive. Multiply the inequality by this denominator and by s. Clear the power of q to obtain s times p to the power d+1 on the left. On the right the product of one minus p/q with q to the power d+1 is (q−p) times q to the power d. All multipliers are positive, so each step is reversible. The last cast uses p ≤ q to justify natural subtraction, also when p is zero.
-/

theorem trBoundIff (p q d s : ℕ) (hp : p < q) (hs : 0 < s) :
    trLogTailMajorant ((p:ℝ)/q) d ≤ 1/(s:ℝ) ↔ trTailTest p q d s := by
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlt : (p:ℝ) < q := by exact_mod_cast hp
  have hpos : 0 < 1 - (p:ℝ)/q :=
    sub_pos.mpr ((div_lt_one hq).mpr hlt)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  unfold trLogTailMajorant trTailTest
  rw [div_le_div_iff₀ (by positivity) hs', one_mul, div_pow,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    pow_succ (q:ℝ)]
  have he : ((d:ℝ)+1) * (1-(p:ℝ)/q) * ((q:ℝ)^d*q) =
      ((d:ℝ)+1) * ((q:ℝ)-p) * (q:ℝ)^d := by
    field_simp
  rw [he, mul_comm _ (s:ℝ), ← Nat.cast_sub hp.le]
  norm_cast

/-!

**Example 55.6 · Restoring the scale.** For the half ratio in Exercise 55.2 the real degree-seven formula equals 1/1024. The full allowance for dimension 64 is 1/8.

**Proof.** The numerator is 1/256 and the denominator is eight times one half, or four. Multiply the quotient by 128 to include both approximations and the dimension. The formula bounds the error. It need not equal the actual error of the algorithm.
-/

theorem trEightAllowance :
    trLogTailMajorant (1/2) 7 = 1/1024 ∧
    2*64*trLogTailMajorant (1/2) 7 = 1/8 := by
  norm_num [trLogTailMajorant]

/-!

**Proposition 55.7 · Bias on every sign vector.** In Exercise 55.4 every sign vector has zero exact logarithmic measurement and Rayleigh quotient 17/8 for the original matrix. The one-node answer is strictly positive.

**Proof.** The diagonal logarithms cancel because the logarithm of a reciprocal is the negative of the logarithm. Both weights in the unnormalized quadratic form are one. Dividing the sum of four and one quarter by the squared length two gives the Rayleigh quotient. This quotient exceeds one, so twice its logarithm is positive. These identities hold before averaging any probes.
-/

theorem trSignedLog (x y : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) :
    Real.log 4 + Real.log (1/4) = 0 ∧
    x^2*Real.log 4 + y^2*Real.log (1/4) = 0 ∧
    (4*x^2 + (1/4)*y^2)/(x^2+y^2) = 17/8 ∧
    0 < 2 * Real.log (17/8) := by
  have hz : Real.log 4 + Real.log (1/4) = 0 := by
    rw [one_div, Real.log_inv, add_neg_cancel]
  rw [hx, hy, one_mul, one_mul]
  exact ⟨hz, hz, by norm_num, mul_pos (by norm_num)
    (Real.log_pos (by norm_num))⟩

/-!
# 56. A preconditioner with a known determinant

Suppose K = I+A where A is positive semidefinite. We have built a positive semidefinite approximation B below A in the quadratic form order. Nyström approximation provides such a B in exact arithmetic. Put H = I+B and C = H to the power minus one half. We assume that the low rank representation lets us apply C and compute log det H cheaply.

## An identity that does not need commutation

The symmetric preconditioned matrix is CKC = I+E with E = C(A−B)C positive semidefinite. Taking determinants of the product gives

log det K = log det H + log det(I+E).

The logarithm of a product of matrices does not generally split into a sum of matrix logarithms. The scalar identity above follows from multiplicativity of determinants and positivity. It survives the failure of A and B to have a common eigenbasis.

If B = UΛUᵀ with orthonormal columns, log det H is the sum of log(1+λ) over the small list of nonzero eigenvalues. To apply C leave the complement fixed. On the span of U multiply the coefficient in each column by the reciprocal square root of 1+λ. One product by CKC therefore needs two such transforms, one multiplication by A and an addition.
-/

def trDet (a b c d : Int) := a*d-b*c

/-!

**Proposition 56.1 · Test a congruence.** For a symmetric two by two K and diagonal scaling with entries x and y, the determinant after congruence is the original determinant times x²y². No assumption relates the diagonal basis of the scaling to the eigenvectors of K.

**Proof.** The diagonal terms acquire x² and y², while each off-diagonal gets xy. The two determinant products therefore share the same scale.
-/

theorem trCongruence (a b d x y : Int) :
    trDet (x*x*a) (x*y*b) (x*y*b) (y*y*d) =
      (x*x*(y*y))*trDet a b b d := by
  unfold trDet
  rw [Int.mul_sub]
  congr 1 <;> ac_rfl

/-!
## Turn a residual estimate into a logarithmic estimate

Every eigenvalue of H is at least one, so C is a contraction. The spectral and Frobenius norms of E are bounded by those of A−B. For a nonnegative scalar t, log(1+t) lies between t/(1+t) and t. Integrate the decreasing function 1/(1+x) on the interval from zero to t to prove both inequalities. Apply them to the eigenvalues of E. In particular the squared Frobenius norm of log(I+E) is at most the squared Frobenius norm of A−B. This controls the variance of a sample taken independently of the chosen preconditioner.

The exact first moment of E is the trace of (A−B)H⁻¹. Its value is no larger than tr(A−B). To justify this without comparing eigenvalues individually, write the difference as the trace of the product of the positive semidefinite matrices A−B and I−H⁻¹. Move the square root of the first factor cyclically to obtain the trace of a positive semidefinite congruence.

**Exercise 56.2 · A failure of simultaneous diagonalization.** Take B diagonal with entries one and zero. Let A−B have all entries one. Compute the two products AB and BA and compare the determinant ratio of I+A to I+B.

**Solution.** A has rows (2,1) and (1,1). AB has upper-right entry zero and BA has upper-right entry one. Yet the two determinants are five and two, giving ratio five halves. Here E has rank one with trace three halves, so I+E indeed has determinant five halves.
-/

theorem trNoCommute :
    (2 : Int)*0+1*0 ≠ 1*1+0*1 ∧
    trDet 3 1 1 2 = 5 ∧ trDet 2 0 0 1 = 2 ∧
    2+3 = 5 := by
  decide

/-!

**Lemma 56.3 · Control by two residual summaries.** If a finite nonnegative list is bounded by r and its sum by t, its sum of squares is at most rt.

**Proof.** Bound each squared entry by r times the entry, sum and apply the trace bound. For eigenvalues of E this uses a spectral and a trace certificate together. They can be sharper than the estimate n times r squared.
-/

theorem trMixedNorm (xs : List Nat) (r t : Nat)
    (h : ∀ a ∈ xs, a ≤ r) (g : xs.sum ≤ t) :
    trMass xs ≤ r*t := by
  suffices trMass xs ≤ r*xs.sum from
    Nat.le_trans this (Nat.mul_le_mul_left r g)
  clear g
  induction xs with
  | nil => simp [trMass]
  | cons x xs ih =>
    simp only [trMass,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (h x (by simp)))
      (ih (by intro z e; exact h z (by simp [e])))

/-!

**Exercise 56.4 · A tail concentrated in one direction.** At fixed trace six and norm bound four, compare the two residual spectra (4,2,0) and (2,2,2). Evaluate the common bound and the actual sums of squares.

**Solution.** The common bound is twenty-four. The two sums are twenty and twelve. A sharper spectral estimate of two for the second case recovers the exact sum. Concentration in a few directions can change the required probe count even at the same trace.
-/

theorem trSummaries :
    trMass [4,2,0] = 20 ∧ trMass [2,2,2] = 12 ∧
    4*6 = 24 ∧ 2*6 = 12 := by
  decide

noncomputable def trMulPlane (A B : (ℝ × ℝ) × (ℝ × ℝ)) :=
  ((A.1.1*B.1.1 + A.1.2*B.2.1, A.1.1*B.1.2 + A.1.2*B.2.2),
   (A.2.1*B.1.1 + A.2.2*B.2.1, A.2.1*B.1.2 + A.2.2*B.2.2))

noncomputable def trShiftDet (A : (ℝ × ℝ) × (ℝ × ℝ)) :=
  (1 + A.1.1)*(1 + A.2.2) - A.1.2*A.2.1

/-!

**Example 56.5 · Inspecting the preconditioned residual.** For A with rows (2,1) and (1,1) and B with rows (1,0) and (0,0), AB and BA differ. The ratio of shifted determinants is five halves. With C diagonal of entries √(1/2) and one, the matrix E=C(A−B)C has rank one, trace three halves and shifted determinant five halves.

**Proof.** Multiplication on the right by B retains only the first column. Multiplication on the left retains only the first row. The products have rows (2,0),(1,0) and (2,1),(0,0) respectively. The shifted determinants are 3·2−1 and 2·1. Write u for √(1/2). Since 2u²=1, C(I+B)C is the identity. All entries of A−B are one, so E has rows (u²,u) and (u,1). Its second row is nonzero and the first equals u times the second. Thus the row space is a line. The trace is u²+1. The determinant of I+E is twice 1+u² minus u², which reproduces the ratio.
-/

theorem trFullCongruence :
    let A : (ℝ × ℝ) × (ℝ × ℝ) := ((2,1),(1,1))
    let B : (ℝ × ℝ) × (ℝ × ℝ) := ((1,0),(0,0))
    let u := Real.sqrt (1/2)
    let C := ((u,0),(0,1))
    let E := trMulPlane (trMulPlane C (A-B)) C
    trMulPlane A B = ((2,0),(1,0)) ∧ trMulPlane B A = ((2,1),(0,0)) ∧
    trShiftDet A / trShiftDet B = 5/2 ∧
    trMulPlane (trMulPlane C ((2,0),(0,1))) C = ((1,0),(0,1)) ∧
    E.1 = u • E.2 ∧ E.2 ≠ 0 ∧
    E.1.1 + E.2.2 = 3/2 ∧ trShiftDet E = 5/2 := by
  have h : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  rw [one_div, Real.sqrt_inv] at h
  norm_num [trMulPlane, trShiftDet, Prod.ext_iff]
  repeat' constructor
  all_goals nlinarith only [h]

/-!
# 57. When one probe can be justified

A log-determinant calculation has two competing uses of a matrix product. Improve the preconditioner, or take another sample on the residual. Cortinovis and Toni study this choice for a regularized positive semidefinite problem, including a strategy that detects when a single sample should be supplemented. We develop a conservative sufficient test with explicit inputs. It is an independent illustration of the question.

## State what is known before the test

Condition on the completed pilot. Suppose it provides a certificate that the squared Frobenius norm of the residual logarithm is at most V, and a degree choice for which the quadrature allowance is at most b. Specify an additive target a greater than b. With a fresh sign probe Chebyshev and Chapter 55 give conditional failure probability at most

2V divided by (a−b)².

If this is at most δ, one sample is sufficient for that guarantee. More generally choose m at least the ceiling of the same expression divided by δ, with a minimum of one. The choice is made using only pilot information. If the certificate is itself probabilistic with failure probability γ, the unconditional failure bound becomes at most γ+δ by splitting on the certificate event. An observed small residual on the final test vector does not supply the asserted V.

For a deterministic way to get a V, suppose tr A is available and B is below A. Let s = tr A−tr B. Chapter 56 gives tr E at most s and its eigenvalues are nonnegative, so the squared Frobenius norm of log(I+E) is at most s². If an upper bound r for the spectral norm of A−B is also available use the smaller of s² and rs. These tests can be costly or conservative. Their strength is that their assumptions can be written down before a random draw.
-/

def trAdequate (v a b m h : Nat) :=
  b < a ∧ 2*v*h ≤ m*((a-b)*(a-b))

/-!

**Theorem 57.1 · More independent probes preserve the guarantee.** In the integer test for inverse failure probability h, if m probes suffice and m is at most n, then n probes also suffice with the same pilot and error budgets.

**Proof.** Increasing the nonnegative multiplier on the right preserves the cleared variance inequality. The strict separation between total tolerance and quadrature allowance does not depend on m. In applications the probe count and h are positive.
-/

theorem trMore (v a b m n h : Nat) (x : trAdequate v a b m h)
    (y : m ≤ n) : trAdequate v a b n h := by
  exact ⟨x.1,Nat.le_trans x.2 (Nat.mul_le_mul_right _ y)⟩

/-!

**Exercise 57.2 · A threshold between one and two.** Use thousandths as error units and their squares as variance units. Take total tolerance 50, quadrature allowance ten and inverse failure probability twenty. Where is the largest integral V for a single probe, and what happens at the next integer?

**Solution.** The available random error is forty, so the denominator is 1600. The numerator for the failure test is forty times V. One probe works through V equal to forty. At forty-one the certificate requires two. This jump is a property of the bound and integer allocation.
-/

theorem trOneOrTwo :
    trAdequate 40 50 10 1 20 ∧
    ¬ trAdequate 41 50 10 1 20 ∧
    trAdequate 41 50 10 2 20 := by
  unfold trAdequate
  decide

/-!
## What the preconditioner costs

A stronger pilot may improve both V and the spectral interval for the quadrature. Let r count products in the pilot, k the number of Lanczos steps per sample and m the number of fresh probes. Ignoring early termination and reusing the pilot, the work is r+km matrix products. This simple total leaves out orthogonalization, preconditioner application and memory movement. Once a product costs much less than the projections against a large basis, the count may favor the slower implementation.

**Proposition 57.3 · A break-even rule.** With fixed k, compare a pilot enlarged by d products against a saving of j probes. The enlarged pilot costs no more precisely when d is at most kj.

**Proof.** Separate the common pilot work and the common probes in the two totals. The remaining comparison is the claimed one. The formulation writes the old count as m+j to avoid discarding a negative difference.
-/

theorem trBuy (r k m j d : Nat) :
    r+d+k*m ≤ r+k*(m+j) ↔ d ≤ k*j := by
  rw [Nat.mul_add]
  omega

/-!

**Exercise 57.4 · Changing both knobs.** A pilot of width twenty leaves a requirement of five probes at twelve steps. A pilot of width fifty leaves a single probe at eight steps. Compare total products and determine the extra projection overhead, in product-time units, that would erase the advantage.

**Solution.** The totals are eighty and fifty-eight. The second has an allowance of twenty-two product-time units for additional overhead before a tie. A timing study should measure the cost of applying the larger basis on every Lanczos step.
-/

theorem trTwoPilots (e : Nat) :
    50+1*8+e ≤ 20+5*12 ↔ e ≤ 22 := by
  omega
/-!
# 58. Enumerate every probe

A small numerical experiment can refute a probabilistic argument without simulating any randomness. We will enumerate all sixteen sign probes for a four-dimensional operator. Fractions are kept exactly in the accompanying program. The purpose is to isolate the variance calculation from both roundoff and sampling uncertainty.

**Figure 58 · The sixteen measurements.** Each of four values occurs four times. The mean of eighteen lies between the second and third values on this axis.

## A matrix with one preferred direction

Take u = (3,2,1,0)ᵀ and A = I+uuᵀ. Its eigenvalue along u is fifteen and the three orthogonal eigenvalues are one. The trace is eighteen. Each sign measurement is four plus the square of the inner product with u. Simultaneously flipping all signs leaves this unchanged. Fix the first sign to one. The remaining two relevant signs give inner products six, four, two and zero. The last coordinate contributes nothing to that inner product. Thus the measurements forty, twenty, eight and four occur four times each.

The coordinate sampler also gives forty, twenty, eight and four, once each on its four possible choices. On this particular matrix the entire distributions agree. That coincidence is more informative than a comparison of two small trial means. It is also fragile. A diagonal matrix with the same eigenvalues would make the sign measurement exact.
-/

def trFourVar (t a b c d : Int) :=
  trDev a t + trDev b t + trDev c t + trDev d t

/-!

**Proposition 58.1 · Two ways to obtain 196.** The mean squared deviation of the four distinct measurements is 196. The sum-of-squares formula of Chapter 47 gives the same answer.

**Proof.** The centered measurements are 22, 2, −10 and −14. Their squared sum is 784. The nonzero upper entries are six, three and two. Four times the sum of their squares is 196.
-/

theorem trCensus :
    40+20+8+4 = 4*18 ∧ trFourVar 18 40 20 8 4 = 4*196 ∧
    4*(6^2+3^2+2^2) = 196 := by
  decide

/-!
## Retain a coordinate or an eigenvector

First deflate the coordinate e₁. The exact contribution is ten. The remaining principal block has only one nonzero upper entry, two. The two possible total estimates are fourteen and twenty-two. Their variance is sixteen.

Now deflate u. Its exact contribution is fifteen. The remaining quadratic measurement equals four minus the square of the inner product of z with u divided by fourteen. The total is nineteen minus that squared inner product divided by fourteen. Centering about eighteen gives precisely minus the original centered estimate divided by fourteen. The variance drops to 196 divided by 196, hence one. The residual operator is an orthogonal projector. It has spectral norm one and trace three, yet the sign variance is strictly positive.

**Lemma 58.2 · A rescaling of errors.** For every squared inner product s the two centered estimates, with the second multiplied by fourteen, are negatives of one another.

**Proof.** The first difference from eighteen is s−14. The second difference times fourteen is 14−s. This is a pointwise result. No averaging is necessary.
-/

theorem trPointwise (s : Int) :
    (4+s-18)+(14*19-s-14*18) = 0 := by
  omega

/-!

**Exercise 58.3 · Check the intermediate strategy.** Recover the two measurements after coordinate deflation by considering the product of the second and third signs. Compute the variance reduction factor with respect to an ordinary sign probe.

**Solution.** The mixed term is plus or minus four. Adding it to the trace gives twenty-two or fourteen with equal probability. The variance is sixteen and the ratio of the original variance to this one is 49/4. A reduction in variance does not yet account for the extra work needed to find the subspace.
-/

theorem trAxis :
    trDev 22 18 + trDev 14 18 = 2*16 ∧
    196*4 = 49*16 := by
  decide

/-!

**Exercise 58.4 · Check the basis dependence.** Replace u by the first coordinate vector, keeping the same rule A = I+uuᵀ. What does the sign estimator return? Compare the variance of the coordinate estimator.

**Solution.** All sign measurements equal five. Coordinate measurements are eight for the first choice and four otherwise. Their mean is five and the variance is three. This second run tests the handling of exact diagonal terms.
-/

theorem trDiagonalCheck :
    8+4+4+4 = 4*5 ∧ trFourVar 5 8 4 4 4 = 4*3 := by
  decide

/-!
## Reproducibility

The accompanying experiment program constructs each matrix through a multiplication rule and enumerates the sign tuples in lexicographic order. It reports the multiplicity of each exact value, the population mean and the population variance. Do not divide by fifteen in the first census. The sixteen observations constitute the complete probability space, not a sample from a larger list. The program also enumerates all sixteen pairs of plane probes for the leave-one-out calculation of Chapter 51.
-/

noncomputable def trDeflatedAxis (b c : ℝ) :=
  10 + (b^2+c^2+1) + (2*b+c)^2

/-!

**Example 58.5 · Deflation leaves one random product.** After removing the first coordinate in the four-dimensional experiment, the total estimate is 18+4bc for the second and third signs b and c. The values fourteen and twenty-two have equal probability. The variance is sixteen and the original variance divided by this one is 49/4.

**Proof.** The removed diagonal contributes ten. The remaining identity block contributes b²+c²+1, since the fourth sign also has square one. The remaining rank-one term contributes (2b+c)². Expand and use the two unit squares to obtain 18+4bc. Of the four possible ordered pairs, two have equal signs. Hence each output has mass one half. The centered error is always four in magnitude. For the original reading, flipping all the signs if needed fixes the first one at plus one and retains a uniform pair of relative signs. The fourth sign is absent from the inner product. The four readings are therefore given by 4+(3+2b+c)². Their squared deviations average 196. Division by sixteen gives the claimed factor.
-/

theorem trAxisLaw :
    (∀ b c : ℝ, b^2 = 1 → c^2 = 1 →
      trDeflatedAxis b c = 18 + 4*(b*c)) ∧
    trMean4 (fun b c => if trDeflatedAxis b c = 14 then 1 else 0) =
      1/2 ∧
    trMean4 (fun b c => if trDeflatedAxis b c = 22 then 1 else 0) =
      1/2 ∧
    trMean4 trDeflatedAxis = 18 ∧
    trMean4 (fun b c => (trDeflatedAxis b c - 18)^2) = 16 ∧
    trMean4 (fun b c => (4+(3+2*b+c)^2-18)^2) /
      trMean4 (fun b c => (trDeflatedAxis b c - 18)^2) = 49/4 := by
  constructor
  · intro b c hb hc
    unfold trDeflatedAxis
    nlinarith only [hb,hc]
  · norm_num [trDeflatedAxis, trMean4]

noncomputable def trCoordinateMean (f : ℝ → ℝ) :=
  (f (4*(1+1)) + f (4*1) + f (4*1) + f (4*1))/4

/-!

**Example 58.6 · The two samplers exchange roles.** With the first unit vector replacing u, every sign measurement is five. The uniform coordinate sampler reads eight with probability one quarter and four with probability three quarters. It has mean five and variance three.

**Proof.** The quadratic form adds the square of the first sign to the four unit squares from the identity. The result is independent of every sign. The diagonal is now (2,1,1,1). A coordinate is sampled with probability one quarter, so its contribution is four times its diagonal entry. Of the four equally likely readings one is eight and the rest are four. Their average is five. Their deviations are three, minus one, minus one and minus one. Averaging the squares gives three.
-/

theorem trDiagonalLaw :
    (∀ a b c d : ℝ, a^2 = 1 → b^2 = 1 → c^2 = 1 → d^2 = 1 →
      (a^2+b^2+c^2+d^2)+a^2 = 5) ∧
    trCoordinateMean id = 5 ∧
    trCoordinateMean (fun t => (t-5)^2) = 3 ∧
    trCoordinateMean (fun t => if t = 8 then 1 else 0) = 1/4 ∧
    trCoordinateMean (fun t => if t = 4 then 1 else 0) = 3/4 := by
  constructor
  · intro a b c d ha hb hc hd
    rw [ha,hb,hc,hd]
    norm_num
  · norm_num [trCoordinateMean]

/-!
# 59. A control variate can beat deflation

The same matrix gives a useful warning about the meaning of an optimal subspace. In Chapter 58 the top eigenspace is ideal for a rank one spectral approximation. Projecting it away still left a noisy trace measurement. Can information about that direction be used more effectively for this particular objective?

## Subtract a correlated quantity

Let T be an unbiased trace estimate and let W have known expectation w. For a fixed scalar α, use T−α(W−w). Its expectation is unchanged. Expand the variance as Var T minus twice α times the covariance, plus α squared times Var W. If the variance of W is positive the minimum occurs at the covariance divided by Var W. Subtracting the minimum value leaves Var W times the square of the distance from the minimizing coefficient.

In Chapter 58 let W be the squared inner product of the sign vector with u. Its expectation is fourteen. The ordinary measurement equals four plus W. The optimal coefficient is one, and the corrected answer is exactly eighteen on every probe. Subtracting the rank one operator uuᵀ leaves the identity, which signs integrate exactly. Subtracting the full eigenvalue times the normalized projector leaves a different operator. The difference between the two strategies is a single multiple of the projector, and that multiple matters.
-/

def trControl (s a : Int) := 4+s-a*(s-14)

/-!

**Theorem 59.1 · Exact cancellation of the random part.** For any squared projection s the corrected error about eighteen is (1−α)(s−14). In particular the correction α equal to one gives zero error on every input.

**Proof.** Subtract eighteen from four plus s, then collect the two multiples of s−14. The identity is polynomial and holds before any probabilistic interpretation.
-/

theorem trCorrect (s a : Int) :
    trControl s a - 18 = (1-a)*(s-14) ∧
    trControl s 1 = 18 := by
  unfold trControl
  rw [Int.sub_mul,Int.one_mul]
  omega

/-!
## Fit on a different batch

The expectation argument required α to be fixed or chosen independently of the probes on which it is used. In general E α(W−w) is the covariance of α and W. The mean of W−w is zero, but its product with a random coefficient can have either sign. On two equiprobable outcomes let T equal ten, let W be a balanced sign and set α equal to W. The correction always subtracts one.

A useful alternative is to train a coefficient from preliminary probes and evaluate it on new probes. To recycle observations, train a separate coefficient on all probes except the one it will correct. Provided the product is integrable and the omitted probe is independent of its training data, conditional expectation gives unbiasedness term by term. The terms can still be dependent. Compare the caution about standard errors in Chapter 51.

**Exercise 59.2 · A fitted coefficient that changes the mean.** Evaluate the corrected mean in the two-outcome example. What would happen if the coefficient were the independent sign of a second experiment?

**Solution.** Reusing the sign gives nine in both cases. Independent signs have product equally likely to be one or minus one. The average of the four corrected responses returns ten.
-/

theorem trFitted :
    let f := fun a b : Int => 10-a*b
    f 1 1 + f (-1) (-1) = 18 ∧
    f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1) = 40 := by
  decide

/-!
## An optimality certificate without division

Write v for the variance of the control and c for the covariance. Suppose v is positive. Compare the quadratic score vα²−2cα with its minimum. Multiplying the score by v and adding c² gives the square of vα−c. This is convenient when moments are rational estimates and we want to compare candidate coefficients without forming their ratio.
-/

def trScore (v c a : Int) := v*(a*a)-2*(c*a)

/-!

**Proposition 59.3 · A cleared square.** Adding the squared covariance to the scaled score gives exactly the squared residual of the normal equation.

**Proof.** Expand the two binomials. The pure term contains two factors of each of v and α. The cross terms are the same product in opposite orders and combine into twice the mixed product.
-/

theorem trComplete (v c a : Int) :
    v*trScore v c a + c*c = (v*a-c)*(v*a-c) := by
  have p : v*(v*(a*a)) = v*a*(v*a) := by ac_rfl
  have q : v*(2*(c*a)) = 2*(v*a*c) := by ac_rfl
  unfold trScore
  rw [Int.mul_sub,p,q,Int.sub_mul,Int.mul_sub,Int.mul_sub]
  rw [Int.mul_comm c (v*a)]
  omega

/-!

**Exercise 59.4 · A zero-variance control.** Can the optimal coefficient formula be used when W is already constant? Show what the correction does and determine the covariance.

**Solution.** If W equals w almost surely then its centered value is zero, so every finite coefficient gives the same answer. Its covariance with any square-integrable T is zero. The ratio would be zero divided by zero. An implementation can discard a constant control instead.
-/

theorem trConstant (x w a : Int) :
    x-a*(w-w) = x ∧ trScore 0 0 a = 0 := by
  simp [trScore]

noncomputable def trCorrected (w α : ℝ) := 10 - α*w

/-!

**Counterexample 59.5 · A correct expectation can depend on who fits the coefficient.** For a balanced sign W, the correction 10−αW has mean nine when α=W. For a separately drawn independent fair sign α the values nine and eleven each have probability one half, with mean ten.

**Proof.** When the same observation chooses the coefficient, the product subtracted from ten is W², equal to one on both outcomes. With independent signs there are four equally weighted pairs. The product is one on the two equal pairs and minus one on the other two. Thus the average of the corrected readings is ten. A more revealing way to average is to hold the coefficient fixed and balance the two signs of W first. The terms involving the coefficient then cancel for every real coefficient. The fitted rule cannot use this step because the two observations carry different coefficients.
-/

theorem trFitLaw :
    (∀ w : ℝ, w^2 = 1 → trCorrected w w = 9) ∧
    (trCorrected 1 1 + trCorrected (-1) (-1))/2 = 9 ∧
    trMean4 (fun w a => if trCorrected w a = 9 then 1 else 0) = 1/2 ∧
    trMean4 (fun w a => if trCorrected w a = 11 then 1 else 0) = 1/2 ∧
    trMean4 trCorrected = 10 ∧
    (∀ a : ℝ, (trCorrected 1 a + trCorrected (-1) a)/2 = 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    unfold trCorrected
    rw [← sq,hw]
    norm_num
  all_goals norm_num [trMean4, trCorrected]

/-!

**Proposition 59.6 · An almost surely constant control.** Let T be square-integrable under a probability measure. If W=w almost surely, then both readings are integrable, every real coefficient leaves the corrected response equal to T almost surely, and both the covariance of T with W and the variance of W are zero.

**Proof.** On a probability space a square-integrable function is integrable. The constant w is integrable, hence so is W by almost-everywhere equality. Its mean is w. Off a null set the centered control vanishes, and multiplying it by any finite coefficient leaves zero. The centered product with T vanishes on the same set. Its integral is zero by invariance of the integral under changes on a null set. Replacing W by the constant in its variance leaves the integral of the square of zero. These two zeros explain why division by the control variance does not select a distinguished coefficient.
-/

theorem trConstantControl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T W : Ω → ℝ}
    (ht : MemLp T 2 μ) (w : ℝ) (hw : W =ᵐ[μ] fun _ => w) :
    Integrable T μ ∧ Integrable W μ ∧
    (∀ a : ℝ, (fun ω => T ω - a*(W ω-w)) =ᵐ[μ] T) ∧
    covariance T W μ = 0 ∧ variance W μ = 0 := by
  have mean : (∫ ω, W ω ∂μ) = w := by
    rw [integral_congr_ae hw]
    simp
  refine ⟨ht.integrable (by norm_num),
    (integrable_const w).congr hw.symm, ?_, ?_, ?_⟩
  · intro a
    filter_upwards [hw] with ω h
    simp [h]
  · unfold covariance
    rw [mean]
    calc
      _ = ∫ _ : Ω, (0:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hw] with ω h
        simp [h]
      _ = 0 := by simp
  · rw [variance_congr hw, variance_eq_integral aemeasurable_const]
    simp

/-!
# 60. A decision under a product budget

A research comparison should specify the information supplied to the estimator. If the entries of u and the decomposition of Chapter 58 are given outright, then the trace follows from a dot product without a single call to A. The small matrix is a calibration problem for comparing routines. It would be a poor basis for a universal lower bound.

## Fix a menu of strategies

Consider a stylized interface that charges one product for each fresh observation, and fixed setup charges of zero, one and two products for ordinary, coordinate-deflated and leading-direction estimates. The last charge models a supplied candidate direction and a validation step. It is a price assumed for this comparison. An actual method that learns the direction by repeated products must pay for them. We restrict the menu to independent sample means after setup. This deliberately excludes the exact coordinate fallback and the full control of Chapter 59.

If the total budget is B and the setup charge is r, the exact variance is v divided by B−r for B greater than r. Use the census values 196, 16 and one. At B equal to two the ordinary method has variance 98 and the coordinate strategy sixteen. The third is unavailable. At B equal to three the three variances are 196/3, eight and one. The ordering among these three persists as B grows. The cost of asking all four coordinate queries explains why this comparison alone does not recommend a method for B at least four.
-/

def trRiskLE (v c w d b : Nat) :=
  c < b ∧ d < b ∧ v*(b-d) ≤ w*(b-c)

/-!

**Theorem 60.1 · A persistent ordering.** For every budget at least three the leading-direction strategy has no larger risk than the coordinate strategy, which has no larger risk than the ordinary estimator under the given menu.

**Proof.** Clear both positive sample counts in each comparison. The two inequalities are B−1 at most 16(B−2) and 16B at most 196(B−1). Both are already true at three and the right sides increase faster.
-/

theorem trOrdering (b : Nat) (h : 3 ≤ b) :
    trRiskLE 1 2 16 1 b ∧ trRiskLE 16 1 196 0 b := by
  unfold trRiskLE
  omega

/-!

**Exercise 60.2 · Change the setup charge.** A better pilot costs eleven products and achieves variance one per subsequent observation. The cheaper pilot still costs one with variance sixteen. Find the first admissible integer budget at which the more expensive method is at least as accurate.

**Solution.** Both methods are available at twelve. Clearing denominators gives B−1 at most 16(B−11), or 175 at most 15B. The first such integer is twelve. The availability constraint and the risk constraint happen to give the same threshold here.
-/

theorem trLate (b : Nat) :
    trRiskLE 1 11 16 1 b ↔ 12 ≤ b := by
  unfold trRiskLE
  omega

/-!
## A harder comparison with a noisy pilot

Suppose a pilot selects a good subspace with probability p and otherwise a poor one. In both cases the independent correction is unbiased for the same trace. Let the two conditional single-probe variances be v and w. The expected risk under a fixed correction count s is (pv+(1−p)w) divided by s. Now allow the pilot to select a different correction count in each case. If the counts are positive and chosen before the correction probes, the same conditioning argument gives the weighted average of the two resulting risks.

For a simple example assume equal probabilities, variances one and nine, and eight probes across a good and a poor case combined. Equal allocation gives average variance five fourths. Counts two and six give average variance one. To see optimality over positive real allocations x and y, multiply the sum of risks by x+y and subtract sixteen. After multiplication by xy the remainder is (y−3x)². The optimum is proportional to the conditional standard deviation.
-/

def trAlloc (x y : Int) := (x+y)*(y+9*x)-16*(x*y)

/-!

**Proposition 60.3 · Optimal allocation on two pilot outcomes.** The cleared excess is the square of y−3x. It vanishes at counts two and six. This argument compares allocations with the same expected cost.

**Proof.** Expand both products and use symmetry of the cross terms. The two pure terms are y squared and nine times x squared. The cross coefficient is minus six. For positive counts the multiplier needed to clear the denominators retains the inequality direction.
-/

theorem trAllocation (x y : Int) :
    trAlloc x y = (y-3*x)*(y-3*x) ∧ trAlloc 2 6 = 0 := by
  constructor
  · unfold trAlloc
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
    rw [Int.mul_left_comm x 9,Int.mul_left_comm y 9,
        Int.mul_left_comm y 3,Int.mul_assoc 3 x y]
    have e : 3*x*(3*x) = 9*(x*x) := by
      change 3*x*(3*x) = (3*3)*(x*x)
      ac_rfl
    rw [e,Int.mul_comm y x]
    omega
  · decide

/-!

**Exercise 60.4 · Expected cost versus a hard cap.** For the two allocations compare the average number of probes and the largest number on any run. Which one is allowed under a hard cap of four?

**Solution.** Each uses four probes on average. Equal allocation uses at most four and adaptive allocation can require six. With a hard cap of four and a required mean of four both counts must equal four. This restriction changes the optimization problem before any analysis of variance begins.
-/

theorem trHardCap (x y : Nat) (a : x ≤ 4) (b : y ≤ 4)
    (h : x+y = 8) : x = 4 ∧ y = 4 := by
  omega

noncomputable def trRisk (x y : ℝ) := (1/x + 9/y)/2

/-!

**Theorem 60.5 · Exact optimal risk.** On the positive real line, fix x+y = 8. The average risk of the two pilot outcomes is at least one, with equality only at (2,6). Equal allocation gives 5/4.

**Proof.** Write the average risk R as half of 1/x plus half of 9/y. Clear its excess over one with the strictly positive multiplier 16xy. This gives 8(y+9x)−16xy. Replace the first eight by x+y and expand to get (y−3x)². The square is nonnegative, and equality means y = 3x. Solving with the budget yields x = 2 and y = 6. Direct substitution evaluates the optimum and the equal split. The proof uses positivity both to clear the fractions and to transfer the lower bound.
-/

theorem trRealAllocation (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (cost : x+y = 8) :
    (trRisk x y-1)*(16*x*y) = (y-3*x)^2 ∧
    1 ≤ trRisk x y ∧
    (trRisk x y = 1 ↔ x = 2 ∧ y = 6) ∧
    trRisk 4 4 = 5/4 ∧ trRisk 2 6 = 1 := by
  have h : (trRisk x y - 1)*(16*x*y) = (y-3*x)^2 := by
    unfold trRisk
    field_simp
    nlinarith [congrArg (fun z => z * (y+9*x)) cost]
  have hp : 0 < 16*x*y := by positivity
  have hmin : 1 ≤ trRisk x y := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hp
    rw [h]
    exact sq_nonneg _
  refine ⟨h, hmin, ?_, by norm_num [trRisk], by norm_num [trRisk]⟩
  constructor
  · intro he
    rw [he, sub_self, zero_mul] at h
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [trRisk]

/-!

**Example 60.6 · The mean conceals a peak.** Both allocations in Exercise 60.4 use four probes on average. Only the equal allocation meets the cap of four.

**Proof.** Average the two equally weighted counts in each case. The larger of four and four is four, whereas the larger of two and six is six. An average budget therefore permits a choice that a per-run bound excludes.
-/

theorem trCaps :
    ((4:ℝ)+4)/2 = 4 ∧ ((2:ℝ)+6)/2 = 4 ∧
    max (4:ℕ) 4 ≤ 4 ∧ max (2:ℕ) 6 = 6 ∧ ¬ max (2:ℕ) 6 ≤ 4 := by
  norm_num

/-!
## A seminar on adaptive evidence

Design a protocol for a sequence of regularized positive matrices in which the setup stage estimates an interval for the residual variance. Before drawing any correction probes specify whether the machine enforces a hard cap or an average budget. Use Chapter 57 to translate the upper end of the interval into a sufficient sample count. Count the cost and failure probability of producing that interval. If the count exceeds the cap, report an unresolved tolerance or switch to an exact fallback whose cost is feasible.

Compare three policies using a common independent evaluation set. The first fixes the pilot width in advance. The second increases it until a one-sample test passes. The third stops earlier and allocates the remaining work to multiple probes. A per-stage confidence bound used repeatedly must be adjusted for all stages. If there are at most g potential checks, assigning each failure probability γ/g makes their union cost at most γ without assuming independence across stages. Track quadrature error separately. A table recording only empirical error and the number of final probes misses the work and uncertainty of making the decision.

The frontier question is how much useful information about a residual is available from the same computations used to build the preconditioner. The conditional expectation arguments explain one safe separation of roles. Exchangeability offers other possibilities. Whichever route is chosen, state the exact distribution left to a held-out measurement after selection. This is the point at which an apparently convincing experiment becomes a testable claim.
-/

/-!
# 61. Reading guide and subject index

A useful way to read a randomized algorithm is to rewrite its theorem as a protocol. State the data access, when random bits are generated, which objects are held fixed, which error is measured and which event is being bounded. Make a second list of the matrix products, passes, words of storage and arithmetic operations. A change in just one of these lists can make two apparently contradictory results compatible.

## Embeddings and regression

David Woodruff’s [survey of sketching for numerical linear algebra](https://arxiv.org/abs/1411.4357) gives a broader setting for Chapters 1–15. Compare a norm guarantee on a fixed finite set with a subspace guarantee. Jelani Nelson and Huy Nguyễn give [lower bounds for oblivious embeddings](https://arxiv.org/abs/1308.3280). Check what is known about the input when the embedding distribution is selected. An input-dependent sampling rule is governed by different quantifiers.

For the fast transform compare Joel Tropp’s [analysis of subsampled Hadamard matrices](https://arxiv.org/abs/1011.1595) and the [matrix algorithms of Boutsidis and Gittens](https://arxiv.org/abs/1204.0062). Derive the length normalization for one column and determine whether rows are sampled with replacement. The proof in Chapter 15 makes a particular sampling choice.

Joel A. Tropp’s [User-Friendly Tail Bounds for Sums of Random Matrices](https://doi.org/10.1007/s10208-011-9099-z), Foundations of Computational Mathematics 12 (2012), 389–434, gives the general matrix Chernoff bounds. Compare its hypotheses with the common categorical law in Chapter 20. For the leverage computation read Drineas, Magdon-Ismail, Mahoney and Woodruff on [approximating statistical leverage and coherence](https://arxiv.org/abs/1109.3843). Clarkson and Woodruff’s [input sparsity algorithms](https://arxiv.org/abs/1207.6365) address the cost of even forming a sketch. Compare the number of operations per nonzero entry with that of a dense Gaussian map.

For Chapters 25–27 consult Epperly, Meier and Nakatsukasa on [stability of randomized least squares](https://arxiv.org/abs/2406.03468). A conditioning theorem for an exact change of variables leaves a substantial question about computed corrections. For Chapters 28–30 compare Cohen, Musco and Musco on [ridge leverage score sampling](https://arxiv.org/abs/1511.07263) with Cohen and collaborators on [preserving projection costs](https://arxiv.org/abs/1410.6801). Identify the additive term that is independent of the chosen projection before comparing two candidate solutions.

## Approximation and streaming

Halko, Martinsson and Tropp, [Finding structure with randomness](https://arxiv.org/abs/0909.4061), develops the deterministic and probabilistic analyses surrounding Chapters 31–35. In the Gaussian argument separate the inverse of the leading test block from the independent tail block. The moment of the inverse is sensitive to even one additional column. Cameron Musco and Christopher Musco’s [randomized block Krylov methods](https://arxiv.org/abs/1504.05477) show why retaining the earlier powers can matter. Compare their error criteria with the PCA example in Chapter 38.

For a positive matrix start with the [fixed-rank streaming construction](https://arxiv.org/abs/1706.05736) of Tropp, Yurtsever, Udell and Cevher. Then read Frangella, Tropp and Udell on [Nyström preconditioning](https://arxiv.org/abs/2110.02820). An accurate low-rank approximation and a good preconditioner make different demands on the neglected spectrum.

Tropp, Yurtsever, Udell and Cevher also develop [practical low-rank sketches](https://arxiv.org/abs/1609.00048) and [streaming methods for scientific simulation](https://arxiv.org/abs/1902.08651). After Chapters 42–45, draw the dependence of the reconstruction and of each residual test on the original random matrices. In a streaming setting a fresh verification product may require a pass that is no longer available.

## Queries, confidence and matrix functions

Meyer, Musco, Musco and Woodruff introduce [Hutch++](https://arxiv.org/abs/2010.09649). Chapter 50 derives one explicit budget with elementary confidence amplification. Jiang, Pham, Woodruff and Zhang prove the sharper high-confidence result cited in Chapter 52 in [Optimal sketching for trace estimation](https://arxiv.org/abs/2111.00664). For any lower-bound comparison record whether queries can depend on earlier outputs and which arithmetic model is used. Epperly, Tropp and Webber introduce [XTrace and XNysTrace](https://arxiv.org/abs/2301.07825). Study their efficient implementation after deriving the leave-one-out estimator by hand.

For symmetric indefinite inputs and determinants see Cortinovis and Kressner on [randomized trace estimates](https://arxiv.org/abs/2005.10009). For the broader spectral measure problem read Chen, Trogdon and Ubaru on [stochastic Lanczos quadrature](https://arxiv.org/abs/2105.06595). A uniform error for an entire cumulative distribution differs from an error for one smooth function of the eigenvalues.

Cortinovis and Toni’s preprint on [detecting when a single probe suffices](https://arxiv.org/abs/2601.05778) motivates the allocation problem of Chapters 57–60. Compare their decision procedure with the sufficient Frobenius test of Chapter 57 on the same pilot. Record how much auxiliary information each procedure uses. A useful report distinguishes a rigorous error certificate from an empirical predictor of small error.

## Three seminar problems for a second reading

Read Martínez Aguilar and Grigori on [block leverage score homogenizers](https://arxiv.org/abs/2612.18422). Assign the rows of a tall matrix to workers. Can two partitions with identical individual leverage scores give different maximum total leverage per worker? Specify what a parallel sampler would have to measure before deciding how many rows to keep on each worker. Compare this question with the pointwise guarantee in Chapter 22.

Jeendgar, Flint and Anzt consider [low-precision randomized sketching](https://arxiv.org/abs/2606.20195). In the experiment of Chapter 3, move the rounding operation from the saved Gram entries to the individual contributions before accumulation. Which numerical file changes? Give separate error budgets for forming the sketch and for solving the resulting least squares problem. Identify the first step at which a guarantee in exact arithmetic ceases to be directly applicable.

Compare Hallman's [two variations on XTrace](https://arxiv.org/abs/2512.02316) with Chapter 51. If the test vectors are stored as columns, which span is preserved by a right orthogonal transformation? Which leave-one-out spans depend on the chosen coordinates? Design a small experiment separating randomness in the span from randomness in its representation. Treat these papers as research readings. Their conclusions are outside the companion proof audit.

## Subject index by chapter

**A–D.** Adaptive stopping 45, 57, 60. Angle bound 7. Block Krylov space 36, 42. Chernoff inequality 20, 29. Coherence 14–17, 22. Compression 31, 49, 54. Confidence amplification 9, 48, 50. Control variate 59. Covariance 19, 51, 59. Cross term 7, 23. Deflation 49–51, 58. Determinant 55–57. Distortion 5–15.

**E–L.** Effective dimension 28–29, 41. Embedding 5–15, 20. Exchangeability 51. Failure event 1, 9–13, 21, 44–45, 48. Frobenius norm 4, 19, 32–33, 47–50. Gaussian test 10–12, 33–34, 44. Gram matrix 18–20. Hadamard transform 14–15. Hutch++ 50, 52. Importance sampling 18–19. Isotropy 8, 46, 53. Lanczos 54–57. Least squares 1–7, 23–27. Leverage 16–22, 28–29. Logarithm 55–57.

**M–R.** Matrix access model 1, 42–46, 52. Median 9, 48. Moment 8–10, 47, 53–54. Net 12. Nonadaptive queries 52. Nyström approximation 39–41, 56. Oversampling 32–34, 42. PCA 37–38. Power iteration 35. Preconditioning 25–27, 41, 56. Projection cost 30. QR factorization 2, 25, 31. Quadrature 53–57. Rank truncation 37, 40. Refinement 26–27. Ridge parameter 28. Roundoff 27, 35, 54.

**S–Z.** Sample mean 9, 48–51. Sign probe 8, 13, 46–51, 58. Singular values 3–4, 31–38. Spectral measure 53. Streaming 40, 42–45. Subspace iteration 35. Tail energy 32–34, 50. Trace 39–40, 46–60. Unbiasedness 19, 46, 51, 59. Variance 19, 47–52, 57–60. XTrace 51.
-/

end C26
