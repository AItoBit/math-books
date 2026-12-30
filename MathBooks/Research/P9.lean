import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace P9
open Matrix
open scoped BigOperators Matrix

/-!
# Random Matrices

## A spectrum at three distances

A laboratory sees a long stretch of nearly empty frequencies in a covariance spectrum. Is it a genuine gap, a trough in the density, or a fluctuation in the positions of a few levels? A sequence of empirical histograms can converge to the same smooth limit in all three experiments if the stretch shrinks with the sample size.

The distance from which we observe a spectrum is a mathematical parameter. This book changes it deliberately. A walk of fixed length sees a global moment. A resolvent evaluated a little above the real axis sees a window. A correlation kernel can follow a single spacing.

We will compare answers in regimes where two methods work, and keep track of what breaks when a window narrows. The gap question returns with two population variances in Chapter 16 and with a cubic singularity in Chapter 24.

## Who can use this book

The assumed background is the series’ P8, High-Dimensional Probability, and N5, Complex Analysis. You should be able to condition on part of a random vector, use convergence theorems for integrals, diagonalize a Hermitian matrix and continue an analytic function from an interval. We also use elementary graph theory, compactness of probability measures, Gaussian integration and multivariable calculus.

Each chapter has ten short sections followed by a Lean laboratory. Every second chapter ends with a figure you can reproduce from its formula. Read the worked problem in each chapter with the solution covered. The eight further problems on pages 381–388 connect techniques from different chapters.

This is a working research edition. External theorems are identified where they enter. The reading notes start on page 389. The formalization guide is on pages 395–396 and the subject index starts on page 397.

## What counts as a proof here

The global semicircle and sample covariance laws are proved from their stated hypotheses. Chapters 19–20 develop local estimates in a bulk interval. Later arguments also use stronger results from the literature. In particular the analysis of the Airy edge imports a uniform asymptotic estimate, and the comparison with correlated cusp statistics uses a published research theorem.

A statement about a moving scale needs more than a limiting density. We label predictions from density matching and distinguish them from convergence results. The figures illustrate finite identities or deterministic limits. None supplies probabilistic evidence for a theorem.

The Lean laboratories check selected mathematical steps. In each laboratory the displayed hypotheses and conclusion specify the scope. The analytic limits, most probability arguments and the literature inputs are outside the formalization. The accompanying declaration index lets a reader trace the exact boundary.

## The route through moments

Start with the signed triangle. Follow it through the second trace, the cycle fluctuation calculation and the sparse expansion. Each occurrence of an edge brings a power of the entry. The bookkeeping changes when a higher moment can grow with dimension.

## The route through covariance

For a statistics seminar, read Chapters 9–12 before the Gaussian comparison in Chapter 13. Then choose between detection in Chapter 14 and prediction in Chapter 15. Chapter 16 connects a heterogeneous population to the cusp in Chapter 24.

## The route through resolvents

Keep the spectral parameter explicit at each step. Chapter 17 sets the sign convention again. Chapters 18–20 distinguish closing a scalar equation from estimating its error. Chapters 21–24 explore how much of that information survives at a specified location or direction.

## The route through point processes

The finite calculation behind the sine kernel is accessible after Chapter 26. Chapters 28–30 use differential equations to follow oscillations to a turning point. Return to the projection identity before passing to the complex plane in Chapters 31–32.

## Conventions for reading formulas

Matrices are real symmetric or complex Hermitian when their eigenvalues are ordered on a line. We write $`A^*` for the conjugate transpose, $`A^\top` for transpose and $`\operatorname{tr}` for the unnormalized trace. The operator norm is the largest singular value. The squared Frobenius norm is $`\operatorname{tr}(A^*A)`.

An empirical measure includes multiplicities. A normalized trace divides by the dimension of the space on which the matrix acts. In Part II the feature dimension is $`p`, the number of observations is $`n`, and $`c_n=p/n`. Elsewhere $`n` usually denotes the order of a square matrix.

The Stieltjes transform uses $`(x-z)^{-1}`, hence has positive imaginary part above the real axis. Chapter 30 explicitly reverses the sign for a calculation with the logarithmic potential. Local letters are reset at changes of model.

## A preliminary check on scales

For a unit vector $`u` and Hermitian $`H`, expand $`u` in an orthonormal eigenbasis $`v_j`. This gives two distinct averages of a function $`f`.

$$`u^*f(H)u=\sum_j |\langle v_j,u\rangle|^2 f(\lambda_j),`

$$`n^{-1}\operatorname{tr} f(H)=n^{-1}\sum_j f(\lambda_j).`

If $`f` is the indicator of a band, the first average is the squared length of the projection onto that band. The second is the fraction of dimensions the band occupies. A band containing one vector can score one on the first average and only $`1/n` on the second.

The distinction explains why a principal component can matter even when removing its eigenvalue barely affects the empirical measure. It also explains why a directional local law has more content than a statement about normalized traces.

## A probability dictionary

Convergence in probability tests each fixed positive tolerance. Almost sure convergence puts the eventual estimates on one event of probability one. For a statement holding with probability tending to one we do not silently assume a summable failure rate. A union over a growing family of tests must be paid for explicitly.

The notation $`a_n=O(b_n)` for $`b_n>0` bounds the ratio in absolute value eventually. The relation $`a_n=o(b_n)` asks that the ratio tend to zero. A subscript on a bound may indicate a parameter on which its constant depends. A moment calculation with a constant depending on $`k` controls each fixed power, and needs a uniform estimate before $`k` can grow.

A centered entry has expectation zero. Independence is always specified on a set of free coordinates. Reflected entries of a Hermitian matrix are linked by conjugation.

## Four questions for a research seminar

**Normalization.** If the free entries have variance one, what rescaling leaves the mean squared eigenvalue of order one? On rectangular data, which dimension enters the divisor?

**Observation.** Does the statistic average all eigenvectors, select one deterministic direction or optimize a direction after observing the matrix? In the last case, check whether an independence argument still applies.

**Resolution.** Decide whether the interval is fixed before taking a limit. If the density vanishes at its center, compare the integrated mass with one eigenvalue. Then identify the estimate that would justify the resulting prediction.

**Failure.** Before extending a theorem, search for a coordinate distribution, a rare entry or a finite-rank perturbation that would defeat the proposed conclusion. The sign models in Part I and the two populations in Part II supply inexpensive tests of a new argument.
-/

/-!
# 1. What survives a change of basis?

## Three signs and two spectra

Put three independent fair signs $`a,b,c` on the edges of a triangle. Write $`A` for the symmetric matrix with these entries off the diagonal and zeros on it. One expansion gives

$$`\det(tI-A)=t^3-3t-2abc.`

Three bits went in. Only their product comes out in the spectrum. For positive product the polynomial factors as $`(t-2)(t+1)^2`. For negative product the eigenvalues change sign. The trace of the square is six in either case, and the trace of the cube is $`6abc`.

What happens when there are a million triangles? Some products will cancel, others will reinforce one another. Even products with common vertices can be independent. To exploit that distinction we will keep track of the edges visited by a walk, including how often it crosses each one.

## The empirical measure

Let $`H` be a real symmetric matrix of size $`n\ge1`. List its real eigenvalues with multiplicities. The empirical spectral measure gives mass $`1/n` to each occurrence. Our trace convention is

$$`\mu_H=\frac1n\sum_{j=1}^n\delta_{\lambda_j},`

$$`\int f\,d\mu_H=\frac1n\operatorname{tr}f(H).`

Indeed, orthogonal diagonalization defines $`f(H)` by applying $`f` on each eigenspace. Within a repeated eigenspace this action is scalar, so changing the orthonormal basis there changes nothing. The second equality follows by invariance of trace under conjugation.

Choosing $`f` to be an interval indicator counts a proportion. Choosing a power gives the same spectral information one would obtain by multiplying matrices and summing diagonal entries. We can compute these statistics before solving even one eigenvalue equation.

## Which probability is random?

For random $`H`, the measure $`\mu_H` is itself random. First draw the matrix, then draw an independent uniform index $`J` from $`\{1,\ldots,n\}`. The conditional law of $`\lambda_J` given $`H` is $`\mu_H`. Its unconditional law is the mean measure $`\mathbb E\mu_H`.

Suppose a single fair coin determines whether $`H=I` or $`H=-I`. In every dimension,

$$`\mathbb E\mu_H=\tfrac12(\delta_1+\delta_{-1}).`

No individual sample resembles that mixture. For instance the integral of $`x` is always at distance one from its mean. Even for bounded continuous tests one can detect the discrepancy by using $`x` clipped to the interval $`[-1,1]`.

A limit for the mean measure must therefore be accompanied by a fluctuation estimate if we want to describe a typical matrix.

## A Wigner array

Here is our standing dense model through Chapter 4. For each $`n`, the real variables $`\xi_{ij}` with $`1\le i\le j\le n` are independent, centered, and have uniformly bounded absolute moments of every fixed positive integer order. Uniformity includes the dimension. For $`i<j` require $`\mathbb E\xi_{ij}^2=1`. Set

$$`H_{ij}=H_{ji}=n^{-1/2}\xi_{ij}\quad(i\le j).`

We allow zero diagonal and make no identical distribution assumption. An upper triangle of independent fair signs qualifies. So do independent centered Gaussian entries with variance one above the diagonal and two on it. Matrices of different sizes may share randomness.

The duplication below the diagonal matters. Following an edge backwards multiplies by exactly the variable encountered on the way out. Treating these as independent variables would erase the leading contribution.

## How to choose a scale

Let $`e_i` be a coordinate vector and write $`d_i=\mathbb E\xi_{ii}^2`. Independence plays no role in the identity

$$`\mathbb E\|He_i\|^2=\frac{n-1+d_i}{n}.`

Without the square root in the normalization, a coordinate vector would acquire a typical squared length of order $`n` in mean. Averaging the displayed identity over $`i` yields the expected second spectral moment since $`\operatorname{tr}H^2` is the sum of all squared entries.

Thus our choice gives a limiting root mean square scale of one in the averaged sense. A bound on the largest eigenvalue would be stronger. For a diagonal matrix with a single nonzero entry $`\sqrt n`, the empirical second moment is exactly one, yet every bounded continuous test sees a limiting point mass at zero.

## The first observable

Denote the normalized trace of $`H^k` by $`M_k`. The constant observable $`M_0=1` fixes the mass. The next one records the center of the spectrum, and only diagonal noise contributes. Independence gives

$$`\operatorname{Var} M_1=n^{-3}\sum_i d_i.`

In particular $`M_1` tends to zero in mean square, with root mean square error of order at most $`1/n`. If all diagonal entries are zero this trace vanishes identically.

It would be a mistake to infer symmetry of the spectrum from a small first moment. The triangle with three positive signs already has center zero and asymmetric spectrum. Symmetry in the limiting density will come from the vanishing of every fixed odd moment together with enough growth control for uniqueness.

## A fluctuation one can measure

Take zero diagonal and identically distributed off-diagonal inputs with fourth moment $`\beta`. For $`n\ge2`, the second moment counts each unordered edge twice. Consequently

$$`M_2=\frac{2}{n^2}\sum_{i<j}\xi_{ij}^2,`

$$`\operatorname{Var} M_2=\frac{2(n-1)}{n^3}(\beta-1).`

The variance formula uses independence between different edges, including edges with one common endpoint. Its coefficient distinguishes signs from Gaussians. Signs have deterministic squares, while standard Gaussians give $`\beta=3` by integration by parts.

Even if two models converge to the same density, they need not have the same centered trace fluctuations. Multiplying $`M_2-\mathbb E M_2` by $`n` leaves a variance approaching $`2(\beta-1)`. We will return to this normalization when counting cycles in Chapter 6.

## Changing signs at vertices

For a diagonal matrix $`D` of signs, $`DHD` has the spectrum of $`H` because $`D` is its own inverse. On a path from $`i` to $`j`, changing edge weights this way multiplies their product by $`D_{ii}D_{jj}`. All interior signs occur twice. In particular a closed path keeps its weight.

On a tree with nonzero real edge weights one can make every edge positive. Start with a root sign of one and assign each child its parent's sign times the sign of their connecting edge. Unique paths ensure consistency.

For a connected graph with cycles, first do this on a spanning tree. Each remaining edge then carries the sign of the cycle it closes. This identifies an obstruction to removing all the randomness by conjugation.

## Exercise on dependent entries

**Problem.** Take independent fair vertex signs $`s_i`. Set the diagonal to zero and $`H_{ij}=s_i s_j/\sqrt n` for $`i\ne j`. Verify pairwise independence of distinct unordered edge variables and find the limiting empirical measure.

**Solution.** Disjoint edges use disjoint signs. For two edges with a common vertex, condition on its sign. The remaining two independent signs still yield the uniform law on four ordered pairs. This conditional law is constant in the shared sign.

Writing $`s` for the column of signs gives

$$`H=(ss^\top-I)/\sqrt n.`

The eigenvalue along $`s` is $`(n-1)/\sqrt n`, and the orthogonal complement has eigenvalue $`-1/\sqrt n`. Thus every bounded continuous test converges to its value at zero. Pairwise independence alone allows all triangle products to have the same sign.

## The global target

**Semicircle theorem.** Place the standing arrays on a common probability space. With probability one, for every bounded continuous real function $`f`,

$$`\int f\,d\mu_H\longrightarrow\int f(x)\rho(x)\,dx,`

$$`\rho(x)=\frac{\sqrt{(4-x^2)_+}}{2\pi}.`

Here $`u_+=\max(u,0)`. This is weak convergence of probability measures. The full-probability event will work simultaneously for all tests, even though the class of tests is uncountable.

We will compute expected powers as sums over walks, identify the resulting sequence with integrals against this density, and count pairs of walks to control fluctuations. One last approximation argument will turn polynomial information into weak convergence. Each step has its own obstruction. In particular, polynomial approximation on a fixed interval needs a separate estimate outside that interval.

## Lean · Reversing an edge

For a symmetric real matrix the second trace is an entrywise energy. In Lean the argument uses symmetry only in the innermost sum, after expanding trace and matrix multiplication. The dimension is arbitrary, and the identity also includes diagonal entries. Dividing by the size gives the second spectral moment for positive size.
-/

theorem wSecond {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, H i j = H j i) :
    trace (H * H) = ∑ i, ∑ j, (H i j)^2 := by
  simp only [trace, diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← h i j, pow_two]

/-!
# 2. Counting closed words

## Multiplication as a walk

Write $`\xi_{ji}=\xi_{ij}` for $`i<j`. A term in a matrix product chooses an intermediate index at every multiplication. Taking the trace identifies the final index with the first. For $`k\ge1` we obtain

$$`M_k=n^{-1-k/2}\sum_w X_w,`

$$`X_w=\prod_{t=0}^{k-1}\xi_{i_t i_{t+1}}.`

The sum runs over $`w=(i_0,\ldots,i_k)` with entries in $`\{1,\ldots,n\}` and $`i_k=i_0`. A choice of starting point is part of the data. The word $`12131` and the word $`21312` thus contribute separately, even though cyclic rotation carries one to the other.

A step from an index to itself uses a diagonal entry. We retain these loops until a counting argument shows precisely how much they cost.

## Edges remember multiplicity

For a word $`w`, let $`G_w` be its connected graph of visited vertices and distinct unordered edges. A repeated edge appears only once in this graph. Attach to each edge $`a` its traversal count $`r_a`, adding both directions. Then

$$`\mathbb E X_w=\prod_{a\in G_w}\mathbb E\xi_a^{r_a},`

where the product ranges over the edges. An edge seen exactly once kills the term. This is the first useful reduction in what looked like a sum of $`n^k` terms.

A third power need not vanish. For example, repeating a triangle three times gives three distinct edges of multiplicity three, and a law with nonzero skewness can give a nonzero expectation. We will need only the exclusion of single occurrences.

## Shapes and labelings

Replace the first vertex seen by $`1`, the next new vertex by $`2`, and continue. For example, $`7479747` becomes $`1213121`. This canonical word remembers the equality pattern of the indices and forgets their numerical values. Call it the shape of the walk.

If a shape has $`v` vertices, the number of ways to restore the labels is

$$`(n)_v=n(n-1)\cdots(n-v+1).`

It vanishes when $`v>n`. At fixed $`k` there are at most $`k^k` shapes, since the final position is prescribed and the first $`k` positions can use at most $`k` symbols.

Labels may affect moments when the input laws differ by location. For an upper bound it suffices to multiply the count by the largest absolute expectation among the labelings.

## Paying for a vertex

Let $`e` count distinct edges. Every new vertex after the first needs a new edge to reach it. For any word with nonzero expectation we therefore have

$$`v-1\le e\le\lfloor k/2\rfloor.`

Hölder's inequality bounds $`\mathbb E|X_w|` by the uniform bound on $`k`th absolute moments, even with repeated variables. A shape contributes at most a constant depending on $`k` times

$$`n^{v-1-k/2}.`

For odd $`k` the exponent is at most $`-1/2`. For $`k=2r` a nonvanishing limit requires $`v=r+1` and $`e=r`. These equalities exhaust the length budget. Each edge is seen twice, and every edge must have been used to discover a vertex. There is no room for a loop or a cycle.

## The two sources of loss

For any surviving word, define $`b=e-v+1`, the number of edges outside a spanning tree, counting loops. Also define $`s=k-2e`, the number of traversals remaining after allocating two to each edge. The exponent becomes

$$`v-1-k/2=-b-s/2.`

There is a useful refinement for odd length. On a tree, deleting an edge separates the vertices into two sets. A closed walk crosses the cut equally often in each direction. Thus all edge multiplicities are even and the length is even.

When $`k` is odd we must have both $`b\ge1` and $`s\ge1`. Consequently $`\mathbb E M_k=O_k(n^{-3/2})`. This estimate applies even with skewed diagonal inputs. A single loop traversed three times shows why one cannot generally remove that caveat about skewness.

## Traversing a tree twice

In a leading word of length $`2r`, each edge of the tree is crossed once in each direction by the cut argument. Root the tree at $`i_0`. On first crossing an edge the walk enters a new subtree. At its second crossing the walk leaves forever.

To see why the entire subtree must be explored before this exit, suppose an edge inside it remained unvisited. Reaching that edge later would require a third crossing of the separating edge, which the multiplicity rule forbids.

The walk thus specifies an order on the children of each vertex, namely their order of discovery. Conversely, visiting children in this order, completing each entire subtree before moving on, recovers the walk. This correspondence uses rooted trees with ordered children.

## Height encodes the labels

Record $`U` when a leading walk discovers a child and $`D` when it returns to a parent. Distance from the root never becomes negative and ends at zero. A string of $`r` rises and $`r` falls satisfying this constraint is a Dyck path of semilength $`r`.

Recover a shape from a path by starting a stack with vertex $`1`. On $`U`, create the next unused label, connect it to the current top, and push it. On $`D`, pop and move to the newly exposed top. The height condition prevents popping the initial vertex.

For example,

$$`UUDUDD\quad\longleftrightarrow\quad1232421.`

Every edge created is closed exactly once. The stack also explains the nesting that makes these configurations countable by a simple recurrence.

## The expected moment formula

Write $`C_r` for the number of Dyck paths of semilength $`r`, with $`C_0=1`. Each leading shape has $`(n)_{r+1}` labelings. Every factor in its expected weight is the second moment of an off-diagonal input and equals one. Hence for fixed $`r\ge1`,

$$`\mathbb E M_{2r}=C_r\frac{(n)_{r+1}}{n^{r+1}}+O_r(n^{-1}).`

The error comes from the finitely many other shapes. Their exponents are negative integers, and the constants may depend on the input moment bounds. The ratio in the main term is a fixed finite product of factors $`1-j/n` and tends to one.

This argument compares different entry distributions without ever comparing their densities. It works just as well for laws supported on finitely many values.

## Exercise on the fourth moment

**Problem.** With zero diagonal and common off-diagonal fourth moment $`\beta`, compute $`\mathbb E M_4` exactly.

**Solution.** A surviving walk has either two edges, each seen twice, or one edge seen four times. In the first case the two distinct edges form a tree on three vertices. The shapes are $`12131` and $`12321`. In the second case the only shape is $`12121`. Thus

$$`\mathbb E M_4=\frac{2(n)_3+\beta(n)_2}{n^3}.`

For $`n=2` the answer reduces to $`\beta/4`, as it must from the eigenvalues $`\pm\xi_{12}/\sqrt2`. For large $`n` the first correction to the limit two is $`(\beta-6)/n`. Both the fourth moment and the exclusion of colliding labels enter that coefficient. Counting only the exceptional shapes would miss the negative six.

## A warning about large powers

A shape count bounded by $`k^k` is harmless for fixed $`k`. To bound the spectral radius by moments, however, one might try

$$`\Pr(\|H\|\ge t)\le n\,\mathbb E M_{2r}/t^{2r},`

where $`\|H\|` is the largest absolute eigenvalue. This follows by retaining the largest term in the nonnegative even trace and applying Markov's inequality. The prefactor $`n` defeats a fixed choice of $`r`.

Even granting a bound of order $`4^r` on the expected moment, one would want $`r` at least of order $`\log n` for fixed $`t>2`. Our crude count then exceeds any fixed power of $`n`. A high moment proof needs estimates uniform in the length, especially for walks just one vertex short of a tree.

## Lean · Counting the lost labels

Encode the vertex, edge and length counts by natural numbers. The first implication identifies the equality case at even length. The second uses the extra fact that a surviving odd walk cannot live on a tree. These are the arithmetic steps after connectivity and traversal multiplicity have been established.
-/

theorem wTreeCounts (v e r : ℕ)
    (connected : v ≤ e + 1)
    (paired : 2 * e ≤ 2 * r)
    (full : r + 1 ≤ v) :
    v = r + 1 ∧ e = r := by
  omega

theorem wOddLoss (v e r : ℕ)
    (cyclic : v ≤ e)
    (paired : 2 * e ≤ 2 * r + 1) :
    2 * v + 1 ≤ 2 * r + 1 := by
  omega

/-!
## Figure 1 · Heights of closed walks

For six steps there are five nonnegative paths with increments one in absolute value and final height zero. The horizontal coordinate counts steps and the vertical coordinate is distance from the root.

The tallest path discovers three successive children before retreating. The flattest discovers three children of the root. Every path records a different visit order even when two underlying trees become isomorphic after forgetting the root and the order of siblings.
-/

/-!
# 3. Why a semicircle?

## The first return

Every nonempty Dyck path decomposes uniquely as $`UADB`. The first return to height zero locates the displayed $`D`. Lowering the portion between these two steps by one gives an arbitrary Dyck path $`A`. The remaining portion $`B` is another. Counting the possible lengths gives

$$`C_{r+1}=\sum_{j=0}^r C_j C_{r-j}.`

Starting at one, this rule gives $`1,1,2,5,14,42` for semilengths zero through five. For instance, among the five paths at semilength three, two return immediately, one first returns at step four, and two wait until the end.

In a walk interpretation the first excursion includes an entire first child's subtree. Cutting before its return would leave an unfinished edge connecting the two pieces and destroy the product rule.

## Reflecting a bad prefix

There are $`\binom{2r}{r}` balanced strings before imposing the nonnegative height condition. Take a bad string and exchange rises with falls up to and including its first visit to height $`-1`. The resulting string ends at $`+2`. Conversely, in any string ending at $`+2`, reflect the prefix ending at the first visit to $`+1`.

The maps are inverse since the reflected prefix stays on the other side of zero until the last step of that prefix. Counting strings ending at $`+2` gives, for $`r\ge1`,

$$`C_r=\binom{2r}{r}-\binom{2r}{r+1}`

$$`=\frac1{r+1}\binom{2r}{r}.`

These are the Catalan numbers. In particular $`C_r\le4^r`, directly from counting all binary strings. This exponential bound will also control tails of measures with these moments.

## An algebraic power series

Let $`C(t)=\sum_{r\ge0} C_r t^r`. The exponential bound just proved gives absolute convergence for $`|t|<1/4`. Multiplying the series and matching the coefficient in the first-return recurrence gives

$$`C=1+tC^2.`

The solution finite at the origin is

$$`C(t)=\frac{2}{1+\sqrt{1-4t}},`

with the square root equal to one at zero. The alternative branch would have a pole. One could also work entirely with formal series since the equation recursively determines each coefficient from earlier ones.

The location of the square root singularity matters. The variable $`t` counts pairs of steps. Substitution of $`t=z^{-2}` will place the two nearest real singularities in the spectral variable at $`z=\pm2`.

## Integrating the candidate density

To check the semicircle candidate directly, put $`x=2\cos\theta` for $`0\le\theta\le\pi`. The square root in $`\rho` becomes $`2\sin\theta`, and the oriented integral reverses endpoints. Thus

$$`\rho(x)|dx|=\frac2\pi\sin^2\theta\,d\theta.`

The right side integrates to one. Odd moments vanish by reflection about $`\theta=\pi/2`. For even moments introduce

$$`J_r=\int_0^\pi \cos^{2r}\theta\,d\theta.`

The moment of order $`2r` is $`2\cdot4^r(J_r-J_{r+1})/\pi` since $`\sin^2\theta=1-\cos^2\theta`. The difference between two adjacent integrals is important. Uniform angle on the circle would produce the arcsine law with more mass near the endpoints. Our angular weight suppresses both endpoints.

## The integral recursion

Integrate $`J_{r+1}` by parts with $`\cos^{2r+1}\theta` as the factor to differentiate and $`\cos\theta` as the factor to integrate. The boundary term vanishes by the sine factor. Therefore

$$`J_{r+1}=(2r+1)(J_r-J_{r+1}).`

Since $`J_0=\pi`, the ratio $`(2r+1)/(2r+2)` gives $`J_r=\pi\,4^{-r}\binom{2r}{r}` by induction. Moreover $`J_r-J_{r+1}=J_r/(2r+2)`. Inserting these expressions yields

$$`\int x^{2r}\rho(x)\,dx=C_r.`

We have now identified the leading expectation of every fixed normalized trace. The calculation also yields a useful check on normalization. A density supported on $`[-1,1]` obtained by dividing these eigenvalues by two would have second moment $`1/4`.

## Uniqueness from growth

Could another probability law have the same moments? Suppose $`\nu` does. For every $`R>2` and positive integer $`r`, Markov's inequality gives

$$`\nu(|x|\ge R)\le(2/R)^{2r}.`

Taking $`r` to infinity removes that tail entirely. Taking a countable sequence of $`R` decreasing to two places the whole measure on $`[-2,2]`.

On this compact interval, polynomials uniformly approximate every continuous real function by Weierstrass's theorem. Agreement on monomials implies agreement on polynomials, hence on continuous functions by uniform approximation. To recover the mass to the left of $`a`, take continuous functions equal to one through $`a` and decreasing linearly to zero on $`[a,a+1/j]`. Dominated convergence gives agreement of the distribution functions as well.

## Reading a transform at infinity

The Stieltjes transform in our sign convention is the integral of $`(x-z)^{-1}`. For the semicircle law write $`m_{\rm sc}(z)`. When $`|z|>2`, expanding geometrically is legitimate since $`|x/z|\le2/|z|<1` throughout the support. Uniform convergence gives

$$`m_{\rm sc}(z)=-z^{-1}C(z^{-2}).`

Substitution into the power series equation gives

$$`1+z m_{\rm sc}+m_{\rm sc}^2=0.`

Both sides of this polynomial identity in the transform are analytic off the interval $`[-2,2]`. Differentiation under the integral is justified on each compact set separated from the interval. The identity theorem therefore extends the equation to that entire connected domain. We obtained a resolvent equation simply by cutting a tree at its first return.

## Which root belongs to a measure?

In the upper half-plane $`z=E+i\eta` with $`\eta>0`, the imaginary part of $`(x-z)^{-1}` equals $`\eta/((x-E)^2+\eta^2)`. Integrating shows $`\operatorname{Im}m_{\rm sc}>0`. The two roots of our quadratic multiply to one, and the reciprocal of a number in the upper half-plane lies in the lower half-plane. This singles out the physical root.

For $`-2<E<2` we obtain

$$`m_{\rm sc}(E+i0)=\frac{-E+i\sqrt{4-E^2}}2.`

Indeed, the roots remain bounded as $`\eta` decreases to zero, and only the displayed limiting root has nonnegative imaginary part. Its imaginary part divided by $`\pi` recovers the density at $`E`. The square root has now appeared through both angular integration and walk enumeration.

## Exercise on the edge exponent

**Problem.** Estimate the limiting mass of $`[2-h,2]` as $`h` decreases to zero. Find the width at which multiplying this mass by $`n` gives order one.

**Solution.** Substitute $`x=2-u` in the density. For $`0\le u\le h\le1` the mean value theorem gives $`\sqrt{1-u/4}=1+O(u)` uniformly. Hence

$$`\rho(2-u)=\frac{\sqrt u}{\pi}(1+O(u)),`

$$`\int_{2-h}^2\rho=\frac{2h^{3/2}}{3\pi}+O(h^{5/2}).`

The requested scale is $`h\asymp n^{-2/3}`, where $`\asymp` means comparable up to positive constants. This is a prediction from the deterministic density. A weak limit alone does not give the probability of finding an eigenvalue in an interval that shrinks with the matrix size.

## Crossing and nesting

Join the two times an edge occurs in a leading walk by an arc over the time axis. The subtree rule forbids crossings. Conversely every noncrossing pairing specifies a Dyck path by treating first endpoints as rises and second endpoints as falls. The match is forced because closing any earlier open arc before the most recent one would create a crossing.

At length four, the missing pairing is

$$`\{\{1,3\},\{2,4\}\}.`

An ordinary real Gaussian has fourth moment three, counting all three pairings, whereas the semicircle has fourth moment two. This difference comes from the ordered trace and the number of freely assignable labels. It suggests a way to recognize the same combinatorics in products involving several independent matrices, where each pair must also respect the matrix label.

## Lean · Substituting the Catalan series

Take a nonzero complex spectral parameter and a value $`c` satisfying the Catalan relation after clearing denominators. The substitution $`zm=-c` forces the quadratic equation for the transform. This checks the algebra with the book's sign convention. Convergence of the series and the analytic choice of root remain separate questions.
-/

theorem wCatalan (c z m : ℂ) (hz : z ≠ 0)
    (hc : z^2 * c = z^2 + c^2)
    (hm : z * m = -c) :
    1 + z * m + m^2 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  calc
    _ = z^2 + z^2 * (z*m) + (z*m)^2 := by
      ring
    _ = (z^2 + c^2) - z^2*c := by
      rw [hm]
      ring
    _ = z^2 * 0 := by rw [hc, sub_self, mul_zero]

/-!
# 4. From two walks to a law

## The covariance expansion

Freeze a positive integer $`k`. The variance of a real normalized trace is a sum over two marked walks, each of length $`k`. Using the notation of Chapter 2,

$$`\operatorname{Var} M_k=n^{-2-k}\sum_{w,u}\Delta(w,u),`

$$`\Delta=\mathbb E(X_wX_u)-\mathbb EX_w\,\mathbb EX_u.`

The subtraction is essential. If we sum the two pieces separately and bound absolute values, pairs of disjoint trees can contribute order one. Yet the same labeled pair occurs with equal weight and opposite signs in the two sums.

Our first task is therefore to cancel pairs before counting them. The argument will work at every fixed order and requires no information about how matrices of different dimensions are coupled. It even allows the input distributions to change between dimensions.

## When can a pair contribute?

If $`w` and $`u` have disjoint edge sets then the two products depend on disjoint collections of independent inputs. Their covariance vanishes exactly. They may share a vertex or several vertices. Sharing only vertices creates no dependence in the standing model.

If an edge appears exactly once in the combined pair, it kills the expectation of the product by centering. The separate expectation for the word containing that edge also vanishes. In either case $`\Delta=0`.

Thus a contributing pair shares an edge and has no singleton in the union. The union graph is connected, and with $`e` distinct edges and $`v` distinct vertices it obeys

$$`v\le e+1,\qquad 2e\le2k.`

These inequalities alone would give variance of order at most $`1/n`. We can gain a further power by inspecting equality.

## The impossible shared tree

Suppose $`v=k+1`. The preceding inequalities force $`e=k`, so the union is a tree and every edge appears exactly twice in total. Choose a shared edge. Deleting it separates the tree into two components.

The first closed walk crosses that cut a positive even number of times, since it uses the chosen edge and ends where it started. The second walk does the same. The shared edge is the only way across, so its total multiplicity must be at least four. This contradicts equality.

Consequently every contributing pair satisfies

$$`v\le k.`

This argument is stronger than inspecting just the parity of the combined traversal count. It uses the closure of each walk separately. Joining the two index strings into one long walk without marking their original endpoints could lose precisely this extra constraint.

## A summable variance bound

Canonicalize the pair by scanning the first word and then the second with one shared list of previously seen labels. There are at most $`(2k)^{2k}` resulting patterns. Each contributing pattern has at most $`n^k` labelings. Hölder's inequality, now at order $`2k`, bounds both expectations in the covariance expression, including the product of separate expectations, by a fixed constant.

Multiplying by the normalization proves

$$`\operatorname{Var} M_k\le B_k n^{-2}.`

The constant $`B_k` depends only on $`k` and the uniform moment bounds. It need not behave well as $`k` grows. The fluctuation calculation for $`M_2` shows that the exponent of $`n` is sharp for some admissible inputs.

The same bound says that the unnormalized trace has bounded variance at fixed power, which is the natural starting point for studying order-one fluctuations.

## A single event for all powers

For any positive integers $`k,j`, Chebyshev's inequality yields

$$`\sum_{n=1}^\infty \Pr(|M_k-\mathbb E M_k|>1/j)`

$$`\le j^2 B_k\sum_{n=1}^\infty n^{-2}<\infty.`

The probability that at least one violation occurs after dimension $`N` is bounded by the corresponding tail of this series. Letting $`N` tend to infinity shows that infinitely many violations have probability zero. This is the first Borel–Cantelli argument.

Intersect the resulting events over all $`k,j`. Countability keeps the probability equal to one. On that event all moments converge simultaneously to their semicircle values by the expectation formulas. For the rest of this chapter fix one outcome in this event. We now have a purely deterministic sequence of probability measures, which we denote by $`\nu_n`.

## Keeping mass in view

Since the second moments converge to one, their supremum $`L` is finite, including the finitely many initial terms. Therefore

$$`\sup_n\nu_n(|x|>R)\le L/R^2.`

This is tightness. For any tolerance one compact interval contains all but that much mass of every measure in the sequence.

Here one can improve the tail bound for any fixed $`R>2`. For each integer $`r\ge1` take the upper limit in $`n` after applying the moment bound of order $`2r`. The result is at most $`C_r/R^{2r}\le(2/R)^{2r}`. Now let $`r` tend to infinity.

Thus the mass outside this fixed interval actually vanishes in the limit. An approximation using polynomials will require the same assertion after multiplying the tail by an unbounded power of $`x`.

## The tail of a polynomial

Let $`p` have degree $`d` and let $`A` be the sum of its absolute coefficients. For $`|x|>R>2` and $`2r\ge d`,

$$`|p(x)|\le A R^{d-2r}|x|^{2r}.`

Integrating over this tail and passing to the upper limit gives

$$`\limsup_n\int_{|x|>R}|p|\,d\nu_n\le A R^d(2/R)^{2r}.`

We may choose $`r` as large as we like after $`p` and $`R` are fixed. The left side therefore vanishes. No estimate for the coefficients of a best approximating polynomial is required.

The order of choices is useful in other moment arguments. Trying to enlarge the approximation interval after computing the polynomial could invalidate the approximation. Here the interval can stay fixed throughout the proof.

## Finishing the semicircle theorem

Take any bounded continuous real $`f` and any $`\epsilon>0`. Choose a polynomial $`p` within $`\epsilon` of $`f` on $`[-3,3]`. On that interval each probability measure incurs error at most $`\epsilon` when replacing $`f` by $`p`. Outside, the semicircle has zero mass, while the $`\nu_n` integrals of both $`|f|` and $`|p|` tend to zero by the tail estimates.

The integrals of $`p` converge by linearity and simultaneous moment convergence. Hence

$$`\limsup_n\left|\int f\,d\nu_n-\int f\rho\right|\le2\epsilon,`

where the last integral uses Lebesgue measure. Letting $`\epsilon` decrease to zero proves the theorem.

The argument used no further exceptional events depending on $`f`. That is why the countable probability statement about powers was enough for an uncountable family of tests.

## Exercise on the largest eigenvalue

**Problem.** Prove that almost surely $`\liminf_n\lambda_{\max}(H)\ge2`. Can weak convergence to the semicircle alone imply an upper bound of two for the limit superior?

**Solution.** For $`0<h<1`, take a continuous triangular function supported on $`[2-h,2]`, rising from zero to one at the midpoint and falling back to zero. Its semicircle integral is positive. Eventually its empirical integral is positive too, so some eigenvalue exceeds $`2-h`. Decreasing $`h` to zero proves the lower bound.

For the second question, start with any deterministic sequence of empirical measures tending to the semicircle, such as one outcome from our probability-one event. Replace one eigenvalue in each dimension by $`n`. Any bounded test changes by at most $`2\|f\|_\infty/n`, yet the largest eigenvalue diverges. These modified matrices need not satisfy the Wigner assumptions.

## Counting in fixed intervals

Denote by $`F_n(t)` the mass of $`(-\infty,t]` and by $`F(t)` the corresponding semicircle mass. Approximate the indicator from above by a continuous cutoff decreasing from one to zero between $`t` and $`t+h`, and from below by shifting this cutoff left by $`h`. Their limiting integrals differ by at most $`2h/\pi`, using the maximum of $`\rho`. Thus $`F_n(t)\to F(t)` for every $`t`.

In fact the convergence is uniform. Choose a finite grid from $`-2` to $`2` so that adjacent $`F` values differ by at most $`\epsilon`. Eventually all grid errors are below $`\epsilon`. Between consecutive grid points monotonicity bounds the error by $`2\epsilon`, and the endpoints bound the exterior tails.

Differences of distribution functions now give all half-open interval proportions with vanishing absolute error. Relative error in tiny intervals remains another matter.

## Lean · Squaring a centered sum

At each sample, write $`x_i` for the contribution from a word and $`a_i` for its expectation. Before taking any further expectations, the centered square expands as an ordered double sum. The second result isolates the contribution of a pair whose product expectation already factors. Both identities hold for arbitrary real inputs.
-/

theorem wPaired {ι : Type} [Fintype ι]
    (x a : ι → ℝ) :
    ((∑ i, x i) - ∑ i, a i)^2 =
      ∑ i, ∑ j, (x i - a i) * (x j - a j) := by
  rw [← Finset.sum_sub_distrib, pow_two]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem wFactor (p a b : ℝ) (h : p = a*b) :
    p - a*b = 0 := by
  exact sub_eq_zero.mpr h

/-!
## Figure 2 · The mass near a soft edge

The curve is the density $`\sqrt{4-x^2}/(2\pi)` on its support. The shaded tail begins at $`1.4`. Its small area comes from two factors, the short interval and the vanishing height.

More precisely $`\rho(2-h)=\sqrt h\sqrt{1-h/4}/\pi`. Integrating from zero to $`\delta` gives $`2\delta^{3/2}/(3\pi)+O(\delta^{5/2})`. Halving a small edge interval retains about $`35` percent of its mass.
-/

/-!
# 5. Removing the moment assumptions

## Two ways of being small

A matrix can be large in norm while acting on very few directions. It can also move every direction slightly while having full rank. To extend the semicircle theorem we need ways of judging both kinds of perturbations by their effect on empirical measures.

For a symmetric matrix $`A` let $`N_A(t)` count its eigenvalues at most $`t`, with multiplicities. For any real matrix $`D` write

$$`\|D\|_F^2=\sum_{i,j}D_{ij}^2.`

We will control distribution functions by the rank of $`A-B` and Lipschitz tests by its Frobenius norm. Both estimates are deterministic. Their different sensitivities become visible when removing the mean of the entries or discarding rare large observations.

Throughout this chapter eigenvalues are listed in increasing order. All comparisons refer to two real symmetric matrices of the same size.

## Counting directions below a level

The number $`N_A(t)` is the maximal dimension of a subspace $`V` on which

$$`x^\top A x\le t\|x\|^2\quad(x\in V).`

The span of eigenvectors below or at the threshold attains this dimension. Any larger subspace intersects the span above the threshold nontrivially, contradicting the displayed bound.

Intersect an attaining space for $`A` with the kernel of $`A-B`. This costs at most $`\operatorname{rank}(A-B)` dimensions, and the quadratic forms agree on the intersection. Applying the characterization to $`B` and then reversing the roles proves

$$`|N_A(t)-N_B(t)|\le\operatorname{rank}(A-B).`

The estimate holds simultaneously at every threshold, including repeated eigenvalues. After division by $`n`, changing a matrix on a subspace of dimension $`o(n)` cannot alter a continuous limiting distribution function.

## Overlap of two eigenbases

Let $`(u_i)` and $`(v_j)` be orthonormal eigenbases for $`A` and $`B`, with increasing eigenvalues $`a_i` and $`b_j`. The matrix $`P_{ij}=|\langle u_i,v_j\rangle|^2` has nonnegative entries and every row and column sums to one by Parseval. Spectral decomposition gives

$$`\operatorname{tr}(AB)=\sum_{i,j} a_i P_{ij} b_j.`

Set $`c_i=\sum_jP_{ij}b_j`. Each $`c_i` averages the $`b_j`, but the important fact concerns whole groups of rows. For the last $`m` rows, their sum is a weighted sum of the $`b_j` with weights in $`[0,1]` adding to $`m`.

Moving weight from a smaller entry to a larger one can only increase this sum. Filling the last $`m` locations therefore bounds it above by the sum of the largest $`m` eigenvalues of $`B`.

## A matching inequality

The tail sums of $`b_i-c_i` are nonnegative and the full sum is zero. Expanding $`a_i` as $`a_1` plus its successive increments yields

$$`\sum_i a_i(b_i-c_i)\ge0.`

Indeed the constant term vanishes, and each increment multiplies one nonnegative tail. Thus $`\operatorname{tr}(AB)\le\sum_i a_i b_i`. Expand $`\operatorname{tr}((A-B)^2)` and use symmetry to obtain the Hermitian case of the Hoffman–Wielandt inequality,

$$`\sum_i(a_i-b_i)^2\le\|A-B\|_F^2.`

No separation of adjacent eigenvalues is needed. Even when two eigenspaces rotate sharply near a degeneracy, the ordered eigenvalue lists remain stable in this averaged sense.

Equality holds for diagonal matrices with entries in the same increasing order. This also shows why one cannot improve the coefficient in front of the squared perturbation norm.

## A metric suited to truncation

Write $`\mu_A f=\int f\,d\mu_A`. If $`f` is $`L`-Lipschitz, so $`|f(x)-f(y)|\le L|x-y|`, the ordered matching bound and Cauchy–Schwarz give

$$`|\mu_A f-\mu_B f|\le L\|A-B\|_F/\sqrt n.`

For random matrices the expectation of the right side is bounded by $`L` times the square root of $`\mathbb E\|A-B\|_F^2/n`. This form needs only second moments.

Convergence against bounded Lipschitz tests suffices for our continuous target distribution. Indeed the piecewise linear cutoffs from Chapter 4 are bounded Lipschitz. They recover distribution functions. Once those converge, truncate a bounded continuous test to a large interval with small exterior mass and approximate it there by step functions on a fine partition. The interval masses converge by subtraction.

## Truncate, then center

Now take independent copies of a single real variable $`X` with $`\mathbb EX=0` and $`\mathbb EX^2=1` above the diagonal. Set the diagonal to zero. No higher moments are assumed. Couple each input to

$$`Y_K=X\mathbf1_{\{|X|\le K\}}-\mathbb E[X\mathbf1_{\{|X|\le K\}}].`

The difference $`X-Y_K` is the centered discarded tail, so its second moment is bounded by

$$`\tau_K^2=\mathbb E[X^2\mathbf1_{\{|X|>K\}}].`

This tends to zero by dominated convergence. In particular the standard deviation $`\sigma_K` of $`Y_K` tends to one by the reverse triangle inequality in $`L^2`.

Take integer $`K` sufficiently large that $`\sigma_K>0`. The inputs $`Y_K/\sigma_K` are bounded and standardized. Every constant in the moment proof may now depend on $`K` because we will take the dimension limit first.

## Passing through bounded matrices

Write $`H_K` for the matrix with entries $`Y_K/\sqrt n` above the diagonal and zero diagonal. For bounded continuous $`f`, applying Chapter 4 to $`H_K/\sigma_K` gives the limiting integral $`\int f(\sigma_K x)\rho(x)\,dx` for $`\mu_{H_K}f`, almost surely for fixed $`K`. Bounded convergence gives convergence in mean absolute error as well.

For the original $`H`, the coupling gives

$$`\mathbb E\|H-H_K\|_F^2/n\le\tau_K^2.`

Thus for bounded $`L`-Lipschitz $`f` the upper limit of the mean absolute error from its semicircle integral is at most

$$`L(\tau_K+|\sigma_K-1|).`

Here $`\int |x|\rho(x)\,dx\le1` by Cauchy–Schwarz. Letting $`K` increase proves convergence in probability for each such test. The cutoff and step approximations also work in probability because only finitely many cutoffs are needed at any fixed tolerance.

## Recovering an almost sure limit

Suppose the matrices are formed from the upper left corners of a single infinite array of independent copies of $`X`. List the strict upper triangle by increasing column and, within each column, increasing row. The first $`\binom n2` terms then cover exactly the relevant inputs.

For fixed $`K`, apply the strong law of large numbers to the independent integrable squared differences $`(X-Y_K)^2` in this order. Almost surely,

$$`\frac{\|H-H_K\|_F^2}{n}\longrightarrow\mathbb E(X-Y_K)^2,`

since the factor $`2\binom n2/n^2` tends to one. Intersect these events and the bounded-input semicircle events over large integer $`K`.

On the resulting probability-one event, the Lipschitz comparison now holds pathwise in the upper limit with the same bound as before. Taking $`K` to infinity proves almost sure weak convergence under this coupling.

## Exercise on a nonzero mean

**Problem.** Replace $`X` by $`X+b` above the diagonal for fixed $`b>0` and keep zero diagonal. Determine the weak limit under the corner coupling. Estimate the largest eigenvalue from below.

**Solution.** Writing $`\mathbf1` for the column of ones, the change is

$$`\frac b{\sqrt n}(\mathbf1\mathbf1^\top-I).`

The scalar shift tends to zero, and the other summand has rank one. The rank inequality and continuity of the limiting distribution function preserve the semicircle limit.

Test the quadratic form on $`\mathbf1/\sqrt n`. Its value divided by $`\sqrt n` equals $`2n^{-2}\sum_{i<j}(X_{ij}+b)`, tending almost surely to $`b` by the strong law in column order. The Rayleigh principle gives $`\liminf\lambda_{\max}/\sqrt n\ge b`. Removing a mean can leave the bulk unchanged while removing a macroscopic outlier.

## Why truncation does not control powers

Choose a symmetric continuous input with density proportional to $`(1+|x|)^{-4}` and rescale to variance one. The second moment is finite by comparison with $`x^{-2}` at infinity, whereas the fourth moment diverges. The preceding weak convergence result applies unchanged.

For $`n\ge2`, symmetry of the matrix implies

$$`\operatorname{tr}H^4=\sum_{i,j}((H^2)_{ij})^2\ge H_{12}^4.`

Indeed the diagonal entry $`(H^2)_{11}` already dominates $`H_{12}^2`. Hence the expected fourth spectral moment is infinite in every such dimension.

No contradiction arises. Weak convergence tests bounded continuous functions, while $`x^4` gives arbitrarily large weight to rare events. The comparison argument bypassed fourth powers precisely by measuring changes of Lipschitz functions with the second moment of the entrywise discrepancy.

## Lean · From overlap to squared distance

Write $`s` for the overlap trace of the matrices. The rearrangement argument supplies the upper bound on $`s` in terms of the eigenvalues $`a,b`. The following finite implication turns precisely that bound into the estimate for squared displacements. Its hypotheses leave the ordering argument visible as an external input.
-/

theorem wMatch {ι : Type} [Fintype ι]
    (a b : ι → ℝ) (s : ℝ)
    (h : s ≤ ∑ i, a i * b i) :
    ∑ i, (a i - b i)^2 ≤
      (∑ i, (a i)^2) + (∑ i, (b i)^2) - 2*s := by
  have he (i : ι) :
      (a i - b i)^2 =
        (a i)^2 + (b i)^2 - 2*(a i*b i) := by
    ring
  simp only [he, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-!
# 6. Fluctuations carried by cycles

## Where the signs remain

Return to a zero diagonal Wigner matrix with independent fair signs $`s_{ij}` above the diagonal and $`H_{ij}=s_{ij}/\sqrt n`. The first two traces are deterministic. At length three, a closed walk avoiding loops must have three distinct vertices. Each unordered triangle appears six times, giving

$$`\operatorname{tr}H^3=6n^{-3/2}\sum_T S_T,`

where $`S_T` is the product of its three edge signs. Each term has mean zero. Two distinct triangles leave an edge appearing only once in their product, hence have covariance zero. The variance is exactly $`36\binom n3/n^3`, tending to six.

The products are far from jointly independent. On four vertices, multiplying the signs of all four triangular faces gives one because every edge appears twice. A central limit theorem must contend with such dependencies.

## A family of cycle statistics

For $`\ell\ge3` let $`\mathcal C_\ell` consist of unoriented simple cycles of length $`\ell` on our $`n` labels. A simple cycle visits distinct vertices before closing. It has $`\ell` choices of starting vertex and two orientations. Define

$$`Z_\ell=n^{-\ell/2}\sum_{C\in\mathcal C_\ell}S_C,`

where $`S_C` multiplies the signs along its edges. A cycle is determined by its edge set. Distinct cycles, even of different lengths, are orthogonal in mean square by the singleton argument. Thus

$$`\mathbb E Z_\ell^2=\frac{(n)_\ell}{2\ell n^\ell}.`

We will prove that any fixed finite collection of distinct lengths yields asymptotically independent Gaussian variables, with limiting variances $`1/(2\ell)`. The mechanism is a pairing of entire cycles rather than a pairing of individual steps within each trace.

## Products of cycles

Consider a list of lengths $`\ell_1,\ldots,\ell_m` that may repeat. Expand the expectation of the product of their $`Z` statistics. A summand selects a cycle in each of the $`m` positions and carries factor $`n^{-L/2}`, where $`L=\sum_j\ell_j`.

For fair signs every odd power has zero mean and every even power equals one. Consequently a tuple contributes exactly when each edge occurs an even number of times. Then its union has at most $`L/2` distinct edges.

Every vertex belongs to a simple cycle, so each has degree at least two in the graph of distinct edges. The sum of the degrees equals twice the edge count, giving

$$`v\le e\le L/2.`

Since the length list is fixed, only finitely many patterns of vertex identifications can occur, independently of $`n`.

## Equality forces a companion

An identification pattern with $`v<L/2` contributes $`O(n^{v-L/2})` and vanishes in the limit. Equality requires every edge to occur twice and every vertex to have degree exactly two.

A connected finite simple graph in which each degree is two is a cycle. Starting from a vertex and following the unused forward edge eventually closes the path, and no remaining vertex can attach to this cycle without raising a degree. Therefore each component is a cycle.

A chosen simple cycle lying in that component must equal the entire component. Since the component's edges occur twice, exactly two positions have chosen it. These positions have equal lengths. Distinct pairs use disjoint vertices.

The four dependent triangles on four vertices mentioned earlier have $`L=12` and $`v=4`. Their total order is $`n^{-2}`, too small to affect the limit.

## Counting the dominant tuples

Let $`q_\ell` be the number of occurrences of length $`\ell` in the list. If any $`q_\ell` is odd, no leading tuple exists. Otherwise there are $`(q_\ell-1)!!` pairings for that length, obtained by choosing a partner for the first position and continuing. Use $`(-1)!!=1`.

Fix the pairings and process the pairs in order of their first positions. Choosing vertex-disjoint cycles gives a falling factorial $`(n)_{L/2}` divided by $`2\ell` for each pair, to remove starting points and orientations. No extra permutation factor is needed because positions distinguish the pairs.

Dividing by $`n^{L/2}` and taking the limit gives the mixed moment

$$`\prod_{\ell:q_\ell>0}\frac{(q_\ell-1)!!}{(2\ell)^{q_\ell/2}}.`

This formula applies when all counts are even. Each surviving tuple determines its pairing uniquely.

## Recognizing a Gaussian vector

A centered Gaussian of variance $`v>0` has odd moments zero by symmetry. Integration by parts against its density gives $`\mathbb E G^{2j}=(2j-1)v\mathbb E G^{2j-2}`. Thus the preceding values agree with the mixed moments of independent centered Gaussians of the claimed variances.

To justify convergence in distribution take any fixed real linear combination $`Y_n=\sum_\ell t_\ell Z_\ell` over the finite collection. Expanding powers shows that its moments converge to those of a centered Gaussian $`G` with variance

$$`v=\sum_\ell t_\ell^2/(2\ell).`

This follows since the corresponding linear combination of independent Gaussian variables is Gaussian, as one sees by multiplying their characteristic functions.

The support is no longer compact, so the tail argument using $`C_r\le4^r` cannot be transferred directly. We can instead exploit the factorial decay in a Taylor remainder.

## A characteristic function argument

Expand $`e^{iy}` through degree $`2r-1` for real $`y`. The integral remainder is bounded in absolute value by $`|y|^{2r}/(2r)!` because each derivative has modulus one. The polynomial expectations converge for $`Y_n` and $`G`. The two remainder bounds therefore give

$$`\limsup_n|\mathbb E e^{iY_n}-\mathbb E e^{iG}|`

$$`\le\frac{2(2r-1)!!v^r}{(2r)!}=\frac{2(v/2)^r}{r!}.`

Let $`r` tend to infinity. This proves convergence of the joint characteristic function at each vector $`t` to that of the independent Gaussian vector. Lévy's continuity theorem gives joint convergence in distribution.

This finishes the cycle limit proof. At no stage did we need to replace the signs by Gaussians. Gaussian moments arose from the equality cases in the graph count.

## The fourth trace splits exactly

For a length-four closed walk without loops there are three possibilities. With two vertices it traverses an edge four times. With three vertices it follows one of the two tree shapes of Chapter 2. With four vertices it runs around a simple cycle. In the first two cases the product of signs is one. Hence

$$`\operatorname{tr}H^4=\frac{(n)_2+2(n)_3}{n^2}+8 Z_4.`

The factor eight is the number of rooted orientations of a four-cycle. Therefore the centered fourth trace converges to a Gaussian of variance $`8^2/8=8`. Jointly, the third trace has limiting variance six and the two limits are independent.

The deterministic part is $`2n-5+3/n`. Centering by the limiting spectral moment times $`n` instead of the exact expectation would leave a shift of minus five.

## Exercise on a fifth trace

**Problem.** Express $`\operatorname{tr}H^5` in terms of $`Z_3` and $`Z_5` for the sign ensemble. Find its limiting covariance with $`\operatorname{tr}H^3`.

**Solution.** The edges used oddly form an even-degree simple graph with an odd number of edges at most five, hence a triangle or five-cycle. The latter contributes $`10Z_5`. For a fixed triangle, two additional traversals use one edge twice.

If that edge goes to an outside vertex, choose its attachment in three ways and its other endpoint in $`n-3` ways. The detour is forced, with ten rooted orientations. If it lies inside the triangle, choose it in three ways. The other two edges form a forced passage through the opposite vertex, again giving ten rooted orientations.

Thus the trace is $`10Z_5+30(1-2/n)Z_3`. Disjoint cycle lengths are orthogonal, giving limiting covariance $`30\cdot6/6=30`.

## Separating correlated powers

Combining the fifth trace identity with $`\operatorname{tr}H^3=6Z_3` gives

$$`\operatorname{tr}(H^5-5H^3)=10Z_5-\frac{60}{n}Z_3.`

The second term tends to zero in mean square. Thus this trace and the third trace have independent Gaussian limits. Subtracting the lower power has removed the repeated excursions decorating a shorter cycle.

The coefficient five also occurs in the identity $`2\cos(5\theta)=x^5-5x^3+5x` for $`x=2\cos\theta`. The final linear term disappears on taking our trace. This hints at the role of Chebyshev polynomials in fluctuation theory.

The combinatorial central limit theorem of Anderson and Zeitouni treats a much broader class of band matrices and linear statistics. For general inputs, even a tree traversal can fluctuate because squared edge weights need not be constant.

## Lean · Six orientations of one triangle

The cube of a weighted triangle counts every rooted orientation. Expanding all three indices gives an exact trace identity for arbitrary real edge weights. In the random sign model its square becomes a constant after normalization. The factor six is the same one used to convert simple cycle counts into the third trace.
-/

def wTriangle (a b c : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a, b; a, 0, c; b, c, 0]

theorem wThird (a b c : ℝ) :
    trace (wTriangle a b c ^ 3) =
      6*a*b*c := by
  simp [pow_succ, trace,
    Fin.sum_univ_succ, wTriangle]
  ring

/-!
## Figure 3 · The first fluctuating cycle

Hold two triangle signs positive. The teal path shows $`x^3-3x-2` and the orange path shows $`x^3-3x+2`. A double root touches the axis without crossing it.

The signed area between the curves over any interval of length one is four in magnitude. Yet their sets of roots cannot be obtained from one another by a single translation. The cycle sign redistributes multiplicity as well as moving eigenvalues.
-/

/-!
# 7. An expansion in inverse degree

## Dilution as a second parameter

Keep a zero diagonal. For $`i<j`, let $`B_{ij}` be independent Bernoulli variables of success probability $`d/n`, with $`0<d\le n`, independent of a family of mutually independent fair edge signs $`s_{ij}`. Define the symmetric matrix by

$$`H_{ij}=s_{ij}B_{ij}/\sqrt d\quad(i<j).`

The expected number of neighbors of a vertex is $`(1-1/n)d`, and $`\mathbb E H_{ij}^2=1/n` just as before. But the standardized input $`\sqrt n H_{ij}` has fourth moment $`n/d`. When $`d` is small relative to $`n`, the uniform moment bounds of Chapter 2 disappear.

The signs simplify the calculation by eliminating every odd edge multiplicity. For $`d=n` this recovers the dense sign matrix. At fixed $`d` the number of entries affecting a typical row stays of order one.

## What a repeated edge costs

A nonzero expected word of length $`2r` must use each edge evenly. A single edge traversed $`2a` times contributes

$$`\mathbb E H_{ij}^{2a}=n^{-1}d^{1-a}.`

For a canonical loopless shape with $`v` vertices and $`e` edges the exact contribution to $`\mathbb E M_{2r}` is therefore

$$`\frac{(n)_v}{n^{e+1}}d^{e-r}.`

The factor $`n^{-1}` within the denominator comes from the normalized trace. Connectivity gives $`v\le e+1`. The remaining power of $`d` counts repeated pairs of traversals beyond the first pair on each edge.

For $`d\ge1` all cyclic shapes together contribute $`O_r(n^{-1})`, uniformly in $`d`. Tree shapes with fewer than $`r` edges can now be more important than that finite-size error.

## Keeping all tree terms

Let $`T_{r,e}` count canonical closed words of length $`2r` on trees with $`e` edges, all of them visited. Multiplicities are automatically even by the cut argument. In particular $`T_{r,r}=C_r` and $`T_{r,1}=1` for $`r\ge1`. For fixed $`d>0` the limiting expected moment is

$$`P_r(d)=\sum_{e=1}^r T_{r,e}d^{e-r}.`

Set $`P_0(d)=1`. For $`1\le d\le n` the finite expectation differs from this polynomial in $`1/d` by $`O_r(n^{-1})`. Indeed each tree labeling ratio $`(n)_{e+1}/n^{e+1}` differs from one by $`O_r(n^{-1})`, and cyclic shapes have already been bounded.

The first terms are $`P_1=1` and $`P_2=2+1/d`. The extra fourth moment has a positive sign. Diluting a row broadens its squared length distribution.

## The first exceptional edge

The coefficient $`D_r=T_{r,r-1}` for $`r\ge2` counts a tree walk with one edge traversed four times. All other edges are traversed twice. Set $`D_0=D_1=0` and form the series $`D(t)=\sum_r D_r t^r`, where $`t` marks a pair of steps.

Start at the root. If the exceptional edge is strictly below a child, the root makes a single excursion to that child's subtree, across an ordinary edge. Before and after this excursion it makes arbitrary sequences of ordinary excursions. Each such sequence has series $`C(t)` by the Dyck path decomposition.

Hence the contribution in this case is

$$`t C(t)^2 D(t).`

The unique exceptional excursion marks the split. There is no factor for choosing a child because its location is specified by the preceding sequence.

## Two visits to one child

If the exceptional edge is incident to the root, the walk visits the same child twice. There are three stretches of ordinary excursions at the root, before, between and after these visits. At the exceptional child there are two stretches, one during each visit. Each stretch has generating series $`C`.

The five stretches use disjoint new vertices except for their specified bases. An ordinary child cannot be revisited in a later stretch since its edge is already exhausted. Conversely the five ordered stretches recover one canonical word by assigning fresh labels in order of discovery. The exceptional edge itself costs $`t^2`.

Combining both cases gives

$$`D=t C^2D+t^2 C^5,`

$$`D=\frac{t^2 C^4}{\sqrt{1-4t}}.`

For the last equality use $`1-tC^2=2-C=C\sqrt{1-4t}`, which follows from the Catalan equation.

## A coefficient extraction

For integers $`a,m\ge0`, the useful identity is

$$`[t^m]\frac{C^a}{\sqrt{1-4t}}=\binom{2m+a}{m}.`

Here brackets extract a Taylor coefficient. To prove it, integrate the series function divided by $`t^{m+1}` around a small positive circle and divide by $`2\pi i`. Make the analytic substitution $`u=C(t)-1`. It is invertible near zero since $`C'(0)=1`. Now

$$`t=\frac u{(1+u)^2},\qquad dt=\frac{1-u}{(1+u)^3}du.`

The square root becomes $`(1-u)/(1+u)`. Cancellation leaves the residue of $`(1+u)^{2m+a}/u^{m+1}`, proving the identity by the binomial theorem.

Taking $`a=4` and $`m=r-2` yields $`D_r=\binom{2r}{r-2}`. We have counted a fourfold crossing without enumerating individual tree topologies.

## Exercise on the sixth moment

**Problem.** Compute the limiting sixth moment at fixed $`d` and verify its first correction by counting walks on a two-edge tree.

**Solution.** The three-edge case gives $`C_3=5`. The one-edge case contributes $`d^{-2}`. On two edges the walk traverses one edge four times. If the starting vertex is the central vertex, the three departures choose the repeated leaf twice and the other leaf once. The position of the single visit has three choices.

If the walk starts at a leaf, the initial and final steps connect it to the center. The two intermediate excursions from the center visit leaves. Of the four possible ordered choices, only visiting the starting leaf both times is forbidden. This gives three more shapes.

Thus

$$`P_3(d)=5+6/d+1/d^2,`

in agreement with $`D_3=\binom61`. The distinction between a root at the center and a root at a leaf is essential.

## A signed density for the correction

Define a signed measure $`\gamma` as the image of $`\cos(4\theta)\,d\theta/\pi` on $`[0,\pi]` under $`x=2\cos\theta`. Its mass is zero, and reflection makes every odd moment vanish. For $`r\ge0`,

$$`\int x^{2r}\,d\gamma=D_r.`

Indeed expand $`(e^{i\theta}+e^{-i\theta})^{2r}` and pair opposite frequencies. Orthogonality of cosines leaves only frequency four, whose coefficient is $`2\binom{2r}{r-2}` when $`r\ge2`. The integral of $`\cos^2(4\theta)` under uniform angle is $`1/2`.

Consequently for every fixed polynomial $`p`, uniformly when $`1\le d\le n`,

$$`\begin{aligned}\mathbb E\mu_H p={}&\int p\rho+\frac1d\int p\,d\gamma\\&+O_p(d^{-2}+n^{-1}).\end{aligned}`

Here the subscript on the error denotes dependence on the polynomial. The estimate follows term by term from the finite sum over trees.

## How far can one extrapolate?

Divide the first correction by the Catalan term. The binomial formula simplifies to

$$`\frac{D_r}{dC_r}=\frac{r(r-1)}{d(r+2)}.`

This ratio grows roughly like $`r/d` at large $`r`. Thus even the first two tree coefficients warn against using a fixed-order expansion to estimate traces of order comparable to $`d`. The omitted coefficients have no uniform bound here, and the number of cyclic patterns also increases with $`r`.

Likewise, a signed measure matching the correction on all fixed polynomials does not automatically give a uniform expansion of distribution functions. Approximating an interval to increasing accuracy would require control of the constants for a succession of different polynomials.

These are separate limitations. One concerns the length of a walk, the other the regularity and resolution of a spectral test.

## Comparing unsigned graphs

For the ordinary adjacency matrix $`A` of an Erdős–Rényi graph with edge probability $`d/n`, consider $`A/\sqrt d` without centering and with zero diagonal. An edge used $`a\ge1` times contributes $`n^{-1}d^{1-a/2}` regardless of parity. For fixed $`d`, a connected cyclic shape still loses a factor $`1/n`.

Every closed walk on a tree has even edge multiplicities. Thus at fixed $`d` the limiting expected moments of the unsigned model agree with those of our signed model, including the vanishing odd moments. This explains the connection with the expansion of Enriquez and Ménard for diluted graphs.

The order of limits matters. In an unsigned cyclic word, $`e` can exceed half its length. The factor $`d^{e-k/2}` can then grow, invalidating a uniform cyclic error estimate when the average degree increases.

## Lean · Eliminating the exceptional edge

Suppose $`c` and $`D` satisfy the two first-return recurrences, and let $`s` encode the root by $`cs=2-c`. Multiplying through by the denominator gives a polynomial identity. Its derivation requires $`c` to be nonzero, which follows from its defining equation even without imposing positivity or a branch condition.
-/

theorem wDefect (t c D s : ℝ)
    (hc : c = 1 + t*c^2)
    (hd : D = t*c^2*D + t^2*c^5)
    (hs : c*s = 2-c) :
    D*s = t^2*c^4 := by
  have hn : c ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num at hc
  apply mul_left_cancel₀ hn
  calc
    _ = D * (c*s) := by ring
    _ = t^2*c^5 := by
      rw [hs]
      linarith [congrArg (· * D) hc]
    _ = c * (t^2*c^4) := by ring

/-!
# 8. Sparse limits and spectral extremes

## The fixed degree law

**Theorem.** For fixed $`d>0` the signed matrices of Chapter 7 and the unsigned adjacency matrices divided by $`\sqrt d` have the same almost sure weak limit $`\nu_d`. Its odd moments vanish and its even moments are $`P_r(d)`. Moreover, for the signed matrices with $`d=d_n\to\infty` and $`d_n\le n`, the almost sure weak limit is the semicircle.

All statements concern arrays on a common probability space. The edge variables within each matrix have the independence prescribed earlier. Fixed $`d` only requires considering dimensions with $`n\ge d`.

The mean moment computation is already available. Two difficulties remain. In sparse matrices even the second moment can have variance of order $`1/n`. Also the fixed degree limiting moments grow too quickly for the compact support proof of Chapter 4.

## A fourth moment for concentration

For a loopless closed word $`w` of length $`k`, let $`Y_w` be its product of actual matrix entries, including normalization. Expand the fourth power of the centered spectral moment,

$$`\mathbb E(M_k-\mathbb E M_k)^4`

$$`=n^{-4}\sum_{w_1,\ldots,w_4}\mathbb E\prod_j(Y_{w_j}-\mathbb E Y_{w_j}).`

If one word shares no edge with any other, its centered factor is independent of the others and has mean zero. Therefore every connected component of the union graph of a contributing tuple contains at least two words. With four words there are at most two such components.

For $`v` vertices and $`e` distinct edges this implies $`v\le e+2` by taking one spanning tree per component. We deliberately count components in the graph of visited vertices, allowing two words to be connected even if they share only a vertex.

## Bounding a centered product

Expanding the four centered factors gives sixteen terms, each a product of expectations over groups of words. If the group edge counts sum to $`q`, repeated edges in different groups count separately, so $`q\ge e`. The Bernoulli edge formula bounds the absolute term by

$$`n^{-q}d^{q-2k}.`

For fixed $`d` this is $`O_{d,k}(n^{-e})`. In the signed ensemble every nonzero group expectation uses each edge at least twice, so $`q\le2k`. The same bound is then uniform for $`d\ge1`.

A fixed identification pattern has at most $`n^v` labelings. Including the prefactor, its contribution is of order at most $`n^{v-e-4}\le n^{-2}`. Summing finitely many patterns gives a summable fourth moment bound. Markov's inequality and Borel–Cantelli yield simultaneous almost sure convergence of all centered moments to zero.

## Extracting a limiting measure

For growing $`d` in the signed model, the expected moments approach the Catalan limits, so Chapter 4 finishes that case. At fixed $`d`, fix a sample with all moments converging. The second moments are bounded, hence the empirical measures are tight.

Use the following elementary compactness argument. From any subsequence, repeatedly extract subsequences on which the distribution functions converge at successive rational points. Take the diagonal subsequence and call the rational limits $`g(q)`. They are nondecreasing. Define

$$`F(x)=\inf_{q\in\mathbb Q,\ q>x}g(q).`

This right-continuous nondecreasing function has limits zero and one at the two infinities by uniform tightness. Right continuity follows by bounding nearby values above by $`g(q)` for each fixed $`q>x`. Hence $`F` is a probability distribution function.

## Passing moments to the limit

At each continuity point $`x` of $`F`, squeeze the chosen distribution functions between rational arguments on either side. The upper bound tends down to $`F(x)` by definition. For the lower bound, $`g(q)\ge F(y)` whenever $`y<q<x`, and $`F(y)` approaches $`F(x)` from the left. This proves weak convergence along the extraction by the distribution function criterion.

For any $`j\ge1`, the empirical $`2j`th moments have finite supremum $`B`. The limiting measure also has $`2j`th moment at most $`B`, by testing the bounded continuous functions $`\min(|x|^{2j},L)` and letting $`L` increase. For either measure the absolute $`j`th moment beyond radius $`R` is at most $`B/R^j`.

Truncating $`x^j` with a continuous cutoff and then sending $`R` to infinity therefore passes every moment to the limit.

## Uniqueness without compact support

Put $`A=\max(1,d^{-1/2})`. Counting all canonical words by $`(2r)^{2r}` gives $`P_r(d)\le(2r A)^{2r}`. For any candidate limit $`\nu`, the even Taylor series and monotone convergence yield

$$`\int\cosh(tx)\,d\nu<\infty\quad(|t|<1/(e A)),`

where $`e` denotes Euler's number. Indeed $`(2r)!\ge(2r/e)^{2r}` by integrating $`\log x` to bound the logarithm of the factorial.

Since $`e^{|tx|}\le2\cosh(tx)`, the characteristic function extends analytically to the horizontal strip $`|\operatorname{Im}z|<1/(e A)` by dominated differentiation on smaller strips. Its Taylor coefficients at zero are prescribed by the moments. The identity theorem and uniqueness of characteristic functions force all subsequential limits to agree.

Every subsequence thus admits a further subsequence converging to the same measure, which proves convergence of the full sequence and completes the theorem.

## An atom from empty rows

At fixed $`d`, a specified vertex has no neighbors with probability $`(1-d/n)^{n-1}`, tending to $`e^{-d}`. Each isolated vertex supplies an independent zero eigenvector. Thus the expected empirical mass at zero has lower limit at least $`e^{-d}`.

To carry this bound to $`\nu_d`, use a continuous triangular tent of height one centered at zero and supported on $`[-h,h]`. Its empirical integral dominates the mass there at the single point zero. Almost sure weak convergence and bounded convergence pass its expectation to the limiting integral. Sending $`h` down to zero gives

$$`\nu_d(\{0\})\ge e^{-d}.`

There are other sources of nullity. Two leaves sharing a neighbor have proportional columns even when their edge signs differ. Their appropriate linear combination gives another zero eigenvector. Counting isolated vertices alone need not exhaust the atom.

## Exercise on star components

**Problem.** Prove that $`\nu_d` has unbounded support by counting isolated stars with $`k\ge2` leaves.

**Solution.** A center and a set of $`k` leaves can be chosen in $`n\binom{n-1}{k}` ways. Require the $`k` star edges, forbid all edges between leaves, and forbid all edges from these $`k+1` vertices to the exterior. The expected component count divided by $`n` tends to

$$`\frac{d^k}{k!}e^{-d(k+1)},`

since the number of forbidden edges is $`\binom k2+(k+1)(n-k-1)`. The center is unique for $`k\ge2`.

On each component remove signs by diagonal conjugation. The center vector and the unit constant vector on the leaves are exchanged with multiplier $`\sqrt{k/d}`. Both eigenvalues $`\pm\sqrt{k/d}` acquire at least the displayed limiting mass by the tent argument. Letting $`k` grow proves the claim.

## A random scale at the edge

In the signed ensemble let $`B` count the surviving unordered edges. Then $`M_2=2B/(nd)` and $`B` is binomial. In particular

$$`\operatorname{Var} M_2=\frac{2(n-1)}{n^2d}(1-d/n).`

For $`1\ll d\ll n` its standard deviation is asymptotic to $`\sqrt{2/(nd)}`. Comparing this with the edge width $`n^{-2/3}` from Chapter 3 gives equal orders when $`d` has order $`n^{1/3}`.

A uniform rescaling of all entries by $`1+\delta` would multiply the second moment by $`(1+\delta)^2` and the eigenvalues by $`1+\delta`. That observation motivates looking for a random displacement of the edge correlated with the second trace. The comparison of scales alone cannot establish that the largest eigenvalue responds as if all entries had been rescaled uniformly.

## What a local theorem adds

For the sparse ensembles covered by Huang and Yau's edge universality theorem, in a regime of polynomially growing average degree, an explicit random centering allows Tracy–Widom edge fluctuations. Their analysis controls eigenvalue locations relative to a random reference measure. The second trace calculation illustrates one reason a deterministic reference can miss a significant fluctuation. It does not identify their full centering.

To see what a finer observable must do, put $`z=E+i\eta` and $`m(z)=n^{-1}\operatorname{tr}(H-zI)^{-1}`. Then

$$`\operatorname{Im}m(z)=\frac1n\sum_j\frac{\eta}{(\lambda_j-E)^2+\eta^2}.`

An eigenvalue within distance $`\eta` contributes at least $`1/(2n\eta)`. Unlike a fixed moment this test can be tuned to a shrinking window. The cost is that its height grows as the window narrows, making uniform error estimates the central issue.

## Lean · The variance of a rescaled count

For $`n` vertices and degree parameter $`d`, let $`v` be the variance of the number of retained edges given by the binomial formula. Scaling that count by $`2/(nd)` multiplies its variance by the square of the scale. The equality includes the deterministic endpoint $`d=n`, where both sides vanish.
-/

theorem wEdgeVariance (n d v : ℝ)
    (hn : 0 < n)
    (hd : 0 < d)
    (hv : v = n*(n-1)/2 *
      (d/n) * (1-d/n)) :
    (2/(n*d))^2 * v =
      2*(n-1)/(n^2*d) *
      (1-d/n) := by
  rw [hv]
  field_simp

/-!
## Figure 4 · Zero modes and inverse degree

The lower bound $`e^{-d}` on the mass at zero is shown in teal. Orange gives $`d e^{-2d}`, a lower bound for the mass at each one of the two eigenvalues from isolated single edges.

The second bound peaks at $`d=1/2`. Differentiating gives $`(1-2d)e^{-2d}`. Counting the two endpoints as two separate components would double this contribution. An edge supplies two eigenvectors altogether, one for each sign of its eigenvalue.
-/

/-!
# 9. When the dimension costs samples

## A noise cloud with a preferred axis

Observe $`n` independent vectors in $`\mathbb R^p` with mean zero and covariance $`I_p`. Arrange them as the columns of $`X`. For a unit direction $`v` chosen before sampling, the empirical mean square of the projections estimates one.

$$`S=XX^\top/n,\qquad v^\top S v=\|X^\top v\|^2/n.`

The first principal component chooses its direction after seeing the data. Its score is the maximum of this random function on the sphere. Even unbiasedness in every fixed direction leaves room for a large systematic error in the maximum.

We will take $`p/n=c_n\to c\in(0,\infty)`. First we ask how much of the spectrum of $`S` moves. Later we ask whether a genuine preferred direction can be recovered from the moving cloud.

## Two ways of keeping the data

A laboratory with a thousand sensors and twenty trials may prefer to store a twenty by twenty array of inner products. Put $`T=X^\top X/n`. If $`Su=\lambda u` and $`\lambda>0`, then

$$`w=X^\top u/\sqrt{n\lambda}`

has the same length as $`u` and satisfies $`Tw=\lambda w`. The reverse map multiplies by $`X/\sqrt{n\lambda}`. Each composite is the identity on its eigenspace. Thus positive eigenvalues agree, multiplicities included.

Let $`\mu_S,\mu_T` give equal mass to each eigenvalue in their respective spaces. Accounting for the remaining dimensions gives

$$`\mu_T=c_n\mu_S+(1-c_n)\delta_0.`

The coefficient of $`\delta_0` can be negative. In that case the first term already carries enough mass at zero to pay the debt.

## The cost of fitting the mean

Subtracting the sample mean from every observation replaces $`X` by $`XP`, where $`P=I-ee^\top` and $`e` is the unit constant vector. Since $`P` is an orthogonal projection,

$$`XPX^\top/n=S-\bar x\bar x^\top.`

This operation removes at most one rank. The maximum change of the empirical distribution function is at most $`1/p` by interlacing. Yet the perturbation has expected operator norm $`\mathbb E\|\bar x\|^2=p/n`. A small effect on the histogram can coexist with a large change along a data-dependent direction.

For independent standard normal entries, rotate the observation coordinates to put $`e` last. Gaussian rotational invariance leaves $`n-1` independent standard columns and one zero column. This explains the divisor $`n-1` in that model.

## The first trace

Assume now that entries are iid real, centered, variance one, and have fourth moment $`\beta<\infty`. The trace per coordinate is the mean of $`pn` squared observations. Consequently

$$`\operatorname{Var}\!\left(\frac{\operatorname{tr} S}p\right) =\frac{\beta-1}{pn}.`

Chebyshev and summability over $`n` give almost sure convergence to one. No independence across dimensions is needed. Indeed the probability of any excursion after index $`N` is bounded by a tail sum tending to zero.

For sign observations this statistic never fluctuates. Replacing signs by Gaussians changes the variance to $`2/(pn)` while preserving the limit. The next trace will separate the effect of dimension from this effect of the entry law.

## A second trace by columns

Write $`x_a` for column $`a`. Multiplication of two rank-one matrices followed by trace gives

$$`\operatorname{tr} S^2=n^{-2}\sum_{a,b}(x_a^\top x_b)^2.`

For $`a\ne b`, condition on $`x_a`. The inner expectation is $`\|x_a\|^2`, of mean $`p`. On the diagonal one obtains $`\mathbb E\|x_a\|^4=p\beta+p(p-1)` by separating equal and unequal coordinates.

Counting $`n(n-1)` ordered pairs of distinct columns yields

$$`p^{-1}\mathbb E\operatorname{tr} S^2=1+c_n+(\beta-2)/n.`

Averages of off-diagonal overlaps contribute almost one. The $`n` diagonal terms, rare among the $`n^2` summands, leave a second contribution of order one. A law of large numbers applied only to typical pairs would miss it.

## Estimation in two norms

Since $`\mathbb E S=I`, the preceding calculation gives

$$`p^{-1}\mathbb E\|S-I\|_F^2=c_n+(\beta-2)/n.`

Thus the risk per coordinate under squared Frobenius loss stays positive. The operator norm squared dominates the average squared eigenvalue error, so its expectation has at least the same lower bound. A lower bound on an expectation alone need not imply a typical error. Rare catastrophic samples could carry the loss.

There is a direct deterministic bound when $`p>n`. At least $`p-n` unit eigenvectors have empirical variance zero. Hence the operator error is at least one on every sample. Our limiting measure will give a typical lower bound even when the matrix has full rank.

## A projection can be perfect

Let entries be independent fair signs. For any fixed unit $`v`, expand the fourth moment of $`v^\top x`. Only four equal indices or two pairs survive. Each pair of different coordinates can occupy six orders. Therefore

$$`\mathbb E(v^\top x)^4=3-2\sum_i v_i^4.`

The variance of $`v^\top S v` is $`2(1-\sum_i v_i^4)/n`. Coordinate directions return exactly one. A flat unit vector has variance nearly $`2/n`. Both errors vanish as $`n` grows.

The coordinate directions span the space, yet controlling only their quadratic forms misses all empirical correlations. Polarization recovers those correlations from more directions. It does not turn an entrywise error bound into a dimension-free operator bound.

## Isotropy without a cloud

Choose a uniform coordinate $`J` and an independent fair sign. Take $`x=\pm\sqrt p\,e_J`. Its covariance is the identity and its norm is constant. With independent observations, $`S` is diagonal with entries $`c_n N_j`, where $`N_j` counts hits on coordinate $`j`.

A specified coordinate is missed with probability $`(1-1/p)^n\to e^{-1/c}`. Two specified coordinates are both missed with probability $`(1-2/p)^n`, approaching the square of this limit. Expanding the variance of the missed fraction shows it tends to zero.

Even at $`c=1/2` a positive fraction of coordinates are lost. Dependence within each column matters. The next chapter identifies a test that this distribution fails.

## Shrinking a noisy matrix

**Exercise.** Use the estimator $`S_t=tS+(1-t)I` when the true covariance is a fixed matrix $`\Sigma`. Suppose the sample covariance is unbiased with finite squared risk $`R`. Find the best constant $`t` for Frobenius loss.

**Solution.** Put $`D=\|\Sigma-I\|_F^2`. In the square of $`t(S-\Sigma)+(1-t)(I-\Sigma)` the cross term has expectation zero. For $`R+D>0`, complete the square to get

$$`t^2R+(1-t)^2D=(R+D)(t-t_*)^2+\frac{RD}{R+D},`

where $`t_*=D/(R+D)`. This lies in $`[0,1]`. When both terms vanish every choice is exact. The optimum needs population information. Replacing it by a sample estimate makes the cross term random again and requires a fresh risk analysis.

## What a histogram can certify

Suppose the empirical measures converge weakly in probability to a deterministic law with positive mass in $`(1+\epsilon,\infty)`. Choose a nonnegative continuous function supported inside that interval, bounded by one and with positive limiting integral. Such a function can be built by taking a tent on a compact subinterval carrying mass in its interior.

With probability tending to one, the empirical integral exceeds half its limit. At least that fraction of eigenvalues have error exceeding $`\epsilon`. In particular the operator norm error exceeds $`\epsilon`.

This argument only needs one test function. Reversing it is hazardous. A single eigenvalue at distance a hundred from the cloud is invisible to bounded tests in the limit.

## Lean · The two Gram traces

For a rectangular real matrix we transfer every positive trace moment to the smaller space using Mathlib’s cyclic identity. The second theorem records the missing zeroth moment on the feature side. At power zero the trace remembers the entire dimension, even when every entry is zero.
-/

theorem sGram {p n k : ℕ} (hk : k ≠ 0)
    (X : Matrix (Fin p) (Fin n) ℝ) :
    trace ((X * Xᵀ) ^ k) =
      trace ((Xᵀ * X) ^ k) :=
  trace_mul_pow_comm_of_ne_zero X Xᵀ hk

theorem sZero {p n : ℕ}
    (X : Matrix (Fin p) (Fin n) ℝ) :
    trace ((X * Xᵀ) ^ 0) = (p : ℝ) := by
  simp

/-!
# 10. The random direction test

## What independence buys

Remove observation $`a` and build a test matrix $`B` from all other columns. Conditional on them, $`B` is fixed and the omitted observation $`x` still has its original law. For any integrable test independent of an isotropic vector,

$$`\mathbb E[x^\top Bx\mid B]=\operatorname{tr}B.`

Expand both sums and use $`\mathbb E x_i x_j=\delta_{ij}`. This calculation uses only the second moments. To use it inside a nonlinear expression, one needs an estimate for the error before averaging.

For the coordinate model of Chapter 9 take $`B` projecting onto half of the axes in even dimension. The normalized test $`x^\top Bx/p` flips between zero and one. Its conditional mean predicts neither outcome well.

## A variance identity

Take a fixed real symmetric $`B` and independent coordinates of common mean zero, variance one and fourth moment $`\beta`. Write the centered form as

$$`\sum_i B_{ii}(x_i^2-1)+2\sum_{i<j}B_{ij}x_ix_j.`

Distinct summands are uncorrelated. Two off-diagonal terms with different unordered pairs leave at least one coordinate appearing once. A mixed pair leaves a singleton even when a diagonal coordinate is shared. The diagonal terms are mutually independent.

Adding the squared coefficients times the variances gives

$$`\operatorname{Var}(x^\top Bx)=2\operatorname{tr}B^2+(\beta-3)\sum_i B_{ii}^2.`

For signs only the off-diagonal terms contribute. The Gaussian case erases the preferred coordinate system. These are useful tests for a missing factor of two.

## Orientation of a probe

Rotate a rank-one projection from $`e_1` to the flat unit vector. Its eigenvalues do not change. For sign data the variance of the unnormalized form rises from zero to $`2(1-1/p)`. For Gaussian data every orientation gives two.

The same distinction appears at macroscopic rank. If $`B` is a projection of rank $`r`, then its diagonal entries sum to $`r` and belong to $`[0,1]`. Cauchy and the pointwise square bound give

$$`r^2/p\le\sum_i B_{ii}^2\le r.`

An axis projection attains the upper end. For $`p=2r`, projecting onto the pairwise sums $`(e_{2j-1}+e_{2j})/\sqrt2` makes every diagonal entry $`1/2`, attaining the lower end.

## From variance to a replacement

For $`\|B\|\le L`, the variance just found is at most $`KpL^2`, with $`K=\max(2,\beta-1)`. Indeed $`\operatorname{tr}B^2\le pL^2` and the diagonal square sum is at most the full square sum.

Let $`B_a` be any such symmetric tests, each independent of its corresponding column. Set

$$`D_a=(x_a^\top B_a x_a-\operatorname{tr}B_a)/n.`

Conditional Cauchy gives $`\mathbb E|D_a|\le L\sqrt{Kp}/n`. Therefore the empirical mean of the absolute errors vanishes in $`L^1`. The tests can share nearly all the data. A simultaneous high probability bound on their maximum would demand a different argument. For a normalized trace, the mean error often suffices.

## Gaussian tails from one integral

For a more sensitive diagnostic take $`g` standard normal in $`\mathbb R^p`. Orthogonal diagonalization gives $`Q=g^\top Bg-\operatorname{tr}B` the law of $`\sum_j b_j(g_j^2-1)` for eigenvalues $`b_j`. The elementary Gaussian integral yields

$$`\log\mathbb E e^{tQ}=\tfrac12\sum_j[-2tb_j-\log(1-2tb_j)].`

For $`|u|<1`, the absolute value of $`\sum_{k\ge2}u^k/k` is at most $`u^2/(2(1-|u|))`. Set $`F=\|B\|_F` and $`L=\|B\|`. Summing gives an upper bound $`t^2F^2/(1-2|t|L)` whenever $`2|t|L<1`. Both norms have emerged from a single series.

## Paying for many tests

Take $`s>0` and $`F>0`. Use the exponential Markov bound with $`t=\sqrt{s}/(F+2L\sqrt{s})`. Substitution in the preceding estimate cancels the denominator and gives

$$`\mathbb P(|Q|\ge2F\sqrt s+2Ls)\le2e^{-s}.`

The lower tail uses $`-B`. If $`B=0` the error is identically zero, so use strict exceedance for a uniform statement.

Condition on the data defining each independent probe. With $`n` probes and $`s=3\log n`, the probability that any strict exceedance occurs is at most $`2/n^2`. Replacing $`F` by $`\sqrt p L` throughout would lose the advantage of a test with few active directions.

## Testing a randomly chosen probe

The condition of independence is easy to break. Normalize $`g` to $`v=g/\|g\|` and set $`B=vv^\top`. Then $`\operatorname{tr}B=1` while $`g^\top Bg=\|g\|^2`. Dividing both sides by $`p` gives limits zero and one respectively, the latter in probability by its variance.

An adaptive test can learn exactly the direction being tested. A matrix inverse built from all columns has this defect in a milder form. Deleting a column restores independence. Reinserting it will introduce a denominator involving the same quadratic form.

The denominator accounts for the positive width of the sample spectrum. Dropping it makes the calculation predict a point mass even in the Gaussian case.

## Spherical columns

Let $`u` be uniform on the unit sphere and $`x=\sqrt p\,u`. Symmetry under signs makes odd coordinate powers vanish. Write a standard Gaussian as $`g=Ru`, with $`R` independent of $`u` by polar integration. Then $`\mathbb E R^4=p(p+2)`.

Hence for distinct indices $`\mathbb E x_i^2x_j^2=p/(p+2)` and $`\mathbb E x_i^4=3p/(p+2)`. Diagonalizing $`B` now gives

$$`\operatorname{Var}(x^\top Bx)=\frac{2p}{p+2}\left(\operatorname{tr}B^2-\frac{(\operatorname{tr}B)^2}p\right).`

Only the part of $`B` orthogonal to the identity in the trace inner product contributes. Although the coordinates are dependent, the bound needed for replacement survives.

## A criterion beyond independent entries

Consider isotropic vectors for which every deterministic sequence $`0\le B_p\le I` satisfies

$$`p^{-1}(x^\top B_p x-\operatorname{tr}B_p)\to0`

in probability. For fixed tolerance the probabilities converge uniformly over the probes. Otherwise select a violating subsequence of dimensions and a nearly worst probe at each, contradicting the stated property. Independence therefore permits random probes as well.

This is the kind of concentration isolated by Yaskov in his study of the Marchenko–Pastur theorem under orthogonal projections. We will use bounded nonlinear tests of these errors. Uniform integrability of the original unbounded quadratic forms is then unnecessary. The coordinate model fails already on one fixed sequence of projections.

## Random radius

**Exercise.** Multiply independent spherical columns by independent nonnegative bounded radii $`R_a`, with $`\mathbb E R_a^2=1` and $`\mathbb E R_a^4=b`. Find the limiting expected normalized second trace. Which probe immediately detects the change?

**Solution.** Each new column is still isotropic. The off-diagonal calculation in Chapter 9 therefore contributes $`(n-1)/n`. The diagonal fourth power of the length has mean $`p^2 b`. The sum gives $`1-1/n+c_n b`, tending to $`1+cb`.

The identity probe returns $`R_a^2` after normalization. Unless $`b=1`, its variance is positive and independent of dimension for a fixed radial law. Randomizing only a scalar per column changes a macroscopic spectral statistic. This is a useful sanity check on any universality claim made from covariance alone.

## Lean · Random quadratic tests

A finite ensemble has weights $`w`. Knowing all its second moments $`C` determines the weighted mean of every quadratic test. No independence among coordinates enters this identity. With $`C` equal to the identity the right side is the trace. Two finite sums move past the expectation.
-/

theorem sTest {n m : ℕ}
    (x : Fin m → Fin n → ℝ) (w : Fin m → ℝ)
    (A C : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ∑ k, w k * (x k i * x k j)
      = C i j) :
    (∑ k, w k * ∑ i, ∑ j,
      A i j * (x k i * x k j)) =
      ∑ i, ∑ j, A i j * C i j := by
  simp only [Finset.mul_sum, ← h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_left_comm (w _)]

/-!
## Figure 5 · How a probe rotates

In two dimensions let a unit vector have coordinates $`\cos t,\sin t` and use its rank-one projection. For independent signs, the quadratic form minus one is the product of the signs times $`\sin(2t)`.

The teal variance is therefore $`\sin^2(2t)`, against the constant orange value two for Gaussian data. The horizontal coordinate is $`t/\pi`. Eigenvalues of the test stay fixed throughout. This rotation isolates exactly the coordinate dependence in Chapter 10.
-/

/-!
# 11. A law from one deleted observation

## The negative axis

Our goal is weak convergence in probability of $`\mu_S` for independent copies of isotropic columns satisfying Chapter 10’s criterion. Assume $`c_n\to c>0` finite. For $`t>0` set

$$`G=(S+tI)^{-1},\qquad h_n(t)=p^{-1}\operatorname{tr}G.`

This is the Stieltjes transform at $`z=-t` with the sign convention $`(S-zI)^{-1}`. Positive semidefiniteness gives $`0<G\le I/t`. On this ray the denominators we meet will be positive. A single monotonicity argument will select the physical root.

The negative axis also has a statistical meaning. Ridge regression penalizes the squared length of a fit and replaces the inverse sample covariance by precisely this regularized inverse.

## A rank-one inverse

Write $`u_a=x_a/\sqrt n` and $`G_a=(S-u_au_a^\top+tI)^{-1}`. Put $`q_a=u_a^\top G_a u_a\ge0`. The equation $`(S+tI)G_a u_a=(1+q_a)u_a` shows directly that

$$`Gu_a=G_a u_a/(1+q_a).`

Subtract the defining inverse equations by multiplying out $`G(G_a^{-1}+u_au_a^\top)G_a=G_a`. Substitution gives

$$`G_a-G=\frac{G_a u_a u_a^\top G_a}{1+q_a}.`

The right side is positive semidefinite. Including one observation shrinks the inverse in one direction. That direction depends on the other observations through $`G_a`, even if the added vector is a coordinate axis.

## A dimension-free trace difference

Taking the trace of the last identity and using $`G_a^2\le G_a/t` yields

$$`0\le\operatorname{tr}(G_a-G)\le\frac{q_a}{t(1+q_a)}\le\frac1t.`

The bound makes no assumption about the length of $`u_a`. A vector of enormous length can suppress the response of one direction almost completely, yet even that direction has response at most $`1/t` to start with.

It follows that replacing $`\operatorname{tr}G_a/n` by $`c_n h_n(t)` costs at most $`1/(nt)`. The normalization by $`n` comes from the observation vector, while the trace in $`h_n` is divided by $`p`. Losing their ratio would erase the aspect dependence.

## Closing the equation

The trace of $`SG=I-tG` is a sum of responses $`u_a^\top G u_a`. With $`f(q)=q/(1+q)` this gives the exact relation

$$`1-t h_n=\frac1p\sum_{a=1}^n f(q_a).`

By independence, the criterion applied to $`tG_a` gives $`q_a-\operatorname{tr}G_a/n\to0` in probability, uniformly in $`a`. The trace difference absorbs the deletion. Since $`f` is bounded by one and 1-Lipschitz on the positive ray, each expected absolute replacement error tends uniformly to zero. Indeed split the expectation at any fixed positive tolerance.

Summing and using bounded $`n/p` yields $`1-t h_n-h_n/(1+c_n h_n)\to0` in $`L^1`.

## Selecting a root quantitatively

Define $`F_{t,c}(v)=tv+v/(1+cv)-1` for $`v\ge0`. It starts at $`-1` and is positive at $`1/t`. The identity

$$`\frac{u}{1+cu}-\frac{v}{1+cv} =\frac{u-v}{(1+cu)(1+cv)}`

shows that $`F` increases at least at rate $`t`. Its unique nonnegative zero $`h(t)` satisfies $`|h_n-h|\le |F_{t,c}(h_n)|/t`. Changing $`c_n` to $`c` in the residual costs at most $`|c_n-c|/t^2`. Hence $`h_n(t)\to h(t)` in mean for every fixed positive $`t`.

Multiplying out gives $`cth^2+(t+1-c)h-1=0`. This argument proves stability without choosing a complex square root.

## A finite error estimate

For the iid fourth-moment model of Chapter 10 put $`K=\max(2,\beta-1)`. Bound the mean error in each $`q_a` by $`\sqrt{Kp}/(nt)+1/(nt)` using the conditional variance estimate and the trace difference. With $`h_{c_n}` denoting the positive root at the actual aspect ratio, we obtain

$$`\mathbb E|h_n-h_{c_n}|\le\frac{\sqrt{Kp}+1}{pt^2}.`

No term for rounding $`p` occurs here. When $`t` depends on $`p` this bound still tends to zero for $`t\gg p^{-1/4}` in the sense $`t p^{1/4}\to\infty`.

The rate records the cost of taking absolute values before summing. Cancellation between centered errors can improve it, an issue that becomes central in Part III.

## Which measures are separated?

Suppose two probability measures on $`[0,\infty)` have equal transforms at every positive rational $`t`. Continuity extends equality to all $`t>0`. Differentiate repeatedly at one. On a neighborhood of one, derivatives of $`(x+t)^{-1}` of each fixed order are uniformly bounded for $`x\ge0`. Dominated convergence gives equal integrals of $`(1+x)^{-k}` for every positive integer $`k`.

Push both measures forward by $`x\mapsto(1+x)^{-1}` to $`[0,1]`. Their moments agree including order zero. Polynomial approximation of continuous functions on this compact interval identifies the measures. The inverse map recovers the originals.

The same argument identifies measures on the compactified ray, with infinity mapped to zero and transform kernels extended by zero there.

## No mass at infinity

View $`\mu_S` on the compactified ray. From every subsequence, choose a further subsequence with almost sure convergence of all rational transforms simultaneously. For instance make the chance of error exceeding $`1/k` on the first $`k` tests at step $`k` at most $`2^{-k}`.

On this event compactness of probabilities on a compact metric space gives limit points. Each has the prescribed transforms and so they all agree. Call this deterministic law $`\mu`. For it, monotone convergence gives the finite mass as $`\lim_{t\to\infty} t h(t)`.

The equation bounds $`0\le1-th=h/(1+ch)\le1/t`. Thus the finite mass is one. Compactified convergence now gives ordinary weak convergence by cutting off bounded continuous tests in the tail.

## Restoring the probability quantifier

We have shown that every subsequence contains a further one on which weak convergence to the same law holds almost surely. Fix a bounded continuous test. If its integrals failed to converge in probability, some subsequence would have deviation probability at least $`\epsilon>0` for a fixed tolerance. Almost sure convergence on a further subsequence contradicts this by bounded convergence of deviation indicators.

The same proof works for a metric inducing weak convergence. This proves the global sample covariance theorem under the declared hypotheses. No estimate here controls the largest eigenvalue from above.

At $`c=1` and $`t=1` the limiting inverse trace is $`(\sqrt5-1)/2`. Using the inverse of the mean matrix instead gives $`1/2`. Averaging before inversion has a visible cost.

## An exact update test

**Exercise.** Let $`S_0=\operatorname{diag}(1,3)` and add $`uu^\top` for $`u=(1,1)^\top`. At $`t=1` compute the drop in trace and check it by direct inversion.

**Solution.** The old inverse is $`\operatorname{diag}(1/2,1/4)`. Thus $`q=3/4` and the squared length of the transformed vector is $`5/16`. The drop is $`(5/16)/(7/4)=5/28`.

The new shifted matrix has diagonal $`3,5` and off-diagonal one. Its determinant is fourteen and its inverse trace is $`8/14`. Subtracting from $`3/4` gives the same answer. The response of the added vector is $`q/(1+q)=3/7`. This differs from the trace drop because the trace calculation uses two inverse factors.

## Lean · A residual and its sign

The argument selecting the global covariance law needs stability on the positive ray. Here the cleared equation is strictly increasing in the sense of divided differences after the rational response has been restored. The second declaration gives an exact rank-one response from its linear equation.
-/

theorem sSlope (t c x y : ℝ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : x ≤ y) :
    t * (y-x) ≤
      (t*y + y/(1+c*y)) -
      (t*x + x/(1+c*x)) := by
  have ha : 0 < 1+c*x := by nlinarith
  have hb : 0 < 1+c*y := by nlinarith
  have h := (div_le_div_iff₀ ha hb).2
    (show x*(1+c*y) ≤ y*(1+c*x) by nlinarith)
  linarith

theorem sResponse (q v : ℝ) (hq : 0 ≤ q)
    (h : v*(1+q) = q) : v = q/(1+q) :=
  (eq_div_iff (by linarith : 1+q ≠ 0)).2 h

/-!
# 12. Reading the Marchenko–Pastur curve

## Off the negative ray

Write $`m(z)=\int(x-z)^{-1}d\mu(x)` for the law obtained above. The transform is analytic on the slit plane $`\mathbb C\setminus[0,\infty)` by uniform bounds on compact subsets. The equation at $`z=-t` and the identity theorem give

$$`czm^2+(z+c-1)m+1=0.`

Its discriminant factors as $`(z-a)(z-b)`, where $`a=(1-\sqrt c)^2` and $`b=(1+\sqrt c)^2`. These two numbers indicate the transition from a real solution to one with an imaginary part on the boundary.

The analytic continuation works because we have already constructed a measure. Starting with a quadratic alone would require proving that a chosen solution represents a positive probability law.

## Choosing the sheet

Let $`D(z)` be the square root of $`(z-a)(z-b)` on the complement of $`[a,b]` with $`D(z)/z\to1` at infinity. Construct it by $`(z-b)\sqrt{(z-a)/(z-b)}` with the principal square root. The ratio avoids the negative real ray off the cut.

For $`z<0` this gives a negative $`D`. Expanding $`D=z-(1+c)+O(1/z)` at infinity identifies the root with $`m(-t)\sim1/t` as

$$`m(z)=\frac{1-c-z+D(z)}{2cz}.`

The other root tends to $`-1/c`. Continuing from the negative ray removes any pointwise sign choice. On $`(a,b)` the upper boundary value of $`D` has positive imaginary part by the ratio formula.

## Inversion by smoothing

At $`z=E+i\eta` one has

$$`\frac{\operatorname{Im}m(z)}\pi =\int\frac{\eta/\pi}{(x-E)^2+\eta^2}\,d\mu(x).`

The kernel integrates to one by the arctangent primitive. Against a compactly supported continuous test it converges to evaluation at $`x`. Indeed its mass outside any fixed radius $`\delta` is at most $`2\eta/(\pi\delta)`, and uniform continuity controls the inner error. Interchanging the integrals and taking limits identifies the weak limit of the smoothed densities.

On compact intervals avoiding $`0,a,b`, the root formula converges uniformly from above. Thus there the ordinary boundary imaginary part divided by $`\pi` is the density. Only masses at the exceptional points remain to be checked.

## Density and atoms

For any real $`x`, $`\eta\operatorname{Im}m(x+i\eta)` tends to $`\mu\{x\}` by bounded convergence. At positive endpoints the transform stays bounded, so neither endpoint carries an atom. For zero use instead $`\lim_{t\downarrow0} t h(t)`. The square root has limit $`-|1-c|` from the left, giving $`(1-1/c)_+`.

Consequently the Marchenko–Pastur law has this atom at zero and the following density on $`(a,b)`, zero elsewhere.

$$`\rho_c(x)=\frac{\sqrt{(b-x)(x-a)}}{2\pi c x}.`

This identifies the whole probability law. A singular continuous remainder cannot live on the finite exceptional set. At $`c=1` the density diverges at zero and the atom vanishes.

## Hard and soft behavior

For fixed $`c`, near $`b` the density divided by $`\sqrt{b-x}` tends to $`\sqrt{b-a}/(2\pi cb)`. The limiting mass within distance $`\delta` below $`b` is asymptotic to two thirds of this constant times $`\delta^{3/2}`. Equating that mass to $`1/p` suggests the edge scale $`p^{-2/3}`.

At $`c=1` the density near zero is asymptotic to $`1/(\pi\sqrt x)`. The analogous estimate gives $`2\sqrt\delta/\pi` and suggests scale $`p^{-2}`.

These powers are predictions from macroscopic densities. The convergence proof concerned fixed intervals. It cannot justify the spacing of individual eigenvalues in windows that shrink with $`p`.

## A second look through the companion

Let $`\underline m` denote the transform for the limiting empirical law of $`T`. From Chapter 9,

$$`\underline m=cm-(1-c)/z.`

Substitute into the quadratic and simplify to get $`z\underline m^2+(z+1-c)\underline m+1=0`. In the upper half-plane the imaginary part of the transform is positive, so $`\underline m` cannot equal zero or $`-1`. Division yields

$$`z=-1/\underline m+c/(1+\underline m).`

This inverse parametrization turns endpoints into critical values of a rational function. It will also allow a spike eigenvalue to be found by substitution. Keep the two transforms distinct even when the nonzero spectra agree exactly.

## A branch that can be observed

For $`x>b`, $`u=\underline m(x)` is negative and increases strictly with $`x` by differentiating its integral. It approaches zero from below at infinity. At $`b` substitution gives $`u_*=-1/(1+\sqrt c)`. Thus the realized interval is $`(u_*,0)`.

Writing $`Z(u)=-1/u+c/(1+u)`, we find

$$`Z'(u)=1/u^2-c/(1+u)^2.`

It vanishes at $`u_*` and is positive to its right up to zero. The branch to the left of $`u_*` can assign the same spectral location to another real parameter. Only one is compatible with continuation from infinity. This distinction will screen out false outliers.

## Moments without further counting

Let $`M(w)=\int(1-wx)^{-1}d\mu(x)`. The support bound gives a convergent power series for $`|w|<1/b`. Since $`m(1/w)=-wM(w)`, the quadratic becomes

$$`M=1+wM(1-c+cM).`

Set $`Y=M-1`. Then $`Y=w(1+Y)(1+cY)`. Successive comparison gives moments $`1`, $`1+c`, $`1+3c+c^2` of orders one to three. At $`c=1` the equation reduces to $`M=1+wM^2`, recovering the Catalan sequence.

This also explains why the squared semicircle variable has the square sample law. Both distributions are compactly supported and their moments agree by the even moment calculation in Part I.

## Interchanging dimensions

**Exercise.** Take $`c>1`. Express the conditional law of a positive sample eigenvalue in the limit as a scaling of the law of aspect $`1/c`. Check the mean.

**Solution.** The companion law has no atom at zero and equals $`c\mu` on positive values. This is exactly conditioning $`\mu` on positivity. Its matrix is $`X^\top X/n=c_n(X^\top X/p)`. For iid entries, the matrix in parentheses is a sample covariance with swapped dimensions, so the desired law is a dilation by $`c` of the aspect $`1/c` law.

The identity is between deterministic measures and thus holds regardless of which model furnished them. The conditional mean is $`c` and the probability of positivity is $`1/c`, restoring mean one.

## What a global edge promises

Fix $`\epsilon>0`. The limiting law gives positive mass to $`(b-\epsilon,b)`. The test argument of Chapter 9 gives $`\lambda_{\max}(S)>b-\epsilon` with probability tending to one. For $`c<1` it also gives $`\lambda_{\min}(S)<a+\epsilon` with the same qualification.

No reverse inequalities follow by this method. Append an eigenvalue at $`b+1` to each deterministic sequence approximating the law. Every bounded average changes by a vanishing amount. Even every fixed polynomial moment has the same limit for sequences originally supported on $`[0,b]`.

To turn an endpoint into a bound on the maximum, we shall pay for more information about the entry distribution. Gaussian comparisons supply one particularly direct route.

## Lean · Moving the atom

A polynomial identity transforms the feature equation to the companion equation. To avoid division the companion value is stored as $`w=zu`. Multiplication by $`z` preserves a zero residual, including the degenerate algebraic case $`z=0`. The inverse-transform interpretation requires a nonzero argument.
-/

theorem sCompanion (z c m w : ℂ)
    (h : c*z*m^2+(z+c-1)*m+1 = 0)
    (hw : w = c*z*m-(1-c)) :
    w^2+(z+1-c)*w+z = 0 := by
  rw [hw]
  calc
    _ = (c*z)*(c*z*m^2+(z+c-1)*m+1) := by
      ring
    _ = 0 := by rw [h, mul_zero]

/-!
## Figure 6 · Two covariance densities

Teal shows aspect $`1/4`, orange aspect $`2`. Both have mean one when the atom at zero is included. The orange curve represents only half of its probability law. The other half lies at zero and is omitted from the density plot.

With aspect two the support runs from $`3-2\sqrt2` to $`3+2\sqrt2`. With aspect one quarter the endpoints are $`1/4` and $`9/4`. The smaller lower endpoint belongs to the wider positive band despite its smaller total mass.
-/

/-!
# 13. A sharp edge by Gaussian comparison

## A maximum indexed by two spheres

For this chapter and the next let $`X` have independent standard real Gaussian entries. We will prove convergence in probability of $`\lambda_{\max}(S)` to $`b`. The missing upper bound amounts to showing that $`\|X\|/\sqrt n` rarely exceeds $`1+\sqrt c` by a fixed amount.

Write $`\|X\|=\sup_{u,v}u^\top Xv`, where $`u,v` range over unit spheres of dimensions $`p-1,n-1`. Each score is standard normal. Bounding the maximum by treating many scores as independent wastes their strong correlations.

Compare this family with $`g^\top u+h^\top v` for independent standard normal vectors $`g,h` in the two spaces. Its supremum is exactly $`\|g\|+\|h\|`. The question becomes one of comparing increments.

## Smooth a maximum

For $`N` real values define

$$`F_\alpha(x)=\alpha^{-1}\log\sum_i e^{\alpha x_i},\qquad\alpha>0.`

Factoring out the largest exponential bounds the difference from the maximum between zero and $`(\log N)/\alpha`. The gradient consists of the positive weights $`w_i=e^{\alpha x_i}/\sum_j e^{\alpha x_j}` summing to one.

Differentiating again gives $`F_{ij}=\alpha(w_i\delta_{ij}-w_i w_j)`. Every row sums to zero, since shifting all scores adds the shift to the smooth maximum. Every off-diagonal entry is negative.

These signs let us interpolate covariance matrices without imposing equal marginal variances. A comparison of probabilities of exceeding a fixed level would require a different test function.

## Interpolating Gaussian fields

Take independent centered Gaussian vectors $`A,B` of length $`N` with covariance matrices $`C,D`. For $`0<s<1` put $`Y=\sqrt{s}A+\sqrt{1-s}B`. Differentiate the smooth expected maximum. Gaussian integration by parts yields

$$`\frac d{ds}\mathbb E F_\alpha(Y)= \frac12\sum_{ij}(C-D)_{ij}\mathbb E F_{ij}(Y).`

Indeed express $`A` as a fixed linear map of independent normals. Integrating each scalar variable against the derivative of its density gives $`\mathbb E[A_i F_i(Y)]=\sqrt s\sum_j C_{ij}\mathbb E F_{ij}(Y)`. The other term has the opposite sign after differentiation.

Bounded derivatives justify the operations on compact interior intervals. Continuity at the endpoints follows by the Lipschitz bound from the gradient.

## The increment comparison

Set $`\Delta_{ij}=\mathbb E(A_i-A_j)^2-\mathbb E(B_i-B_j)^2`. When contracted with the Hessian, the two diagonal covariance terms disappear by the zero row and column sums. The derivative just computed equals

$$`-\tfrac14\sum_{ij}\Delta_{ij}\mathbb E F_{ij}(Y).`

If all increments have smaller or equal variance for $`A`, then $`\Delta_{ij}\le0`. The diagonal differences are zero and the off-diagonal Hessian entries are negative. The derivative is nonpositive.

Compare the endpoints and send $`\alpha` to infinity at fixed $`N`. This proves the Sudakov–Fernique comparison $`\mathbb E\max A_i\le\mathbb E\max B_i`. A common random offset changes the marginal variances while leaving both the increment test and the expected maximum unchanged if centered.

## The product of two deficits

For two points $`(u,v),(u',v')` put $`r=u^\top u'` and $`s=v^\top v'`. Covariance of the bilinear scores is $`rs`, giving increment variance $`2-2rs`. For the additive comparison process it is $`r+s`, with increment variance $`4-2r-2s`.

The second variance exceeds the first by

$$`2(1-r)(1-s)\ge0.`

Apply comparison on finite increasing subsets with dense union in the two spheres. Continuity gives convergence of maxima. Integrable bounds are $`\|X\|_F` and $`\|g\|+\|h\|`, so dominated convergence applies.

Cauchy now gives $`\mathbb E\|X\|\le\sqrt p+\sqrt n`. Both factors in the deficit can vanish separately. Moving only one input at a time gives exactly the comparison variance.

## An elementary variance bound

Let $`G,H` be independent standard Gaussian vectors in a finite dimensional space. For smooth $`f` with gradient norm bounded by $`L`, rotate $`G` to $`H` through $`Y_s=G\cos s+H\sin s`. The velocity is standard Gaussian independent of the position at each fixed $`s`, by joint normality and zero covariance.

The fundamental theorem of calculus followed by Cauchy gives

$$`2\operatorname{Var}f(G)\le\frac\pi2 \int_0^{\pi/2}\mathbb E|\nabla f(Y_s)\cdot Y_s'|^2\,ds.`

Conditioning on the position makes the inner expectation at most $`L^2`. Thus the variance is at most $`\pi^2L^2/8`. The weaker constant than in Gaussian Poincaré is harmless for the edge limit.

## Nonsmooth functions and the edge

A Lipschitz function can be convolved with a smooth probability density supported in a ball of radius $`\epsilon`. The convolution retains the Lipschitz constant and differs uniformly by at most $`L\epsilon`. It has bounded gradient and converges in Gaussian mean square, extending the variance estimate.

Since $`|\|X\|-\|Y\||\le\|X-Y\|_F`, one obtains

$$`\mathbb P(\|X\|>\sqrt n+\sqrt p+r)\le\pi^2/(8r^2)`

for $`r>0`. Take $`r=\epsilon\sqrt n`. Together with the lower bound from Chapter 12 this proves the asserted upper-edge convergence in probability. The same conclusion holds if one deletes a fixed number of rows, since the aspect ratio has the same limit.

## An apparent paradox about scale

For the largest singular value, our variance estimate allows fluctuations of order one. Dividing by $`\sqrt n` and squaring suggests uncertainty of order $`n^{-1/2}` around a center based on the mean singular value. The global density suggested the smaller scale $`n^{-2/3}` for eigenvalues.

There is no contradiction. An upper bound on variance allows much smaller fluctuations. Also, a comparison bounding an expectation on one side does not control its displacement from a proposed center on the other side.

The distinction matters near a critical spike. We will use the operator bound only to exclude poles a fixed distance beyond the support. It is sufficient there, even though the microscopic distribution needs a different method.

## Cost of a Euclidean net

**Exercise.** For a deterministic matrix $`A`, take $`\epsilon`-nets of the two unit spheres in Euclidean distance, with $`0<\epsilon<1`. Bound its norm by the maximum absolute bilinear score on the nets. Why can this lose sharp constants?

**Solution.** For any fixed $`v`, choose a net point $`u` within $`\epsilon` of the direction of $`Av` when this vector is nonzero. Then $`|u^\top Av|\ge(1-\epsilon)\|Av\|`. Apply the same argument to $`A^\top u` to discretize the second sphere. The total factor on the discrete maximum is $`(1-\epsilon)^{-2}`.

For $`N` Gaussian scores a union bound gives $`2N e^{-t^2/2}` at threshold $`t`. Refining the net reduces the geometric loss but increases the logarithmic price of the union bound.

## A tail that defeats the edge

Consider instead iid symmetric entries with variance one and $`\mathbb P(|X_{ij}|>t)\sim Kt^{-\alpha}` for $`2<\alpha<4` and $`K>0`. Fix $`M>0`. The expected number of entries exceeding $`M\sqrt n` in modulus grows like $`cK M^{-\alpha} n^{2-\alpha/2}`. Independence bounds the probability of no exceedance by the exponential of its negative.

The operator norm dominates every entry in modulus. Thus the largest sample eigenvalue diverges in probability despite finite variance. No comparison argument using only second moments could prove the Gaussian upper bound in this class.

The fixed fourth moment in earlier variance computations and Gaussianity in the comparison proof enter at different points. Weak convergence and edge control have separate requirements.

## Lean · A comparison of increments

Two points on each sphere have scalar products $`r,s` bounded above by one. The Gaussian argument needs a comparison of increment variances and its equality case. The equality is possible even if one pair of directions is antipodal. The other pair must then coincide.
-/

theorem sCompare (r s : ℝ)
    (hr : r ≤ 1) (hs : s ≤ 1) :
    2-2*r*s ≤ 4-2*r-2*s := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr)
    (sub_nonneg.mpr hs)]

theorem sTight (r s : ℝ)
    (h : 2-2*r*s = 4-2*r-2*s) :
    r = 1 ∨ s = 1 := by
  have hz : (r-1)*(s-1) = 0 := by linarith
  simpa [sub_eq_zero] using mul_eq_zero.mp hz

/-!
# 14. A spike that leaves the cloud

## The population experiment

Give the first coordinate population variance $`\ell>1` and leave the rest at one. Write the data matrix as a row $`\sqrt\ell\,g^\top` above a Gaussian matrix $`Y` of size $`(p-1)\times n`, all entries of $`g,Y` independent standard normals. The companion matrix is

$$`T=B+\ell vv^\top,\qquad B=Y^\top Y/n,\quad v=g/\sqrt n.`

This representation isolates one independent vector. The corresponding update of the feature covariance would have changed an entire row and column.

The empirical law stays the same in the limit by rank-one interlacing on the companion side. We ask whether the largest eigenvalue can nevertheless escape the bulk, and how the answer depends on $`\ell`.

## The secular equation

For $`x>\lambda_{\max}(B)` let $`R(x)=(xI-B)^{-1}` and $`f_n(x)=v^\top R(x)v`. If $`Tw=xw`, then $`w=\ell R(x)v(v^\top w)`. A nonzero solution requires

$$`\ell f_n(x)=1.`

Conversely this equation makes $`R(x)v` an eigenvector. The function $`f_n` decreases strictly from infinity to zero almost surely, because a Gaussian vector has nonzero projection on the top eigenspace conditional on $`B`. Differentiation gives $`f_n'=-v^\top R^2v`.

There is exactly one root above the top noise eigenvalue, and it must be the top eigenvalue of $`T`. This finite statement holds even for a spike too weak to produce limiting separation.

## Outside the spectrum

Fix $`x>b` and $`\delta=(x-b)/2`. With probability tending to one $`\lambda_{\max}(B)\le b+\delta` by Chapter 13. On this event the inverse has norm at most $`1/\delta`. Conditional Gaussian variance gives

$$`\operatorname{Var}(f_n(x)\mid B)\le 2/(n\delta^2).`

Its conditional mean is the normalized trace of $`R`. Replace the function $`(x-y)^{-1}` above $`b+\delta` by a bounded continuous extension to apply the companion law. With high probability the replacement changes nothing. We conclude $`f_n(x)\to-\underline m(x)` in probability.

This truncation prevents a rare pole from invalidating the weak convergence argument. We have made no unconditional claim about the expectation of the untruncated inverse.

## When the root separates

As $`x` ranges from $`b` to infinity, $`-\underline m(x)` decreases from $`1/(1+\sqrt c)` to zero. For $`\ell>1+\sqrt c` the equation $`-\underline m(x)=1/\ell` therefore has one solution. Substitution into the inverse map yields

$$`\rho(\ell)=\ell\left(1+\frac{c}{\ell-1}\right).`

Choose two points strictly above $`b` bracketing $`\rho` as tightly as desired. With high probability the noise edge lies below them and the empirical function takes values on the correct sides of $`1/\ell` at both points. Monotonicity traps the root.

Thus the sample top eigenvalue converges in probability to $`\rho(\ell)`. It overestimates the population spike by a positive amount even in the infinite dimensional limit.

## The rejected solution

For $`1<\ell\le1+\sqrt c`, any fixed $`x>b` satisfies $`-\underline m(x)<1/\ell`. The empirical root is below $`x` with probability tending to one. It is at least the top noise eigenvalue, which tends to $`b`. The sample maximum therefore tends to $`b` throughout this range.

Put $`d=\ell-1`. A simple rearrangement gives

$$`\rho(1+d)-b=(d-\sqrt c)^2/d.`

The formula is positive even below threshold, except at equality. Blindly substituting a weak spike into $`\rho` would predict an outlier. The rejected parameter $`-1/\ell` lies on the wrong branch of the inverse transform. Keeping the allowed interval in Chapter 12 was essential.

## What the sample direction sees

Let $`x` be the top sample eigenvalue and choose a unit companion eigenvector $`w=R(x)v/\|R(x)v\|`. Transfer it to the unit feature eigenvector $`\hat u` using the data matrix divided by $`\sqrt{nx}`. Its squared first coordinate is

$$`|\hat u_1|^2=\frac{\ell(v^\top w)^2}x =\frac1{\ell x\,v^\top R(x)^2v}.`

The second equality uses $`v^\top Rv=1/\ell`. It expresses the squared alignment with the true direction in terms of the slope of the secular equation. A very steep slope can keep the sample direction almost orthogonal to the signal.

All formulas here are unaffected by choosing the opposite sign for either eigenvector. Repeated top eigenvalues are excluded by the one-dimensional solution space above the noise spectrum.

## Alignment above threshold

In the separated case $`x\to\rho>b`. The same truncated test argument applied to $`(\rho-y)^{-2}` gives $`v^\top R(\rho)^2v\to\underline m'(\rho)`. Replacing $`\rho` by $`x` costs a constant times $`|x-\rho|\|v\|^2` on a fixed gap event, by the mean value theorem. This vanishes in probability since $`\|v\|^2\to1`.

Differentiate $`\underline m(\rho(\ell))=-1/\ell`. Then $`\underline m'(\rho)\rho'=1/\ell^2`. Consequently the squared alignment tends to

$$`\frac{\ell\rho'}\rho=\frac{1-c/d^2}{1+c/d},\qquad d=\ell-1.`

A separated eigenvalue is still compatible with substantial error in its eigenvector. Only large signal strength makes the limit close to one at fixed aspect.

## Alignment below threshold

Let the sample root $`x` tend to $`b`, including at criticality. For fixed $`y>b` we have $`x<y` with high probability. On that event the spectral theorem bounds $`v^\top R(x)^2v` below by $`v^\top R(y)^2v`, which converges in probability to $`\underline m'(y)`.

This derivative grows without bound as $`y` decreases to $`b`, since the companion density vanishes like a positive multiple of $`\sqrt{b-s}` at $`s=b`. The integral of $`(b-s)^{-2}` against this density diverges.

Choose $`y` first for any prescribed lower bound, then send $`n` to infinity. The denominator in the alignment formula diverges in probability, so the squared alignment tends to zero. The order of limits avoids a microscopic estimate.

## A numerical trap

**Exercise.** For $`c=1/4`, compare $`\ell=5/4` with $`\ell=2`. Evaluate the candidate outlier, the actual limiting maximum and the squared alignment.

**Solution.** The noise edge is $`9/4` and the threshold is $`3/2`. The smaller spike gives $`d=1/4` and the larger gives $`d=1`. Both yield the algebraic candidate $`5/2`.

Only the larger spike passes the branch test. Its limiting maximum is $`5/2` and its squared alignment is $`(1-1/4)/(1+1/4)=3/5`. For the smaller spike the maximum tends to $`9/4` and the alignment tends to zero.

The map from admissible separated spikes to positions is injective. Its unrestricted algebraic extension has the symmetry $`d\mapsto c/d`.

## Where the proof loses resolution

The exact gap formula gives a quadratic opening at threshold. If $`d-\sqrt c` is of order $`n^{-1/3}` on the strong side, the candidate gap has order $`n^{-2/3}`, matching the density prediction for the soft edge. A moving aspect ratio requires centering at $`\sqrt{c_n}` in this comparison.

Our proof used a fixed distance between test points and the spectrum. When that distance shrinks, conditional variance bounds deteriorate and the bracketing argument no longer yields a limiting distribution.

The work of Baik, Ben Arous and Péché on complex sample covariance describes a critical transition at this scale. Their distributional results are external. Here we proved the first-order transition and alignment for the real Gaussian one-spike experiment.

## Lean · The opening of a gap

Clear the denominator $`d` in the outlier equation and put $`a=\sqrt c`. The first identity gives the exact gap times $`d`. The second uses the admissible branch $`a<d` to certify strict separation without any floating-point evaluation.
-/

theorem sGap (a d : ℝ) :
    (1+d)*(d+a^2) - d*(1+a)^2 =
      (d-a)^2 := by ring

theorem sSeparated (a d : ℝ)
    (hd : 0 < d) (h : a < d) :
    (1+a)^2 < (1+d)*(d+a^2)/d := by
  apply (lt_div_iff₀ hd).2
  have hp := mul_self_pos.mpr
    (sub_ne_zero.mpr (ne_of_gt h))
  nlinarith [sGap a d]

/-!
## Figure 7 · A screened outlier

At aspect $`1/4`, plot the limiting top sample eigenvalue against the excess spike $`d=\ell-1`. Teal follows the physical branch. The orange continuation of the algebraic candidate is rejected below $`d=1/2`.

The tangent is horizontal at the joining point. A measured value close to $`9/4` is therefore hard to invert reliably. A small vertical uncertainty corresponds to a much larger horizontal uncertainty near a quadratic minimum.
-/

/-!
# 15. Prediction through the spectrum

## A question in regression

Return to isotropic independent observations satisfying Chapter 10’s criterion. Let the vector of training responses be $`y=X^\top\theta+\varepsilon`. Take a centered parameter with covariance $`\tau^2 I_p/p` and centered noise with covariance $`\sigma^2 I_n`, mutually independent and independent of $`X`, with $`\tau,\sigma>0`.

A fresh isotropic feature $`x` independent of training and parameter gives

$$`\mathbb E_x (x^\top\hat\theta-x^\top\theta)^2 =\|\hat\theta-\theta\|^2.`

Thus parameter error equals conditional prediction error for the noiseless response. Predicting a new observation with independent noise would add $`\sigma^2`. We average over the parameter and training noise conditional on the design. The remaining randomness is entirely in $`X`.

## A spectral filter

Minimize $`n^{-1}\|y-X^\top w\|^2+t\|w\|^2` for $`t>0`. The positive Hessian gives a unique minimizer. With $`G=(S+tI)^{-1}` the normal equation yields

$$`\hat\theta=GXy/n,\qquad \hat\theta-\theta=-tG\theta+GX\varepsilon/n.`

On an eigenvector with eigenvalue $`s`, the expected fitted coefficient conditional on $`\theta,X` is the original coefficient times $`s/(s+t)`. A direction unseen by the data is set to zero. A direction with $`s=t` loses half its amplitude.

Small positive eigenvalues are dangerous in an unregularized fit because the inverse amplifies observational noise. The shift suppresses that amplification, at the price of systematic attenuation of the signal.

## Conditional risk

The two terms of the preceding error have conditional cross expectation zero by independence and centering. Taking expected quadratic forms and using $`XX^\top=nS` gives

$$`R_n(t)=\int\frac{\tau^2t^2+c_n\sigma^2 s}{(s+t)^2}\,d\mu_S(s).`

The signal contribution is averaged over the prior. It is the mean square of the bias conditional on each parameter value. Bias defined after averaging over that centered parameter would vanish and would conceal the loss.

For fixed $`t>0` the integrand is bounded, since $`s/(s+t)^2\le1/(4t)` by the square of $`s-t`. The global law therefore gives the limiting conditional risk in probability and, by boundedness, in mean.

## One optimum for every direction

Differentiate the integrand with respect to $`t`. The derivative is

$$`\frac{2s(\tau^2 t-c_n\sigma^2)}{(s+t)^3}.`

Its sign for every $`s>0` changes at the same point $`t_*=c_n\sigma^2/\tau^2`. Hence this choice minimizes the conditional risk for every design and uniquely so if at least one eigenvalue is positive.

The optimal penalty does not require the limiting spectral law. Its performance does. Substitution gives $`R_n(t_*)=\tau^2 t_* h_n(t_*)`. Passing to the limit is justified by uniform continuity in the penalty bounded away from zero, or by the resolvent identity bounding the change of $`h_n`.

## Evaluation by differentiation

At fixed $`t>0`, the limiting risk is

$$`R(t)=-\tau^2t^2 h'(t)+c\sigma^2(h(t)+t h'(t)).`

Indeed differentiation of the transform produces $`-(s+t)^{-2}` under the integral. The second term follows by writing $`s=(s+t)-t`. The implicit equation from Chapter 11 gives

$$`-h'(t)=\frac{h(t)}{t+(1+ch(t))^{-2}}.`

This avoids differencing two closely spaced trace estimates. For $`c=t=\tau^2=\sigma^2=1` the penalty is optimal and the derivative terms cancel. The resulting risk is $`(\sqrt5-1)/2`, strictly less than the risk one incurred by always predicting zero.

## Approaching interpolation from below

First take the proportional limit at fixed positive penalty, then send $`t` down to zero. For $`c<1` the support is bounded away from zero. The signal term vanishes and the noise term converges to $`c\sigma^2\int s^{-1}d\mu(s)`.

The equation at zero gives $`h(0+)=1/(1-c)`. Thus

$$`R(0+)=c\sigma^2/(1-c).`

The divergence as $`c` increases to one comes from inverse weighting. The first moment of the sample eigenvalues stays equal to one throughout.

This ordered limit does not justify setting $`t=0` in the finite problem. A sequence of even one extremely small positive eigenvalue per matrix could change the unregularized risk without changing any fixed positive penalty limit.

## Approaching from above

For $`c>1` the atom at zero contributes $`\tau^2(1-1/c)` to the risk for every penalty. It describes the parameter energy that lies in unobserved directions. On the positive part the signal term vanishes as $`t\downarrow0`.

Use the conditional scaling of Chapter 12. The mass on the positive part is $`1/c`. The inverse first moment conditional on positivity equals $`(1/c)/(1-1/c)`. Hence

$$`R(0+)=\tau^2(1-1/c)+\sigma^2/(c-1).`

The variance cost drops as $`c` moves away from one. The lost signal increases. Their relative sizes determine whether adding coordinates helps prediction under this particular scaling of total signal strength.

## The square case

For $`c=1` the transform simplifies to $`h(t)=(\sqrt{1+4/t}-1)/2`. Its expansion at zero gives $`h=t^{-1/2}-1/2+O(\sqrt t)` and direct differentiation gives $`h'=-t^{-3/2}/2+O(t^{-1/2})`.

The limiting risk therefore satisfies

$$`R(t)=\frac{\sigma^2}{2\sqrt t}-\frac{\sigma^2}2+O(\sqrt t).`

The signal loss tends to zero, although slowly. The noise cost diverges. Taking $`\sigma` small at a fixed penalty and taking the penalty to zero at fixed positive noise answer different questions.

The hard-edge density in Chapter 12 explains the power. The interval of width $`t` near zero holds mass of order $`\sqrt t`, and inverse weighting there can be of order $`1/t`.

## Degrees of freedom

**Exercise.** Determine the limit of the normalized trace of the map from responses to fitted responses. Interpret the result at small penalty for both sides of the transition.

**Solution.** The map is $`X^\top G X/n`. Cyclicity gives normalized trace $`\operatorname{tr}(SG)/n=c_n(1-th_n)`. Its limit is

$$`c(1-th)=\frac{ch}{1+ch}.`

As $`t\downarrow0` this tends to $`c` for $`c<1` and to one for $`c\ge1`. Equivalently count the fraction of nonzero sample directions and multiply by the aspect ratio.

For $`c>1`, near-perfect fitting of training responses coexists with a positive loss on parameter vectors in the nullspace. The fitted responses and the estimated parameter live in spaces of different dimensions.

## When a trace loses the signal

Suppose the parameter is fixed rather than random. The squared conditional bias becomes $`t^2\theta^\top G^2\theta`. Two designs with identical eigenvalues can place $`\theta` in the largest or smallest eigenspace, producing different answers.

For Gaussian isotropic features, averaging the design over rotations restores the trace formula with $`\tau^2=\|\theta\|^2`. Indeed the expected matrix $`G^2` commutes with coordinate signs and permutations. The former make it diagonal, the latter make its diagonal constant.

For more general designs the passage from traces to fixed directions is a substantive theorem. This distinction motivates the isotropic local laws of Bloemendal and collaborators and the directional questions in Part III.

## Lean · Optimal ridge penalty

Write $`A` for signal power, $`s` for the eigenvalue and $`u` for the optimal penalty, so that $`Au` is the scaled noise variance. This is a finite difference proof of optimality. Clearing the two positive denominators leaves a square and works even at a zero eigenvalue.
-/

theorem sRegret (A s t u : ℝ) :
    (A*t^2+A*u*s)*(s+u) -
      A*u*(s+t)^2 = A*s*(t-u)^2 := by ring

theorem sOptimal (A s t u : ℝ) (ha : 0 ≤ A)
    (hs : 0 ≤ s) (ht : 0 < t) (hu : 0 < u) :
    A*u/(s+u) ≤ (A*t^2+A*u*s)/(s+t)^2 := by
  apply (div_le_div_iff₀ (by linarith)
    (pow_pos (by linarith : 0 < s+t) 2)).2
  exact sub_nonneg.mp (by
    rw [sRegret]
    exact mul_nonneg (mul_nonneg ha hs)
      (sq_nonneg _))

/-!
# 16. A population with several scales

## Moving covariance to the rows

Let $`g_j` be independent standard Gaussian vectors in $`\mathbb R^n` for $`1\le j\le p`. Give row $`j` population variance $`s_j\in[0,L]` for fixed finite $`L`. The companion matrix of the resulting data is

$$`T=\frac1n\sum_{j=1}^p s_j g_jg_j^\top.`

This includes any deterministic positive semidefinite Gaussian population with this list of eigenvalues. Rotate the feature coordinates to diagonalize its covariance. The sample eigenvalues are unchanged and joint Gaussianity makes the transformed coordinates independent.

Assume the empirical law $`\nu_p` of $`s_j` converges weakly to $`\nu` and $`c_n\to c>0` finite. We seek a global law for $`T`. The number of independent rank-one updates is now $`p` and the matrix size is $`n`.

## A weighted fixed point

Let $`U=(T+tI)^{-1}` and $`u_n=\operatorname{tr}U/n`. Delete row term $`j` in $`T` to form $`U_j` and put $`q_j=s_j g_j^\top U_jg_j/n`. As in Chapter 11,

$$`1-tu_n=\frac1n\sum_j q_j/(1+q_j).`

The mean absolute error in replacing $`q_j` by $`s_j u_n` is at most $`L(\sqrt{2n}+1)/(nt)` by the Gaussian variance identity and rank-one trace bound. The rational test has derivative at most one. Thus replacing all terms costs $`o(1)` in mean.

Our deterministic equation for the limit is

$$`tu+c\int\frac{su}{1+su}\,d\nu(s)=1.`

All population directions participate, with a response saturating at one when $`su` is large.

## Why the limit is unique

The left side of the deterministic equation grows at least at rate $`t` on $`[0,\infty)`, starts at zero and reaches at least one at $`1/t`. Let $`u` be the unique solution. Insert this fixed number into the corresponding left side with $`\nu_p,c_n`. Its value tends to one by weak convergence.

Apply the same slope bound to this empirical deterministic function between $`u` and $`u_n`. The residual estimate proves convergence in mean for each fixed $`t>0`. Since $`0\le1-tu\le cL/t`, Chapter 11’s compactification argument gives a limiting probability law.

Returning to the feature spectrum uses $`\mu_T=c_n\mu_S+(1-c_n)\delta_0`. Even if some $`s_j` vanish, this relation counts all lost dimensions exactly.

## An inverse map with many poles

For the companion transform $`u(z)`, continuation of the negative-axis equation gives

$$`z=Z(u)=-1/u+c\int\frac{s}{1+su}\,d\nu(s).`

For rigorous continuation first work in a neighborhood of a negative real $`z`, where $`u` is positive. Throughout the upper half-plane $`\operatorname{Im}u>0` and no denominator vanishes. Compactness of $`[0,L]` gives locally uniform denominator bounds, so the integral remains analytic.

A real $`u` away from the poles that maps to a positive $`z` may correspond to an exterior point or to an unused sheet. The sign of $`Z'` provides a way to tell the difference. We establish the test for a population with finite support.

## A uniqueness inequality in the upper half-plane

Take imaginary parts of the inverse relation for a solution $`u` with positive imaginary part. Dividing by $`\operatorname{Im}u/|u|^2` gives

$$`c\int\left|\frac{su}{1+su}\right|^2 d\nu(s)<1`

when $`\operatorname{Im} z>0`. If two distinct such solutions $`u,v` existed, subtraction and division by $`u-v` would give

$$`1=c\int\frac{su}{1+su}\frac{sv}{1+sv}\,d\nu(s).`

Taking absolute values and applying Cauchy contradict the two strict inequalities. Thus a local inverse branch that enters the upper half-plane must coincide with the companion transform there.

This proof identifies precisely the quantity that approaches one near loss of stability. It is a scalar precursor of stability estimates for systems of resolvent equations.

## Finding a gap

Suppose $`\nu` has finite support and $`r` is real, nonzero, away from the poles, with $`Z'(r)>0`. The inverse function theorem gives a real analytic inverse near $`Z(r)` with positive derivative. In a small upper half-disk its imaginary part is positive. Indeed integrate the positive real part of its derivative along short vertical segments.

Uniqueness identifies this inverse with the transform. Inversion then shows the neighborhood carries no mass. Conversely on any positive gap the transform is real with finite strictly positive derivative. Its value avoids zero and the poles because $`Z` diverges there, and differentiation gives $`Z'(u)=1/u'>0`.

For finite populations the determination of positive gaps has been reduced to real rational inequalities.

## A population in two bands

Put half the variance mass at one and half at four. Between the poles write $`u=-1/q` with $`1<q<4`. Then

$$`Z'(u)=q^2(1-c A(q)),`

$$`A(q)=\tfrac12\left((q-1)^{-2}+16(q-4)^{-2}\right).`

The function $`A` diverges at both ends and has strictly positive second derivative. Its unique minimum satisfies $`(4-q)/(q-1)=16^{1/3}`. Write $`q_*` for this point and $`c_*=1/A(q_*)`.

For $`c<c_*` an open interval around $`q_*` maps to an internal gap. To see positivity of the image, use $`Z(-1/q)/q=1+c\int s/(q-s)\,d\nu(s)\ge1-\sqrt{c}\sqrt{cA(q)}` and $`c_*<1`. At either endpoint the inverse derivative diverges from inside the gap. An endpoint outside the support would have bounded transform derivative nearby. Thus both endpoints belong to the support.

## The collision is cubic

At $`u_*=-1/q_*` and $`c=c_*` both $`Z'` and $`Z''` vanish. Indeed $`dq/du=q^2` and $`A'(q_*)=0`. Differentiating once more gives

$$`Z'''(u_*)=-c_* q_*^6 A''(q_*)<0.`

Thus $`Z(u)-Z(u_*)` begins with a nonzero cubic term. The local inverse has displacement of order $`|z-Z(u_*)|^{1/3}` for branches reaching that point. A density with this vanishing power suggests a spacing of order $`n^{-3/4}` by integration.

The Taylor calculation identifies the singularity of the inverse map. It supplies neither correlations nor a limiting point process. Part III examines what additional probabilistic analysis is needed at a cusp.

## Locating the collision exactly

**Exercise.** Express the critical aspect in terms of $`r=16^{1/3}`. Determine whether a gap between the two scales exists at $`c=1/4` and at $`c=1/2`.

**Solution.** The two distances from $`q_*` to the endpoints are $`3/(1+r)` and $`3r/(1+r)`. Substituting and using $`16=r^3` yields

$$`A(q_*)=(1+r)^3/18,\qquad c_*=18/(1+r)^3.`

Since $`5/2<r<8/3` by cubing, $`36<(1+r)^3<72`. Thus $`1/4<c_*<1/2`. At the smaller aspect an interval with positive derivative exists between the poles. At the larger one no such interval exists there. This conclusion concerns a limiting gap and places no finite-sample prohibition on an eigenvalue entering it.

## A route to small scales

The weighted equation has used three properties of the negative axis. The inverse is uniformly bounded, deletion changes the trace by a controlled amount, and the residual converts to error through a positive slope. Each property changes when the argument approaches the spectrum from above.

At $`z=E+i\eta` the trivial inverse bound grows like $`1/\eta`. A small imaginary part may still leave the average of squared inverse entries much smaller than the worst case. Part III derives the identity that quantifies this gain. The positive slope must also be replaced by complex stability, with different behavior in the bulk, at an edge and at a cusp.

Keep the deleted vector in mind. It will become a deleted row and column, and the feedback equation will have to survive its own random error.

## Lean · The cost of two solutions

The analytic uniqueness proof in Chapter 16 converts two candidate solutions into two lists of complex responses. This real finite analogue rules out two lists of squared norm below one with pairing one. The proof adds the squares of their differences. The complex case in the text uses absolute values first.
-/

theorem sNoPair {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∑ i, (x i)^2 < 1)
    (hy : ∑ i, (y i)^2 < 1) :
    ∑ i, x i * y i < 1 := by
  have h : (∑ i, (2:ℝ)*(x i*y i)) ≤
      ∑ i, ((x i)^2+(y i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (x i-y i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
    at h
  linarith

/-!
## Figure 8 · The price of interpolation

The curves show the ordered zero-penalty limit of the prediction risk on either side of $`c=1`. Total parameter power is one. The noise variances are $`1/4` in teal and one in orange. The vertical axis is clipped at four.

At $`c=2` the two risks are $`3/4` and $`3/2`. At $`c=1/2` they are $`1/4` and one. On the overparameterized side the limiting value as $`c` grows without bound is one in both cases.
-/

/-!
# 17. Resolving a spectrum

## A movable test function

A fixed polynomial cannot maintain a fixed separation between its readings for two equal masses separated by a distance tending to zero in a compact interval. The mean value theorem bounds the difference in its readings by the distance times a fixed derivative bound. We need a test whose slope can increase with dimension.

For a Hermitian matrix $`H` of order $`n`, set $`z=E+i\eta`, with $`\eta>0`. Write $`G(z)=(H-zI)^{-1}` and $`m(z)=n^{-1}\operatorname{tr}G(z)`. The spectral theorem gives

$$`m(z)=\frac1n\sum_j\frac1{\lambda_j-z}.`

Moving $`E` scans the spectrum. Reducing $`\eta` brings the pole nearer to the real axis. The derivative of each summand before normalization can now reach $`\eta^{-2}`. An individual eigenvalue contributes at most $`1/(n\eta)` to the reading, a unit of error worth remembering.

## The spectrum seen from one vector

Choose an orthonormal eigenbasis $`u_j` and a unit vector $`v`. The vector measure $`\mu_v=\sum_j |u_j^*v|^2\delta_{\lambda_j}` is a probability measure by Parseval. At a multiple eigenvalue the total weight is the squared length of a projection, independent of the basis inside its eigenspace.

$$`v^*G(z)v=\int\frac{d\mu_v(x)}{x-z}.`

For a coordinate vector this reads one diagonal entry. Averaging these measures over the coordinates gives the empirical spectral distribution $`\mu_n`, since each eigenvector has norm one. Thus a trace law concerns an average of viewpoints.

Take $`H=\operatorname{diag}(0,1,\ldots,1)`. At $`z=i/n` the zero eigenvalue contributes $`i` to $`m` and $`in` to $`G_{11}`. The flat vector with coordinates $`n^{-1/2}` sees exactly the trace average. This simple distinction will govern the treatment of perturbations.

## A positive microscope

For a probability measure $`\mu` denote its transform by $`s_\mu`. Our sign convention puts its imaginary part in the upper half-line. In fact $`\pi^{-1}\operatorname{Im}s_\mu(E+i\eta)` is the convolution of $`\mu` with the Cauchy density

$$`P_\eta(t)=\frac{\eta}{\pi(t^2+\eta^2)}.`

Integration by the substitution $`t=\eta\tan\theta` gives unit mass. The same substitution puts exactly half the mass in $`[-\eta,\eta]`. A reading therefore mixes nearby eigenvalues with a tail that is appreciable even at several resolution lengths.

For a bounded uniformly continuous $`f`, split $`P_\eta*f-f` at distance $`d>0`. The near part costs at most the modulus of continuity at $`d`. The far part costs at most $`4\|f\|_\infty\eta/(\pi d)` by integration of $`t^{-2}`. Choosing $`d=\sqrt\eta` proves uniform approximation.

## Which endpoints get counted?

Integrate the smeared density from $`a` to $`b`, with $`a<b`. Positivity permits the exchange of integrals. A point at $`x` receives weight

$$`\frac1\pi\left(\arctan\frac{b-x}{\eta}-\arctan\frac{a-x}{\eta}\right).`

This lies between zero and one. As $`\eta` decreases to zero it tends to one inside, zero outside and one half at either endpoint. Dominated convergence proves the inversion formula with the two half weights.

In particular, identical transforms give identical masses on intervals whose endpoints avoid both sets of atoms. Each set is countable, since at most $`k` atoms can have mass at least $`1/k`. Approximating arbitrary open intervals from within by such intervals gives equality of the measures. This proves uniqueness without any smoothness assumption on a putative limiting density.

## A bound for a moving interval

Write $`N_E(r)` for the number of eigenvalues in $`[E-r,E+r]`, counting multiplicities. On this interval every summand of $`\operatorname{Im}m(E+ir)` is at least $`1/(2nr)`. Consequently

$$`N_E(r)\le 2nr\,\operatorname{Im}m(E+ir).`

A uniform upper bound for the imaginary part immediately controls crowding, including at centers selected after observing the matrix. A lower bound needs more caution because the Cauchy tail can contribute even when the interval is empty.

For example, place half the mass at each of $`E\pm 2r`. The imaginary part is $`1/(5r)` although $`N_E(r)=0`. For an individual narrow window one must either estimate leakage by controlling larger windows or compare measurements at several heights. Both tactics exploit positivity.

## Exercise in controlling leakage

**Exercise.** Assume $`N_E(s)\le Cns` for all $`s\ge r` and $`\operatorname{Im}m(E+ir)\ge c>0`. Find a fixed multiple of $`r` containing at least $`cnr/2` eigenvalues.

**Solution.** Choose $`L\ge1`. Outside radius $`Lr`, group distances in shells $`(2^kLr,2^{k+1}Lr]`, $`k\ge0`. Each shell contributes to the imaginary part at most

$$`\frac{C\,2^{k+1}Lr\,r}{(2^kLr)^2}=\frac{2C}{2^kL}.`

The total leakage is at most $`4C/L`. Take $`L\ge 8C/c`. The remaining contribution must be at least $`c/2`, and each point contributes at most $`1/(nr)`. This gives the required count. The hypothesis for very large $`s` is inexpensive because the total count is $`n`. Intermediate shells carry the real burden.

## Two parameters and a derivative

Multiplying the difference of inverses on the left by $`H-zI` and on the right by $`H-wI` verifies

$$`G(z)-G(w)=(z-w)G(z)G(w).`

The identity holds anywhere both inverses exist. Sending $`w` to $`z` gives $`G'(z)=G(z)^2`, with a positive sign under our convention. The spectral theorem bounds the operator norm by the reciprocal distance to the spectrum.

If both parameters have imaginary part at least $`h>0`, every entry changes by at most $`|z-w|/h^2`. The normalized trace satisfies the same estimate by averaging diagonal entries. On scales $`h\ge n^{-1}`, a mesh of width $`n^{-4}` therefore costs only order $`n^{-2}` in interpolation. This fact allows probability estimates at predetermined points to control a continuum.

## The Ward identity

Set $`w=\bar z` in the difference identity. Hermiticity gives $`G(\bar z)=G(z)^*`, and the two resolvents commute. With $`\operatorname{Im}G=(G-G^*)/(2i)` one obtains

$$`\operatorname{Im}G=\eta G^*G,\qquad \sum_k|G_{kj}|^2=\frac{\operatorname{Im}G_{jj}}{\eta}.`

This is the Ward identity. It turns a sum of squared entries into a single diagonal entry. The sum along row $`j` has the same value by normality, even for complex Hermitian matrices.

Suppose the diagonal imaginary parts stay bounded as $`\eta` falls. Then column lengths are of order at most $`\eta^{-1/2}`, a gain of $`\sqrt\eta` over the operator norm estimate for small $`\eta`. The gain will enter twice, first in estimating the effect of a random column and later in controlling its dependence on other columns.

## A minor retains almost the same trace

Delete row and column $`i`, retaining original labels, and write $`G^{(i)}` for the resulting resolvent. Solving the block inverse equations, or multiplying out the remaining block, gives for $`j,k\ne i`

$$`G^{(i)}_{jk}=G_{jk}-G_{ji}G_{ik}/G_{ii}.`

The denominator has strictly positive imaginary part by the spectral representation. Taking the trace difference includes the missing diagonal, which is precisely the correction with $`j=k=i`. Cauchy–Schwarz and the Ward identity yield

$$`|\operatorname{tr}G-\operatorname{tr}G^{(i)}|\le\frac{\operatorname{Im}G_{ii}}{\eta |G_{ii}|}\le\eta^{-1}.`

Throughout this part we normalize even a minor trace by the original dimension $`n`. Deleting one index then costs at most $`1/(n\eta)` deterministically. Repeated deletion gives a bound linear in the number of missing indices, irrespective of their choice.

## A laboratory with two sites

Take zero diagonal and off-diagonal entries $`a,\bar a` with $`|a|=1`. Since $`H^2=I`, multiplication by $`H+zI` gives $`G=(H+zI)/(1-z^2)`. At $`z=i\eta` this yields

$$`\operatorname{Im}G_{11}=\frac{\eta}{1+\eta^2}.`

The two squared moduli in the first column sum to $`1/(1+\eta^2)`, in accord with Ward. Upon deleting the other site the remaining diagonal becomes $`i/\eta`, so a minor can have a large entry where the full matrix has a small one.

This calculation blocks a tempting shortcut. Proximity of normalized traces under deletion does not ensure proximity of individual entries. For that we need small off-diagonal terms and a lower bound on the diagonal in the minor identity. These will emerge together in a probabilistic argument.

## Lean · The resolvent identity without commutation

Let $`A=H-zI` and $`B=H-wI`. This lemma uses one inverse on the left and one on the right. Substituting $`X=G(z)` and $`Y=G(w)` gives the difference identity after reversing the sign. No switch in the order of matrix products is needed.
-/

theorem rDifference {n : ℕ}
    (A B X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X * A = 1)
    (hY : B * Y = 1) :
    X * (A - B) * Y = Y - X := by
  calc
    _ = X * A * Y - X * B * Y := by
      rw [mul_sub, sub_mul]
    _ = Y - X := by
      rw [hX, one_mul, mul_assoc, hY, mul_one]

/-!
# 18. The equation left by one row

## Hypotheses for the resolvent method

We first ask for a theorem with modest moment assumptions. Let $`H` be real symmetric with independent centered entries on and above the diagonal. Suppose $`\mathbb E H_{ij}^2=1/n` for $`i\ne j` and $`\mathbb E H_{ii}^2\le C/n`. For now assume

$$`\mathbb E H_{ij}^4\le C/n^2\quad (i\ne j).`

No common distribution is required. The conclusion of this chapter will be convergence in probability of $`m(z)` to the semicircle transform for each fixed $`z` in the upper half-plane.

The independence is used in a geometric way. Remove site $`i`. The discarded off-diagonal column $`h_i=(H_{ki})_{k\ne i}` has covariance $`I/n` and is independent of the entire remaining operator. The original resolvent column does not enjoy this independence. Keeping those two columns distinct is essential.

## Recovering the missing site

To find column $`i` of $`G`, solve $`(H-zI)x=e_i`. Let $`x_-` denote the coordinates off $`i`. The lower block in the ordering that places $`i` first gives $`x_-=-G^{(i)}h_i x_i`. Substitution in the first equation yields the Schur complement

$$`G_{ii}=\frac1{H_{ii}-z-h_i^*G^{(i)}h_i}.`

This denominator has imaginary part at most $`-\eta` because the minor resolvent has positive imaginary part. Even if $`h_i` vanishes, inversion is safe at fixed height.

The equation for $`x_-` also expresses every off-diagonal entry in terms of a linear form against the independent column and the common scalar $`G_{ii}`. After we have controlled that scalar, the linear form will give a bound for the other entries.

## Centering a complex quadratic form

Fix a deterministic complex matrix $`B` of order $`n-1` and abbreviate $`h=h_i`. Independence and centering give $`\mathbb E h^*Bh=\operatorname{tr}B/n`. To estimate the fluctuation, group it into terms

$$`B_{kk}(h_k^2-1/n),\quad (B_{kl}+B_{lk})h_kh_l\quad(k<l).`

Distinct terms are orthogonal in complex $`L^2`. For two off-diagonal pairs that differ, some coordinate occurs once. For a diagonal term paired with an off-diagonal term, at least one endpoint is again a singleton. Different diagonal terms are independent and centered.

The squared norms of the first group sum to at most $`Cn^{-2}\sum_k|B_{kk}|^2`. The second group contributes at most $`2n^{-2}\sum_{k\ne l}|B_{kl}|^2`. Hence the variance is bounded by $`(C+2)n^{-2}\operatorname{tr}(B^*B)`, with no reality assumption on $`B`.

## Random coefficients that can be frozen

Let $`\mathbb E_i` denote conditional expectation given the minor $`H^{(i)}`. Its entries determine the matrix $`B=G^{(i)}`. Conditional on that information the preceding calculation applies, with

$$`Z_i=h_i^*G^{(i)}h_i-m^{(i)},\qquad m^{(i)}=\frac{\operatorname{tr}G^{(i)}}n.`

We have $`\mathbb E_i Z_i=0`. Taking the trace in Ward's identity gives a conditional second moment bound

$$`\mathbb E_i|Z_i|^2\le\frac{(C+2)\operatorname{Im}m^{(i)}}{n\eta}.`

Already $`\operatorname{Im}m^{(i)}\le1/\eta` suffices at fixed height. To approach the real line, the stronger estimate with the actual trace is decisive. Control of that trace will come from an approximate equation whose error contains $`Z_i` itself. We must first see how such a feedback argument could be valid.

## Closing the scalar equation

Set $`d_i=H_{ii}-Z_i+m-m^{(i)}`. The Schur equation reads $`1=(-z-m+d_i)G_{ii}`. Average over $`i` to obtain the exact residual

$$`R:=1+zm+m^2=\frac1n\sum_i d_iG_{ii}.`

The deterministic estimate $`|G_{ii}|\le1/\eta` allows us to take absolute values before averaging. Cauchy–Schwarz bounds $`\mathbb E|Z_i|` by $`\sqrt{C+2}/(\sqrt n\,\eta)`. The corresponding diagonal bound is $`\sqrt{C/n}`, and the trace difference costs at most $`1/(n\eta)`.

It follows that $`\mathbb E|R|\le C_\eta/\sqrt n` at fixed height. We have used no independence among the different $`Z_i`. Such an assumption would be problematic because the minor used to construct one term contains most of the random variables used in another.

## The root chosen by the measure

Let $`s` be the transform of the semicircle probability density $`\rho(x)=\sqrt{(4-x^2)_+}/(2\pi)`. The even moments $`C_k` from the walk enumeration obey the Catalan recurrence, and odd moments vanish. Expanding the resolvent for $`|z|>2` gives

$$`s(z)=-\frac1z\sum_{k\ge0} C_k z^{-2k}.`

Absolute convergence justifies multiplication of series. The recurrence says $`s^2+zs+1=0`. Analytic continuation extends the identity throughout the upper half-plane, since integration against the compactly supported density gives an analytic transform there.

The other root $`t=-z-s` has imaginary part below $`-\eta`. Thus positivity selects $`s` unambiguously. Taking imaginary parts of $`-1/s=z+s` yields $`\operatorname{Im}s=|s|^2(\eta+\operatorname{Im}s)`, so in this domain $`|s|<1`.

## A global law without a moment tower

Factor the random residual as $`(m-s)(m-t)`. The imaginary parts of $`m` and $`t` have opposite signs, and $`|\operatorname{Im}t|\ge\eta`. Therefore

$$`\mathbb E|m(z)-s(z)|\le\eta^{-1}\mathbb E|R|.`

This proves convergence in mean and hence in probability for every fixed upper half-plane parameter. To see the implication for a continuous compactly supported test $`f`, replace $`f` by $`P_\eta*f`. The uniform error tends to zero as $`\eta` decreases, independently of the matrix.

For fixed $`\eta`, Fubini expresses the difference of smoothed integrals as an integral of $`f\,\operatorname{Im}(m-s)/\pi`. The displayed bound is uniform in real energy at fixed height. Its integral against $`|f|` vanishes in mean as $`n` grows. Taking the height small afterwards proves convergence for these tests.

## Tightness and a limitation of the proof

To extend convergence to bounded continuous $`f`, choose a continuous cutoff $`\chi` supported on $`[-4,4]`, equal to one on $`[-3,3]` and between zero and one. The semicircle integral of $`\chi` is one. Thus $`\int(1-\chi)d\mu_n` tends to zero in mean. This bounds the omitted tail after multiplication by $`\|f\|_\infty`.

What happens if we let $`\eta` vary in the proof? For $`0<\eta\le1`, its estimates only give

$$`\mathbb E|m-s|\le\frac{C'}{\sqrt n\,\eta^3}.`

At $`\eta=n^{-1/6}` this ceases to guarantee convergence. We paid for three bad denominators, in the quadratic form, the diagonal resolvent and the separation from the wrong root. In the interior of the spectral band, all three estimates have room for improvement.

## The stability diagram

The quadratic formula gives $`s=(-z+\sqrt{z^2-4})/2`, with the branch asymptotic to $`z` at infinity. Taking upper boundary values gives $`\operatorname{Im}s(E+i0)=\pi\rho(E)`. For any fixed $`0<\delta<2`, the continuous function $`\eta+\operatorname{Im}s` has a strictly positive minimum on $`|E|\le2-\delta`, $`0\le\eta\le1`.

Near the right endpoint the separation behaves differently. For $`|z-2|\le1`,

$$`|s-t|=|z+2|^{1/2}|z-2|^{1/2}.`

A residual that is harmless in the bulk may cause a much larger displacement here. At the limiting parameter $`z=2`, the polynomial becomes $`(m+1)^2` exactly. A displacement of size $`r` then leaves a residual of only $`r^2`. This is the deterministic origin of an edge stability problem.

## Exercise in root tracking

**Exercise.** Put $`\Delta=|s-t|>0`. If a complex number $`w` satisfies $`|w^2+zw+1|\le e`, show that the distance to the nearer root is at most both $`\sqrt e` and $`2e/\Delta`. Explain when continuity selects the root.

**Solution.** The product of the two distances is at most $`e`. The larger distance dominates the smaller, giving the square root bound. The triangle inequality also makes the larger distance at least $`\Delta/2`, giving the linear bound.

Along a continuous parameter path assume $`w,s,t` vary continuously and $`4e<\Delta^2` pointwise. A tie would force both distances to be at least $`\Delta/2`, violating the product bound. Their difference therefore retains its initial sign. This argument permits continuation through regions where the imaginary part alone would give a weak estimate.

## Lean · Summing the Schur residual

Here $`g_i` denotes a diagonal resolvent entry and $`m` its mean. Using the unnormalized identity for the mean avoids division by the dimension. The hypothesis on each coordinate comes directly from Schur elimination. The conclusion assembles all the errors into the scalar quadratic residual.
-/

theorem rSchurSum {n : ℕ} (m z : ℂ)
    (g d : Fin n → ℂ)
    (hm : ∑ i, g i = n * m)
    (h : ∀ i, (-z - m + d i) * g i = 1) :
    ∑ i, d i * g i =
      n * (1 + z * m + m ^ 2) := by
  have he (i : Fin n) :
      d i * g i = 1 + (z + m) * g i := by
    rw [← h i]
    ring
  simp only [he, Finset.sum_add_distrib,
    ← Finset.mul_sum, hm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-!
## Figure 9 · A bandwidth can erase a gap

Put equal masses at $`-1/2` and $`1/2`. The curves show the imaginary part of their transform divided by $`\pi`, for heights $`0.12` in teal and $`1` in orange.

The curvature at zero has the sign of $`3/4-\eta^2`, obtained by differentiating both rational kernels twice. Crossing $`\sqrt3/2` changes a local minimum into a local maximum. Interpreting every visible peak as one eigenvalue would make the count depend on the chosen height.
-/

/-!
# 19. Descending to a local scale

## A theorem inside the band

Retain our real Wigner hypotheses and now assume $`\sup_{n,i,j}\mathbb E|\sqrt n H_{ij}|^p<\infty` for every fixed positive integer $`p`. Take $`0<\delta<2`, $`0<\tau<1` and work on the rectangle

$$`|E|\le 2-\delta,\qquad n^{-1+\tau}\le\eta\le1.`

**Bulk theorem.** For every $`\epsilon,D>0`, with probability at least $`1-n^{-D}` for sufficiently large $`n`, throughout the rectangle one has

$$`\max_{i,j}|G_{ij}-s\delta_{ij}|\le\frac{n^\epsilon}{\sqrt{n\eta}}.`

Here $`\delta_{ij}` is the Kronecker symbol. The same estimate then holds for $`|m-s|` by averaging. The trace actually admits a better bound. We first prove the displayed theorem using a single column at a time, following the continuity strategy in the local law lectures of Benaych-Georges and Knowles.

## The cost of a union

For random $`X` and nonnegative $`Y` write $`X\prec Y` if for every $`\epsilon,D>0` the probability of $`|X|>n^\epsilon Y` is at most $`n^{-D}` for sufficiently large $`n`. Uniformity over parameters means the threshold for $`n` works for all their allowed values.

If there are at most $`n^a` choices, use exponent $`D+a` for each event. A union bound then gives the same estimate simultaneously over the choices. For a product of two such estimates allocate half the desired $`\epsilon` to each factor and increase $`D` by one.

A convenient sufficient condition when $`Y` is deterministic is

$$`\mathbb E|X|^{2p}\le C_pY^{2p}`

for every positive integer $`p`. Markov's inequality costs $`C_p n^{-2p\epsilon}`. Choose $`p` before sending $`n` to infinity. Conditional versions allow random scales measurable with respect to the conditioning information.

## A dimension-free linear estimate

Let $`x_k` be independent centered real variables with uniformly bounded moments of every fixed order. For complex coefficients $`a_k` we claim

$$`\left\|\sum_k a_kx_k\right\|_{2p}\le C_p\|a\|_2.`

The left norm is in probability, the right in Euclidean space. Expand the $`p`th power and its conjugate. Record which of the $`2p` positions share an index. If a block has size one, the expectation vanishes. Otherwise all moments in the product are bounded by constants depending only on $`p` and the moment bounds.

For block sizes $`r_1,\ldots,r_b`, drop the distinctness restriction after taking absolute values. The coefficient sum is at most $`\prod_j\sum_k|a_k|^{r_j}\le\|a\|_2^{2p}` because every $`r_j\ge2`. The number of partitions depends only on $`p`. Taking roots proves the claim.

## Separating the two ends of a pair

To estimate $`Q=\sum_{k\ne l}B_{kl}x_kx_l`, choose a random subset $`S` independently of the variables by fair coin flips. Write $`Q_S` for the sum restricted to $`k\in S`, $`l\notin S`. Every ordered pair survives with probability one quarter, hence $`Q=4\mathbb E_S Q_S`.

For fixed $`S`, condition on the outside variables. The coefficients of the inside linear form are $`b_k=\sum_{l\notin S}B_{kl}x_l`. Apply the linear estimate, then the triangle inequality in $`L^p` to the sum of squares:

$$`\|Q_S\|_{2p}^2\le C_p^2\sum_{k\in S}\|b_k\|_{2p}^2.`

A second linear estimate bounds the right side by $`C_p^4\sum_{k,l}|B_{kl}|^2`. Averaging over the auxiliary subset gives the same norm bound for $`Q` with a factor four before squaring.

## What the probability estimates actually give

The diagonal fluctuation is a linear form in the independent centered variables $`x_k^2-\mathbb Ex_k^2`, which also satisfy the moment bounds. Combining the two estimates for $`x=\sqrt n\,h_i` and freezing the minor, we get

$$`Z_i\prec\sqrt{\frac{\operatorname{Im}m^{(i)}}{n\eta}}.`

Here Ward converts the squared sum of the coefficients into a trace. Similarly, for $`j\ne i` the linear estimate on row $`j` of the minor gives

$$`|(G^{(i)}h_i)_j|\prec\sqrt{\frac{\operatorname{Im}G^{(i)}_{jj}}{n\eta}}.`

Both bounds hold with the random quantities shown, before any assertion that they are small. In particular, we have avoided conditioning on an event involving the entire matrix, which could destroy the independence required by the argument. We may now restrict the resulting inequalities to any favorable event.

## A deterministic improvement step

Choose $`\alpha>0` with $`\alpha<\tau/4`, and abbreviate $`q=n^\alpha/\sqrt{n\eta}`. At a given parameter assume both preceding estimates hold with the factor $`n^\alpha`, and $`|H_{ii}|\le n^{\alpha-1/2}` for all $`i`. Suppose temporarily that $`\max_i |G_{ii}|\le 2`.

The minor trace bound gives $`|m^{(i)}|\le 2+1/(n\eta)`. Hence $`|Z_i|\le 2q` and $`|d_i|\le4q` for large $`n`. The residual identity gives $`|R|\le8q`. Since the wrong root has imaginary part uniformly below zero on the bulk rectangle, we conclude

$$`|m-s|\le C_\delta q.`

Finally $`G_{ii}^{-1}-s^{-1}=s-m+d_i`. Multiplying by $`sG_{ii}` proves $`|G_{ii}-s|\le C'_\delta q`. In particular, all the diagonals now have modulus at most $`3/2` for sufficiently large $`n`.

## Starting and continuing the estimate

Discretize each side of the rectangle with spacing at most $`n^{-4}`, including both endpoints, using $`O(n^4)` points on each axis. The preceding probability bounds and the entry moments give the hypotheses on the errors simultaneously on the mesh, except on an event of probability at most $`n^{-D}` for any prescribed $`D` and large $`n`.

Start at height one. The operator norm bound gives the preliminary diagonal estimate. The improvement step makes it at most $`3/2`. At the next lower mesh point on the same vertical line the change in any entry is bounded by

$$`n^{-4}(n^{-1+\tau})^{-2}\le n^{-2}.`

Thus the preliminary bound holds again. Induction down every vertical line proves diagonal control on the entire mesh. The errors do not accumulate because the improvement step uses the same absolute threshold each time.

## Off-diagonal entries from linear forms

A diagonal bound for the full matrix gives no immediate bound for every minor diagonal. Instead, repeat the argument with one index already removed. For a matrix with index set $`J` of size $`n-1`, normalize its trace by $`n` as before. The averaged Schur identity is now

$$`1+zm^{(i)}+(m^{(i)})^2=\frac1n+\frac1n\sum_{j\in J}d_j^{(i)}G^{(i)}_{jj}.`

The errors are defined using double minors. The new term $`1/n` is smaller than $`q`. All estimates and the induction therefore persist after increasing constants and including these polynomially many choices in the union bound.

Consequently every minor diagonal is bounded by two on the mesh. The linear form estimate and $`G_{ji}=-G_{ii}(G^{(i)}h_i)_j` give $`|G_{ji}|\le 2\sqrt2\,q` for $`j\ne i` there.

## Removing the mesh

The transform $`s` satisfies the same Lipschitz estimate as $`m` by integration against a probability measure. For a parameter and a nearest mesh point the difference of $`G_{ij}-s\delta_{ij}` is therefore at most $`4n^{-2}`. Their heights differ by a relative error tending uniformly to zero.

Choose $`\alpha<\min(\epsilon/2,\tau/4)`. The mesh estimate, multiplied by a fixed constant and enlarged by the interpolation error, fits within the claimed $`n^\epsilon/\sqrt{n\eta}` for sufficiently large $`n`. This completes the bulk theorem.

More generally, the same proof treats minors with up to any fixed $`b` deleted indices. The missing mass in the scalar equation is at most $`(b+1)/n` when we include the extra minors needed for linear forms. The number of index sets grows polynomially for fixed $`b`, a qualification needed in moment expansions.

## Exercise at a random energy

**Exercise.** Fix a compact interval $`K` inside $`(-2,2)` and $`0<\tau<1`. Show that, with failure probability below any prescribed inverse power of $`n` for large $`n`, every eigenvector of unit norm with eigenvalue in $`K` satisfies

$$`\|u\|_\infty^2\le 2n^{-1+\tau}.`

**Solution.** Use the simultaneous diagonal estimate at height $`\eta=n^{-1+\tau}`, with $`\epsilon<\tau/2`. Since $`|s|<1`, every relevant diagonal has imaginary part at most two. At $`E=\lambda` the eigenvector contributes $`|u(i)|^2/\eta` to $`\operatorname{Im}G_{ii}`. All other terms are nonnegative. The spectral basis may be chosen to contain $`u` even for a multiple eigenvalue.

The energy is random, while the event already covers every energy in $`K`. A probability bound merely pointwise in deterministic $`E` would leave a quantifier gap.

## Lean · A deterministic descent on a mesh

Let $`x_j` be the maximum absolute diagonal entry at the $`j`th descending height. Initialization, continuity and the improvement step are explicit hypotheses. The induction proves that the stronger estimate persists at every later height. All random events enter before this argument, through simultaneous control of the hypotheses.
-/

theorem rDescent (x : ℕ → ℝ)
    (start : x 0 ≤ 1)
    (step : ∀ j, x (j + 1) ≤ x j + 1/2)
    (gain : ∀ j, x j ≤ 2 → x j ≤ 3/2) :
    ∀ j, x j ≤ 3/2 := by
  intro j
  induction j with
  | zero => linarith
  | succ j ih =>
    apply gain
    linarith [step j]

/-!
# 20. How the trace gains precision

## A second target for the same matrix

Fix a deterministic sequence of points in the bulk rectangle. Set $`\psi=(n\eta)^{-1/2}`. Under the all-moments assumptions we shall prove, for every $`\epsilon>0` and sufficiently large $`n`,

$$`\|m-s\|_{L^2}\le n^\epsilon\psi^2.`

The constants are uniform over the rectangle. This estimate concerns each point separately. A second moment at this scale by itself cannot pay for the large union bound used to control a continuum.

The diagonal estimate gives only order $`\psi` before small powers of $`n`. The extra gain comes from centering relative to different minors. We shall keep track of which random variables are visible to which conditional expectations. This two-index proof captures a mechanism of fluctuation averaging without the extensive bookkeeping required to prove bounds for arbitrarily high moments.

## What may be averaged directly

Let $`\langle a\rangle=n^{-1}\sum_i a_i`. The residual identity becomes

$$`R=s\langle d\rangle+\langle d_i(G_{ii}-s)\rangle.`

The second term has size $`\prec\psi^2` since each factor is $`\prec\psi`, simultaneously in the index. In $`\langle d\rangle`, each minor trace difference costs at most $`\psi^2`. The independent centered diagonal entries have an average with second moment at most $`C/n^2`, by summing variances. Its $`L^2` norm therefore fits the target since $`\eta\le1`.

This leaves $`\langle Z\rangle`. The $`Z_i` individually have conditional expectation zero, but they interact through shared entries and shared minors. Even for $`n=2` with zero diagonal one finds $`Z_1=Z_2=-(H_{12}^2-1/2)/z`. Any proof treating the two as generally independent loses the structure at issue.

## Converting probability control into moments

We will use a small integrability observation repeatedly. Suppose $`X\prec a`, where $`n^{-b}\le a\le n^b` is deterministic, and $`\|X\|_{2p}\le C n^B` for a fixed $`p\ge1`. On $`|X|\le n^\gamma a` the contribution to $`\mathbb E|X|^p` is at most $`(n^\gamma a)^p`. Cauchy–Schwarz bounds the complement by

$$`C^p n^{Bp} n^{-D/2}.`

Taking $`D` sufficiently large yields $`\|X\|_p\le n^\epsilon a` for any $`\epsilon>\gamma>0` and sufficiently large $`n`.

All raw expressions used below have such polynomial moment bounds. Every resolvent entry is at most $`n` in modulus. Every entry of $`H` has bounded moments of every fixed order. Products of fixed degree and sums over a fixed number of indices preserve polynomial moment growth by Hölder's inequality and the triangle inequality.

## Conditional projections

Write $`Q_i=1-\mathbb E_i` for the operation of subtracting expectation over row and column $`i`, keeping the minor fixed. This is an orthogonal projection in $`L^2`, hence a contraction. With $`V_i=h_i^*G^{(i)}h_i` we have $`Z_i=Q_iV_i`.

For distinct $`i,j` form $`V_i^{(j)}` by deleting the coordinate $`j` from $`h_i` and using the double minor $`G^{(ij)}`. Set

$$`Z_i^{(j)}=Q_i V_i^{(j)}.`

Both the raw form and its conditional mean are measurable with respect to $`H^{(j)}`. Indeed the mean is $`\operatorname{tr}G^{(ij)}/n`, which uses neither row. We have thus constructed a variable centered in $`i` and completely independent of the discarded row $`j`. It will serve as a reference against which to measure the dependence of $`Z_i` on $`j`.

## A covariance with two subtractions

Orthogonality to functions of $`H^{(j)}` gives $`\mathbb E Z_i^{(j)}\overline{Z_j}=0`. The symmetric cross term also vanishes. Moreover $`Z_j^{(i)}` is centered in $`j` while $`Z_i^{(j)}` ignores row $`j`. Therefore, writing $`D_{ij}=Z_i-Z_i^{(j)}`, we obtain

$$`\mathbb E Z_i\overline{Z_j}=\mathbb E D_{ij}\overline{D_{ji}}.`

A single subtraction would pair a small difference with an original fluctuation. Two subtractions put a small difference on both sides. The last cancellation is what makes the second subtraction legitimate.

By contraction, $`\|D_{ij}\|_2\le\|V_i-V_i^{(j)}\|_2`. The question is now deterministic in form. How does one more site change a quadratic resolvent measurement? The answer must account for the altered coefficients as well as for the removed coordinate.

## Completing a complex square

Let $`u=(H_{ki})_{k\ne i,j}` and $`v=(H_{kj})_{k\ne i,j}`, and put $`B=G^{(ij)}`. The block inverse in the minor with $`i` removed has $`jj` entry $`g=G_{jj}^{(i)}`, lower left block $`-gBv`, and lower right block $`B+gBvv^TB`.

Since $`H` is real symmetric, $`B` is complex symmetric. Expanding the form on $`(H_{ji},u)` and subtracting $`u^TBu` gives the exact identity

$$`V_i-V_i^{(j)}=g(H_{ji}-u^TBv)^2.`

The square here is an ordinary complex square. Conjugating one factor would generally change the answer, since the resolvent at nonreal $`z` is not Hermitian. Taking the modulus afterwards gives $`|g|\,|H_{ji}-u^TBv|^2`, which is the useful expression for estimates.

## Estimating the new interaction

Conditional on the double minor, $`u` and $`v` are independent centered vectors with independent coordinates of variance $`1/n`. Apply the linear moment bound first in $`u` and then in $`v`, just as for the previously separated quadratic form. Ward gives

$$`u^TBv\prec\sqrt{\frac{\operatorname{Im}m^{(ij)}}{n\eta}}\prec\psi.`

The last step uses the bounded trace of the double minor on the good event. The bulk theorem for minors gives $`|g|\prec1`, and $`H_{ji}\prec n^{-1/2}\le\psi` in the sense of domination. Thus $`V_i-V_i^{(j)}\prec\psi^2`.

The integrability observation now gives $`\|D_{ij}\|_2\le n^\gamma\psi^2` for every fixed $`\gamma>0` and large $`n`. Likewise $`\|Z_i\|_2\le n^\gamma\psi`. These estimates are uniform in the pair of labels and in the deterministic choice of spectral parameter.

## Summing the covariances

Expand the squared norm of $`\langle Z\rangle`. The $`n` terms with identical indices cost at most $`n^{2\gamma}\psi^2/n` after normalization. Each of the other covariances is bounded by $`n^{2\gamma}\psi^4` by the two subtractions and Cauchy–Schwarz. Consequently

$$`\|\langle Z\rangle\|_2^2\le n^{2\gamma}(\psi^2/n+\psi^4).`

Since $`1/n\le\psi^2`, the square root is at most $`\sqrt2\, n^\gamma\psi^2`. Combining with the directly averaged estimates, including the conversion to moments for the product term, gives $`\|R\|_2\le C n^\gamma\psi^2`.

The deterministic separation of $`m` from the wrong root in the bulk converts this into the desired bound for $`m-s` by choosing $`\gamma<\epsilon`. The proof costs only second moments of the centered average but uses high moments to control its ingredients.

## The stronger theorem we will use

**External input.** Theorem 2.6 in the lectures of Benaych-Georges and Knowles gives, for our all-moments Wigner model, the following estimates on $`|E|\le L`, $`n^{-1+\tau}\le\eta\le L` for fixed $`L>1` and $`0<\tau<1`:

$$`m-s\prec\frac1{n\eta},\qquad G_{ij}-s\delta_{ij}\prec\Psi,`

$$`\Psi=\sqrt{\frac{\operatorname{Im}s}{n\eta}}+\frac1{n\eta}.`

The bounds hold simultaneously by discretization. In particular, the trace estimate now has arbitrary polynomial control of the exceptional probability. The entry estimate also improves when the limiting density is small.

This extension entails two extra difficulties. Higher moments of the centered sum involve many different deleted indices. Near a spectral edge the quadratic equation loses linear stability, requiring the size of the fluctuations and the separation of roots to be tracked together.

## Exercise on a weighted trace

**Exercise.** Let $`a_i` be deterministic complex numbers with $`|a_i|\le1`. In the bulk, prove an $`L^2` bound of $`n^\epsilon\psi^2` for

$$`\frac1n\sum_i a_i(G_{ii}-s).`

**Solution.** Use $`G_{ii}-s=sG_{ii}(m-s-d_i)`, obtained by subtracting reciprocals. Replace $`G_{ii}` on the right by $`s`. The replacement error is a product of two terms of size $`\prec\psi`, so its weighted average has $`L^2` norm at most $`n^\gamma\psi^2` by the integrability argument.

The remaining $`m-s` term uses the proved trace estimate. For $`\langle a_i d_i\rangle`, deterministic weights preserve the variance estimate of the diagonal average and the absolute minor bound. In the covariance expansion every term has an extra factor $`a_i\bar a_j` of modulus at most one. The same estimates apply. Absorb fixed constants by taking $`\gamma<\epsilon`.

## Lean · Two subtractions on a finite sample space

Use $`x,y` for the two original fluctuations and $`u,v` for their versions with one more deletion. Absorb the weights and conjugation into the second factors. The three vanishing sums isolate exactly the cancellations supplied by conditional centering. The algebra then preserves the original covariance.
-/

theorem rCovariance {n : ℕ}
    (x y u v : Fin n → ℂ)
    (hx : ∑ i, x i * v i = 0)
    (hy : ∑ i, u i * y i = 0)
    (hu : ∑ i, u i * v i = 0) :
    ∑ i, (x i - u i) * (y i - v i) =
      ∑ i, x i * y i := by
  simp only [sub_mul, mul_sub,
    Finset.sum_sub_distrib, hx, hy, hu,
    sub_zero]

/-!
## Figure 10 · What averaging can gain

Against $`a` where $`\eta=n^{-a}`, the vertical coordinate shows the power of $`n` in the bulk error scale. Teal is the entry scale $`(n\eta)^{-1/2}` and orange is the averaged scale $`(n\eta)^{-1}`.

The graph omits arbitrarily small exponent losses. At $`a=1/2` the two powers are $`-1/4` and $`-1/2`. Both lines reach zero at one. Extrapolation to that endpoint does not provide a vanishing error at one spacing.
-/

/-!
# 21. Counting eigenvalues by a contour

## The price of integrating along a line

Suppose $`[a,b]\subset[-4,4]`. Our goal is an error of size $`\prec1` in the number of eigenvalues predicted by the semicircle, uniformly in both endpoints. We start from the cited strong local law. At a small height $`h` we can express a smoothed count difference using

$$`\frac n\pi\operatorname{Im}\int_a^b(m-s)(E+ih)\,dE.`

Estimating the integrand directly gives an error of order $`(b-a)/h` up to small powers of $`n`. This is costly for macroscopic intervals. Yet the approximation of a sharp interval by a smeared one improves as $`h` decreases.

Analyticity offers a way to use several heights at once. We move most of the integration path far from the real axis, retaining the small resolution only near the two discontinuities of the indicator function.

## Lift the center of the path

Set $`h=n^{-1+\tau}` with $`0<\tau<1` fixed for the moment. The analytic function $`F=m-s` integrates to zero around the rectangle with corners $`a+ih,b+ih,b+i,a+i`. On the event where $`|F(E+iy)|\le n^\gamma/(ny)` uniformly, the triangle inequality gives

$$`n\left|\int_a^b F(E+ih)\,dE\right|\le n^\gamma(8+2\log(1/h)).`

The horizontal segment at height one contributes at most eight before the factor $`n^\gamma`. Each vertical segment costs the integral of $`1/y`. The same event handles every pair of endpoints, including coincident endpoints where the integral vanishes.

Taking imaginary parts controls the discrepancy of the two smoothed counts. It remains to compare each smoothed count separately with its sharp version. The local law supplies the crude density estimate needed for this comparison.

## Paying for the two endpoints

For $`x` off the endpoints put $`d(x)=\min(|x-a|,|x-b|)`. A shift shorter than $`d(x)` cannot change membership in $`[a,b]`. The Cauchy tail bound therefore gives

$$`|P_h*\mathbf1_{[a,b]}(x)-\mathbf1_{[a,b]}(x)|\le\min(1,2h/d(x)).`

At an endpoint we take the bound one. For either measure $`\nu=\mu_n` or $`\rho(x)\,dx`, every window of radius $`r\in[h,1]` centered at either endpoint has mass at most $`4r` on the local law event with $`\gamma<\tau`. Indeed $`\operatorname{Im}m\le |s|+n^{\gamma-\tau}\le2` and the earlier crowding inequality applies.

For $`r\ge1` the mass bound follows from unit total mass. This argument handles the jumps of the indicator directly, including an endpoint chosen to coincide with an eigenvalue.

## Summing the boundary layers

The set $`d\le h` has mass at most $`8h` for either measure. On $`2^kh<d\le2^{k+1}h` the pointwise error is at most $`2^{1-k}`, and the mass is at most $`8\cdot2^{k+1}h`. Each layer thus costs at most $`32h` in integrated error. Stop once the outer radius reaches one, since the remaining tail costs at most $`2h` altogether.

Multiplying by $`n`, the smoothing cost at both measures is bounded by a constant times

$$`nh(1+\log(1/h)).`

For any requested $`\epsilon>0` take $`0<\gamma<\tau<\min(1,\epsilon/2)`. The contour bound and the smoothing cost together are then below $`n^\epsilon` for large $`n`. We have proved the claimed count estimate on $`[-4,4]` using only the strong local law as probabilistic input.

## A finite interval covers the tails

The semicircle puts all its mass in $`[-4,4]`. Our estimate there shows that at most $`\prec1` eigenvalues lie outside. For any other interval, intersect it first with this fixed box. The discarded portion contains at most that many points. Endpoint choices can be handled by the same smoothing proof or by applying the count bound to singletons.

Write $`F_n,F_{\rm sc}` for the two cumulative distribution functions. We have shown

$$`n\sup_x|F_n(x)-F_{\rm sc}(x)|\prec1.`

As a check, an empirical distribution always has a jump of size at least $`1/n`, while $`F_{\rm sc}` is continuous. At least one of the deviations just before and at such a jump must reach $`1/(2n)` in absolute value. Hence the power of $`n` here cannot be improved uniformly.

## From counts to bulk locations

Order the eigenvalues increasingly and define $`\gamma_j` by $`F_{\rm sc}(\gamma_j)=(j-1/2)/n`. At $`\lambda_j` the empirical cumulative distribution reaches at least $`j/n`, while its left limit is at most $`(j-1)/n`. Continuity of $`F_{\rm sc}` and the count estimate imply simultaneously

$$`|F_{\rm sc}(\lambda_j)-F_{\rm sc}(\gamma_j)|\prec n^{-1}.`

For $`\alpha n\le j\le(1-\alpha)n` with fixed $`0<\alpha<1/2`, both points lie in the closed interval of semicircle quantiles from $`\alpha/2` to $`1-\alpha/2` with overwhelming probability. Here and below that means failure probability bounded by any prescribed inverse power for large $`n`.

On this compact interval the density has a positive lower bound. The mean value theorem gives $`|\lambda_j-\gamma_j|\prec n^{-1}` uniformly for these bulk indices, a form of eigenvalue rigidity.

## The edge needs more evidence

Near $`-2` the density is comparable to $`\sqrt{x+2}`, so $`F_{\rm sc}(-2+r)` is comparable to $`r^{3/2}` for $`0<r\le1`. Thus $`\gamma_j+2` has order $`(j/n)^{2/3}` for $`j\le n/2`, extending by bounded comparison away from the endpoint.

One rogue point at $`-100` changes every count by at most one if it replaces the smallest quantile. The count theorem allows it. To bound the most extreme eigenvalues one needs additional control outside the band.

**External input.** Theorem 2.9 of Benaych-Georges and Knowles gives, in our all-moments Wigner setting, with $`j_*=\min(j,n+1-j)`,

$$`|\lambda_j-\gamma_j|\prec n^{-2/3}j_*^{-1/3}.`

The factor $`j_*^{-1/3}` matches the reciprocal density effect as one passes from edge to bulk. We will use the resulting confinement to $`[-2-o(1),2+o(1)]`.

## Participation in the whole matrix

With overwhelming probability all eigenvalues now lie in $`[-3,3]`. The cited strong local law gives bounded imaginary parts of all diagonal entries simultaneously there at height $`n^{-1+\tau}`. Applying the argument of the random energy exercise and then choosing $`\tau` arbitrarily small gives $`\max_j\|u_j\|_\infty^2\prec 1/n`.

For a unit vector $`u` define its inverse participation ratio $`P(u)=\sum_k|u(k)|^4`. Cauchy–Schwarz gives the lower bound and direct comparison the upper bound in

$$`1/n\le P(u)\le\|u\|_\infty^2.`

Thus each eigenvector participates on order $`n` coordinates up to small powers. For instance, if a coordinate set $`S` carries at least half its squared mass, then $`|S|\ge1/(4P(u))` by another Cauchy–Schwarz inequality. This conclusion applies even to sets chosen after inspecting the vector.

## Exercise on smoothed statistics

**Exercise.** For a continuously differentiable compactly supported real function $`f`, bound the centered statistic $`\sum_j f(\lambda_j)-n\int f\rho` using only count control. What happens to the bound for $`f((x-E)/r)` as $`r` shrinks?

**Solution.** Write $`f(x)=-\int_x^\infty f'(t)\,dt`. Absolute integrability permits Fubini against both probability measures. The centered statistic becomes

$$`-n\int f'(t)(F_n-F_{\rm sc})(t)\,dt.`

Its absolute value is at most $`n\|F_n-F_{\rm sc}\|_\infty\int |f'|`. For $`r>0` the factor $`1/r` from the derivative of the rescaled test cancels the Jacobian $`r`. Thus the estimate $`\prec1` for fixed $`f` holds simultaneously at all locations and all positive scales.

When the deterministic predicted count itself has order one, this bound permits errors comparable to the signal. It cannot determine a microscopic limiting distribution.

## Two spectra with different gaps

Take even $`n`. Compare the deterministic spectrum $`\{\gamma_j\}` with the spectrum obtained by moving $`\gamma_{2k}` to $`\gamma_{2k-1}` for every $`k`. Both obey the count bound with a numerical constant. Indeed each pair merely shifts a single jump across an interval disjoint from the other pairs' shifts.

Both also obey the rigidity scale. For adjacent quantiles the mass between them is $`1/n`, and the density throughout that interval is bounded below by a constant times $`(j_*/n)^{1/3}` by the endpoint estimates. Their separation is therefore at most

$$`C n^{-2/3}j_*^{-1/3}.`

In the middle of the spectrum the original gaps multiplied by $`n` stay bounded below by $`\pi`, since $`\rho\le1/\pi`. In the paired spectrum half the gaps vanish. Rigidity localizes individual levels while leaving a separate problem for the joint distribution of their spacings.

## Lean · Measuring the price of a jump

At an atom, compare the empirical cumulative distribution on its two sides to the same value of a continuous target. This elementary alternative proves the obstruction used in the count theorem. Even an optimizer allowed to choose the target value freely must pay half the jump on at least one side.
-/

theorem rJump (a b t d : ℝ)
    (h : d ≤ b - a) :
    d / 2 ≤ t - a ∨ d / 2 ≤ b - t := by
  by_cases p : d / 2 ≤ t - a
  · exact Or.inl p
  · right
    have q : t - a < d / 2 := lt_of_not_ge p
    have e : b - a = (t - a) + (b - t) := by
      ring
    linarith

/-!
# 22. Deterministic directions and outliers

## A question about quantifiers

Given deterministic unit vectors $`v,w`, possibly depending on dimension, an isotropic law estimates $`v^*(G-sI)w`. Entrywise control alone gives the maximum error times $`\|v\|_1\|w\|_1`, which can lose a factor $`n`. Cancellation among coordinates becomes a probabilistic question.

In the opposite direction, simultaneously optimizing over every unit vector would ask for operator norm control. At an eigenvalue $`\lambda` with normalized eigenvector $`u` we have

$$`u^*G(\lambda+i\eta)u=i/\eta.`

This grows far beyond $`|s|\le1`. Uniform probability estimates for each predetermined pair allow polynomial lists of tests, yet the maximizing direction is an entirely different object.

Knowles and Yin developed isotropic resolvent estimates to analyze finite-rank deformations. We prove a version under an extra symmetry and carry it through to the location and alignment of an isolated eigenvalue.

## Random signs rotate coordinates

In this chapter assume the off-diagonal entries of our all-moments real Wigner matrix have distributions symmetric about zero. For independent fair signs $`\sigma_i`, independent of $`H`, let $`D` be the diagonal matrix of signs. Conditional on any realized signs, $`DHD` has the same distribution as $`H` by independence and symmetry.

The inverse transforms by conjugation. For fixed complex unit vectors $`v,w` we can therefore study

$$`v^*D(G-sI)Dw.`

Its diagonal contribution equals $`\sum_i\bar v_iw_i(G_{ii}-s)`, bounded by the maximum diagonal error since $`\sum_i|v_i w_i|\le1`. All off-diagonal terms each carry two distinct signs.

This device needs no symmetry assumption on the diagonal entries, which are unchanged by conjugation. It applies equally to a fixed coordinate vector and to a vector spread across all coordinates.

## An isotropic estimate in the symmetric model

Freeze $`H` and use the separated quadratic form estimate for the signs with coefficients $`B_{ij}=\bar v_i G_{ij}w_j` for $`i\ne j`, zero otherwise. The squared coefficient sum satisfies

$$`\sum_{i,j}|B_{ij}|^2\le\max_{i\ne j}|G_{ij}|^2,`

because the two sums of squared vector coordinates are one. The off-diagonal contribution is thus dominated by the maximum off-diagonal resolvent entry. Using the strong local law, then the equality in distribution, proves

$$`v^*(G-sI)w\prec\Psi.`

As before, a polynomial mesh gives simultaneous estimates over the spectral rectangle for a fixed pair. Indeed both transforms are Lipschitz there with polynomial constant, and the error scale is bounded below by $`1/(nL)` and varies by a negligible amount on a sufficiently fine mesh. This proof uses the extra sign symmetry at exactly one step.

## Real parameters beyond the spectrum

For unit $`v` define $`f_n(x)=v^*(H-xI)^{-1}v` on a fixed interval $`J=[2+c,L]`, $`c>0`. With overwhelming probability the top eigenvalue is below $`2+c/2` by rigidity. Then the difference identity shows, uniformly for $`x\in J`,

$$`|f_n(x)-v^*G(x+i\eta)v|\le 4\eta/c^2.`

The same bound holds for $`s` by its integral. At $`\eta=n^{-1/2}` the isotropic estimate tends to zero uniformly on $`J`, since $`\operatorname{Im}s\le1`. Consequently $`f_n` converges uniformly in probability to the real branch $`s(x)` on $`J`.

This passage to real parameters needs confinement. A single exceptional eigenvalue could introduce a pole at an unanticipated point of $`J` while contributing negligible mass to the limiting distribution. We used the external rigidity theorem to avoid precisely this obstruction.

## A scalar equation for a rank one perturbation

Add a positive perturbation $`A=H+\theta vv^*` with fixed $`\theta>0`. If $`x>\lambda_{\max}(H)`, an eigenvector $`u` of $`A` with eigenvalue $`x` must satisfy $`u=-\theta G(x)v(v^*u)`. The overlap $`v^*u` cannot vanish. Multiplication by $`v^*` gives

$$`1+\theta f_n(x)=0.`

Conversely, a root produces an eigenvector $`G(x)v` by substitution. Since $`f_n'(x)=v^*G(x)^2v>0`, there is at most one root above the original spectrum. In particular, such an eigenvalue must be the new maximum.

The derivative also identifies the normalization of this eigenvector. At a real root, $`\|G(x)v\|^2=f_n'(x)`, so the unit eigenvector has squared overlap $`1/(\theta^2 f_n'(x))`. Location and alignment are encoded by the same function.

## The threshold and the physical root

For $`x>2` the semicircle transform is $`s(x)=(-x+\sqrt{x^2-4})/2`. It increases continuously from $`-1` to zero, as also follows from its integral. Therefore $`s(x)=-1/\theta` has a solution precisely when $`\theta>1`. Substitution into the scalar quadratic gives

$$`x_\theta=\theta+\theta^{-1}.`

This formula itself exceeds two even for $`0<\theta<1`. In that range the root $`-1/\theta` lies below $`-1`, so it belongs to the other branch of the quadratic. Forgetting the interval of possible values makes the threshold disappear.

For example, both $`\theta=2` and $`\theta=1/2` give the algebraic candidate $`5/2`. At $`5/2` the two roots are $`-1/2` and $`-2`. Only the first is the transform of the semicircle measure there, so only the larger perturbation has a separated limiting eigenvalue.

## Proving convergence of the largest eigenvalue

For $`\theta>1`, choose points on either side of $`x_\theta` arbitrarily close to it and still above two. The deterministic function $`1+\theta s` has strictly opposite signs there. By confinement and convergence of $`f_n`, with probability tending to one both points exceed the original spectrum and the random signs agree with the limiting signs. Continuity and uniqueness trap the new maximum between them.

For $`0<\theta\le1`, fix $`c>0`. The limit $`1+\theta s(2+c)` is strictly positive. With high probability the same holds for the random function, which is increasing above the spectrum. No root can then occur above $`2+c`.

The Rayleigh quotient gives $`\lambda_{\max}(A)\ge\lambda_{\max}(H)`, which tends to two. Together these bounds prove

$$`\lambda_{\max}(A)\ \longrightarrow\ \begin{cases}2&\theta\le1,\\x_\theta&\theta>1\end{cases}`

in probability for fixed positive $`\theta`.

## Alignment of the detached state

Assume $`\theta>1`. On a closed interval around $`x_\theta` strictly above two, $`f_n''` is uniformly bounded with high probability because it is twice a resolvent cube tested against $`v`. The bound depends only on the gap to the original spectrum. The same holds for $`s''`.

At the center, replace derivatives by a forward difference of fixed step $`h` inside this interval. The two errors are $`O(h)` by Taylor's theorem. Convergence of function values followed by $`h\downarrow0` proves $`f_n'(x_\theta)\to s'(x_\theta)` in probability. The second derivative bound transfers the result to the random root.

Differentiate $`s(x_\theta)=-1/\theta` with respect to $`\theta`. It gives $`s'(x_\theta)=1/(\theta^2-1)`. The normalization formula therefore yields

$$`|v^*u|^2\ \longrightarrow\ 1-\theta^{-2}.`

A separated state retains only a fraction of the original direction at finite signal strength.

## Exercise at and below the threshold

**Exercise.** Prove that any unit top eigenvector has squared overlap tending to zero in probability for fixed $`0<\theta\le1`. Avoid taking derivatives at the spectral edge.

**Solution.** Let $`L_n(t)` be the largest eigenvalue of $`H+tvv^*`. Evaluate the Rayleigh quotient at a top eigenvector for $`\theta`, but with parameter $`\theta+h`, $`h>0`. This gives

$$`|v^*u|^2\le\frac{L_n(\theta+h)-L_n(\theta)}h.`

For $`\theta<1` choose $`h` so that $`\theta+h\le1`. Both eigenvalues converge in probability to two, and their difference divided by fixed $`h` tends to zero.

At $`\theta=1` the quotient tends to $`((1+h)+(1+h)^{-1}-2)/h=h/(1+h)`. Given any positive tolerance, choose $`h` so this limit lies below half the tolerance. Convergence in probability of the quotient proves the claim, uniformly over choices within the top eigenspace.

## Why a critical window appears

For $`\theta=1+d` with $`d>0` the deterministic displacement from the edge is exactly

$$`x_\theta-2=\frac{d^2}{1+d}.`

Balancing this against the edge scale $`n^{-2/3}` suggests $`d` of order $`n^{-1/3}`. The limiting overlap formula likewise behaves as $`2d+O(d^2)`. These balances predict a regime where the separated state interacts with individual edge levels.

Our fixed-parameter proof cannot be applied with $`d=n^{-1/3}`. Its passage to the real axis used a fixed positive distance $`c` and paid a factor $`c^{-2}`. The derivative argument spent yet another power of the inverse distance. Neither estimate is uniform at the proposed scale.

The calculation illustrates a distinction between detecting a transition and determining its fluctuations. The former used a resolvent away from the support. The latter requires control where poles and branch points approach one another.

## Lean · The critical secant estimate

At the threshold the limiting top eigenvalue is two. For a positive increase $`h`, let $`U` bound the new top value and let $`b` be the squared overlap. These two inequalities formalize the limiting Rayleigh comparison, including its exact dependence on $`h`.
-/

theorem rSecant (h U b : ℝ) (p : 0 < h)
    (ray : 2 + h * b ≤ U)
    (cap : U ≤ 1 + h + 1 / (1 + h)) :
    b ≤ h / (1 + h) := by
  have d : 0 < 1 + h := by linarith
  have e : 1 + h + 1 / (1 + h) =
      2 + h * (h / (1 + h)) := by
    field_simp
    ring
  rw [e] at cap
  apply le_of_mul_le_mul_left _ p
  linarith

/-!
## Figure 11 · Two kinds of recovery

For the additive rank-one deformation, teal shows the limiting squared overlap and orange shows the excess of the limiting top eigenvalue above two. The horizontal variable is the positive spike strength $`\theta`.

Above one the quantities are $`1-\theta^{-2}` and $`\theta+\theta^{-1}-2`. The first begins linearly and the second quadratically. Near threshold eigenvector recovery and the distance of the outlier from the spectral edge respond at different orders to the same increase in signal.
-/

/-!
# 23. When each site sees a different law

## Breaking the scalar symmetry

Consider $`H=A+W` with $`A=\operatorname{diag}(a_i)` real, $`|a_i|\le K`, and $`W` real symmetric with independent centered upper triangle including the diagonal. Assume uniformly bounded moments of $`\sqrt n W_{ij}` of every fixed order. Put $`S_{ij}=\mathbb E W_{ij}^2` and take $`K\ge1` large enough that $`0\le S_{ij}\le K/n`.

The conditional expectation in the Schur formula at site $`i` now reads

$$`\sum_{j\ne i}S_{ij}G_{jj}^{(i)}.`

Even after restoring the missing site this average need not agree with the one at another site. The scalar trace has lost its role as a sufficient statistic for the equations.

Following the vector equation perspective of Ajanki, Erdős and Krüger, we will keep one unknown per coordinate. At fixed height a direct contraction argument proves approximation without requiring a lower bound on the variances.

## The vector fixed point

For $`\operatorname{Im}x_j\ge0` define a map $`T` by

$$`T_i(x)=\frac{-1}{z-a_i+(Sx)_i}.`

We seek a vector $`g=T(g)` of positive imaginary parts. The product of the closed upper half-disks $`|x_j|\le1/\eta` is compact and convex as a subset of $`\mathbb R^{2n}`. The denominator in each component of $`T` has imaginary part at least $`\eta`. Thus the continuous map $`T` takes this product into itself. Brouwer's fixed point theorem ensures existence.

There is a useful quantitative strengthening of positivity. On the same product the modulus of every denominator is at most $`B=|z|+K+K/\eta`. Hence $`\operatorname{Im}T_i(x)\ge\eta/B^2`. This bound is independent of dimension at fixed $`z`. It will allow the comparison of vectors in a discrepancy adapted to the upper half-plane.

## Contraction in imaginary weights

For vectors with positive imaginary parts write $`u=\operatorname{Im}x`, $`v=\operatorname{Im}y`, and define the discrepancy

$$`D(x,y)=\max_j\frac{|x_j-y_j|}{\sqrt{u_jv_j}}.`

Subtracting the reciprocals in $`T` gives $`|T_i(x)-T_i(y)|\le |T_i(x)T_i(y)|D(x,y)\sqrt{(Su)_i(Sv)_i}` by Cauchy–Schwarz with weights $`S_{ij}`. But $`\operatorname{Im}T_i(x)=|T_i(x)|^2(\eta+(Su)_i)`, and similarly for $`y`.

Divide by the geometric mean of the new imaginary parts. Since $`(Su)_i,(Sv)_i\le K/\eta` in the upper half-disks, this gives

$$`D(Tx,Ty)\le\frac{K}{K+\eta^2}D(x,y).`

The constant is strictly less than one. Two fixed points must thus have zero discrepancy. Every solution with positive imaginary parts already lies in these half-disks by the equation, so uniqueness follows.

## Replacing a weighted minor trace

The single-deletion identity gives a quantitative substitute for interlacing even with general variance weights. Set $`x_j=G_{jj}`. The difference between $`(Sx)_i` and the conditional average of the quadratic form is bounded by

$$`\frac K{n|G_{ii}|}\sum_j |G_{ji}G_{ij}|\le\frac K{n\eta}.`

The sum includes $`j=i` to account for the missing diagonal. The bound follows by Cauchy–Schwarz and Ward. Here it is important that the individual weights are small. A bound on the row sum alone would allow all the mass to fall on a single unstable coordinate.

The centered quadratic form still has size $`\prec n^{-1}\sqrt{\operatorname{tr}((G^{(i)})^*G^{(i)})}` by the same linear and separated estimates as before. The diagonal is centered with its actual variances. At fixed height this bound is $`\prec n^{-1/2}` by the operator norm estimate.

## Comparing an approximate solution

The Schur denominator differs from the denominator defining $`T_i(x)` in reciprocal form by $`\prec n^{-1/2}` at fixed $`z`, including the random diagonal $`W_{ii}`. Both actual and comparison reciprocals have modulus at most $`1/\eta`. Thus $`r=\|x-Tx\|_\infty\prec n^{-1/2}`.

Let $`c=\eta/B^2`. On $`r<c/2`, $`\operatorname{Im}x_i\ge c/2` and $`\operatorname{Im}g_i\ge c`. Splitting $`x_i-g_i` through $`T_i(x)` gives

$$`D(x,g)\le 2r/c+\sqrt{1+2r/c}\,D(Tx,Tg).`

Indeed the extra factor bounds the square root of $`\operatorname{Im}T_i(x)/\operatorname{Im}x_i`. For sufficiently small $`r` the contraction factor times this extra factor stays strictly below one by a fixed margin. Moving the discrepancy term to the left yields $`D(x,g)\le C_z r`, allowing constants to depend also on $`K`.

## A deterministic equivalent at fixed height

Since all imaginary parts are at most $`1/\eta`, the discrepancy bound proves

$$`\max_i|G_{ii}-g_i|\prec n^{-1/2}`

for each fixed $`z` in the upper half-plane. Averaging gives the same bound for $`m-\langle g\rangle`. The vector $`g` can depend on $`n` with no convergence assumption on the sequence of profiles. This explains the term deterministic equivalent. The object being approximated is described by a deterministic problem at the same dimension.

If $`A=0` and every row sum of $`S` is one, the constant vector with entries $`s(z)` solves the equation. Uniqueness then restores the semicircle prediction even if some pairs of sites never interact.

One should resist extrapolating this fixed-height argument to tiny heights. The contraction margin scales like $`\eta^2` for small $`\eta`, while the lower bound $`c` for the imaginary parts also deteriorates.

## Exercise with disconnected populations

**Exercise.** Divide the sites into two equal blocks with no cross variances. With $`A=0`, suppose the row sums within the blocks are $`r_1,r_2>0`. Identify the deterministic spectral measure and decide when it is a single centered semicircle.

**Solution.** The vector constant on each block with value $`r_b^{-1/2}s(z/\sqrt{r_b})` solves its respective scalar equation. Uniqueness identifies the average transform with that of an equal mixture of semicircles rescaled by $`\sqrt{r_b}`.

The second moment is $`(r_1+r_2)/2`, and the fourth is $`r_1^2+r_2^2`, using $`C_2=2`. Subtracting twice the square of the second gives

$$`\frac12(r_1-r_2)^2.`

For a single centered semicircle the difference vanishes. Equality of row sums is therefore necessary, and it is sufficient by the explicit formula. A second moment measurement alone would miss the heterogeneity.

## A linearized stability operator

Perturb $`g` to $`g+h`. Subtracting reciprocal formulas gives the exact expansion

$$`T_i(g+h)-g_i=g_i^2(Sh)_i+g_i^2 T_i(g+h)(Sh)_i^2.`

To first order the residual $`g+h-T(g+h)` is therefore $`\mathcal B h` with $`\mathcal B=I-\operatorname{diag}(g_i^2)S`. A large inverse in even one direction can turn a small residual into a large error.

In the scalar semicircle case the relevant multiplier is $`1-s^2`, which equals zero at the real endpoints. For a profile with row sums one, the constant vector is still an eigenvector of this linearization. Other directions now depend on the structure of $`S`.

For instance, two disconnected stochastic blocks provide two independent constant modes. A theory assuming a unique unstable direction must justify why the variance profile excludes such a splitting.

## What changes under correlation

For general centered Hermitian noise $`W` define the linear covariance map $`\mathcal S[R]=\mathbb E(WRW)`. For a positive semidefinite $`R` its value is positive semidefinite, as seen by testing against a vector $`v` and averaging $`(Wv)^*R(Wv)`. The matrix Dyson equation is

$$`-M^{-1}=zI-A+\mathcal S[M].`

The physical solution has positive definite imaginary part. For our independent real entries and diagonal $`R`, the off-diagonal terms of $`\mathcal S[R]` vanish by centering, and its diagonal is $`S\operatorname{diag}(R)`, interpreting the latter diagonal as a vector. Thus the vector equation embeds in this matrix equation.

For correlated entries, a discarded row can be dependent on the remaining minor. Our conditional centering argument no longer applies directly. Ajanki, Erdős and Krüger analyze stability of the matrix equation and obtain bulk local laws for correlated models under additional hypotheses.

## A deformation with two atomic energies

Take even $`n`, variances $`S_{ij}=1/n` everywhere, and diagonal shifts $`a_i` equal to $`a` on half the sites and $`-a` on the others, with $`a>0`. Let $`b=\langle g\rangle` and write $`w=z+b`. Both populations see the same average but feel opposite shifts. Their equations give

$$`b=\frac12\left(\frac1{a-w}+\frac1{-a-w}\right)=\frac{w}{a^2-w^2}.`

The positive imaginary part of $`w` prevents either denominator from vanishing. Solving for the external parameter gives the inverse map

$$`z=w-\frac{w}{a^2-w^2}.`

A scalar parameter has reappeared, yet its inverse relation is now cubic after clearing denominators. At $`a=1` the linear term at zero cancels, while symmetry excludes a quadratic term. We will examine the resulting singularity and the information needed to turn it into a statement about microscopic correlations.

## Lean · Extracting a stability operator

In one component of the vector equation, $`a` denotes the unperturbed denominator and $`b` the added coordinate of the variance action. Multiplying by the old and new solutions avoids denominator obligations. The final term is the exact quadratic remainder, even away from the asymptotic limit.
-/

theorem rLinearize (a b g y : ℂ)
    (old : a * g = -1)
    (new : (a + b) * y = -1) :
    y - g = g^2 * b + g^2 * y * b^2 := by
  have e : y - g = g * b * y := by
    calc
      _ = g * ((a + b)*y) - y * (a*g) := by
        rw [new, old]
        ring
      _ = _ := by ring
  calc
    y - g = g * b * (g + (y - g)) := by
      have u : g + (y - g) = y := by ring
      rw [u, ← e]
    _ = g^2 * b + g^2 * y * b^2 := by
      rw [e]
      ring

/-!
# 24. The birth of a cusp

## A genuine limiting measure

In the two-population model the function $`b(z)` is independent of the even dimension. To see it represents a probability law, consider the deterministic expected empirical measures $`\mathbb E\mu_n`. The second moments are bounded, since direct expansion gives

$$`n^{-1}\mathbb E\operatorname{tr}H^2=a^2+1.`

They are tight by Markov's inequality, so take a weakly convergent subsequence. Its limiting probability measure has transform $`b` because $`m(z)\to b(z)` in probability at fixed height and $`|m(z)|\le1/\eta` ensures convergence of expectations. Uniqueness of the transform identifies all subsequential limits.

We denote this measure by $`\nu_a`. As in the scalar semicircle proof, smoothing continuous compactly supported tests yields convergence in probability of the empirical integrals. The point of introducing the measure explicitly is that conclusions about zeros and branches of the inverse map can now be translated into statements about spectral mass.

## Looking vertically at the center

At $`z=i\eta` the two populations interchange under negative complex conjugation. Uniqueness of the vector solution makes $`w=z+b` purely imaginary. Set $`w=iy`. Then $`y>0` satisfies

$$`\eta=y\left(1-\frac1{a^2+y^2}\right).`

Positivity implies $`a^2+y^2>1`. Also $`y=\eta+y/(a^2+y^2)\le\eta+1/y`, so $`y` stays bounded as $`\eta` decreases to zero. Every limit point must make the right hand side vanish.

If $`a<1`, the constraint excludes zero and leaves $`y\to\sqrt{1-a^2}`. If $`a\ge1`, only zero remains. At $`a=1` the exact equation reads $`\eta=y^3/(1+y^2)`, giving $`y\sim\eta^{1/3}`. A vanishing central density may thus arise through a cubic degeneracy, and the vertical rate distinguishes it from an ordinary gap.

## A band or a gap

Write $`F_a(w)=w-w/(a^2-w^2)`. At $`a<1`, the limiting point $`w_0=i\sqrt{1-a^2}` has $`F_a'(w_0)=2(1-a^2)>0`. The analytic inverse near this point agrees with our solution on the imaginary axis near zero, hence throughout the nearby upper half-disk by analytic continuation. The density is continuous and positive near zero, with value

$$`\frac1\pi\operatorname{Im}b(0+i0)=\frac{\sqrt{1-a^2}}\pi.`

For $`a>1` the limiting point is zero and $`F_a'(0)=1-a^{-2}>0`. The local inverse is real on the nearby real interval by conjugation symmetry and uniqueness. Thus the density there vanishes.

In both cases analyticity gives uniform convergence of the imaginary parts on compact subintervals. Integrating against continuous tests and using Cauchy smoothing identifies the restricted measure with the boundary density, excluding a hidden singular component.

## Selecting a cubic branch

At $`a=1` the inverse map becomes $`z=-w^3/(1-w^2)`. Near zero put $`q=w(1-w^2)^{-1/3}` using the analytic branch equal to one in the factor at zero. This change of coordinate has derivative one and is odd, so its inverse is $`w=q+O(q^3)`.

For $`z=re^{i\phi}` with $`0<\phi<\pi` choose

$$`q=r^{1/3}\exp(i(\pi+\phi)/3).`

Then $`q^3=-z`, and $`q` is positive imaginary for $`z=i\eta`. The local inverse gives precisely the positive imaginary solution previously found on that ray. Analytic continuation therefore identifies the required branch throughout the small upper half-disk.

At positive real energies the limiting argument of $`q` is $`\pi/3`. At negative energies it is $`2\pi/3`. Their equal sines enforce the same leading density coefficient on both sides.

## Counting through a cubic zero

The inverse just constructed extends continuously to the nearby closed upper half-disk. As before, smoothing identifies the measure with a density there. Since $`b=w-z`, its boundary imaginary part gives

$$`\rho_1(E)=\frac{\sqrt3}{2\pi}|E|^{1/3}+O(|E|).`

This isolated zero with positive density on both sides is the cusp. Integration yields

$$`\nu_1([-r,r])=\frac{3\sqrt3}{4\pi}r^{4/3}+O(r^2).`

Equating $`n` times this mass to one suggests the scale $`n^{-3/4}`. More precisely the deterministic radius solving the mass equation is asymptotic to $`(4\pi/(3\sqrt3\,n))^{3/4}` by monotonicity and the expansion.

Our global convergence theorem does not justify replacing empirical counts by these predictions in a shrinking interval. Indeed, at this scale the predicted count is of order one, precisely where individual points should remain visible.

## Exercise on the unfolding parameter

**Exercise.** Allow $`a=a_n` to vary with $`a_n^2=1+\alpha n^{-1/2}` for fixed real $`\alpha`. Insert $`w=n^{-1/4}u` in the inverse map. Find the limit of $`n^{3/4}z` for bounded $`u`, and interpret the sign of $`\alpha`.

**Solution.** Direct cancellation gives

$$`n^{3/4}z=\frac{\alpha u-u^3}{1+n^{-1/2}(\alpha-u^2)}.`

The denominator tends uniformly to one on bounded sets. Thus the limiting polynomial is $`\alpha u-u^3`. For $`\alpha>0` it has two real turning points at $`\pm\sqrt{\alpha/3}`, whereas for $`\alpha<0` its real derivative is strictly negative everywhere. At zero parameter the two stationary points merge.

In the original model the positive sign lies on the gap side. The negative sign lies on the side with positive central density $`\sqrt{-\alpha}\,n^{-1/4}/\pi`. This variation in the deterministic model survives precisely at the proposed microscopic energy scale.

## Why a quartic exponent appears

For bounded $`u` and $`x`, a stationary point equation for the limiting inverse relation $`x=\alpha u-u^3` is obtained from the phase

$$`\Phi(u;x)=u^4/4-\alpha u^2/2+xu.`

Indeed $`\partial_u\Phi=u^3-\alpha u+x`. A triple stationary root at the critical point leads naturally to a quartic phase. Under $`u=re^{i\theta}` the real part of the highest term is $`r^4\cos(4\theta)/4`. Thus $`\exp(\Phi)` decays along diagonal rays and $`\exp(-\Phi)` along the imaginary axis.

These directions anticipate the contours of the Pearcey kernel. This argument predicts a canonical phase and gives legitimate decay estimates. It provides no derivation of an eigenvalue correlation formula. Such a derivation must also determine amplitudes, contour orientations and the interaction of the two integration variables. Omitting those data would leave even the normalization of the proposed kernel undetermined.

## A theorem at the scale of individual points

**External input.** For a complex Hermitian version of the critical model, take independent centered upper entries with independent real and imaginary parts of variance $`1/(2n)` off the diagonal, real diagonal variance $`1/n`, and bounded moments of every fixed order after scaling by $`\sqrt n`. Keep the shifts $`\pm1`.

Theorem 2.3 of Erdős, Krüger and Schröder gives convergence of the fixed-order correlation functions in coordinates $`x=n^{3/4}\lambda` against smooth compactly supported tests. The limiting functions are

$$`\det[K_0(x_i,x_j)]_{i,j=1}^k,`

where $`K_0` is their Pearcey kernel at parameter zero. The slope parameter in their density convention is one by our cusp coefficient. The covariance lower bound holds by the variance choices. The deterministic components $`(\pm1-w)^{-1}` remain bounded near the cusp by our branch expansion and at larger heights by $`1/\eta`. These checks explain the application of the theorem.

## When deleting a row stops working

A simple dependence mechanism illustrates the difficulty of extending cusp theory. Let $`X` be centered real Wigner noise with all entry variances $`1/n`. Let $`P` permute coordinates by disjoint transpositions. Form $`W=(X+tPXP^T)/\sqrt{1+t^2}` for $`0<t<1`. If $`p` is the permutation and $`j` lies outside the pair of $`i`, then

$$`\mathbb E W_{ij}W_{p(i)p(j)}=\frac{2t}{n(1+t^2)}.`

The second entry remains in the minor after deleting index $`i`. Consequently the conditional mean of $`W_{ij}` given this minor cannot vanish identically. Otherwise its covariance with every square-integrable minor entry would vanish.

The model thus defeats the first step of our proof despite bounded scaled moments and dependence on only two original noise entries per site pair. Whether a correlated theorem applies also requires checking its covariance and deterministic stability assumptions.

## A research result beyond independence

Erdős, Henheik and Riabov prove cusp universality for correlated Hermitian and real symmetric ensembles in Theorem 2.13 of their work. Under their Assumptions 2.1–2.5 at an admissible physical cusp, rescaled fixed-order correlations converge against compactly supported differentiable tests to symmetry-dependent laws. The complex case has the extended Pearcey description.

The hypotheses include control of cumulants and dependence neighborhoods, a bounded mean, scaled moments and a bounded deterministic resolvent in the relevant region. One crucial lower bound tests every deterministic matrix $`X` of matching symmetry against centered noise $`W`:

$$`n\mathbb E|\operatorname{tr}(WX)|^2\ge c\operatorname{tr}(X^2).`

Their method alternates characteristic flow with comparison of resolvents. The local approximation and the identification of point statistics are separate achievements. The cubic equation explains the scale at which to look. The comparison theorem explains why ensembles with substantially different entry laws share the observed correlations.

## Lean · Eliminating two populations

At the critical shifts the reciprocal denominators are $`1-w` and $`-1-w`. Eliminate both population values using their exact equations and the average relation. The output is the cleared cubic, which is the starting point for analytic branch selection and the cusp exponent.
-/

theorem rCusp (p q z w : ℂ)
    (hp : (1 - w) * p = 1)
    (hq : (-1 - w) * q = 1)
    (mean : 2 * (w - z) = p + q) :
    z * (1 - w^2) = -w^3 := by
  have f : (p + q) * (1 - w^2) = 2*w := by
    calc
      _ = (1+w)*((1-w)*p) -
          (1-w)*((-1-w)*q) := by ring
      _ = _ := by rw [hp, hq]; ring
  rw [← mean] at f
  calc
    _ = -w^3 + (2*w -
        2*(w-z)*(1-w^2))/2 := by ring
    _ = _ := by rw [f]; ring

/-!
## Figure 12 · A cusp seen from above

The vertical probe for the critical two-population model is parametrized by $`y>0`. Plot $`\eta=y^3/(1+y^2)` horizontally and $`\operatorname{Im}b=y-\eta` vertically in teal. The orange curve gives $`\eta^{1/3}`.

Their ratio is $`(1+y^2)^{-2/3}`. It tends to one at the origin even though the two curves separate at moderate height. A numerical fit to powers over a fixed long interval can therefore underestimate the small-height exponent.
-/

/-!
# 25. The geometry of unitary invariance

## Rotations near a collision

Take two neighboring eigenvalues. Rotate their eigenvectors by a small angle. The matrix barely moves if the eigenvalues are close together. This loss of volume near a repeated eigenvalue explains why a smooth distribution on matrices can have a spectral density that vanishes at collisions.

Work on the real vector space of $`n\times n` Hermitian matrices with inner product

$$`\langle A,B\rangle=\operatorname{tr}(AB).`

Cyclicity gives conjugation invariance. Reality follows by taking adjoints. The squared norm is the sum of the squared moduli of all entries, so the metric is positive definite.

Use this Euclidean structure to define volume. Every map $`H\mapsto UHU^*` with $`U` unitary preserves that volume. A density depending only on eigenvalues therefore gives the same law in every orthonormal basis.

## Fixing the Gaussian scale

Put independent real Gaussians of variance $`1/n` in an orthonormal basis of the Hermitian space. There are $`n` diagonal directions and two real directions for each strictly upper triangular position. In the latter directions the entries of a unit basis vector have modulus $`1/\sqrt2`.

The resulting Gaussian unitary ensemble, abbreviated GUE, has density proportional to

$$`\exp\{-n\operatorname{tr}(H^2)/2\}.`

The real and imaginary parts above the diagonal each have variance $`1/(2n)`. Consequently every entry has mean squared modulus $`1/n`, including those on the diagonal.

Summing these expectations gives $`\mathbb E\operatorname{tr}(H^2)=n`. This fixes the spectral root mean square at order one. Changing the variance of the diagonal alone would retain that scale but would generally destroy exact conjugation invariance.

## Taking apart a typical matrix

The discriminant of the characteristic polynomial vanishes precisely at repeated roots. It is a polynomial in the real matrix coordinates and is nonzero at the diagonal matrix with entries $`1,\ldots,n`. Its zero set has Lebesgue measure zero.

For the last assertion, expand any nonzero polynomial in the final variable. Induct on the dimension to discard the null set where all coefficients vanish. On every remaining line there are finitely many roots. Fubini finishes the argument.

Almost surely we can therefore write

$$`H=U\Lambda U^*,\qquad x_1<\cdots<x_n,`

where $`\Lambda` has diagonal $`x`. Each column of $`U` remains free up to a unit complex phase. Removing these $`n` choices leaves $`n^2-n` real angular coordinates, exactly the dimension left over after specifying the spectrum.

## The differential in a moving frame

Differentiate the spectral representation along a smooth path. With $`\Omega=U^*dU`, differentiating $`U^*U=I` gives $`\Omega^*=-\Omega`. Returning the differential to the eigenbasis yields

$$`U^*dH\,U=d\Lambda+[\Omega,\Lambda].`

The diagonal is $`dx_i`. Entry $`ij` off the diagonal is $`(x_j-x_i)\Omega_{ij}`. Thus the diagonal of $`\Omega` drops out, as it must for arbitrary choices of phase.

Use the real and imaginary parts of each upper triangular $`\Omega_{ij}` as local angular differentials. Their ordered product gives an invariant volume element up to a fixed constant. Changing the representatives of the columns rotates each pair of these differentials and leaves its area unchanged.

These differentials need only form a basis of cotangent vectors at each point. A global choice of coordinates on the space of eigenframes is unnecessary.

## A square of differences

Each complex angular direction contributes two real factors of the same gap to the absolute Jacobian. In the metric on matrices the additional constant from each pair is two. Absorb all constants independent of $`x` into the normalization. The nonconstant part is

$$`\Delta(x)^2=\prod_{i<j}(x_j-x_i)^2.`

The differential is invertible on every ordered simple spectrum after phases are removed. The inverse function theorem gives local changes of variables. Uniqueness of the ordered eigenframe modulo phases identifies these patches without multiplicity.

Integrating out the compact angular space now gives the eigenvalue density. For exchangeable labels, randomly permute the ordered points. On all of $`\mathbb R^n` the result is proportional to $`\Delta(x)^2\prod_i e^{-nx_i^2/2}`. The ordered density is $`n!` times this density inside its chamber.

## How much of an eigenvector is visible?

The volume calculation factors the distribution into an angular term and a spectral term. For GUE, the ordered eigenframe modulo phases is independent of the spectrum. Adding independent uniform phases to any measurable representatives recovers a Haar unitary, meaning the probability law invariant under left multiplication.

A single column $`u` is therefore uniform on the complex unit sphere. To sample it, divide a vector of independent standard complex Gaussians by its length. Rotation invariance proves the claim by uniqueness of invariant probability on the sphere.

Each squared Gaussian modulus has density $`e^{-r}` for $`r>0`, by polar integration. Hence

$$`|u_i|^2=\frac{E_i}{\sum_j E_j}`

in joint law, where the $`E_j` are independent exponential variables of mean one. All dependence here comes from a common denominator.

## Exercise on the largest coordinate

**Exercise.** Find the exact tail of $`|u_1|^2` for $`n\ge2`. Deduce a high probability upper bound on the largest squared entry of the entire Haar matrix.

**Solution.** For $`0<t<1` the event requires $`E_1` to exceed $`t/(1-t)` times the sum of the other exponentials. Condition on those variables and apply the exponential tail. Independence gives

$$`\Pr(|u_1|^2>t)=(1-t)^{n-1}.`

Indeed the Laplace transform of a single exponential at $`t/(1-t)` equals $`1-t`.

Every matrix entry has this marginal. A union bound gives $`n^2e^{-(n-1)t}` as an upper bound for the maximum tail. Taking $`t=4\log n/(n-1)` makes it at most $`n^{-2}` for sufficiently large $`n`. The argument never assumes independence between columns, which would conflict with their exact orthogonality.

## The gap for two particles

Set $`n=2` and use ordered coordinates $`c=(x_1+x_2)/2` and $`g=x_2-x_1>0`. The change of variables has unit Jacobian. The density separates as $`e^{-2c^2}g^2e^{-g^2/2}` times a constant. The center and gap are independent.

Integrating the half Gaussian by parts gives the normalized gap density

$$`p(g)=\sqrt{2/\pi}\,g^2 e^{-g^2/2}.`

Its mean is $`2\sqrt{2/\pi}` by the substitution $`r=g^2/2`. Dividing the gap by this mean gives density $`(32/\pi^2)s^2e^{-4s^2/\pi}`.

This exactly solves the two particle problem. Its frequent use as an approximation to bulk spacing statistics at large dimension requires caution. Other eigenvalues enter the joint gap density through every factor of the Vandermonde product.

## Forces in a logarithmic gas

Replace the Gaussian weight by $`e^{-nV(x)}` for a continuous confining potential $`V` growing faster than $`\log(1+|x|)` at infinity. The joint density is integrable since each Vandermonde factor grows at most polynomially. Its negative logarithm, up to an additive constant, is

$$`n\sum_i V(x_i)-2\sum_{i<j}\log|x_i-x_j|.`

At a critical point with distinct coordinates and differentiable $`V`, the force equation reads $`nV'(x_i)=2\sum_{j\ne i}(x_i-x_j)^{-1}`.

For $`V(x)=x^2/2`, summing the equations gives zero center of mass. Multiply each equation by $`x_i` and sum again. Each unordered pair contributes two, so $`\sum_i x_i^2=n-1`. Compare this mode of the joint density with the mean squared length $`n` of a Gaussian draw.

## A loop equation with a cancellation

Fix $`\operatorname{Im}z>0` and write $`r_i=(x_i-z)^{-1}`, $`m=n^{-1}\sum_i r_i`. Integrate the derivative in $`x_i` of $`r_i` times the exchangeable GUE density over all coordinates. Gaussian tails give zero boundary term. Collisions pose no difficulty because the original density is smooth.

Summing over $`i`, the derivative of $`r_i` contributes $`-\sum_i r_i^2`. The derivative of the Vandermonde gives terms paired by

$$`\frac{r_i-r_j}{x_i-x_j}=-r_i r_j.`

Together they give the negative square of the full sum. The Gaussian derivative contributes $`-n\sum_i(1+zr_i)`. Division by $`-n^2` gives

$$`\mathbb E[m^2+zm+1]=0.`

Replacing the expected square by the square of the expectation still requires a fluctuation estimate. Exact invariance has supplied only the first equation in a hierarchy.

## Lean · Pair cancellation in a loop

The difference of two resolvent entries removes a singular gap. Here $`r` and $`s` satisfy the exact reciprocal equations at the same spectral parameter. The proof multiplies these equations by the opposite entries. Its conclusion is still meaningful at coincident locations. Dividing by the gap requires distinct locations.
-/

theorem dPair (x y z r s : ℂ)
    (hr : (x-z)*r = 1)
    (hs : (y-z)*s = 1) :
    r-s = -(x-y)*r*s := by
  calc
    r-s =
        (y-z)*s*r - (x-z)*r*s := by
          rw [hr, hs, one_mul, one_mul]
    _ = -(x-y)*r*s := by ring

/-!
# 26. Projections and point processes

## Turning repulsion into a determinant

For distinct real coordinates $`x_1,\ldots,x_n`, form the matrix with entry $`x_i^{j-1}` in row $`i` and column $`j`. Its determinant changes sign on swapping two coordinates, so every difference $`x_j-x_i` divides it. These distinct linear factors are relatively prime in pairs.

The total degree equals that of their product. Comparison of the coefficient of $`\prod_i x_i^{i-1}` fixes the constant at one. More generally, for monic polynomials $`p_j` of degree $`j`,

$$`\det[p_{j-1}(x_i)]=\Delta(x).`

Indeed one passes from the monomials to this basis by a triangular transformation with unit diagonal.

Thus we may choose a basis suited to integration while retaining the pair interaction exactly. Orthogonalization will turn the normalization integral into a product of scalar quantities.

## The determinant integration formula

Given square integrable functions $`f_1,\ldots,f_n` and $`g_1,\ldots,g_n` on a measure space with measure $`\mu`, set $`M_{ij}=\int\overline{f_i}g_j\,d\mu`. Write $`F_{ij}=f_j(x_i)` and $`G_{ij}=g_j(x_i)`. Andréief's identity reads

$$`\int\overline{\det F}\det G\,d\mu^n=n!\det M.`

Expand both determinants. For permutations $`\sigma,\tau`, the integrated term is the product over $`i` of $`M_{\sigma(i),\tau(i)}`, multiplied by both permutation signs. Cauchy–Schwarz ensures absolute integrability of each term, so these factorizations use ordinary Fubini.

Relabel the product by $`k=\sigma(i)`. Its indices become $`k` and $`\tau\sigma^{-1}(k)`. The sign is precisely that of $`\tau\sigma^{-1}`. For each fixed $`\sigma` the sum over $`\tau` is therefore $`\det M`. There are $`n!` choices for $`\sigma`.

## Building the orthogonal functions

Let $`w` be positive on an interval, zero off it, with finite moments of every order. Gram–Schmidt applied to monomials in $`L^2(w\,dx)` gives monic orthogonal polynomials $`p_j` upon rescaling. Positivity on an interval ensures each new squared norm $`h_j=\int p_j^2 w\,dx` is positive.

Set $`\phi_j=p_j\sqrt{w/h_j}`. These functions are orthonormal for ordinary Lebesgue measure. Factoring rows and columns in their evaluation determinant and applying Andréief gives

$$`\int\Delta^2\prod_i w(x_i)\,dx_i=n!\prod_{j=0}^{n-1}h_j.`

The distinction between the two reference measures matters. Using $`\phi_j` with the weighted measure would count the weight twice.

In a matrix model $`w=e^{-nV}` the entire sequence $`p_j` changes when $`n` changes. All degrees in any one determinant use the same weight.

## The kernel as a projection

Take any orthonormal family $`\phi_0,\ldots,\phi_{n-1}` in $`L^2(\mu)`, allowing complex functions. Define

$$`K(x,y)=\sum_{j<n}\phi_j(x)\overline{\phi_j(y)}.`

The associated integral operator projects orthogonally onto their span. In particular $`\int K(x,z)K(z,y)d\mu(z)=K(x,y)` and the integrated diagonal equals $`n`. Both identities follow immediately by orthogonality.

At $`n` locations the kernel matrix equals the evaluation matrix times its adjoint. Its determinant is nonnegative and integrates to $`n!` by Andréief. Dividing it by $`n!` defines an exchangeable probability density. With a diffuse reference measure, coincident locations have probability zero.

A unitary change of the function basis leaves the kernel unchanged. This projection viewpoint will permit the same formulas on a real line, a circle and a complex plane.

## Which marginal counts pairs?

For a configuration $`X_1,\ldots,X_n` define the $`k`th correlation density $`\rho_k` by integration against test functions. Integrating $`f` against $`\rho_k\,d\mu^k` must give the expectation of

$$`\sum_{i_1,\ldots,i_k}^{\mathrm{distinct}}f(X_{i_1},\ldots,X_{i_k}).`

Tuples are ordered. In particular the total mass is $`n!/(n-k)!`. For exchangeable labels, multiply the ordinary $`k` coordinate marginal density by this number.

If $`N_B` counts points in $`B`, then $`\int_B\rho_1\,d\mu=\mathbb E N_B` and $`\int_{B^2}\rho_2\,d\mu^2=\mathbb E[N_B(N_B-1)]`. The product $`N_B^2` includes the diagonal, which would introduce a singular component for diffuse $`\mu`.

For a projection density the top correlation is already a determinant. Lower correlations will be determinants of smaller matrices built with the same kernel.

## Deleting one variable

Let $`D_k=\det[K(x_i,x_j)]_{i,j\le k}`. Integrate the permutation expansion in $`x_k`. Permutations fixing $`k` yield $`nD_{k-1}` by the trace identity.

For each other permutation, the index $`k` sits between some $`i` and $`j` in a cycle. Integration replaces the two successive factors by $`K(x_i,x_j)` through the projection identity. Deleting $`k` reverses the sign, including the case of a cycle of length two.

Each permutation on $`k-1` indices has $`k-1` possible insertion places. Counting them proves

$$`\int D_k\,d\mu(x_k)=(n-k+1)D_{k-1}.`

Finite sums of products of square integrable functions justify the integrations. Starting with $`\rho_n=D_n` and comparing the factorials of successive correlation densities proves $`\rho_k=D_k` for every $`1\le k\le n`. Higher determinants vanish by rank.

## A deficit of one neighbor

For a projection process $`\rho_1(x)=K(x,x)` and

$$`\rho_2(x,y)=\rho_1(x)\rho_1(y)-|K(x,y)|^2.`

At positive intensity $`x`, the density of other points given a labeled point at $`x` equals $`\rho_2(x,y)/\rho_1(x)`. This follows from the ordinary conditional density and the $`n-1` remaining labels.

The deficit relative to $`\rho_1(y)` integrates to one by projection. Its spatial profile depends on the model. For continuous kernels the conditional intensity approaches zero at $`y=x`, the local signature of repulsion.

For disjoint sets $`A,B`, integrate the formula to see $`\operatorname{Cov}(N_A,N_B)=-\int_{A\times B}|K|^2\,d\mu^2`. The fixed total population creates some anticorrelation automatically. The kernel identifies which pairs of regions share it most strongly.

## Conditioning removes a direction

Suppose $`K(x,x)>0`. The function $`v(y)=K(y,x)/\sqrt{K(x,x)}` belongs to the projection space and has norm one. Define

$$`K^x(y,z)=K(y,z)-v(y)\overline{v(z)}.`

This projects onto the orthogonal complement of $`v` within the original space. Every member of that complement vanishes at $`x`, using the representatives given by the basis expansion.

In the determinant for $`n` locations put $`x` first. Eliminate its column below the pivot by row operations. The remaining block has entries $`K^x(y,z)`. The first pivot cancels against the density $`K(x,x)/n` of the initial label upon conditioning.

The remaining labels thus have a projection density of rank $`n-1`. This gives a sequential sampler whenever one can sample from a normalized diagonal and update the projection.

## Exercise with two Fourier modes

**Exercise.** On the circle with measure $`d\theta/(2\pi)` take the orthonormal functions $`1,e^{i\theta}`. Compute the law of the second angle conditional on the first angle $`0`. What is the chance that their shorter angular separation is less than $`\pi/2`?

**Solution.** The diagonal equals two, so the first labeled point is uniform. The squared modulus $`|K(\theta,0)|^2` is $`2+2\cos\theta`. Subtracting half of this from the diagonal gives conditional density $`1-\cos\theta` with respect to normalized angular measure.

The requested probability is

$$`\int_{-\pi/2}^{\pi/2}(1-\cos t)\frac{dt}{2\pi}=\frac12-\frac1\pi.`

Independent uniform points would give $`1/2`. Here the quadratic zero at the origin makes short separations rare. Rotation invariance ensures the answer is unchanged for any choice of the first angle.

## Products as small determinants

For bounded measurable $`g`, multiply the projection density by $`\prod_i(1+g(X_i))` and put one factor into each row of the unconjugated evaluation determinant. Andréief now yields

$$`\mathbb E\prod_i(1+g(X_i))=\det(I+M_g),`

where $`(M_g)_{ij}=\int\overline{\phi_i}g\phi_j\,d\mu` for $`0\le i,j<n`. No positivity of $`1+g` is needed, since the integral is an algebraic identity.

Alternatively expand the product into choices of subsets. The contribution of subsets of size $`k` is $`1/k!` times the integral of $`\prod_{i=1}^k g(x_i)D_k` against $`\mu^k`.

The matrix determinant keeps the dimension finite. The integral series removes the choice of basis and will survive limits in which the number of particles diverges. Both describe the same observable.

## Lean · Positivity from two coordinates

Take two real evaluation vectors $`(a,b)` and $`(c,d)`. The pair intensity for their Gram matrix equals the squared area of the parallelogram. This finite identity proves positivity and shows that proportional vectors give zero intensity even if their two locations are distinct.
-/

theorem dGram (a b c d : ℝ) :
    (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 =
      (a*d-b*c)^2 := by
  ring

theorem dPairNonneg (a b c d : ℝ) :
    0 ≤ (a^2+b^2)*(c^2+d^2) -
      (a*c+b*d)^2 := by
  rw [dGram]
  exact sq_nonneg _

/-!
## Figure 13 · One missing neighbor

The angle difference $`t` is measured in turns for a projection onto six consecutive Fourier modes on the circle. The normalized pair intensity is

$$`1-\left|\frac{\sin(6\pi t)}{6\sin(\pi t)}\right|^2.`

At zero use the continuous extension. At every nonintegral multiple of a sixth the repulsion term vanishes. The integral of the deficit over one turn is $`1/6` by orthogonality. Multiplication by the background count six gives exactly one missing particle.
-/

/-!
# 27. Counting noise and the sine kernel

## Hidden independent trials

Let $`B` be measurable and write $`M_B=M_{\mathbf1_B}` for the matrix of multiplication by its indicator compressed to the projection space. Every quadratic form of $`M_B` is the squared norm of a function restricted to $`B`. Hence $`0\le M_B\le I`.

Put $`g=(z-1)\mathbf1_B` in the product formula and diagonalize $`M_B`. If $`\lambda_j` are its eigenvalues, then

$$`\mathbb E z^{N_B}=\prod_j(1-\lambda_j+z\lambda_j).`

Comparing powers of $`z` shows that $`N_B` has the law of a sum of independent Bernoulli trials with these parameters. This finite argument illustrates a general theorem of Hough, Krishnapur, Peres and Virág.

The trials depend on $`B`. In particular, one cannot sample disjoint regions independently by applying the theorem separately to each region.

## Gap probabilities and their conditioning

At $`z=0` the generating function gives $`\Pr(N_B=0)=\det(I-M_B)`. Its size depends primarily on eigenvalues near one, corresponding to functions almost entirely concentrated in $`B`.

Write $`T=\operatorname{tr} M_B`. When every eigenvalue is at most $`r<1`, expanding the logarithm gives

$$`0\le-\log\Pr(N_B=0)-T\le\frac{\operatorname{tr}(M_B^2)}{2(1-r)}.`

Indeed after the linear term the scalar series is bounded by $`\lambda^2\sum_{j\ge0}r^j/2`. Thus a small trace of the square can justify an exponential approximation in the appropriate regime.

At the opposite extreme, a single eigenvalue equal to one forces the gap probability to vanish. An estimate using just the mean count $`T` cannot see all the dependence on the concentration spectrum.

## When the count becomes Gaussian

Consider a sequence of regions and finite projection processes, both allowed to vary. Suppose $`\sigma^2=\operatorname{Var}N_B=\sum_j\lambda_j(1-\lambda_j)` tends to infinity. The count centered at its mean and divided by $`\sigma` converges to a standard Gaussian.

To prove this, represent the count by independent trials and write $`Y_j` for their centered versions. Since $`|Y_j|\le1`, Taylor expansion at any fixed real $`t` gives

$$`\mathbb E e^{itY_j/\sigma}=1-\frac{t^2\mathbb E Y_j^2}{2\sigma^2}+R_j,`

with $`\sum_j|R_j|\le |t|^3/(6\sigma)`. The largest departure of a factor from one is $`O_t(\sigma^{-2})` and their absolute departures have bounded sum. Consequently taking logarithms costs a total quadratic error tending to zero.

The product tends to $`e^{-t^2/2}`. The continuity theorem for characteristic functions proves the assertion.

## A variance carried across boundaries

Let $`L_f=\sum_i f(X_i)` for bounded real $`f`. Expand $`\mathbb E L_f^2` into the same and different index terms. In subtracting $`(\mathbb E L_f)^2` the product part of the two point function cancels. The result is

$$`\int f^2 K(x,x)d\mu-\iint f(x)f(y)|K|^2d\mu^2.`

Use projection to replace $`K(x,x)` by an integral of $`|K(x,y)|^2`, then symmetrize. The variance becomes half the integral of $`(f(x)-f(y))^2|K(x,y)|^2`.

For $`f=\mathbf1_B` only pairs on opposite sides of the boundary contribute. A nearly diagonal kernel can therefore give a variance much smaller than the expected count. Smooth functions suppress nearby pairs even more strongly, a phenomenon particularly transparent on a circle.

## Eigenangles of a Haar unitary

Equip the unitary group with the metric induced by the Frobenius norm in complex matrix space. Left and right multiplication are isometries. Normalized Riemannian volume is consequently Haar probability.

Diagonalize with eigenvalues $`z_j=e^{i\theta_j}`. Repeated eigenvalues form a null set by the zero set theorem for a nonzero real analytic function on a connected manifold, applied to the squared discriminant modulus. In the eigenbasis the diagonal differentials are $`iz_jd\theta_j`. The off diagonal differentials have factors $`z_j-z_i`.

The angular Jacobian is therefore proportional to

$$`\prod_{i<j}|e^{i\theta_j}-e^{i\theta_i}|^2.`

This is a squared Vandermonde modulus. Relative to $`d\theta/(2\pi)` the functions $`e^{ij\theta}` for $`0\le j<n` are orthonormal, giving precisely the projection density for the circular unitary ensemble.

## Exercise on traces of powers

**Exercise.** Let $`U` have Haar law on $`n\times n` unitary matrices. For an integer $`k\ne0` compute $`\mathbb E|\operatorname{tr}U^k|^2`.

**Solution.** Multiplying $`U` by a scalar phase preserves its law, so the mean trace vanishes. Expand the squared modulus into a diagonal contribution $`n` and an integral against the pair density. The constant part of the pair density integrates to zero against $`e^{ik(\theta-\varphi)}`.

The negative term counts pairs of modes $`a,b\in\{0,\ldots,n-1\}` with $`k+a-b=0`, by orthogonality in both angles. There are $`\max(n-|k|,0)` such pairs. Consequently

$$`\mathbb E|\operatorname{tr}U^k|^2=\min(n,|k|).`

The same scalar phase symmetry gives zero covariance between distinct powers, using a conjugate on the second trace. Their joint independence does not follow.

## A logarithm from a discontinuity

Let $`B` be a fixed arc of length $`\ell\in(0,2\pi)`. The nonzero Fourier coefficients of its indicator have moduli $`|\sin(k\ell/2)|/(\pi|k|)`. The trace computation gives

$$`\operatorname{Var}N_B=\frac2{\pi^2}\sum_{k\ge1}\frac{\min(k,n)}{k^2}\sin^2(k\ell/2).`

For fixed $`n`, the passage from trigonometric polynomials to the indicator follows by $`L^2` approximation. Cauchy–Schwarz bounds the second moment of the summed approximation error by $`n^2` times its squared function norm.

Terms above $`n` contribute $`O(1)`. Below that threshold write $`2\sin^2(k\ell/2)=1-\cos(k\ell)`. Partial sums of the cosine are bounded for fixed $`\ell`, so summation by parts bounds its harmonic sum. The variance is $`(\log n)/\pi^2+O_\ell(1)`, enough for the count central limit theorem.

## Seeing one mean spacing

Place $`\theta=2\pi u/n` and $`\varphi=2\pi v/n`. On any fixed bounded window in $`u`, normalized angular measure becomes $`du/n`. To express all correlation densities relative to $`du`, divide the kernel by $`n`.

A geometric sum and removal of a phase give the equivalent kernel, with $`d=u-v`,

$$`S_n(d)=\frac{\sin(\pi d)}{n\sin(\pi d/n)}.`

The removed phase is a factor at $`u` times its conjugate at $`v`. Row and column factors therefore cancel in every determinant.

Uniformly on bounded $`d` the kernel tends to $`S(d)=\sin(\pi d)/(\pi d)` with continuous value one at zero. Every fixed correlation density converges locally uniformly. The diagonal one expresses exactly the choice of distance in mean spacings.

## From correlation limits to empty intervals

Take a bounded interval $`J` of length $`L` in unfolded coordinates. Each kernel matrix is positive semidefinite with unit diagonal. Hadamard's inequality bounds every determinant by one, even as its dimension grows.

Set determinants above the finite rank equal to zero. In the inclusion–exclusion series for a gap the absolute contribution of order $`k` is at most $`L^k/k!`. This summable bound justifies taking the limit inside the series. The limiting probability is

$$`\sum_{k\ge0}\frac{(-1)^k}{k!}\int_{J^k}\det[S(u_i-u_j)]\,du.`

The empty determinant is one. This integral expansion defines the Fredholm determinant of the sine kernel on $`J`.

Convergence of a single correlation function would not justify the conclusion. Here positivity supplies a common bound for the entire hierarchy.

## A tiny hole and a tiny gap

Near zero the limiting pair density at displacement $`d` equals $`1-S(d)^2=(\pi^2/3)d^2+O(d^4)`. For $`J=[0,L]` the second term after $`1-L` in the gap expansion is therefore

$$`\frac12\int_{J^2}(1-S(u-v)^2)\,du\,dv=\frac{\pi^2 L^4}{36}+O(L^6).`

For $`k\ge3`, eliminate the first row and column by a Schur complement. The remaining positive matrix has diagonal entries $`1-S(u_j-u_1)^2\le CL^2`. Hadamard bounds its determinant by $`(CL^2)^{k-1}`. The combined integral contribution starts at order $`L^7`.

Thus a uniformly placed short interval is empty with probability $`1-L+\pi^2L^4/36+O(L^6)`. Measuring the next gap from a typical particle changes the sampling rule. Conditional intensities then start with the quadratic pair deficit formula.

## Lean · Check the two trial variance

The count generating polynomial for two independent trials expands to masses at zero, one and two. Its mass at one is $`p(1-q)+(1-p)q` and its mass at two is $`pq`. Computing the mean and variance from these masses isolates the effect of each compressed eigenvalue.
-/

theorem dTrials (p q : ℝ) :
    let a := p*(1-q)+(1-p)*q
    let b := p*q
    a+2*b = p+q ∧
    a+4*b-(a+2*b)^2 =
      p*(1-p)+q*(1-q) := by
  dsimp
  constructor
  · ring
  · ring

/-!
# 28. Hermite waves in the bulk

## Monic polynomials by differentiation

Return to GUE with weight $`w(x)=e^{-nx^2/2}`. Fix $`n` throughout the polynomial construction and define

$$`p_j(x)=(-1/n)^j w(x)^{-1}w^{(j)}(x).`

Differentiating the expression for $`w^{(j)}` gives $`p_{j+1}=xp_j-p_j'/n`. Starting at $`p_0=1`, induction proves that $`p_j` is monic of degree $`j` and has the parity of $`j`.

Against any polynomial $`r`, integrate by parts $`j` times. Gaussian decay kills every boundary term and gives $`\int r p_j w=n^{-j}\int r^{(j)}w`. Thus $`p_j` is orthogonal to every lower degree.

Taking $`r=p_j` yields $`h_j=j!n^{-j}\sqrt{2\pi/n}`. Substitution into the product of norms already evaluates the full eigenvalue normalization constant without an $`n` dimensional integration.

## Raising and lowering degrees

The derivative $`p_j'` is $`jp_{j-1}` for $`j\ge1`. To see this, integrate $`p_j'rw` by parts for $`\deg r\le j-2`. The resulting polynomial $`nxr-r'` paired with $`p_j` has degree below $`j`. Orthogonality and the leading coefficient determine the derivative.

Put $`\phi_j=p_j\sqrt{w/h_j}` and $`a_j=\sqrt{j/n}`, with $`\phi_{-1}=0`. The monic recursion and ratios of consecutive norms give

$$`x\phi_j=a_{j+1}\phi_{j+1}+a_j\phi_{j-1}.`

Differentiation gives a second relation,

$$`\phi_j'/n=a_j\phi_{j-1}-x\phi_j/2.`

The two identities express multiplication and differentiation using adjacent indices. Their coefficients depend on the ensemble dimension $`n` even when the degree $`j` is held fixed. At degree $`n` the lowering coefficient is exactly one.

## Telescoping the kernel

Write $`K_n(x,y)=\sum_{j<n}\phi_j(x)\phi_j(y)`. Multiply by $`x-y`, use the multiplication recursion once in each variable, and compare terms containing adjacent degrees. The contribution from raising $`j` cancels that from lowering $`j+1`.

Only the upper endpoint survives. With $`f=\phi_n` and $`g=\phi_{n-1}`, the Christoffel–Darboux formula becomes

$$`(x-y)K_n(x,y)=f(x)g(y)-g(x)f(y).`

The sign can be checked at $`n=1`, when the right side reduces to $`(x-y)\phi_0(x)\phi_0(y)`. On the diagonal differentiate in $`x` before setting $`x=y`.

This identity reduces a sum over many varying oscillation rates to a pair of functions. The subtraction can still be delicate because at some locations those functions are nearly proportional.

## A single oscillator

Eliminate $`g` with the lowering formula $`g=f'/n+xf/2`. The kernel is now the sum of $`-f(x)f(y)/2` and

$$`\frac{f(x)f'(y)-f'(x)f(y)}{n(x-y)}.`

The polynomial relations also yield $`p_n''-nxp_n'+n^2p_n=0`. Indeed differentiate $`p_n'=np_{n-1}` and substitute the monic recursion for $`p_n`. Multiplying by the square root weight removes the first derivative and gives

$$`f''+n^2 q_n f=0,\qquad q_n=1+\frac1{2n}-\frac{x^2}4.`

Where $`q_n` is positive, a locally frozen equation oscillates with frequency $`n\sqrt{q_n}`. The limiting frequency divided by $`\pi n` is precisely the semicircle density. We next justify this local interpretation with control of the amplitude.

## Exercise on the initial amplitude

**Exercise.** Compute the leading size of $`f(0)` for even $`n` and $`f'(0)/n` for odd $`n`, keeping the signs.

**Solution.** At zero the recursion pairs degrees two apart. For any $`m\ge0` the exact expression is

$$`\phi_{2m}(0)=(-1)^m\left(\frac{n}{2\pi}\right)^{1/4}\frac{\sqrt{(2m)!}}{2^m m!}.`

This follows by iterating $`p_{2m}(0)=-(2m-1)p_{2m-2}(0)/n` and dividing by $`\sqrt{h_{2m}}`. Stirling's formula makes the last ratio asymptotic to $`(\pi m)^{-1/4}`.

For $`n=2m`, $`f(0)=(-1)^m(\pi^{-1/2}+o(1))` and $`f'(0)=0`. For $`n=2m+1`, parity gives $`f(0)=0`. The lowering formula gives $`f'(0)/n=\phi_{2m}(0)` with the odd ensemble parameter, hence the same leading expression. This parity switch changes the wave phase at the origin.

## Straightening the phase

Choose a compact interval inside $`(-2,2)` containing zero and the observation energy $`E` in its interior. Write $`q=q_n`. On this interval $`q` stays uniformly positive, and its derivatives are uniformly bounded.

Introduce the variable $`\xi(x)=\int_0^x\sqrt{q(t)}\,dt` and write $`f(x)=q(x)^{-1/4}A(\xi(x))`. Two applications of the chain rule cancel the first derivative of $`A` and yield

$$`A_{\xi\xi}+n^2 A=R A,`

$$`R=\frac{q''}{4q^2}-\frac{5(q')^2}{16q^3}.`

On the right, evaluate all functions of $`x` at the inverse coordinate. The resulting coefficient $`R` stays bounded independently of $`n`.

The change of variable turns a variation of order $`n^2` in the original coefficient into a bounded perturbation of a constant frequency oscillator. This reduction fails uniformly at the turning points.

## Bounding the accumulated error

Let $`B(\xi)=A(0)\cos(n\xi)+A_\xi(0)\sin(n\xi)/n`. Variation of constants gives the exact integral equation

$$`A(\xi)=B(\xi)+\int_0^\xi\frac{\sin(n(\xi-t))}{n}R(t)A(t)\,dt.`

The initial values found above and $`q'(0)=0` bound $`B` uniformly. The length of the transformed interval is bounded, so the supremum of $`|A|` is at most a constant plus $`C/n` times that same supremum. Absorb the second term for large $`n`.

It follows that $`A-B=O(1/n)` uniformly. Differentiating the equation gives $`(A_\xi-B_\xi)/n=O(1/n)` as well. The estimates hold for either sign of $`\xi`.

Incorporating the parity of the initial conditions gives $`B(\xi)=\pi^{-1/2}\cos(n\xi-n\pi/2)+o(1)`, with the analogous estimate for its derivative divided by $`n`.

## The microscopic coordinate

Set $`Q=1-E^2/4`, $`\rho=\sqrt Q/\pi` and $`F_n(u)=f(E+u/(n\rho))`. The phase increment between zero and $`u` in this coordinate is $`\pi u+O(1/n)` uniformly for bounded $`u`, by Taylor expansion of $`\xi` about $`E`.

Let $`\alpha_n=n\xi(E)-n\pi/2`. The previous bounds imply that $`F_n` and its first derivative differ by $`o(1)` from the corresponding quantities for

$$`C_n(u)=\pi^{-1/2}Q^{-1/4}\cos(\alpha_n+\pi u).`

The second derivatives also differ by $`o(1)`. Indeed $`F_n''=-q_n(E+u/(n\rho))F_n/\rho^2` and the coefficient tends uniformly to $`-\pi^2` with its displayed sign.

The absolute phase $`\alpha_n` may oscillate indefinitely. A kernel limit can still exist because the relevant antisymmetric product measures only phase differences.

## The bulk limit including the diagonal

In the microscopic coordinates at $`u,v`, the kernel divided by $`n\rho` equals

$$`\rho\frac{F_n(u)F_n'(v)-F_n'(u)F_n(v)}{u-v}`

minus $`F_n(u)F_n(v)/(2n\rho)`. The latter vanishes uniformly on compact sets. Replacing $`F_n` by $`C_n` in the numerator makes an error vanishing on $`u=v` with first derivative in $`u` bounded by $`o(1)`. The mean value theorem controls even the divided error.

The cosine subtraction formula cancels $`\alpha_n`. Since $`\rho=\sqrt Q/\pi`, the remaining expression is exactly $`\sin(\pi(u-v))/(\pi(u-v))`, extended by one on the diagonal.

Thus GUE and Haar unitary eigenangles have the same bulk correlation limits. The bounded diagonal on each compact window also gives the Hadamard bound needed for convergence of gap probabilities.

## What fails near the edge?

At $`E=2-\delta` the local wavelength is of order $`1/(n\sqrt\delta)`. To freeze the coefficient over one wavelength we would want this quantity much smaller than $`\delta`. The condition fails at $`\delta` of order $`n^{-2/3}`.

The transformed remainder signals the same obstruction. At positive distance $`\delta` from the limiting edge, with $`\delta\gg1/n`, the squared derivative term in $`R` grows like $`\delta^{-3}`. It competes with $`n^2` at that same scale.

A third diagnosis uses only the limiting density. Its predicted count in the edge strip is

$$`n\int_{2-\delta}^2\rho_{\rm sc}(x)\,dx\sim\frac{2n}{3\pi}\delta^{3/2}.`

This calculation motivates a scale. Weak convergence to the semicircle cannot itself justify using a shrinking strip to predict the largest eigenvalue. The oscillator will supply the missing local information.

## Lean · Telescoping the polynomial kernel

Let $`D_j` be the upper boundary term at degree $`j` and $`F_j` the product of the two evaluations. Subtracting adjacent recurrences supplies the hypothesis named step. The conclusion validates the resulting Christoffel–Darboux summation for all ranks, including zero, without division by the coordinate difference.
-/

theorem dTelescope (x y : ℝ) (D F : ℕ → ℝ)
    (base : D 0 = 0)
    (step : ∀ j, D (j+1) - D j =
      (x-y)*F j) (n : ℕ) :
    (x-y)*(∑ j ∈ Finset.range n, F j) =
      D n := by
  induction n with
  | zero => simp [base]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [← step k]
    ring

/-!
## Figure 14 · Viewing a kernel on the diagonal

Teal shows the unit-density sine kernel $`K(0,x)=\sin(\pi x)/(\pi x)`, continued by one at zero. Orange shows the pair intensity $`1-K(0,x)^2`.

A kernel can be negative while its pair intensity stays nonnegative. Expanding sine gives the quadratic onset $`\pi^2 x^2/3+O(x^4)`. The zeros of the kernel at nonzero integers are points where the pair intensity returns to its independent value, not forbidden spacings.
-/

/-!
# 29. The soft edge and its distribution

## The equation at a turning point

Put $`x(u)=2+n^{-2/3}u` and $`A_n(u)=n^{-1/6}\phi_n(x(u))`. The Hermite oscillator becomes

$$`A_n''=\left(u-\frac{1}{2n^{1/3}}+\frac{u^2}{4n^{2/3}}\right)A_n.`

On compact $`u` intervals the coefficient tends to $`u`. The limiting equation is the Airy equation $`A''=uA`. The decaying solution in the conventional normalization is $`A=\operatorname{Ai}`, characterized at positive infinity by

$$`A(u)\sim\frac{e^{-2u^{3/2}/3}}{2\sqrt\pi\,u^{1/4}}.`

This normalization uses the classical Airy asymptotic in the NIST Digital Library of Mathematical Functions, Section 9.7.

Convergence of coefficients leaves the amplitude undetermined. Even decay of every finite degree function at positive infinity would need uniform control to pass to the limit. An asymptotic theorem supplies both pieces.

## Matching two nearby degrees

Define $`B_n(u)=n^{-1/6}\phi_{n-1}(x(u))`. We use Proposition 1 of Johnstone and Ma as an external input. For each fixed lower bound $`b`, both $`A_n,B_n` converge locally uniformly to $`A` and satisfy, for sufficiently large $`n`,

$$`|A_n(u)|+|B_n(u)|\le C_b e^{-u},\quad u\ge b.`

To check the conversion, their Hermite coordinate is $`y=\sqrt{n/2}\,x`. The orthonormal function acquires the factor $`(n/2)^{1/4}` in passing to $`dx`. The edge center becomes $`\sqrt{2n}` and a unit of $`u` becomes $`2^{-1/2}n^{-1/6}` in $`y`.

Their two turning points $`\sqrt{2n\pm1}` differ from this common center by $`O(n^{-1/3})` in scaled units. Such translations preserve the stated bound after increasing its constant.

## A cancellation best avoided

At the edge the two adjacent functions have the same leading behavior. Substituting just their leading terms into the Christoffel–Darboux numerator gives zero. We can avoid subtracting nearby quantities by moving both coordinates together.

The degree recursions give $`2\phi_j'/n=a_j\phi_{j-1}-a_{j+1}\phi_{j+1}`. Differentiate the kernel sum with $`\partial_x+\partial_y`. Each term at adjacent degrees cancels with its neighbor except at the upper end. Thus

$$`(\partial_x+\partial_y)K_n(x,y)=-\frac n2\big[f(x)g(y)+g(x)f(y)\big],`

where $`f=\phi_n` and $`g=\phi_{n-1}`. Integrate along $`(x+r,y+r)` for $`r\ge0`. The kernel tends to zero at the far endpoint by Gaussian decay.

The resulting integral involves products of adjacent waves with a plus sign. A leading order approximation to each wave will now suffice.

## The Airy kernel as a Gram matrix

Use $`r=n^{-2/3}t` in the integral along the diagonal. The rescaled kernel $`L_n(u,v)=n^{-2/3}K_n(x(u),x(v))` becomes the integral from zero to infinity of

$$`\frac{A_n(u+t)B_n(v+t)+B_n(u+t)A_n(v+t)}2.`

For $`u,v\ge b` its absolute integrand is at most $`C e^{-u-v-2t}`. Dominated convergence therefore gives

$$`L(u,v)=\int_0^\infty A(u+t)A(v+t)\,dt.`

This is the Airy kernel. Its finite matrices are Gram matrices of translated Airy functions in $`L^2(0,\infty)`. The diagonal is positive and bounded by $`C_b e^{-2u}` for $`u\ge b`.

The exponential bound also holds for the rescaled finite diagonals. This uniform integrability will control eigenvalues arbitrarily far beyond the nominal spectral edge.

## Exercise on a removable singularity

**Exercise.** Derive a formula for $`L(u,v)` using only Airy functions and derivatives at $`u,v`. Evaluate it at coincident arguments.

**Solution.** Differentiate $`A'(u+t)A(v+t)-A(u+t)A'(v+t)` in $`t`. The mixed terms cancel and the Airy equation leaves $`(u-v)A(u+t)A(v+t)`. Both functions and their derivatives decay at positive infinity, by the classical Airy estimates. Integrating gives

$$`L(u,v)=\frac{A(u)A'(v)-A'(u)A(v)}{u-v}.`

Differentiate the numerator with respect to $`u` at $`u=v` to obtain $`L(u,u)=A'(u)^2-u A(u)^2`. The integral representation proves this expression positive even where its two terms almost cancel.

As an additional check, differentiating the diagonal gives $`-A(u)^2`, also immediate from $`L(u,u)=\int_u^\infty A(t)^2\,dt`.

## A distribution from a half-line

The event $`n^{2/3}(\lambda_{\max}-2)\le s` is precisely the absence of rescaled points in $`(s,\infty)`. Expand the finite gap probability by inclusion–exclusion. For large $`n`, Hadamard bounds the order $`k` determinant by $`\prod_i C_s e^{-2u_i}` on this domain.

The integrated terms are absolutely dominated by $`(C_s e^{-2s}/2)^k/k!`. We may therefore pass to the limit inside each integral and then through the infinite sum. The answer is

$$`F_2(s)=\det(I-L)_{L^2(s,\infty)},`

where the determinant means the Fredholm series with the Airy kernel. This is the unitary Tracy–Widom law.

The proof uses the full half-line estimate. Convergence on compact windows alone would allow a point to escape to positive infinity undetected by every fixed window.

## Both ends of the distribution

Let $`T(s)=\int_s^\infty L(u,u)\,du`. For the finite processes Markov's inequality gives a gap probability at least one minus the expected count. The product of Bernoulli failure probabilities bounds it above by the exponential of minus that count. Passing to the limit gives

$$`1-T(s)\le F_2(s)\le e^{-T(s)}.`

By Fubini for nonnegative functions, $`T(s)=\int_s^\infty(t-s)A(t)^2dt`. The exponential estimate implies $`T(s)\to0` at positive infinity. At negative infinity the contribution of any fixed interval of positive Airy mass grows at least linearly in $`|s|`.

Thus $`F_2` has the correct endpoint limits. It is nondecreasing by construction and continuous by the same dominated series argument on intervals bounded below. The limiting mass is entirely on the real line.

## Estimating a rare exceedance

The preceding bounds imply $`1-F_2(s)\sim T(s)` as $`s\to+\infty`. To evaluate the trace, put $`t=s+y/(2\sqrt s)` into its one dimensional integral. For fixed $`y\ge0`,

$$`\frac43(t^{3/2}-s^{3/2})\longrightarrow y.`

Convexity bounds the expression below by $`y` for all such $`y`. The Airy asymptotic holds with uniformly small relative error for $`t\ge s` as $`s` grows. Extract the powers of $`s` and the leading exponential. What remains is dominated by a constant times $`ye^{-y}` and converges to that function with integral one.

Consequently the right tail satisfies

$$`1-F_2(s)\sim\frac{e^{-4s^{3/2}/3}}{16\pi s^{3/2}}.`

This asymptotic concerns the limiting law. Transferring relative errors to thresholds growing with the matrix size requires extra uniform estimates.

## Where a nonlinear equation enters

Tracy and Widom identified the Fredholm determinant with a second expression. We invoke their Painlevé representation as a theorem. Let $`q` be the Hastings–McLeod solution of $`q''=s q+2q^3` with $`q(s)\sim\operatorname{Ai}(s)` as $`s\to+\infty`. Then

$$`\log F_2(s)=-\int_s^\infty(t-s)q(t)^2dt.`

In particular $`(\log F_2)''=-q^2`, so the limiting distribution function is log concave. Differentiating is legitimate by continuity and the decay at positive infinity.

Compare this expression with the elementary formula for $`T(s)`. At large positive thresholds the linear Airy solution already controls the leading tail. Across the full distribution it is replaced by a nonlinear solution that captures all orders of the determinant expansion. The identification itself requires more than the limiting oscillator equation.

## Why the centering matters

In our normalization Theorem 1 of Johnstone and Ma gives an absolute error bounded by $`C_b n^{-2/3}e^{-s}` for $`s\ge b` in the approximation of the largest eigenvalue distribution by $`F_2(s)`. We have proved convergence above and cite this sharper rate separately.

Suppose instead that we center the eigenvalue at $`2+c/n` for fixed $`c`. The original scaled threshold becomes $`s+cn^{-1/3}`. At fixed $`s` Taylor expansion gives the new probability as

$$`F_2(s)+c n^{-1/3}F_2'(s)+O_s(n^{-2/3}),`

with the implied constant also depending on $`c`. Smoothness follows from the Painlevé formula.

The limiting law stays the same, yet a change smaller than the natural fluctuation scale can dominate the finite size error. A numerical comparison of edge laws should always record the centering convention.

## Lean · Differentiating the Airy numerator

For the translated pair take $`a=A(u+t)` and $`b=A(v+t)` with first derivatives $`p,q` and second derivatives $`r,s`. This proof checks the algebra after applying the ordinary product rule and substituting the differential equations. The endpoint decay used to integrate the identity remains an analytic input.
-/

theorem dWronskian (u v t : ℝ)
    (a b p q r s : ℝ)
    (ha : r = (u+t)*a)
    (hb : s = (v+t)*b) :
    (r*b+p*q) - (p*q+a*s) =
      (u-v)*a*b := by
  rw [ha, hb]
  ring

/-!
# 30. When two spectral bands meet

## A quartic competition

Consider the invariant density proportional to $`e^{-n\operatorname{tr}V_t(H)}` with $`V_t(x)=x^4/4-tx^2/2` for real $`t`. For $`t>0` the potential has minima at $`\pm\sqrt t`. Must the spectrum already have two separated bands?

Divide the negative logarithm of the eigenvalue density by $`n^2`. Up to a constant the result is the discrete version of

$$`I_t(\mu)=\int V_t\,d\mu-\iint\log|x-y|\,d\mu(x)d\mu(y),`

with the diagonal omitted from the discrete interaction. The factor two in the pair energy has become the two possible orders of each pair.

We solve the continuum minimization problem explicitly and track where the support splits. Passing from a discrete gas to concentration around this continuum minimizer is a separate probabilistic theorem. A formal substitution of an atomic empirical measure gives infinite self energy.

## A certificate for equilibrium

For a compactly supported probability measure $`\mu` with bounded density, define its effective potential

$$`W(x)=V_t(x)-2\int\log|x-y|\,d\mu(y).`

Suppose $`W=\ell` on the support and $`W\ge\ell` everywhere else. For a competitor $`\nu` of finite fourth moment and finite logarithmic energy, put $`\sigma=\nu-\mu`. Direct expansion gives

$$`I_t(\nu)-I_t(\mu)=\int W\,d\sigma+J(\sigma),`

where $`J(\sigma)=-\iint\log|x-y|\,d\sigma(x)d\sigma(y)`. The first term is nonnegative because both probabilities have mass one and $`\mu` is supported on the minimum set.

The mixed logarithmic integral exists. Bounded density controls the singular part against $`\mu` uniformly in the other variable, while the fourth moment controls growth at infinity. It remains to prove positivity of the signed interaction on differences of probabilities.

## Positivity at zero total mass

Write $`\widehat\sigma(r)=\int e^{irx}d\sigma(x)`. For $`\varepsilon>0` integrate $`e^{-\varepsilon r}|\widehat\sigma(r)|^2/r` over $`r>0`. Since $`\sigma` has mass zero we can subtract one from $`\cos(r(x-y))` before interchanging integrals. The bound $`1-\cos u\le u^2/2` justifies Fubini.

The elementary integral needed is

$$`\int_0^\infty e^{-\varepsilon r}\frac{\cos(ar)-1}{r}dr=-\frac12\log(1+a^2/\varepsilon^2).`

Differentiate in $`a` and use the value at zero to verify it. The additive $`\log\varepsilon` disappears against the signed product. The remaining kernel converges to $`-\log|x-y|`, dominated for $`\varepsilon\le1` by a constant plus $`|\log|x-y||`.

Thus $`J(\sigma)=\int_0^\infty|\widehat\sigma(r)|^2dr/r` by monotone convergence on the Fourier side. Equality forces the continuous transform to vanish everywhere, hence $`\sigma=0` by Fourier uniqueness. The certificate gives a unique minimizer.

## Reading forces from a complex transform

Use $`G(z)=\int(z-y)^{-1}d\mu(y)` in this chapter, so $`G` is the negative of our usual Stieltjes transform. Off the support, $`W'(x)=V_t'(x)-2G(x)`. On an interior interval where the density is smooth one instead has

$$`W'(x)=V_t'(x)-2\operatorname{Re}G(x+i0).`

For justification, localize the density near $`x` with a smooth cutoff. In the localized logarithmic integral shift the derivative onto this smooth density by translating the integration variable. Integration by parts outside a symmetric interval of radius $`\epsilon` around $`x` gives the principal value, with boundary error $`O(\epsilon|\log\epsilon|)`.

The same principal value arises from the real part of $`G`. Subtract the density at $`x` on a symmetric neighborhood. Its constant part cancels by oddness and the remainder admits dominated convergence.

## A square root with one cut

Seek support $`[-a,a]`. Choose $`R(z)=\sqrt{z^2-a^2}` analytic off this interval, with $`R(z)\sim z` at infinity. Its upper boundary value inside is $`i\sqrt{a^2-x^2}`. Thus the candidate

$$`2G(z)=z^3-tz-(z^2+c)R(z)`

has the desired real part on the interval. A probability transform must start at $`1/z`. Expanding $`R=z-a^2/(2z)-a^4/(8z^3)+O(z^{-5})` and matching the linear and reciprocal coefficients gives

$$`c=a^2/2-t,\qquad 3a^4-4ta^2=16.`

The positive solution has $`a^2=2(t+\sqrt{t^2+12})/3`. These identities are necessary for this candidate. A transform also needs a nonnegative measure behind it, and the effective potential must satisfy its inequality beyond the cut.

## Checking the entire real line

Cauchy's formula on a contour surrounding the cut represents $`G` by its lower boundary value minus its upper value divided by $`2\pi i`, integrated against $`(z-x)^{-1}dx`. The large circle term vanishes by decay and the endpoint circles vanish by boundedness. Thus the candidate density is

$$`\rho_t(x)=\frac{(x^2+c)\sqrt{a^2-x^2}}{2\pi}`

on $`[-a,a]`, zero outside. Its mass is one by the expansion at infinity. The formula for $`a` shows $`c\ge0` precisely when $`t\le2`.

In that regime $`W` is constant on the interval by the force calculation and continuity of logarithmic potentials of bounded compact densities. Outside, $`W'=(x^2+c)R(x)` has the sign of $`x`. The certificate holds globally. For $`0<t<2` the two wells still share one band.

## Folding the two bands together

For $`t>2`, use a symmetric probability whose image under $`x\mapsto x^2` is the semicircle centered at $`t`. That semicircle has positive support coordinates because $`t-2>0`. Change of variables gives

$$`\rho_t(x)=\frac{|x|}{2\pi}\sqrt{4-(x^2-t)^2}`

where $`|x^2-t|\le2`, and zero elsewhere. Write $`\eta` for the shifted semicircle. Averaging the two signs of a square root gives

$$`2\int\log|x-y|\,d\mu(y)=\int\log|x^2-r|\,d\eta(r).`

Thus $`W(x)` equals half the effective potential for the shifted Gaussian field $`(r-t)^2/2` evaluated at $`r=x^2`, minus the constant $`t^2/4`.

The shifted semicircle has constant effective potential on its interval and larger values outside, as the next exercise verifies. The certificate therefore holds even against asymmetric competitors.

## Exercise on the Gaussian certificate

**Exercise.** Verify the shifted semicircle certificate and show that both quartic density formulas agree at $`t=2`.

**Solution.** Write $`u=r-t`. The transform of the shifted semicircle in the $`G` convention is

$$`G_\eta(r)=\frac{u-\sqrt{u^2-4}}2`

off the cut, with the square root asymptotic to $`u`. The jump formula gives the density $`\sqrt{4-u^2}/(2\pi)` and the reciprocal coefficient gives mass one.

Inside the interval the real part is $`u/2`, so the derivative of the effective potential vanishes. Outside the derivative is the chosen square root, negative to the left and positive to the right.

At $`t=2` the single interval parameters are $`a=2,c=0`. The folded expression contains $`\sqrt{4-(x^2-2)^2}=|x|\sqrt{4-x^2}`, giving the identical density $`x^2\sqrt{4-x^2}/(2\pi)` on that interval.

## The two critical scales

At criticality $`\rho_2(x)=x^2/\pi+O(x^4)` near zero. The equilibrium prediction for the number in $`[-h,h]` starts at $`2nh^3/(3\pi)`. A count of order one suggests distances $`n^{-1/3}`.

Approach the transition from above. The positive band starts at $`\sqrt{t-2}`. To move this endpoint by a microscopic distance from zero requires $`t-2` of order $`n^{-2/3}`.

Approach from below. Differentiating the formula for $`a^2` gives derivative one at $`t=2`, so

$$`c=(2-t)/2+O((2-t)^2).`

This constant competes with $`x^2` in the density on precisely the same parameter scale. The matching estimates explain the phrase double scaling. Both the spectral location and the potential vary with dimension. They predict exponents but do not determine the limiting correlations.

## A different role for Painlevé II

Bleher and Its proved a critical kernel limit for the quartic model. Claeys and Kuijlaars extended it to analytic confining potentials with a quadratic interior zero. Here is the critical quartic specialization of their Theorem 2.1.

Use weight $`e^{-NV_2(x)}` with $`n` particles and $`n^{2/3}(n/N-1)\to D`. Define $`b_n=(n/4)^{1/3}`. Locally uniformly in $`u,v`,

$$`b_n^{-1}K_{n,N}(u/b_n,v/b_n)\to K_{\rm crit}(u,v;s).`

In their normalization $`s=2^{-1/3}D`. Indeed $`\pi\rho_2''(0)/8=1/4` and the arcsine density of $`[-2,2]` at zero is $`1/(2\pi)`.

This cited kernel is built from the linear system associated with the Hastings–McLeod solution. At a regular soft edge Painlevé II described a gap probability. Here it enters already in the local correlation kernel.

## Lean · A band endpoint certificate

Write $`b=a^2` for the squared endpoint and impose the mass equation for the quartic density. When $`t\le2`, the positive solution satisfies $`b\le4`. The second calculation then controls the constant term of the density by showing that $`4b(b/2-t)` is nonnegative.
-/

theorem dQuartic (b t : ℝ)
    (hb : 0 < b) (ht : t ≤ 2)
    (hm : 3*b^2-4*t*b = 16) :
    0 ≤ b/2-t := by
  have h : b ≤ 4 := by
    by_contra! hn
    nlinarith [mul_nonneg hb.le
      (sub_nonneg.mpr ht)]
  by_contra! hn
  have e := mul_neg_of_pos_of_neg hb hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 4+b by linarith)]

/-!
## Figure 15 · The moment two bands touch

The plot compares the quartic equilibrium densities at $`t=1` in teal and $`t=2` in orange. At the critical value the density is $`x^2\sqrt{4-x^2}/(2\pi)` on $`[-2,2]`.

This zero has order two, in contrast to the cubic inverse of Chapter 24. Integrating over a centered interval of radius $`r` gives leading mass $`2r^3/(3\pi)`. The corresponding critical coordinate has size $`n^{-1/3}`. The same visual event of merging bands can hide different local scales.
-/

/-!
# 31. A point process in the complex plane

## Triangular coordinates for Ginibre matrices

Take an $`n\times n` matrix $`X` of independent circular complex Gaussians of mean zero and variance $`1/n`. Its density in complex matrix space is proportional to $`\exp(-n\operatorname{tr}XX^*)`. No symmetry relates entries across the diagonal.

The discriminant argument again gives simple spectrum almost surely. Order the eigenvalues and choose a unitary Schur representation

$$`X=UTU^*,\qquad T_{ii}=z_i,`

where $`T` is upper triangular. Indeed apply Gram–Schmidt to right eigenvectors in the prescribed order. Their successive spans are invariant and give the columns of $`U` up to phases.

Unlike an orthonormal eigenbasis, this frame retains interactions through the entries strictly above the diagonal. We first integrate out these coordinates to study eigenvalues, then recover them to analyze eigenvector sensitivity.

## A triangular Jacobian

In the moving frame the differential is $`dT+[\Omega,T]`, with $`\Omega=U^*dU`. For $`i>j` the lower entry equals

$$`(z_j-z_i)\Omega_{ij}+\sum_{k<j}\Omega_{ik}T_{kj}-\sum_{k>i}T_{ik}\Omega_{kj}.`

Every additional angular variable has greater distance below the diagonal. Order the lower coordinates by decreasing distance. The differential block is triangular, with complex multipliers $`z_j-z_i`. Each contributes squared modulus to real volume.

The upper entries including the diagonal have an identity block in $`dT`. Thus the full Jacobian, relative to invariant angular volume, contributes $`|\Delta(z)|^2` up to a constant. Local representatives of the frame modulo phases suffice. Changing representatives multiplies triangular entries by phases and preserves their volume.

Since $`\operatorname{tr}XX^*=\sum_{i\le j}|T_{ij}|^2`, the strictly upper entries remain independent circular Gaussians of variance $`1/n`, independent of the eigenvalues.

## The truncated exponential kernel

After random labeling, the planar eigenvalues have joint density proportional to $`|\Delta(z)|^2\prod_i e^{-n|z_i|^2}` with respect to ordinary area $`d^2z` in each coordinate. Polar integration gives orthogonality of distinct powers and

$$`\int_{\mathbb C}|z|^{2j}e^{-n|z|^2}d^2z=\frac{\pi j!}{n^{j+1}}.`

The radial substitution is $`r=n|z|^2`. Consequently the projection kernel is the Gaussian factor $`e^{-n(|z|^2+|w|^2)/2}` times

$$`\frac n\pi\sum_{j=0}^{n-1}\frac{(nz\overline w)^j}{j!}.`

In particular the diagonal divided by $`n` is at most $`1/\pi`. The full exponential would make it exactly constant on the entire plane. The cutoff at degree $`n-1` confines almost all the mass to a disk.

## The circular law in this model

Let $`P_\lambda` be Poisson with mean $`\lambda`. The expected empirical density is

$$`p_n(z)=\frac1\pi\Pr(P_{n|z|^2}<n).`

The law of large numbers gives the pointwise limit $`p(z)=\mathbf1_{\{|z|<1\}}/\pi` away from the unit circle. Both densities have mass one. Since $`\min(p_n,p)` converges almost everywhere to $`p` and is bounded by $`p`, its integral tends to one. Thus $`\int|p_n-p|\to0`.

For a bounded real test $`f`, the projection variance formula bounds $`\operatorname{Var} L_f` by $`2n\|f\|_\infty^2`, using the integrated squared kernel norm $`n`. After division by $`n^2` this tends to zero.

The empirical average therefore converges in mean square to the uniform disk average. This proof uses the exact Gaussian kernel and makes no assertion about universality for other entry distributions.

## A Gaussian boundary profile

Fix a direction and let $`|z_n|=1+s/\sqrt n` for fixed real $`s`. The relevant Poisson mean is $`\lambda_n=n+2s\sqrt n+s^2`. Standardizing the threshold gives $`(n-\lambda_n)/\sqrt{\lambda_n}\to-2s`.

A Poisson variable with this diverging mean, centered and divided by its standard deviation, converges to a standard Gaussian. For example, expand its log characteristic function $`\lambda_n(e^{it/\sqrt{\lambda_n}}-1-it/\sqrt{\lambda_n})` to obtain $`-t^2/2+o(1)`. Consequently

$$`p_n(z_n)\longrightarrow \pi^{-1}\Phi(-2s),`

where $`\Phi` is the standard normal distribution function.

This is a statement about the local expected density along a normal to the boundary. The largest radius searches simultaneously around the entire circumference. Its fluctuation law cannot be read off from this profile at a single direction.

## Translation in the interior

Fix $`|a|<1` and take $`z=a+u/\sqrt n`, $`w=a+v/\sqrt n` with bounded $`u,v`. The kernel in area coordinates $`u,v` is $`K_n(z,w)/n`. We may replace its truncated sum by the full exponential with uniformly vanishing absolute error.

Indeed after taking absolute values the tail is bounded by $`\pi^{-1}\Pr(P_{n|zw|}\ge n)`, using $`2|zw|\le|z|^2+|w|^2`. The mean stays below $`(1-\delta)n` for some $`\delta>0`, so Chebyshev suffices.

The resulting kernel, after canceling factors $`e^{i\sqrt n\operatorname{Im}(u\overline a)}` and their conjugates in determinants, is

$$`\frac1\pi e^{u\overline v-(|u|^2+|v|^2)/2}.`

Thus the limiting pair density equals $`(1-e^{-|u-v|^2})/\pi^2`. The short distance zero is again quadratic, now in planar distance.

## Independent radii after forgetting labels

Kostlan's identity gives a different route to radial statistics. Denote by $`G_k` independent gamma variables of shape $`k` and rate one, with density $`r^{k-1}e^{-r}/(k-1)!` on $`r>0`. Then as unordered collections,

$$`\{n|z_j|^2\}_{j=1}^n\ \overset{d}{=}\ \{G_k\}_{k=1}^n.`

To prove this, expand both Vandermonde determinants in the planar density. Integrating each angle kills every pair of permutations assigning different powers at that coordinate. Equal permutations have product sign one.

Under $`r_j=n|z_j|^2` the radial Jacobian is constant. Each surviving term is proportional to a product of gamma densities with the shapes permuted. The factorial normalization product is independent of the permutation. The joint law is therefore the uniform mixture of all those products.

## An exercise on the outer radius

**Exercise.** Show that $`R_n=\max_j|z_j|` converges in probability to one. Obtain an exponentially small bound for $`R_n>\sqrt a` at any fixed $`a>1`.

**Solution.** A shape $`k` gamma is the sum of $`k` independent mean one exponentials. For $`k\le n` it is stochastically bounded by a shape $`n` gamma. For $`0<t<1` the latter has moment generating function $`(1-t)^{-n}`.

A union bound and exponential Markov inequality with $`t=1-1/a` give

$$`\Pr(R_n>\sqrt a)\le n e^{-n(a-1-\log a)}.`

The exponent coefficient is strictly positive by strict concavity of the logarithm.

For $`0<b<1`, the event $`R_n<\sqrt b` requires $`G_n<nb` in the independent representation. Its probability tends to zero by the law of large numbers. Together these inequalities prove the claim.

## The nearest eigenvalue to zero

Let $`D_n=\sqrt n\min_j|z_j|`. An empty disk of scaled radius $`r` corresponds to all gamma variables exceeding $`r^2`. Integration by parts gives the exact probability

$$`\Pr(D_n>r)=\prod_{k=1}^n\left(e^{-r^2}\sum_{j=0}^{k-1}\frac{r^{2j}}{j!}\right),`

where each factor includes its own exponential and sum. Equivalently each factor is $`\Pr(P_{r^2}<k)`.

For fixed $`r>0` the sum of the deficits of all factors is $`\sum_{k\ge1}\Pr(P_{r^2}\ge k)=r^2`. The infinite product is therefore strictly positive. It is at most $`e^{-r^2}` by bounding each factor exponentially in its deficit.

These estimates also give uniform convergence on bounded radius intervals by comparison with the deficits at their upper endpoint. The infinite product defines a continuous limiting survival function.

## Conditioning at the origin

Condition on the first labeled eigenvalue being zero, using the continuous joint density divided by its positive marginal density there. The remaining Vandermonde gains the factor $`\prod_{j=2}^n |z_j|^2` in squared modulus. Thus every surviving radial power in the angular integration increases by one.

It follows that under this conditioning the unordered scaled squared radii have law

$$`\{n|z_j|^2:j\ge2\}\ \overset{d}{=}\ \{G_2,\ldots,G_n\}.`

The same change is visible in the projection kernel. Conditioning removes the normalized evaluation vector at zero. Since all positive powers vanish there, precisely the constant polynomial times the Gaussian factor disappears.

The missing shape one will determine the tail exponent of an eigenvector statistic. Removing the point from an unconditioned collection by an arbitrary labeling rule would give a different distribution.

## Lean · Angular averaging in the plane

For two complex coordinates $`(a,b)` and $`(c,d)` the interaction is their squared distance. Reversing the second vector preserves each radius. Averaging the two values removes the entire mixed part of the interaction. This is the two particle instance of angular cancellation before the radial powers are integrated.
-/

def dDist (a b c d : ℝ) : ℝ :=
  (a-c)^2 + (b-d)^2

theorem dReflect (a b c d : ℝ) :
    (dDist a b c d +
      dDist a b (-c) (-d))/2 =
      (a^2+b^2) + (c^2+d^2) := by
  unfold dDist
  ring

/-!
# 32. How unstable is a random eigenvalue?

## Two vectors for each eigenvalue

For a matrix $`X` with simple spectrum, choose right eigenvectors $`r_i` as the columns of an invertible matrix $`R`. Let $`\ell_i^*` be the rows of $`R^{-1}`. Then $`\ell_i^*X=z_i\ell_i^*` and $`\ell_i^*r_j=\delta_{ij}`. Define the diagonal overlap

$$`O_{ii}=\|\ell_i\|^2\|r_i\|^2.`

Rescaling a column rescales the corresponding dual row inversely, leaving $`O_{ii}` unchanged. Cauchy–Schwarz gives $`O_{ii}\ge1`. An orthonormal eigenbasis realizes equality simultaneously at all indices.

The rank one projection $`P_i=r_i\ell_i^*` has operator norm $`\sqrt{O_{ii}}`, attained on $`\ell_i/\|\ell_i\|`. Its range is the right eigendirection and its kernel contains every other right eigenvector. This projection can have very large norm even when the eigenvalues themselves lie inside a bounded disk.

## A first order measurement

Perturb $`X` to $`X+tE` for real $`t`. A simple eigenvalue extends differentiably near zero by the implicit function theorem applied to the characteristic polynomial. A differentiable eigenvector follows by solving a nonsingular minor system with one coordinate fixed.

Differentiate the eigenvector equation and multiply on the left by $`\ell_i^*`. The two terms involving the eigenvector derivative cancel, leaving

$$`z_i'(0)=\ell_i^*E r_i.`

Among complex perturbations of operator norm at most one the maximal absolute derivative equals $`\sqrt{O_{ii}}`. The upper bound is Cauchy–Schwarz and equality follows with $`E=\ell_i r_i^*/(\|\ell_i\|\|r_i\|)`.

Thus the diagonal overlap is a squared condition number in this convention. The estimate is infinitesimal. It need not predict finite displacements once two nearby eigenvalues begin to interact.

## An exact compensation identity

Define $`O_{ij}=(\ell_i^*\ell_j)(r_j^*r_i)`. These numbers are invariant under eigenvector rescaling and satisfy $`O_{ij}=\operatorname{tr}(P_iP_j^*)`. Since $`\sum_jP_j=I`, one obtains

$$`\sum_j O_{ij}=\operatorname{tr}P_i=1.`

Consequently a large diagonal overlap demands cancellation by off diagonal terms, which can be complex. For a normal matrix the overlap matrix is simply the identity.

To see the cancellation concretely, take an upper triangular two by two matrix with diagonal $`a,b` distinct and upper entry $`c`. Write $`d=c/(a-b)`. Its first projection has first row $`(1,d)` and zero second row, as direct multiplication confirms. The second is its complement.

The resulting diagonal overlaps are $`1+|d|^2` and the off diagonal overlaps both equal $`-|d|^2`. An eigenvalue collision amplifies each term while preserving the row sums.

## Following one Schur column at a time

Work in the triangular coordinates of complex Ginibre. Unitary conjugation preserves the overlaps. For the first diagonal entry $`z_1` the right eigenvector is $`e_1` and the normalized left row begins with $`b_1=1`.

The equation $`bT=z_1 b` gives successively

$$`b_k=\frac{\sum_{j<k} b_j T_{jk}}{z_1-z_k}.`

Put $`S_k=\sum_{j\le k}|b_j|^2`, so $`S_1=1` and $`S_n=O_{11}`. Given the diagonal and all earlier columns, the numerator is centered circular Gaussian with variance $`S_{k-1}/n`, by independence of the new column.

Dividing the numerator by its conditional standard deviation gives a standard complex Gaussian independent of the past. Indeed its conditional law is constant for every realization of the conditioning variables. Iterating produces independent innovations even though the original coefficients $`b_j` are dependent.

## A random product for sensitivity

Taking squared moduli in the recursion gives $`S_k=S_{k-1}(1+E_k/(n|z_1-z_k|^2))`, where $`E_k` are independent mean one exponentials independent of the spectrum. This proves the conditional product formula of Bourgade and Dubach,

$$`O_{11}\ \overset{d}{=}\ \prod_{k=2}^n\left(1+\frac{E_k}{n|z_1-z_k|^2}\right).`

Conditional expectation simply replaces every $`E_k` by one. A neighbor at a typical bulk distance $`n^{-1/2}` supplies a factor of order one. A much closer neighbor can create a large factor.

The multiplicative structure also warns against keeping only the nearest neighbor. Many small increments from larger distances can change the scale of the product. At the center the exact radial identity lets us retain all distances and still find a closed distribution.

## From gamma ratios to a beta variable

Condition on $`z_1=0` and take $`n\ge2`. By exchangeability of the exponential innovations we can use the independent radii in any order. Thus $`1/O_{11}` has the law of the product of independent ratios $`G_k/(G_k+E_k)` for $`2\le k\le n`.

Changing variables to ratio $`u` and sum $`v` gives Jacobian $`v`. The joint density factors into $`ku^{k-1}` on $`(0,1)` and a shape $`k+1` gamma density. The $`m`th moment of the product is therefore

$$`\prod_{k=2}^n\frac{k}{k+m}=\frac{n!(m+1)!}{(n+m)!}.`

These are exactly the moments of the beta density $`n(n-1)u(1-u)^{n-2}`. Polynomial approximation of continuous functions on $`[0,1]` gives uniqueness from moments. We have recovered the finite dimensional identity in Proposition 2.4 of Bourgade and Dubach.

## A heavy tail at a typical scale

For $`Y_n=n/O_{11}` under the same conditioning, the density on $`0<y<n` is

$$`\left(1-\frac1n\right)y(1-y/n)^{n-2}.`

At each positive $`y` it converges to $`ye^{-y}`. This limit has integral one, so the densities converge in $`L^1` by integrating their pointwise minima with the limiting density.

Taking reciprocals gives the distributional limit of $`O_{11}/n`. Its density on positive $`s` is $`s^{-3}e^{-1/s}`. The survival function is asymptotic to $`1/(2s^2)` at infinity, by integrating the leading power.

Thus the typical squared condition number grows linearly in dimension, and its fluctuations remain comparable to its scale. The limiting variable has a finite mean but infinite second moment. A sample variance is a particularly unstable diagnostic for this observable.

## Exercise on the cost of a second moment

**Exercise.** Under conditioning at zero, determine exactly which positive moments of $`O_{11}` are finite at fixed $`n\ge2`. Compute the first moment and compare it with the limiting mean after scaling.

**Solution.** From the beta density the moment of order $`p>0` equals

$$`n(n-1)\int_0^1 u^{1-p}(1-u)^{n-2}\,du.`

At one the exponent is nonnegative. At zero integrability requires $`1-p>-1`, precisely $`p<2`. In particular the second moment diverges logarithmically even before taking a large dimension limit.

For $`p=1` the integral is $`1/(n-1)`, so the exact mean is $`n`. The rescaled limiting variable is the reciprocal of a shape two gamma, whose mean after inversion equals $`\int_0^\infty e^{-y}dy=1`. Agreement of means follows here by explicit calculation. Distributional convergence alone would not ensure it.

## Moving away from zero

Condition on a labeled eigenvalue at a fixed $`a` with $`|a|<1`. The remaining density gains factors $`|z_j-a|^2`. Translating the center to zero restores radial factors there but changes the Gaussian potential to $`|z+a|^2`. Its linear term prevents the previous angular cancellation.

Bourgade and Dubach prove in Theorem 1.1 that, under this conditioning,

$$`\frac{O_{11}}{n(1-|a|^2)}\ \Longrightarrow\ G_2^{-1}.`

We cite the noncentral case. The local Ginibre kernel after translation is independent of $`a`, yet the condition number remembers the location through the factor $`1-|a|^2`.

The distinction arises naturally in the product formula. Bounded microscopic windows capture the nearest factors, while its logarithm also sums contributions from all larger annuli. Agreement of local eigenvalue correlations leaves those distant contributions to be estimated separately.

## Beyond circular Gaussian entries

For a concrete non-Gaussian case take independent entries $`(A+iB)/\sqrt{2n}` with independent copies of a centered, variance one, bounded real variable having a smooth density. At fixed $`|a|<1` attach to each nearby eigenvalue the mark $`s_j=O_{jj}/[n(1-|z_j|^2)]`.

By Theorem 1.1 of Osman, for smooth compactly supported $`f` on the plane and $`g` on the positive line, the expectation of $`\sum_j f(\sqrt n(z_j-a))g(s_j)` tends to

$$`\frac1\pi\int_{\mathbb C}f(u)d^2u\int_0^\infty g(s)s^{-3}e^{-1/s}ds.`

Only interior points matter for large $`n`. This is a tested intensity statement. It does not imply independence of marks at neighboring particles.

The proof in that work uses singular values of shifted matrices to study overlaps. Exact triangular independence has disappeared, but the same inverse gamma profile remains visible through Hermitian methods.

## Lean · A product from successive columns

Index the accumulated squared norm after the first column by zero. Each new Schur column increases it by its current value times the innovation divided by the scaled squared gap. The induction gives the exact product once this recurrence is supplied. The distribution and independence of innovations are separate probabilistic facts.
-/

theorem dOverlap (S R : ℕ → ℝ)
    (init : S 0 = 1)
    (step : ∀ k, S (k+1) =
      S k + S k * R k) (m : ℕ) :
    S m = ∏ k ∈ Finset.range m, (1+R k) := by
  induction m with
  | zero => simp [init]
  | succ k ih =>
    rw [Finset.prod_range_succ, step, ih]
    ring

/-!
## Figure 16 · A large condition number

The density of the limiting scaled diagonal overlap at the Ginibre origin is $`s^{-3}\exp(-1/s)` for $`s>0`. Its mode is $`1/3`, found by differentiating the logarithm. Its mean is one, seen by substituting $`r=1/s` in the integral.

The shaded part begins at one. Its probability is $`1-2/e` by the same substitution. The missing second moment comes from the far right tail, where multiplying the density by $`s^2` leaves an integrand asymptotic to $`1/s`.
-/

/-!
# Further problems

## How long a cycle remembers its signs

**Problem.** In the dense sign model of Chapter 6, independently replace each edge sign by a fresh fair sign with probability $`r`. Compare the old cycle statistic $`Z_k` with the new $`Z'_l` for $`k,l\ge3`. Compute their covariance and the mean squared change in the centered fourth trace.

**Solution.** For each edge the old and new signs have mean zero and product expectation $`1-r`. Distinct edges give independent pairs. Two cycles with unequal edge sets leave a sign appearing only once, so their product expectation vanishes. Equal edge sets identify the same unoriented cycle. Using the rooted orientation count gives

$$`\mathbb E Z_kZ'_l=\mathbf1_{k=l}\frac{(n)_k}{2k n^k}(1-r)^k`

for $`k,l\le n`. The deterministic terms in the fourth trace cancel. Its change is $`8(Z'_4-Z_4)` and its mean square is $`16(n)_4[1-(1-r)^4]/n^4`. Longer cycles lose correlation faster because every edge must retain its information.

## From walks to a resolvent without confinement

**Problem.** Suppose the empirical moments of Hermitian matrices converge almost surely to all semicircle moments. At fixed $`z` with $`\operatorname{Im}z=\eta>0` and $`|z|>2`, prove convergence of normalized resolvent traces directly by polynomial division. Allow exceptional eigenvalues of arbitrarily large magnitude.

**Solution.** Work on the event of simultaneous moment convergence. Truncate the geometric identity for $`(x-z)^{-1}` after the monomial of degree $`2k-1`. The exact remainder is

$$`\frac{x^{2k}}{z^{2k}(x-z)}.`

Its integrated absolute value under the empirical measure has limit superior at most $`C_k/(\eta |z|^{2k})`, where $`C_k` is the $`k`th Catalan number. The same bound holds for the semicircle measure. For fixed $`k` the polynomial integrals converge. Thus the limiting upper error is at most twice the displayed bound on the integral. Since $`C_k\le4^k`, sending $`k` to infinity finishes the proof. A geometric series applied separately at each eigenvalue might diverge.

## A population rank invisible at finite size

**Problem.** In Chapter 16 let $`a=\nu(\{0\})`. Find the atom at zero of the limiting companion law, even if every variance at every finite dimension is positive. Deduce the atom for the feature law.

**Solution.** Let $`u(t)` denote the limiting companion transform at $`-t`. By bounded convergence $`A=\lim_{t\downarrow0}t u(t)` is the atom sought. In the weighted equation the integral is at most $`1-a`, so $`A\ge1-c(1-a)`.

Whenever $`A>0` we have $`u(t)\to\infty`. Bounded convergence then makes the integral tend to $`1-a`, giving equality in the preceding bound. Combining positivity and this implication yields

$$`A=(1-c(1-a))_+.`

The identity $`A=c\mu_S(\{0\})+1-c` for the limiting laws gives feature atom $`\max(a,1-1/c)`. For example, taking half the variances equal to $`1/n` and the rest equal to one produces $`a=1/2` despite full population rank at every finite size.

## Recovering a log determinant from ridge

**Problem.** For the isotropic covariance law in Chapter 11 find the probability limit of $`p^{-1}\log\det(I+S/t)` for fixed $`t>0`. Express it using $`h=h(t)`.

**Solution.** The test $`\log(1+x/t)` is unbounded. Truncate it at its value at $`R`. The expected discarded integral is at most $`\log(1+R/t)/R` because the ratio to $`x` decreases and the empirical first moment has expectation one. The global law therefore gives the limiting integral $`J(t)` against the Marchenko–Pastur law.

Differentiation gives $`J'=h-1/t`. Using $`t=1/h-1/(1+ch)` we obtain

$$`\frac{d(J+\log t)}{dh}=-\frac1h+\frac{ch}{(1+ch)^2}.`

Integrating and using $`J\to0`, $`th\to1` as $`t\to\infty` yields $`J=-\log(th)+c^{-1}\log(1+ch)-h/(1+ch)`. Thus ridge responses at positive penalties determine a statistic sensitive to the whole spectrum.

## The energy missing from the diagonal

**Problem.** Fix $`|E|<2` and $`0<\alpha<1`. For $`z=E+i\eta`, $`\eta=n^{-\alpha}`, determine the probability limit of the scaled off-diagonal column energy $`\eta\sum_{k\ne j}|G_{kj}|^2` in the model of Chapter 19. Can the largest off-diagonal entry in a column be of smaller order than $`(n\eta)^{-1/2}`?

**Solution.** The Ward identity gives the exact expression

$$`\operatorname{Im}G_{jj}-\eta|G_{jj}|^2.`

Choose $`0<\tau<1-\alpha`. The bulk estimate applies at this height with errors tending uniformly to zero in probability. The diagonal stays bounded with overwhelming probability and its imaginary part tends to $`\pi\rho(E)>0`, uniformly over $`j`.

Thus every column simultaneously has scaled energy at least $`\pi\rho(E)/2` with probability tending to one. Its largest squared off-diagonal entry must be at least $`\pi\rho(E)/(2n\eta)`. This recovers the exponent of the upper estimate without a limiting distribution of individual entries.

## The mass of a detached state

**Problem.** In Chapter 22 take $`A=H+\theta vv^*` with $`\theta>1` and deterministic unit $`v`. Find the limit in probability of $`v^*(A-zI)^{-1}v` at fixed nonreal $`z` in the upper half-plane. What spectral weight does its limiting pole at $`x_\theta` predict?

**Solution.** Solve $`(A-zI)y=v` by moving the perturbation to the right and applying $`G`. Taking the inner product with $`v` gives a ratio with numerator $`v^*Gv` and denominator $`1+\theta v^*Gv`. The isotropic estimate yields the limit

$$`F(z)=\frac{s(z)}{1+\theta s(z)}.`

The denominator has positive imaginary part. At $`x_\theta=\theta+1/\theta` its continuation vanishes simply since $`s' (x_\theta)=1/(\theta^2-1)`. The residue of $`F` is $`-1/(\theta^2 s'(x_\theta))`. A mass $`a` contributes $`a/(x_\theta-z)`, so the predicted weight is $`1-\theta^{-2}`, matching the eigenvector computation. Fixed-height convergence alone would not identify a unique nearby eigenvalue.

## A Haar direction tests the resolvent

**Problem.** For deterministic Hermitian $`H` of size $`n\ge2` let $`v` be uniform on the complex unit sphere. Find the mean squared deviation of $`v^*G(z)v` from $`m(z)` for $`\operatorname{Im}z=\eta>0`.

**Solution.** In an eigenbasis, $`p_j=|v_j|^2` have common mean $`1/n`. Integrating the tail $`(1-t)^{n-1}` against $`2t` on $`[0,1]` gives $`\mathbb E p_j^2=2/(n(n+1))`. Expanding $`(\sum p_j)^2=1` and using exchangeability yields $`\mathbb E p_i p_j=1/(n(n+1))` for distinct indices.

Put $`a_j=(\lambda_j-z)^{-1}-m`. Since $`\sum a_j=0`, the off-diagonal sum of $`a_i\bar a_j` cancels the sum of squares. Thus $`\mathbb E|\sum p_j a_j|^2` equals $`\sum|a_j|^2/(n(n+1))`. By Ward this is

$$`\frac{\operatorname{Im}m/\eta-|m|^2}{n+1}.`

A bounded imaginary trace therefore gives the same square-root scale as the bulk isotropic estimate in mean square.

## A determinant with a growing relative error

**Problem.** For the complex Ginibre matrix of Chapter 31 at circular-law scale let $`D=|\det H|^2`. Find $`\mathbb E D` and $`\operatorname{Var}(D)/(\mathbb E D)^2`. Explain why dependence of the eigenvalues does not obstruct the calculation.

**Solution.** The determinant is the product of the eigenvalues even when the matrix is nonnormal. Its squared modulus ignores all angles and is invariant under permutation of radii. Kostlan’s identity therefore gives $`D` the law of $`n^{-n}\prod_{k=1}^n G_k` for independent gamma variables of shape $`k` and rate one.

Integrating their densities gives first moment $`k` and second moment $`k(k+1)`. Consequently $`\mathbb E D=n!/n^n` and

$$`\frac{\mathbb E D^2}{(\mathbb E D)^2}=\prod_{k=1}^n\frac{k+1}k=n+1.`

The relative variance equals $`n`. In particular the mean-normalized determinant fails to converge to one in mean square. This calculation alone leaves convergence in probability undecided.
-/

/-!
# Reading notes and formalization

## Words, cycles and sparse entries

**Chapters 1–5.** Terence Tao, [Notes 4, The semi-circular law](https://terrytao.wordpress.com/2010/02/02/254a-notes-4-the-semi-circular-law/). Compare the truncation strategy with the two distances between measures in Chapter 5. Check the diagonal convention before comparing finite moments.

**Chapter 6.** Greg Anderson and Ofer Zeitouni, [A CLT for a band matrix model](https://arxiv.org/abs/math/0412040). Their setting is wider than our independent signs. Track which double words still contribute when the entries have a spatial variance profile.

**Chapters 7–8.** Nathanaël Enriquez and Laurent Ménard, [Spectra of large diluted but bushy random graphs](https://arxiv.org/abs/1310.8216), Theorem 1. Jiaoyang Huang and Horng-Tzer Yau, [Edge Universality of Sparse Random Matrices](https://arxiv.org/abs/2206.06580), Theorems 1.6–1.7. Compare a deterministic expansion for fixed tests with a random displacement of extreme levels. The powers of degree depend on the sparsity convention.

## Sample covariance and prediction

**Chapters 9–12.** Pavel Yaskov, [The necessary and sufficient conditions in the Marchenko–Pastur theorem](https://arxiv.org/abs/1511.02711). Pay attention to the quantifier over orthogonal projections. Our proof needs the sufficient direction for one sequence of designs.

**Chapters 13–14.** Roman Vershynin, [Introduction to the non-asymptotic analysis of random matrices](https://arxiv.org/abs/1011.3027), treats singular values beyond the Gaussian estimate used here. Jinho Baik, Gérard Ben Arous and Sandrine Péché, [Phase transition of the largest eigenvalue for non-null complex sample covariance matrices](https://arxiv.org/abs/math/0403022), describe the distributional transition.

**Chapter 15.** Edgar Dobriban and Stefan Wager, [High-Dimensional Asymptotics of Prediction](https://arxiv.org/abs/1507.03003). Compare our conditional isotropic risk with the general covariance formulation. Keep test noise separate when comparing the minimum values.

## Directions and local estimates

**Chapters 14–16.** Alex Bloemendal, László Erdős, Antti Knowles, Horng-Tzer Yau and Jun Yin, [Isotropic Local Laws for Sample Covariance and Generalized Wigner Matrices](https://arxiv.org/abs/1308.5729). Bloemendal, Knowles, Yau and Yin, [On the principal components of sample covariance matrices](https://arxiv.org/abs/1404.0788). These papers trace how a directional estimate enters the analysis of a finite number of signals.

**Chapters 17–21.** Florent Benaych-Georges and Antti Knowles, [Lectures on the local semicircle law for Wigner matrices](https://arxiv.org/abs/1601.04055), especially Theorems 2.6, 2.8 and 2.9. Compare their uniform high probability input with the pointwise second-moment estimate in Chapter 20.

**Chapter 22.** Antti Knowles and Jun Yin, [The Isotropic Semicircle Law and Deformation of Wigner Matrices](https://arxiv.org/abs/1110.6449). Look for the step that replaces the sign-symmetry argument.

## Stability and cusp statistics

**Chapter 23.** Oskari Ajanki, László Erdős and Torben Krüger, [Universality for general Wigner-type matrices](https://arxiv.org/abs/1506.05098) and [Stability of the Matrix Dyson Equation and Random Matrices with Correlations](https://arxiv.org/abs/1604.08188). Compare positivity for an equation on vectors with an equation acting on whole matrices. The fixed-height contraction in the book degenerates at small imaginary part.

**Chapter 24.** Erdős, Krüger and Dominik Schröder, [Cusp Universality for Random Matrices I](https://arxiv.org/abs/1809.03971), Theorem 2.3. László Erdős, Joscha Henheik and Volodymyr Riabov, [Cusp Universality for Correlated Random Matrices](https://arxiv.org/abs/2410.06813), Theorem 2.13. Track the symmetry class and the type of convergence of correlation functions. A local density approximation does not itself identify the point process.

## Projections and the soft edge

**Chapters 25–28.** J. Ben Hough, Manjunath Krishnapur, Yuval Peres and Bálint Virág, [Determinantal Processes and Independence](https://arxiv.org/abs/math/0503110). Restriction to a set turns a projection into a positive contraction. Its eigenvalues are the Bernoulli parameters in the count.

**Chapter 29.** Iain Johnstone and Zongming Ma, [Fast approach to the Tracy-Widom law at the edge of GOE and GUE](https://arxiv.org/abs/1110.0108), Proposition 1 and Theorem 1. Check the variance convention and the shift of the turning point. For Airy asymptotics consult the [NIST Digital Library of Mathematical Functions, Section 9.7](https://dlmf.nist.gov/9.7).

Craig Tracy and Harold Widom, [Airy Kernel and Painlevé II](https://arxiv.org/abs/solv-int/9901004), equation 24. The passage from an integral operator to a nonlinear differential equation uses structure beyond positivity of the Gram kernel.

## Singular potentials and unstable vectors

**Chapter 30.** Pavel Bleher and Alexander Its, [Double scaling limit in the random matrix model](https://arxiv.org/abs/math-ph/0201003). Tom Claeys and Arno Kuijlaars, [Universality of the double scaling limit in random matrix models](https://arxiv.org/abs/math-ph/0501074), Theorem 2.1. Compare the regularity required away from the critical zero with the explicit quartic calculation.

**Chapters 31–32.** Paul Bourgade and Guillaume Dubach, [The distribution of overlaps between eigenvectors of Ginibre matrices](https://arxiv.org/abs/1801.01219), Proposition 2.4 and Theorem 1.1. Mohammed Osman, [Universality for Diagonal Eigenvector Overlaps of non-Hermitian Random Matrices](https://arxiv.org/abs/2409.16144), Theorem 1.1. Compare exact conditioning at zero, conditioning away from zero and integration against a local test. Transitioning between these formulations requires control uniform in the conditioning point.

## Reading a Lean laboratory

The module uses Lean 4.36.0 with Mathlib at the repository revision. All declarations are in namespace P9. A laboratory reports an implication from its written hypotheses. For example, sTest sums a finite weighted ensemble with a specified covariance. It does not assert a concentration estimate for an arbitrary law.

Read the type before the proof. Braces around a parameter indicate inference from context. The vertical turn in a calculation is often a rewrite by an earlier equality. The ring tactic normalizes polynomial identities. The linarith and nlinarith tactics turn inequalities into checkable arithmetic consequences. Induction in dOverlap builds a product one factor at a time.

A reproducibility check must elaborate the source and inspect the axiom dependencies. The accompanying proof index records declaration names and locations. The axiom report distinguishes ordinary Lean foundations from any additional assumptions.

## From source to theorem

The module begins with the following imports and local settings. To replay a laboratory separately, put its declarations below this preamble together with any definitions it uses and close the namespace with the command end P9. In the repository check the full module before running the separate audit.

The audit reports transitive dependencies. Standard Lean foundations that may appear include propositional extensionality, classical choice and quotient soundness. A successful audit checks the listed declarations. Verifying the correspondence between those types and the claims made in prose requires mathematical reading.
-/

end P9
