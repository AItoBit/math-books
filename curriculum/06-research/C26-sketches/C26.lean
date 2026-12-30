import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Randomized Numerical Linear Algebra

Sketches, solvers and spectral estimates

AItoBit Mathematics Series · Research · C26 · Working edition

# Preface

Suppose a matrix is about to disappear. A simulation is overwriting yesterday's fields. There is time for one pass and enough memory for a few dozen vectors. Which questions about the matrix could you still answer tomorrow?

If the question is known, the best use of that pass might be entirely deterministic. Save the product with the requested vector. If the question comes later, a random projection can save information about a whole family of future questions. This is a promise about a family, a probability and a measure of error. Each is part of the mathematics. Omitting any of them can turn a correct argument into bad numerical advice.

The most useful distinction in this book is between a random event and its deterministic consequences. First fix a sketch that satisfies a geometric inequality. Derive what it implies for a least-squares fit, a spectrum or a stopping rule. Then ask how to buy the event with an affordable distribution. This order keeps the roles of probability and linear algebra visible. It also gives a place to check the effects of rounding and the costs of reading the input.

One particularly revealing example uses a diagonal matrix. A single vector of random signs returns its trace exactly. Apply an orthogonal change of coordinates and the eigenvalues stay fixed, yet a sign estimate can become noisy. Removing a low-rank part before sampling now helps. Put the matrix back into its original basis and the same extra work can hurt. Chapter 24 measures both effects at equal product cost. The proof that predicts the change in variance is in Chapter 19. Chapter 28 checks its finite rational version in Lean.

## Audience and prerequisites

This volume follows C3, Numerical Linear Algebra, and P8, High-Dimensional Probability. Readers should be able to use a thin QR factorization, a singular value decomposition, orthogonal projectors and a pseudoinverse. The probabilistic prerequisites include conditional expectation, moment generating functions, elementary Gaussian laws and independence. We derive the specific finite-dimensional estimates needed repeatedly. Named results used without proof are identified where they enter. The source guide supplies links to the relevant papers.

The short problems are part of the argument. A productive first reading follows each proof with an attempt to break it. Can the input depend on the sketch? Can a residual be tiny even if the coefficients are wrong? Can the failure probability be made smaller after inspecting all the samples? Many exercises construct exactly the obstruction that explains a hypothesis. Every numbered exercise has a hint and a worked solution.

## Three routes through the material

*A solver seminar.* Begin with Chapters 1, 3 and 5. Compare leverage sampling in Chapter 7 with the two guarantees for regression in Chapters 8 and 9. Work through the triangular solves of Chapter 10 by hand before looking at the experiment with nearly dependent columns in Chapter 24. Add Chapters 11 and 12 for regularization and iterative methods. Chapters 26 and 29 give exact identities that survive changes of solver.

*A spectral methods course.* Read the norm and cost conventions first. Then take Chapters 13 through 16 as a unit. Try to design a one-pass algorithm before reading the second half of Chapter 16. Continue with Chapters 18 through 23 for positive matrices, trace estimation, validation and quadrature. The proof of the Hutch++ estimate is a useful place to test whether the role of the pseudoinverse in Chapter 14 is clear.

*A reading group on randomness.* Compare the finite cloud of Chapter 2 with the entire subspace of Chapter 3. Track the price of dependence in Chapters 4 through 6. Read the probability calculations of Chapters 9, 14 and 19 together. End by auditing the conditional laws used in Chapters 20 and 21. The repeated probe experiment in Chapter 24 gives a compact counterexample to a tempting validation rule.

# Notation and conventions

A real matrix $`A` has $`m` rows and $`n` columns unless the discussion specifies a square matrix of order $`n`. Its $`i`th row is $`a_i^\top`. The transpose is $`A^\top` and the Moore–Penrose inverse is $`A^\dagger`. An orthonormal basis matrix has orthonormal columns. Thus $`QQ^\top` projects onto its range even when $`Q` is rectangular. An empty basis represents the zero subspace. We use thin factorizations unless a full orthogonal completion is required.

*Norms and order.* For a vector, the unsubscripted norm is Euclidean. For a matrix, the spectral norm $`\|A\|_2` is its largest singular value and the squared Frobenius norm $`\|A\|_F^2` is the sum of all squared singular values. The notation $`B\preceq C` for symmetric matrices means that $`C-B` is positive semidefinite. The abbreviation PSD has that meaning. Singular values are ordered from largest to smallest. The notation $`A_k` permits any best truncation at a tie.

*Dimensions.* The symbol $`s` often denotes the number of rows of a left sketch $`S`. A right test matrix $`\Omega` typically has $`\ell=k+p` columns for target rank $`k` and oversampling $`p`. The symbol $`r` may count independent replicates in a sampling calculation or denote rank in a factorization. Its role is specified in each calculation. We count a product with a block of ten vectors as ten vector products and distinguish that cost from a pass over the data.

*Probability.* The symbols $`\epsilon` and $`\varepsilon` both denote an accuracy parameter, usually in $`(0,1)`. The parameter $`\delta` bounds failure probability. Gaussian entries are standard normal before any displayed scaling. A sign vector has independent coordinates, each equally likely to be $`1` or $`-1`. Unless stated otherwise the input is fixed before drawing a random map. An assertion holding for each fixed input need not hold for a data-dependent input chosen after observing the map.

*Precision.* A formula for exact arithmetic carries no implicit floating-point guarantee. For instance, a thin QR can produce an excellent preconditioner in exact arithmetic while solving with the computed triangular factor amplifies a component of the error. The numerical experiments report observed errors in their particular environment. They supplement the proofs and are reproducible from the accompanying program and data.

## Reading the formal chapters

The last five chapters are executable parts of the same Verso manuscript as the preceding text. Each chapter starts by giving the domain and assumptions of the statements it checks. Natural-number indices start at zero in the code. Integer or rational coordinates make finite identities exact. The checks cover signed accumulation, normal equations, orthogonal approximation, moments on a finite sign cube and a variational bound from a residual.

The scope is deliberately explicit. For example, an implication from the laws of a projector can be checked without constructing a numerical singular value decomposition. A calculation of a finite average can be checked without an analytic theory of Gaussian concentration. Neither proof establishes stability of compiled numerical software. The proof index links each checked declaration to a source line and a page. Its accompanying axiom report lists the dependencies returned by Lean.

The printed figures use the number of the chapter they accompany. In the cover calculation the sixteen rows of an unnormalized Sylvester matrix are assigned signs and sent to six buckets. The color of each path gives the sign of the update. On the right the area of each colored circle represents the magnitude of a sum. The faint points mark zeros. One bucket is empty, a possibility the model in Chapter 5 must allow.

# 1. What can one pass preserve?

A sensor delivers one row of a matrix at a time. At the end of the day an analyst will supply a vector $`x` and ask for the energy $`\|Ax\|_2^2`. Tomorrow the question may concern an entirely different $`x`. Storing every row is possible in principle. A second option is to keep the Gram matrix $`A^\top A`. A third option is to store a much shorter matrix whose action permits an approximate answer. Which option is economical depends on the number of possible questions, the geometry of the rows and the way they arrive.

Take $`A\in\mathbb R^{m\times n}` and write its rows as $`a_i^\top`, so $`a_i\in\mathbb R^n`. A left sketch is $`SA` for a matrix $`S\in\mathbb R^{s\times m}`. We use real arithmetic in the proofs. In a cost model a scalar occupies one word, and an addition or multiplication takes one operation. An assertion about accuracy in this model needs a further argument to imply numerical stability in floating point.

## The price of reading the matrix

Computing the upper triangle of the Gram matrix takes $`n(n+1)/2` products per dense row and the same number of additions into an initially zero array. The running sum

$$`A^\top A=\sum_{i=1}^m a_i a_i^\top`

requires one pass and $`n(n+1)/2` scalar accumulators. A row containing $`d_i` nonzeros contributes only $`d_i(d_i+1)/2` products if its support is available. The sum of these counts can be much larger than the input size $`\operatorname{nnz}(A)=\sum_i d_i`, even for a sparse matrix.

For a given sketch, accumulate instead

$$`SA=\sum_{i=1}^m S_{:i}a_i^\top,`

where $`S_{:i}` denotes column $`i`. A dense column costs $`sd_i` products and $`sd_i` additions. A column with one nonzero entry, equal to a sign, costs only $`d_i` signed additions. Both schemes require room for the result, up to $`sn` words, and a way to recover the sketch column. If rows arrive just once in order, independent columns can be generated and consumed on the fly. If individual entries are updated repeatedly, the same column must be recovered on every visit to row $`i`. Fresh randomness on each visit changes the mathematical operator.

*Example 1.1.* Let $`m=10^7`, $`n=400` and suppose every row has twenty nonzeros. Building the Gram matrix by sparse outer products uses $`2.1` billion products and $`80{,}200` accumulators. A one-sign sketch with $`s=2{,}000` uses $`200` million signed updates and $`800{,}000` dense output locations. The sketch saves arithmetic on ingestion while consuming more storage. These figures say nothing yet about whether $`2{,}000` rows meet an error target. Initialization, generation of signs and later operations on the result remain to be charged.

In a matrix-free problem the only interface may be a routine for applying $`A` to a vector. Calling it on the $`n` standard basis vectors recovers the columns. Access to $`A^\top` changes the cost of forming $`SA`, since each row of the sketch can be obtained with one transpose call. A block routine may amortize the cost of $`s` applications over one physical read. A count of vector products is therefore distinct from a count of passes. For a broad account of the algorithms and these computational choices see \[A-MT\].

## Norms, rank and alignment

For a vector we use the Euclidean norm. For a matrix $`B` define

$$`\begin{aligned} \|B\|_2&=\max_{\|x\|_2=1}\|Bx\|_2,\\ \|B\|_F^2&=\sum_{i,j}B_{ij}^2 =\operatorname{tr}(B^\top B). \end{aligned}`

The first is the spectral norm and the second is the squared Frobenius norm. The singular value decomposition of a rank $`r>0` matrix $`A` in compact form is $`A=U\Sigma V^\top`, where $`U` is $`m\times r`, $`V` is $`n\times r`, both have orthonormal columns and $`\Sigma` is diagonal with positive entries $`\sigma_1\ge\cdots\ge\sigma_r`. One obtains this factorization by diagonalizing $`A^\top A` on its positive eigenspaces and setting $`u_j=Av_j/\sigma_j`. The eigenvector equations make the $`u_j` orthonormal, and on the remaining nullspace both sides vanish.

Expanding $`x` in the right singular directions shows $`\|A\|_2=\sigma_1`. Taking the trace gives $`\|A\|_F^2=\sum_j\sigma_j^2`. Their squared ratio

$$`\operatorname{sr}(A)=\frac{\|A\|_F^2}{\|A\|_2^2}`

is the stable rank, set to zero for the zero matrix. For nonzero $`A` it is between one and $`r`. For a diagonal matrix with entries $`1,\tau,\ldots,\tau`, where $`0<\tau\le1`, it equals $`1+(r-1)\tau^2`. Taking $`\tau=1/r` keeps it below two as $`r` grows without bound. A small stable rank is helpful for some additive error estimates. A uniform relative guarantee on all directions must still treat the smallest singular directions.

For compatible matrices $`B,C`, the definition gives $`\|BC\|_2\le\|B\|_2\|C\|_2`. Apply the same vector bound to each column of $`C` and sum squares to obtain $`\|BC\|_F\le\|B\|_2\|C\|_F`. Transposition gives the other mixed bound $`\|BC\|_F\le\|B\|_F\|C\|_2`. These inequalities let us isolate the random part of an error before estimating its size.

## A deterministic certificate

For real symmetric matrices $`B,C` of the same size, write $`B\preceq C` when $`x^\top(C-B)x\ge0` for every $`x`. Throughout, $`0<\varepsilon<1` measures relative distortion of *squared* lengths. Fix any realization of $`S` for now.

*Proposition 1.2.* For nonzero $`A` with compact left singular basis $`U`, the following three conditions are equivalent. Every vector $`x\in\mathbb R^n` satisfies

$$`\left|\|SAx\|_2^2-\|Ax\|_2^2\right| \le\varepsilon\|Ax\|_2^2.`

The two Gram matrices satisfy

$$`\begin{aligned} (1-\varepsilon)A^\top A &\preceq A^\top S^\top SA\\ &\preceq(1+\varepsilon)A^\top A. \end{aligned}`

Finally the symmetric error on coordinates of the range satisfies

$$`\|U^\top S^\top SU-I_r\|_2\le\varepsilon.`

*Proof.* The order inequalities are the two sides of the squared-length test expanded as quadratic forms. Write $`Ax=Uy`. Every $`y\in\mathbb R^r` occurs, since $`x=V\Sigma^{-1}y` produces it. The test therefore asks that $`|y^\top E y|\le\varepsilon\|y\|_2^2` for $`E=U^\top S^\top SU-I_r`. For symmetric $`E` the maximum of the absolute quadratic form on the unit sphere equals the largest absolute eigenvalue, by orthogonal diagonalization and evaluation at an extremal eigenvector. This is its spectral norm.

Any orthonormal basis of the same range gives the same test because changing basis conjugates the error by an orthogonal matrix. When $`A=0` the first two conditions always hold and no test is needed. Otherwise the test forces $`SU` to have full column rank and consequently $`s\ge r`. Also $`\ker(SA)=\ker A`, since the lower inequality detects every nonzero output.

*Corollary 1.3.* For $`u,v` in the range of $`A`, the certificate implies

$$`|\langle Su,Sv\rangle-\langle u,v\rangle| \le\varepsilon\|u\|_2\|v\|_2.`

*Proof.* Write $`u=Uy` and $`v=Uz`. The left side becomes $`|y^\top E z|`, bounded by $`\|y\|_2\|E\|_2\|z\|_2` by Cauchy–Schwarz. The coordinate map is an isometry.

In contrast, checking only individual column lengths can fail even for orthogonal input columns. Take $`A=I_2` and $`S=(1,1)`. Both column tests are exact, but $`S` kills $`(1,-1)^\top`. The missing quantity is the cross term. An additive bound on the full Gram error can fail to give the relative test as well. For $`A=\operatorname{diag}(1,\tau)` and $`S=(1,0)` the spectral norm of the Gram error is $`\tau^2`. The relative squared error in the second direction is one for every $`\tau>0`.

## Which event has high probability?

Let $`0<\delta<1` denote an allowed failure probability. A guarantee for each fixed $`x` can have a different exceptional set of sketches for every $`x`. To answer arbitrary questions selected after forming the sketch, one sufficient guarantee is that the single event in Proposition 1.2 hold with probability at least $`1-\delta`. We always condition on the input first unless a joint data model is specified.

A useful property of many sketch distributions is isotropy, $`\mathbb E[S^\top S]=I_m`. It gives $`\mathbb E\|Su\|_2^2=\|u\|_2^2` for each fixed $`u`. It also gives the unbiased matrix identity $`\mathbb E[A^\top S^\top SA]=A^\top A`. Neither rules out very large errors. A row sampled uniformly from the rows of $`\sqrt m I_m` is isotropic. For any coordinate vector the output energy is zero with probability $`1-1/m` and $`m` otherwise.

Two elementary inequalities will convert calculations into guarantees. For a nonnegative random variable $`Z`, $`t\Pr\{Z\ge t\}\le\mathbb E Z` for $`t>0`, by bounding $`Z` below by $`t` on the stated event. This is Markov's inequality. Applying it to the squared deviation from a mean gives Chebyshev's inequality. For any finite list of events, the indicator of their union is bounded above by the sum of their indicators. Taking expectations gives the union bound, requiring no independence. Chapter 2 will apply Markov to an exponential and then use this union bound over a finite list. Chapter 3 will replace an infinite family of tests by a carefully chosen finite one.

## When arithmetic changes the certificate

Suppose a random choice has already yielded a sketch satisfying Proposition 1.2. The machine stores $`Y=SA+F`, where $`F` records all perturbations including any error in forming $`S`. The right way to measure $`F` for this application depends on where the questions originate.

*Proposition 1.4.* Suppose $`\|Fx\|_2\le\rho\|Ax\|_2` for every $`x`. Then

$$`\begin{aligned} \big|\|Yx\|_2^2-\|Ax\|_2^2\big| &\le \eta\|Ax\|_2^2,\\ \eta&=\varepsilon+2\rho\sqrt{1+\varepsilon}+\rho^2. \end{aligned}`

For nonzero $`A` a finite $`\rho` exists exactly when $`\ker A\subseteq \ker F`. The least such value is $`\|FV\Sigma^{-1}\|_2`.

*Proof.* Expand the square of the sum. Its mixed term has absolute value at most $`2\|SAx\|_2\|Fx\|_2`, and the upper embedding bound controls the first factor. Adding the original error and the perturbation square gives the stated result. A finite bound forces $`Fx=0` whenever $`Ax=0`. Conversely under the kernel inclusion write $`y=\Sigma V^\top x`. Then $`Ax=Uy` and $`Fx=FV\Sigma^{-1}y` because $`x-VV^\top x` is in the kernel. Every $`y` occurs, proving the formula for the least constant.

For full column rank a sufficient estimate is $`\rho=\|F\|_2/\sigma_r`. The division can be necessary. Take $`A` diagonal with entries $`1,\tau` for $`0<\tau<1`, take $`S=I` and perturb only the second diagonal entry by $`-\tau`. This changes the matrix by a fraction $`\tau` of its norm while destroying the second direction completely. A bound on absolute error alone is particularly hard to interpret near a change of rank.

Here is one source of an absolute bound. Assume exact stored inputs and ordinary sequential dot products, with each elementary product and addition multiplied by a factor $`1+\theta`, $`|\theta|\le u<1`. Exclude overflow and underflow. If the first product initializes the accumulator, expansion of the recurrence expresses every final term as the corresponding exact product times at most $`m` factors. The first term sees one multiplication and $`m-1` additions. Later terms see no more. Each cumulative factor differs from one by at most $`(1+u)^m-1`, since the upper binomial expansion dominates the downward deviation. Thus, with absolute values taken entrywise,

$$`|F|\le \big((1+u)^m-1\big)|S|\,|A|.`

Taking Frobenius norms bounds $`\|F\|_2` as well. Substantial cancellation in $`SA` can make this pessimistic. It nevertheless identifies what additional estimates are needed before a probability statement about exact sketches can certify the output of an implementation.

## Exercises on access and quantifiers

*Exercise 1.1.* Show that a deterministic algorithm with only forward products $`Ax` needs at least $`n` queries in the worst case to distinguish the zero matrix from an arbitrary nonzero matrix with certainty. The queries may be adaptive. Does the proof apply to a fixed matrix tested against one random Gaussian vector?

*Hint.* Follow the sequence of responses to the zero matrix.

*Solution 1.1.* If fewer than $`n` queries are used on that path, take a nonzero vector $`v` orthogonal to every queried vector and any nonzero $`u\in\mathbb R^m`. The matrix $`uv^\top` gives the same zero responses. Inductively the deterministic procedure makes exactly the same queries and returns the same answer, a contradiction. For a fixed nonzero matrix the kernel is a proper linear subspace and a Gaussian vector with nonsingular covariance hits it with probability zero. The adversarial matrix in the deterministic proof depended on the actual queries.

*Exercise 1.2.* Suppose an isotropic sketch has one row $`\sqrt{m}\,e_i^\top` chosen uniformly. Average $`s` independent copies of its energy estimate for $`e_1`. Compute the variance and the probability that the answer is zero.

*Hint.* Count the number of selections of index one.

*Solution 1.2.* The count $`B` has a binomial distribution with parameters $`s,1/m`. The answer is $`mB/s`, so its mean is one and its variance is $`m^2s(1/m)(1-1/m)/s^2=(m-1)/s`. It vanishes with probability $`(1-1/m)^s`. For $`s` much smaller than $`m` this probability is at least $`1-s/m` by the union bound. Averaging preserves unbiasedness but does not quickly solve this example.

*Exercise 1.3.* From Proposition 1.2 derive bounds for every singular value of $`SA` in terms of the corresponding singular value of $`A`. Count zeros by padding to $`n` singular values.

*Hint.* Apply the maximum over subspaces of the minimum Rayleigh quotient.

*Solution 1.3.* On each $`j`-dimensional subspace, take the minimum over its unit vectors in both Gram inequalities. Maximizing over those subspaces preserves each inequality. For a symmetric matrix with decreasing eigenvalues this maximum of minima is the $`j`th eigenvalue. The first $`j` eigenvectors attain it, and every such subspace meets the span of eigenvectors $`j` through $`n` nontrivially. The Gram eigenvalues are squared singular values, so the factors after taking roots are $`\sqrt{1-\varepsilon}` and $`\sqrt{1+\varepsilon}`, including the zero cases.

*Exercise 1.4.* Suppose rows are divided into two blocks, stored separately. Determine when adding two local sketches produces a sketch of the stacked matrix. Explain why adding two sketches of entry updates under unrelated randomness can fail.

*Hint.* Split the columns of $`S` according to the row partition.

*Solution 1.4.* For stacked blocks $`A_1,A_2`, take $`S=[S_1\ S_2]`. Then $`SA=S_1A_1+S_2A_2`. Local blocks may be independently sampled if this is their prescribed joint law in $`S`. If the workers instead hold overlapping updates $`B_1+B_2` on the same rows, the same map must act on common coordinates for a linear sketch of the sum. Updates $`B,-B` should cancel exactly. Distinct maps can give $`(S_1-S_2)B\ne0` even though the data sum to zero.

# 2. A Gaussian ruler for a finite cloud

There are nearly half a million pairwise distances among a thousand observations. Can one compress all observations with the same random matrix and protect every distance? Dependence seems severe because even disjoint pairs use the same random entries. A calculation for one vector and an elementary inequality already suffice for the existence theorem. A closer calculation of the dependence will tell us when repeated measurements do little to improve accuracy.

## The law of one measurement

Let $`S=s^{-1/2}G` where $`G` is $`s\times m` with independent real standard normal entries and $`s` is a positive integer. Write $`g_j^\top` for its rows before normalization. The density of $`g_j` is proportional to $`\exp(-\|g_j\|_2^2/2)`, invariant under orthogonal changes of coordinates since they preserve length and have absolute determinant one. For fixed nonzero $`u` rotate its direction onto the first coordinate. Then the $`s` scalar products $`g_j^\top u/\|u\|_2` are independent standard normal variables. Thus

$$`Z=\frac{\|Su\|_2^2}{\|u\|_2^2} \quad\text{has law}\quad \frac{1}{s}\sum_{j=1}^s X_j^2`

for independent $`X_j` of that law. In particular $`sZ` has the chi-square distribution with $`s` degrees of freedom. No parameter of the distribution depends on $`m` or on the length of $`u`. The zero vector is preserved exactly and requires no ratio.

For one standard normal variable $`X` and real $`\lambda<1/2`, completing the coefficient of the square in the Gaussian integral gives

$$`\begin{aligned} \mathbb E e^{\lambda X^2} &=\frac1{\sqrt{2\pi}}\int_{\mathbb R} e^{-(1-2\lambda)t^2/2}\,dt\\ &=(1-2\lambda)^{-1/2}. \end{aligned}`

The change of variable is $`v=t\sqrt{1-2\lambda}`. For $`\lambda\ge1/2` the integral diverges. Differentiating twice at zero gives $`\mathbb E X^2=1` and $`\mathbb E X^4=3`, justified by integrability of a polynomial times $`e^{-t^2/4}` for parameters near zero. Independence now gives $`\mathbb E Z=1` and $`\operatorname{Var}(Z)=2/s`. Chebyshev would bound the failure probability by $`2/(s\varepsilon^2)`. To protect many pairs we will need much faster decay in $`s`.

## Spending the exponential moment

*Theorem 2.1.* For $`0<\varepsilon<1` define

$$`\begin{aligned} b_+(\varepsilon)&=\varepsilon-\log(1+\varepsilon),\\ b_-(\varepsilon)&=-\varepsilon-\log(1-\varepsilon). \end{aligned}`

The Gaussian ratio above satisfies

$$`\begin{aligned} \Pr\{Z\ge1+\varepsilon\} &\le e^{-s b_+(\varepsilon)/2},\\ \Pr\{Z\le1-\varepsilon\} &\le e^{-s b_-(\varepsilon)/2}. \end{aligned}`

Consequently $`\Pr\{|Z-1|\ge\varepsilon\}\le 2e^{-s\varepsilon^2/12}`.

*Proof.* For $`a>1` and $`0<\lambda<1/2`, apply Markov's inequality to $`e^{\lambda s Z}` at threshold $`e^{\lambda sa}`. The product of independent moments gives the upper bound

$$`\exp\left(s\left[-\lambda a -\tfrac12\log(1-2\lambda)\right]\right).`

For $`0<a<1` and $`\lambda<0`, the same bound applies to the event $`Z\le a` since the exponential now decreases as $`Z` increases. In either case the derivative of the exponent divided by $`s` is $`-a+1/(1-2\lambda)`. It increases strictly and vanishes at $`\lambda=(1-1/a)/2`, which has the required sign. Substitution gives $`\exp[-s(a-1-\log a)/2]`, yielding the two displayed bounds.

The two rate functions have the integral representations

$$`b_\pm(\varepsilon)= \int_0^\varepsilon \frac{t}{1\pm t}\,dt.`

The upper-tail rate is the smaller of the two. Using $`1/(1+t)\ge1-t` gives $`b_+\ge\varepsilon^2/2-\varepsilon^3/3\ge\varepsilon^2/6`. Add the two tail probabilities to conclude.

The upper tail bound continues to hold for every $`\varepsilon>0`, while the lower endpoint is essential in the logarithm for the lower tail. The exact upper rate can save a considerable constant even for moderate distortion. It is still a bound obtained by a moment argument, not the exact quantile of the chi-square law.

## All pairwise distances

*Theorem 2.2 (Gaussian Johnson–Lindenstrauss bound).* Fix $`N\ge2` points $`x_1,\ldots,x_N` in $`\mathbb R^m` independently of $`S`. If

$$`s\ge\frac{2}{b_+(\varepsilon)} \log\frac{N(N-1)}{\delta},`

then with probability at least $`1-\delta` all pairs satisfy

$$`\begin{aligned} &(1-\varepsilon)\|x_i-x_j\|_2^2\\ &\qquad\le\|Sx_i-Sx_j\|_2^2\\ &\qquad\le(1+\varepsilon)\|x_i-x_j\|_2^2. \end{aligned}`

Replacing $`2/b_+(\varepsilon)` by $`12/\varepsilon^2` is sufficient.

*Proof.* For each unordered distinct pair with nonzero difference apply Theorem 2.1 to that difference. The failure probability is bounded by $`2e^{-sb_+/2}`. Equal points agree automatically. There are at most $`N(N-1)/2` pairs, so the union bound gives at most $`N(N-1)e^{-sb_+/2}`. Solving for $`s` gives the claim. For a random cloud independent of $`S`, condition on the cloud and average the same bound.

This is a Euclidean finite-set embedding theorem. Dasgupta and Gupta \[A-DG\] present a related exponential-moment proof using orthogonal projection onto a random subspace with rescaling. Our independent Gaussian rows have a different distribution. In particular even a square Gaussian map can distort distances, whereas a full orthogonal change of coordinates preserves all distances exactly.

For $`N=1{,}000`, $`\varepsilon=0.2` and $`\delta=0.01`, the simplified sufficient dimension rounds up to $`5{,}526`. Using the upper rate gives $`2{,}084`. For $`m=50{,}000` either is a reduction in dimension. For $`m=500` neither bound certifies a smaller representation. Nothing in the theorem prevents using the identity when the target dimension would exceed the original one.

Applying the same dense matrix to all $`N` dense observations by ordinary multiplication takes $`smN` multiplications and $`s(m-1)N` additions. Computing all squared distances afterward still scales quadratically with $`N`, now with $`s` coordinates per point. Compression helps the coordinate cost and storage for repeated searches. It does not by itself avoid inspecting all pairs in an exhaustive search.

## From distances to decisions

Suppose one point is a query and the rest are candidates. Write $`d_1<d_2` for the true nearest and second-nearest distances, assuming a unique nearest neighbor. On the event of Theorem 2.2 the correct nearest neighbor is guaranteed if

$$`(1+\varepsilon)d_1^2<(1-\varepsilon)d_2^2.`

Indeed the left side bounds the sketched energy of the best candidate from above and the right side bounds all competitors from below. If $`d_1>0` the required ratio is $`d_2/d_1>\sqrt{(1+\varepsilon)/(1-\varepsilon)}`. For $`\varepsilon=0.2` this is about $`1.225`. Failing that test means our certificate cannot guarantee the ordering. It need not mean that the ordering changed.

Without a gap we still have an approximation. If $`\hat i` minimizes the sketched distance to the query, its true distance $`d_{\hat i}` satisfies

$$`(1-\varepsilon)d_{\hat i}^2 \le\widehat d_{\hat i}^2 \le\widehat d_1^2 \le(1+\varepsilon)d_1^2,`

where $`\widehat d_1` denotes the sketched distance of the original winner. The proof permits choosing $`\hat i` after observing the sketch because the simultaneous event already includes every candidate. For a single fixed query we could instead bound only its $`N-1` differences. The logarithm in Theorem 2.2 then uses $`2(N-1)` in place of $`N(N-1)`.

## How much shared randomness costs

*Proposition 2.3.* For fixed $`u,v\in\mathbb R^m` under the same Gaussian map,

$$`\operatorname{Cov}(\|Su\|_2^2,\|Sv\|_2^2) =\frac{2}{s}\langle u,v\rangle^2.`

*Proof.* Zero inputs are immediate. For unit inputs put $`\rho=\langle u,v\rangle`. The one-row projections have the joint law of $`X` and $`\rho X+\sqrt{1-\rho^2}Y`, where $`X,Y` are independent standard normals, by orthogonal invariance. For $`|\rho|=1` the second term is zero and the same formula holds. Squaring both projections and multiplying gives expectation $`3\rho^2+1-\rho^2`, since the cross term is odd in $`Y`. Subtracting the product of means gives $`2\rho^2`. Restoring the lengths multiplies this by $`\|u\|_2^2\|v\|_2^2`. In the covariance of two averages only equal-row terms survive, contributing a factor $`s/s^2`.

Summing the formula over the columns of $`A` gives

$$`\begin{aligned} \mathbb E\|SA\|_F^2&=\|A\|_F^2,\\ \operatorname{Var}(\|SA\|_F^2) &=\frac{2}{s}\|A^\top A\|_F^2 =\frac{2}{s}\sum_i\sigma_i^4. \end{aligned}`

If $`r` nonzero singular values are equal, the relative variance is $`2/(sr)`. If every column is a copy of the same nonzero vector, it is $`2/s`, regardless of how many copies were made. Summation offers extra precision through independent directions. Treating all columns as independent measurements would miss this distinction.

## A weaker contract for a large point cloud

Imagine that the only quantity of interest is the total pairwise squared distance

$$`T=\sum_{i<j}\|x_i-x_j\|_2^2.`

One could insist on Theorem 2.2 and add all the inequalities. To see the price of that decision let $`\bar x` be the sample mean and let $`D` have columns $`d_i=x_i-\bar x`. Expanding the squared lengths in half the ordered double sum gives

$$`T=N\sum_i\|d_i\|_2^2 -\left\|\sum_i d_i\right\|_2^2 =N\|D\|_F^2.`

Centering commutes with a common linear transformation. The corresponding total in the image is $`\widehat T=N\|SD\|_F^2`. For $`T>0`, Proposition 2.3 gives

$$`\begin{aligned} \mathbb E\widehat T&=T,\\ \frac{\operatorname{Var}(\widehat T)}{T^2} &=\frac{2}{s}\frac{\sum_i \sigma_i(D)^4} {(\sum_i \sigma_i(D)^2)^2}\\ &\le\frac{2}{s\operatorname{sr}(D)}. \end{aligned}`

The inequality replaces one squared singular value in every fourth power by the largest squared singular value. Chebyshev now gives relative error at most $`\varepsilon` with failure probability at most $`\delta` when $`s\ge 2/(\delta\varepsilon^2\operatorname{sr}(D))`. This is a sufficient condition that can use even a rough lower bound on stable rank.

For the $`2m` points $`\pm e_1,\ldots,\pm e_m`, all $`m` singular values of $`D` equal $`\sqrt2`. One Gaussian row therefore gives relative standard deviation $`\sqrt{2/m}` for the total. In that same projection the $`m` squared distances between antipodes have independent relative factors distributed as squares of standard normals. The probability that all factors belong to $`[1/2,3/2]` is $`p^m` for a fixed $`0<p<1`. Thus high accuracy for the sum can coexist with near certainty of an inaccurate individual distance. Choosing which quantity to estimate precedes choosing a sketch dimension.

*Figure 2. How much a fixed vector fluctuates.*

For a Gaussian sketch the standard deviation of the squared length ratio is $`\sqrt{2/s}`. Doubling accuracy in this sense requires four times as many rows. The horizontal axis gives the base-two logarithm of the row count.

## Exercises on Gaussian compression

*Exercise 2.1.* Prove that the centered squared norm errors for two nonzero vectors are independent if and only if the vectors are orthogonal.

*Hint.* Use the covariance for one direction of the implication and the joint Gaussian representation for the other.

*Solution 2.1.* Independence forces zero covariance, hence zero inner product by Proposition 2.3. For orthogonal inputs rotate their unit directions to the first two coordinates. Their two sequences of row measurements use disjoint independent Gaussian entries, so every function of one sequence is independent of every function of the other. This applies in particular to the centered squared errors.

*Exercise 2.2.* Find the expectation and variance of $`\langle Su,Sv\rangle`. Can a relative error bound uniform over all nonorthogonal pairs for a fixed sketch be deduced from a small additive error proportional to $`\|u\|_2\|v\|_2`?

*Hint.* Use the one-row product before centering.

*Solution 2.2.* For unit vectors the one-row product has mean $`\rho` and second moment $`1+2\rho^2` as above. Scaling and averaging give mean $`\langle u,v\rangle` and variance $`(\|u\|_2^2\|v\|_2^2+\langle u,v\rangle^2)/s`. A uniform relative conclusion fails. For $`S^\top S` with diagonal entries one and off-diagonal entries $`\varepsilon` in two dimensions, the Gram error has norm $`\varepsilon`. Such a factor exists by positive definiteness. On $`u=e_1` and $`v=e_2+t e_1` the absolute inner-product error is $`\varepsilon` and the relative error $`\varepsilon/|t|` diverges as $`t` tends to zero.

*Exercise 2.3.* Prove a simultaneous inner-product guarantee for two finite lists of $`a` and $`b` nonzero vectors with absolute error at most $`\varepsilon` times the product of lengths. Give a sufficient $`s` using the exact upper rate.

*Hint.* Normalize each vector separately before applying polarization.

*Solution 2.3.* For unit directions $`u,v`, use the difference of squared norms of $`u+v` and $`u-v` divided by four. There are at most $`2ab` nonzero tests, and $`s\ge(2/b_+)\log(4ab/\delta)` protects all of them. The error is at most $`\varepsilon(\|u+v\|_2^2+\|u-v\|_2^2)/4=\varepsilon` by the parallelogram identity. Rescaling gives the desired bound. Using unnormalized directions would instead give a sum of squares which may be much larger.

*Exercise 2.4.* Suppose a fixed nonzero $`u` is sketched in $`b` independent blocks of $`s_0` rows each, normalized separately, and the median of their energy estimates is returned. For odd $`b` and $`s_0\ge16/\varepsilon^2` bound the failure probability by $`2^{-b/2}`.

*Hint.* Use Chebyshev within each block and count subsets of bad blocks.

*Solution 2.4.* A single block fails with probability at most $`2/(s_0\varepsilon^2)\le1/8`. A bad median requires at least $`(b+1)/2` bad blocks. For each subset of this size independence gives probability at most $`8^{-(b+1)/2}` that all its members are bad. There are fewer than $`2^b` subsets of that size. The product is at most $`2^{-b/2}`. This argument also works for an estimator with the same variance bound and much heavier tails. The median itself need not be the squared norm of one linear map.

# 3. From a net to every direction

A finite cloud asks for many distances but only finitely many. A least-squares solver generates trial vectors while it runs. If the solver sees a sketch first, the trial vectors may depend on the sketch. Applying a probability estimate for one fixed vector to the solver's final output is then a logical error. The escape is to find a small space containing every possible residual before seeing any randomness.

For instance, for a fixed vector $`b\in\mathbb R^m` all vectors $`Ax-b` belong to the column space of $`[A\ b]`. Even if an algorithm explores infinitely many choices, that space has dimension at most $`\operatorname{rank}(A)+1`. We now ask how the cost of protecting it depends on dimension.

## The order of the quantifiers

*Definition 3.1.* A linear map $`S:\mathbb R^m\to\mathbb R^s` is an $`\varepsilon`-subspace embedding for $`W\subseteq\mathbb R^m` if every $`u\in W` satisfies

$$`(1-\varepsilon)\|u\|_2^2 \le \|Su\|_2^2 \le (1+\varepsilon)\|u\|_2^2.`

A distribution of such maps independent of the input is an oblivious subspace embedding distribution of dimension parameter $`r` and error parameters $`\varepsilon,\delta` if for every fixed $`W` of dimension $`r` the embedding event has probability at least $`1-\delta`. Here $`1\le r\le m`. The same bound for smaller dimensions follows by extending a basis of any smaller space.

The probability is over one map, and all vectors in the given space are protected by that map on its success event. We do not ask that one map protect all $`r`-planes at once. Every vector lies in some such plane, so that stronger condition would force injectivity on $`\mathbb R^m`. In fact whenever $`s<m` an adversary seeing $`S` can choose the span of any nonzero vector of its kernel and force failure.

For a fixed orthonormal basis matrix $`U\in\mathbb R^{m\times r}` of $`W`, the event is $`\|E\|_2\le\varepsilon` for $`E=U^\top S^\top SU-I_r` by Proposition 1.2. For Gaussian $`S` one can identify the entire distribution of $`SU`. Complete $`U` to an orthogonal matrix. Multiplication on the right by that matrix rotates every Gaussian row independently, preserving its law. Retain the first $`r` columns. We obtain independent entries of variance $`1/s` just as if the ambient dimension had always been $`r`. Our proof below will use only the weaker fixed-vector tail property so it can be transferred to other maps.

## A covering with no dependence on accuracy

*Lemma 3.2.* For $`0<\rho<1` the unit sphere in $`\mathbb R^r` contains a finite set $`\mathcal T` of at most $`(1+2/\rho)^r` points such that each unit vector is at Euclidean distance at most $`\rho` from some point of $`\mathcal T`. Such a set is called a $`\rho`-net.

*Proof.* Choose points successively, adding a unit vector at distance greater than $`\rho` from every point already chosen whenever one exists. Open balls of radius $`\rho/2` around the selected points are disjoint, and each lies inside the ball of radius $`1+\rho/2` about the origin. Volume scales as the $`r`th power of radius. Thus the number that can ever be chosen is at most the ratio of these two ball volumes, equal to the stated bound. The process stops, and the stopping condition is exactly the required covering.

Estimating $`\|SUx\|_2` on a coarse net and passing to nearby vectors by the triangle inequality introduces a term $`\rho\|SU\|_2`. An embedding has $`\|SU\|_2` close to one, so this additive term seems to require $`\rho` proportional to $`\varepsilon`. In the covering estimate that would cost an additional $`\log(1/\varepsilon)` after taking logarithms. The useful change is to take the net for the *error*.

*Lemma 3.3.* Let $`E` be real symmetric and $`\mathcal T` a $`\rho`-net on the unit sphere for $`0<\rho<1/\sqrt2`. Then

$$`(1-2\rho^2)\|E\|_2 \le\max_{y\in\mathcal T}|y^\top E y|.`

*Proof.* Replace $`E` by $`-E` if necessary so that some unit eigenvector $`x` has eigenvalue $`M=\|E\|_2`. Choose $`y` in the net within $`\rho` of $`x`. Decompose $`y=ax+z` with $`z\perp x`. The orthogonal projection of $`y-x` onto $`x^\perp` is $`z`, so $`\|z\|_2\le\rho`. The mixed term vanishes since $`E` is symmetric and $`x` is an eigenvector. Hence

$$`\begin{aligned} y^\top E y&=a^2M+z^\top E z\\ &\ge (1-\|z\|_2^2)M-\|z\|_2^2M\\ &\ge (1-2\rho^2)M. \end{aligned}`

Taking absolute values covers the possible sign change.

The quadratic dependence on net radius results from the extremal eigenvector, where the linear variation along the sphere vanishes. For a more elementary bound one can expand the difference of two quadratic forms as $`(x-y)^\top E x+y^\top E(x-y)`. This gives $`2\rho M` without choosing any sign, also sufficient with a fixed small radius. In both arguments the error being approximated pays for its own variation.

## A dimension bound with explicit constants

*Theorem 3.4.* For $`0<\rho<1/\sqrt2` set $`\tau=(1-2\rho^2)\varepsilon`. The Gaussian sketch of Chapter 2 is an oblivious subspace embedding distribution for dimension $`r` if

$$`s\ge\frac{2}{b_+(\tau)} \left(r\log(1+2/\rho)+\log(2/\delta)\right).`

For example $`\rho=1/4` gives $`\tau=7\varepsilon/8` and a sufficient simplified bound

$$`s\ge\frac{768}{49\varepsilon^2} \left(r\log9+\log(2/\delta)\right).`

*Proof.* Select a net in coordinates of the fixed space, independently of $`S`. For each $`y\in\mathcal T`, $`Uy` is a fixed unit vector. Its squared-length error is $`y^\top E y`. By Theorem 2.1 and a union bound the probability that some absolute error exceeds $`\tau` is at most

$$`2(1+2/\rho)^r e^{-s b_+(\tau)/2}.`

The stated condition makes this at most $`\delta`. On the complementary event Lemma 3.3 gives $`\|E\|_2\le\tau/(1-2\rho^2)=\varepsilon`. The second assertion uses $`b_+(\tau)\ge\tau^2/6`.

For $`r=20`, $`\varepsilon=1/4`, $`\delta=0.05`, the first bound rounded up gives $`4{,}553` rows with $`\rho=1/4`. The choices $`\rho=0.1` and $`\rho=0.35` give $`4{,}994` and $`5{,}272`, respectively. A finer net costs probability through its cardinality. A coarser one demands a tighter fixed-vector test. These are sufficient sample sizes, often conservative. No net needs to be constructed to apply the algorithm. Enumerating a set of size $`9^{20}` would erase any computational advantage.

Only the one-vector inequality was distribution specific. More generally, if every fixed unit vector has failure probability at most $`p(\tau)` at distortion $`\tau`, this argument bounds the subspace failure by $`(1+2/\rho)^r p(\tau)`. An exponential tail buys linear dependence on $`r`. A bound decreasing like $`1/s` would yield a useless exponential dimension through this argument. Chapter 5 will instead average the squared Frobenius norm of the entire error matrix.

## How close is the dimension dependence?

Injectivity gave the necessary condition $`s\ge r`. It leaves room for apparent improvement in the dependence on accuracy. For oblivious linear maps the stronger lower bound of Nelson and Nguyễn \[A-NN\], in particular Theorem 6, gives for $`0<\varepsilon,\delta<1/3`

$$`s=\Omega(\min\{m,r/\varepsilon^2\}).`

Here $`\Omega` means a constant multiple as a lower bound, with a universal constant. We import that theorem. Their norm distortion convention is weaker than our squared norm requirement at the same parameter. Indeed $`\sqrt{1-\varepsilon}\ge1-\varepsilon` and $`\sqrt{1+\varepsilon}\le1+\varepsilon`, so the lower bound applies. The minimum with $`m` matters because the identity map is always available. For fixed small failure probability the Gaussian upper bound together with the identity has the same order.

A data-dependent map can do something different. If an orthonormal basis $`U` is already available, the $`r` rows of $`U^\top` give zero distortion on the prescribed space. The lower bound still holds in its stated model. Obtaining the basis may itself require the expensive factorization that sketching was intended to avoid, and $`U^\top` depends on the very space being tested.

## Two consequences for algorithms

Suppose a problem has a family of $`L` fixed candidate spaces of dimensions at most $`r`. A single random choice works simultaneously on all of them with probability at least $`1-\delta` by using Theorem 3.4 with $`\delta/L`. Thus the increase in its first bound is $`2\log L/b_+(\tau)` before rounding. This permits a subsequent decision among models informed by the sketch. Even a large finite model list can be cheaper than embedding its full linear span.

For instance consider $`k`-sparse coefficient vectors $`x\in\mathbb R^n` for fixed $`A`, where $`1\le k\le n`. Each possible support of size $`k` defines a range of at most $`k` columns, and smaller supports are contained in such supports. Use $`L=\binom nk`. Since

$$`\log(k!)=\sum_{j=1}^k\log j \ge\int_1^k\log t\,dt =k\log k-k+1,`

we have $`\log L\le k\log(en/k)`. The resulting squared-length guarantee for all these outputs needs at most a constant times $`\varepsilon^{-2}(k\log(en/k)+\log(1/\delta))` rows after rounding. To preserve pairwise distances between outputs with different supports one must instead consider differences, of sparsity at most $`\min(2k,n)`.

For a second consequence, consider two independent sketches. Suppose $`S_1` embeds $`W` with distortion $`\eta` and failure at most $`\alpha`. Suppose $`S_2` from an oblivious distribution embeds any fixed space of dimension at most $`r` with distortion $`\theta` and failure at most $`\beta`. Condition on the first draw. The image $`S_1W` is now fixed for the second draw, so with joint probability at least $`(1-\alpha)(1-\beta)` both conclusions hold. Multiplying the bounds gives

$$`\begin{aligned} &(1-\eta)(1-\theta)\|u\|_2^2\\ &\qquad\le\|S_2S_1u\|_2^2\\ &\qquad\le(1+\eta)(1+\theta)\|u\|_2^2. \end{aligned}`

The combined distortion is at most $`\eta+\theta+\eta\theta`. This product rule permits a sparse first stage for quick access to the input and a dense second stage for a smaller final problem. Using the same randomness in both stages would require proof of the conditional bound anew.

## Testing a basis that is almost orthogonal

In an experiment one might have a full column rank basis $`B` for $`W` whose columns have lost some orthogonality. Testing the singular values of $`SB` against one can then report failure even for the identity sketch. Let $`G=B^\top B` and $`K=B^\top S^\top SB`. In exact arithmetic the largest absolute squared distortion on $`W` is

$$`\max_{z\ne0}\frac{|z^\top(K-G)z|}{z^\top G z} =\|G^{-1/2}KG^{-1/2}-I\|_2.`

Indeed $`Bz` parametrizes the space and $`G^{1/2}z` ranges over all coordinates. The positive square root is defined by diagonalizing $`G`. Equivalently factor $`B=QR` with orthonormal $`Q` and invertible upper triangular $`R`. Then the same answer is $`\|R^{-\top}KR^{-1}-I\|_2`, since $`BR^{-1}=Q`. In practice one can inspect the singular values of $`SQ` directly if $`Q` has already been constructed.

Suppose only that $`\|G-I\|_2\le\alpha<1` and $`\|K-I\|_2\le\beta`. The numerator of the ratio is at most $`(\alpha+\beta)\|z\|_2^2` by the triangle inequality, and the denominator is at least $`(1-\alpha)\|z\|_2^2`. The resulting upper bound $`(\alpha+\beta)/(1-\alpha)` is attained already in one dimension by choosing $`B=\sqrt{1-\alpha}` and $`S=\sqrt{(1+\beta)/(1-\alpha)}`. A test that compares each Gram matrix separately with the identity can spend an appreciable part of the distortion budget on the quality of the basis.

*Figure 3. From a finite net to a circle.*

Sixteen evenly spaced points have maximum angular gap $`\pi/8`. A unit vector lies within chord distance $`2\sin(\pi/32)` of the nearest point. The small circles show that covering radius. A net controls points between the samples through a second estimate on the operator norm.

## Exercises on uniform accuracy

*Exercise 3.1.* Sharpen Lemma 3.3 by using that $`x` and $`y` have unit norm, instead of only estimating the projection norm of $`y-x`.

*Hint.* Express $`a` through the chord length.

*Solution 3.1.* Since $`\|x-y\|_2^2=2-2a`, one has $`a\ge1-\rho^2/2>0` in the range of the lemma. Consequently $`\|z\|_2^2=1-a^2\le\rho^2-\rho^4/4`. The same proof replaces $`1-2\rho^2` by $`1-2\rho^2+\rho^4/2`. One may use that improved constant wherever it is positive and the lower bound on $`a` is nonnegative.

*Exercise 3.2.* A square matrix $`M` satisfies $`y^\top My=0` on every unit vector. Must it be small in spectral norm? Give a net estimate that does work for a rectangular matrix $`B`.

*Hint.* Test the input and output directions separately.

*Solution 3.2.* Any skew-symmetric matrix has identically zero quadratic form, even after arbitrary rescaling. For $`B` take nets of radius $`\rho<1/2` on the two unit spheres. Unit singular vectors $`x,y` have $`|y^\top Bx|=\|B\|_2`. Replacing $`x` and then $`y` by their net neighbors changes the scalar by at most $`2\rho\|B\|_2` since each remaining vector has length one. Thus the maximum absolute net bilinear form divided by $`1-2\rho` bounds the spectral norm.

*Exercise 3.3.* For $`A` of full column rank, suppose $`SA=QR` is a thin QR factorization with $`Q^\top Q=I_n` and $`S` satisfies Definition 3.1 on the range of $`A`. Bound the spectral condition number of $`AR^{-1}`.

*Hint.* Substitute $`R^{-1}y` into the distortion inequalities and use $`QR R^{-1}y=Qy`.

*Solution 3.3.* The lower inequality ensures $`SA` has full column rank, hence $`R` is invertible. The substitution gives $`\|AR^{-1}y\|_2^2` between $`\|y\|_2^2/(1+\varepsilon)` and $`\|y\|_2^2/(1-\varepsilon)`. Dividing the resulting upper bound on the largest singular value by the lower bound on the smallest gives at most $`\sqrt{(1+\varepsilon)/(1-\varepsilon)}`. Computation with $`R^{-1}` can use triangular solves. The estimate is independent of the initial condition number in exact arithmetic.

*Exercise 3.4.* For two stages with the same distortion $`\eta`, determine the largest $`\eta` guaranteed by the product rule for a target $`\varepsilon`. Give a one-dimensional example showing why splitting the distortion equally as $`\varepsilon/2` can fail.

*Hint.* Test the two upper endpoints simultaneously.

*Solution 3.4.* The upper condition is $`2\eta+\eta^2\le\varepsilon`, stronger than the lower condition $`2\eta-\eta^2\le\varepsilon`. The largest common budget is $`\sqrt{1+\varepsilon}-1`. Choosing both scalar maps equal to $`\sqrt{1+\varepsilon/2}` gives overall squared factor $`1+\varepsilon+\varepsilon^2/4`, exceeding the target. For $`0<\varepsilon<1`, the simpler choice $`\eta=\varepsilon/3` always works by the same quadratic inequality.

# 4. Mixing before sampling

A uniformly sampled row can miss the entire signal when a matrix has only one nonzero row. A dense Gaussian sketch sees that row in every output coordinate but pays for a long dense projection on all other inputs too. Can we spread every important direction before sampling, using fewer arithmetic operations than a dense projection? A structured orthogonal transform makes this possible. Two independent kinds of randomness play different roles, and the proof will condition on the first before using the second.

## A fast orthogonal transform

Assume first that $`m` is a power of two. Define the normalized Walsh–Hadamard matrices recursively by $`H_1=(1)` and

$$`H_{2d}=\frac{1}{\sqrt2} \begin{pmatrix}H_d&H_d\\H_d&-H_d\end{pmatrix}.`

Multiplying the blocks proves inductively that $`H_m` is symmetric and orthogonal. Every entry has magnitude $`1/\sqrt m`. For a vector split into halves $`x,y`, apply $`H_d` to $`x+y` and $`x-y` and rescale. Each level uses $`m` additions or subtractions across the whole vector. All the normalizations may be postponed to a single multiplication by $`1/\sqrt m` at the end. The full transform costs $`m\log_2 m` additions and $`m` scalings, or $`n` times those costs on a dense matrix with $`n` columns. The temporary storage for a pairwise sum and difference can be reused at every step.

Let $`D` be a diagonal matrix of independent random signs, each equally likely to be $`1` or $`-1`. Let $`R` select $`s` rows independently and uniformly *with replacement*, independently of the signs. Its $`j`th row is $`e_{i_j}^\top`. Define

$$`S=\sqrt{m/s}\,R H_m D.`

For a general $`m` pad each input column with zeros to the next power of two $`M<2m` when padding is needed. The padding map is an isometry. Use $`M` in the transform, sample indices and scaling, and count the padded dimension in all costs and bounds. This convention makes the effective map from the original space still an $`s\times m` matrix.

Tropp \[A-H\] treats a subsampled randomized Hadamard transform with a uniformly chosen subset of rows. We analyze independent samples and derive a bound for every target distortion. The possibility of obtaining the same row many times changes some boundary cases. With $`s=m` a sample without replacement uses every row and gives an isometry. With replacement, even $`m` draws need not suffice to give full rank.

*Example 4.1.* For $`u=e_j`, every transformed coordinate before restriction has magnitude $`1/\sqrt m`, and the output has squared norm exactly one for any $`s`. Yet if the signs are removed and $`u=H_m^\top e_1`, the transformed vector becomes $`e_1`. All sampled coordinates vanish with probability $`(1-1/m)^s`. An orthogonal matrix with small entries spreads the original coordinate axes perfectly while concentrating its own inverse images of those axes. The signs prevent a fixed input from systematically choosing those inverse images.

## A Gaussian calculation for a sign vector

Let $`U` be $`m\times r` with orthonormal columns. For $`W=H_mDU` define its maximum rescaled row energy by

$$`L(W)=m\max_{1\le i\le m}\|W_{i:}\|_2^2.`

The average rescaled energy is $`r` by orthonormality. Our first task is to control the maximum without paying a factor of $`r` for each column separately.

*Lemma 4.2.* For every $`t>0`,

$$`\Pr\{L(W)>r+2\sqrt{rt}+2t\} \le m e^{-t}.`

*Proof.* For any one row, its transpose multiplied by $`\sqrt m` has the law of $`U^\top \xi` for a vector of independent uniform signs $`\xi`. Indeed the fixed signs in the Hadamard row can be absorbed into the independent ones. Distinct rows share the same $`D` and their independence is neither asserted nor needed.

Let $`g` be a standard normal vector in $`\mathbb R^r` independent of $`\xi`. For a fixed vector $`v` the scalar normal moment formula, obtained by completing the square, gives

$$`\mathbb E_g\exp(\sqrt{2\lambda}\,g^\top v) =\exp(\lambda\|v\|_2^2)`

for $`\lambda\ge0`. Apply this identity to $`v=U^\top\xi` and interchange expectations. For fixed $`g` the sign expectation is a product of $`\cosh(\sqrt{2\lambda}(Ug)_i)`. The inequality $`\cosh a\le e^{a^2/2}` follows termwise from $`(2j)!\ge2^j j!`. Consequently for $`0\le\lambda<1/2`,

$$`\begin{aligned} \mathbb E e^{\lambda\|U^\top\xi\|_2^2} &\le\mathbb E_g e^{\lambda\|Ug\|_2^2}\\ &=(1-2\lambda)^{-r/2}. \end{aligned}`

We have bounded the moment by that of a chi-square variable even though the projected signs are generally dependent. As in Theorem 2.1, the upper tail at $`r(1+a)` for any $`a>0` is bounded by $`\exp[-r(a-\log(1+a))/2]`. With $`v=\sqrt{t/r}` and $`a=2v+2v^2`, we have $`1+a\le e^{2v}` by the exponential series. Thus $`a-\log(1+a)\ge2v^2` and the probability is at most $`e^{-t}`. Taking the union over rows proves the lemma.

For comparison, bounding every entry first would cost $`O(r\log(mr/\delta))` for the same maximum with failure probability $`\delta`. Working with the vector-valued row keeps the logarithmic contribution additive up to a cross term. This distinction matters as the intrinsic dimension grows.

## Sampling an orthonormal matrix

Fix an $`m\times r` matrix $`W` with orthonormal columns and write $`w_i` for row $`i` transposed. Draw independent uniform indices $`i_j` and form $`X_j=m w_{i_j}w_{i_j}^\top`. These positive semidefinite matrices satisfy

$$`\mathbb E X_j=I_r,\qquad 0\preceq X_j\preceq L I_r`

for any $`L\ge L(W)`. The first statement sums the row outer products. The second follows since $`w_iw_i^\top` has largest eigenvalue $`\|w_i\|_2^2`. Our sampled Gram matrix is their average.

*Lemma 4.3.* For independent symmetric $`r\times r` matrices satisfying these two bounds and $`0<\varepsilon<1`,

$$`\Pr\left\{\left\|\frac1s\sum_jX_j-I_r\right\|_2 \ge\varepsilon\right\} \le 2r e^{-s\varepsilon^2/(3L)}.`

*Proof.* We prove the isotropic case of matrix Chernoff used here. The noncommutative input is the Golden–Thompson inequality for real symmetric matrices $`B,C`,

$$`\operatorname{tr}e^{B+C} \le\operatorname{tr}(e^B e^C).`

We import this inequality as stated in \[A-Tail\], equation (2.6). Corollary 5.2 there gives a more general matrix Chernoff theorem. One cannot simply replace the exponential of a sum by a product of exponentials when the matrices fail to commute.

For any real $`\theta`, convexity bounds $`e^{\theta x}` on $`[0,L]` by the chord between its endpoint values. Applying the scalar inequality to each eigenvalue and taking expectations gives

$$`\begin{aligned} \mathbb E e^{\theta X_j} &\preceq \left(1+\frac{e^{\theta L}-1}{L}\right)I_r\\ &\preceq \exp\left(\frac{e^{\theta L}-1}{L}\right)I_r. \end{aligned}`

Set $`Y_j=X_1+\cdots+X_j` with $`Y_0=0` and condition on the first $`j-1` matrices. Golden–Thompson bounds the conditional expected trace exponential of $`\theta Y_j` by

$$`\operatorname{tr}\left(e^{\theta Y_{j-1}} \mathbb E e^{\theta X_j}\right).`

The unconditional expectation of the last factor is legitimate by independence. If $`0\preceq B` and $`C\preceq cI`, then $`\operatorname{tr}(BC)\le c\operatorname{tr}B` by diagonalizing $`B` and testing $`C` on its eigenvectors. Use the chord bound and iterate from $`\operatorname{tr}I_r=r` to get

$$`\mathbb E\operatorname{tr} e^{\theta Y_s} \le r\exp\left(s\frac{e^{\theta L}-1}{L}\right).`

For $`\theta>0` a largest eigenvalue at least $`s(1+\varepsilon)` contributes at least $`e^{\theta s(1+\varepsilon)}` to that trace. Apply Markov and put $`\theta=L^{-1}\log(1+\varepsilon)`. For $`\theta<0` a smallest eigenvalue at most $`s(1-\varepsilon)` contributes at least $`e^{\theta s(1-\varepsilon)}`. Use $`\theta=L^{-1}\log(1-\varepsilon)`. The two bounds are $`r e^{-s h_\pm/L}` with

$$`\begin{aligned} h_+&=(1+\varepsilon)\log(1+\varepsilon)-\varepsilon,\\ h_-&=(1-\varepsilon)\log(1-\varepsilon)+\varepsilon. \end{aligned}`

Both rates vanish at zero. Their derivatives are $`\log(1+\varepsilon)` and $`-\log(1-\varepsilon)`. On $`[0,1)` these are respectively at least $`\varepsilon-\varepsilon^2/2` and $`\varepsilon`, by integrating the inequalities $`1/(1+t)\ge1-t` and $`1/(1-t)\ge1`. Integrate once more to get $`h_+\ge\varepsilon^2/3` and $`h_-\ge\varepsilon^2/2`. The union bound finishes the proof.

## Putting mixing and sampling together

*Theorem 4.4.* With independent signs and independent uniform row sampling as above, put

$$`t=\log(2m/\delta),\qquad L=r+2\sqrt{rt}+2t.`

For each fixed $`r`-dimensional space, the map $`S` is an $`\varepsilon`-embedding with failure probability at most $`\delta` whenever

$$`s\ge \frac{3L}{\varepsilon^2}\log(4r/\delta).`

*Proof.* Fix an orthonormal basis $`U` of the space. Lemma 4.2 bounds the probability of $`L(H_mDU)>L` by $`\delta/2`. Conditional on every sign choice outside this event, the sampled Gram matrix is the average from Lemma 4.3. The sample count bounds its conditional failure probability by $`\delta/2`. Averaging over signs and adding the exceptional event gives the claim by Proposition 1.2.

For $`m=2^{20}`, $`r=32`, $`\varepsilon=0.25`, $`\delta=0.05`, these formulas give $`L` about $`114.50` and a sufficient $`s` of $`43{,}133` after rounding. The Gaussian estimate from Theorem 3.4 with $`\rho=1/4` gives $`7{,}074`. For each dense input column the full structured transform needs twenty levels of additions, compared with thousands of dense dot products in the Gaussian method. The larger output can be more expensive in all subsequent factorizations. A decision based on the first multiplication alone could favor the wrong algorithm.

There is a memory issue as well. An in-place transform can overwrite a stored input column. Rows arriving once across a network do not immediately provide this access. One can compute each requested output incrementally from the incoming row, but the straightforward update touches $`s` outputs per nonzero, losing much of the arithmetic advantage. Fast transforms favor structured access to the input, a point to contrast with the next chapter.

## A reason for a logarithm

Take $`m` and $`r\ge2` both powers of two with $`r\mid m`. In the tensor factorization $`H_m=H_{m/r}\otimes H_r` choose $`U` to consist of the first $`r` coordinate columns of $`I_m`. Then $`H_mDU` consists of repetitions of $`H_r` with signed columns and a common scaling $`\sqrt{r/m}`. There are precisely $`r` possible row types, mutually orthogonal, each with probability $`1/r` under each draw. Every rescaled row has squared norm $`r`. The maximum energy is already as low as possible, yet the sampled matrix cannot have rank $`r` until every type occurs.

Let $`Z` count types missed in $`s` draws. Its mean is $`\mu=r(1-1/r)^s`. For two distinct types the probability both are missed is $`(1-2/r)^s\le(1-1/r)^{2s}`. Their missing indicators have nonpositive covariance. Thus $`\operatorname{Var} Z\le\mu` and $`\mathbb E Z^2\le\mu+\mu^2`. Cauchy–Schwarz applied to $`Z\mathbf 1_{\{Z>0\}}` gives

$$`\Pr\{Z>0\}\ge\frac{\mu^2}{\mathbb E Z^2} \ge\frac{\mu}{1+\mu}.`

For $`s\le(r-1)\log r` we have $`\mu\ge1`, because $`\log(1-1/r)\ge-1/(r-1)` by integrating $`1/(1-t)` on $`[0,1/r]`. Rank failure then has probability at least one half. This is the coupon collector obstruction, in the independent sampling model, related to the example in \[A-H\]. Uniform row energy alone cannot remove it.

*Figure 4. Spreading coordinate energy.*

The left bars give the squared coordinates of a standard basis vector. The right bars give the same quantities after a normalized eight-point Hadamard transform with random input signs. The total energy stays one.

## Exercises on mixing and restriction

*Exercise 4.1.* Derive the entrywise estimate mentioned after Lemma 4.2 with an explicit probability and constant.

*Hint.* A single entry of $`\sqrt m W` is a signed sum with a unit vector of coefficients.

*Solution 4.1.* For $`T=\sum_i c_i\xi_i` with $`\sum_i c_i^2=1`, the product of hyperbolic cosines gives $`\mathbb E e^{\theta T}\le e^{\theta^2/2}`. Markov at $`\theta=u>0` gives $`\Pr(T\ge u)\le e^{-u^2/2}`. Symmetry doubles this bound for $`|T|`. Take $`u=\sqrt{2\log(2mr/\delta)}` and sum over the $`mr` entries. Except with probability $`\delta`, every rescaled row has energy at most $`ru^2=2r\log(2mr/\delta)`.

*Exercise 4.2.* For the repeated row example write the eigenvalues of the sampled Gram matrix in terms of the counts $`N_j` of the $`r` types. Is seeing every type sufficient for small distortion?

*Hint.* Diagonalize in the basis of normalized row types.

*Solution 4.2.* Each occurrence of type $`j` contributes $`r/s` times the orthogonal projector onto that type. Thus the eigenvalues are $`rN_j/s`. Seeing every type makes the Gram matrix positive definite, but counts must satisfy $`|N_j-s/r|\le\varepsilon s/r` for every $`j` to obtain the embedding. For instance $`r=2`, $`s=10` and counts $`(1,9)` give eigenvalues $`0.2,1.8`, despite full rank.

*Exercise 4.3.* Remove the sign matrix and give a deterministic subspace on which uniform independent sampling requires order $`m` draws even for constant rank and constant success probability.

*Hint.* Use an inverse image under $`H_m`.

*Solution 4.3.* The line spanned by $`H_m^\top e_1` is killed if index one never occurs. For any $`\varepsilon<1` the failure probability is at least $`(1-1/m)^s`. If $`m\ge2` and failure is at most $`\delta`, then $`s\ge\log(1/\delta)/[-\log(1-1/m)]\ge(m-1)\log(1/\delta)`. Enlarging the line to any prescribed higher dimension retains this necessary bound.

*Exercise 4.4.* Under the independent sampling model assume $`W` has uniform row energies $`r/m`. Find $`\mathbb E\|s^{-1}\sum_j X_j-I_r\|_F^2`. Compare the dimension dependence of a Markov bound on this quantity with Lemma 4.3.

*Hint.* Use $`X_j^2=rX_j`.

*Solution 4.4.* Independence and centering make cross terms vanish in the expected squared norm. For one draw the expectation of $`\operatorname{tr}((X_j-I_r)^2)` is $`\operatorname{tr}(rI_r-2I_r+I_r)=r(r-1)`. Division by $`s` gives the requested answer. Markov and domination of the spectral norm by the Frobenius norm require $`s\ge r(r-1)/(\delta\varepsilon^2)` for this proof of success. Matrix Chernoff uses only $`3r\log(2r/\delta)/\varepsilon^2` for the same fixed $`W`. The second moment is exact, but the conversion to an extreme eigenvalue bound is costly.

# 5. One signed update per nonzero

Suppose that $`A` has many more rows than columns and that most rows contain only a few observations. Multiplying each incoming number into thousands of outputs would defeat the economy of the sparse representation. Instead, choose one destination for each input row and one random sign. Add the entire row there with that sign. Two rows can land in the same destination. The error of this procedure can be calculated by counting exactly which terms survive after averaging over signs.

The construction is known as CountSketch. Its use in subspace embeddings and numerical algorithms with running time tied to input sparsity was developed by Clarkson and Woodruff \[A-CW\]. The quadratic dimension estimate below follows the second-moment approach of Nelson and Nguyễn \[A-OS\], Theorem 3. We will keep an exact fourth-power correction that exposes how the geometry of the input affects this argument.

## A sparse map and its access requirements

Choose independent uniform bucket indices $`h(i)\in\{1,\ldots,s\}` and independent signs $`\xi_i\in\{-1,1\}`, each sign equally likely. Make the two families independent. The sketch is defined by its columns

$$`S e_i=\xi_i e_{h(i)},\qquad 1\le i\le m.`

The two coordinate vectors here live in dimensions $`m` and $`s`, respectively. For a vector $`x\in\mathbb R^m` the resulting coordinate $`b` is the signed sum of $`x_i` over rows assigned to $`b`. Each column of $`S` has length one, so there is no extra normalization.

For $`A` with rows $`a_i^\top`, an update of size $`v` to entry $`(i,j)` increments output entry $`(h(i),j)` by $`\xi_i v`. A dense zero-initialized output requires $`sn` words and that many initialization writes. Given the assignments, one traversal of nonzeros uses exactly $`\operatorname{nnz}(A)` signed additions. This operation count excludes the cost of reading row pointers and the possible need to scan $`m` empty or active row headers. An explicit table of assignments costs $`m` bucket labels and $`m` signs. For a row stream with each row arriving once, the table can be replaced by the current row's assignment. An entry stream with arbitrary revisits must recover the assignments consistently.

Fully independent labels simplify the analysis. For the second-moment results below, it suffices that every two distinct inputs have collision probability $`1/s`, the signs be four-wise independent and uniform, and the signs be independent of the labels. Four-wise independence means that any at most four distinct sign variables have the joint law of independent fair signs. The exact probability of no collisions on a coordinate subspace later in the chapter will use the full independence of the bucket indices.

## Energy at a fixed assignment

Condition first on all bucket labels. Write $`B_b=\{i:h(i)=b\}` and $`C_{ij}=\mathbf1_{\{h(i)=h(j)\}}`. Expanding the squares gives the identity

$$`\|Sx\|_2^2-\|x\|_2^2 =2\sum_{i<j}C_{ij}\xi_i\xi_j x_i x_j.`

For each off-diagonal pair the expected sign product vanishes, so the estimate is unbiased even for a fixed assignment sending every input to one bucket. This observation alone gives almost no information about reliability.

*Lemma 5.1.* For fixed $`x` and fixed bucket labels, the squared norm averaged over independent fair signs is exactly $`\|x\|_2^2`. More generally if bucket $`b` starts at a deterministic value $`d_b`, the expected sum of final squares is $`\sum_b d_b^2+\sum_i x_i^2`.

*Proof.* After all previous updates are fixed, let $`v` be the current value at the next destination. All other buckets are unchanged. The two possible new squares satisfy

$$`(v+x_i)^2+(v-x_i)^2=2v^2+2x_i^2.`

Conditional expectation therefore increases the total by $`x_i^2` at each step. Sum these increments starting from the initial total. With full independence this can equally be read as a finite sum over all $`2^m` sign strings, pairing strings that differ in the next sign conditional on the past. For the first assertion the pairwise expansion above needs only pairwise independence. The sequential conditioning proof uses fully independent signs.

The finite identity behind this proof works over integers with no division. Multiplying the expectation by $`2^m` gives a sum of integer energies over a binary tree of updates, precisely the model considered in the formal appendix. In a matrix stream the index of a sign is the input row. Updating several coordinates of that row shares the same sign, whereas separate rows have fresh signs.

*Proposition 5.2.* For every deterministic $`x`,

$$`\operatorname{Var}(\|Sx\|_2^2) =\frac{2}{s}\left(\|x\|_2^4-\sum_i x_i^4\right).`

*Proof.* Square the off-diagonal expansion using unordered pairs. Two different pairs either share one index or are disjoint. In either case some index occurs exactly once, so the expected sign product is zero under four-wise independence. For identical pairs all signs square to one. Conditional on the labels the variance is therefore $`4\sum_{i<j}C_{ij}x_i^2x_j^2`. The conditional mean is fixed, so averaging over the labels and using $`\mathbb E C_{ij}=1/s` gives the result by expanding $`\|x\|_2^4`.

The variance vanishes for a single coordinate. For a unit vector spread equally over $`d` coordinates it is $`2(1-1/d)/s`, close to the Gaussian variance when $`d` is large. Matching variances would not justify importing Gaussian tails. For $`x=(e_1+e_2)/\sqrt2`, the squared length is one except on a collision, and on a collision it is zero or two with equal probabilities. For every $`\varepsilon<1` its failure probability is exactly $`1/s`. There can be no uniform exponential tail in $`s` at fixed distortion for this distribution.

## The entire Gram error

Let $`U` be an $`m\times r` orthonormal basis matrix, $`u_i=U^\top e_i\in\mathbb R^r` and $`\ell_i=\|u_i\|_2^2`. These quantities are the diagonal entries of the orthogonal projector $`UU^\top`. In particular $`0\le\ell_i\le1` and $`\sum_i\ell_i=r`. They are called statistical leverage scores. Here they arise without any attempt to estimate them.

*Theorem 5.3.* With $`E=U^\top S^\top SU-I_r` one has

$$`\mathbb E\|E\|_F^2= \frac{r^2+r-2\sum_i\ell_i^2}{s}.`

In particular CountSketch is an oblivious subspace embedding distribution if

$$`s\ge\frac{r^2+r}{\delta\varepsilon^2}.`

*Proof.* The diagonal contributions to the Gram matrix sum to $`I_r`. Group the others in unordered pairs to obtain

$$`E=\sum_{i<j} C_{ij}\xi_i\xi_j (u_i u_j^\top+u_j u_i^\top).`

Take the squared Frobenius norm using the matrix inner product $`\langle B,D\rangle_F=\operatorname{tr}(B^\top D)`. Exactly as in Proposition 5.2, all cross terms for distinct pairs vanish in expectation. The squared norm of one symmetric pair is

$$`2\ell_i\ell_j+2(u_i^\top u_j)^2.`

Indeed each outer product has squared norm $`\ell_i\ell_j`, and their inner product is the square of the vector inner product. The collision indicator has square equal to itself, with mean $`1/s`. Summing the first term over $`i<j` produces $`r^2-\sum_i\ell_i^2`. For the second term we need

$$`\begin{aligned} \sum_{i,j}(u_i^\top u_j)^2 &=\|UU^\top\|_F^2\\ &=\operatorname{tr}((UU^\top)^2)=r. \end{aligned}`

Remove the diagonal contribution $`\sum_i\ell_i^2` to obtain the second sum. Combining proves the identity. Finally $`\|E\|_2^2\le\|E\|_F^2` and Markov's inequality show that the probability of exceeding the spectral threshold is at most $`(r^2+r)/(s\varepsilon^2)`. Use Proposition 1.2 on the prescribed range.

For $`r=1` the formula becomes Proposition 5.2 for a unit vector. For a coordinate space each nonzero $`\ell_i` equals one, so the numerator is $`r(r-1)`. Its small correction compared with the general bound conceals a much larger distinction between errors. A coordinate collision can cause an order-one error all at once, whereas a diffuse basis can produce many individually small errors. A second moment averages both phenomena into a single number.

## An exact obstruction on a coordinate space

Take $`W` spanned by the first $`r` coordinate vectors. Its images are signed coordinate vectors in $`\mathbb R^s`. If the first $`r` bucket labels are distinct, those images are orthonormal and the restriction is an isometry. If two labels agree, their images are proportional and a nonzero vector in $`W` is killed. There is no intermediate outcome under the squared norm criterion for $`\varepsilon<1`.

With independent uniform labels the exact success probability is zero for $`s<r` and otherwise

$$`p_{r,s}=\prod_{j=0}^{r-1}\left(1-\frac{j}{s}\right).`

Indeed after $`j` distinct destinations have appeared the next must avoid all $`j`. Since $`1-u\le e^{-u}`,

$$`p_{r,s}\le\exp\left(-\frac{r(r-1)}{2s}\right).`

To have success at least $`1-\delta` for $`r\ge2` it is necessary that

$$`s\ge\frac{r(r-1)}{2[-\log(1-\delta)]}.`

Conversely the union bound on the $`\binom r2` possible collisions gives failure at most $`r(r-1)/(2s)`. For $`0<\delta\le1/2`, the denominator $`-\log(1-\delta)` lies between $`\delta` and $`2\delta` by integration. Thus the requirement on this example is of order $`r^2/\delta` even for a fixed loose distortion. No more precise analysis can reduce it to order $`r` for the same distribution. The calculation does not settle the full dependence on $`\varepsilon` for other spaces.

For $`r=100` and $`\delta=0.1` the necessary bound is $`46{,}982` rows after rounding up, and $`49{,}500` suffice on this space by the union bound. The original input might have billions of rows, making even this size useful. If instead $`m=20{,}000`, selecting this sketch for the coordinate example would require an expansion. The arithmetic advantage of processing nonzeros quickly does not guarantee a small downstream problem.

## More entries per column

Partition $`s=bt` output rows into $`b` consecutive blocks of $`t` rows. In each block independently apply a $`t`-row CountSketch $`S_j` and stack the results scaled by $`1/\sqrt b`. Each column now has $`b` nonzero entries and unit length. Forming this sketch costs $`b` signed updates per input nonzero before the common normalization.

The total Gram error is the average of $`b` independent centered block errors. Consequently its expected squared Frobenius norm is the expression in Theorem 5.3 with denominator $`bt=s`, exactly as for one nonzero per column. A benefit of the extra entries cannot be established by this particular moment alone. Higher moments or direct tail analysis are needed, as in the sparse embedding work \[A-OS\].

For two distinct coordinate inputs the inner product is the average of $`b` variables, each zero with probability $`1-1/t` and a fair sign otherwise. Complete proportionality requires collisions in every block and the same relative sign throughout. Its probability is $`t^{-b}2^{1-b}`. The Gram matrix of the two images has diagonal entries one and off-diagonal entry this random average. The absolute average is its spectral error. If $`\varepsilon<1/b`, a single uncompensated collision already violates the tolerance. More entries per column can suppress one failure mechanism while leaving others in play.

A different way to trade time for dimension is to apply a dense Gaussian matrix to the output of the first sketch. Choose a CountSketch size from Theorem 5.3 at $`\eta=\varepsilon/3` and failure budget $`\delta/2`. Draw an independent Gaussian map on those output coordinates with the same budgets using Theorem 3.4. By the composition argument of Chapter 3 the final embedding succeeds with probability at least $`1-\delta`. For intermediate size $`t` and final size $`s`, the second multiplication costs $`O(stn)` operations on a dense intermediate matrix. This task can dominate unless $`m` or the input pass cost is sufficiently large. The attraction is that the only step touching all original nonzeros is the sparse first stage.

*Figure 5. Collisions on a coordinate space.*

The curves give the exact probability of at least one collision when $`r` distinct directions choose one of $`s` buckets independently. Moving from 64 to 256 buckets roughly doubles the number of directions at the halfway mark.

## Exercises on signed collisions

*Exercise 5.1.* Construct four pairwise independent fair signs for which Proposition 5.2 fails with one bucket. Take $`x=(1,1,1,1)^\top`.

*Hint.* Choose three independent signs and make their product the fourth.

*Solution 5.1.* For $`\xi_4=\xi_1\xi_2\xi_3`, conditioning on any one of the first three leaves the fourth fair. Thus all pairs are independent. The sign strings are precisely the eight with positive total product. Two have sum $`\pm4` and six have sum zero. The squared sum has mean four and second moment $`64`, so the variance is $`48`. The four-wise formula would give $`2(16-4)=24`. The product of all four distinct signs has expectation one in this construction.

*Exercise 5.2.* Suppose two columns collide. Give an explicit unit vector in the kernel on those coordinates. Compute the two nonzero-coordinate Gram eigenvalues.

*Hint.* The relative sign between the columns is $`\xi_i\xi_j`.

*Solution 5.2.* The vector $`(\xi_i e_i-\xi_j e_j)/\sqrt2` maps to zero. On the orthogonal unit vector with the plus sign the image is $`\sqrt2 e_{h(i)}`, of squared length two. Hence the two eigenvalues of the restricted Gram matrix are zero and two. Both endpoints differ from one by one, independent of the relative sign.

*Exercise 5.3.* For $`r` coordinate vectors, let $`P` be the number of unordered colliding pairs. Prove that the squared Frobenius error of the Gram matrix is $`2P` for every assignment. Compute the expectation using only pairwise uniform independent labels.

*Hint.* A collision contributes one unit to each of two off-diagonal squared entries.

*Solution 5.3.* The diagonal of the Gram error is zero. Every off-diagonal entry is either zero or a sign. Thus summing squares counts the ordered colliding pairs, twice $`P`. Linearity of expectation yields $`2\binom r2/s=r(r-1)/s`, agreeing with Theorem 5.3. No joint independence among collision events enters this argument.

*Exercise 5.4.* For the stacked construction with $`b=2` and two coordinate vectors, find the failure probability for $`0<\varepsilon<1/2` and for $`1/2\le\varepsilon<1`. Count equality with the tolerance as success.

*Hint.* Condition on the number of blocks with collisions.

*Solution 5.4.* A single collision has probability $`2(1/t)(1-1/t)` and gives error $`1/2`. Two collisions have probability $`1/t^2` and give error one or zero with equal probabilities according to whether the relative signs agree. Thus below $`1/2` the probability is $`2/t-3/(2t^2)` and at or above $`1/2` it is $`1/(2t^2)`. The sharp change is compatible with equal second moments for constructions with the same total number of rows.

# 6. Choosing which products to compute

Let $`A\in\mathbb R^{m\times n}` and $`B\in\mathbb R^{m\times p}` have many more rows than we wish to multiply. The target is $`C=A^\top B`, an $`n\times p` cross-product matrix. Classical dense multiplication forms $`mnp` scalar products in the sense of individual multiplications. What happens if we spend a budget of $`s` row pairs instead of all $`m`? The best allocation for mean squared Frobenius error can be determined exactly. It depends on the separate sizes of the row contributions and can be found without computing $`C`.

The choice of error measure is essential. A small expected additive error need not imply good relative error in a product with extensive cancellation. Conversely a diagonal product with no cancellation can still exhibit large relative errors in individual small entries. We will quantify both effects.

## Sampling a rank one expansion

Let $`a_i^\top` and $`b_i^\top` be row $`i` of $`A` and $`B`. Set

$$`\begin{aligned} C_i&=a_i b_i^\top,\\ w_i&=\|C_i\|_F=\|a_i\|_2\|b_i\|_2,\\ W&=\sum_i w_i. \end{aligned}`

The norm identity follows by factoring the sum of squared entries. We have $`C=\sum_i C_i`. When $`W=0` every term is zero and we return the zero matrix with no sampling. Otherwise choose probabilities $`p_i` summing to one with $`p_i>0` whenever $`w_i>0`. We allow mass on zero terms. A sum containing division by $`p_i` will always be restricted to $`p_i>0`.

Draw $`I_1,\ldots,I_s` independently with this law. Return

$$`\widehat C=\frac1s\sum_{j=1}^s\frac{C_{I_j}}{p_{I_j}}.`

Each selected index contributes one scaled outer product, repeats included. Another representation uses a sampling matrix $`S` with row $`j` equal to $`e_{I_j}^\top/\sqrt{s p_{I_j}}`. Then

$$`\widehat C=(SA)^\top(SB).`

The same draw must act on both inputs. Using independently chosen row indices in the two factors would generally pair unrelated rows. Even with uniform probabilities their expected product would involve the product of row sums instead of the sum of matched products.

For dense inputs a first pass computing all weights takes $`O(m(n+p))` arithmetic, plus normalization and a discrete sampling procedure. A cumulative probability array needs $`O(m)` words and time to construct. Binary search on it for each of $`s` independent uniform random numbers costs $`O(s\log m)` comparisons for $`m\ge2`. With random row access, gathering the factors takes $`O(s(n+p))` work. With sequential access one may count the multiplicity of each selected index and make a second pass. Forming the final dense product costs $`O(snp)` by the ordinary method and $`np` words for the result. Storing just the two factors costs $`s(n+p)` words, which can be preferable if the only eventual need is to apply the product to a few vectors.

A stream of entry updates poses a different problem. Final row norms cannot be accumulated by adding the squared update sizes. Two opposite updates cancel in the data but have positive squared sizes. In such an access model the probabilities might have to be estimated from auxiliary summaries, or an oblivious sketch can be used from the beginning.

## Exact mean squared error

*Theorem 6.1.* The sampled cross product satisfies

$$`\begin{aligned} \mathbb E\widehat C&=C,\\ \mathbb E\|\widehat C-C\|_F^2 &=\frac1s\left(\sum_{i:p_i>0}\frac{w_i^2}{p_i} -\|C\|_F^2\right). \end{aligned}`

For $`W>0` the unique minimizing distribution among the specified independent sampling schemes is $`p_i^*=w_i/W`. Its mean squared error is $`(W^2-\|C\|_F^2)/s`. This is the column-row sampling principle of Drineas, Kannan and Mahoney \[A-DKM\], applied to $`A^\top` and $`B`.

*Proof.* Write $`Y=C_I/p_I` for one sample. Its expectation is $`\sum_{p_i>0}C_i=C` by the support condition. Its squared norm has expectation $`\sum_{p_i>0}w_i^2/p_i`. Expand $`\|Y-C\|_F^2` by the Frobenius inner product. The cross term has expectation $`-2\|C\|_F^2`, leaving the difference in the theorem. Independent centered samples have pairwise inner products of expectation zero, so averaging $`s` of them divides the squared error expectation by $`s`.

For the minimum, apply Cauchy–Schwarz to the vectors with coordinates $`w_i/\sqrt{p_i}` and $`\sqrt{p_i}` on the positive support. It yields

$$`W^2\le\sum_{i:p_i>0}\frac{w_i^2}{p_i}.`

Equality requires $`w_i=\lambda p_i` on the support with one common multiplier. Summing gives $`\lambda=W>0`, ruling out any positive probability on a zero term. The remaining probabilities are forced and attain equality.

This is an optimum within a specified class of estimators. It does not compare against sampling without replacement, control variates or deterministic removal of selected terms. Even within this class the objective is the sum of entrywise variances. A distribution that prioritizes a single bilinear form can differ substantially.

*Corollary 6.2.* Suppose $`p_i\ge\beta w_i/W` for every $`i` with $`0<\beta\le1`. Then

$$`\mathbb E\|\widehat C-C\|_F^2 \le\frac{\|A\|_F^2\|B\|_F^2}{\beta s}.`

Thus $`s\ge1/(\beta\delta\varepsilon^2)` suffices for error at most $`\varepsilon\|A\|_F\|B\|_F` except with probability $`\delta`.

*Proof.* For each positive term $`w_i^2/p_i\le W w_i/\beta`. Sum and discard the negative term in Theorem 6.1. The inequality $`W\le\|A\|_F\|B\|_F` is Cauchy–Schwarz on the two lists of row norms. Apply Markov to the squared error, treating zero inputs separately.

If approximate weights obey $`(1-\eta)w_i\le\widetilde w_i\le(1+\eta)w_i` with $`\eta<1` nonnegative, normalization yields $`\beta=(1-\eta)/(1+\eta)`. When the weights come from a random preliminary pass, condition on that pass and use fresh independent row samples. If the approximation event fails with probability $`\alpha`, the final failure bound is at most $`\alpha+\delta` by conditioning. An approximation that occasionally drops an active index entirely may introduce bias, so its support behavior matters as much as its typical accuracy.

## Examples where the scale matters

*Example 6.3.* Take $`n=p=1`, $`A=(1,1)^\top` and $`B=(1,-1+\gamma)^\top` with $`0<\gamma<1`. Then $`C=\gamma` and $`W=2-\gamma`. The optimal mean squared relative error is

$$`\frac{(2-\gamma)^2-\gamma^2}{s\gamma^2} =\frac{4(1-\gamma)}{s\gamma^2}.`

For fixed $`s` this diverges as the product tends to zero. Sampling is optimal in the sense of Theorem 6.1 throughout. The difficulty comes from cancellation between contributions pointing in opposite directions.

For a contrasting example let $`A=B=\operatorname{diag}(1,\tau)` with $`0<\tau<1`. The optimal distribution samples the second row with probability $`\tau^2/(1+\tau^2)`. Its omission probability is $`(1+\tau^2)^{-s}`. On omission the second diagonal entry of the estimate is zero and the original second coordinate has lost all of its squared norm. Yet the total mean squared Frobenius error is only $`2\tau^2/s`. If preserving every direction of this invertible matrix is the goal, its two input row directions deserve more equal treatment. This is one reason the next part will place the emphasis on orthonormal bases and leverage.

For a Gram matrix $`B=A` the optimal probabilities are squared row norms divided by $`\|A\|_F^2`. The identity becomes

$$`\mathbb E\|\widehat C-C\|_F^2 =\frac{(\sum_j\sigma_j^2)^2-\sum_j\sigma_j^4}{s}.`

When the nonzero singular values are all equal the relative mean squared Frobenius error is $`(r-1)/s`, where $`r=\operatorname{rank} A`. For rank one there is no error. Indeed all nonzero Gram contributions then lie on the same positive ray and normalization makes each sample equal to the answer.

## A confidence upgrade without entrywise testing

A union bound over $`np` entries loses the geometry of Frobenius error. Instead use independent repetitions and choose one of the returned matrices by comparing it to the others. This also applies when only a mean squared norm estimate is available for some other algorithm.

*Proposition 6.4.* Suppose $`b` is odd and $`\widehat C_1,\ldots,\widehat C_b` are independent estimates with $`\Pr\{\|\widehat C_j-C\|_F>R\}\le1/8` for each $`j`. For each $`j` let $`d_j` be the median of its distances to the $`b` estimates, counting itself. Select any $`j_*` minimizing $`d_j`. Then

$$`\Pr\{\|\widehat C_{j_*}-C\|_F>3R\} \le2^{-b/2}.`

*Proof.* The probability that at least half the estimates are bad is at most $`2^b8^{-(b+1)/2}\le2^{-b/2}` by the subset argument of Exercise 2.4. If a strict majority are good, each good estimate has a strict majority of the list within distance $`2R` by the triangle inequality. Hence $`d_{j_*}\le2R`. The estimates within that distance of the selected one form a strict majority, intersecting the good majority. Via any point of that intersection the triangle inequality bounds the selected error by $`2R+R`.

Apply this with $`R=\varepsilon\|A\|_F\|B\|_F/3`. In each repetition take at least $`72/(\beta\varepsilon^2)` independent row samples by Corollary 6.2. Use an odd $`b\ge2\log_2(1/\delta)` for failure at most $`\delta`. The total sample count has logarithmic dependence on failure probability. The selection step needs $`O(b^2np)` arithmetic for dense outputs plus median computations and storage of the estimates or a means of recomputing them. The selected estimator is nonlinear and its unbiasedness does not follow from that of the candidates. For a task requiring unbiasedness in a subsequent random calculation one should revisit this choice.

## Two routes to the same cross product

A second option is to use a single oblivious map $`S` that embeds the joint column space of $`[A\ B]`. Corollary 1.3 gives for unit vectors $`u\in\mathbb R^n`, $`v\in\mathbb R^p`,

$$`\begin{aligned} |u^\top(\widehat C-C)v| &\le\varepsilon\|Au\|_2\|Bv\|_2\\ &\le\varepsilon\|A\|_2\|B\|_2 \end{aligned}`

when $`\widehat C=A^\top S^\top SB`. Taking the supremum yields the corresponding spectral error bound. Alternatively, applying the first inequality to pairs of standard basis vectors, squaring and summing gives the Frobenius error at most $`\varepsilon\|A\|_F\|B\|_F`. This route protects all bilinear tests on one event but pays for the dimension of the joint range. The sampling guarantee of Corollary 6.2 avoids that dimension for its additive Frobenius target.

For a Gaussian map we can also compute an exact Frobenius mean squared error without embedding a space. Apply Exercise 2.2 to each pair of columns, one from each matrix. Every entry is unbiased, and summation of entrywise squared errors needs no independence across entries. It gives

$$`\mathbb E\|\widehat C-C\|_F^2 =\frac{\|A\|_F^2\|B\|_F^2+\|A^\top B\|_F^2}{s}.`

Compare the plus sign here with the subtraction in Theorem 6.1. With perfectly aligned Gram contributions, optimal row sampling can be deterministic in effect while Gaussian mixing still introduces random lengths. Gaussian sketches remain useful when computing probabilities is inconvenient or when an entire space must be preserved. The appropriate comparison is between algorithms under the same access, accuracy and output requirements.

## Which source of variance disappears?

For the one-sign sketch of Chapter 5 the diagonal of $`S^\top S` is exactly one. This removes a contribution that was present for Gaussian mixing. Specifically,

$$`\begin{aligned} s\,\mathbb E\|\widehat C-C\|_F^2 &=\|A\|_F^2\|B\|_F^2\\ &\quad+\|C\|_F^2-2\sum_i w_i^2. \end{aligned}`

To prove this, group the error for each unordered pair $`i<j` as the matrix $`a_i b_j^\top+a_j b_i^\top` multiplied by the collision indicator and the two signs. As in Theorem 5.3 distinct pairs have zero expected cross term, while each identical pair contributes its squared norm divided by $`s`. Summing the two individual squared norms over pairs gives $`\|A\|_F^2\|B\|_F^2-\sum_i w_i^2`. The mixed terms add up to $`\|C\|_F^2-\sum_i w_i^2` by expanding the square of $`\sum_i C_i`.

With only one common nonzero row and all other rows zero, the one-sign estimator is exact. With scalar inputs $`A=e_1`, $`B=e_2`, it instead gives a random signed unit on a collision, although every matched product is zero. A method that inspects the weights can certify the zero answer. The same second moment that rewards the absence of diagonal noise also records the cost of mixing unrelated terms.

## Exercises on weighted products

*Exercise 6.1.* Give necessary and sufficient conditions for zero variance in Theorem 6.1 at the optimal probabilities for general matrix summands $`C_i` with $`w_i=\|C_i\|_F` and $`W>0`.

*Hint.* The variance is a sum of nonnegative squared deviations in a Euclidean space.

*Solution 6.1.* Zero variance requires $`C_i/p_i^*=C` at every active index. Indeed each occurs with positive probability and contributes a nonnegative term to the expected squared deviation of a single draw. This says that all nonzero $`C_i` are positive multiples of the same matrix. Conversely if $`C_i=w_iD` on the active indices with $`\|D\|_F=1`, then each rescaled draw is $`WD=C`. Multiples with opposite signs generally violate the condition.

*Exercise 6.2.* For a fixed pair $`u,v` derive the optimal probabilities for estimating only $`u^\top C v` by independently sampling its scalar expansion. Compare them with $`p_i^*`.

*Hint.* Apply Theorem 6.1 to the one-dimensional contributions.

*Solution 6.2.* With $`z_i=(u^\top a_i)(b_i^\top v)` and at least one nonzero term, choose $`p_i=|z_i|/\sum_j|z_j|`. The theorem gives variance $`((\sum_i|z_i|)^2-(\sum_i z_i)^2)/s`. If all terms vanish return zero. For $`A=B=I_2` and $`u=v=e_1` the scalar scheme uses only the first row. The matrix optimum splits the probability equally. The scalar scheme would omit a necessary contribution to the whole matrix.

*Exercise 6.3.* Compute the excess mean squared error at probabilities $`p_i` over the minimum. Express it as a nonnegative weighted discrepancy between $`p_i` and $`p_i^*`.

*Hint.* Expand the square after dividing by $`p_i`.

*Solution 6.3.* Subtract the optimum in Theorem 6.1. Since $`w_i=Wp_i^*` the answer is

$$`\frac{W^2}{s}\sum_{i:p_i>0} \frac{(p_i^*-p_i)^2}{p_i}.`

Indeed the cross terms sum to $`-2` and the last terms to one inside the expansion. The support assumption ensures the sum of $`p_i^*` on the selected support is one. The factors $`1/p_i` penalize giving very small probabilities to substantial terms.

*Exercise 6.4.* Suppose every row has equal selection probability and $`1\le s\le m` distinct rows are sampled uniformly without replacement, with $`m>1`. Compare the error of $`(m/s)\sum_{i\text{ selected}} C_i` with uniform independent sampling.

*Hint.* Center the finite population of matrices and count ordered pairs of distinct selections.

*Solution 6.4.* Put $`D_i=C_i-C/m`. Write $`v=m^{-1}\sum_i\|D_i\|_F^2`. The inner product of two distinct draws has expectation $`-v/(m-1)` since summing over all ordered indices gives zero and the diagonal sum is $`mv`. The squared norm of the sum of $`s` centered draws has expectation $`sv-s(s-1)v/(m-1)`. Multiply by $`m^2/s^2` to obtain $`(m^2v/s)(m-s)/(m-1)`. Independent sampling gives $`m^2v/s`. The finite-population factor correctly gives zero at $`s=m` and one at $`s=1`.

# 7. Leverage and the cost of missing a row

Suppose a subspace of dimension twenty sits inside a million coordinates. How many rows must we retain to measure the length of every vector in it? In one orientation, losing a single special coordinate destroys the problem. In another orientation, each coordinate carries the same fraction of the information. A useful sampling rule should give the same answer for two matrices with the same column space, even if their column scalings differ by many orders of magnitude.

Let $`A\in\mathbb R^{m\times n}` have rank $`r\ge1` and let $`U\in\mathbb R^{m\times r}` have orthonormal columns spanning its range. Write $`u_i=U^\top e_i`, viewed as a column in $`\mathbb R^r`. We seek a sampling matrix $`S` with $`s` rows for which

$$`(1-\epsilon)\|Ax\|_2^2 \le \|SAx\|_2^2 \le (1+\epsilon)\|Ax\|_2^2`

simultaneously for all $`x`. Throughout this chapter $`0<\epsilon,\delta<1`. The failure probability must be at most $`\delta` for each fixed input. The sampling distribution may depend on the input.

## The most exposed direction

*Definition 7.1.* The row leverage scores and normalized coherence are

$$`\ell_i=\|u_i\|_2^2,\qquad \mu=\frac{m}{r}\max_i\ell_i .`

Some conventions use the maximum score itself as coherence. The normalized version equals one when all rows have equal leverage.

*Proposition 7.2.* Each $`\ell_i` lies in $`[0,1]`, the scores sum to $`r`, and

$$`\ell_i=\max_{Ax\ne0}\frac{|(Ax)_i|^2}{\|Ax\|_2^2}.`

In particular $`1\le\mu\le m/r`, and all scores are invariant under invertible changes of the column coordinates.

*Proof.* The projector $`P=UU^\top` has $`\ell_i=P_{ii}=\|Pe_i\|_2^2`. Orthogonal projection cannot increase length, and the trace of $`P` is its rank. For $`y=Ax=Uz` we have $`y_i=u_i^\top z` and $`\|y\|_2=\|z\|_2`. Cauchy–Schwarz gives the bound with equality along $`z=u_i` whenever the score is positive. If the score is zero the numerator always vanishes. The maximum therefore depends only on the column space. Comparing its largest term with the mean gives the coherence bounds.

For example, take two columns with disjoint supports, one equal to $`e_1` and the other equal to the indicator of the last $`m-1` coordinates. The first row has leverage one. All others have leverage $`1/(m-1)`. Yet every row of $`A` has norm one. Uniform sampling misses the first row with probability $`(1-1/m)^s`, and on this event the first column vanishes. Sampling in proportion to squared row norms of the original matrix makes exactly the same mistake.

At the opposite extreme, partition the $`m` coordinates into $`r` equal blocks and let the columns be normalized indicators of those blocks. The scores are $`r/m`. Uniform sampling is perfectly adapted, but one must still hit every block. A later calculation will separate the cost of coherence from the cost of seeing all directions.

## Drawing and rescaling

Choose probabilities $`p_i` satisfying

$$`p_i\ge \beta\ell_i/r,\qquad 0<\beta\le1 .`

Draw $`i_1,\dots,i_s` independently with replacement according to these probabilities. The $`j`th row of $`S` is $`e_{i_j}^\top/\sqrt{s p_{i_j}}`. A probability of zero is allowed only at a row with zero leverage. Such a row is never drawn, so no division by zero is performed. Set

$$`X_j=\frac{u_{i_j}u_{i_j}^\top}{p_{i_j}},\qquad G=U^\top S^\top S U=\frac1s\sum_{j=1}^s X_j.`

Since a missing zero row contributes nothing,

$$`\mathbb E X_j=I_r,\qquad 0\preceq X_j\preceq L I_r, \qquad L=r/\beta.`

The positive semidefinite order $`B\preceq C` means $`v^\top Bv\le v^\top Cv` for every $`v`. The only possible nonzero eigenvalue of $`X_j` is $`\ell_{i_j}/p_{i_j}`. Thus leverage sampling controls the size of the largest one-draw contribution in coordinates where the target is the identity.

There is a precise optimization here. The maximum of $`\ell_i/p_i` on the support is at least its probability-weighted mean $`r`. Equality forces this ratio to be $`r` at every positive probability, giving $`p_i=\ell_i/r`. This minimizes the worst single contribution. A particular right-hand side in a regression problem may favor a different allocation, as Chapter 8 will show.

## A matrix tail bound with its dimension visible

Chapter 4 mixed the input to reduce its maximum row energy before uniform sampling. Here the probabilities themselves vary with row energy. Both arguments depend on the same bound for independent matrices whose mean is the identity. We restate it in the notation used for regression and regularization.

*Theorem 7.3.* Suppose $`X_j` are independent real symmetric matrices of size $`r`, each with expectation $`I_r` and $`0\preceq X_j\preceq L I_r`. For $`G=s^{-1}\sum_j X_j`,

$$`\Pr\{\|G-I_r\|_2\ge\epsilon\} \le 2r\exp\left(-\frac{s\epsilon^2}{3L}\right).`

*Proof.* Apply Lemma 4.3 to $`X_1,\dots,X_s`. Its proof requires only independence, the identity expectation and the stated positive semidefinite bounds. In particular, the indices need not be uniformly distributed. The lemma uses the Golden–Thompson inequality from \[A-Tail, equation (2.6)\] to introduce the dimension through the initial trace $`\operatorname{tr}(I_r)=r`.

One can see the benefit by trying a scalar proof. For a fixed unit vector $`z`, the scalar variables $`z^\top X_jz` have mean one and lie in $`[0,L]`. The same bound in dimension one controls $`|z^\top(G-I_r)z|`. A radius $`1/2` net from Lemmas 3.2 and 3.3 needs at most $`5^r` tests at tolerance $`\epsilon/2`. This gives the sufficient condition

$$`s\ge\frac{12L}{\epsilon^2} \big(r\log 5+\log(2/\delta)\big).`

Even with exact leverage scores $`L=r`, this argument pays for the dimension twice. The matrix estimate replaces the count of directions by the trace factor and avoids the loss in tolerance.

*Corollary 7.4.* For the row sketch, it suffices to take

$$`s\ge \frac{3r}{\beta\epsilon^2}\log\frac{2r}{\delta}`

to embed the column space with probability at least $`1-\delta`. Uniform sampling satisfies the condition with $`\beta=1/\mu`.

*Proof.* Apply Theorem 7.3 with $`L=r/\beta`. For every $`z` the quadratic form $`z^\top Gz` is the squared length of $`SUz`. All vectors in the column space occur as $`Uz`. The uniform case follows by comparing $`1/m` with the largest score divided by $`r`.

## Why a logarithm appears even at coherence one

Return to the equal blocks following Proposition 7.2, with $`r\ge2`. The block labels in $`s` independent uniform draws have exactly the distribution of the row types in the coupon collector argument of Chapter 4. That calculation used only $`r` equally likely labels. It applies for every integer $`r\ge2` here. The number $`Z` of missed blocks therefore satisfies

$$`\mathbb E Z=r(1-1/r)^s,\qquad \Pr\{Z>0\}\ge\frac{\mathbb E Z}{1+\mathbb E Z}.`

If $`s\le(r-1)\log r`, then $`\mathbb E Z\ge1`. With probability at least one half a whole column vanishes. In this example even the optimal probabilities for the largest single contribution leave a logarithmic cost for independent draws.

Knowing the partition permits a different joint sampling law. Select one uniformly random index per block and multiply each selected row by $`\sqrt{m/r}`. A normalized block indicator has value $`\sqrt{r/m}` at its selected row and zero at all the other selections. In block order the sketched basis is exactly $`I_r`. Randomly permuting the output gives each draw the same marginal distribution as independent uniform sampling while keeping the embedding exact. The information about the partition and the dependence between draws together remove the risk of missing a block.

## Paying for the scores

For dense full-column-rank $`A`, thin QR gives the scores by summing squares along each row of $`Q`. This costs $`O(mn^2)` arithmetic operations for the factorization followed by $`O(mn)` for the sums. If the only objective is one least-squares fit, the QR already does most of the work needed. Exact leverage can instead be valuable for repeated response vectors, for selecting observations before another expensive computation, or when an orthonormal basis is already available.

Suppose only upper bounds $`w_i\ge\ell_i` are available with $`W=\sum_iw_i`. Sampling from $`p_i=w_i/W` is covered by the theorem with $`\beta=r/W`. The complexity penalty is the total slack $`W/r`, even if some individual rows are greatly overestimated. With an array of probabilities one can build cumulative sums in $`O(m)` time and draw by binary search in $`O(\log m)` per index. Copying the selected dense rows costs $`O(sn)`. On a disk-resident matrix, grouping repeated indices and sorting the selected rows before retrieval may matter more than the arithmetic cost of rescaling. A repeated row of multiplicity $`c` can be stored once with an additional factor $`\sqrt c` when only the squared objective matters.

## Estimating all scores in two passes

There is an apparent circularity. To sample efficiently one wants leverage scores, but to compute leverage scores one often starts by solving a problem of comparable cost. A way out is to begin with an oblivious embedding, then use a second independent random map in the opposite direction. The construction below follows the two reductions in \[B-L\]. It illustrates why two different kinds of probability statements are useful.

Assume $`A` has full column rank $`n`. Take a preliminary embedding $`T` with $`t` rows that preserves squared lengths on the entire column space within $`1\pm\eta`, for $`0<\eta<1`. Compute a thin QR factorization $`TA=QR`. On the embedding event the Gram inequalities are

$$`(1-\eta)A^\top A\preceq R^\top R \preceq(1+\eta)A^\top A .`

Inversion reverses the positive definite order. To see this, if $`0<C\preceq D` in the positive definite sense, diagonalize $`C^{-1/2}DC^{-1/2}\succeq I`. Its inverse is bounded above by the identity, and conjugating by $`C^{-1/2}` proves $`D^{-1}\preceq C^{-1}`. Now evaluate the inverted inequalities on $`A^\top e_i`. Since $`A(A^\top A)^{-1}A^\top` is the column projector, we obtain

$$`\frac{\ell_i}{1+\eta}\le \|e_i^\top A R^{-1}\|_2^2 \le\frac{\ell_i}{1-\eta}.`

Computing all the rows of this product explicitly would reintroduce $`O(mn^2)` dense work.

Condition on the preliminary sketch. A Gaussian matrix $`J` of size $`h\times n` with variance $`1/h` in each independent entry preserves the squared lengths of these $`m` fixed row vectors within $`1\pm\zeta` with failure probability at most $`\gamma` for $`h=O(\zeta^{-2}\log(m/\gamma))`, by the fixed-vector tail and a union bound. Solve $`RZ=J^\top` for the $`h` columns of $`Z`, then stream through the rows of $`A` accumulating their squared lengths after multiplication by $`Z`. The resulting estimates $`w_i` obey

$$`\frac{1-\zeta}{1+\eta}\ell_i \le w_i\le \frac{1+\zeta}{1-\eta}\ell_i .`

After normalization the condition of Corollary 7.4 holds with $`\beta=(1-\zeta)(1-\eta)/((1+\zeta)(1+\eta))`. A third independent draw now implements the actual row sampling. The failure probabilities for the preliminary embedding, the row estimates and the final sampling can be added by conditioning successively.

After forming $`TA`, the cost is $`O(tn^2+n^2h+\operatorname{nnz}(A)h)` plus probability bookkeeping. The first pass can stream an appropriate sparse embedding and the second computes the row scores. Retrieving the sampled rows may require another pass if there is no index. For small $`n` the auxiliary dimension $`h` may already exceed $`n`. In that case exact row norms of $`AR^{-1}` eliminate the second random map. Whether an approximate-score scheme saves work depends on all these costs.

*Figure 7. Replacing one exceptional row.*

One column of an orthonormal design is the first coordinate vector. The other spreads equally across the remaining seven coordinates. The row probabilities for leverage sampling are half the corresponding squared row lengths. The first row carries half of all draws in expectation.

## Exercises

*Exercise 7.1.* Give a full-column-rank matrix whose row norms can be made arbitrarily unequal by a change of coordinates while all leverage scores stay equal.

*Hint.* Begin with two identical copies of an identity matrix stacked vertically.

*Exercise 7.2.* Assume $`(1-\eta)\ell_i\le w_i\le(1+\eta)\ell_i` for $`0<\eta<1`. Determine a valid value of $`\beta` after normalization. What if the estimate holds with probability $`1-\gamma`?

*Hint.* Condition on the estimates, then use fresh draws.

*Exercise 7.3.* For exact leverage sampling, compute $`\mathbb E\|G-I_r\|_F^2`. Compare the sufficient sample size from Markov's inequality with Corollary 7.4.

*Hint.* Each sampled rank-one matrix has trace $`r`.

*Exercise 7.4.* In the equal-block example, condition on the counts $`c_1,\dots,c_r` of selected indices in the blocks. Find the exact distortion and the probability of an exact embedding when $`s=r`.

*Hint.* Compute $`G` in the basis of normalized indicators.

## Solutions

*Solution 7.1.* For $`n\ge2` stack two copies of $`I_n` and multiply on the right by $`\operatorname{diag}(M,1,\dots,1)` with $`M>1`. The original matrix divided by $`\sqrt2` has orthonormal columns. The changed matrix has the same column space and all scores equal to $`1/2`, while the ratio of the largest row norm to the smallest is $`M`.

*Solution 7.2.* The denominator is at most $`(1+\eta)r`, so $`\beta=(1-\eta)/(1+\eta)` works. On the success event for the estimates the conditional failure probability of a fresh sketch of the prescribed size is at most $`\delta`. The unconditional failure probability is at most $`\gamma+(1-\gamma)\delta`. Reusing the same draws that produced the estimates need not give the stated conditional sampling law.

*Solution 7.3.* Since $`\mathbb E X_j=I_r` and $`\operatorname{tr}X_j^2=r^2`, expanding the squared norm gives $`\mathbb E\|X_j-I_r\|_F^2=r^2-r`. Independence kills all centered cross terms in the average, so the answer is $`(r^2-r)/s`. Using $`\|\cdot\|_2\le\|\cdot\|_F` and Markov gives the sufficient size $`(r^2-r)/(\delta\epsilon^2)` for $`r>1`, quadratic in rank at fixed accuracy and failure probability. For $`r=1` each draw already reproduces the Gram matrix.

*Solution 7.4.* A draw in block $`j` contributes $`r e_j e_j^\top` before averaging, so $`G` is diagonal with entries $`r c_j/s`. The exact worst squared-length distortion is $`\max_j|r c_j/s-1|`. With $`s=r`, exactness requires that the ordered block labels form a permutation. Of $`r^r` equally likely sequences precisely $`r!` qualify, giving probability $`r!/r^r`.

# 8. What a small residual can hide

A numerical fit can be accurate on the original rows yet give a wildly inaccurate coefficient. It can also reproduce every column length exactly while giving a poor fit. These two failures have different causes. One concerns the conditioning of the original matrix. The other concerns an angle that a sketch of its columns alone need not preserve.

Fix $`A\in\mathbb R^{m\times n}` of rank $`r>0` and $`b\in\mathbb R^m`. Write $`A=U\Sigma V^\top` for a compact singular value decomposition and define

$$`\begin{aligned} x_*&=V\Sigma^{-1}U^\top b,\\ e&=b-Ax_*,\qquad \rho=\|e\|_2 . \end{aligned}`

The vector $`x_*` is the least-norm minimizer of $`\|Ax-b\|_2`. Indeed $`e` is perpendicular to the columns of $`U`, and the component of $`x` orthogonal to the columns of $`V` does not affect $`Ax`. For any $`x` the Pythagorean identity is

$$`\|Ax-b\|_2^2=\rho^2+\|A(x-x_*)\|_2^2.`

We will keep the distinction between the norm of the residual and its square throughout. Our relative objective target is at most $`(1+\epsilon)\rho^2` in squared norm.

## Solving only on the sketch

The sketch-and-solve estimator is the least-norm minimizer

$$`\widehat x=(SA)^\dagger S b ,`

where $`\dagger` denotes the Moore–Penrose inverse. Use the same sketch for both inputs. A dense implementation with full column rank forms $`SA` and $`Sb`, factors the smaller matrix by thin QR and solves a triangular system. It stores $`O(sn)` numbers for the compressed matrix and spends $`O(sn^2)` arithmetic operations on that factorization. The cost of forming it is additional. Dense Gaussian multiplication costs $`O(smn)` even if only a few entries of the solution are desired. For indexed row access, a row sketch can cost $`O(sn)` after the indices and weights are available.

*Proposition 8.1.* Suppose $`S` preserves squared lengths on $`\operatorname{range}[A\ b]` within $`1\pm\eta`, $`0\le\eta<1`. Then

$$`\|A\widehat x-b\|_2^2 \le \frac{1+\eta}{1-\eta}\rho^2 .`

In particular $`\eta\le\epsilon/(2+\epsilon)` suffices for the target.

*Proof.* Embed the residual at $`\widehat x`, use optimality on the sketch, then embed the residual at $`x_*` in the other direction. Explicitly,

$$`\begin{aligned} (1-\eta)\|A\widehat x-b\|_2^2 &\le\|S(A\widehat x-b)\|_2^2\\ &\le\|S(Ax_*-b)\|_2^2\\ &\le(1+\eta)\rho^2 . \end{aligned}`

The first argument is random and depends on $`S`. A bound for a fixed vector would not justify that step. The uniform subspace event does.

The argument remains valid for an inexact solve with a multiplicative increase in the middle inequality. But even with an exact solve this convenient argument spends more than necessary in the distortion parameter. The normal equations reveal why.

## The two quantities that matter

Measure the fitted displacement in orthonormal coordinates by $`z=U^\top A(\widehat x-x_*)`. Define

$$`G=U^\top S^\top S U,\qquad c=U^\top S^\top S e .`

The vector $`c` is the spurious correlation introduced by the sketch between an originally orthogonal residual and the column space. We assume $`G` is positive definite, equivalently that $`SU` has full column rank. This requires $`s\ge r`.

*Theorem 8.2.* For the least-norm estimator we have

$$`\begin{aligned} z&=G^{-1}c,\\ \widehat x-x_*&=V\Sigma^{-1}z,\\ \|A\widehat x-b\|_2^2&=\rho^2+\|G^{-1}c\|_2^2. \end{aligned}`

If $`\lambda_{\min}(G)\ge\alpha>0` and $`\|c\|_2\le\tau\rho`, then the squared residual is at most $`(1+\tau^2/\alpha^2)\rho^2`.

*Proof.* The possible displacement vectors $`U^\top A(x-x_*)` fill $`\mathbb R^r` because $`\Sigma` is invertible. The sketched objective in these coordinates is

$$`z^\top Gz-2c^\top z+\|Se\|_2^2.`

Completing the square gives the unique fitted displacement $`G^{-1}c`. Since $`SU` has full rank, the null spaces of $`SA` and $`A` agree. Both least-norm solutions belong to $`\operatorname{range}V`. Inverting $`A` on that space gives the coefficient identity. The residual identity follows by orthogonality, and $`\|G^{-1}\|_2\le1/\alpha` gives the bound.

This is the structural separation behind analyses such as \[B-D, §3.1\]. There is no upper bound on $`G` in the sufficient conditions. We need enough curvature in the sampled directions and little accidental alignment with $`e`. Nor must we know $`\rho` to run the method. It enters the analysis of a data-independent choice of sketch size.

A sketch of the column space alone does not suffice. Take $`A=e_1`, $`b=e_2` in $`\mathbb R^2` and $`S=(1,M)`. Then $`G=1` exactly while $`c=M` and the squared residual becomes $`1+M^2`. More rows in the sketch do not fix the logical error of ignoring $`c`. One could append as many zero rows as desired to this example.

## A sharper use of the augmented space

Suppose $`\rho>0` and set $`v=e/\rho`. The columns of $`W=[U\ v]` are orthonormal. Under the hypothesis of Proposition 8.1,

$$`W^\top S^\top SW-I =\begin{pmatrix}G-I& c/\rho\\ c^\top/\rho&\|Sv\|_2^2-1\end{pmatrix}`

has norm at most $`\eta`. Its last column gives $`\|c\|_2\le\eta\rho`, while its principal block bounds the smallest eigenvalue of $`G` below by $`1-\eta`. Thus $`\eta` of order $`\sqrt\epsilon` already suffices. The same matrix gives an exact sharp constant.

*Proposition 8.3.* Under the hypothesis of Proposition 8.1 one has

$$`\|A\widehat x-b\|_2^2\le\frac{\rho^2}{1-\eta^2}.`

The constant is attained in two ambient dimensions.

*Proof.* If $`\rho=0` or $`z=0` the claim follows from Theorem 8.2. Otherwise put $`u=z/\|z\|_2`, $`g=u^\top G u` and $`h=u^\top c/\rho`. Since $`Gz=c`,

$$`\|z\|_2/\rho=h/g .`

Apply the norm bound for the displayed block matrix to $`(u,0)`. The squared length of the upper part is at least $`(g-1)^2` by Cauchy–Schwarz, and the lower entry is $`h`. Therefore

$$`h^2\le \eta^2-(g-1)^2 .`

For $`g>0` an elementary identity gives

$$`\begin{aligned} &\eta^2 g^2-(1-\eta^2)\big(\eta^2-(g-1)^2\big)\\ &\qquad=(g-1+\eta^2)^2 . \end{aligned}`

It follows that $`h^2/g^2\le\eta^2/(1-\eta^2)`. Add one and use the residual identity.

To attain equality take $`A=e_1`, $`b=e_2` and a sketch with

$$`S^\top S= \begin{pmatrix} 1-\eta^2&\eta\sqrt{1-\eta^2}\\ \eta\sqrt{1-\eta^2}&1+\eta^2 \end{pmatrix}.`

The difference from the identity is traceless with determinant $`-\eta^2`, hence has eigenvalues $`\pm\eta`. A real positive square root exists. Here $`g=1-\eta^2` and the chosen $`h` makes both inequalities equalities.

Thus it suffices that $`\eta^2\le\epsilon/(1+\epsilon)`. For an embedding whose sample bound is proportional to $`\eta^{-2}`, this improves the dependence from $`\epsilon^{-2}` to $`\epsilon^{-1}`. The improvement comes from measuring a squared residual whose first variation at $`x_*` vanishes.

## Sampling without the extra column

Leverage scores of $`A` can be prepared without observing $`b`. For a single fixed response, one can then control $`c` by an independent calculation. Use the probabilities and weights of Chapter 7 and write $`e_i^{\mathrm{res}}` for entry $`i` of $`e`. Then $`c` is an average of independent vectors with common law

$$`Y=u_i e_i^{\mathrm{res}}/p_i \quad\text{with probability }p_i .`

Its mean is zero because $`U^\top e=0` and all omitted $`u_i` are zero. Hence

$$`\begin{aligned} \mathbb E\|c\|_2^2 &=\frac1s\sum_{i:p_i>0} \frac{\ell_i(e_i^{\mathrm{res}})^2}{p_i}\\ &\le \frac{r}{s\beta}\rho^2 . \end{aligned}`

On rows where the residual is supported but leverage is zero, the sketch may miss the residual norm entirely. Those rows cannot displace the optimizer, since the entries of $`Ax` there are identically zero.

*Corollary 8.4.* For $`0<\epsilon,\delta<1`, the sketched fit meets the squared objective target with probability at least $`1-\delta` if

$$`s\ge\max\left\{ \frac{12 r}{\beta}\log\frac{4r}{\delta}, \frac{8 r}{\beta\delta\epsilon}\right\}.`

*Proof.* The first bound ensures $`\lambda_{\min}(G)\ge1/2` except with probability at most $`\delta/2` by Theorem 7.3. The second gives $`\|c\|_2^2\le\epsilon\rho^2/4` except with probability at most $`\delta/2` by Markov's inequality for $`\rho>0`. For $`\rho=0` this event is automatic. Use the union bound, then Theorem 8.2.

The factor $`1/\delta` here is the cost of the elementary second-moment proof. For high confidence one may make independent fits each with success probability at least $`3/4` and choose the candidate of smallest true residual. For $`h` trials the failure probability is at most $`4^{-h}`. Computing all those residuals needs another pass over the original data, with $`O(hmn)` arithmetic for dense data, even if simultaneous evaluation saves input traffic. Selecting the lowest sketched residual from unrelated training sketches has no corresponding proof.

## A response chosen after the sketch

For a fixed $`S` with $`SU` of full rank, the map from responses to fitted values is a generally oblique projector

$$`\Pi_S=U(SU)^\dagger S .`

It fixes the range of $`U` because $`(SU)^\dagger SU=I_r` and its image lies in that range. Hence it squares to itself. An orthogonal projector onto the same space is $`P=UU^\top`. Their difference vanishes on the fitted subspace. The largest squared residual ratio over all inconsistent responses, assuming $`r<m`, is exactly

$$`1+\|\Pi_S-P\|_2^2 .`

Indeed write $`b=Pb+e`. Then the displacement of the fit is $`(\Pi_S-P)e`, so the formula follows by Pythagoras and maximization over the unit sphere of the orthogonal complement. That sphere contains a maximizer by compactness and the fact that $`\Pi_S-P` vanishes on the complementary subspace.

Consider the intercept-only model with $`A` the all-ones column. Choose a subset of $`s<m` distinct rows and rescale by $`\sqrt{m/s}`. This preserves the sole column length exactly. The sketched fit replaces the full mean by the mean on the subset. If $`w` gives weight $`1/s` on the selected entries and zero elsewhere, and $`v` gives $`1/m` everywhere, then

$$`\Pi_S-P=\mathbf 1(w-v)^\top .`

The squared norm of this rank-one matrix equals $`m\|w-v\|_2^2=m/s-1`. The worst squared residual ratio is $`m/s` for every subset of that size. The explicit maximizing response $`w-v` has zero overall mean and depends on the chosen rows. In contrast a response fixed independently of the subset need not align with this direction. A proof for any one fixed response does not establish a simultaneous guarantee for this family.

There is an intermediate case relevant when a single factorization serves many inputs. Suppose all responses belong to a known $`q`-dimensional subspace $`D`. Embed $`\operatorname{range}A+D`, whose dimension is at most $`r+q`. Proposition 8.3 then holds for every such response on one common event, including responses chosen after seeing the sketch. One can alternatively control a finite list of fixed responses by assigning each its own failure budget and taking a union bound. No independence between those success events is needed.

## Turning a fit guarantee into a parameter guarantee

The singular values reenter when we ask for the actual coefficient vector. Let $`\sigma_r` denote the smallest positive singular value. Under the target,

$$`\|\widehat x-x_*\|_2\le\sqrt\epsilon\,\rho/\sigma_r`

provided the rank preservation and least-norm conventions of Theorem 8.2 hold. For nonzero $`Ax_*` this implies

$$`\frac{\|\widehat x-x_*\|_2}{\|x_*\|_2} \le \sqrt\epsilon\,\frac{\sigma_1}{\sigma_r} \frac{\rho}{\|Ax_*\|_2}.`

Indeed $`\|Ax_*\|_2\le\sigma_1\|x_*\|_2`. The last ratio measures the tangent of the angle of $`b` from the fitted subspace. A small fitted signal or a weak singular direction can ruin a relative coefficient claim.

For example, take columns $`e_1,\gamma e_2` in three dimensions, $`0<\gamma<1`, and $`b=e_1+e_3`. Take sketch rows $`e_1^\top` and $`e_2^\top+t e_3^\top`. The full solution is $`(1,0)^\top`, the sketched solution $`(1,t/\gamma)^\top`. The relative squared objective is $`1+t^2`, independent of $`\gamma`. Yet the absolute change in the second coefficient grows without limit as $`\gamma` tends to zero. This example also distinguishes the role of a preconditioner, which can make an iteration well behaved without making the original coefficient statistically identifiable.

*Figure 8. Excess residual and prediction error.*

The two marked points on the fitted space give the predictions from two solutions. Only the full least-squares fit has a displacement perpendicular to the space. The shaded triangle explains why prediction error enters the residual identity as a square.

## Exercises

*Exercise 8.1.* Fix $`S` with $`SU` of full rank. Characterize the condition that the sketched and original fitted values agree for every response $`b`.

*Hint.* Ask which vectors can occur as residuals.

*Exercise 8.2.* Suppose a solver returns a displacement $`\widetilde z` whose sketched squared objective exceeds the minimum by at most $`\Delta`. Bound the true squared residual using $`\alpha,\tau` from Theorem 8.2.

*Hint.* Complete the square a second time.

*Exercise 8.3.* For known $`U,e`, minimize the second moment of $`c` over probabilities positive on every positive-leverage row. Identify when the optimum is only an infimum.

*Hint.* Apply Cauchy–Schwarz to the sum of the square roots of the numerators.

*Exercise 8.4.* For $`A=(1,1)` as a one-row matrix and $`b=2`, give a family of exact solutions with unbounded norm. Explain why a rank-preserving sketch and small residual alone cannot control a solver's choice among them.

*Hint.* Compute both singular directions of the parameter space.

## Solutions

*Solution 8.1.* The possible residuals are exactly $`\operatorname{range}(U)^\perp`, since any such vector is its own residual. By Theorem 8.2 the condition is $`U^\top S^\top S(I-UU^\top)=0`. Symmetry of $`S^\top S` makes this equivalent to that matrix preserving the column space and its orthogonal complement. It need not act by the identity on either one.

*Solution 8.2.* The excess on the sketch is $`(\widetilde z-z)^\top G(\widetilde z-z)`, so the displacement error is at most $`\sqrt{\Delta/\alpha}`. Add the bound $`\|z\|_2\le\tau\rho/\alpha` and use Pythagoras. The true squared residual is at most $`\rho^2+(\tau\rho/\alpha+\sqrt{\Delta/\alpha})^2`. Orthogonality of the original residual does not imply orthogonality of the two displacement errors to one another.

*Solution 8.3.* Put $`a_i=\sqrt{\ell_i}|e_i^{\mathrm{res}}|`. Cauchy–Schwarz gives $`\sum a_i^2/p_i\ge(\sum a_i)^2`, with zero scores omitted as needed. If the sum is positive, equality requires $`p_i` proportional to $`a_i` and no mass outside their positive support. This is feasible if each positive-leverage row has nonzero residual. Otherwise mix the proposed distribution with a vanishing positive fraction of exact leverage sampling. The limit achieves the infimum $`(\sum a_i)^2/s` for the second moment, though the minimum is unattained. When all $`a_i` vanish every admissible law gives zero. The formal optimum requires the residual of the very problem being solved and may give poor control of $`G`.

*Solution 8.4.* The solutions are $`(1+t,1-t)^\top` for real $`t`. The range of $`A^\top` is spanned by $`(1,1)^\top` and the null direction by $`(1,-1)^\top`. Their orthogonality shows the squared norm is $`2+2t^2`, minimized at zero. Any rank-preserving sketch preserves the zero residual of all these vectors. A convention such as the minimum-norm choice is essential for bounds in parameter space.

# 9. The probability law of a compressed fit

Take a tall linear regression with a million responses and a hundred coefficients. Suppose the sketch contains about ten thousand rows. A calculation below will put the expected squared residual within roughly one percent of its best possible value. The same sketch can increase the mean squared error of the fitted signal by a factor of about one hundred. The discrepancy is real. The two experiments use the same estimator and different definitions of accuracy.

For the first experiment, hold both $`A` and $`b` fixed. Use the notation $`U,\Sigma,V,e,\rho` from Chapter 8, rank $`r\ge1` and sketch size $`s\ge r`. The entries of $`S\in\mathbb R^{s\times m}` are independent centered Gaussians with variance $`1/s`. The factor $`1/\sqrt{s}` in $`S` cancels from the exact optimizer. It is nevertheless useful when checking what the sketched objective estimates.

## Conditioning on the sampled design

Assume first that $`\rho>0`. Put

$$`H=\sqrt{s}\,SU,\qquad g=\sqrt{s}\,Se/\rho .`

The rows of $`[H\ g]` are independent standard normal vectors of dimension $`r+1`. Indeed each row of $`\sqrt{s}S` has identity covariance, and the columns of $`[U\ e/\rho]` are orthonormal. Joint normality promotes zero pairwise covariances to independence. In particular $`g` is independent of $`H`. Almost surely $`H` has full column rank. The determinant of its first $`r` rows is a nonzero polynomial in variables with a density, and its zero set has measure zero.

With $`z=U^\top A(\widehat x-x_*)` as before, the two matrices in the normal equations now give

$$`w:=z/\rho=(H^\top H)^{-1}H^\top g .`

Conditional on $`H`, $`w` is Gaussian with mean zero and covariance $`(H^\top H)^{-1}`. Replacing that covariance by the inverse of the expected Gram matrix would suggest variance $`1/s` in each direction. The actual answer can be arbitrarily larger, even infinite. The random inverse gives special importance to rare draws with a small singular value.

## Integrating the random inverse

Write $`\chi_d^2` for the distribution of the sum of squares of $`d` independent standard real normals. Its density on the positive half-line is

$$`f_d(t)=\frac{t^{d/2-1}e^{-t/2}}{2^{d/2}\Gamma(d/2)}.`

One obtains this density from the rotationally invariant normal by integrating in radial coordinates and putting $`t` equal to the square of the radius. Its behavior at zero will decide which expectations exist.

*Theorem 9.1.* Put $`\nu=s-r+1`. Let $`h` be a standard $`r`-dimensional Gaussian and $`T` an independent $`\chi_\nu^2` variable. With $`A,b` fixed,

$$`\widehat x-x_* \ \overset{d}{=}\ \rho V\Sigma^{-1}\frac h{\sqrt T}.`

In particular, for $`\rho>0`,

$$`\frac{\|A\widehat x-b\|_2^2}{\rho^2} \ \overset{d}{=}\ 1+\frac{\chi_r^2}{\chi_\nu^2},`

where the two chi-squares on the right are independent. Compare the complete Gaussian sketch in \[B-A, §3\].

*Proof.* We derive the law of $`w` directly from its conditional density. For a trial point $`a\in\mathbb R^r`, up to constants independent of $`a` the density equals the integral over real $`s\times r` matrices $`H` of

$$`\det(H^\top H)^{1/2} \exp\left[-\tfrac12 \operatorname{tr}\big(H^\top H(I_r+aa^\top)\big)\right].`

The measure is ordinary Lebesgue measure in all $`sr` entries. The determinant factor comes from the conditional Gaussian precision and the identity term in the exponent comes from the density of $`H`. Set $`B=I_r+aa^\top` and $`J=HB^{1/2}`. This is an invertible change for every $`a`. Each row gives Jacobian factor $`\det(B)^{-1/2}` in expressing the old volume form through the new one. Moreover

$$`\det(H^\top H)^{1/2} =\det(B)^{-1/2}\det(J^\top J)^{1/2}.`

Cyclic invariance of trace removes $`B` from the exponent. The remaining integral is positive and finite since a polynomial growth factor is integrable against the matrix Gaussian. All dependence on $`a` is now

$$`\det(B)^{-(s+1)/2} =(1+\|a\|_2^2)^{-(s+1)/2}.`

The determinant equality follows by diagonalizing along $`a` and its orthogonal complement.

On the other hand the density of $`h/\sqrt T` at $`a` is proportional to

$$`\int_0^\infty t^{(r+\nu)/2-1}e^{-t(1+\|a\|_2^2)/2}\,dt .`

Rescale $`t` by $`1+\|a\|_2^2` and use $`r+\nu=s+1`. This gives the same dependence on $`a`. Both densities integrate to one, so the constants agree. Multiplying by $`\rho V\Sigma^{-1}` gives the coefficient law by Theorem 8.2. If $`\rho=0`, rank preservation gives the deterministic answer $`\widehat x=x_*`, consistent with the first formula. For positive $`\rho` Pythagoras and $`\|h\|_2^2\sim\chi_r^2` give the second formula.

This is a multivariate Student law after scaling. The same random denominator appears in all coordinates, so their marginal heavy tails cannot be modeled by independent Student variables. For instance a small $`T` increases every conditional coordinate variance simultaneously in the mixture representation.

## Expectations and exact thresholds

*Corollary 9.2.* For positive $`\rho` the sketched coefficients have finite first absolute moment when $`s>r` and then $`\mathbb E_S\widehat x=x_*`. For $`s>r+1`,

$$`\begin{aligned} \operatorname{Cov}_S(\widehat x) &=\frac{\rho^2}{s-r-1}V\Sigma^{-2}V^\top,\\ \mathbb E_S\|A\widehat x-b\|_2^2 &=\rho^2\left(1+\frac r{s-r-1}\right). \end{aligned}`

For $`s=r` the coefficient norm has infinite expectation, and for $`s=r,r+1` the squared residual has infinite expectation.

*Proof.* Near zero the negative moment integral for $`T^{-p}` behaves like the integral of $`t^{\nu/2-p-1}`. The tail at infinity is exponentially integrable, so finiteness is equivalent to $`\nu>2p`. Use $`p=1/2` for the norm, observing that the independent Gaussian numerator has strictly positive finite expected norm after applying $`V\Sigma^{-1}`. Symmetry then gives the mean when it exists. For $`p=1` the gamma recursion yields

$$`\mathbb E T^{-1} =\frac{\Gamma(\nu/2-1)}{2\Gamma(\nu/2)} =\frac1{\nu-2}.`

Now use the independent numerator's covariance $`I_r` and expected squared length $`r`.

When $`s=r`, the schematic objection that a square Gaussian matrix might be singular misses the actual failure. It is invertible with probability one. The estimator is finite for almost every draw. The distribution of those finite values has no integrable absolute first moment. Conditional zero means cannot be averaged indiscriminately when the positive and negative parts have infinite expectation.

For a probability guarantee let $`F_{r,\nu}` denote the law of $`(\chi_r^2/r)/(\chi_\nu^2/\nu)` using independent variables, and write $`q_{1-\delta}(r,\nu)` for its $`1-\delta` quantile. The squared objective target holds with probability at least $`1-\delta` exactly when

$$`\frac r\nu q_{1-\delta}(r,\nu)\le\epsilon .`

This criterion permits a numerical search over integer sketch sizes without knowing $`A` or $`\rho`, provided $`\rho>0` and the sketch is Gaussian. It applies to one fixed response. A sketch chosen after inspecting several fits and keeping the most favorable output is no longer a fresh draw from this law.

## An observable measure of uncertainty

The full residual $`\rho` may be unavailable once the stream of input data has been discarded. The smaller problem itself contains an estimate. Let

$$`D_s=\|S(A\widehat x-b)\|_2^2 .`

For $`s>r` and $`\rho>0` the variable $`sD_s/\rho^2` has law $`\chi^2_{s-r}` and is independent of $`w`. Indeed, for $`P_H` the orthogonal projector onto the columns of $`H`,

$$`sD_s/\rho^2=\|(I-P_H)g\|_2^2 .`

Conditional on $`H`, the two orthogonal projections of $`g` are independent. The coefficient error uses only $`P_Hg`, and the residual statistic has a distribution depending on the dimension of the other subspace alone. To pass to unconditional independence, test the product of any bounded functions of the two quantities. Conditional expectation factors, and the factor from the residual is constant in $`H`. Taking the outer expectation therefore gives the product of expectations.

Thus $`sD_s/(s-r)` is unbiased for $`\rho^2`. Its relative standard deviation is $`\sqrt{2/(s-r)}`. A small training residual is built into a nearly square sketch even for badly inconsistent data. At $`s=r` the compressed problem interpolates exactly.

For a contrast vector $`a\in\mathbb R^n` with $`V^\top a\ne0`, let

$$`v_a=a^\top\big((SA)^\top SA\big)^\dagger a .`

Since $`(SA)^\top SA=V\Sigma H^\top H\Sigma V^\top/s`, the conditional variance of $`a^\top(\widehat x-x_*)` is $`\rho^2 v_a/s`. The residual statistic then gives the pivot

$$`\frac{a^\top(\widehat x-x_*)} {\sqrt{D_s v_a/(s-r)}}\ \sim\ t_{s-r},`

where $`t_d` is a standard normal divided by the square root of an independent $`\chi_d^2/d`. This pivot conditions on the sampled design with the original inputs fixed. Its degrees of freedom are $`s-r`, whereas the unconditional coefficient mixture used $`s-r+1`. The two statements solve different normalization problems. Neither yet provides an interval for a population coefficient under a noisy response model.

## When the observations are random too

Assume $`m>n`, $`A` has full column rank $`n` and

$$`b=A\theta+\xi,\qquad \mathbb E\xi=0,\qquad \mathbb E\xi\xi^\top=\sigma^2 I_m`

with $`\sigma>0`. Draw $`S` independently of $`\xi` with $`s>n+1`. No Gaussian assumption on the observation noise is needed for the next computation. Let $`P=UU^\top`. Then $`Ax_*-A\theta=P\xi` and $`e=(I-P)\xi`, so

$$`\begin{aligned} \mathbb E_\xi\|Ax_*-A\theta\|_2^2&=n\sigma^2,\\ \mathbb E_\xi\|Ax_*-b\|_2^2&=(m-n)\sigma^2. \end{aligned}`

Each follows by taking a trace against the covariance. The first error measures estimation of the noiseless signal at the observed design points. The second is the training residual left after fitting. Their scales are very different in a tall problem, as emphasized by \[B-RM\].

Condition on the observations. The sketch error in the fit has conditional mean zero and expected squared length $`\rho^2 n/(s-n-1)` by Corollary 9.2. The cross term with $`Ax_*-A\theta` vanishes in conditional expectation. Thus the prediction error ratio and residual ratio, in that order, are

$$`\begin{aligned} \frac{\mathbb E\|A\widehat x-A\theta\|_2^2}{n\sigma^2} &=1+\frac{m-n}{s-n-1},\\ \frac{\mathbb E\|A\widehat x-b\|_2^2}{(m-n)\sigma^2} &=1+\frac n{s-n-1}. \end{aligned}`

Both expectations include observation and sketch randomness. The same absolute extra squared error enters each numerator. Dividing by a much smaller baseline makes the first increase much larger.

With $`m=10^6`, $`n=100` and $`s=10\,101` the common denominator in the increments is $`10\,000`. The residual ratio is $`1.01` and the prediction ratio is $`100.99`. Even $`s=m` would nearly double the prediction error when $`m` is much larger than $`n`. A square Gaussian transformation is not an orthogonal change of coordinates. These formulas concern a complete Gaussian sketch in which both design and responses are compressed and the result is used directly. They impose no such loss on using that same sketch only to accelerate a solve against the original data.

## Exercises

*Exercise 9.1.* For $`r=s=1` and $`\rho>0`, compute the probability that the squared residual is at most twice the optimum. Reconcile it with the infinite expectation.

*Hint.* Interpret the ratio of two independent standard normal squares by symmetry.

*Exercise 9.2.* For $`s>r+3` compute the variance of the squared residual divided by $`\rho^2`. Assume $`\rho>0`.

*Hint.* The second moment of $`\chi_r^2` is $`r(r+2)`.

*Exercise 9.3.* Suppose $`h` independent Gaussian sketches of equal size $`s>r+1` are used to fit one fixed problem. Average the coefficient vectors. Find its expected squared residual and compare it with one sketch of size $`hs`.

*Hint.* The unbiased errors are independent after the data are fixed.

*Exercise 9.4.* In the noisy model compute the covariance of the sketched coefficient vector under both sources of randomness. Which directions are most affected?

*Hint.* Use conditional covariance and the singular basis.

*Exercise 9.5.* In the contrast calculation, explain what happens if $`a\ne0` and $`V^\top a=0`. Is the population contrast identifiable when $`A` is rank deficient?

*Hint.* Add a null vector to a candidate coefficient.

## Solutions

*Solution 9.1.* The event is that the numerator square is at most the denominator square. They are independent with the same continuous distribution, so this occurs with probability one half. The median of the objective ratio is two. Its mean diverges because the denominator can be arbitrarily close to zero with enough probability to make its reciprocal nonintegrable. A median says nothing about that integral.

*Solution 9.2.* With $`\nu=s-r+1>4` one has $`\mathbb E T^{-2}=1/((\nu-2)(\nu-4))` by two uses of the gamma recursion. Thus the variance is

$$`\frac{r(r+2)}{(\nu-2)(\nu-4)} -\frac{r^2}{(\nu-2)^2} =\frac{2r(r+\nu-2)}{(\nu-2)^2(\nu-4)}.`

Adding one in the residual ratio does not affect variance.

*Solution 9.3.* The mean fitted displacement has covariance $`\rho^2 I_r/[h(s-r-1)]` in $`U` coordinates, by independence. Add its expected squared length to $`\rho^2`. The ratio for nonzero residual is $`1+r/[h(s-r-1)]`. A single sketch of size $`hs` gives $`1+r/(hs-r-1)`, strictly smaller for $`h>1`. Averaging pays the loss of degrees of freedom in every fit. Smaller factorizations may still be easier to distribute.

*Solution 9.4.* The conditional mean is $`x_*=\theta+A^\dagger\xi`, of covariance $`\sigma^2(A^\top A)^{-1}`. The expected conditional covariance is $`(m-n)\sigma^2(A^\top A)^{-1}/(s-n-1)`. Their sum gives the answer. Each original variance is multiplied by the same prediction ratio. Absolute variances are largest along the right singular vectors corresponding to the smallest singular values.

*Solution 9.5.* Both least-norm estimators belong to the range of $`V`, so the contrast of their difference is identically zero. Also $`v_a=0`, making the formal pivot undefined. In a rank-deficient population model the parameters $`\theta` and $`\theta+a` produce the same distribution of data for fixed additive noise, since $`Aa=0`. Their contrasts differ by $`\|a\|_2^2`. A deterministic convention for reporting the fit therefore cannot establish identifiability of that contrast.

# 10. Using the sketch as a change of coordinates

Suppose we can visit the original matrix repeatedly. There is then a second use for the small factorization that produced $`\widehat x`. It can supply coordinates in which the full least-squares problem is well conditioned. We will solve against every original observation in those coordinates. The sketch need only achieve constant distortion, even if the desired final residual is accurate to many digits.

Assume $`m\ge n\ge1`, $`A` has full column rank and $`S` preserves squared lengths on the range of $`A` within $`1\pm\eta`, where $`0\le\eta<1`. No hypothesis about $`Sb` is made. We work first in exact arithmetic and separate the numerical qualifications at the end. The use of a fast mixing transform, sampled QR and iterative solution is illustrated by Blendenpik \[B-B\].

## Right preconditioning from thin QR

Compute a thin QR factorization

$$`SA=QR,\qquad Q^\top Q=I_n,`

where $`R` is square and upper triangular. It is nonsingular because the embedding preserves rank. Use the new variable $`y=Rx` and the matrix $`B=AR^{-1}`. Thus the objective is $`\|By-b\|_2^2`, and the optimal fitted vector remains $`Ax_*=By_*`. The equality is exact for any invertible $`R`. The role of randomness concerns the difficulty of finding that optimum.

*Theorem 10.1.* The eigenvalues of $`B^\top B` belong to the interval $`[a,d]` with

$$`a=\frac1{1+\eta},\qquad d=\frac1{1-\eta}.`

Consequently $`\kappa_2(B)\le\sqrt{(1+\eta)/(1-\eta)}`.

*Proof.* For any $`y` the vector $`By` is in the range of $`A`, and $`SBy=Qy`. Hence

$$`(1-\eta)\|By\|_2^2\le\|y\|_2^2 \le(1+\eta)\|By\|_2^2 .`

Divide in the two directions. The resulting bounds on the Rayleigh quotient are exactly $`a` and $`d`. The singular values of $`B` are the square roots of the eigenvalues of $`B^\top B`, proving the condition estimate.

More precisely, write $`A=U R_A` with orthonormal $`U` and invertible $`R_A`. Since $`SU=Q R R_A^{-1}`, the singular values of $`SU` are those of $`R R_A^{-1}`. The matrix $`B=U R_A R^{-1}` has their reciprocals in reverse order. This identity explains how a poorly conditioned $`A` can be transformed successfully. The triangular factor absorbs the troublesome scaling.

As an example let $`A` have orthogonal columns with lengths $`1` and $`10^{-8}`. If $`\eta=1/2`, the bound on $`\kappa_2(B)` is $`\sqrt3` despite a condition number of $`10^8` in the original coordinates. This does not change the intrinsic sensitivity of $`x_*` to perturbations of the data. Mapping a computed $`y` back through a triangular solve still involves the small original scale.

## What an iteration actually does

There is no need to store $`B` or form an explicit inverse. To apply $`B` to a vector $`v`, solve $`Rz=v` by back substitution and return $`Az`. To apply $`B^\top` to $`u`, compute $`A^\top u` and solve $`R^\top z=A^\top u`. Thus one pair of products costs two original matrix applications plus $`O(n^2)` arithmetic, with just a triangular factor in additional dense storage. With a standard sparse layout each application costs $`O(\operatorname{nnz}(A)+m+n)`, allowing for row or column pointers and initialization of dense outputs. When $`A` has very few nonzeros per column, the dense triangular work can dominate.

One simple iteration starting at $`y_0` with a step size $`\alpha>0` takes the form

$$`y_{j+1}=y_j+\alpha B^\top(b-By_j).`

The full residual appears inside the correction. Starting from the fitted variable of the compressed problem is convenient if $`Sb` was already computed. That initialization is $`y_0=Q^\top Sb` because $`\|Qy-Sb\|_2` is minimized there. One can instead choose zero, in which case the sketch never touches $`b`.

*Proposition 10.2.* For $`\alpha=2/(a+d)=1-\eta^2`,

$$`\|B(y_j-y_*)\|_2\le \eta^j\|B(y_0-y_*)\|_2.`

The same factor holds for the Euclidean error in $`y`.

*Proof.* Let $`C=B^\top B` and $`h_j=y_j-y_*`. The normal equation cancels the part of $`b` outside the range of $`B`, giving $`h_{j+1}=(I-\alpha C)h_j`. In an orthonormal eigenbasis each coordinate is multiplied by $`1-\alpha\lambda`. The maximum absolute value of this linear function over the interval occurs at an endpoint. Our choice makes the endpoint values equal and opposite with magnitude $`(d-a)/(d+a)=\eta`. Squaring and summing gives the Euclidean estimate. Weighting the same squares by $`\lambda` gives the fitted estimate because $`\|Bh_j\|_2^2=h_j^\top C h_j`.

If $`\eta=0` one step suffices. At $`\eta=1/2` each step halves the guaranteed fitted error. Thirty such steps give a reduction by at least a factor $`2^{30}` in exact arithmetic. For an arbitrary inconsistent data set this conclusion concerns the distance to the best fit, not the entire residual norm. Pythagoras gives

$$`\|By_j-b\|_2^2-\rho^2 \le\eta^{2j}\|B(y_0-y_*)\|_2^2 .`

The irreducible residual cannot be reduced by iterating.

## Why a Krylov method can improve the rate

Set $`g_0=B^\top(b-By_0)` and define

$$`\mathcal K_j(C,g_0) =\operatorname{span}\{g_0,Cg_0,\dots,C^{j-1}g_0\}.`

For $`j=0` use the zero space. Consider the iterate minimizing the original residual norm in $`y_0+\mathcal K_j(C,g_0)`. This is the exact-arithmetic minimization underlying LSQR, implemented by Golub–Kahan bidiagonalization \[B-PS\]. We derive an error bound before discussing that implementation.

*Theorem 10.3.* If $`0<a<d`, put $`\kappa=\sqrt{d/a}`. The residual-minimizing Krylov iterate satisfies

$$`\|B(y_j-y_*)\|_2\le 2\left(\frac{\kappa-1}{\kappa+1}\right)^j \|B(y_0-y_*)\|_2.`

*Proof.* Since $`g_0=-Ch_0`, any candidate error equals $`p(C)h_0` for some polynomial of degree at most $`j` with $`p(0)=1`, and conversely. Indeed $`p(t)=1-tq(t)` for a polynomial $`q` of degree at most $`j-1` if $`j>0`. Adding $`q(C)g_0` realizes this error. Pythagoras shows that minimizing the residual minimizes the fitted error. Diagonalizing $`C` bounds the latter for each candidate by $`\max_{[a,d]}|p|` times the initial fitted error.

The Chebyshev polynomials are defined by $`T_0=1`, $`T_1(t)=t` and $`T_{j+1}=2tT_j-T_{j-1}`. The cosine addition identity proves $`T_j(\cos u)=\cos(ju)` by induction. Thus they have absolute value at most one on $`[-1,1]`. Put

$$`p(t)=\frac{T_j((d+a-2t)/(d-a))} {T_j((d+a)/(d-a))}.`

The numerator is bounded by one throughout the interval, and $`p(0)=1`. For $`z>1` let $`\xi=z+\sqrt{z^2-1}`. The same recurrence with the two initial values gives $`T_j(z)=(\xi^j+\xi^{-j})/2`, since $`\xi+\xi^{-1}=2z`. At $`z=(d+a)/(d-a)` one obtains $`\xi=(\kappa+1)/(\kappa-1)`. Bounding the denominator below by $`\xi^j/2` proves the claim, including $`j=0`.

The actual minimizer can be much better than this uniform estimate. If $`h_0` is supported on just $`p` distinct eigenvalues, a degree $`p` polynomial with constant term one and zeros at those eigenvalues gives the exact answer. The theorem used an enclosing interval only because the precise spectrum and error components are seldom known.

## The smaller least-squares problem inside LSQR

For a nonzero initial residual $`r_0=b-By_0` define $`\beta_1=\|r_0\|_2` and $`u_1=r_0/\beta_1`. Let $`\alpha_1=\|B^\top u_1\|_2` and $`v_1=B^\top u_1/\alpha_1` if $`\alpha_1>0`. When $`\alpha_1=0` the initial normal residual is zero and $`y_0` is already optimal. For subsequent steps form

$$`\begin{aligned} \beta_{i+1}u_{i+1}&=Bv_i-\alpha_i u_i,\\ \alpha_{i+1}v_{i+1}&=B^\top u_{i+1}-\beta_{i+1}v_i, \end{aligned}`

choosing the positive normalizers to make new vectors of length one. Stop growth if a required normalizer is zero. The vectors within each sequence are orthogonal in exact arithmetic. To prove this inductively, pair the first right side against each previous $`u_h`. The relation for $`B^\top u_h` puts it in the span of $`v_{h-1},v_h`, with the first vector absent at $`h=1`. Only the $`h=i` inner product with $`Bv_i` can be nonzero and that value is $`\alpha_i`. Subtracting cancels it. Pairing the second right side with earlier $`v_h` uses the just-established first relation and cancels the sole coefficient $`\beta_{i+1}`.

Collect the first $`j` right vectors in $`V_j` and the first $`j+1` left vectors in $`U_{j+1}`. Then $`BV_j=U_{j+1}D_j` with lower bidiagonal $`D_j` of size $`(j+1)\times j`. Its entries are $`\alpha_i` on the main diagonal and $`\beta_{i+1}` below it. Applying $`B^\top B` to $`v_i` shows that it is a combination of $`v_{i-1},v_i,v_{i+1}` with coefficient $`\beta_{i+1}\alpha_{i+1}` on the last. This proves by induction that $`V_j` spans the Krylov space up to termination. At a zero coupling the generated space is invariant under $`C` and contains $`g_0`, hence contains $`C^{-1}g_0` by invertibility on that finite-dimensional subspace.

For a trial update $`V_j f` the full residual has norm

$$`\|r_0-BV_j f\|_2=\|\beta_1 e_1-D_jf\|_2 .`

At termination a vanishing final row can be omitted. Successive plane rotations eliminate the subdiagonal, updating a small triangular least-squares problem. The original algorithm \[B-PS\] gives recurrences that also update the solution without storing the entire basis. There is no need to form $`A^\top A`. The occurrence of $`B^\top B` in the proof describes the subspace generated, not a prescription to assemble it.

## A test that can be computed from the original data

The current fitted error is unknown, but $`g_j=B^\top(b-By_j)` can be recomputed. Since $`g_j=-Ch_j`, eigenvalue comparison gives

$$`\frac{\|g_j\|_2^2}{d} \le\|Bh_j\|_2^2 \le\frac{\|g_j\|_2^2}{a}.`

The proof compares each $`\lambda^2` with $`a\lambda` and $`d\lambda`. Thus for a relative objective tolerance one can stop when

$$`\frac{\|g_j\|_2^2}{a} \le\frac{\epsilon}{1+\epsilon}\|b-By_j\|_2^2 .`

Subtracting the fitted error from the squared residual then leaves at least $`1/(1+\epsilon)` of the current value at optimum. For a consistent problem, a relative bound against zero requires exact solution. A suitable alternative is an absolute tolerance for the fitted error. The certificate is conditional on the lower spectral bound $`a`.

In floating point, a small diagonal element of $`R` may indicate an unresolved direction in $`SA`. One should inspect rank with a suitable factorization and scaling before attempting the solves. If $`SA` is numerically deficient, increasing the sketch size may help when the failure is in the sketch. It cannot restore information already lost in representing the original matrix. Monitor the original residual and its transformed normal residual using explicit products periodically, since short recurrences can drift from those quantities. The exact-arithmetic estimates above do not by themselves constitute a backward stability proof.

*Figure 10. A change of coordinates.*

A linear map sends a circle to an ellipse with semiaxes in the ratio five to one. A right transformation changes the parameterization so that the image of the unit circle has equal semiaxes. Both maps have the same range.

## Exercises

*Exercise 10.1.* Determine the largest range of $`\eta` for which the unrelaxed step $`\alpha=1` is guaranteed to contract strictly by the interval bound.

*Hint.* Inspect both endpoints of $`[a,d]`.

*Exercise 10.2.* If $`SA\Pi=QR` for a permutation $`\Pi` from column pivoting, give the correct right preconditioner and the two matrix applications needed in LSQR.

*Hint.* Arrange that the new matrix becomes $`Q` after sketching.

*Exercise 10.3.* Suppose a computed triangular factor $`\widetilde R` obeys $`Q\widetilde R=SA+E` with $`Q^\top Q=I` and $`\|Ex\|_2\le\tau\|Ax\|_2` for all $`x`. Bound the singular values of $`A\widetilde R^{-1}` under a suitable smallness condition on $`\tau`.

*Hint.* Apply both triangle inequalities before changing coordinates.

*Exercise 10.4.* For an arbitrary series of right-hand sides $`b_1,\dots,b_h` chosen after seeing $`S`, do the convergence bounds require multiplying the failure probability by $`h`?

*Hint.* Identify exactly which vectors the hypothesis embeds.

## Solutions

*Solution 10.1.* The factor at the lower endpoint is $`\eta/(1+\eta)` and that at the upper endpoint is $`\eta/(1-\eta)`. The latter is larger and is less than one exactly when $`\eta<1/2`. At equality a component in the upper endpoint direction can alternate sign indefinitely with unchanged magnitude.

*Solution 10.2.* Use $`B=A\Pi R^{-1}` and recover $`x=\Pi R^{-1}y`. For $`Bv` perform a triangular solve, apply $`\Pi`, then multiply by $`A`. For $`B^\top u` apply $`A^\top`, permute by $`\Pi^\top`, and solve with $`R^\top`. The identity $`SB=Q` proves the same interval bound. Dropping the permutation changes both the spectral argument and the reconstruction of $`x`.

*Solution 10.3.* With $`l=\sqrt{1-\eta}-\tau` and $`h=\sqrt{1+\eta}+\tau`, the assumptions imply $`l\|Ax\|_2\le\|\widetilde R x\|_2\le h\|Ax\|_2`. If $`l>0` the triangular factor is injective and hence invertible. Substitution of $`\widetilde R^{-1}y` shows that the singular values lie in $`[1/h,1/l]`. A normwise perturbation bound on $`E` gives the assumed relative estimate with $`\tau=\|E\|_2/\sigma_{\min}(A)`, which can be large for ill-conditioned data.

*Solution 10.4.* All right-hand sides use the same matrix $`B` and the spectral event only concerns $`\operatorname{range}A`. It gives the bounds simultaneously for every initial error and every $`b`, so there is no extra failure factor. In contrast the calculation of a sketched fit in Chapter 8 used the particular residual vector. Adaptive responses can invalidate that one-response guarantee.

# 11. Ridge leverage and effective dimension

Take a diagonal matrix with one hundred singular values equal to one and a million more equal to $`10^{-5}`. Ordinary rank counts $`1\,000\,100` directions. At penalty $`\lambda=10^{-3}` the ridge fit will respond strongly to only about one hundred. Is it possible to pay for those directions in a row sketch without first deciding a hard numerical rank?

Use $`\lambda>0` and fix $`A\in\mathbb R^{m\times n}` of any rank $`r`, possibly less than $`n`. We minimize

$$`f_\lambda(x)=\|Ax-b\|_2^2+\lambda\|x\|_2^2 .`

The first term is a sum. If data loss is instead divided by $`m` while the penalty is unchanged, multiply the penalty parameter by $`m` to use this chapter's formulas. This normalization affects both the estimator and the number of rows to sample. We will keep the penalty exact even when the observations are compressed.

## The geometry of the penalty

Put $`H=A^\top A+\lambda I_n` and $`\|v\|_H^2=v^\top H v`. For nonzero $`v` the penalty contributes $`\lambda\|v\|_2^2>0`, so $`H` is positive definite even for a wide matrix. The unique minimizer and excess identity are

$$`\begin{aligned} x_\lambda&=H^{-1}A^\top b,\\ f_\lambda(x)-f_\lambda(x_\lambda) &=\|x-x_\lambda\|_H^2 . \end{aligned}`

Expand both squares. The linear term in $`x-x_\lambda` vanishes by the equation for $`x_\lambda`. This metric controls the fitted displacement and also the coefficient error, since it is the sum of their squared contributions. The residual $`e_\lambda=b-Ax_\lambda` satisfies $`A^\top e_\lambda=\lambda x_\lambda`. The orthogonality of Chapter 8 would be false for these two blocks alone. It is restored by treating $`\sqrt\lambda I_n` as extra rows of the design with zero responses.

A one-row calculation shows why both terms belong in the metric. Take $`A=(1,1)`, $`b=3` and $`\lambda=1`. Both coordinates of $`x_\lambda` equal one, its fitted value is two, and the objective is three. The displacement $`(t,-t)^\top` leaves the fit unchanged and adds $`2t^2` to the objective. The equally long displacement $`(t,t)^\top` changes the fit by $`2t` and adds $`6t^2` to the objective. Even the displacement $`(1/2,1/2)^\top` that interpolates the observation makes the objective worse. It removes one unit of residual cost while increasing the penalty by $`5/2`.

For $`A=U\Sigma V^\top` in compact singular coordinates, the fitted values are $`P_\lambda b` with

$$`\begin{aligned} P_\lambda&=AH^{-1}A^\top\\ &=U\operatorname{diag}(w_j)U^\top,\qquad w_j=\frac{\sigma_j^2}{\sigma_j^2+\lambda}. \end{aligned}`

The formula follows by acting with $`H` on each right singular vector and on the null space. The numbers $`w_j` lie strictly between zero and one on nonzero singular directions. Thus $`P_\lambda` is a positive contraction but, for nonzero $`A`, not a projector. A large singular value is retained nearly unchanged. A small one is damped quadratically at scale $`\sqrt\lambda`.

*Definition 11.1.* For $`a_i=A^\top e_i^{\mathrm{coord}}` the column form of row $`i`, define

$$`\ell_i^\lambda=a_i^\top H^{-1}a_i,\qquad d_\lambda=\sum_i\ell_i^\lambda =\operatorname{tr}P_\lambda=\sum_jw_j .`

Here $`e_i^{\mathrm{coord}}` denotes a coordinate vector. The first numbers are ridge leverage scores and their sum is the effective dimension. These agree with the diagonal of $`K(K+\lambda I_m)^{-1}` for $`K=AA^\top` by the same singular value decomposition. For the development in kernel ridge regression, with its own scaling of the loss, see \[B-E, §3.3\].

The individual scores satisfy

$$`\ell_i^\lambda=\max_{v\ne0} \frac{|a_i^\top v|^2}{\|Av\|_2^2+\lambda\|v\|_2^2}.`

Substituting $`y=H^{1/2}v` gives the squared norm of the functional $`y\mapsto a_i^\top H^{-1/2}y`. Hence $`\ell_i^\lambda\le\ell_i` for ordinary leverage, with the zero row understood separately. As $`\lambda` decreases to zero the singular value formula gives $`\ell_i^\lambda\to\ell_i` and $`d_\lambda\to r`. Unlike ordinary leverage, ridge leverage changes under a general column rescaling because the Euclidean penalty selects a metric in coefficient space.

## Soft rank versus a hard cutoff

For $`0\le k\le r` separate the first $`k` terms of the effective dimension. Each is at most one, and the remaining terms are at most $`\sigma_j^2/\lambda`. Thus

$$`d_\lambda\le k+\frac{\|A-A_k\|_F^2}{\lambda},`

where $`A_k` is the rank $`k` truncated singular value decomposition. Taking $`k` to count $`\sigma_j^2\ge\lambda` gives a two-sided estimate. The first $`k` weights are at least $`1/2`, and the remaining ones are at least $`\sigma_j^2/(2\lambda)`. Therefore the preceding upper bound is within a factor two of the truth for this $`k`.

In the opening example the large directions contribute $`100/1.001` and the small directions contribute

$$`10^6\frac{10^{-10}}{10^{-10}+10^{-3}},`

about $`0.1`. The sum is near one hundred. If the number of tiny directions grew by another factor of a thousand, their combined contribution would be about as large as that of the leading block. Counting only singular values above threshold can therefore underestimate the work even when each discarded singular value seems negligible.

## An identity in expectation without sampling the penalty

Assume $`A\ne0`, so $`d_\lambda>0`. Choose row probabilities $`p_i\ge\beta\ell_i^\lambda/d_\lambda` for $`0<\beta\le1` and form $`S` by the independent rescaled sampling rule of Chapter 7. Write

$$`\widehat H=A^\top S^\top S A+\lambda I_n,\qquad L=d_\lambda/\beta .`

A direction in the null space of $`A` has zero leverage contribution but retains the full penalty. We will exploit that deterministic contribution inside the concentration proof.

*Theorem 11.2.* For $`0<\eta,\delta<1` it suffices to take

$$`s\ge 3(1+L)\eta^{-2}\log(2n/\delta)`

to obtain

$$`(1-\eta)H\preceq\widehat H\preceq(1+\eta)H`

with probability at least $`1-\delta`.

*Proof.* Set $`v_i=H^{-1/2}a_i` and $`D=\lambda H^{-1}`. The vectors have squared norms $`\ell_i^\lambda`. We have $`0\preceq D\preceq I_n` and

$$`\sum_i v_i v_i^\top=I_n-D.`

For each draw $`i_j` construct a matrix

$$`X_j=v_{i_j}v_{i_j}^\top/p_{i_j}+D.`

This is a proof device. The deterministic matrix $`D` is never sampled or assembled in the row sketch. The matrices are independent, positive semidefinite, and have expectation $`I_n`. A zero probability implies a zero $`v_i`. Their largest eigenvalue is at most $`L+1` by the sampling lower bound. The average is exactly $`H^{-1/2}\widehat H H^{-1/2}`. Apply Theorem 7.3 in dimension $`n` and conjugate back by $`H^{1/2}`.

Only a logarithm contains the parameter dimension in this elementary bound. Restricting the argument to the row space of $`A` replaces $`n` by $`r`, since on the orthogonal complement the normalized average is deterministically the identity and the two subspaces are invariant. The theorem is not a statement that the unregularized sketched matrix has full rank. In fact $`s` can be much smaller than $`n` when the penalty is strong.

The deterministic penalty is also a safeguard against an implementation error. If we divided the sampled sum of squares by an extra factor of $`s` after already using $`1/\sqrt{s p_i}` in each row, we would have increased the effective penalty by a factor $`s`. Changing the sketch size would then change the very problem being approximated.

## Certifying a fitted answer

Theorem 11.2 controls the quadratic part of the objective. To solve a sampled regression define

$$`\widehat x_\lambda=\widehat H^{-1}A^\top S^\top S b.`

Subtract the original normal equation from the sampled one in the form

$$`\widehat H(\widehat x_\lambda-x_\lambda) =A^\top(S^\top S-I_m)e_\lambda .`

This identity uses $`A^\top e_\lambda=\lambda x_\lambda`. Subtracting only the term involving $`A^\top b` and forgetting that the Hessian has changed would lose the residual.

*Proposition 11.3.* For $`0<\epsilon,\delta<1`, if

$$`s\ge\max\left\{ 12(1+L)\log\frac{4n}{\delta}, \frac{8L}{\delta\epsilon}\right\},`

then with probability at least $`1-\delta`,

$$`f_\lambda(\widehat x_\lambda) \le(1+\epsilon)f_\lambda(x_\lambda).`

*Proof.* Let $`c=H^{-1/2}A^\top(S^\top S-I_m)e_\lambda`. It is the centered average of independent vectors with values $`v_i(e_\lambda)_i/p_i`. The mean of an uncentered draw need not vanish, but subtracting it can only decrease the second moment. Thus

$$`\mathbb E\|c\|_2^2\le \frac1s\sum_{p_i>0}\frac{\ell_i^\lambda(e_\lambda)_i^2}{p_i} \le\frac Ls\|e_\lambda\|_2^2.`

With probability at least $`1-\delta/2`, the normalized Hessian has smallest eigenvalue at least $`1/2` by Theorem 11.2. With the same probability bound $`\|c\|_2^2\le\epsilon\|e_\lambda\|_2^2/4` by Markov's inequality, with zero residual automatic. On their intersection the normalized normal equation implies

$$`\|\widehat x_\lambda-x_\lambda\|_H^2 \le4\|c\|_2^2 \le\epsilon f_\lambda(x_\lambda).`

Use the excess identity and the union bound.

An alternate estimator uses the exact vector $`A^\top b` and only compresses the Hessian. Put $`x'=\widehat H^{-1}A^\top b`. Writing $`G=H^{-1/2}\widehat H H^{-1/2}`, we obtain

$$`H^{1/2}(x'-x_\lambda) =(G^{-1}-I_n)H^{1/2}x_\lambda .`

On the event of Theorem 11.2 this gives

$$`\|x'-x_\lambda\|_H \le\frac{\eta}{1-\eta}\|x_\lambda\|_H .`

Here the error scales with the fitted coefficient in the regularized metric. In the sampled-response construction the bound scaled with the residual. The right estimator can therefore depend on the data's signal strength and the target loss. When $`A^\top b` is available as a streaming statistic, retaining it costs only $`n` further numbers for one response, though its computation still requires a pass through the corresponding entries.

## The statistical meaning of the trace

Under the fixed-design noise model $`b=f+\xi` with centered noise of covariance $`\sigma^2I_m`, the expected squared error of the exact ridge fit relative to $`f` is

$$`\mathbb E\|P_\lambda b-f\|_2^2 =\|(I_m-P_\lambda)f\|_2^2+\sigma^2\sum_j w_j^2 .`

Indeed the deterministic bias is orthogonal in expectation to the centered random term, whose squared norm has expectation $`\sigma^2\operatorname{tr}(P_\lambda^2)`. Meanwhile the sum of covariances between each fitted value and its own response is

$$`\sum_i\operatorname{Cov}((P_\lambda b)_i,b_i) =\sigma^2 d_\lambda .`

This follows by taking the trace of $`P_\lambda\mathbb E[\xi\xi^\top]`. The effective dimension is therefore a measure of responsiveness to observations. It is usually larger than the variance factor $`\sum w_j^2`, since $`w_j^2<w_j` on every nonzero direction. Confusing the two would identify the wrong risk even before introducing a sketch.

A small $`d_\lambda` can be bought by increasing $`\lambda` indefinitely. In that limit $`P_\lambda b\to0` and the bias approaches $`\|f\|_2` in norm. A computationally cheap setting of the penalty need not be statistically sensible. The sketch analysis answers how to approximate a specified ridge problem.

## From scores to a practical solve

Direct computation of all scores by factoring $`H` and solving against each $`a_i` can cost $`O(n^3+mn^2)` after forming the Gram matrix, which is itself $`O(mn^2)` for dense input. It also risks losing accuracy in weak directions when $`\lambda` is small. Any cheaper reliable upper estimates can be substituted in the sampling theorem at cost determined by their sum, as in Chapter 7. The exact-score theorem isolates a sampling guarantee and does not promise a fast score oracle.

For $`s<n` and $`\lambda>0`, the sampled problem has a useful smaller solution formula. Put $`C=SA` and $`y=Sb`. Then

$$`\widehat x_\lambda =C^\top(CC^\top+\lambda I_s)^{-1}y .`

Multiplying by $`C^\top C+\lambda I_n` proves the formula since the two regularized matrices are invertible. Dense arithmetic costs $`O(ns^2+s^3)` after sampling and stores $`O(ns+s^2)` numbers. A factorization of the augmented least-squares system is an alternative when forming a Gram matrix is numerically questionable. In either formulation the inverse notation denotes a solve.

*Figure 11. An effective dimension changes continuously.*

For singular values $`8,4,2,1` the sum of $`\sigma_i^2/(\sigma_i^2+\lambda)` decreases continuously as the penalty grows. At $`\lambda=8` there are exactly two effective directions, even though all four contribute.

## Exercises

*Exercise 11.1.* Prove that $`-\lambda\,d_\lambda'` equals $`\sum_j w_j(1-w_j)`. Which singular directions respond most to a small proportional change in the penalty?

*Hint.* Differentiate one spectral weight, then maximize a quadratic on $`[0,1]`.

*Exercise 11.2.* On the event of Theorem 11.2 at $`\lambda_0>0`, show that the same sampled rows and weights satisfy the Hessian comparison at every $`\lambda\ge\lambda_0`. Does Proposition 11.3 follow simultaneously by this argument?

*Hint.* Add a positive multiple of the identity on both sides.

*Exercise 11.3.* Let $`A` have a single nonzero column vector $`a`. Compute its ridge row probabilities under exact ridge leverage sampling and explain their dependence on $`\lambda`.

*Hint.* Separate the total effective dimension from the normalized weights.

*Exercise 11.4.* Assume $`\ell_i^\lambda<1`. After removing row $`i`, find the updated inverse of $`H-a_i a_i^\top` and compute the new residual at the omitted row in terms of the original residual.

*Hint.* Multiply the proposed rank-one inverse correction by the changed matrix.

## Solutions

*Solution 11.1.* Differentiation gives $`-\lambda w_j'=\lambda\sigma_j^2/(\sigma_j^2+\lambda)^2=w_j(1-w_j)`. The maximum is $`1/4` at $`w_j=1/2`, exactly $`\sigma_j^2=\lambda`. Directions far above or below the scale are less sensitive in absolute change of the weight.

*Solution 11.2.* With $`t=\lambda-\lambda_0\ge0`, both Hessians increase by $`tI_n`. The lower comparison improves by $`\eta tI_n` and the upper by the same margin. This proves simultaneity without any additional probability loss. The residual in the correlation estimate varies with $`\lambda`, so the pointwise bound used in Proposition 11.3 cannot be made simultaneous by this addition argument alone.

*Solution 11.3.* The scores are $`a_i^2/(\|a\|_2^2+\lambda)`, with sum $`\|a\|_2^2/(\|a\|_2^2+\lambda)`. The probabilities are therefore $`a_i^2/\|a\|_2^2` for every finite positive $`\lambda`. In a single direction the shrinkage is common to all rows and cancels under normalization.

*Solution 11.4.* Put $`u=H^{-1}a_i` and $`\ell=a_i^\top u`. Direct multiplication gives

$$`(H-a_i a_i^\top)^{-1} =H^{-1}+\frac{uu^\top}{1-\ell}.`

The reduced normal equation has right-hand side $`A^\top b-a_i b_i`. Substitution yields the new coefficient $`x_\lambda-u(e_\lambda)_i/(1-\ell)`. Its residual at row $`i` is $`(e_\lambda)_i/(1-\ell)`. In fact positive regularization ensures $`\ell<1` because every eigenvalue of $`P_\lambda` is below one. Large ridge leverage can still amplify a small training residual when that row is withheld.

# 12. Randomness inside the iteration

A sketch can be fixed once and used to construct a good coordinate system. Alternatively, randomness can decide the move at every step. The difference matters when a move depends on previous observations. It also matters when the equations are inconsistent, because projecting onto each observed equation may keep disturbing the best compromise.

This chapter starts with one row per update, then treats a simultaneous block of observations and a randomized replacement for the Hessian. The first method moves to a sampled equation. The last uses the full gradient and samples a metric in which to follow it. They have different fixed points in the presence of residual error.

## A projection chooses its own probability

Assume for now that $`Ax=b` is consistent and $`A` has full column rank $`n\ge1`. Write $`a_i^\top` for row $`i`, $`x_*` for the unique solution and $`F=\|A\|_F^2=\sum_i\|a_i\|_2^2`. For a nonzero row the nearest point to $`x` satisfying equation $`i` is

$$`x^+=x+\frac{b_i-a_i^\top x}{\|a_i\|_2^2}a_i .`

The correction is normal to the target hyperplane and its inner product with $`a_i` is exactly the discrepancy. Any other feasible correction differs from this one by a perpendicular vector, proving minimality by Pythagoras.

Set $`h=x-x_*`. The new error is the projection of $`h` onto the orthogonal complement of $`a_i`. Therefore

$$`\|h^+\|_2^2 =\|h\|_2^2-\frac{(a_i^\top h)^2}{\|a_i\|_2^2}.`

The denominator suggests drawing rows with probabilities $`p_i=\|a_i\|_2^2/F`. Zero rows are skipped. These probabilities exactly cancel the denominators in expectation.

*Theorem 12.1 (randomized Kaczmarz).* From a fixed $`x_0`, make successive projections with conditionally fresh draws of that law. For $`j\ge0`,

$$`\mathbb E\|x_j-x_*\|_2^2 \le\left(1-\frac{\sigma_n^2}{F}\right)^j \|x_0-x_*\|_2^2,`

where $`\sigma_n` is the smallest singular value. This is the convergence estimate of Strohmer and Vershynin \[B-SV, Theorem 2\].

*Proof.* Given the full history through step $`j`, the current $`h_j` is fixed. The conditional mean of the subtracted quantity equals

$$`\frac1F\sum_i(a_i^\top h_j)^2 =\frac{\|A h_j\|_2^2}{F} \ge\frac{\sigma_n^2}{F}\|h_j\|_2^2 .`

Use this bound in the error identity, take expectations over the history and iterate. No independence of the iterates was used. What mattered was the sampling law conditional on the iterate.

The ratio $`F/\sigma_n^2` lies between $`n` and $`n\kappa_2(A)^2`. Thus even perfectly conditioned data need not contract by a constant factor per row. For $`A=I_n` each step sets a uniformly chosen coordinate exactly. A given coordinate still has its initial error with probability $`(1-1/n)^j` and otherwise has zero error. The theorem is an equality in this example.

For confidence $`1-\delta` and a norm reduction factor $`0<\tau<1`, it suffices that

$$`j\ge \frac F{\sigma_n^2}\log\frac1{\delta\tau^2}.`

Use $`1-u\le e^{-u}` in the second moment and Markov's inequality at the squared threshold. For $`x_0=x_*` the result is already true. These are counts of row updates. Building probabilities requires a pass over the nonzeros, with $`O(m)` storage for an explicit cumulative distribution. A sampled update then costs $`O(\log m+\operatorname{nnz}(a_i))` with binary search and direct sparse row access. A storage system that must scan every row to serve an index request can defeat this account of operations.

## What row rescaling changes

Multiplying an equation and its right-hand side by the same nonzero scalar leaves the hyperplane unchanged, and the scalar cancels in the projection formula. Yet the randomized order changes through the row probabilities. The convergence rate belongs to the sampling rule as well as to the system of equations.

For arbitrary fixed probabilities on nonzero rows define the symmetric matrix

$$`M_p=\sum_i p_i\frac{a_i a_i^\top}{\|a_i\|_2^2}.`

The conditional expected decrease is exactly $`h^\top M_p h`. Its worst unit-error decrease is $`\lambda_{\min}(M_p)`. If the positive-probability rows fail to span coefficient space, the minimum is zero and some errors never move. Otherwise it is positive and the preceding proof gives a factor $`1-\lambda_{\min}(M_p)`. Each projector has trace one, so the best possible minimum is at most $`1/n`. Equality requires $`M_p=I_n/n`.

Consider an input with $`N` identical copies of $`e_1^\top` and one copy of $`e_2^\top`, all with consistent right-hand sides in dimension two. Squared row norms give the lone second direction probability $`1/(N+1)`. Allocating half the probability to it and sharing the rest among the copies makes $`M_p=I_2/2`. This substantially improves the rate without changing any allowed projection. The optimal allocation here is also the leverage distribution. For general rows the choice of probabilities maximizing this minimum is itself a matrix optimization problem.

For a consistent system of rank $`0<r<n`, every projection correction belongs to the row space. The component of $`x_j` in $`\ker A` thus stays equal to its initial component. Choose as target the unique solution with that component, namely $`A^\dagger b+P_{\ker A}x_0`. All errors now lie in the row space, where the singular value bound uses the smallest positive singular value $`\sigma_r`. The proof of Theorem 12.1 applies unchanged there. Starting at zero selects the minimum-norm solution. In the remaining case $`A=0`, consistency forces $`b=0` and every initial point solves the system without sampling.

## Inconsistent equations and a persistent error

Return to full column rank and allow inconsistent data. Put $`x_*=A^\dagger b`, $`e=b-Ax_*`. At a selected row write $`P_i=a_i a_i^\top/\|a_i\|_2^2`. Then

$$`h^+=(I-P_i)h+\frac{e_i}{\|a_i\|_2^2}a_i .`

Here $`e_i` denotes the scalar residual at row $`i`. The two terms are perpendicular. Squaring, taking the norm-squared row distribution and summing gives

$$`\begin{aligned} \mathbb E[\|h^+\|_2^2\mid h] &=\|h\|_2^2-\frac{\|Ah\|_2^2}{F}\\ &\quad+\frac1F\sum_{i:a_i\ne0}e_i^2 . \end{aligned}`

The last sum skips zero rows since no projection onto them is defined. In particular, writing $`\gamma=\sigma_n^2/F` and bounding that sum by $`\rho^2=\|e\|_2^2` yields

$$`\begin{aligned} \mathbb E\|h_j\|_2^2 &\le(1-\gamma)^j\|h_0\|_2^2\\ &\quad+\frac{\rho^2}{\sigma_n^2}\big(1-(1-\gamma)^j\big). \end{aligned}`

This follows by summing the scalar geometric recurrence. The bound describes a possible persistent scale, and in some systems it is exact.

Take the single-column matrix with two entries both one and responses $`1,-1`. The least-squares solution is zero. After any positive number of updates the current coefficient is either $`1` or $`-1` with equal probabilities, since the latest row overwrites the previous answer. Its expected value is zero and its expected squared error is one. More generally, under the prescribed probabilities,

$$`\mathbb E[h^+\mid h]=(I-A^\top A/F)h`

because $`A^\top e=0`. The mean can converge while the squared error stays positive. An algorithm returning a single final iterate and one averaging a sequence of iterates make different statistical decisions.

## A block as a projector

For a subset of rows $`J` let $`A_J,b_J` denote the restriction. In the consistent case the block correction is

$$`x^+=x+A_J^\dagger(b_J-A_Jx).`

This correction is the minimum-norm solution of the consistent subsystem for the displacement, and $`h^+=(I-A_J^\dagger A_J)h`. The projector $`A_J^\dagger A_J` is onto the span of those rows even if some are redundant. For a fixed distribution of blocks the same one-step proof therefore gives a rate using $`\lambda_{\min}(\mathbb E A_J^\dagger A_J)`.

*Proposition 12.2.* Suppose the nonzero rows of a full-column-rank consistent system are partitioned into $`p` blocks with $`\|A_J\|_2^2\le D` for every block. Choose one block uniformly at each step. Then the conditional squared error contracts by a factor at most $`1-\sigma_n^2/(pD)`.

*Proof.* In a compact singular basis, $`A_J^\dagger A_J` is the identity on right singular directions and zero on the orthogonal complement. The matrix $`A_J^\top A_J/D` has the same directions with eigenvalues at most one. Hence the first dominates the second. Averaging the inequality over the partition gives

$$`\mathbb E A_J^\dagger A_J\succeq A^\top A/(pD).`

The result follows by evaluating the expected decrease on the error.

Nearly parallel normalized rows can make $`D` large and weaken this estimate even if the block retains full row rank. For two unit rows with inner product $`c` and $`|c|<1`, the row Gram matrix has eigenvalues $`1\pm|c|`. Thus $`\|A_J\|_2^2=1+|c|`, yet the exact projector has rank two throughout that range. Dense blocks of $`b_0` rows and $`n` columns with $`b_0\le n` can require $`O(nb_0^2)` arithmetic to factor from scratch. If the same partition is reused, storing suitable thin orthogonal factors can reduce subsequent applications to $`O(nb_0)` per block at a memory cost. The contraction per iteration is only one component of the comparison.

## A sampled Hessian with the full gradient

For general least squares use the loss $`\tfrac12\|Ax-b\|_2^2` and assume full column rank. Its Hessian is $`H=A^\top A` and its gradient at $`x_j` is $`H(x_j-x_*)`. The exact Newton step solves the problem in one move but requires a solve with $`H`. Replace the Hessian by $`H_j=A^\top S_j^\top S_j A`, leaving the gradient unchanged. In our sketch normalization the update is

$$`x_{j+1}=x_j-\alpha H_j^{-1}A^\top(Ax_j-b).`

The unconstrained unit-step version belongs to the iterative Hessian sketch framework of Pilanci and Wainwright \[B-PW, equation (24)\]. That work also analyzes constraints using the geometry of relevant directions. We will use full subspace bounds and derive a separate damped estimate.

*Theorem 12.3.* Suppose for each $`j` of the run,

$$`(1-\eta)H\preceq H_j\preceq(1+\eta)H`

with $`0\le\eta<1`. With $`\alpha=1-\eta^2` the fitted error contracts by a factor at most $`\eta` each step. With $`\alpha=1` the bound on the factor is $`\eta/(1-\eta)`.

*Proof.* Set $`w_j=H^{1/2}(x_j-x_*)` and $`G_j=H^{-1/2}H_jH^{-1/2}`. Since $`\|w_j\|_2=\|A(x_j-x_*)\|_2`, the desired norm is Euclidean in these coordinates. Substitution gives

$$`w_{j+1}=(I-\alpha G_j^{-1})w_j .`

The eigenvalues of $`G_j` lie in $`[1-\eta,1+\eta]`. At the two ends, $`1-\alpha/t` for $`\alpha=1-\eta^2` equals $`-\eta,\eta`. Monotonicity gives the bound throughout. With unit step the larger absolute endpoint is $`\eta/(1-\eta)`. The argument applies to the current error regardless of previous sketches, so the symmetric factors need not commute.

If $`S_j=S` throughout, one embedding event suffices. Factoring $`SA=QR` and making the coordinate change of Chapter 10 gives exactly the stationary iteration there, since $`H_j^{-1}=R^{-1}R^{-\top}`. For fresh sketches over $`T` iterations, conditional failure at most $`\delta/T` per step suffices by the union bound. On the resulting event the fitted error is at most $`\eta^T` times its initial value for the damped iteration. Redrawing may help in problems where errors and feasible directions evolve, but the uniform full-space proof already covers reuse. Each redraw requires forming and factoring a new sampled matrix. Each step also needs the original gradient, at cost $`O(\operatorname{nnz}(A)+m+n)` for a sparse design with dense vectors. This method has no single-pass guarantee.

An inexact direction can be accommodated explicitly. If the computed correction $`d_j` has residual $`r_j=H_jd_j-A^\top(Ax_j-b)` and the update subtracts $`\alpha d_j`, then

$$`\|w_{j+1}\|_2\le\eta\|w_j\|_2 +\frac{\alpha}{1-\eta}\|H^{-1/2}r_j\|_2`

for the damped choice. Indeed the new forcing term is $`-\alpha G_j^{-1}H^{-1/2}r_j`, whose norm is bounded by the second term. A fixed absolute allowance on the linear solve can leave a limiting error. A tolerance decreasing proportionally to the current fitted error preserves geometric contraction if its coefficient is sufficiently small. This distinction has the same mathematical source as the residual term in row projection, even though the sources of perturbation differ.

## Exercises

*Exercise 12.1.* For a consistent system replace each row projection correction by $`\omega` times itself. Find the range of $`\omega` guaranteeing a strict expected squared-error reduction for every nonzero error in a full-rank system.

*Hint.* Split the error into its row component and its orthogonal component.

*Exercise 12.2.* For $`A=I_n`, determine the exact expected squared error after one pass through a uniformly random permutation of the rows. Compare with $`n` independent draws.

*Hint.* A coordinate once fixed stays fixed.

*Exercise 12.3.* In the inconsistent two-row example, return the average of the first $`j` post-update iterates. Compute its exact mean squared error. Why is the same argument unavailable for general matrices?

*Hint.* Determine whether the next coefficient depends on the previous one.

*Exercise 12.4.* In dimension one produce a repeated sketch satisfying the Hessian bound with $`\eta=3/4` for which the unit-step iteration diverges. Compute the damped factor on the same example.

*Hint.* Take the lower endpoint of the permitted interval.

*Exercise 12.5.* Show that replacing the full gradient by the gradient of the same fixed sketched loss as the Hessian can eliminate all improvement after the first undamped update.

*Hint.* Expand the update algebraically for full-rank $`SA`.

## Solutions

*Solution 12.1.* The new error is $`(I-P_i)h+(1-\omega)P_i h`. The decrease in squared length is $`\omega(2-\omega)\|P_i h\|_2^2`. The average projection term is positive for every nonzero error by the full-rank hypothesis and the row law. Thus precisely $`0<\omega<2` gives strict decrease. The one-step factor in this proof is best at $`\omega=1`.

*Solution 12.2.* The permutation reaches every coordinate once, giving zero error after one pass. With replacement, each initial coordinate survives all $`n` steps with probability $`(1-1/n)^n`, so the expectation is this fraction of the initial squared norm. Conditioning on previous draws in a permutation changes the distribution of the next row. The independent-draw theorem does not predict the permutation result.

*Solution 12.3.* Each coefficient equals the latest independent random sign and has mean zero and variance one. The average has variance $`1/j` and zero bias, giving mean squared error $`1/j`. For a general system the projection retains the entire component orthogonal to the selected row. Successive errors may be correlated and a variance computation must include those cross terms.

*Solution 12.4.* Set $`A=[1]`, $`b=0`, $`S=[1/2]`. Then $`H_j=1/4` and $`H=1`. The unit-step multiplier is $`1-4=-3`, so any nonzero initial value diverges in magnitude. The damped step uses $`\alpha=7/16`, giving multiplier $`1-7/4=-3/4`. This attains the bound of Theorem 12.3.

*Solution 12.5.* For $`H_S=A^\top S^\top S A` the iterate becomes

$$`x-H_S^{-1}A^\top S^\top S(Ax-b) =H_S^{-1}A^\top S^\top S b.`

The right side is independent of $`x` and equals the sketch-and-solve estimator. All further applications return the same vector. The exact gradient in Theorem 12.3 is what keeps the full least-squares solution fixed even when the data are inconsistent.

# 13. A range before a factorization

Suppose an instrument returns the product of a matrix with any block of vectors we supply. A block of twenty vectors is affordable. Reading the matrix one column at a time would take a year. Which twenty columns of the input identity should we send? A matrix with one large, isolated nonzero column defeats any fixed choice. A dense random block can see every input coordinate. Its usefulness depends on whether the contributions from the important directions can be separated from the rest.

## Two products and a small singular value decomposition

Let $`A` be a real $`m\times n` matrix, $`d=\min(m,n)`, and $`1\le k<d` the target rank. Write $`\sigma_1\ge\cdots\ge\sigma_d\ge0` for the singular values. Let $`[A]_k` be any truncated singular value decomposition keeping $`k` leading terms, including zeros if needed. Define the tail energy by

$$`\tau_k^2=\sum_{j>k}\sigma_j^2.`

By the best approximation theorem the optimal rank-at-most-$`k` errors are $`\sigma_{k+1}` in spectral norm and $`\tau_k` in Frobenius norm. At a tie the error is specified even if the minimizing matrix is ambiguous.

Choose an integer $`\ell=k+p\le d`, where $`p\ge0` is the oversampling parameter. Form the sample

$$`Y=A\Omega,\qquad \Omega\in\mathbb R^{n\times\ell}.`

The columns of $`\Omega` are test vectors. Let $`Q` be an orthonormal basis matrix for the range of $`Y`, and write $`r` for its number of columns. Allow $`r<\ell`. The projector $`P=QQ^\top` is independent of the chosen basis. The range approximation is $`PA`, whose rank may exceed $`k`.

The second product forms $`B=Q^\top A`, an $`r\times n` matrix. Compute its thin SVD and return

$$`\widehat A_k=Q[B]_k .`

In an implementation return the left singular vectors multiplied by $`Q`, the retained singular values and the right singular vectors. The dense product of the factors would consume the storage we wanted to save. If $`r\le k` keep all of $`B`. The first product chooses a search space and the second measures the input in that space. This separation underlies the algorithms of \[C-HMT, §§4–5\].

For a dense input the products cost about $`2mn(\ell+r)` floating point operations using ordinary matrix multiplication with a multiply and add counted separately. Thin QR costs order $`m\ell^2` and factoring $`B` costs order $`nr^2`. Forming the retained left vectors adds order $`mrk`. The main auxiliary storage is order $`(m+n)\ell`, in addition to the data. With sparse matrices the products can exploit the nonzeros while the basis is generally dense. With an operator interface the second product requires access to $`A^\top`. An interface that supplies only forward products does not automatically support the algorithm.

## What truncating the small matrix optimizes

*Proposition 13.1.* Among matrices of rank at most $`k` with columns in the range of $`Q`, $`\widehat A_k` minimizes the Frobenius error. For any $`r\times n` coefficient matrix $`D`,

$$`\|A-QD\|_F^2 =\|(I-P)A\|_F^2+\|B-D\|_F^2 .`

*Proof.* Decompose $`A-QD` as $`(I-P)A+Q(B-D)`. The two summands have orthogonal column spaces, so the squared Euclidean norm splits for every column. Sum over columns and use $`Q^\top Q=I`. Multiplication by $`Q` preserves rank because $`Q^\top` is a left inverse. Thus the only term still to minimize is the error of a rank-at-most-$`k` approximation of $`B`, solved by its truncated SVD.

This calculation gives a diagnostic that involves quantities already available during the two passes. If $`\nu_i` are the singular values of $`B`, then

$$`\|A-\widehat A_k\|_F^2 =\|A\|_F^2-\sum_{i\le\min(k,r)}\nu_i^2.`

Accumulate $`\|A\|_F^2` when reading the input. Near exact recovery subtraction of nearly equal numbers can lose most of the relative accuracy in the residual. A small negative value in floating point is a warning about the subtraction. An independent residual test is preferable if resolving a tiny tail matters.

For the spectral norm we have an inequality. For each unit vector $`x`, the two vector residuals are orthogonal but their lengths depend on $`x`. Taking maxima separately gives

$$`\|A-\widehat A_k\|_2^2 \le\|(I-P)A\|_2^2+\sigma_{k+1}^2.`

Indeed the second maximum is the squared error of truncating $`B`, which is at most $`\sigma_{k+1}^2` by comparison with $`Q^\top[A]_k`. A single vector may fail to maximize both terms.

*Example 13.2.* Take $`Q=[e_1,e_2]` in $`\mathbb R^3`, $`k=1`, and

$$`A=\begin{pmatrix}3&0&0\\0&2&0\\0&4&1\end{pmatrix}.`

This is an attainable sample range. Take $`\Omega=A^{-1}Q`, so $`Y=Q`. Truncation of $`B` keeps the first column. The spectral error is at least $`\sqrt{20}`, the length of the discarded second column. Instead retain only the entry $`2` in the second row and second column. The nonzero residual rows now have lengths three and $`\sqrt{17}` and are orthogonal. The spectral error is $`\sqrt{17}`, optimal because projection of any admissible residual onto the third coordinate already has norm $`\sqrt{17}`. The squared Frobenius error of this alternative is $`26`, larger than the truncated solution's $`21`. Thus the coefficient matrix best for one objective can lose for the other.

## A candidate we will never compute

Take a thin SVD in blocks

$$`A=U_1\Sigma_1 V_1^\top+ U_2\Sigma_2 V_2^\top`

with $`k` columns in $`U_1,V_1` and $`d-k` in $`U_2,V_2`. Put $`\Omega_i=V_i^\top\Omega`. The first block $`\Omega_1` has size $`k\times\ell`. Suppose it has full row rank, so that $`\Omega_1\Omega_1^\dagger=I_k` for the Moore–Penrose inverse. Define

$$`D_*=\Sigma_2\Omega_2\Omega_1^\dagger .`

Its $`k` columns describe how much tail accompanies one unit of each leading test coordinate after solving the underdetermined system by minimum norm.

*Theorem 13.3 (deterministic range bound).* Under this row rank condition, for either $`a=2` or $`a=F`,

$$`\|(I-P)A\|_a^2 \le\|\Sigma_2\|_a^2+\|D_*\|_a^2 .`

For $`a=F` the same bound holds for $`\|A-\widehat A_k\|_F^2`.

*Proof.* Seek a linear combination of the columns of $`Y` that reproduces the leading singular block. A suitable matrix of coefficients is $`\Omega_1^\dagger V_1^\top`. The resulting candidate

$$`C=Y\Omega_1^\dagger V_1^\top =U_1\Sigma_1V_1^\top+U_2D_*V_1^\top`

has rank at most $`k` and lies in the chosen range. The error is $`U_2(\Sigma_2V_2^\top-D_*V_1^\top)`. Right orthogonality of $`V_1,V_2` gives

$$`\begin{aligned} (A-C)(A-C)^\top =U_2\bigl(\Sigma_2^2+D_*D_*^\top\bigr)U_2^\top . \end{aligned}`

Taking traces yields the sum of the two squared Frobenius norms. Taking the largest eigenvalue gives at most the sum of the two largest eigenvalues by the variational principle. Now $`(I-P)A=(I-P)(A-C)`, and left projection contracts both norms. For the truncated answer use the optimality from Proposition 13.1 with the admissible candidate $`C`.

The argument gives the range estimate of \[C-HMT, Theorem 9.1\] and a rank-constrained Frobenius conclusion from the same witness. The unknown $`V_1` enters only the proof. Trying to compute it in advance would defeat the point of the algorithm. Notice also that we never inverted $`\Sigma_1`. The estimate remains valid with ties or zero singular values.

## What the test block has to capture

If $`\operatorname{rank}A=k`, then $`\Sigma_2=0`. The theorem gives exact recovery whenever $`\Omega_1` has full row rank. Conversely if $`\Omega_1` loses rank then $`Y=U_1\Sigma_1\Omega_1` has rank below $`k`, making exact recovery from this range impossible. With a nonzero tail, mere invertibility offers no accuracy guarantee. We must control the magnitude of the coefficient matrix as well.

Take $`A=\operatorname{diag}(1,b)` with $`0<b<1`, $`k=\ell=1`, and $`\Omega=(a,1)^\top` with $`a>0`. Then $`Y=(a,b)^\top`. A unit normal to the sampled line is $`w=(-b,a)^\top/\sqrt{a^2+b^2}`. The residual has rank one and both norms equal

$$`\|w^\top A\|_2 =\frac{b\sqrt{1+a^2}}{\sqrt{a^2+b^2}} .`

As $`a` tends to zero the residual tends to one even if $`b` is tiny. The theorem gives $`b\sqrt{1+a^{-2}}`, an upper bound that can exceed $`\|A\|_2`. The bound pays for exact reproduction of the first row in the proof candidate. The actual projector can abandon that row when reproduction becomes too expensive.

Scaling the entire test matrix by a nonzero scalar leaves $`P` unchanged and cancels between $`\Omega_2` and $`\Omega_1^\dagger`. This explains why the Gaussian test vectors in the next chapter need no length normalization. Scaling the individual columns by different nonzero factors still preserves the range but can change the minimum-norm coefficient witness in an underdetermined solve.

## Adding columns without restarting

Let $`Q` be the basis obtained so far. A new block $`\Omega'` offers a way to enlarge the approximation without touching the earlier random vectors. Compute $`Y'=A\Omega'` and form an orthonormal basis $`Z` of $`(I-P)Y'`. The combined sample has basis $`[Q,Z]`. To check equality of ranges, note that $`Y'=PY'+(I-P)Y'` belongs to the enlarged basis space, while every column of the projected new block is the difference of a new sample and a linear combination of old samples. A second orthogonalization against $`Q` is useful when the new residual block is small in floating point.

Write $`P'=P+ZZ^\top`. Orthogonality gives the exact improvement identity

$$`\begin{aligned} \|(I-P)A\|_F^2 &=\|(I-P')A\|_F^2\\ &\quad+\|Z^\top A\|_F^2 . \end{aligned}`

The improvement is obtained from the new rows of the compressed matrix. This identity can be summed over an arbitrary number of updates. It implies that the accumulated captured energy cannot exceed $`\|A\|_F^2`. The rank-constrained error is also nonincreasing, since every old admissible rank-$`k` answer still fits in the new space. Its improvement is generally smaller than the displayed gain. Indeed adding the new rows increases the squared singular values of the compressed matrix individually by the variational principle applied to $`B^\top B`. The sum of the increases for the first $`k` is at most the increase in the full sum.

For example, start with $`A=\operatorname{diag}(8,5,4)` and $`Q=e_1`. If $`Z=e_2`, the squared range residual drops from $`41` to $`16`. The best rank one reconstruction has the same squared error $`41` in both spaces. A stopping criterion for a rank one model based solely on the new captured energy would reward an improvement that is discarded immediately. For $`k=2` the same step realizes the full gain of $`25`.

There is a practical restriction on adaptivity. The gain is known exactly only after applying $`A^\top` to $`Z`. A scheme that adds one column at a time can incur as many sequential reads as there are added columns. Updating with groups of columns trades a possible overshoot in the final width against fewer synchronizations. Each block can reuse every earlier compressed row if the old basis vectors remain fixed.

## Certifying a realized factorization

Let $`R` denote a fixed residual, possibly obtained by a randomized procedure. Draw $`h` fresh independent standard Gaussian vectors $`g_j` of the input dimension, independent of $`R`. For any $`\alpha>1`,

$$`\|R\|_2\le \alpha\sqrt{2/\pi}\max_{j\le h}\|Rg_j\|_2`

except on an event of probability at most $`\alpha^{-h}`. To prove this condition on $`R`. If it is nonzero choose a leading right singular vector $`v`. Then $`\|Rg_j\|_2\ge\|R\|_2|v^\top g_j|`. The probability that a standard normal has absolute value below $`t` is at most $`\sqrt{2/\pi}\,t` by integrating its maximum density. Choose $`t=\sqrt{\pi/2}/\alpha` and multiply the probabilities. The zero case is automatic.

This is a one-sided certificate. A high-dimensional flat residual can have $`\|Rg_j\|_2` much larger than $`\|R\|_2`. Moreover reusing the training block can make the answer identically zero, since $`(I-P)A\Omega=0` by construction. If the original matrix will disappear, store $`Ag_j` alongside the training sample and keep these test products independent of all choices until the final check. Sequentially revising a model after inspecting these same probes requires a separate argument about dependence.

*Figure 13. Choosing a range and then a rank.*

Project the columns into a trial space, then truncate the projection inside that space. Orthogonality makes the two squared errors add. The plot shows the same calculation for one column with a fixed in-space approximation.

## Exercises

*Exercise 13.1.* Suppose $`m<n`. Verify that directions orthogonal to all the columns of the thin right singular matrix $`V` play no role in Theorem 13.3. Is it safe to drop a direction in $`V_1` when its singular value is positive?

*Hint.* Apply $`A` to a vector and examine the coefficients in the two singular blocks.

*Solution 13.1.* If $`V^\top z=0`, the thin SVD gives $`Az=0`. Adding such a vector to any test column changes neither $`Y` nor the two blocks of test coordinates. In contrast, if every test column misses a positive leading direction $`v_i`, every sampled output is orthogonal to $`u_i`. Evaluating the residual on $`v_i` gives $`\sigma_i u_i`, so its spectral norm is at least $`\sigma_i`. A tie at the cutoff can make that acceptable, but exact recovery is impossible.

*Exercise 13.2.* For the diagonal example find the least $`a>0` giving spectral error at most $`2b` when $`0<b<1/2`. Compare with the sufficient value from the deterministic bound.

*Hint.* Square both expressions before isolating $`a^2`.

*Solution 13.2.* The exact condition is $`1+a^2\le4(a^2+b^2)`, hence $`a\ge\sqrt{(1-4b^2)/3}`. The sufficient condition $`1+a^{-2}\le4` asks for $`a\ge1/\sqrt3`. The two thresholds approach one another as $`b` tends to zero. When $`b` approaches $`1/2` the exact condition becomes nearly automatic because the requested tolerance approaches the norm of $`A`.

*Exercise 13.3.* If $`Q` has orthonormal columns and $`B=Q^\top A`, prove that the squared Frobenius error of truncation is at most $`\|(I-P)A\|_F^2+\tau_k^2`. Why can this lose a factor close to two?

*Hint.* Compare $`[B]_k` with $`Q^\top[A]_k`.

*Solution 13.3.* The latter candidate has rank at most $`k` and its error in $`B` is bounded by $`\|A-[A]_k\|_F` by contraction. Apply Proposition 13.1. If $`Q=U_1` and $`\tau_k>0`, the projected residual already has squared norm $`\tau_k^2` and $`B` needs no truncation. The upper bound gives $`2\tau_k^2` while the true squared error is $`\tau_k^2`. The witness of Theorem 13.3 avoids this double charge.

*Exercise 13.4.* Choose $`\alpha=2` in the residual test. How many independent probes suffice for failure probability at most $`10^{-6}` for each of one hundred fixed candidate matrices simultaneously?

*Hint.* Allocate a failure budget to each candidate.

*Solution 13.4.* The union bound gives $`100\cdot2^{-h}`. Since $`2^{26}<10^8<2^{27}`, $`h=27` suffices. One common set of probes is valid if all candidates were fixed independently of it. Independence between different candidates' failure events was never required.

# 14. How much oversampling buys

A square Gaussian matrix is invertible with probability one. Why add test vectors if the leading block already has an inverse? The answer lies in an inverse moment. A direction can be nearly missed with a probability small enough to preserve almost sure recovery at exact rank and large enough to destroy the expected squared length of an interpolating vector. Two extra columns change that expectation from infinite to finite.

## Orthogonal invariance separates the blocks

Use the notation of Theorem 13.3. Assume $`A` is fixed and the entries of $`\Omega` are independent real $`N(0,1)` variables. Complete $`V=[V_1,V_2]` to an orthogonal matrix. Applying its transpose to each column of $`\Omega` leaves the joint density invariant, since it preserves lengths and has absolute Jacobian one. The transformed coordinates are again independent standard normals. Discarding the unused rows shows that $`\Omega_1` and $`\Omega_2` are independent Gaussian matrices.

Call the first matrix $`G`, of size $`k\times(k+p)`. Condition successively on previous rows. Each next row has a density in the full ambient space and thus misses the span of its predecessors with probability one. This proves the full row rank assertion, including $`p=0`.

*Lemma 14.1.* Let $`G` be as above. For $`p\ge2`,

$$`\mathbb E\|G^\dagger\|_F^2=\frac{k}{p-1}.`

For $`p=0,1` the expectation is infinite.

*Proof.* The squared Frobenius norm is the trace of $`(GG^\top)^{-1}`. For the $`i`th diagonal entry, let $`g_i` be the transpose of row $`i` and let $`P_i` project onto the span of the other transposed rows. The minimum-norm solution to $`Gx=e_i` lies in the orthogonal complement of that span and has inner product one with $`g_i`. Cauchy–Schwarz gives the unique minimizer

$$`x=\frac{(I-P_i)g_i}{\|(I-P_i)g_i\|_2^2}.`

Its squared length is the diagonal entry in question, since $`(G^\dagger)^\top G^\dagger=(GG^\top)^{-1}`. Conditionally on the other rows, the denominator is a sum of squares of $`p+1` independent standard normals, the dimension of the complement.

For $`Z` with chi-square law on $`a=p+1` degrees of freedom, its density for $`z>0` is

$$`\frac{z^{a/2-1}e^{-z/2}}{2^{a/2}\Gamma(a/2)} .`

Integrating against $`1/z` diverges at zero for $`a\le2`. Otherwise substitution of $`z=2u` gives $`\Gamma(a/2-1)/(2\Gamma(a/2))=1/(a-2)`. Sum the expectations of the $`k` diagonal entries. We needed no independence between those entries.

The divergence concerns the coefficient witness. For fixed $`A` the actual projection error is bounded by $`\|A\|_F` and has every moment. An infinite upper estimate does not make an algorithm's actual error infinite.

## A relative guarantee for the rank-constrained answer

*Lemma 14.2.* If $`Z` is an independent standard Gaussian matrix and $`D,E` are fixed compatible matrices, then

$$`\mathbb E\|DZE\|_F^2=\|D\|_F^2\|E\|_F^2.`

*Proof.* The $`(i,j)` entry is the sum of $`D_{ia}Z_{ab}E_{bj}` over $`a,b`. Products of distinct Gaussian entries have expectation zero and each square has expectation one. The expected square of this sum is therefore $`\sum_aD_{ia}^2\sum_bE_{bj}^2`. Summing over $`i,j` proves the identity. Independence, centering and unit variance are enough here. Gaussian invariance was used earlier to obtain independent blocks in the singular coordinates.

*Theorem 14.3.* For $`p\ge2` and $`\ell=k+p\le d` the randomized SVD of Chapter 13 satisfies

$$`\mathbb E\|A-\widehat A_k\|_F^2 \le\left(1+\frac{k}{p-1}\right)\tau_k^2.`

The same estimate holds for the range residual.

*Proof.* Condition on $`\Omega_1`. By Lemma 14.2,

$$`\mathbb E\bigl[\|D_*\|_F^2\mid\Omega_1\bigr] =\tau_k^2\|\Omega_1^\dagger\|_F^2.`

Take expectations, apply Lemma 14.1 and substitute in Theorem 13.3. Exact recovery when $`\tau_k=0` follows even without the moment calculation by the full rank argument.

For an expected squared error ratio bounded by $`1+\epsilon`, take $`p\ge1+k/\epsilon` and round up. If the desired ratio is on expected *norm*, Jensen's inequality gives the sufficient condition $`p\ge1+k/(2\epsilon+\epsilon^2)`. Both statements assume that the resulting block fits within $`d`. If it does not, using $`\ell=d` gives the exact range with probability one and the second step computes a best rank-$`k` approximation. The small-block cost advantage then needs to be reassessed.

For example, let $`k=40` and $`p=11`. The bound gives a squared ratio of five, hence a norm ratio at most $`\sqrt5`. A promise of ten percent relative error in norm would require $`p\ge192` by this estimate. Often the desired performance is seen at much smaller widths, especially with rapidly decreasing spectra. The theorem has discarded every feature of the tail except its energy. It gives no evidence for a blanket ten-percent guarantee at $`p=11`.

## An exact law at zero oversampling

The smallest example with a tail permits a calculation of the actual error, including the rare draws lost in an inverse moment bound. Let $`A=\operatorname{diag}(1,b)` for $`0<b<1` and take a single standard Gaussian test vector. Its length cancels, and its direction is uniform on the circle by rotational invariance. Reflections leave the error unchanged, so let $`\theta` be uniform on $`[0,\pi/2]` and use the direction $`(\cos\theta,\sin\theta)^\top`. The squared residual from Chapter 13 becomes

$$`L(\theta)=\frac{b^2}{\cos^2\theta+b^2\sin^2\theta}.`

Both the range and the rank one answer give this value. The substitution $`t=\tan\theta` yields

$$`\begin{aligned} \mathbb E L &=\frac{2b^2}{\pi}\int_0^\infty \frac{dt}{1+b^2t^2}\\ &=b . \end{aligned}`

Thus the ratio of expected squared error to optimal squared error equals $`1/b`, unbounded even in dimension two. This is a genuine failure of a dimension-free relative guarantee for this method at $`p=0`. The infinite coefficient moment alone would not have established it.

The median paints a different picture. The denominator decreases as $`\theta` increases, making the median $`L(\pi/4)=2b^2/(1+b^2)`. The median squared ratio is therefore less than two at every scale. To locate the draws driving the expectation, consider angles $`\pi/2-b\le\theta\le\pi/2`. They have probability $`2b/\pi`. On this interval $`\cos\theta\le b`, so the squared error is at least $`1/2`. These draws alone contribute at least $`b/\pi` to the mean, a fixed fraction even as their probability tends to zero.

The example suggests a diagnostic for empirical comparisons. If a reported run averages squared residuals over only a few independent seeds, it may never see the sector that controls the expectation. With $`b=10^{-4}`, the probability of hitting this particular sector in one hundred draws is at most $`200b/\pi`, below one percent. Reporting quantiles alongside means, sketch widths and the retained rank helps a reader compare an experiment with the correct probabilistic statement.

## Failure probabilities from excess error

Set $`Z_k=\|A-\widehat A_k\|_F^2-\tau_k^2`. This is nonnegative by the optimal rank-$`k` property. Theorem 14.3 controls its expectation. For $`\tau_k>0` and $`u>0`, Markov gives

$$`\Pr\{Z_k>u\tau_k^2\} \le\frac{k}{u(p-1)} .`

Applying Markov to the full error instead would charge the unavoidable $`\tau_k^2` in the numerator. The improvement matters for small $`u`. For the untruncated approximation the excess above the rank-$`k` optimum may be negative. There one can apply Markov directly to the nonnegative witness $`\|D_*\|_F^2` to obtain the same one-sided tail.

A different route trades width for independent repetitions. Take $`p\ge1+2k/u` to make the failure probability at most one half. Draw $`h` independent training blocks and return the rank-$`k` answer with smallest actual Frobenius residual. By Chapter 13 the residual can be computed from the singular values of each compressed matrix and the common input norm. All candidates fail with probability at most $`2^{-h}`. Thus $`h=\lceil\log_2(1/\delta)\rceil` suffices. The $`h` blocks can share the same two physical passes if enough memory is available. They require about $`h` times the arithmetic, even when the passes are shared.

If the comparison is made with noisy estimates instead, a good candidate might be passed over. For instance suppose every estimate of squared error differs from its target by at most $`\eta\tau_k^2`. Then the chosen error is at most the true minimum plus $`2\eta\tau_k^2`. Apply the upper deviation to the best candidate and the lower deviation to the chosen one. Any event establishing those simultaneous deviations must be charged to the failure budget.

## A direct tail for one block

The distance proof of Lemma 14.1 yields a simple exponential estimate when $`p` grows. If $`Z` is chi-square on $`a` degrees of freedom and $`0<b<1`, then

$$`\Pr\{Z\le ab\} \le (be^{1-b})^{a/2}.`

Indeed $`\mathbb E e^{-\lambda Z}=(1+2\lambda)^{-a/2}` follows by integrating one normal density and multiplying. On the indicated event $`e^{-\lambda Z}\ge e^{-\lambda ab}`. Choose $`\lambda=(b^{-1}-1)/2` in Markov's inequality. Applying a union bound to the row distances gives

$$`\|\Omega_1^\dagger\|_F^2\le\frac{k}{(p+1)b}`

except with probability $`k(be^{1-b})^{(p+1)/2}`.

To control the other block condition on $`\Omega_1` and vectorize $`D_*`. This is a centered Gaussian vector. Diagonalizing its covariance writes its squared length in distribution as $`\sum_i w_i g_i^2` for independent standard normals $`g_i` and nonnegative weights. Their sum is

$$`W=\tau_k^2\|\Omega_1^\dagger\|_F^2`

by Lemma 14.2. If $`W=0` the vector vanishes. Otherwise convexity of the exponential gives

$$`\begin{aligned} \mathbb E\exp\left(\frac{\sum_iw_ig_i^2}{4W}\right) &\le\sum_i\frac{w_i}{W}\mathbb E e^{g_i^2/4}\\ &=\sqrt2 . \end{aligned}`

Consequently $`\|D_*\|_F^2\le4W\log(\sqrt2/\eta)` with conditional failure probability at most $`\eta`, for $`0<\eta<1`. Combining the two events proves a single-draw bound

$$`Z_k\le \frac{4k\log(\sqrt2/\eta)}{(p+1)b}\tau_k^2`

with failure probability at most $`\eta+k(be^{1-b})^{(p+1)/2}`. The union bound and the convexity step are both conservative. The value of the derivation is that it exhibits separately the small denominators in the leading solve and the fluctuations of the tail block.

## Why spectral error sees a broad tail

Replacing $`\|D_*\|_2` by $`\|D_*\|_F` in Theorem 13.3 and taking expectations yields a valid bound on the expected *squared* spectral range error of $`\sigma_{k+1}^2+k\tau_k^2/(p-1)`. A more refined bound keeps the two norms separate.

*Theorem 14.4 (imported spectral estimate).* In the real Gaussian model, for $`k\ge2`, $`p\ge2` and $`k+p\le d`, the expected spectral range error is bounded by

$$`\begin{aligned} \mathbb E\|(I-P)A\|_2 &\le\left(1+\sqrt{\frac{k}{p-1}}\right) \sigma_{k+1}\\ &\quad+\frac{e\sqrt{k+p}}{p}\tau_k . \end{aligned}`

See \[C-HMT, Theorem 10.6\]. The proof there uses a bound for the expected spectral norm of a Gaussian matrix with fixed left and right multipliers and a spectral estimate for a Gaussian pseudoinverse. This assertion concerns the range before final truncation.

The ratio $`\tau_k^2/\sigma_{k+1}^2` is the stable rank of the tail when it is nonzero. If $`b` tail singular values all equal $`\sigma_{k+1}` and the rest vanish, the last term divided by $`\sigma_{k+1}` grows as $`\sqrt b`. If instead $`\sigma_{k+j}=\sigma_{k+1}\rho^{j-1}` for $`0<\rho<1`, the ratio of squared norms is bounded by $`1/(1-\rho^2)` independently of dimension. These estimates describe sensitivity of the upper bound. For the identity matrix any projector of rank below $`d` has spectral residual exactly one, even though the bound can grow with $`d`. A broad tail makes filtering worth investigating. Its presence alone establishes no lower bound on performance.

## Exercises

*Exercise 14.1.* For $`k=1`, let $`G` be a row with $`p+1` standard Gaussian entries. Determine when the fourth moment of $`\|G^\dagger\|_F` is finite and compute it.

*Hint.* Integrate $`z^{-2}` against the chi-square density.

*Solution 14.1.* The squared norm is $`1/Z` with $`p+1` degrees of freedom. The density times $`z^{-2}` is integrable at zero if $`(p+1)/2-3>-1`, or $`p>3`. The expectation is then $`\Gamma((p+1)/2-2)/(4\Gamma((p+1)/2))`, equal to $`1/((p-1)(p-3))`. Two extra columns give a finite second moment but can leave the fourth moment infinite.

*Exercise 14.2.* For $`k=16`, target a squared Frobenius error ratio $`1.5` with failure probability at most $`0.01` using independent repetitions with individual failure probability at most one half. Compute the dimensions and total number of forward test columns.

*Hint.* Set $`u=0.5` and use the excess criterion.

*Solution 14.2.* Take $`p=65`, hence $`\ell=81`, assuming $`d\ge81`. Seven independent candidates give failure at most $`2^{-7}<0.01`. They need $`567` forward test columns in total, plus at most that many transpose products to form their individual compressed matrices. If $`d\le567`, a full block may already cost less in products, although the factorization sizes are different.

*Exercise 14.3.* Does centering and unit variance of independent test entries guarantee the row rank argument of this chapter? Give an explicit example where it fails.

*Hint.* Test random signs against a singular vector with two equal coordinates.

*Solution 14.3.* If $`v=(1,1)^\top/\sqrt2` and the entries of a test vector are independent uniform signs, then $`v^\top\omega=0` with probability $`1/2`. For a rank one input $`uv^\top` with $`u\ne0`, the entire sample vanishes with probability $`2^{-\ell}`. The coordinates have the correct first two moments. Their law has atoms and lacks the rotational density used for Gaussian recovery.

*Exercise 14.4.* In the one-block bound choose $`b=1/2` and $`\eta=\delta/2`. Derive an explicit sufficient lower bound on $`p` to make the row-distance failure at most $`\delta/2`.

*Hint.* The logarithm of $`be^{1-b}` is negative.

*Solution 14.4.* With this choice the distance failure is at most $`k\exp(-(p+1)(\log2-1/2)/2)`. It suffices that $`p+1\ge2\log(2k/\delta)/(\log2-1/2)`. The excess ratio bound is then $`8k\log(2\sqrt2/\delta)/(p+1)`. Reaching a specified excess may require an even larger $`p`. Both requirements must fit the dimension bound for a nontrivial sketch.

# 15. Power filters and block Krylov spaces

## Trading additional passes for a narrower block

The broad tail in Theorem 14.4 can make a spectral estimate expensive even when a Frobenius guarantee is easy. Suppose one hundred thousand singular values share the value $`1` below a short leading block. The optimal spectral error is $`1`. Summing the squares of these tail values before estimating the largest error can cost a factor above $`300`. A polynomial filter offers a different way to separate values larger than the desired error from those at or below it.

Write $`q` for a nonnegative integer and $`h=2q+1`. Simultaneous iteration forms a basis $`Q_q` for the columns of

$$`Y_q=(AA^\top)^q A\Omega.`

The left and right singular vectors of $`A` are unchanged by this operation on the matrix preceding $`\Omega`. Its singular values are $`\sigma_i^h`. In an implementation start by orthonormalizing $`A\Omega`. For every iteration orthonormalize $`A^\top Q` to obtain a right basis, then multiply that basis by $`A` and orthonormalize again. Use rank-revealing orthogonalization if columns become dependent. The range is unchanged in exact arithmetic since each replacement keeps the span and a linear map acts on the span.

These replacements matter in floating point. Suppose $`\sigma_1=1` and $`\sigma_k=10^{-2}`. At $`q=4` the ratio of the two filtered values is $`10^{18}`. In an unstructured linear combination the smaller component can be buried below double precision roundoff. Orthogonalizing a final, already damaged sample cannot reconstruct it. Intermediate orthogonalization periodically restores the scale of directions still present. No explicit normal matrix need be stored.

## Taking the root after projection

*Lemma 15.1.* For any orthogonal projector $`P` and any nonnegative integer $`q`,

$$`\|(I-P)A\|_2^h \le \|(I-P)(AA^\top)^q A\|_2.`

*Proof.* Put $`M=AA^\top`. If the complement of the range is zero the claim is immediate. Otherwise choose a unit vector $`x` in that complement attaining the maximum of $`x^\top Mx` there. This maximum is $`\|(I-P)A\|_2^2` by the variational formula applied to the transpose. In an orthonormal eigenbasis of $`M` the squared coordinates of $`x` give nonnegative weights summing to one. Convexity of $`t^h` on the nonnegative half-line gives

$$`(x^\top Mx)^h\le x^\top M^h x.`

The right side is at most the maximum over the same unit sphere. Since $`M^h=(M^q A)(M^q A)^\top`, this last maximum is the squared norm on the right of the lemma. Take square roots. No commutation of $`M` with $`P` was used.

Let $`P_q=Q_q Q_q^\top`, $`\beta=\sigma_{k+1}`, and suppose that $`\Omega_1` of Chapter 13 has full row rank. Write $`C=\|\Omega_2\Omega_1^\dagger\|_2`. Apply Theorem 13.3 to the filtered matrix, with the same partition of the singular vectors. Its tail norm is $`\beta^h` and the leakage term has norm at most $`\beta^h C`. Lemma 15.1 now gives the power estimate of \[C-HMT, §9\],

$$`\|(I-P_q)A\|_2 \le \beta (1+C^2)^{1/(2h)}.`

For a Gaussian block with $`p\ge2`, Lemmas 14.1 and 14.2 give

$$`\mathbb E C^2 \le \frac{k(d-k)}{p-1}.`

Thus with probability at least $`1-\delta` it suffices to take $`h` odd and at least

$$`\frac{\log(1+k(d-k)/((p-1)\delta))} {2\log(1+\varepsilon)}`

for a spectral range error at most $`(1+\varepsilon)\beta`. This bound is uniform over input spectra of the specified dimensions for a fixed input independent of the draw. It is conservative for a decaying tail. The same event controls all integers $`q` when the initial block is reused.

## Angles ask a different question

Suppose $`\sigma_k>0`. The power sample contains the columns of

$$`Y_q\Omega_1^\dagger\Sigma_1^{-h} =U_1+U_2 F,\qquad F=\Sigma_2^h\Omega_2\Omega_1^\dagger \Sigma_1^{-h}.`

The indicated subspace is a graph over the leading left singular space. Its orthonormal basis can be taken to be $`(U_1+U_2F)(I+F^\top F)^{-1/2}`. The smallest singular value of the overlap with $`U_1` is $`(1+\|F\|_2^2)^{-1/2}`. By the definition of principal angles the largest angle has tangent $`\|F\|_2`. Enlarging the graph to the entire sample space can only increase the projected length of each unit vector in the leading space. Consequently the largest principal angle $`\theta` to the sample obeys

$$`\tan\theta\le C(\beta/\sigma_k)^h.`

This estimate uses a gap for geometric convergence. The preceding range estimate needs no gap. For $`A=\operatorname{diag}(1+\varepsilon/2,1)` the line spanned by $`e_2` has spectral residual $`1+\varepsilon/2` while its angle to the leading line is a right angle. An algorithm certified for reconstruction may be unsuitable for identifying a particular physical mode when its singular value nearly coincides with the next.

## Keeping the intervening blocks

Instead of discarding earlier samples, build a basis for

$$`\mathcal K_q= \operatorname{span}\{A\Omega,\,MA\Omega,\, \ldots,\,M^q A\Omega\}.`

Here the span is over all columns of all displayed matrices. For every odd polynomial $`f` of degree at most $`h`, this space contains the columns of $`U f(\Sigma)V^\top\Omega`. Indeed the monomial $`t^{2j+1}` corresponds to $`M^j A`. This observation permits a proof using the unknown value $`\beta`, although the algorithm never evaluates that polynomial or estimates $`\beta`.

Define the Chebyshev polynomials by $`T_0=1`, $`T_1(t)=t` and $`T_{j+1}(t)=2tT_j(t)-T_{j-1}(t)`. The addition formulas give $`T_j(\cos u)=\cos(ju)` and $`T_j(\cosh u)=\cosh(ju)`. Thus $`|T_j|\le1` on $`[-1,1]` and growth outside this interval is exponential in $`j`. For odd $`h` the polynomial $`T_h` is odd, so it is an available filter.

*Proposition 15.2.* Suppose $`\Omega_1` has full row rank. Let $`P_{\mathcal K}` be the orthogonal projector onto $`\mathcal K_q`. If $`\beta>0` and $`0<a\le1`, then

$$`\begin{aligned} \|(I-P_{\mathcal K})A\|_2 &\le (1+a)\beta\\ &\quad\cdot \sqrt{1+C^2/T_h(1+a)^2}. \end{aligned}`

*Proof.* Let $`j` count the singular values strictly above $`(1+a)\beta`. Then $`j\le k`. If $`j=0`, the norm of $`A` already suffices. Otherwise use $`f(t)=T_h(t/\beta)`, and let $`E` contain the first $`j` columns of $`I_k`. Denote the first $`j` singular values as a diagonal matrix $`D`, and the first $`j` right singular vectors by $`V_J`. Form a candidate in the block space by multiplying the filtered sample on the right by

$$`\Omega_1^\dagger E f(D)^{-1}D V_J^\top .`

The first $`j` singular rows of this candidate are exactly right. Rows $`j+1` through $`k` in the singular coordinates are zero since $`\Omega_1\Omega_1^\dagger E=E`. In the remaining rows the candidate has norm at most $`C\max_{i\le j}\sigma_i/f(\sigma_i)`, using $`|f(t)|\le1` for $`0\le t\le\beta`.

For $`x=\cosh u\ge1`, the ratio $`x/T_h(x)` decreases weakly because the logarithmic derivative in $`u` is $`\tanh u-h\tanh(hu)\le0`. Therefore the maximum above is at most $`(1+a)\beta/T_h(1+a)`. The error consists of the unchanged tail after $`j` and the unwanted candidate rows. The two matrices act on orthogonal right input subspaces. Their product with the transpose of the other vanishes, so the squared operator norm of their sum is at most the sum of their squared norms. This proves the estimate for the candidate. Orthogonally projecting $`A` onto the entire space can only reduce the norm.

For $`0<a\le1`, $`\cosh(\sqrt a)\le1+a` follows from the power series since $`\sum_{i\ge1}1/(2i)!=\cosh(1)-1<1`. Hence $`T_h(1+a)\ge\exp(h\sqrt a)/2`. With $`a=\varepsilon/3` and $`0<\varepsilon\le1`, take

$$`h\ge\frac{\log(2\max(1,C)/\sqrt a)}{\sqrt a}.`

The square root in Proposition 15.2 is at most $`\sqrt{1+a}` and $`(1+a)^3\le(1+\varepsilon)^2`. The Gaussian upper bound for $`C` now yields dependence on $`1/\sqrt\varepsilon` times a logarithm. If $`\beta=0`, the initial sample already recovers $`A` under our row rank condition.

## A numerical comparison at fixed confidence

Take $`d=10000`, $`k=20`, $`p=11` and $`\delta=0.01`. The elementary moment argument gives $`C^2\le1996000` except with probability at most $`0.01`. For a spectral range target $`1.1\beta`, the sufficient odd power exponent exceeds $`\log(1996001)/(2\log(1.1))`, approximately $`76.1`. Thus $`h=77`, or $`q=38`, suffices. For the block estimate take $`a=1/30`. The exponent from the exponential lower bound is about

$$`\sqrt{30}\log\big(2\sqrt{1996000\cdot30}\big) \approx 52.8 .`

Rounding up gives $`h=53` and $`q=26`. The simultaneous iteration stores a basis of at most $`31` vectors. The block method can retain $`27\cdot31=837` vectors, with more than five hundred times as many entries in a dense squared basis-size array. Both counts use the same initial event. This comparison shows the conservative information available from these particular inequalities. It cannot predict the number of steps at which a typical observed residual will first cross the tolerance.

A useful refinement is to keep the scales of the singular values in the leakage term. For the power sample, conditional Gaussian averaging gives

$$`\begin{aligned} &\mathbb E\|\Sigma_2^h\Omega_2 \Omega_1^\dagger\|_F^2\\ &\qquad=\frac{k}{p-1} \sum_{j>k}\sigma_j^{2h}. \end{aligned}`

Apply Markov to this variable for one predetermined $`h` and repeat Lemma 15.1. For $`\beta>0` the resulting error multiplier is at most

$$`\left(1+\frac{k}{(p-1)\delta} \sum_{j>k}(\sigma_j/\beta)^{2h}\right)^{1/(2h)}`

with probability at least $`1-\delta`. If only one tail value equals $`\beta` and each subsequent value falls by a factor of two, the sum is at most $`1/(1-4^{-h})`. In the same numerical setting $`h=29` already makes this expression less than $`1.1`. For a fixed confidence budget this refinement may outweigh the choice of polynomial. It requires a justified spectral envelope. Using an observed spectrum of the compressed matrix as an upper bound on the unknown tail reverses the usual singular value inequality.

## From a large space to a short answer

The proposition establishes a property of the untruncated space. Its proof compares with a rank-at-most-$`k` candidate, so a good short answer exists. Proposition 13.1 optimizes Frobenius error. It does not ensure that compressing with a small SVD achieves the spectral error of that particular candidate.

*Theorem 15.3 (imported block Krylov guarantee).* In the Gaussian block algorithm of \[C-MM, Theorem 1\], use a starting block of width $`k`, project onto the block Krylov space and retain the leading $`k` left singular directions of the compressed matrix, lifted to the original space. Write $`Z` for their matrix, with columns $`z_i` ordered by compressed singular value. For a fixed input of rank at least $`k` and $`0<\varepsilon<1`, the paper obtains, with probability at least $`0.99`, simultaneous guarantees of the form

$$`\begin{aligned} \|A-ZZ^\top A\|_a &\le(1+\varepsilon)\|A-[A]_k\|_a,\\ 0\le\sigma_i^2-\|A^\top z_i\|_2^2 &\le\varepsilon\beta^2,\quad i\le k , \end{aligned}`

for $`a=2,F` after $`O(\log(2n)/\sqrt\varepsilon)` iterations. The corresponding simultaneous iteration guarantee uses $`O(\log(2n)/\varepsilon)`. The width here can equal $`k` because this theorem uses a separate probability analysis. Substituting $`p=0` in the inverse moment of Chapter 14 would be invalid. The per-direction variance bound allows rotations within a cluster. The full proof uses an analysis of captured energy at intermediate ranks and is stronger than our range calculation.

For a block of width $`\ell`, the basis can grow to $`b=\min(m,(q+1)\ell)` columns. A straightforward construction uses $`2q+1` applications to blocks and one final transpose application of width at most $`b` to form the compressed matrix. Reorthogonalizing against all older blocks costs $`O(mb^2)` in the absence of early saturation, and the dense final SVD can cost $`O(nb^2)` for $`b\le n`. Storing $`mb` entries may be more expensive than reading the data again. Compare these resources before deciding whether fewer passes justify the larger space.

*Figure 15. Filters at a spectral gap.*

The response at a singular value ratio $`t` is $`t^{2q+1}` after $`q` power steps. Extra passes strongly reduce moderate ratios. Near one the attenuation remains modest, even after several passes.

## Exercises

*Exercise 15.1.* Suppose $`\sigma_k=2\beta>0` and $`C\le20`. Find a sufficient iteration count to make $`\tan\theta\le10^{-2}`. Repeat with $`\sigma_k=1.1\beta`.

*Hint.* Round the exponent upward to an odd integer.

*Solution 15.1.* We need $`h\ge\log(2000)/\log(\sigma_k/\beta)`. For the factor two gap this is about $`10.97`, so $`h=11` and $`q=5` suffice. For the second gap the threshold is about $`79.75`, so $`h=81` and $`q=40` suffice. Both calculations are sufficient counts for a subspace angle, independent of the absolute scale.

*Exercise 15.2.* Show that the power and block range estimates agree for $`q=0` in the limit $`a\downarrow0`. Can one take the limit first for fixed positive $`q` and still see the benefit of the Chebyshev filter?

*Hint.* Evaluate $`T_h(1)`.

*Solution 15.2.* For $`q=0`, $`h=1` and $`T_1(1+a)=1+a`. The block estimate tends to $`\beta\sqrt{1+C^2}`, exactly the power estimate. For every fixed $`h`, $`T_h(1)=1`, giving the same limit independent of $`q`. The acceleration depends on allowing a positive transition interval. A zero-width transition loses the lower bound on polynomial growth outside the tail.

*Exercise 15.3.* Assume all nonzero singular values take just two distinct values $`\lambda>\mu>0` and the multiplicity of $`\lambda` is $`k`. Show exact recovery of the leading space inside $`\mathcal K_1` when $`\Omega_1` has full row rank.

*Hint.* Construct an odd cubic with zeros at $`0,\pm\mu`.

*Solution 15.3.* Use $`f(t)=t(t^2-\mu^2)`. The filtered sample is $`U_1\lambda(\lambda^2-\mu^2)\Omega_1`, whose column space is precisely the leading space. It is a combination of $`MA\Omega` and $`A\Omega`. The whole block space can include directions at value $`\mu` as well. Its compressed SVD identifies the top $`k` directions up to an orthogonal change of basis because of the strict gap.

*Exercise 15.4.* For $`m=10^7`, $`\ell=32`, $`q=7`, compare the bytes needed for one left basis in simultaneous iteration and a full left block Krylov basis in double precision. Ignore work arrays. What changes if the Krylov space has dimension $`96`?

*Hint.* Each real entry occupies eight bytes.

*Solution 15.4.* A single left basis uses $`8\cdot10^7\cdot32=2.56` billion bytes. With eight independent blocks the basis alone requires $`20.48` billion bytes. If dependent directions are detected and removed, a $`96`-column basis uses $`7.68` billion bytes. These figures exclude the original matrix, the right basis, the compressed matrix and temporary orthogonalization storage.

# 16. When the data cannot be read twice

## Information lost at the end of a stream

A sensor array sends updates $`A\leftarrow A+uv^\top`, starting from zero. A measurement can be corrected later by a negative update. At the end, the analyst wants the factors of a low-rank approximation. A left basis alone cannot predict measurements for a specified feature vector. The coefficients expressing the columns in that basis are part of the answer.

Suppose the analyst stores only $`Y=A\Omega`, with $`\ell<n`. For fixed $`\Omega` choose a nonzero $`v` with $`\Omega^\top v=0`. The zero matrix and $`uv^\top` have the same summary for every $`u`. This is a deterministic ambiguity at the realized map. It does not contradict recovery of the range of a fixed nonzero rank one matrix with probability one under a fresh Gaussian draw. It identifies the cost of trying to learn a right factor from measurements designed solely to learn a left space.

A second linear measurement solves a regression problem that becomes well defined only after the stream ends. Choose independent standard Gaussian matrices $`\Omega\in\mathbb R^{n\times\ell}` and $`S\in\mathbb R^{s\times m}`. Maintain

$$`Y=A\Omega,\qquad W=SA.`

For an update $`uv^\top`, add $`u(v^\top\Omega)` to $`Y` and $`(Su)v^\top` to $`W`. For an entry update only one row and one column change. Colored noise, abrupt changes in sign and reordered observations all fit these identities in exact arithmetic. For the probability analysis assume the final matrix is independent of the random maps. A stream responding adaptively to published sketch entries can violate that condition.

After the last update compute an orthonormal basis $`Q` of $`Y` with $`r` columns and recover

$$`\widetilde B=(SQ)^\dagger W,\qquad \widetilde A=Q\widetilde B .`

Form $`SQ` by applying the original map. Re-randomizing it after seeing $`Q` would destroy the consistency of the regression. Compute the least squares solution with a thin QR factorization or a small SVD. Denote the exact coefficients by $`B=Q^\top A` and put $`E=A-QB`. The orientation of $`E` relative to $`Q` is the key to the next calculation.

## The exact cost of estimating the coefficients

*Proposition 16.1.* Assume $`s>r+1` and that $`S` is independent of $`Q` and $`A`. Conditional on $`A,Q`, the recovered coefficients are unbiased and

$$`\begin{aligned} \mathbb E_S\|\widetilde B-B\|_F^2 &=\frac{r}{s-r-1}\|E\|_F^2,\\ \mathbb E_S\|A-\widetilde A\|_F^2 &=\left(1+\frac{r}{s-r-1}\right) \|E\|_F^2 . \end{aligned}`

*Proof.* Complete $`Q` to an orthogonal matrix $`[Q,Q_0]`. Write $`G=SQ`, $`H=SQ_0` and $`E_0=Q_0^\top A`. The matrices $`G,H` are independent standard Gaussian blocks. Almost surely $`G` has full column rank. Therefore

$$`\widetilde B=B+G^\dagger H E_0 .`

The extra term is centered conditional on $`G`. By Lemma 14.2 its conditional squared Frobenius expectation is $`\|G^\dagger\|_F^2\|E_0\|_F^2`. Apply Lemma 14.1 to $`G^\top`, using $`(G^\top)^\dagger=(G^\dagger)^\top`. Since $`E=Q_0 E_0`, the first identity follows. The second is the exact orthogonal decomposition of Proposition 13.1. When $`r=0` the recovered matrix is zero and the identities hold with a zero variance term.

For $`\ell=k+p`, $`p\ge2`, $`s>\ell+1`, monotonicity in $`r` and Theorem 14.3 yield

$$`\begin{aligned} \mathbb E\|A-\widetilde A\|_F^2 &\le\left(1+\frac{\ell}{s-\ell-1}\right)\\ &\quad\cdot\left(1+\frac{k}{p-1}\right) \tau_k^2 . \end{aligned}`

This is the Gaussian one-pass estimate of \[C-Pr\], expressed using a target rank $`k` smaller than the sketch width. The output here can have rank $`\ell`. Increasing $`\ell` under a fixed budget for $`s` may actually degrade this bound. The first factor explodes as the regression becomes square.

*Example 16.2.* Take $`m=n` large enough to accommodate all dimensions and reserve $`98m` real numbers for the two data summaries, so $`\ell+s=98`. At $`k=8`, the choice $`(\ell,s)=(16,82)` gives a bound factor $`(1+16/65)(1+8/7)`, about $`2.67`. With $`(24,74)` it is about $`2.28`. With $`(44,54)` the factor rises above $`7`. This accounting excludes random maps and workspace. In applications a reproducible random generator can replace stored maps, provided it can regenerate exactly the entries needed for recovery.

## Enforcing a rank constraint after recovery

A natural answer of rank at most $`k` is $`\widetilde A_k=Q[\widetilde B]_k`. It is computed entirely from the summaries. To see what is lost set $`b=\|B-[B]_k\|_F` and $`z=\|\widetilde B-B\|_F`. Twice applying the triangle inequality gives

$$`\begin{aligned} \|B-[\widetilde B]_k\|_F &\le z+\|\widetilde B-[\widetilde B]_k\|_F\\ &\le z+\|\widetilde B-[B]_k\|_F\\ &\le b+2z . \end{aligned}`

For any $`\gamma>0`, the square is at most $`(1+\gamma)b^2+4(1+1/\gamma)z^2`, as follows by completing a square. Apply Proposition 16.1, and let $`\alpha=\ell/(s-\ell-1)`. After conditioning on $`Q`,

$$`\begin{aligned} \mathbb E_S\|A-\widetilde A_k\|_F^2 &\le (1+\gamma)b^2\\ &\quad +(1+4(1+1/\gamma)\alpha) \|E\|_F^2. \end{aligned}`

The sum $`b^2+\|E\|_F^2` is the squared error of the *two-pass* rank-constrained method with this same $`Q`. If $`\alpha\le\gamma^2/(4(1+\gamma))`, each coefficient above is at most $`1+\gamma`. Theorem 14.3 then bounds the unconditional expectation by $`(1+\gamma)(1+k/(p-1))\tau_k^2`. This sufficient condition is expensive. It follows from a worst-case perturbation inequality with no gap assumption, and does not assert that such a large regression sketch is necessary.

## Three measurements for a small core

The wide matrix $`W` can dominate storage when $`n` is large. Splitting the recovery into two subspaces and a small core makes the budgets for estimating subspaces and fitting coefficients separable. Following the design in \[C-Str\], store

$$`Y=A\Omega,\quad X=A^\top\Psi,\quad J=SAT.`

Here $`\Psi` has $`m` rows, $`S` has $`s` rows as before, and $`T` is $`n\times u`. All four random maps are independent and standard Gaussian. For a rank one update $`xy^\top` the additional core increment is $`(Sx)(y^\top T)`. Use $`Q` and $`R` for orthonormal bases of $`Y` and $`X` with $`r` and $`t` columns. Approximate $`A` by $`Q\widetilde D R^\top` with

$$`\widetilde D=(SQ)^\dagger J(R^\top T)^\dagger.`

The two solves act on opposite sides. Implement the right solve by transposing the system. For initial widths $`\ell` and $`w`, the data summaries use $`m\ell+nw+su` real numbers. An individual entry update to the dense core can cost $`O(su)` operations. Independent sketches with different structure may reduce this cost, but the exact Gaussian expectation below requires justification for each replacement.

Complete $`Q` and $`R` to orthogonal matrices by adjoining $`Q_0` and $`R_0`. In the resulting coordinates write

$$`[Q,Q_0]^\top A[R,R_0] =\begin{bmatrix}D&B_{12}\\ B_{21}&B_{22}\end{bmatrix}.`

The optimal unrestricted core for Frobenius error is $`D`. The squared error remaining with this core is

$$`L=\|B_{12}\|_F^2+\|B_{21}\|_F^2+ \|B_{22}\|_F^2.`

The lower-right block corresponds to a direction missed by both ranges. Simply adding the two one-sided projection errors counts it twice.

*Theorem 16.3.* Condition on $`A,Q,R`. For $`s>r+1` and $`u>t+1`, put $`\alpha=r/(s-r-1)` and $`\zeta=t/(u-t-1)`. Then

$$`\begin{aligned} \mathbb E\|A-Q\widetilde D R^\top\|_F^2 &=L+\alpha\|B_{21}\|_F^2\\ &\quad+\zeta\|B_{12}\|_F^2\\ &\quad+\alpha\zeta\|B_{22}\|_F^2 . \end{aligned}`

*Proof.* Set $`F=(SQ)^\dagger SQ_0` and $`H=R_0^\top T(R^\top T)^\dagger`. Multiplying in the orthogonal coordinates shows

$$`\widetilde D-D=F B_{21}+B_{12}H+F B_{22}H.`

The matrices $`F,H` are independent and centered. Proposition 16.1's calculation gives $`\mathbb E\|FB\|_F^2=\alpha\|B\|_F^2` for any fixed compatible $`B`. Transposition gives $`\mathbb E\|BH\|_F^2=\zeta\|B\|_F^2`. Thus the last term has expected squared norm $`\alpha\zeta\|B_{22}\|_F^2` by conditioning first on $`H`. Each cross inner product vanishes in expectation. For instance the first and third terms share $`F`, so condition on $`F` and average the single occurrence of $`H`. The second and third terms use the reverse conditioning. Orthogonality of the block coordinates adds $`L` to the expected squared core error.

One can convert this identity into a simple unconditional bound without assuming that the two projection errors are independent. The excess is at most $`\max(\alpha,\zeta,\alpha\zeta)L`. Bound the coefficients by substituting the initial widths for $`r,t`, assuming the resulting denominators are positive. Then bound $`L` by the sum of the two one-sided errors and use Theorem 14.3 twice. If $`w=\ell=k+p` and both worst-case coefficients are at most one, the resulting bound is $`4(1+k/(p-1))\tau_k^2`. The exact conditional expression also explains how to improve an asymmetric design. A large $`B_{21}` points to the need for more rows of $`S`, while enlarging $`T` only controls terms containing $`H`.

## Centering the data during a pass

In principal component analysis each measurement is a row of a matrix $`A` and the relevant matrix is often the centered version $`A_c=A-\mathbf1\mu^\top`. Here $`\mathbf1` is the vector of $`m` ones and $`\mu=A^\top\mathbf1/m` is the vector of feature means. A difficulty with an irreproducible stream is that $`\mu` is unknown until the final observation. All three sketches can nevertheless be corrected exactly. Maintain the uncentered sketches and a vector of column sums. At the end form

$$`\begin{aligned} Y_c&=Y-\mathbf1(\mu^\top\Omega),\\ X_c&=X-\mu(\mathbf1^\top\Psi),\\ J_c&=J-(S\mathbf1)(\mu^\top T). \end{aligned}`

For the two-measurement algorithm use $`W_c=W-(S\mathbf1)\mu^\top`. Each identity follows by expanding the linear measurement of $`A_c`. When an entire row arrives at once, the sum can be accumulated in the same pass with $`n` additional real numbers. With an entry correction at a known coordinate, change the corresponding column sum by that correction. The final row count $`m` must be defined by the observation design. An update count with repeated corrections cannot serve as a substitute for the number of data rows.

Suppose the measurements have the form $`A=\mathbf1 v^\top+E` where $`\mathbf1^\top E=0`. If $`\sqrt m\|v\|_2` is much larger than $`\|E\|_2`, a sketch trained on $`A` can concentrate on the mean direction. Centering the already computed low-rank factors may discard the entire leading direction without gaining a replacement. For a concrete example take two rows $`(M,1)` and $`(M,-1)` with $`M>1`. The columns are orthogonal and have lengths $`\sqrt2 M` and $`\sqrt2`. The best rank one fit retains the constant first column. Centering this fit gives the zero matrix. In contrast, correcting the measurements before fitting targets a centered matrix of rank one, which is recovered exactly almost surely by a Gaussian range sample of positive width and a full column rank regression solve.

There is still a numerical issue with large offsets. If $`M` is large enough that forming the original data has rounded away the variations, centering any sketch cannot restore them. When a reference offset is known in advance, first subtract it from incoming complete rows and maintain the means of the smaller differences. In exact arithmetic the corrected centered matrix is unchanged. In floating point this can make the final subtraction much less sensitive to roundoff.

The same principle applies to any known low-rank nuisance term $`UV^\top` fitted from separately accumulated sufficient statistics. Replace its three measurements by $`(U(V^\top\Omega),V(U^\top\Psi),(SU)(V^\top T))` and subtract them before orthogonalization. If the nuisance model itself is selected using these random maps, the centered target may depend on the maps. The conditional guarantees require independence to be checked again in that setting.

## Validation after the stream has vanished

For a separate check, maintain $`A\Phi` for a small independent Gaussian block $`\Phi`. After fitting the final factors, subtract their product with $`\Phi` to get an exact sample of the residual action. The spectral test of Chapter 13 applies conditional on the fitting sketches. For a Frobenius check with $`b_0` test columns, average the squared lengths. For residual $`D_0`, this has mean $`\|D_0\|_F^2` and variance $`2\sum_i\sigma_i(D_0)^4/b_0`, since rotation gives a weighted sum of independent squared Gaussian coordinates. Thus using more probes is especially useful if the residual consists mainly of one direction. Repeated selection using the validation probes makes the final residual dependent on them. Reserve a fresh summary for a final reported check or prove a simultaneous guarantee for a predetermined list.

## Exercises

*Exercise 16.1.* Let $`A=I_m` and take $`S=\Omega^\top` with $`\ell<m`. Determine $`\widetilde B` and explain why the conditional Gaussian calculation cannot be used.

*Hint.* Write a thin QR factorization of $`\Omega`.

*Solution 16.1.* Almost surely $`\Omega=QR` with $`R` invertible, and $`SQ=R^\top`, $`SA=R^\top Q^\top`. Consequently $`\widetilde B=Q^\top=B` exactly. The residual has squared Frobenius norm $`m-\ell` but $`S` annihilates the entire complement of $`Q`. Conditional on $`Q` the second block of $`S` is identically zero. It has neither the size distribution nor the independence structure used in the proof of Proposition 16.1. The example also lies outside the moment condition because $`s=r`.

*Exercise 16.2.* Construct a map $`S` with orthonormal $`SQ` but arbitrarily large reconstruction error for $`A=I_2`, $`Q=e_1` and any $`s\ge3`.

*Hint.* Choose the second column of $`S` parallel to its first.

*Solution 16.2.* Take $`S=[v,Mv]` with $`v` a unit vector in $`\mathbb R^s`. Then $`SQ=v` is perfectly conditioned, while $`\widetilde B=[1,M]`. The squared Frobenius error is $`1+M^2` although the best projection error is $`1`. Conditioning on the fitted subspace alone is insufficient. One must also control interference from its orthogonal complement.

*Exercise 16.3.* Assume $`r=t=10`, $`s=31`, $`u=51`. If $`\|B_{12}\|_F^2=8`, $`\|B_{21}\|_F^2=4` and $`\|B_{22}\|_F^2=16`, what is the expected squared error? Should one exchange the two sketch dimensions?

*Hint.* Interchanging $`\alpha` and $`\zeta` leaves their product invariant.

*Solution 16.3.* The coefficients are $`1/2` and $`1/4`. The error equals $`28+2+2+2=34`. Exchanging dimensions gives $`28+1+4+2=35`. The original design allocates more samples to the regression responsible for the larger of the two off-diagonal blocks. Its advantage is one unit at the same core storage cost.

*Exercise 16.4.* A stream is partitioned among workers. Which of the summaries can be merged by addition? Give a reason why independently computed local bases cannot in general be added to form the global basis.

*Hint.* Use two updates that cancel.

*Solution 16.4.* All products $`A\Omega`, $`A^\top\Psi`, $`SA`, $`SAT` and $`A\Phi` are linear in $`A` with fixed maps. The workers must agree on those maps and the coordinate system. Summing local summaries therefore gives exactly the global summaries in exact arithmetic. Take two workers with matrices $`A_1=-A_2` of rank one. Each may choose the same unit vector as a basis of its sampled range. The sum of bases is then nonzero although the global matrix is zero. Keeping the signs and amplitudes in the linear summaries before orthogonalization avoids this ambiguity.

# 17. Coordinates that survive compression

## Keeping measured columns

A singular vector of a document matrix can mix every document. If an analyst must inspect actual source records, an accurate subspace with an arbitrary orthonormal basis does not identify a short reading list. An interpolative decomposition, abbreviated ID, chooses columns $`C=A J` and a coefficient matrix $`T` such that

$$`A\approx CT,\qquad TJ=I .`

Here $`J=[e_{j_1},\ldots,e_{j_k}]` is a coordinate selection matrix with distinct indices. The identity requires each selected column to reproduce itself, down to its scale. It also fixes $`JT` as a projector onto the selected coordinate space. Usually this projector is oblique, which accounts for the sensitivity of interpolation. The coefficients may have negative signs. The model by itself imposes neither convexity nor a probabilistic interpretation on the reconstructed columns.

Start with an orthonormal basis $`V\in\mathbb R^{n\times k}` for a proposed right singular subspace. Put $`H=V^\top`. If $`HJ` is invertible, define

$$`T=(HJ)^{-1}H .`

Then $`T J=I` and $`HJT=H`. Every matrix $`DH` is exactly reproduced by interpolation using the indices in $`J`. For $`A=DH+E`, the reconstruction error is precisely $`E(I-JT)`. Even a superb subspace can yield a poor ID when $`HJ` is badly chosen.

*Example 17.1.* Let $`A` have rows $`(\eta,1)` and $`(\rho,0)`, with $`0<\eta,\rho<1`. Use the normalized first row for $`H` and regard the second as error. Selecting the first column gives $`T=(1,1/\eta)`, so the second column is predicted as $`(1,\rho/\eta)^\top`. Selecting the second gives $`T=(\eta,1)`, with absolute residual norm $`\rho`. The same rank one surrogate produces errors in ratio $`1/\eta`. The reconstruction error has amplified a small defect in the selected column.

## Volume controls all coefficients at once

*Proposition 17.2.* Choose $`J` maximizing $`|\det(HJ)|` over all selections of $`k` indices. Then every entry of $`T` has absolute value at most one. For $`a=2,F`,

$$`\|A-AJT\|_a \le \sqrt{1+k(n-k)}\ \|A-DH\|_a`

for every $`D\in\mathbb R^{m\times k}`.

*Proof.* A nonzero minor exists since $`H` has row rank $`k`. Cramer's rule expresses each coefficient for an unselected column as the signed ratio of a determinant with one column replaced to the chosen determinant. Its magnitude is at most one by maximality. Selected columns give the unit vectors.

Reorder coordinates so that $`J` selects the first $`k` positions. Write $`T=[I,T_0]`. Then

$$`I-JT=\begin{bmatrix}0&-T_0\\0&I\end{bmatrix}.`

When $`n>k`, the squared operator norm is $`1+\|T_0\|_2^2`, attained by taking zero input on the first $`k` coordinates and a leading right singular vector of $`T_0` on the rest. The squared Frobenius norm of $`T_0` is bounded by $`k(n-k)`. Applying the operator norm bound on the right of $`E` proves the claim for either norm. When $`n=k` the reconstruction is exact.

Taking $`H` from the leading right singular vectors and $`D=AH^\top` yields a deterministic multiple of the optimal error. More practically, compute $`H` as the leading $`k` right singular rows of $`B=Q^\top A` from Chapter 13. If $`B` has rank below $`k`, complete the right singular directions for positive singular values to an orthonormal family of size $`k` using vectors in the null space of $`B`. With this choice $`D=QBH^\top` satisfies $`DH=Q[B]_k` for the corresponding truncation. Thus Proposition 17.2 transfers any Frobenius bound on the randomized SVD to an ID, at the cost of its interpolation factor. Having selected the indices, one needs access to the original columns. An entry stream summarized by the sketches in Chapter 16 may no longer supply them. This is a meaningful difference between identifying indices and recovering the associated columns.

Exact volume maximization can require searching $`\binom nk` candidates. A weaker certificate costs less to check. Start from any nonsingular selection and compute $`T` by solving a linear system. If a coefficient has absolute value greater than a threshold $`f>1`, exchange the corresponding selected column for that unselected one. Cramer's rule shows the absolute determinant increases by a factor above $`f`. Since $`HH^\top=I`, every selected submatrix is a contraction, with determinant magnitude at most one. Starting at volume $`v_0>0` the number of successful exchanges is bounded by $`\log(1/v_0)/\log f`. The final error factor is $`\sqrt{1+f^2 k(n-k)}`. A deliberately poor initial minor can make this bound weak. Pivoted QR gives a practical initial choice, and the coefficient check is the certificate in this argument. Recomputing by dense solves costs $`O(k^3+k^2n)` per check. See \[C-HMT, §§3 and 5\] for related rank-revealing factorizations.

## Extending the selection to rows

Write $`R=I_0^\top A`, where $`I_0` selects rows. If $`\operatorname{rank}(A)=k` and the square intersection $`W=I_0^\top A J` of size $`k` is nonsingular, then

$$`A=CW^{-1}R .`

Indeed $`C` has $`k` independent columns, spanning the whole range, so $`A=CT` for unique coefficients. Restricting to the selected rows gives $`R=WT`. This exact identity motivates a skeleton approximation when $`A` has a small tail. Nonsingularity alone gives no stability guarantee beyond the exact rank case. In

$$`A=\begin{bmatrix}\eta&1\\1&1\end{bmatrix}`

use the first column and row. The crossing is $`\eta`, and the prediction in the lower-right corner is $`1/\eta`. As $`\eta\downarrow0` the optimal rank one error stays bounded while the skeleton error diverges.

A CUR decomposition uses a core $`U` between measured columns and measured rows. The letter $`U` in this section denotes coefficients and need not be orthogonal. Allow $`C` to have $`c` columns and $`R` to have $`b` rows, including redundant ones. For fixed $`C,R` the best Frobenius fit has a convenient canonical core.

*Theorem 17.3.* Let $`P_C=CC^\dagger` and $`P_R=R^\dagger R`. The matrix $`U_*=C^\dagger A R^\dagger` satisfies

$$`\begin{aligned} C U_* R &=P_C A P_R,\\ \|A-C U_* R\|_F^2 &=\|(I-P_C)A\|_F^2\\ &\quad+\|P_C A(I-P_R)\|_F^2. \end{aligned}`

It minimizes $`\|A-CUR\|_F` over $`c\times b` matrices $`U`. The fitted matrix is unique, even when the core is not.

*Proof.* The displayed product follows from associativity. For a general core split the error into the two residuals displayed above and $`P_C A P_R-CUR`. The first has columns orthogonal to those of both other terms. The second has rows orthogonal to those of the last. Squaring and summing entries adds the three squared norms. The final summand can be made zero by $`U_*`, proving all claims.

Computing this core can require reading all of $`A`. Using thin orthonormal bases for the columns of $`C` and $`R^\top`, the only substantial data product is the reduced core between those bases. A streaming variant can use Theorem 16.3 provided the bases and selected columns and rows are available independently of the core sketches. In particular, the inverse of the crossing uses much less information and solves a different problem.

## A relative guarantee using additional coordinates

A deterministic ID with exactly $`k` columns may amplify errors by a dimension-dependent factor. One way to improve the guarantee is to permit redundant coordinates and optimize the core. We give a direct proof with deliberately simple second moments. The sharper leverage procedures in \[C-CUR, §§4–5\] are important when the sample budgets from this elementary argument are excessive.

Let $`V` be an exact leading right singular basis of size $`k`, and put $`E=A(I-VV^\top)`. Let $`v_i=V^\top e_i` and $`p_i=\|v_i\|_2^2/k`. Draw $`c` independent indices with replacement using these probabilities. Put $`e_i/\sqrt{cp_i}` in each sampled column of $`\Omega`. Coordinates of probability zero are omitted. We use two statistics

$$`G=V^\top\Omega\Omega^\top V,\qquad H=E\Omega\Omega^\top V .`

The first has mean $`I`, the second mean zero because $`EV=0`. A single draw contributes the random matrix $`v_i v_i^\top/p_i` to the average for $`G`. Its squared Frobenius norm is exactly $`k^2`. The centered squared expectation subtracts the squared norm $`k` of the mean. For $`H`, one draw contributes $`(Ee_i)v_i^\top/p_i`, whose squared norm has expectation at most $`k\|E\|_F^2`. Summing over only the positive probabilities accounts for the possible inequality. Independence eliminates cross terms, giving

$$`\begin{aligned} \mathbb E\|G-I\|_F^2&=(k^2-k)/c,\\ \mathbb E\|H\|_F^2&\le k\tau_k^2/c . \end{aligned}`

If $`\|G-I\|_2\le1/2`, the inverse has norm at most two. A rank-at-most-$`k` witness in the span of $`C=A\Omega` is

$$`A\Omega\Omega^\top V G^{-1}V^\top =AVV^\top + H G^{-1}V^\top .`

Its squared Frobenius error is $`\tau_k^2+\|HG^{-1}\|_F^2` by row orthogonality. Consequently for any $`a>0`,

$$`\begin{aligned} \|(I-P_C)A\|_F^2&\le(1+a)\tau_k^2 \end{aligned}`

except with probability at most $`4(k^2-k+k/a)/c`. This follows by Markov's inequality applied separately to the two squared norms, with thresholds $`1/4` and $`a\tau_k^2/4`, and a union bound. If $`\tau_k=0` the second statistic vanishes identically and only the first event is needed. Rescaling and repeated copies of selected columns do not change their span.

It is tempting to sample rows independently by the original leading left leverage scores and add two relative estimates. This would count the optimal tail twice. Instead choose the row probabilities *after* finding $`C`. Let $`Q` be an orthonormal basis for $`C`, of width $`r>0`. Apply the same calculation to $`A^\top` with $`V` replaced by $`Q`. No part of the calculation beyond identification of $`\tau_k` used optimality of $`V`. In this application the residual squared norm is

$$`L_C=\|(I-P_C)A\|_F^2.`

Draw $`b` rows from the leverage distribution of $`Q` and put them in $`R` with the usual rescaling. The transposed witness has rows in the row space of $`R` and columns in the space of $`Q`, hence equals $`CUR` for some $`U`. Theorem 17.3 therefore gives

$$`\|A-CU_*R\|_F^2\le (1+a)L_C`

except with conditional probability at most $`4(r^2-r+r/a)/b`. When $`r=0` the fitted matrix is zero and this last inequality holds directly. Choose $`c` and then $`b` so the respective failure bounds are at most $`\delta/2`. With probability at least $`1-\delta`, the final Frobenius norm is at most $`(1+a)\tau_k`. The proof is conditional, so choosing $`b` based on the observed $`r` is allowed.

There are two qualifications. The CUR fit can have rank larger than $`k`. Its comparison is with an optimal matrix of rank $`k`, and the extra sampled coordinates pay for retaining original data. Also, the first sampling rule assumes access to a leading right space. With an approximate orthonormal basis from a randomized SVD the proof goes through with $`\|A(I-VV^\top)\|_F` in place of $`\tau_k`. The new reference error is at most the error of the approximate SVD whose right basis is $`V`. Condition on this preliminary computation before drawing the sampling indices. None of these observations makes exact leverage scores free.

## Exercises

*Exercise 17.1.* Let $`H` be the normalized row $`(1,1,\ldots,1)`, with $`n>1`. Show that the operator norm estimate for $`I-JT` in Proposition 17.2 is attained. Construct a one-row perturbation attaining the corresponding error amplification.

*Hint.* Use the image of a unit vector with equal entries on the unselected coordinates.

*Solution 17.1.* Select the first coordinate. The row $`T_0` consists entirely of ones and has norm $`\sqrt{n-1}`. Thus $`\|I-JT\|_2=\sqrt n`. For $`x=(0,1,\ldots,1)^\top/\sqrt{n-1}` the image $`y=(I-JT)x` has first coordinate $`-\sqrt{n-1}` and remaining coordinates $`1/\sqrt{n-1}`. The row $`E=y^\top/\sqrt n` has unit norm and satisfies $`E(I-JT)x=\sqrt n`. Since the coordinates of $`y` sum to zero, $`EH^\top=0` as well.

*Exercise 17.2.* For the unstable skeleton example take $`\eta\downarrow0`. Compute the limiting best CUR fit using the same column and row. Find its error relative to the optimal rank one Frobenius error of the limiting matrix.

*Hint.* Both selected vectors converge to $`e_2`.

*Solution 17.2.* The limiting product is $`e_2e_2^\top A e_2e_2^\top=e_2e_2^\top`. The off-diagonal entries contribute squared residual $`2`. The eigenvalues of the limiting symmetric matrix solve $`x^2-x-1=0`, so the smaller singular value is $`(\sqrt5-1)/2`. The error ratio is $`2\sqrt2/(\sqrt5-1)`, finite despite the divergence of the crossing inverse. Continuity follows here because each selected vector has norm bounded away from zero.

*Exercise 17.3.* In the leverage argument suppose probabilities $`q_i` satisfy $`q_i\ge\gamma p_i` for some $`0<\gamma\le1`. Determine a valid failure bound, accounting for coordinates with $`p_i=0`.

*Hint.* Keep the matrix averages unbiased by using $`q_i` in every denominator.

*Solution 17.3.* A zero $`p_i` means $`v_i=0`, so its contribution to either mean is zero regardless of whether it is sampled. The first uncentered second moment is $`\sum_{q_i>0}\|v_i\|_2^4/q_i\le k^2/\gamma`. The second is at most $`k\tau_k^2/\gamma`. Subtract the same squared mean $`k` in the first case and divide by $`c`. The union bound becomes $`4(k^2/\gamma-k+k/(a\gamma))/c`.

*Exercise 17.4.* Suppose $`C` has $`c` columns and rank $`r<c`. Exhibit two different optimal cores when $`R` has at least one row, and explain why this ambiguity cannot affect the projected fit.

*Hint.* Choose a coefficient vector in the null space of $`C`.

*Solution 17.4.* Choose $`x\ne0` with $`Cx=0` and any nonzero vector $`y` of length equal to the row count of $`R`. Both $`U_*` and $`U_*+xy^\top` give the product $`CU_*R` because the added term contributes $`(Cx)y^\top R=0`. The orthogonal error decomposition in Theorem 17.3 forces all optimal products to equal $`P_CAP_R`, regardless of the number of distinct coefficient representations.

# 18. Positive matrices and Nyström approximation

Several low-rank designs now compete for our attention. A direct range approximation is attractive when both forward and adjoint products are available. A two-sided sketch offers coefficients when the stream disappears. Selecting data columns gives interpretability and can reduce the cost of querying entries. For positive semidefinite matrices a single design combines several of these advantages. The crucial point is to match the error metric to the next operation. A variance summary and a regularized solve ask different questions of the same matrix. We will derive one guarantee for each from the geometry of a single projector.

## A crossing with a sign guarantee

For a kernel function $`\kappa` evaluated at inputs $`x_1,\ldots,x_n`, the matrix $`K_{ij}=\kappa(x_i,x_j)` is symmetric positive semidefinite when $`\kappa` is a positive semidefinite kernel. The matrix may be dense although each entry is cheap to evaluate. Replacing it by a general low-rank fit can lose symmetry or introduce negative quadratic forms. This matters when the next operation is a regularized linear solve.

Let $`K` now be any real symmetric positive semidefinite $`n\times n` matrix, and let $`\Omega` be $`n\times\ell`. The Nyström approximation is

$$`N=K\Omega(\Omega^\top K\Omega)^\dagger \Omega^\top K .`

For coordinate columns in $`\Omega`, only the selected kernel columns and their crossing are required. The selected observations are called landmarks. A dense Gaussian $`\Omega` is also possible when the operation available is multiplication by $`K`. These access models have different costs even at the same width.

*Proposition 18.1.* Put $`B=K^{1/2}`, the positive semidefinite square root, and let $`P` project orthogonally onto the range of $`B\Omega`. Then

$$`N=BPB,\qquad 0\preceq N\preceq K.`

Moreover $`N\Omega=K\Omega`, and

$$`\begin{aligned} \|K-N\|_2&=\|(I-P)B\|_2^2,\\ \operatorname{tr}(K-N)&=\|(I-P)B\|_F^2 . \end{aligned}`

*Proof.* For any rectangular $`F` the matrix $`F(F^\top F)^\dagger F^\top` is the orthogonal projector onto its column space. To see this, insert a thin SVD restricted to positive singular values. The inner inverse contributes reciprocal squared singular values that cancel the two outer singular factors. For $`F=B\Omega`, multiplying this projector on both sides by $`B` gives the formula for $`N`. The equality $`PF=F` proves interpolation. The residual $`B(I-P)B` is the Gram matrix of $`(I-P)B`, because the complementary projector is symmetric and idempotent. Both norm identities and the semidefinite ordering follow.

Even if the crossing is singular, the approximation is well defined. Rescaling selected columns by nonzero scalars, repeating them, or making any transformation that preserves the range of $`B\Omega` leaves $`N` unchanged. Enlarging that range can only increase $`N` in semidefinite order and decrease its trace error. No computation of $`B` is required. The square root is a proof device that gives a geometric interpretation to a formula evaluated from $`K\Omega`.

## An exact fixed-rank trace comparison

Write $`\lambda_1\ge\cdots\ge\lambda_n\ge0` for the eigenvalues of $`K`. For positive semidefinite residuals the nuclear norm equals the trace. The optimal unrestricted rank-$`k` nuclear error is $`\sum_{j>k}\lambda_j`. Consider $`N_k=[N]_k` obtained by retaining the largest $`k` eigenvalues of the approximation. This truncation still obeys $`0\preceq N_k\preceq K`, though it may lose interpolation.

*Theorem 18.2.* For a standard Gaussian $`\Omega` of width $`\ell=k+p\le n` and $`p\ge2`,

$$`\mathbb E\|K-N_k\|_* \le\left(1+\frac{k}{p-1}\right) \sum_{j>k}\lambda_j .`

*Proof.* Take $`Q` an orthonormal basis for $`B\Omega` and let $`D=Q^\top B`. Then $`N=D^\top D` and its nonzero eigenvalues are the squared singular values of $`D`. Thus

$$`\begin{aligned} \operatorname{tr}(K-N_k) &=\|B\|_F^2-\|[D]_k\|_F^2\\ &=\|B-Q[D]_k\|_F^2 . \end{aligned}`

For the last equality, decompose $`B` into its projection and orthogonal residual, then use the singular value decomposition of $`D` to split the captured and discarded energy. Apply Theorem 14.3 to the matrix $`B`, whose squared singular values are exactly $`\lambda_j`. This proves the claim, a fixed-rank estimate of the type in \[C-PSD, Theorem 4.1\].

The expectation controls a trace loss. It need not give a small relative spectral error when many tiny eigenvalues contribute to the trace. Conversely, if the goal is an estimate of total variance, spectral accuracy alone can be misleading. For $`K=I_n` any rank-$`\ell` orthogonal projector with $`\ell<n` leaves spectral error one and trace error $`n-\ell`. Truncating the projector to rank $`k` gives exactly the optimal nuclear error, even when nearly all of the variance remains unrepresented.

## Constructing factors numerically

Compute $`Y=K\Omega` and form the small symmetric matrix $`W=\Omega^\top Y`. For a positive definite crossing write $`W=LL^\top` with $`L` lower triangular. Solve $`LF^\top=Y^\top` for $`F`. Then $`N=FF^\top`, so a thin SVD of $`F` yields the eigenvectors and square roots of positive eigenvalues of $`N`. One can also obtain these factors by a thin QR of $`F` followed by a small SVD. These operations cost $`O(n\ell^2+\ell^3)` after forming $`Y`, with $`O(n\ell+\ell^2)` storage.

A singular or numerically dubious crossing requires care. Symmetrize the computed crossing, diagonalize it and keep only eigenvalues above an explicit positive tolerance. With retained eigenvectors $`Z` and eigenvalues $`\Lambda` use $`F=YZ\Lambda^{-1/2}`. In exact arithmetic this is Nyström with test matrix $`\Omega Z`. The tolerance therefore discards directions before forming the final approximation, and the Gaussian theorem for the original width does not automatically describe the result. Clipping a substantial negative eigenvalue can conceal a kernel or data error. Compare its magnitude to a rounding model and check symmetry before accepting a clipped factor. The crossing has the squared conditioning of $`B\Omega` when it has full column rank. Forming explicit reciprocals of its smallest values is particularly dangerous.

## Ridge scores locate informative landmarks

Fix a scale $`\lambda>0` and define

$$`\begin{aligned} Z&=(K+\lambda I)^{-1/2}B,\\ l_i&=\|Ze_i\|_2^2,\\ d_\lambda&=\sum_i l_i =\sum_j\frac{\lambda_j}{\lambda_j+\lambda}. \end{aligned}`

The scores are diagonal entries of $`K(K+\lambda I)^{-1}`. The effective dimension $`d_\lambda` counts an eigenvalue far above $`\lambda` almost fully and an eigenvalue far below it approximately in proportion to its size. When $`d_\lambda=0` the input is zero. Otherwise sample coordinates independently with probabilities $`p_i=l_i/d_\lambda` and standard inverse square root rescaling.

*Lemma 18.3.* If the coordinate sketch obeys

$$`\|Z\Omega\Omega^\top Z^\top-ZZ^\top\|_2 \le \tfrac12 ,`

then $`0\preceq K-N\preceq\lambda I`.

*Proof.* The lower half of the norm inequality, conjugated by $`(K+\lambda I)^{1/2}`, gives

$$`B\Omega\Omega^\top B \succeq \tfrac12(K-\lambda I).`

For every $`x` orthogonal to $`B\Omega` the left quadratic form is zero. Therefore $`x^\top Kx\le\lambda\|x\|_2^2` on that complement. Maximizing on its unit sphere yields $`\|B(I-P)\|_2^2\le\lambda`. The norm of a transpose is unchanged, so Proposition 18.1 proves the claim. If the complement is trivial the residual is zero.

A direct second moment bound illustrates why the effective dimension occurs. One sampled outer product before averaging is $`(Ze_i)(Ze_i)^\top/p_i`. Its Frobenius norm equals $`d_\lambda` for every positive probability coordinate. Its mean is $`ZZ^\top`. For $`\ell` samples the mean squared Frobenius deviation is

$$`\frac{d_\lambda^2-\|ZZ^\top\|_F^2}{\ell}.`

Thus $`\ell\ge4d_\lambda^2/\delta` suffices for the lemma with probability at least $`1-\delta`. This standalone argument is quadratic in effective dimension. It also appears to require diagonal entries of a large inverse, an unsatisfactory prerequisite for a kernel approximation.

*Theorem 18.4 (imported recursive landmark bound).* For $`0<\delta<3/32`, the recursive ridge sampling algorithm of \[C-Nys, Algorithm 2 and Theorem 8\], run with internal failure parameter $`\delta/3`, obtains with probability at least $`1-\delta` a Nyström approximation satisfying

$$`0\preceq K-N\preceq\lambda I .`

The landmark count is bounded by

$$`s_{\max}=384(d_\lambda+1) \log\frac{3(d_\lambda+1)}{\delta}.`

The paper gives $`O(ns_{\max})` kernel evaluations and $`O(ns_{\max}^2)` additional work. The additive one in this explicit bound allows for small subproblems on which the algorithm keeps every point.

To get the stated spectral guarantee from the source, take the factor $`B=K^{1/2}` in its equation (14). That equation puts $`B\Omega\Omega^\top B+\lambda I` between $`1/2` and $`3/2` times $`K+\lambda I` in semidefinite order. Conjugate by $`(K+\lambda I)^{-1/2}` and subtract the identity. The result is precisely the hypothesis of Lemma 18.3. The internal parameter lies below $`1/32`, as required in the recursive theorem.

The method recursively reduces the data set, obtains upper estimates of scores and uses them to sample from the larger level. Those estimates and the concentration argument are essential to the improved result. If $`d_\lambda<1/2`, the largest term of the effective dimension implies $`\lambda_1<\lambda`, so the zero approximation already suffices.

*Example 18.5.* A kernel matrix has one exceptional point and $`n-1` identical points with features orthogonal to the exceptional feature. Normalize the features to unit length. In suitable order the matrix is the direct sum of the scalar $`1` and the all-ones matrix of size $`n-1`. Its positive eigenvalues are $`1` and $`n-1`. The exceptional ridge score is $`1/(1+\lambda)` and every other score is $`1/(n-1+\lambda)`. For $`0<\lambda\ll1`, the exceptional point therefore receives nearly half the sampling mass. Uniform independent sampling misses it with probability $`(1-1/n)^\ell`, leaving a residual eigenvalue of one. Once one point of each kind is selected, the square-root range is complete and the approximation is exact. This calculation explains why a low effective dimension by itself cannot justify uniform sampling.

## Translating error to a downstream solve

For a regularization level $`\mu>0` define $`H_K=K(K+\mu I)^{-1}` and define $`H_N` similarly. The fitted vectors at the training points for the two kernels are $`H_Ky` and $`H_Ny`. Suppose the landmark guarantee is $`0\preceq K-N\preceq\lambda I`. Since inversion reverses the positive definite order,

$$`\begin{aligned} H_K-H_N &=\mu\big((N+\mu I)^{-1}\\ &\qquad -(K+\mu I)^{-1}\big) \succeq0 . \end{aligned}`

An upper bound follows by replacing $`K` in the last inverse by $`N+\lambda I`. The resulting difference is a function of $`N`, with eigenvalues at $`t\ge0` given by

$$`\frac{\mu\lambda}{(t+\mu)(t+\mu+\lambda)} \le\frac{\lambda}{\mu+\lambda}.`

Consequently the change in fitted values has norm at most $`\lambda\|y\|_2/(\mu+\lambda)`. The derivation uses ordering before diagonalization. It does not assume that $`K` commutes with $`N`. To make the bound at most $`\varepsilon\|y\|_2` with $`0<\varepsilon<1`, choose $`\lambda\le\mu\varepsilon/(1-\varepsilon)`. Asking for greater accuracy increases $`d_\lambda`, connecting the landmark budget directly to the task. This is an absolute perturbation statement about fitted values on the training design. Out-of-sample risk requires additional arguments.

## Exercises

*Exercise 18.1.* Let $`K` have diagonal entries one and off-diagonal entries $`\rho` in dimension two, with $`|\rho|\le1`. Use the first index as a landmark. Compute the residual and compare its spectral norm with the best rank one error.

*Hint.* The crossing has a single entry.

*Solution 18.1.* The fitted matrix is the outer product of $`(1,\rho)^\top` with itself. The residual is diagonal with entries $`0` and $`1-\rho^2`. Since the eigenvalues of $`K` are $`1\pm\rho`, the optimum is $`1-|\rho|`. For $`|\rho|<1` the ratio is $`1+|\rho|`. At the endpoints both errors vanish and the ratio is undefined. The approximation interpolates the landmark for every admissible $`\rho`.

*Exercise 18.2.* For a diagonal kernel with distinct positive entries, characterize the landmark sets satisfying the additive spectral guarantee at a given $`\lambda`. Does truncation of the Nyström approximation always preserve this guarantee?

*Hint.* Identify the support of the square-root range.

*Solution 18.2.* The square-root range is the span of selected coordinate vectors. The approximation keeps the corresponding diagonal entries and zeros the rest. Every entry strictly larger than $`\lambda` must therefore be selected, and these selections suffice. If the truncation rank is below the count of those entries, some required entry is dropped and the guarantee fails. If the rank is at least that count, truncating a successful diagonal approximation to its largest values retains every required entry.

*Exercise 18.3.* Derive an inverse application formula for $`N+\mu I` using $`N=FF^\top` with $`F` of width $`r`. Give the setup and per-vector work for dense factors.

*Hint.* Seek the answer in the form $`\mu^{-1}(y-Fz)`.

*Solution 18.3.* Solve $`(\mu I+F^\top F)z=F^\top y`. Multiplying $`\mu^{-1}(y-Fz)` by $`\mu I+FF^\top` gives $`y` plus $`\mu^{-1}F(F^\top y-F^\top Fz-\mu z)=0` as the correction. Forming the Gram matrix and its Cholesky factor costs $`O(nr^2+r^3)`. Each new right side costs $`O(nr+r^2)` for the two factor products and the triangular solves.

*Exercise 18.4.* Prove sharpness of the bound on fitted values using an actual Nyström approximation with one nonempty landmark. Can the fitted-value difference be small while its ratio to the exact fitted norm is one?

*Hint.* Leave an eigenvalue equal to the tolerance unsampled.

*Solution 18.4.* Use $`K=\operatorname{diag}(2\lambda,\lambda)`, select the first coordinate and take $`y=e_2`. Then $`N=\operatorname{diag}(2\lambda,0)` and $`H_Ny=0`, while $`H_Ky=\lambda e_2/(\mu+\lambda)`. Equality holds in the absolute estimate. As $`\lambda/\mu` tends to zero this error tends to zero, yet it equals the entire exact fitted norm for every $`\lambda>0`.

# 19. The information in a quadratic form

A matrix is stored behind a routine. Each call accepts a vector $`x` and returns $`Ax`. A colleague wants the sum of the diagonal entries. One strategy sends the standard basis through the routine, reading a single output coordinate after each call. It is exact and discards almost everything it paid to compute. Is there a vector for which every output coordinate contributes useful information?

Begin with two coordinates. Choose independent signs $`z_1,z_2` and a symmetric matrix with diagonal $`a,d` and off-diagonal $`b`. Then

$$`z^\top A z = a+d+2b z_1 z_2.`

The answer has only two possible values. Both have the correct diagonal contribution. The entire error comes from a cross term. Flipping just the second sign and averaging the two answers would eliminate it. In higher dimensions the question becomes how to eliminate many cross terms with few queries.

## Isotropy and the target

Throughout this chapter $`A` is a fixed real square matrix of order $`n`. Call a random vector $`z` isotropic in second moment when $`\mathbb E zz^\top=I`. Centering is unnecessary for the following identity. If the vector has mean $`\mu`, its second moment is its covariance plus $`\mu\mu^\top`.

*Proposition 19.1.* For independent isotropic probes $`z_1,\ldots,z_s`, define

$$`T_s(A)=\frac{1}{s}\sum_{j=1}^s z_j^\top A z_j.`

Then $`\mathbb E T_s(A)=\operatorname{tr} A`. Replacing $`A` by $`B=(A+A^\top)/2` changes no sample.

*Proof.* Write the scalar as the trace of $`Azz^\top` and move expectation through the finite sum on the diagonal. The skew part contributes a scalar equal to its own negative on transposition. Independence is unnecessary here. It will allow us to add variances.

With Gaussian probes write $`B=U\Lambda U^\top`. Orthogonal invariance gives an exact distributional representation

$$`sT_s(A)\ \sim\ \sum_{i=1}^n \lambda_i X_i, \qquad X_i\sim\chi^2_s`

with independent $`X_i`. In particular the variance is $`2\|B\|_F^2/s`. This representation applies to negative eigenvalues as well. To draw the probes from a coordinate distribution we need a different calculation.

## The fourth moment decides

*Theorem 19.2.* Suppose each probe has independent, identically distributed, centered coordinates of variance one and finite fourth moment $`\mu_4`. Let $`D` be the diagonal matrix with the same diagonal as $`B`. For independent copies,

$$`\begin{aligned} s\,\operatorname{Var} T_s(A) ={}&(\mu_4-1)\|D\|_F^2\\ &+2\|B-D\|_F^2 . \end{aligned}`

*Proof.* Subtract the trace from one observation. The centered variable is the sum of

$$`\sum_i b_{ii}(z_i^2-1) \quad\text{and}\quad 2\sum_{i<j} b_{ij}z_i z_j.`

Distinct diagonal summands are independent. A product of two distinct unordered off-diagonal pairs contains a coordinate appearing once. Its expectation vanishes by independence and centering, even if the pairs share their other endpoint. A product of a diagonal and an off-diagonal term also has a singleton. Only the individual squares survive. They contribute $`(\mu_4-1)b_{ii}^2` and $`4b_{ij}^2` for $`i<j`. Combine them and divide by $`s`.

For uniform independent signs, often called Rademacher probes, $`D` drops out of the variance. Since $`\mathbb E(z_i^2-1)^2\ge0`, no distribution satisfying these coordinate hypotheses has smaller variance for any fixed matrix. Equality in the fourth-moment inequality requires $`|z_i|=1` almost surely, which forces fair signs by centering. The conclusion concerns a particular class of probe laws. It gives no comparison with dependent probes designed using the matrix.

*Example 19.3.* Take $`A=vv^\top` for a unit vector $`v`. A single sign probe has variance

$$`2\left(1-\sum_i v_i^4\right).`

A coordinate vector gives zero. The flat vector with every entry $`1/\sqrt n` gives $`2(1-1/n)`. These matrices have identical eigenvalues. A description of sign-probe performance based solely on a spectral decay curve misses this distinction. In contrast the Gaussian variance is two in either basis.

## Additive error and relative error

A useful bound for positive semidefinite $`A\ne0` follows from $`\sum_i\lambda_i^2\le(\sum_i\lambda_i)^2`. Chebyshev's inequality yields for either Gaussian or sign probes

$$`\mathbb P\{|T_s-\operatorname{tr} A| \ge \epsilon\operatorname{tr} A\} \le \frac{2}{s\epsilon^2 r_{\mathrm{eff}}},`

where $`r_{\mathrm{eff}}=(\operatorname{tr} A)^2/\|A\|_F^2` in this formula. This participation ratio ranges from one to the rank by Cauchy–Schwarz. Other chapters use different notions of effective dimension. The formula, rather than the name, specifies the quantity.

Divide the samples into an odd number $`g` of independent groups of size $`b=\lceil8/\epsilon^2\rceil`. Each group mean fails the relative test with probability at most $`1/4`. If the median fails, at least half of the groups failed. Hoeffding's inequality for indicators bounds that event by $`\exp(-g/8)`. This elementary confidence amplification needs no tail assumptions beyond the second moment of the measured scalar. Its median need not be unbiased.

For an indefinite matrix cancellation can make relative error meaningless. Take $`B` with diagonal zero and both off-diagonal entries one in dimension two. Its trace is zero. An odd number of sign probes gives a nonzero sample mean with probability one. The estimate remains unbiased. In such problems state an additive tolerance in the units of the application, or normalize by a positive reference quantity known independently of the unknown trace. See \[D-CK\] for sharper bounds that retain the scale of the off-diagonal part.

## A Gaussian confidence inequality

A short moment-generating calculation exposes two different scales. Put $`F=\|B\|_F` and $`L=\|B\|_2`. When $`L=0` there is no error. Otherwise for $`0<t<s/(2L)` the centered average $`W=T_s-\operatorname{tr}B` satisfies

$$`\log\mathbb E e^{tW} \le\frac{t^2F^2/s}{1-2tL/s}.`

Indeed the contribution of eigenvalue $`\lambda` is

$$`\frac{s}{2}\{-\log(1-x)-x\}, \qquad x=2t\lambda/s.`

For $`|x|<1`, the power series beginning at order two is at most $`x^2/(2(1-|x|))`. Summing gives the claim. Changing $`B` to $`-B` supplies the lower tail.

*Corollary 19.4.* With probability at least $`1-2e^{-u}` for $`u>0`,

$$`|W|\le2F\sqrt{u/s}+2Lu/s.`

*Proof.* Set $`a=F/\sqrt{s}` and $`c=2L/s`. Markov's inequality at $`t=\sqrt u/(a+c\sqrt u)` gives exponent at most

$$`-t(2a\sqrt u+cu)+a^2t^2/(1-ct)=-u.`

Take the union of the two tail events. The expression separates a root-mean-square term from a large-deviation term controlled by the largest absolute eigenvalue.

There is a practical limitation. This formula uses norms of a matrix available only by products. For positive semidefinite input one may bound both by the trace to design a relative-error budget in advance. For a general matrix, plugging noisy norm estimates into the formula requires a joint confidence calculation.

## Recovering the whole diagonal

The product routine returns more than a scalar. For a sign probe form the coordinatewise product $`d=z\odot Az`. Its $`i`th entry has mean $`a_{ii}` and centered value $`\sum_{j\ne i}a_{ij}z_i z_j`. Squaring gives variance $`\sum_{j\ne i}a_{ij}^2`. The mean squared Euclidean error after $`s` independent probes is thus $`\sum_{i\ne j}a_{ij}^2/s`, also for nonsymmetric $`A`.

Summing the coordinate variances does not give the variance of the sum. Coordinates $`i` and $`j` share a product $`z_i z_j` whose coefficients give covariance $`a_{ij}a_{ji}`. For a symmetric matrix the covariances double the total variance. For a skew matrix they cancel it. The trace estimator can be perfect while the diagonal estimator fluctuates strongly.

A diagonal observation is useful in a least-squares problem. With full-column-rank design $`M`, the leverage scores are the diagonal of the projection onto its column space. A routine that multiplies by this projector permits the same estimator without explicitly storing a basis. The variance at coordinate $`i` is $`\ell_i-\ell_i^2` for one probe by idempotence. Small leverage therefore implies a small absolute variance and can still imply poor relative accuracy. A sampling distribution that must dominate all the true scores needs additional safeguards.

*Figure 19. What the diagonal removes.*

For a rank-one projector onto $`(\cos\theta,\sin\theta)` the one-probe sign variance is $`\sin^2(2\theta)`. The Gaussian variance stays at two. The horizontal axis rotates the projector through a right angle.

## Problems on probes

*Exercise 19.1.* For a symmetric matrix prove that evaluating all columns of an unnormalized Hadamard matrix as probes recovers the trace exactly. State what probabilistic property of the usual estimator this construction gives up.

*Hint.* Sum the outer products before taking the trace.

*Solution 19.1.* Let $`H` have sign entries with $`HH^\top=nI`. The average of the $`n` probe outer products is exactly $`I`, so the average of the quadratic forms is $`\operatorname{tr}A`. Sampling the columns in random order retains exactness but destroys independence. In fact the all-column identity works for every square matrix. It uses $`n` products, as does the standard basis.

*Exercise 19.2.* For a rank-one matrix $`vv^\top` with $`v=(1,1)^\top/\sqrt2`, find the exact probability that $`T_s` with sign probes equals its target.

*Hint.* The observation has values zero and two.

*Solution 19.2.* A sample equals two if the two signs agree. Thus $`sT_s/2` is binomial with parameters $`s,1/2`. The desired probability is zero for odd $`s` and $`\binom{s}{s/2}2^{-s}` for even $`s`. The variance is $`1/s`, in agreement with Theorem 19.2. Convergence in probability to one does not force a positive limiting probability of exact equality.

*Exercise 19.3.* A diagonal matrix has equally many entries $`+1` and $`-1`. Compare the variance before and after applying the same orthogonal two-by-two Hadamard rotation to disjoint opposite-sign pairs.

*Hint.* Each rotated pair gives a swap matrix, up to signs.

*Solution 19.3.* Initially the sign estimator is exact. The transformed matrix has zero diagonal and Frobenius norm squared $`n`, giving variance $`2n/s`. For Gaussian probes the variance is $`2n/s` in both bases. A change of basis can hurt even if computing it costs almost nothing.

*Exercise 19.4.* Let the sign probe be multiplied by a fixed matrix $`M`, so the routine sees $`Mz`. What is the target of the scalar estimator formed with this new vector on both sides? Give a sufficient condition for retaining the trace for every symmetric input.

*Hint.* The second moment of $`Mz` determines the answer.

*Solution 19.4.* The mean is $`\operatorname{tr}(AMM^\top)`. It equals $`\operatorname{tr}A` for all symmetric $`A` when $`MM^\top=I`. Necessity follows by testing $`A=MM^\top-I`, which gives the squared Frobenius norm of the discrepancy as the difference of the two targets. Preconditioning the probes can change the estimand.

*Exercise 19.5.* Show that the relative variance of a one-probe diagonal estimate at a projection coordinate of positive leverage $`\ell_i` is $`(1-\ell_i)/\ell_i`. Can a negative estimate arise?

*Hint.* Try a rank-one projector whose unit vector has two unequal positive coordinates.

*Solution 19.5.* Divide $`\ell_i-\ell_i^2` by $`\ell_i^2`. For $`v=(1,2)^\top/\sqrt5` the first estimate is $`1/5+2z_1z_2/5`. With probability one half it is $`-1/5`. Truncating this variable below at zero makes its expectation $`3/10` instead of $`1/5`. A nonnegativity correction may be useful but changes the statistical analysis.

# 20. Spending products to reduce variance

Would you spend two thirds of a trace-estimation budget on products that contribute no independent observations of the residual? The answer depends on how much of the matrix can be removed first. For a rank-one matrix a single Gaussian image identifies its direction almost surely. A second product along that direction reveals the eigenvalue. Repeatedly measuring noisy quadratic forms misses the opportunity provided by the vector returned on the first call.

The basic method of this chapter is Hutch++ \[D-HPP\]. We prove an explicit constant-confidence estimate for a Gaussian range finder and independent sign probes. The proof joins two lines of reasoning from earlier chapters. It turns the Frobenius error of a range approximation into the variance of a trace estimator.

## A split with no discarded trace

Let $`Q` have orthonormal columns, $`P=QQ^\top`, and $`R=I-P`. For every real square $`A`,

$$`\operatorname{tr} A =\operatorname{tr}(Q^\top A Q)+\operatorname{tr}(RAR).`

Indeed $`\operatorname{tr}(PAP)=\operatorname{tr}(AP)` by cyclicity and idempotence. Apply the same reasoning to $`R` and use $`P+R=I`. The off-block terms in the original matrix may be large. Their trace is zero even if the proposed subspace is completely uninformative.

*Algorithm 20.1.* Choose a Gaussian matrix $`\Omega` with $`\ell` columns, compute $`Y=A\Omega`, and extract an orthonormal basis $`Q` for its range. Form $`AQ` and accumulate the inner products of corresponding columns of $`Q` and $`AQ`. Draw $`s` new independent sign vectors $`z_i`, independent also of $`\Omega`. Form $`w_i=z_i-Q(Q^\top z_i)`. Return

$$`T=\sum_j q_j^\top A q_j+ \frac1s\sum_{i=1}^s w_i^\top A w_i.`

There are $`\ell+r+s` products when $`Q` has $`r` columns. The second batch containing both $`Q` and the $`w_i` can be sent together once the basis is known. This is a two-round algorithm. It needs storage for $`Q` and for the current block of probes. One may accumulate scalar products without retaining $`AQ`. With dense vectors, orthogonalization and projection add work of order $`n\ell^2+nrs` when $`r\le\ell\le n`. A saved product need not be worth this much dense work for a very sparse matrix.

## Conditional guarantees

*Proposition 20.2.* Let $`A` be symmetric. For any possibly random $`Q` independent of the residual probes, $`T` has mean $`\operatorname{tr} A` and

$$`\operatorname{Var} T\le \frac{2}{s}\mathbb E\|RA\|_F^2.`

*Proof.* Condition on the entire construction of $`Q`. The residual scalar equals $`z_i^\top RAR z_i`. Apply Proposition 19.1 to this fixed matrix and add the exact contribution. The conditional mean is constant, so the variance of that conditional mean is zero. Theorem 19.2 bounds the conditional variance by $`2\|RAR\|_F^2/s`. Right multiplication by an orthogonal projector contracts the Frobenius norm. Take expectations.

A subspace that occasionally fails can still give an unbiased estimator. It may cause the second moment to be much larger than a typical run suggests. A relative error guarantee requires a bound on the distribution or expectation of that residual norm. It cannot be inferred from the conditional expectation alone.

## Why positivity improves the exponent

Let $`A` be positive semidefinite with decreasing eigenvalues and trace $`\tau>0`. For $`1\le k<n`,

$$`\sum_{i>k}\lambda_i^2 \le \lambda_{k+1}\sum_{i>k}\lambda_i \le \frac{\tau^2}{4k}.`

To see the second inequality put $`h=\sum_{i\le k}\lambda_i`. Then $`k\lambda_{k+1}\le h` and $`h(\tau-h)\le\tau^2/4`. Equality is possible for $`2k` equal positive eigenvalues with the others zero, when the dimension allows it. This sharpened elementary inequality is useful because it changes the scaling of the variance as $`k` grows.

*Theorem 20.3.* In Algorithm 20.1 set $`\ell=2k+1\le n` and $`s\ge1`. For fixed positive semidefinite $`A`,

$$`\mathbb E(T-\tau)^2\le \frac{\tau^2}{ks}.`

Consequently $`k=s=\lceil2/\epsilon\rceil` gives failure probability at most $`1/4` for relative error $`\epsilon` whenever the proposed range dimension fits. The number of products is at most $`5k+2`.

*Proof.* In an eigenbasis split $`\Omega` into its top $`k` rows $`\Omega_1` and remaining rows $`\Omega_2`. The first block has full row rank almost surely, independently of the second. Write $`\Lambda_2` for the tail diagonal. A matrix with its first $`k` columns equal to $`A\Omega\Omega_1^\dagger` in these coordinates and all remaining columns zero has range in $`Y`. Its upper left block matches $`A` and its lower left block introduces $`\Lambda_2\Omega_2\Omega_1^\dagger`. Optimality of orthogonal projection gives

$$`\|RA\|_F^2 \le\|\Lambda_2\|_F^2+ \|\Lambda_2\Omega_2\Omega_1^\dagger\|_F^2.`

For fixed $`\Omega_1` the expectation of the second term is $`\|\Lambda_2\|_F^2\|\Omega_1^\dagger\|_F^2`, by taking independent Gaussian rows. The inverse-moment identity of Chapter 14 gives $`\mathbb E\|\Omega_1^\dagger\|_F^2=k/(\ell-k-1)=1`. Combine the resulting factor of two with the preceding tail bound and Proposition 20.2. Chebyshev's inequality yields $`1/(ks\epsilon^2)` as claimed. For zero trace, positivity implies $`A=0` and the answer is exact.

If the requested subspace is wider than the ambient dimension, evaluate the trace directly by the standard basis. The theorem states a sufficient budget. It gives little guidance on a matrix known to be diagonal, for which one sign probe suffices. In a regime with $`\ell=2k+1`, maximizing $`ks` under the upper budget $`4k+2+s\le b` favors $`s` near $`4k`. The symmetric choice in the theorem keeps the calculation transparent.

## Reusing samples without fooling oneself

A tempting modification forms the residual probes from the columns of $`\Omega` already used to construct the range. Take $`A=I` and $`\ell<n`. Every projected design probe then vanishes. The exact component is $`\ell` almost surely, although the trace is $`n`. In the conditional argument the distribution of a design probe given $`Q` is concentrated in a subspace. The identity for a fresh isotropic vector no longer applies.

A different use of the same data is legitimate. Given independent isotropic vectors $`z_1,\ldots,z_b`, construct $`P_{-i}` from all the products except the $`i`th, and put $`R_{-i}=I-P_{-i}`. Define

$$`\begin{aligned} T_i={}&\operatorname{tr}(P_{-i}A)\\ &+z_i^\top R_{-i} A R_{-i} z_i. \end{aligned}`

Each $`T_i` is unbiased by conditioning on the other vectors. Their average is unbiased by linearity. The $`T_i` use overlapping data, so dividing the individual variance by $`b` is unjustified. In an exchangeable construction their average has variance

$$`\frac{\operatorname{Var} T_1}{b} +\frac{b-1}{b}\operatorname{Cov}(T_1,T_2).`

The covariance term can dominate. Efficiently computing all the leave-one-out corrections is another problem. One may form a basis for the full sample range and apply $`A` to that basis once. Every reduced range is a subspace of this one. Thus its small compression, together with the original products, suffices for evaluating the individual terms. The exchangeable constructions of \[D-X\] exploit this geometry and also consider normalization of the residual.

## What optimality can mean

Suppose $`Z` is a list of independent identically distributed samples, $`\pi` an independent uniform permutation, and $`V(Z)` an unbiased square-integrable estimator. Define $`\overline V(Z)=\mathbb E_\pi V(\pi Z)`. Exchangeability and total variance imply

$$`\operatorname{Var}\overline V\le\operatorname{Var} V.`

This proof does not charge for evaluating $`V` at different permutations. Querying additional vectors at each permutation could destroy the resource comparison. The distinction matters for any claim of statistical optimality under a fixed computational budget.

Trace estimation also changes character when an oracle returns only $`x^\top Ax`. We used the vector $`Ax` to construct the subspace. The query bounds for a scalar oracle \[D-Q\] concern a different information model. For matrix-vector queries, the constant-confidence upper bound above follows by elementary means. The sharper dependence on failure probability, the costs of nonadaptive sketches and the precise hypotheses for lower bounds are developed in \[D-HPP\] and \[D-J\]. A median of independent copies is a safe route to logarithmic dependence on inverse failure probability, with no claim that it attains the best such dependence.

*Figure 20. The cost of a residual sample.*

With $`82` products and range width $`2k+1`, reserve $`4k+2` calls for the range and its image. The remaining $`s=80-4k` calls make $`ks` largest at $`k=10`. The bound in Theorem 20.3 is smallest there.

## Exercises

*Exercise 20.1.* Suppose $`A` is positive semidefinite of rank $`r\le\ell` and the range sketch is Gaussian. How many residual samples are needed if the rank bound is known?

*Hint.* Restrict the Gaussian matrix to the positive eigenspace.

*Solution 20.1.* In that basis the $`r` by $`\ell` block is full row rank with probability one. Multiplication by the positive eigenvalues preserves rank. The sample range equals the range of $`A`, so $`RA=0` and the exact term suffices. No residual samples are needed. A rank observed after thresholding in floating point does not certify this assumption.

*Exercise 20.2.* For $`A=I` and a fixed rank-$`r` orthogonal projector $`P`, find the residual variance for Gaussian probes and give a projector making it zero for sign probes.

*Hint.* Compute $`\|I-P\|_F^2` and its off-diagonal counterpart.

*Solution 20.2.* Since $`RAR=I-P` is an orthogonal projector of rank $`n-r`, Gaussian probes give variance $`2(n-r)/s`. Choose $`P` to project onto any $`r` coordinates. Then $`I-P` is diagonal, so the sign variance is zero. An arbitrary rotation can introduce variance where the original sign estimator had none.

*Exercise 20.3.* With a hard budget of 102 products and $`\ell=2k+1`, choose positive integers $`k,s` maximizing $`ks` subject to the worst-case budget in Theorem 20.3. Assume $`n` is large.

*Hint.* Optimize $`k(100-4k)` over integers.

*Solution 20.3.* The maximum over the reals occurs at $`12.5`. The choices $`(12,52)` and $`(13,48)` both give 624. The bound on relative root-mean-square error is $`1/\sqrt{624}`, about $`0.0401`. This quantity is a bound on an expectation-based metric. It does not imply 95 percent coverage at that error.

*Exercise 20.4.* For any symmetric $`A` with mixed signs replace the trace on the right of Theorem 20.3 by a norm and recover a valid bound.

*Hint.* Order the eigenbasis by absolute value before applying the projection argument.

*Solution 20.4.* Use $`\tau_*=\sum_i|\lambda_i|=\|A\|_*`. The argument with $`h` applies to the absolute eigenvalues, and the range bound squares the entries of $`\Lambda_2`. Conditional unbiasedness still holds for the signed trace. Thus the mean squared error is at most $`\|A\|_*^2/(ks)`. A tiny signed trace does not make that bound small.

# 21. When may the computation stop?

Suppose a range finder has produced an orthonormal basis $`Q` from samples $`A\Omega`. A test routine reports that the residual applied to every column of $`\Omega` is at roundoff level. The programmer stops. On a square identity matrix with fewer samples than rows this rule will accept a residual with operator norm one. It will do so with probability one in exact arithmetic.

The fault is a dependence between the matrix being tested and the tests themselves. Correcting it is simple for a single decision. The more interesting question is what happens when a solver can look at test results, change its target rank, and ask again.

## A one-sided test for the operator norm

Let $`B` be a fixed real $`m` by $`n` matrix. Draw $`r\ge1` independent standard Gaussian vectors $`g_i` of length $`n`. Record

$$`M_r=\max_{1\le i\le r}\|Bg_i\|_2.`

In an application $`B` can be $`(I-QQ^\top)A`, applied without materializing the residual. For a fixed low-rank approximation $`UV^\top` one can likewise apply $`A-UV^\top` to each vector.

*Theorem 21.1.* For every $`c>0`,

$$`\mathbb P\{\|B\|_2>cM_r\} \le\left(\frac{\sqrt{2/\pi}}{c}\right)^r.`

*Proof.* If $`B=0` the event is empty. Otherwise let $`v` be a unit right singular vector for the largest singular value. The singular expansion gives $`\|Bg\|_2\ge\|B\|_2|v^\top g|`. The event requires every one of the $`r` independent standard normal projections to have magnitude below $`1/c`. Integrating the normal density over that interval and using its maximum at zero gives the inequality. This is the argument of \[C-HMT, Lemma 4.1\].

With $`r=10` and $`c=4`, the right side is about $`9.9\cdot10^{-8}`. The upper confidence bound is computed from the test vectors. No estimate of the spectral tail is required. For a less conservative threshold use the exact normal small-ball probability $`2\Phi(1/c)-1` in place of the density bound, where $`\Phi` is the standard normal distribution function.

There is a price. When $`B=I_n` even one Gaussian product has squared norm with mean $`n` and variance $`2n`. Consequently $`M_r` can be far larger than $`\|B\|_2`. A bound with strong coverage can be useless for stopping. Normalizing each Gaussian vector to length one and retaining the same prefactor would invalidate the small-ball calculation. Typical projection onto a fixed line is then of order $`1/\sqrt n`.

## Trading passes for sharpness

If both forward and adjoint products are available, apply the test to

$$`C_q=B(B^\top B)^q, \qquad q=0,1,2,\ldots.`

Its operator norm is $`\|B\|_2^{2q+1}`. The same event therefore gives

$$`\|B\|_2\le \left(c\max_i\|C_q g_i\|_2\right)^{1/(2q+1)}`

with the same failure probability. The exponent reduces inflation in the confidence factor. It also reduces sensitivity to the tail because each singular value ratio is raised to the odd power.

*Proposition 21.2.* On a run with $`Bg\ne0`, the successive ratios $`\|Bx_j\|_2/\|x_j\|_2` for $`x_j=(B^\top B)^j g` form a nondecreasing sequence of lower bounds on $`\|B\|_2`.

*Proof.* Put $`a_i=\sigma_i^2` and $`w_i=|v_i^\top g|^2` in a full orthonormal eigenbasis including the kernel. Write $`m_p=\sum_i w_i a_i^p` with $`a_i^0=1`. The squared ratio is $`m_{2j+1}/m_{2j}`. Cauchy–Schwarz on the two weighted power sequences gives $`m_{p+1}^2\le m_pm_{p+2}`. The consecutive moment ratios increase. Every denominator is positive under the assumption, and every Rayleigh quotient is bounded by $`\max_i a_i`.

Together the lower and upper bounds give an interval. To avoid overflow normalize after each product and accumulate the logarithms of the norms removed. Restore their sum in the final logarithm before taking the root. Forgetting these factors gives a completely different statistic. An exact zero product can be recorded directly. A computed zero in an underflowing stream requires separate numerical diagnosis.

## An interval for Frobenius error

Let $`F=\|B\|_F`, and define

$$`V_s=\frac1s\sum_{i=1}^s\|Bg_i\|_2^2.`

This is the Gaussian trace estimator for $`B^\top B` and costs no adjoint products. Its variance is $`2\sum_i\sigma_i^4/s`. When many singular values contribute, this average can be much more accurate than a bound based on a single spectral direction.

*Corollary 21.3.* Put $`u=\log(2/\delta)` and $`a=2\sqrt{u/s}+2u/s`. If $`a<1`, an interval covering $`F^2` with probability at least $`1-\delta` is

$$`\left[\frac{V_s}{1+a},\,\frac{V_s}{1-a}\right].`

*Proof.* For $`C=B^\top B` we have $`\|C\|_2\le\|C\|_F\le\operatorname{tr} C=F^2`. Substitute in Corollary 19.4 and solve the two inequalities for $`F^2`. At $`F=0` the interval is the singleton zero.

One can specialize the bound if there is a known upper bound $`\rho` on $`\|B\|_2^2/\|B\|_F^2`. In that case $`\|C\|_F\le\sqrt{\rho}F^2` and $`\|C\|_2\le\rho F^2`, so $`a` improves to $`2\sqrt{\rho u/s}+2\rho u/s`. Estimating $`\rho` from the same sample and treating it as fixed would require a new argument.

## Decisions made in sequence

Let $`\mathcal F_{j-1}` contain everything known just before the $`j`th test, including the proposed matrix $`B_j`, its dimension, tolerance and choice of $`r_j`. Suppose a new independent test supplies an upper bound $`U_j` with

$$`\mathbb P\{\|B_j\|_2>U_j\mid\mathcal F_{j-1}\} \le\delta_j.`

Choose the nonnegative $`\delta_j` using only this past information. For example choose $`\delta_j=\delta/(j(j+1))` for $`j\ge1`. Their sum is $`\delta` by telescoping.

*Theorem 21.4.* If $`\sum_j\delta_j\le\delta` almost surely, the probability of ever accepting a matrix with norm above its declared tolerance using the rule $`U_j\le\tau_j` is at most $`\delta`.

*Proof.* Define the failure event at step $`j` to be empty if the algorithm stopped earlier. The event of reaching the step belongs to the conditioning information. An erroneous acceptance implies the displayed confidence bound failed at that step. Use the union bound and take expectations of the conditional bounds. Monotone convergence interchanges the sum of the nonnegative budgets with expectation. No assumption about when the procedure terminates enters.

For a numerical example set $`\delta=10^{-4}` and take $`r_j=8` with the telescoping allocation. At the first test $`c_1=\sqrt{2/\pi}(2/\delta)^{1/8}` is about $`2.75`. At test 100 the corresponding factor is about $`7.99`. Keeping the test count fixed gradually raises the cost of accepting a small residual. One can instead increase the number of probes logarithmically with $`j` and hold $`c` fixed.

## Reuse that a proof permits

There is a useful exception to the fresh-sample rule. Suppose one generates a whole nested sequence of trial spaces using one stream of randomness, independently of a validation block. The sequence could be generated lazily, provided the space at each fixed index would be the same if all earlier tests had been ignored. Condition on this sequence. A fixed validation block can now be used at all indices with a summable allocation of failure probabilities. Each fixed-index marginal is valid and the union bound needs no independence across indices.

This reasoning fails if the particular offending validation vectors are added to the basis that will be measured by the same block. For example, start with no basis for $`A=I`. Add the test vectors one by one until all of them are in the basis. When $`r<n` the tested residual is zero although the true operator norm remains one. The test block effectively became a training block.

One can also separate selection and certification. Use any heuristic, including repeated tests on common probes, to choose one candidate. Freeze every parameter of the candidate. Draw a fresh final block for a single confidence statement. If that final check fails, restarting the whole procedure until a check passes creates another sequence of tests. The total risk must account for that restart policy.

## Problems on stopping

*Exercise 21.1.* Find a sufficient number of probes for Theorem 21.1 with $`c=3` and a budget of $`10^{-6}`. Compare the exact failure probability when $`B` has rank one.

*Hint.* Take logarithms before rounding to an integer.

*Solution 21.1.* The proposed count is the ceiling of $`\log(10^{-6})/\log(\sqrt{2/\pi}/3)`, which is eleven. At rank one, the singular-vector lower bound used in the proof is an equality. The exact probability is $`(2\Phi(1/3)-1)^{11}`, slightly smaller than the density bound. Strict and weak inequalities agree here by continuity.

*Exercise 21.2.* Assume $`B` is a nonzero orthogonal projector. For the same initial probes, express the ratio of the powered upper bound at step $`q` to the unpowered upper bound.

*Hint.* Every positive power of the projector is the projector itself.

*Solution 21.2.* Put $`U=cM_r`. Then $`C_q=B` and the new bound is $`U^{1/(2q+1)}`. Their ratio is $`U^{-2q/(2q+1)}` whenever $`U>0`, an event of probability one. On the successful event $`U\ge1` the bound improves toward one. If the projector property is known in advance, its norm is already known.

*Exercise 21.3.* Suppose a finite set of 50 candidate approximations is generated before an independent validation block is drawn. A user will choose the candidate with smallest measured residual. Give a simultaneous upper test with total failure probability $`0.01`.

*Hint.* Make the confidence event hold before selection.

*Solution 21.3.* Fix $`r`. Take the multiplier $`c=\sqrt{2/\pi}\,5000^{1/r}`. Conditional on the candidate list, each failure probability is at most $`0.01/50`. All bounds hold together with probability at least $`0.99`, so in particular the chosen one holds. The common probes may induce strong dependence across measurements, which is harmless for this conclusion.

*Exercise 21.4.* A candidate residual has a certified upper bound $`u` and an input matrix has a positive certified lower bound $`l` in the same norm. Derive a valid relative error certificate and state how to combine two probabilistic guarantees.

*Hint.* Check where the numerator and denominator should be maximized.

*Solution 21.4.* On the joint event $`\|B\|/\|A\|\le u/l`. If the individual failure probabilities are $`\delta_1,\delta_2`, the joint event has probability at least $`1-\delta_1-\delta_2`. No independence is needed. A lower bound can be obtained at no statistical risk in exact arithmetic from $`\|Ax\|/\|x\|` for any nonzero $`x`, even when it was chosen adaptively.

# 22. Spectral measures from short recurrences

A laboratory returns the action of a large symmetric matrix $`A` on any requested vector. Its eigenvalues lie in a known interval $`[a,b]`. An investigator wants the number of eigenvalues in a particular band. Another wants the trace of a smooth function. Asking for the entire eigendecomposition would answer both questions, at the cost of discarding the distinction between them. We will compress the spectrum seen by a starting vector into a few nodes and weights. The smooth question will admit a useful deterministic estimate. The band count needs extra care near its two endpoints.

## The measure seen by one vector

Write $`A=\sum_i\lambda_i u_i u_i^\top` with orthonormal eigenvectors, counting multiplicities. For a unit vector $`v` put

$$`\mu_v=\sum_i |u_i^\top v|^2\delta_{\lambda_i}.`

This is a probability measure. The weight at a repeated eigenvalue is the squared length of the projection of $`v` onto the entire eigenspace, independent of the eigenbasis. For any real function specified on the spectrum,

$$`v^\top f(A)v=\int f(x)\,d\mu_v(x).`

If $`v` has independent fair signs divided by $`\sqrt n`, or uniform on the sphere, then $`\mathbb E vv^\top=I/n`. Averaging the random measure gives the normalized counting measure on the spectrum. In particular, taking an average of the integrals estimates $`\operatorname{tr}f(A)/n`. Eigenvalues invisible to one starting vector may carry substantial mass for another. This is the first source of uncertainty.

Even a single integral can be expensive. Multiplication gives its first moment directly and the squared norm of $`Av` gives the second. Higher powers of a badly scaled matrix become unwieldy. The following recurrence works in orthonormal coordinates and produces a small matrix whose moments agree with many of those of the measure.

## Lanczos in exact arithmetic

Set $`v_0=0`, $`v_1=v` and $`\beta_0=0`. At step $`i` form

$$`\begin{aligned} w&=Av_i-\beta_{i-1}v_{i-1},\\ \alpha_i&=v_i^\top w,\qquad r_i=w-\alpha_i v_i,\\ \beta_i&=\|r_i\|_2. \end{aligned}`

If $`\beta_i` is zero, terminate. Otherwise set $`v_{i+1}=r_i/\beta_i`. Let $`V_j` contain the first $`j` vectors. Write $`T_j` for the symmetric tridiagonal matrix with diagonal $`\alpha_1,\ldots,\alpha_j` and adjacent entries $`\beta_1,\ldots,\beta_{j-1}`. The recurrences give

$$`AV_j=V_j T_j+r_j e_j^\top.`

*Lemma 22.1.* Before termination the vectors are orthonormal and span the successive Krylov spaces. At termination the computed space is invariant.

*Proof.* Suppose the claim holds through $`i`. For $`\ell\le i-2`, symmetry gives $`v_\ell^\top Av_i=(Av_\ell)^\top v_i=0`, since the earlier recurrence puts $`Av_\ell` in the span through $`\ell+1`. The coefficient on $`v_{i-1}` is exactly $`\beta_{i-1}` by the same argument. The subtraction of $`\alpha_i v_i` removes the remaining component. Thus the new residual is orthogonal to the entire basis. If nonzero it adds one dimension and lies in the span of $`v,Av,\ldots,A^i v`. The latter space has at most $`i+1` dimensions. If zero, the displayed matrix relation proves invariance. The first step needs only the projection on $`v_1`.

The compression $`T_j=V_j^\top AV_j` has all its eigenvalues in $`[a,b]` by the Rayleigh quotient. Diagonalize it as $`W\Theta W^\top`. The rule

$$`G_j(f)=e_1^\top f(T_j)e_1 =\sum_{\ell=1}^j W_{1\ell}^2 f(\theta_\ell)`

has nonnegative weights summing to one. This is Gaussian quadrature for $`\mu_v`. The adjective describes polynomial exactness. It imposes no Gaussian distribution on the starting vector. Once the nodes and weights are available, each new function costs only $`j` scalar evaluations and a weighted sum.

## Why twice the degree appears

*Theorem 22.2.* In exact arithmetic the quadrature agrees with integration against $`\mu_v` for every polynomial of degree at most $`2j-1`. At a terminating step it agrees for every function on the spectrum.

*Proof.* A product of $`h` tridiagonal factors can move a coordinate by at most $`h` positions. Thus $`e_j^\top T_j^h e_1=0` for $`h<j-1`. Multiplying the recurrence successively proves

$$`A^h v=V_jT_j^h e_1,\qquad 0\le h\le j-1.`

At $`h=j` an extra multiple of $`r_j` can appear, which vanishes after left multiplication by $`V_j^\top`. For $`0\le d\le 2j-1`, write $`d=s+t` with $`s\le j-1` and $`t\le j`. Then

$$`v^\top A^d v=(A^s v)^\top A^t v =e_1^\top T_j^{s+t}e_1.`

Linearity proves the claim. When $`r_j=0`, the recurrence holds without the remainder at every power. Interpolate the function by a polynomial on the finite union of the spectra of $`A` and $`T_j`.

The argument reveals what fails one degree later. At degree $`2j` one takes the squared norm of $`A^jv`. The missing orthogonal component now contributes a square. This distinction matters when using a quadrature rule to estimate a variance involving the square of a polynomial.

*Example 22.3.* Take $`A=\operatorname{diag}(1,3,5)` and $`v=(1,1,1)^\top/\sqrt3`. The first diagonal entry is $`3` and the residual is $`(-2,0,2)^\top/\sqrt3`. Its norm is $`\sqrt{8/3}`, and the next diagonal entry is again $`3`. The two nodes are $`3\pm\sqrt{8/3}` with weights one half. For $`f(x)=1/x` the one-node answer is $`1/3`, the two-node answer is $`9/19` and the true value is $`23/45`. The three-step recurrence terminates. Direct calculation gives a practical check on both the square of the first coordinate in the weight formula and the normalization of the starting vector.

## Two errors with different remedies

Let $`E_d(f)` denote the infimum uniform error of polynomials of degree at most $`d` on $`[a,b]`. For any such polynomial $`p` with $`d=2j-1`, subtract its two equal integrals and bound each remaining integral by $`\|f-p\|_\infty`. This gives

$$`\left|G_j(f)-v^\top f(A)v\right|\le 2E_{2j-1}(f).`

The conclusion needs only positivity, unit mass and exactness. It does not require controlling errors in the individual nodes. For $`r` independent normalized starts with independent fair signs, let $`L` be the mean of the $`r` quadratures and put $`F=f(A)`. Chapter 19 and Chebyshev's inequality now give, with probability at least $`1-\delta`,

$$`\left|L-\frac{\operatorname{tr} F}{n}\right| \le 2E_{2j-1}(f)+ \frac{\sqrt{2}\|\operatorname{offdiag} F\|_F}{n\sqrt{r\delta}}.`

Here the off-diagonal operator zeros the diagonal. The bound describes the exact algorithm. Increasing $`r` averages starting-vector fluctuations. It can leave a systematic quadrature error untouched. Increasing $`j` improves the polynomial bound while leaving the variance of the exact quadratic forms unchanged. For a diagonal input the sampling term vanishes even at $`r=1`. Chapter 24 uses that property to isolate the second error experimentally.

## Discontinuous questions and rounding

An indicator of a half interval with a jump inside $`[a,b]` has uniform approximation error at least one half by continuity. A different argument brackets the indicator between two ramps that transition within distance $`h` of the jump. The difference of their normalized traces is at most the fraction of eigenvalues in the transition band. Approximate each ramp by a polynomial, estimate the two smooth traces, and add the separate uncertainties. The resulting interval can be wide if a cluster sits near the threshold. Bounds for distribution functions and metrics that compare probability measures are developed in \[D-SLQ\] and \[D-Quad\].

Exact Lanczos needs only a few working vectors for the tridiagonal entries. In floating point the induction in Lemma 22.1 loses force as earlier directions reappear in the basis. A diagnostic run can save all vectors and measure $`\|V_j^\top V_j-I\|_2` and the recurrence residual separately. Two passes of orthogonalization against the saved vectors cost order $`nj^2` work and $`nj` storage. They change the rounded recurrence, so a small orthogonality defect by itself does not prove the exact error bound for computed nodes. Repeating an experiment at higher precision or comparing short moments can expose discrepancies. Neither test certifies all functions of interest.

*Figure 22. Two nodes preserve four moments.*

The marks above the line give masses of the measure in Example 22.3. The marks below it give the two quadrature weights, reflected for comparison. Both measures are positive. Their first disagreement occurs at degree four.

## Problems on quadrature

*Exercise 22.1.* For the example with eigenvalues $`1,3,5`, compute the deficit of the two-node rule on $`(x-3)^4`.

*Hint.* Center both measures before taking powers.

*Solution 22.1.* The true centered moment is $`(16+0+16)/3=32/3`. The two-node moment is $`(8/3)^2=64/9`. The deficit is $`32/9`. The lower moments agree, so the deficit is also the one for $`x^4`.

*Exercise 22.2.* Suppose $`v` has nonzero projection onto exactly $`s` distinct eigenspaces. Prove termination at step $`s`.

*Hint.* Write the powers of $`A` applied to $`v` in coordinates given by its nonzero spectral projections.

*Solution 22.2.* Those projections are orthogonal nonzero vectors. The first $`s` powers starting at exponent zero have coordinate matrix equal to a Vandermonde matrix on distinct eigenvalues. Its determinant is a product of nonzero differences. The Krylov space thus grows to dimension $`s`, and the span of those projections is invariant. The recurrence cannot terminate earlier and must terminate there.

*Exercise 22.3.* Show that the one-node estimate of the log integral is an upper bound for every positive definite input. Characterize equality.

*Hint.* Interpret the first diagonal entry as a mean.

*Solution 22.3.* The estimate is the logarithm of the mean eigenvalue under $`\mu_v`. Strict concavity bounds the mean logarithm above by this quantity. Equality requires a single point of support, so $`v` lies in one eigenspace, which may have dimension greater than one.

*Exercise 22.4.* Let $`f_1,\ldots,f_q` be fixed continuous functions evaluated on the same computed nodes. Give simultaneous error bounds using the displayed probability estimate.

*Hint.* Independence across functions is unnecessary.

*Solution 22.4.* For each function apply the estimate with failure probability $`\delta/q`. Each sampling term grows by $`\sqrt q` relative to the single-function estimate. The union bound gives total failure probability at most $`\delta`. Each polynomial term remains the one for that function. A family selected after observing the nodes needs an argument covering the selection, for instance a uniform bound over an enclosing class.

*Exercise 22.5.* Compute the exact missing moment of degree $`2j` in terms of the recurrence coefficients.

*Hint.* Count paths of length $`j-1` from coordinate one to coordinate $`j`.

*Solution 22.5.* Each step must advance, giving coefficient $`\beta_1\cdots\beta_{j-1}`. The orthogonal part of $`A^j v` is this coefficient times $`r_j`. Taking its squared norm gives $`(\beta_1\cdots\beta_j)^2`, including zero at termination.

# 23. Log determinants and shifted systems

Suppose a Gaussian model has covariance $`A` and a density proportional to $`\exp(-x^\top A^{-1}x/2)`. Comparing two such models requires both the quadratic form and the normalizing factor. Solving a system gives the quadratic form. What should we do about the determinant when storing a triangular factor is too expensive?

Let $`A` be real symmetric positive definite and assume a certified spectral enclosure $`0<a\le\lambda_i\le b`. Throughout this chapter the logarithm is natural. By multiplying eigenvalues and then taking logarithms,

$$`\log\det A=\sum_i\log\lambda_i=\operatorname{tr}\log A.`

The last expression unlocks the trace methods of Chapter 19. Their analysis must include the cost of approximately applying the matrix logarithm. Even a well-conditioned matrix can have log determinant near zero, so we target error per coordinate in the logarithm. A bound of $`\eta` per coordinate means a multiplicative factor at most $`\exp(\eta)` in the geometric mean of the eigenvalues. For the determinant itself the factor is $`\exp(n\eta)`.

## Rescale before approximating

If $`a=b` the answer is $`n\log a`. Otherwise put

$$`t(x)=\frac{2x-b-a}{b-a},\quad q=\frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a},\quad c=\frac{(\sqrt b+\sqrt a)^2}{4}.`

The affine coordinate runs from $`-1` to $`1` and $`0<q<1`. Substitution gives $`x=c(1+2qt+q^2)`. Write $`T_h` for the Chebyshev polynomial characterized by $`T_h(\cos\theta)=\cos(h\theta)`. In this chapter the symbol $`T` with a polynomial argument denotes a polynomial, while the tridiagonal matrix of Chapter 22 appears only inside the quadrature rule.

*Proposition 23.1.* The degree $`d` polynomial

$$`p_d(x)=\log c+2\sum_{h=1}^d \frac{(-1)^{h+1}q^h}{h}T_h(t(x))`

has uniform log error at most

$$`D_d=\frac{2q^{d+1}}{(d+1)(1-q)}.`

*Proof.* Set $`t=\cos\theta`. The quadratic is $`|1+qe^{i\theta}|^2`. Twice the real part of the convergent series for $`\log(1+qe^{i\theta})` gives the expansion after adding $`\log c`. The real part equals the logarithm of the modulus, so no choice of argument affects the equality. Sum the absolute tail using $`1/h\le1/(d+1)` and $`|\cos(h\theta)|\le1`.

In comparison, expanding the logarithm around the midpoint in powers of $`(2x-b-a)/(b+a)` gives a geometric factor $`(b-a)/(b+a)`. For condition number $`\kappa=b/a` the deficits of these two factors from one are $`2/(\sqrt\kappa+1)` and $`2/(\kappa+1)` respectively. This is the source of a potentially large saving in degree. A guessed lower endpoint that excludes a small eigenvalue may destroy the error bound. A minimum Ritz value generally lies above the true minimum and cannot by itself supply the needed lower bound.

## Two ways to spend matrix products

To apply $`p_d(A)` to $`z`, put $`M=t(A)` and start with $`u_0=z`, $`u_1=Mz`. Continue with $`u_{h+1}=2Mu_h-u_{h-1}`. The cosine addition formula proves by induction that $`u_h=T_h(M)z`. Accumulate the weighted terms as they appear. This takes $`d` products and a constant number of working vectors apart from the input. For sign probes $`\|z\|_2^2=n`, so

$$`|z^\top(p_d(A)-\log A)z|/n\le D_d.`

Using $`r` independent probes yields a sampling term as in Chapter 22 plus $`D_d`. The approximation error has been bounded before sampling, without needing the variance of the polynomial.

For a scalar quadratic form a $`j`-step Lanczos run instead gives an error bound $`2D_{2j-1}` after normalization, with $`j` matrix products and a small eigenproblem. The returned rule can be evaluated at multiple functions. For a vector such as $`\log(A)z`, the moment argument of Chapter 22 cannot provide that doubled degree. Multiplying out the recurrence for a vector reaches the boundary of the Krylov space after $`j-1` powers.

*Example 23.2.* For $`[1,64]`, the parameter $`q` equals $`7/9`. At $`j=8` the quadrature error per coordinate is bounded by $`0.02018` after rounding up. At $`j=16` the bound is $`0.000181`. At $`j=32` it is below $`3\cdot10^{-8}`. These numbers control only the discrepancy from an exact quadratic form. An accurate answer for that form can still be a noisy estimate of the trace.

## A budget with no unknown norms

A conservative sampling guarantee uses the fact that a Rayleigh quotient for $`\log A` lies between $`\log a` and $`\log b`. Write $`X_i=z_i^\top\log(A)z_i/n`. These independent observations range over an interval of length $`L=\log(b/a)`. Hoeffding's inequality gives

$$`\Pr\left\{\left|\frac1r\sum_i X_i-\mathbb E X_i\right|\ge t\right\} \le 2\exp(-2rt^2/L^2).`

For completeness, the second derivative of the logarithm of the moment generating function of a bounded variable is its variance under exponential tilting. Every such distribution remains in the same interval. Its variance is bounded by the mean squared distance from the midpoint, at most $`L^2/4`. After centering, the log generating function and its first derivative vanish at zero. Integrating the bound twice gives $`u^2 L^2/8`. Multiply the moment bounds, apply the exponential Markov inequality and optimize at $`u=4t/L^2` for a sum deviating by $`rt`. Reflect the variables for the other tail.

*Corollary 23.3.* Choose $`r\ge 2L^2\log(2/\delta)/\eta^2` and a depth $`j` with $`2D_{2j-1}\le\eta/2`. Averaging $`r` independent normalized sign quadratures gives additive error per coordinate at most $`\eta` with probability at least $`1-\delta` in exact arithmetic.

In applications one should compare this bound to the off-diagonal estimate. Since the centered matrix $`\log A-(\log a+\log b)I/2` has norm at most $`L/2`, its squared Frobenius norm is at most $`nL^2/4`. Removing the diagonal costs no sign variance. Even Chebyshev's inequality therefore gives a sampling term $`L/\sqrt{2nr\delta}`. This alternative uses dimension in a way the bounded-variable calculation missed. One can select the smaller sufficient budget in advance for fixed $`n,L,\delta,\eta`. Stronger concentration is available in \[D-CK\].

## Solving for a reciprocal

For $`x>0` and $`\gamma\ge0`, the reciprocal $`1/(x+\gamma)` provides a second route. Let $`B=A+\gamma I`, $`y=B^{-1}z` and $`\widehat y` be an approximate solution. The computable residual $`r_z=z-B\widehat y` gives

$$`|z^\top y-z^\top\widehat y| \le \frac{\|z\|_2\|r_z\|_2}{a+\gamma}.`

A normalized sign estimate with relative residual $`\|r_z\|_2/\|z\|_2\le\rho` thus incurs per-coordinate error at most $`\rho/(a+\gamma)`. This bound can be applied to each adaptive solve. The solver may stop at a different iteration for every input as long as each true residual meets the stated criterion.

For a Galerkin solution in a trial subspace, with residual orthogonal to that subspace and $`\widehat y` in it, there is more structure. Orthogonality gives $`\widehat y^\top B(y-\widehat y)=0` and hence

$$`z^\top y-z^\top\widehat y =(y-\widehat y)^\top B(y-\widehat y) =r_z^\top B^{-1}r_z.`

The answer approaches from below and the error is bounded by $`\|r_z\|_2^2/(a+\gamma)`. Maximizing $`2z^\top u-u^\top Bu` over nested trial spaces proves monotonicity. Completing the square shows that its maximum at the Galerkin solution equals the approximate quadratic form. A rounded solve with a large orthogonality defect needs the first bound or a correction for the defect.

## A path between two determinants

For $`0\le s<t` direct differentiation of the eigenvalue formula gives

$$`\log\frac{\det(A+tI)}{\det(A+sI)} =\int_s^t\operatorname{tr}(A+\gamma I)^{-1}\,d\gamma.`

Every integrand is positive and decreasing. For a uniform mesh with $`m` intervals the left and right rectangle sums bracket the integral. Their difference telescopes to $`(t-s)/m` times the difference between the endpoint traces. If each trace estimate has certified absolute error $`e`, subtract $`(t-s)e` from the lower sum and add it to the upper sum. A union bound across the $`m+1` nodes works even with shared probes. Reusing a Krylov basis across shifts is possible because adding $`\gamma I` leaves each Krylov space unchanged by the binomial theorem.

For nearby shifts, evaluating the log difference at shared quadrature nodes can be more accurate than subtracting two noisy totals. The scalar difference equals $`\log(1+(t-s)/(x+s))`, for which a numerical routine designed for a small increment avoids forming a ratio of nearly equal quantities. The next exercise quantifies a reason to couple the randomness.

## Problems on matrix functions

*Exercise 23.1.* Find the least $`j` certified by $`2D_{2j-1}\le 10^{-3}` on $`[1,64]`.

*Hint.* Compare two consecutive depths near thirteen.

*Solution 23.1.* Here $`2D_{2j-1}=9(7/9)^{2j}/j`. At thirteen this is about $`0.001006` and at fourteen about $`0.000565`. The ratio of successive values is $`(7/9)^2j/(j+1)<1`, so fourteen is the first sufficient depth.

*Exercise 23.2.* Obtain a bound on the sign variance for a shared-probe estimate of the normalized log difference, tending to zero quadratically in $`t-s`.

*Hint.* Bound the operator norm of the matrix difference.

*Solution 23.2.* Its largest eigenvalue is at most $`(t-s)/(a+s)` by $`\log(1+x)\le x` for $`x\ge0`. Its squared Frobenius norm is at most $`n` times the square of that bound. The variance of the average of $`r` normalized forms is at most $`2(t-s)^2/(nr(a+s)^2)`. Two independent estimators can retain positive variance even at equal shifts.

*Exercise 23.3.* Does shifting to $`\log(A/c)` with a scalar $`c>0` reduce the variance of a sign estimate?

*Hint.* Inspect the diagonal of the shift.

*Solution 23.3.* The shifted matrix equals $`\log A-(\log c)I`. Each sign form changes by exactly $`-n\log c`. After adding back the known correction, the estimate agrees sample by sample. Scaling may still help polynomial evaluation. Gaussian probes of variable norm can behave differently.

*Exercise 23.4.* For a computed $`\widehat y` with no orthogonality guarantee, construct a lower estimate of $`z^\top B^{-1}z` with quadratic residual error.

*Hint.* Return the variational objective.

*Solution 23.4.* Return $`2z^\top\widehat y-\widehat y^\top B\widehat y`. Completing the square gives the difference $`r_z^\top B^{-1}r_z` for every $`\widehat y`. The returned value may be negative for a poor iterate. Replacing it by its maximum with zero retains the lower-bound property.

*Exercise 23.5.* Give an explicit mesh size making the rectangle gap per coordinate at most $`\eta` using only $`a,s,t`.

*Hint.* Bound the difference of two scalar reciprocals before summing.

*Solution 23.5.* For each eigenvalue the difference is $`(t-s)/((\lambda_i+s)(\lambda_i+t))`. Thus the normalized gap is at most $`(t-s)^2/(m(a+s)(a+t))`. Take the ceiling of the numerator divided by $`\eta(a+s)(a+t)` for a positive integer mesh size.

# 24. Four experiments that separate the errors

Two traces are equal to fifteen significant digits. A method that is exact on the first produces a relative error above a quarter on roughly one trial in twenty on the second. This chapter explains the difference. It also asks how a validation test can fail on every trial, how to isolate the bias of a quadrature rule, and when a well-conditioned transformed problem still needs a careful numerical analysis.

The accompanying program experiments.py reproduces the calculations. Its companion results.json records the reference run. These are small controlled experiments. The matrices fit in memory so that a full singular value decomposition, an exact trace or an analytic solution can serve as a control. In a large-scale implementation those controls could be more expensive than the calculation under investigation.

## The experimental contract

The reference environment uses Python 3.12 and NumPy 2.6.0 with binary64 arrays. Each study starts its own PCG64 generator. Seeds $`2601,2602,2603,2604` belong to the four studies in order. The two inputs of the first study deliberately restart at the same seed. This pairs the random draws across inputs. Replication counts and dimensions are fixed in advance. Run the program without arguments to print the numerical report. The option --check compares a fresh run to the saved observations within tolerances.

Keep the numerical library version with the record. A specified pseudorandom bit generator does not specify every transformation into floating-point variates or every reduction inside a matrix product. In particular a nearly singular two-by-two system may trigger a singularity exception on one platform and return a very inaccurate solution on another. The reference report records an exception as a null value. Preserving that outcome in the report prevents a comparison conditional on the solver having returned a number.

For a trace estimate $`T_i` and known positive reference $`\tau`, define $`e_i=T_i/\tau-1`. We report the empirical mean of $`e_i`, the root mean square $`(\sum_i e_i^2/N)^{1/2}` and the sample standard deviation of $`e_i` divided by $`\sqrt N`. The last quantity estimates the standard error of the mean under independent replication. It measures a different uncertainty from the error of a single trial. In particular a visibly nonzero error on one trial is weak evidence about bias.

## Same eigenvalues, different probe variance

Take $`n=64`, $`D_{ii}=i^{-7/4}` for $`1\le i\le64`, and let $`H` be the orthogonal normalized Sylvester Hadamard matrix. Compare $`D` and $`A=HDH^\top`. Both traces are approximately $`1.90373823`. The change of coordinates leaves every singular value unchanged. All diagonal entries of $`A` equal $`\tau/n` since each squared Hadamard entry equals $`1/n`.

Run the ordinary sign estimator with thirty probes. Compare it with Algorithm 20.1 using ten Gaussian range vectors, ten basis products and ten independent residual probes. Each method uses thirty matrix-vector products per trial. The second requires extra dense operations and another round of communication. This comparison sets a product budget. It makes no claim about elapsed time.

For the diagonal input one sign suffices for exactness in real arithmetic. Over $`512` trials the relative root mean square was $`1.1\cdot10^{-16}`. Hutch++ gave $`0.00771`. The orthogonal residual projector had introduced off-diagonal entries even in the diagonal case. Deflating an approximate range can increase the variance of a method that already exploits the coordinate system perfectly.

For the mixed input Theorem 19.2 predicts relative root mean square

$$`\frac{1}{\tau}\sqrt{\frac{2}{30} \left(\sum_{i=1}^{64} i^{-7/2}-\frac{\tau^2}{64}\right)} =0.14030\ \text{ to five decimal places}.`

The empirical value was $`0.13908`. The empirical mean was $`0.00272` with estimated standard error $`0.00615`. The absolute relative error at the empirical 95th percentile was $`0.26382`. With Hutch++ the corresponding root mean square was $`0.01005`, mean $`-0.000542`, standard error $`0.000444` and 95th percentile $`0.01884`. A reduction by a factor of nearly fourteen in root mean square on this example coexists with the reversed ordering on the diagonal input.

The agreement of the simple method with its predicted error is a test of the implementation. The sample mean alone would be a much weaker test. An erroneous rescaling of the random part that preserved the trace contribution could leave the mean unchanged while distorting the variance. The change of basis tests whether a proposed explanation based only on eigenvalues could possibly account for the data.

## Validation that always accepts

Draw a $`64` by $`10` standard Gaussian matrix $`G`. Form $`Q` from a thin QR factorization of $`DG` and let $`B=(I-QQ^\top)D`. For each of $`512` repetitions compute $`\|B\|_2` by a full singular value decomposition. The median was $`0.04154`. Since $`D` has rank $`64`, no ten-dimensional range can make the residual vanish.

Compare the statistic

$$`m(X)=\max_{1\le i\le10}\|Bx_i\|_2/\|B\|_2`

for $`X=G` and for a fresh independent Gaussian block. The median for the fitting vectors was $`1.43\cdot10^{-14}` and even the maximum was below $`1.02\cdot10^{-13}`. Algebra predicts zero because $`DG` lies in the fitted space. For independent tests the median was $`2.351` and the minimum was $`1.278` across the recorded trials. The proposed upper bound $`2\max_i\|Bx_i\|_2` missed the true norm on every reused trial and on none of the fresh trials.

This comparison illustrates two distinct points about Chapter 21. First, a validation theorem conditional on the fitted basis requires a specified law after conditioning. Secondly, the upper bound can be conservative. The median ratio of the fresh bound to the actual norm was about $`4.70`. A method trying to meet a tight tolerance might therefore buy more passes for the power test even when it can already afford the fresh probes.

Seeing zero failures in $`512` repetitions cannot establish a tiny worst-case failure probability. For independent trials with a common failure probability $`p`, the probability of zero failures equals $`(1-p)^{512}`. Inverting this expression at $`0.05` gives an upper endpoint about $`0.00583` for a one-sided 95 percent binomial interval in this zero-count case. This statement concerns replication on this input. The analytic bound covers an arbitrary fixed residual with independent tests.

## Bias with no sampling noise

For a third experiment put $`A_{ii}=64^{(i-1)/63}` and all other entries zero. The average logarithm is exactly $`(\log64)/2=\log8`. A normalized sign vector assigns equal mass to every diagonal entry. As a result the underlying spectral measure is deterministic, even though the signs are random. In exact arithmetic every starting sign pattern gives the same Lanczos coefficients. One can see this by commuting a diagonal matrix of signs through every recurrence step and observing that it preserves inner products.

The implementation takes thirty-two steps with two additional orthogonalization passes and stores the basis. At depths one, two, four and eight, the quadrature minus the true normalized trace was respectively $`0.65654`, $`0.22728`, $`0.04628` and $`0.0033254`. At sixteen it was $`2.43\cdot10^{-5}` and at thirty-two it was $`2.46\cdot10^{-10}`. The final orthogonality defect in spectral norm was about $`6.3\cdot10^{-16}`. The sign of the one-step error follows from concavity. The exact uniform bounds in Example 23.2 exceed the corresponding observed errors.

A thousand additional sign vectors at depth one would still use the logarithm of the arithmetic mean. The target is the logarithm of the geometric mean. This furnishes a deterministic example in which a standard error computed across probes can be zero while a large error persists. Monitoring successive depths can reveal that the probe samples share a bias. A guaranteed stopping test still needs a bound on the uncomputed remainder.

## Conditioning after the sketch

Let $`u,w` be the first two columns of $`H` and take

$$`A=[u,\ u+\eta w],\quad b=\eta w,\quad \eta=2^{-p}.`

The unique solution is $`(-1,1)^\top`. The determinant of $`A^\top A` equals $`\eta^2` and its trace is $`2+\eta^2`. Thus $`\kappa_2(A)` is asymptotic to $`2/\eta`. The entries of $`A` and $`b` are dyadic and exactly representable for all tested exponents. Forming the Gram matrix can nevertheless lose the small increment in the lower right entry.

Compare a direct normal-equations solve, the library least-squares routine on $`A`, and an explicitly transformed least-squares problem. For the last method use a single $`16` by $`64` Gaussian sketch scaled by $`1/4` throughout the sweep. Obtain $`R` from a thin QR of $`SA`, form $`C=AR^{-1}` by solving with $`R^\top`, solve the small-width problem with design $`C`, and recover the answer by solving with $`R`. Both least-squares calls use the library routine with its default rank threshold. This experiment does not time an iterative implementation.

At $`p=8,16` the normal equations returned exact coefficients on the reference platform. At $`p=24` their relative coefficient error was $`1`. At $`p=28,32,40` the normal-equations solver reported singularity. At $`p=40` the condition number of $`A` was about $`2.20\cdot10^{12}` while that of $`C` was $`1.9065`. The direct least-squares relative coefficient error was $`4.24\cdot10^{-7}` and the transformed error was $`4.24\cdot10^{-13}`. The ordering reversed at $`p=28`, with errors $`1.03\cdot10^{-10}` and $`1.74\cdot10^{-9}` respectively.

Conditioning of $`C` alone gives no bound on the entire computation. One also needs accuracy of the computed factors, application of the transformation, the reduced solve and recovery. The example has a specially aligned right-hand side and no inconsistent component. The analyses in \[D-Stab\] and \[D-E\] distinguish implementations and notions of stability. A defensible extension varies the angle of $`b` with the column space while recording both coefficient error and the residual in the original coordinates.

*Figure 24. Observed quadrature error and its bound.*

Both curves show error per coordinate for the geometric spectrum on $`[1,64]`. The vertical scale is the base-ten logarithm. The upper curve uses Proposition 23.1 and the lower uses the actual output saved in results.json.

## Problems for replication

*Exercise 24.1.* With the eigenvalues of $`D` fixed, does the Hadamard change maximize or minimize sign variance over real orthogonal changes of coordinates?

*Hint.* The squared Frobenius norm stays fixed.

*Solution 24.1.* Among all diagonals with fixed sum $`\tau`, Cauchy–Schwarz gives squared norm at least $`\tau^2/n`. The Hadamard construction attains equality. It therefore maximizes the off-diagonal squared norm and the variance. The eigenbasis minimizes both at zero.

*Exercise 24.2.* For independent validation with ten probes and $`c=2`, use the density bound of Chapter 21 to bound the chance of any miss in $`512` runs.

*Hint.* Apply a union bound after conditioning on each fitted basis.

*Solution 24.2.* The bound on one run is $`(\sqrt{2/\pi}/2)^{10}`. Multiplying by the number of runs gives $`512/(2\pi)^5`, about $`0.0523`. No independence across runs is needed for this bound. The binomial calculation earlier used an additional repeated-trials model.

*Exercise 24.3.* Explain the near constancy of the transformed condition number as $`p` changes.

*Hint.* Factor the two columns as an orthonormal block times a two-by-two triangular matrix.

*Solution 24.3.* Put $`U=[u,w]` and write $`A=UF` with $`F` invertible. For $`SA=QR`, the matrix $`FR^{-1}` equals $`(SU)^\dagger Q` if $`SU` has full column rank. The columns of $`Q` span the range of $`SU`. Thus the singular values of $`AR^{-1}` are the reciprocals of those of $`SU`, independent of $`F` in exact arithmetic. Rounding perturbs the relation.

*Exercise 24.4.* Design a paired comparison between two methods using the same random input in each trial. Identify the variance that should enter a standard error for the difference in mean squared errors.

*Hint.* Form one difference per trial.

*Solution 24.4.* Let $`d_i=e_{i,1}^2-e_{i,2}^2`. For independent pairs the estimator is $`\bar d` with estimated standard error $`s_d/\sqrt N` using the sample standard deviation of the differences. Expanding the variance introduces minus twice the covariance of the squared errors. Ignoring the pairing can overstate or understate uncertainty.

*Exercise 24.5.* The stored report labels a singular solve with a null. Why can replacing that value by zero reverse an experimental conclusion?

*Hint.* Compare the meanings of zero loss and failure to return an estimate.

*Solution 24.5.* Zero would count the failed solver as producing the correct coefficient vector. Averaging only successful cases changes the population under comparison as well. Report the failure fraction separately, then show the error distribution conditional on a returned solution. If the application requires a single cost, specify an explicit fallback and its cost before running the experiment.



# Research projects

The following projects have tractable starting cases and room for independent investigation. They are suggestions for experiments and proofs. The broader questions carry no claim of novelty. In each project, distinguish a prediction derived before the run from an explanation proposed after seeing the data.

## A crossover between two trace estimators

Take $`D=\operatorname{diag}(1,\alpha)` with $`0<\alpha<1`, and rotate it through an angle $`\theta` to obtain $`A`. For a budget of three products, compare three independent sign forms with Algorithm 20.1 using a single Gaussian image and one residual sign. This miniature problem already has two regimes.

The sign average has variance $`(1-\alpha)^2\sin^2(2\theta)/3` by Chapter 19. Conditional on the Gaussian image, let $`u` be a unit normal to that image. The residual matrix equals $`(u^\top A u)uu^\top`. If $`u` makes angle $`\phi` with the first coordinate axis, the conditional sign variance is $`(u^\top A u)^2\sin^2(2\phi)`. Given the image, both methods have conditional mean equal to the trace if the simple probes are independent of that image.

At $`\theta=0` the first variance vanishes. For the second, the image has a density, so both components of $`u` are nonzero almost surely. Positive definiteness gives a strict advantage to the simple average. For fixed $`\theta=\pi/4` and $`\alpha` tending to zero, a Gaussian vector has a nonzero component along the leading eigenvector almost surely. Its image direction therefore tends, up to sign, to the leading direction. The residual variance tends to zero by bounded convergence, while the simple variance tends to $`1/3`.

For sufficiently small fixed positive $`\alpha`, continuity supplies at least one crossing. There is a useful way to count crossings. Express the random normal in the eigenbasis and let its angle there be $`\psi`. Its projective distribution is invariant under reflection. The quantity $`w=(\cos^2\psi+\alpha\sin^2\psi)^2` is even. Expanding the sine square and averaging thus gives

$$`\frac12\mathbb E w-\frac12\cos(4\theta) \mathbb E[w\cos(4\psi)].`

Both variances are affine in $`\cos(4\theta)`, which decreases strictly on $`[0,\pi/4]`. The crossing in this regime is unique. An extension is to evaluate the two expectations analytically as functions of $`\alpha` and identify the entire range of spectral ratios with an interior crossing. In higher dimensions, rotate a single pair of eigenvectors and test which parts of the affine calculation survive.

## How much confidence should each step buy?

Suppose an iterative range approximation has a deterministic upper limit of $`J` certification attempts. At stage $`j`, a single fresh test product costs $`c_j>0`. Testing with a fixed multiplier gives a failure bound $`\exp(-a r_j)` with $`a>0` for $`r_j` probes. First imagine every stage will be reached. Set $`C=\sum_j c_j`. The continuous minimizer of total test cost under a sum of failure probabilities at most $`\delta` is

$$`\delta_j=\delta c_j/C,\qquad r_j=a^{-1}\log(1/\delta_j).`

To verify the allocation, substitute the formula for $`r_j` into the objective. The negative logarithm is strictly convex. The derivative in the $`j`th coordinate is $`-c_j/(a\delta_j)`, which is constant across coordinates at the proposed allocation. Increasing any failure allowance reduces cost, so the sum constraint is tight. Rounding the probe counts upward preserves feasibility and adds less than $`C` to the continuous cost.

In a real solver many late stages never run. If the reach probabilities $`\pi_j>0` are fixed independently of the allocation, replace each cost by $`\pi_j c_j` to minimize expected cost. The union bound with deterministic allowances still holds for conditional failure estimates. The difficult case is the one in which more probes increase the reported maximum and make later stages more likely. Then the reach probabilities themselves depend on the choices. A project can begin with two stages, a rank-one first residual of known norm and a deterministic second stage. The probability that the first maximum falls below a fixed threshold is a power of a scalar Gaussian interval probability. Compute the exact expected cost, enumerate integer probe counts, and compare the result to the fixed-reach prescription. Preserve a separate budget for the probability of accepting an inaccurate answer.

## A ledger for the cost of compression

Choose a sparse matrix whose row lengths vary by several orders of magnitude. Compare three strategies for a sequence of right-hand sides. One computes a full thin QR once. One forms a common sketched design and solves only in the sketch. One reuses a common preconditioner and iterates on each original problem. For each strategy record setup work $`F`, incremental work $`G` for one response, peak storage, product counts and passes. A comparison with $`q` responses has work $`F+qG` only if work per response is constant. For a solver with variable iteration count, use the observed sum instead.

For two constant-cost models with $`F_1>F_2` and $`G_1<G_2`, the first becomes cheaper at integer counts strictly greater than $`(F_1-F_2)/(G_2-G_1)`. This elementary calculation is a useful control. A measured crossing far from the prediction suggests looking for batched triangular solves, caching, initialization costs or a changed number of iterations. Report time to the required accuracy and make failures visible.

Now allow later responses to depend on previous fitted coefficients. An embedding on the design alone still controls a preconditioner for the entire sequence. A theorem for one fixed augmented design does not automatically cover the adaptive responses. One possible repair is to insist in advance that each response belongs to a specified low-dimensional subspace. Embed its sum with the design range. Prove that this event controls all residuals simultaneously and compare the resulting dimensions to a union bound for a predetermined finite list. Give the exact access assumptions needed to form the sketch of a response arriving after the design has disappeared.
-/

/-!
# 25. Signed updates and exact energy
-/

namespace C26.Embedding

/-!
## Two possible signs

Lemma 5.1 averages over independent signs with all
bucket destinations held fixed. We prove the result
for integer coefficients, including the case of
nonzero initial bucket values. Multiplying out the
number of sign choices keeps the calculation in
integers. The scalar identity also verifies the
energy of one unnormalized Hadamard butterfly from
Chapter 4.
-/

theorem butterfly (u v : Int) :
    (u + v)^2 + (u - v)^2 = 2 * (u^2 + v^2) := by
  grind

theorem mixedCancel (u v x y : Int) :
    (u + x) * (v + y) + (u - x) * (v - y)
      = 2 * (u * v + x * y) := by
  grind

variable {X : Type}

def energy (d : X → Int) : List X → Int
  | [] => 0
  | j :: bs => (d j)^2 + energy d bs

def mass : List (X × Int) → Int
  | [] => 0
  | z :: zs => z.2^2 + mass zs

theorem zeroEnergy (bs : List X) :
    energy (fun _ => 0) bs = 0 := by
  induction bs with
  | nil => rfl
  | cons j bs ih => simp [energy, ih]

theorem massAppend (xs ys : List (X × Int)) :
    mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons z zs ih => simp [mass, ih, Int.add_assoc]

/-!
## A bucket array

An array is a function on labels with decidable
equality. The list of measured buckets is finite
and will contain each destination exactly once.
The stream itself can revisit a destination
arbitrarily often.
-/

variable [DecidableEq X]

def update (d : X → Int) (i : X) (x : Int) :
    X → Int :=
  fun j => if j = i then d j + x else d j

theorem merge (d : X → Int) (i : X) (x y : Int) :
    update (update d i x) i y =
      update d i (x + y) := by
  funext j
  by_cases h : j = i <;> simp [update, h, Int.add_assoc]

theorem undo (d : X → Int) (i : X) (x : Int) :
    update (update d i x) i (-x) = d := by
  rw [merge]
  funext j
  simp [update]
  omega

theorem commute (d : X → Int) (i j : X) (x y : Int) :
    update (update d i x) j y =
      update (update d j y) i x := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp only [update, hi, hj, ite_true, ite_false] <;>
    grind

theorem unchanged (d : X → Int) (i : X) (x : Int)
    (bs : List X) (h : i ∉ bs) :
    energy (update d i x) bs = energy d bs := by
  induction bs with
  | nil => rfl
  | cons j bs ih =>
    have ne : j ≠ i := by
      intro e
      subst j
      exact h List.mem_cons_self
    have rest : i ∉ bs := by
      intro z
      exact h (List.mem_cons_of_mem _ z)
    rw [energy, energy, ih rest]
    simp [update, ne]

theorem oneChange (d : X → Int) (i : X) (x : Int)
    (bs : List X) (nd : bs.Nodup) (hi : i ∈ bs) :
    energy (update d i x) bs + (d i)^2 =
      energy d bs + (d i + x)^2 := by
  induction bs with
  | nil => simp at hi
  | cons j bs ih =>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with e | h
    · subst j
      rw [energy, energy, unchanged d i x bs nd.1]
      simp only [update, ite_true]
      omega
    · have ne : j ≠ i := by
        intro e
        subst j
        exact nd.1 h
      have step := ih nd.2 h
      rw [energy, energy]
      have same : update d i x j = d j := by
        simp [update, ne]
      rw [same]
      omega

theorem bothSigns (d : X → Int) (i : X) (x : Int)
    (bs : List X) (nd : bs.Nodup) (hi : i ∈ bs) :
    energy (update d i x) bs +
      energy (update d i (-x)) bs =
      2 * (energy d bs + x^2) := by
  have plus := oneChange d i x bs nd hi
  have minus := oneChange d i (-x) bs nd hi
  have pair := butterfly (d i) x
  rw [Int.sub_eq_add_neg] at pair
  omega

/-!
## Averaging over the entire sign tree

At each update the two branches use opposite
increments of equal size. The sum counts both
branches even if the increment is zero. Every
leaf has equal probability under independent fair
signs. The main theorem computes this sum without
enumerating its exponentially many leaves.
-/

def total (bs : List X) (d : X → Int) :
    List (X × Int) → Int
  | [] => energy d bs
  | z :: zs =>
      total bs (update d z.1 z.2) zs +
      total bs (update d z.1 (-z.2)) zs

theorem allSigns (bs : List X) (nd : bs.Nodup)
    (d : X → Int) (xs : List (X × Int))
    (cover : ∀ z ∈ xs, z.1 ∈ bs) :
    total bs d xs =
      2^xs.length * (energy d bs + mass xs) := by
  induction xs generalizing d with
  | nil => simp [total, mass]
  | cons z zs ih =>
    have hi : z.1 ∈ bs := cover z List.mem_cons_self
    have ht : ∀ y ∈ zs, y.1 ∈ bs := by
      intro y hy
      exact cover y (List.mem_cons_of_mem _ hy)
    rw [total, ih _ ht, ih _ ht, List.length_cons,
        Int.pow_succ, mass]
    have step := bothSigns d z.1 z.2 bs nd hi
    rw [← Int.mul_add, Int.mul_assoc]
    congr 1
    omega

theorem unbiased (bs : List X) (nd : bs.Nodup)
    (xs : List (X × Int))
    (cover : ∀ z ∈ xs, z.1 ∈ bs) :
    total bs (fun _ => 0) xs =
      2^xs.length * mass xs := by
  rw [allSigns bs nd _ xs cover, zeroEnergy,
      Int.zero_add]

end C26.Embedding

/-!
# 26. Normal equations in arbitrary finite dimensions
-/

namespace C26.Regression

/-!
## Vectors and fitted values

This laboratory checks exact identities used in
Chapters 8 and 11. Entries are rational. A vector is
an indexed family. Only its first n entries count in
a dot product of length n. A design is a family of rows
with the same convention. No rank condition is imposed.
-/

abbrev Vec := Nat → Rat
abbrev Design := Nat → Vec

def dot : Nat → Vec → Vec → Rat
  | 0, _, _ => 0
  | n + 1, x, y => dot n x y + x n * y n

def shift (x v : Vec) : Vec := fun i => x i + v i

def scale (x : Vec) (a : Rat) : Vec := fun i => x i * a

def fit (A : Design) (n : Nat) (x : Vec) : Vec :=
  fun i => dot n (A i) x

def col (A : Design) (j : Nat) : Vec := fun i => A i j

theorem dot_add (m : Nat) (x y z : Vec) :
    dot m x (shift y z) = dot m x y + dot m x z := by
  induction m with
  | zero => simp only [dot]; grind
  | succ m ih =>
    simp only [dot, shift] at *
    grind

theorem dot_scale (m : Nat) (x y : Vec) (a : Rat) :
    dot m x (scale y a) = dot m x y * a := by
  induction m with
  | zero => simp [dot]
  | succ m ih =>
    simp only [dot, scale] at *
    grind

theorem sq_add (n : Nat) (x v : Vec) :
    dot n (shift x v) (shift x v) =
    dot n x x + 2 * dot n x v + dot n v v := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [dot, shift] at *
    grind

theorem square_nonneg (t : Rat) : 0 ≤ t * t := by
  by_cases ht : 0 ≤ t
  · exact Rat.mul_nonneg ht ht
  · have hn : 0 ≤ -t := by grind
    have h := Rat.mul_nonneg hn hn
    grind

theorem sq_nonneg (n : Nat) (v : Vec) :
    0 ≤ dot n v v := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot]
    have h := square_nonneg (v n)
    grind

theorem sq_zero (n : Nat) (v : Vec)
    (h : dot n v v = 0) (i : Nat) (hi : i < n) :
    v i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dot] at h
    have hn := sq_nonneg n v
    have hs := square_nonneg (v n)
    by_cases he : i = n
    · subst i
      have hz : v n * v n = 0 := by grind
      exact (Rat.mul_eq_zero.mp hz).elim id id
    · apply ih _ (by omega)
      grind

theorem fit_add (A : Design) (n : Nat) (x v : Vec) :
    fit A n (shift x v) = shift (fit A n x) (fit A n v) :=
  funext fun i => dot_add n (A i) x v

theorem fit_succ (A : Design) (n : Nat) (v : Vec) :
    fit A (n + 1) v =
    shift (fit A n v) (scale (col A n) (v n)) := rfl

/-!
## From coordinates to a variational identity

The residual below is the fitted value minus the
response. This reverses the sign of the residual in
the book. The normal equations therefore use a plus
sign on the penalty term. The proof works column by
column, turning n scalar equations into cancellation
for every test vector.
-/

def normal (A : Design) (m n : Nat) (r x : Vec)
    (lam : Rat) : Prop :=
  ∀ j, j < n → dot m r (col A j) + lam * x j = 0

theorem cancel (A : Design) (m n : Nat) (r x v : Vec)
    (lam : Rat) (h : normal A m n r x lam) :
    dot m r (fit A n v) + lam * dot n x v = 0 := by
  induction n with
  | zero =>
    have z : dot m r (fit A 0 v) = 0 := by
      clear h
      induction m with
      | zero => rfl
      | succ i ih =>
        rw [dot, ih]
        simp only [fit, dot]
        grind
    rw [z, dot]
    grind
  | succ n ih =>
    have h0 : normal A m n r x lam := by
      intro j hj
      exact h j (by omega)
    have h1 := ih h0
    have h2 := h n (by omega)
    rw [fit_succ, dot_add, dot_scale, dot]
    grind

def residual (A : Design) (n : Nat) (x b : Vec) : Vec :=
  fun i => fit A n x i - b i

def cost (A : Design) (m n : Nat) (x b : Vec)
    (lam : Rat) : Rat :=
  let r := residual A n x b
  dot m r r + lam * dot n x x

theorem residual_add (A : Design) (n : Nat)
    (x v b : Vec) :
    residual A n (shift x v) b =
    shift (residual A n x b) (fit A n v) := by
  funext i
  simp only [residual, fit_add, shift]
  grind

/-!
## Excess loss and optimality

The ridge identity is the expansion at the beginning
of Chapter 11. Setting the penalty to zero yields the
orthogonal decomposition in Chapter 8. Optimality and
uniqueness here are conditional on having a solution
of the normal equations. These statements do not
supply a numerical solver or a rounding error analysis.
-/

variable (A : Design) (m n : Nat) (x v b : Vec)
variable (lam : Rat)

theorem ridge_excess
    (h : normal A m n (residual A n x b) x lam) :
    cost A m n (shift x v) b lam =
    cost A m n x b lam +
    dot m (fit A n v) (fit A n v) + lam * dot n v v := by
  have hc := cancel A m n _ x v lam h
  unfold cost
  rw [residual_add]
  dsimp only
  rw [sq_add, sq_add]
  grind

theorem pythagoras
    (h : normal A m n (residual A n x b) x 0) :
    cost A m n (shift x v) b 0 =
    cost A m n x b 0 +
    dot m (fit A n v) (fit A n v) := by
  have h0 := ridge_excess A m n x v b 0 h
  grind

theorem optimal (hl : 0 ≤ lam)
    (h : normal A m n (residual A n x b) x lam) :
    cost A m n x b lam ≤ cost A m n (shift x v) b lam := by
  rw [ridge_excess A m n x v b lam h]
  have hf := sq_nonneg m (fit A n v)
  have hr := Rat.mul_nonneg hl (sq_nonneg n v)
  grind

theorem unique_shift (hl : 0 < lam)
    (h : normal A m n (residual A n x b) x lam)
    (heq : cost A m n (shift x v) b lam =
           cost A m n x b lam) (i : Nat) (hi : i < n) :
    v i = 0 := by
  rw [ridge_excess A m n x v b lam h] at heq
  have hf := sq_nonneg m (fit A n v)
  have hv := sq_nonneg n v
  apply sq_zero n v _ i hi
  by_cases hz : 0 < dot n v v
  · have hp := Rat.mul_pos hl hz
    grind
  · grind

/-!
## One projection and one extremal polynomial

In Exercise 12.1 let x be the current error and v
the sampled row. The scalar t solves the projection
equation before relaxation. The next two results
check the decrease for any relaxation parameter and
the orthogonality after a full step. The final result
is the scalar certificate in Proposition 8.3.

The conclusions apply in exact rational arithmetic.
The sampling probabilities and the passage from
one projection to expected convergence are outside
these deterministic checks.
-/

theorem scaled_sq (t : Rat) :
    dot n (scale v t) (scale v t) =
    t * t * dot n v v := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [dot, scale] at *
    grind

theorem relaxed_projection (t w : Rat)
    (ht : dot n x v = t * dot n v v) :
    let y := shift x (scale v (-(w * t)))
    dot n x x - dot n y y =
    w * (2 - w) * (t * t * dot n v v) := by
  dsimp only
  rw [sq_add, scaled_sq, dot_scale, ht]
  grind

theorem dot_comm (a c : Vec) :
    dot n a c = dot n c a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, dot, ih]
    grind

theorem projected_orthogonal (t : Rat)
    (ht : dot n x v = t * dot n v v) :
    dot n v (shift x (scale v (-t))) = 0 := by
  rw [dot_add, dot_scale, dot_comm n v x, ht]
  grind

theorem sharp_gap (e g : Rat) :
    (1 - e^2) * (e^2 - (g - 1)^2) ≤ e^2 * g^2 := by
  have h := square_nonneg (g - 1 + e^2)
  grind

end C26.Regression

/-!
# 27. Orthogonal fits over exact coordinates
-/

namespace C26.Range

/-!
## A finite model with free dimensions

We verify the energy accounting in Chapters 13 and 18.
An array assigns rational vectors to column indices.
Only the first m entries of the first n columns enter
the losses. No assumption of independence, randomness
or full rank is needed for this deterministic step.
The recursive dot product is the Euclidean one.
-/

abbrev Vec := Nat → Rat
abbrev Mat := Nat → Vec

def sub (x y : Vec) : Vec := fun i => x i - y i

def dot : Nat → Vec → Vec → Rat
  | 0, _, _ => 0
  | m+1, x, y => dot m x y + x m * y m

def sq (m : Nat) (x y : Vec) : Rat :=
  dot m (sub x y) (sub x y)

theorem dot_sym (m : Nat) (x y : Vec) :
    dot m x y = dot m y x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dot, dot, ih, Rat.mul_comm]

theorem dot_sub (m : Nat) (x y z : Vec) :
    dot m (sub x y) z = dot m x z - dot m y z := by
  induction m with
  | zero => simp only [dot] <;> grind
  | succ m ih =>
    rw [dot, dot, dot, ih]
    simp only [sub]
    grind

theorem dot_nonneg (m : Nat) (x : Vec) :
    0 ≤ dot m x x := by
  induction m with
  | zero => simp only [dot] <;> grind
  | succ m ih =>
    rw [dot]
    have h : 0 ≤ x m * x m := by
      by_cases e : 0 ≤ x m
      · exact Rat.mul_nonneg e e
      · have t : 0 ≤ -(x m) := by grind
        have u := Rat.mul_nonneg t t
        grind
    grind

theorem expand_sq (m : Nat) (x y : Vec) :
    sq m x y =
    dot m x x + dot m y y - 2 * dot m x y := by
  unfold sq
  rw [dot_sub, dot_sym m x, dot_sym m y,
      dot_sub, dot_sub, dot_sym m y x]
  grind

/-!
## The two laws of a projector

An orthogonal projector is specified by idempotence
and symmetry for the finite dot product. We derive
orthogonality to every fixed vector and the exact
Pythagorean identity. These are the inputs to the
matrix statement of Proposition 13.1.
-/

structure Projector (m : Nat) where
  act : Vec → Vec
  idem : ∀ x, act (act x) = act x
  sym : ∀ x y, dot m (act x) y = dot m x (act y)

variable {m : Nat} (P : Projector m)

theorem normal (x y : Vec) (hy : P.act y = y) :
    dot m (sub x (P.act x)) y = 0 := by
  rw [dot_sub, P.sym, hy]
  grind

theorem fit_vector (x y : Vec) (hy : P.act y = y) :
    sq m x y =
    sq m x (P.act x) + sq m (P.act x) y := by
  rw [expand_sq, expand_sq, expand_sq,
      P.sym x (P.act x), P.idem, P.sym x y, hy]
  grind

theorem gram_split (x y : Vec) :
    dot m x y - dot m (P.act x) (P.act y) =
    dot m (sub x (P.act x)) (sub y (P.act y)) := by
  rw [dot_sub, dot_sym m x (sub y _), dot_sub,
      dot_sym m (P.act x) (sub y _), dot_sub,
      dot_sym m y x,
      dot_sym m (P.act y) x, dot_sym m y (P.act x),
      dot_sym m (P.act y) (P.act x),
      P.sym x y, P.sym x (P.act y), P.idem]
  grind


/-!
## The best constrained approximation

The loss is squared Frobenius distance. Fixed means
that every fitted column belongs to the projected
space. The predicate called allowed can express any
extra constraint, including a bound on rank.
-/

def loss (m : Nat) : Nat → Mat → Mat → Rat
  | 0, _, _ => 0
  | n+1, a, b =>
    loss m n a b + sq m (a n) (b n)

def project (a : Mat) : Mat := fun j => P.act (a j)

def fixed (n : Nat) (a : Mat) : Prop :=
  ∀ j, j < n → P.act (a j) = a j

theorem loss_nonneg (n : Nat) (a b : Mat) :
    0 ≤ loss m n a b := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, sq]
    have h := dot_nonneg m (sub (a n) (b n))
    grind

theorem matrix_split (n : Nat) (a b : Mat)
    (hb : fixed P n b) :
    loss m n a b = loss m n a (project P a)
      + loss m n (project P a) b := by
  induction n with
  | zero => simp only [loss] <;> grind
  | succ n ih =>
    have t : fixed P n b := by
      intro j hj
      exact hb j (by omega)
    rw [loss, loss, loss, ih t,
      fit_vector P _ _ (hb n (by omega))]
    simp only [project]
    grind

theorem least_loss (n : Nat) (a b : Mat)
    (hb : fixed P n b) :
    loss m n a (project P a) ≤ loss m n a b := by
  have h := matrix_split P n a b hb
  have t := loss_nonneg (m := m) n (project P a) b
  grind

theorem constrained (n : Nat) (a b c : Mat)
    (allowed : Mat → Prop)
    (hb : fixed P n b) (hc : fixed P n c)
    (ac : allowed c)
    (opt : ∀ d, fixed P n d → allowed d →
      loss m n (project P a) b ≤
      loss m n (project P a) d) :
    loss m n a b ≤ loss m n a c := by
  rw [matrix_split P n a b hb,
      matrix_split P n a c hc]
  have h := opt c hc ac
  grind

theorem nested (Q : Projector m)
    (cover : ∀ x, Q.act (P.act x) = P.act x)
    (n : Nat) (a : Mat) :
    loss m n a (project P a) =
    loss m n a (project Q a) +
    loss m n (project Q a) (project P a) := by
  apply matrix_split
  exact fun j _ => cover (a j)

/-!
The constrained comparison transfers optimality for
the projected data to the original data, as in the
proof of Proposition 13.1. The nested identity gives
the exact gain for adding columns to a range sample.
The library here does not compute a singular value
decomposition or establish its optimality.
-/


/-!
## A trace loss without eigenvalue computations

The Gram matrix records all pairs of column products.
In Proposition 18.1 take the array to be the square
root factor and the projector to be the sample
projector. The next statement identifies each entry
of the difference of Gram matrices. Its trace then
equals the squared projection loss. We do not need to
form the Gram matrix to evaluate the latter.
-/

def gram (m : Nat) (a : Mat) : Mat :=
  fun j i => dot m (a i) (a j)

def diff (a b : Mat) : Mat :=
  fun j => sub (a j) (b j)

def tr : Nat → Mat → Rat
  | 0, _ => 0
  | n+1, a => tr n a + a n n

theorem gram_diff (a : Mat) :
    diff (gram m a) (gram m (project P a)) =
    gram m (diff a (project P a)) := by
  funext j i
  exact gram_split P (a i) (a j)

theorem trace_loss (n : Nat) (a : Mat) :
    tr n (gram m a) -
      tr n (gram m (project P a)) =
    loss m n a (project P a) := by
  induction n with
  | zero => simp only [tr, loss] <;> grind
  | succ n ih =>
    rw [tr, tr, loss]
    have e : gram m a n n -
        gram m (project P a) n n =
        sq m (a n) (project P a n) :=
      gram_split P (a n) (a n)
    grind

theorem trace_monotone (Q : Projector m)
    (cover : ∀ x, Q.act (P.act x) = P.act x)
    (n : Nat) (a : Mat) :
    tr n (gram m (project P a)) ≤
    tr n (gram m (project Q a)) := by
  have h := nested P Q cover n a
  have e := trace_loss P n a
  have f := trace_loss Q n a
  have t := loss_nonneg (m := m) n
    (project Q a) (project P a)
  grind

/-!
The final comparison says that enlarging the range
cannot decrease the captured trace. The theorems
have arbitrary finite dimensions with rational
coordinates. They leave the construction of the
square root and the projector to the caller.
They do not assert that an arbitrary rational
positive matrix has a rational square root.
Gaussian laws and claims about floating point
accuracy remain separate from these proofs.
-/

end C26.Range

/-!
# 28. A finite proof of the sign estimator
-/

namespace C26.Trace

/-!
## The probability space in the kernel

We verify the sign case of Proposition 19.1 and the one-probe variance in Theorem 19.2. The dimension is arbitrary. Coefficients are rational and all averages are exact. A vector is a function on natural indices. Only the first n entries are used and coordinates start at zero. The recursion chooses both signs with equal weight at each new coordinate. No probabilistic identity is supplied to the kernel as an axiom.
-/

abbrev Vec := Nat → Rat
abbrev Mat := Nat → Nat → Rat

def setAt (z : Vec) (i : Nat) (t : Rat) : Vec :=
  fun j => if j = i then t else z j

def avg : Nat → (Vec → Rat) → Rat
  | 0, f => f (fun _ => 0)
  | n+1, f => avg n (fun z =>
      (f (setAt z n 1) + f (setAt z n (-1))) * (1/2))

def signs (n : Nat) (z : Vec) :=
  ∀ i, i < n → z i * z i = 1

theorem extend {n : Nat} {z : Vec} {t : Rat}
    (h : signs n z) (ht : t*t = 1) :
    signs (n+1) (setAt z n t) := by
  intro i hi
  unfold setAt
  split
  · exact ht
  · exact h i (by omega)

theorem avg_congr (n : Nat) (f g : Vec → Rat)
    (e : ∀ z, signs n z → f z = g z) :
    avg n f = avg n g := by
  induction n generalizing f g with
  | zero =>
    simp only [avg]
    exact e _ (by intro i hi; omega)
  | succ n ih =>
    rw [avg, avg]
    apply ih
    intro z hz
    rw [e _ (extend hz (by grind : (1:Rat)*1=1)),
        e _ (extend hz (by grind : (-1:Rat)*(-1)=1))]

theorem avg_const (n : Nat) (a : Rat) :
    avg n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (a+a)*((1:Rat)/2) = a := by grind
    simp only [avg, e, ih]

theorem avg_add (n : Nat) (f g : Vec → Rat) :
    avg n (fun z => f z + g z) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg, avg, ← ih]
    apply avg_congr
    intro z _
    grind

theorem avg_scale (n : Nat) (a : Rat) (f : Vec → Rat) :
    avg n (fun z => a * f z) = a * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg, ← ih]
    apply avg_congr
    intro z _
    grind

/-!
## Symmetry by a coordinate flip

Flipping one coordinate preserves the average. At the final coordinate the two branches simply exchange places. Earlier flips commute with the last assignment. The useful consequence is cancellation of every function odd under a single flip.
-/

def flip (i : Nat) (z : Vec) := setAt z i (-z i)

theorem swap_set (z : Vec) {i n : Nat} (h : i ≠ n)
    (t : Rat) :
    flip i (setAt z n t) = setAt (flip i z) n t := by
  funext j
  simp only [flip, setAt, ite_eq_right h]
  split <;> split <;> first | rfl | omega

theorem flip_last (n : Nat) (z : Vec) (t : Rat) :
    flip n (setAt z n t) = setAt z n (-t) := by
  funext j
  by_cases h : j = n <;> simp [flip, setAt, h]

theorem avg_flip (n i : Nat) (h : i < n) (f : Vec → Rat) :
    avg n (fun z => f (flip i z)) = avg n f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [avg, avg]
    by_cases e : i = n
    · subst i
      simp only [flip_last, Rat.neg_neg]
      apply avg_congr
      intro z _
      rw [Rat.add_comm]
    · simp only [swap_set _ e]
      exact ih (by omega) (fun z =>
        (f (setAt z n 1) + f (setAt z n (-1))) * (1/2))

theorem odd_zero (n i : Nat) (hi : i < n) (f : Vec → Rat)
    (e : ∀ z, f (flip i z) = -f z) : avg n f = 0 := by
  have h := avg_flip n i hi f
  have k : avg n (fun z => f (flip i z)) =
      avg n (fun z => (-1) * f z) := by
    apply avg_congr
    intro z _
    rw [e]
    grind
  rw [k, avg_scale] at h
  grind

theorem pair_moment (n i j : Nat) (hi : i < n) :
    avg n (fun z => z i * z j) =
      if i = j then 1 else 0 := by
  split
  · next h =>
      subst j
      rw [← avg_const n 1]
      apply avg_congr
      exact fun z hz => hz _ hi
  · next h =>
      apply odd_zero n i hi
      intro z
      simp [flip, setAt, Ne.symm h]
      grind



/-!
## The strict upper triangle

An edge is a pair of distinct indices written in increasing order. We enumerate a column by adding its entries from the bottom up. The membership and no-duplicate proofs matter because counting a cross term twice changes its variance.
-/

abbrev Edge := Nat × Nat

def column (j : Nat) : Nat → List Edge
  | 0 => []
  | i+1 => (i,j) :: column j i

def edges : Nat → List Edge
  | 0 => []
  | n+1 => column n n ++ edges n

theorem in_column (i j r s : Nat) :
    (r,s) ∈ column j i ↔ r < i ∧ s = j := by
  induction i with
  | zero => simp [column]
  | succ i ih =>
    simp only [column, List.mem_cons, Prod.mk.injEq, ih]
    omega

theorem in_edges (n : Nat) (e : Edge) :
    e ∈ edges n ↔ e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨r,s⟩ := e
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    simp only [edges, List.mem_append, in_column, ih]
    omega

theorem unique_column (i j : Nat) :
    (column j i).Nodup := by
  induction i with
  | zero => simp [column]
  | succ i ih => simp [column, in_column, ih]

theorem unique_edges (n : Nat) :
    (edges n).Nodup := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    rw [edges, List.nodup_append]
    refine ⟨unique_column _ _, ih, ?_⟩
    rintro ⟨i,j⟩ h b hb rfl
    rw [in_column] at h
    rw [in_edges] at hb
    simp only at hb
    omega

def term (w : Edge → Rat) (e : Edge) (z : Vec) :=
  w e * (z e.1 * z e.2)

theorem term_zero {n : Nat} (w : Edge → Rat) (e : Edge)
    (h : e ∈ edges n) : avg n (term w e) = 0 := by
  rw [in_edges] at h
  unfold term
  rw [avg_scale, pair_moment n _ _ (by omega)]
  simp [Nat.ne_of_lt h.1]

theorem term_square {n : Nat} (w : Edge → Rat) (e : Edge)
    (h : e ∈ edges n) :
    avg n (fun z => term w e z * term w e z) =
      w e*w e := by
  rw [← avg_const n (w e*w e)]
  apply avg_congr
  intro z hz
  rw [in_edges] at h
  have h1 := hz e.1 (by omega)
  have h2 := hz e.2 h.2
  unfold term
  grind

theorem mixed_zero {n : Nat} (w : Edge → Rat) (e d : Edge)
    (he : e ∈ edges n) (hd : d ∈ edges n) (ne : e ≠ d) :
    avg n (fun z => term w e z * term w d z) = 0 := by
  rw [in_edges] at he hd
  by_cases lt : e.2 < d.2
  · apply odd_zero n d.2 hd.2
    intro z
    simp [term, flip, setAt, Nat.ne_of_lt lt,
      Nat.ne_of_lt hd.1,
      Nat.ne_of_lt (Nat.lt_trans he.1 lt)]
    grind
  by_cases gt : d.2 < e.2
  · apply odd_zero n e.2 he.2
    intro z
    simp [term, flip, setAt, Nat.ne_of_lt gt,
      Nat.ne_of_lt he.1,
      Nat.ne_of_lt (Nat.lt_trans hd.1 gt)]
    grind
  have diff : d.1 ≠ e.1 := by
    intro h
    exact ne (Prod.ext h.symm (by omega))
  have h : d.2 ≠ e.1 := by omega
  apply odd_zero n e.1 (by omega)
  intro z
  simp [term, flip, setAt, diff, h,
    Ne.symm (Nat.ne_of_lt he.1)]
  grind


/-!
## From orthogonal pairs to variance

The noise is a weighted sum over edges. Its mean vanishes without any restriction on repeated edges. For the second moment we insist on distinct edges and use the mixed-moment calculation for the head against its entire tail.
-/

def noise (w : Edge → Rat) : List Edge → Vec → Rat
  | [], _ => 0
  | e :: rest, z => term w e z + noise w rest z

def energy (w : Edge → Rat) : List Edge → Rat
  | [] => 0
  | e :: rest => w e*w e + energy w rest

theorem noise_zero (n : Nat) (w : Edge → Rat)
    (l : List Edge) (h : ∀ e ∈ l, e ∈ edges n) :
    avg n (noise w l) = 0 := by
  induction l with
  | nil => exact avg_const n 0
  | cons e l ih =>
    change avg n (fun z => term w e z + noise w l z) = 0
    rw [avg_add, term_zero w e (h e (by simp)),
        ih (fun d hd => h d (by simp [hd]))]
    grind

theorem cross_zero (n : Nat) (w : Edge → Rat) (e : Edge)
    (l : List Edge) (h : ∀ d ∈ l, d ∈ edges n)
    (he : e ∈ edges n) (ne : e ∉ l) :
    avg n (fun z => term w e z * noise w l z) = 0 := by
  induction l with
  | nil => simp [noise, avg_const]
  | cons d l ih =>
    simp only [noise, Rat.mul_add, avg_add]
    rw [mixed_zero w e d he (h d (by simp)) (by grind),
        ih (by grind) (by grind)]
    grind

theorem second_moment (n : Nat) (w : Edge → Rat)
    (l : List Edge) (h : ∀ d ∈ l, d ∈ edges n)
    (u : l.Nodup) :
    avg n (fun z => noise w l z * noise w l z) =
      energy w l := by
  induction l with
  | nil => simp [noise, energy, avg_const]
  | cons e l ih =>
    rw [List.nodup_cons] at u
    have ht : ∀ d ∈ l, d ∈ edges n := by grind
    have he := h e (by simp)
    have id (a b : Rat) :
        (a+b)*(a+b) = a*a+2*(a*b)+b*b := by grind
    simp only [noise, energy, id, avg_add]
    rw [term_square w e he, avg_scale,
        cross_zero n w e l ht he u.1, ih ht u.2]
    grind

/-!
## The two trace identities

We represent a sign quadratic form by its expansion into its constant diagonal and its paired cross terms. For rational matrices with no symmetry assumption, each weight is the sum of the two transposed entries. The last formula specializes to four times the sum of upper-triangular squares for a symmetric matrix. Independence across repeated probes and the continuous Gaussian law are outside this finite argument.
-/

def trace (A : Mat) : Nat → Rat
  | 0 => 0
  | n+1 => trace A n + A n n

def weights (A : Mat) (e : Edge) :=
  A e.1 e.2 + A e.2 e.1

def estimate (A : Mat) (n : Nat) (z : Vec) :=
  trace A n + noise (weights A) (edges n) z

theorem unbiased (A : Mat) (n : Nat) :
    avg n (estimate A n) = trace A n := by
  unfold estimate
  rw [avg_add, avg_const, noise_zero _ _ _ (by simp)]
  grind

theorem variance (A : Mat) (n : Nat) :
    avg n (fun z => (estimate A n z - trace A n)^2) =
      energy (weights A) (edges n) := by
  have sq (x y : Rat) : (x+y-x)^2 = y*y := by grind
  simp only [estimate, sq]
  exact second_moment n _ _ (by simp) (unique_edges n)

/-!
## Checking the expansion against a double sum

We return to the matrix entries. The original quadratic form sums over every row and every column. Increasing the order by one adds a row, a column and a diagonal entry. On the sign cube the square in the diagonal entry disappears. The earlier expansion now follows by induction.
-/

def total : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

def form (A : Mat) (n : Nat) (z : Vec) :=
  total n (fun i => total n (fun j => z i * A i j * z j))

theorem total_add (n : Nat) (f g : Nat → Rat) :
    total n (fun i => f i + g i) =
      total n f + total n g := by
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih =>
    simp only [total, ih]
    grind

theorem noise_join (w : Edge → Rat) (l r : List Edge)
    (z : Vec) :
    noise w (l ++ r) z = noise w l z + noise w r z := by
  induction l with
  | nil => simp [noise] <;> grind
  | cons e l ih =>
    simp only [List.cons_append, noise, ih]
    grind

theorem new_column (A : Mat) (i n : Nat) (z : Vec) :
    noise (weights A) (column n i) z =
      total i (fun j => z j * A j n * z n) +
      total i (fun j => z n * A n j * z j) := by
  induction i with
  | zero => simp [noise, column, total] <;> grind
  | succ i ih =>
    simp only [column, noise, ih, term, weights, total]
    grind

theorem expansion (A : Mat) (n : Nat) (z : Vec)
    (hz : signs n z) : form A n z = estimate A n z := by
  induction n with
  | zero =>
    simp [form, total, estimate, trace, edges, noise]
    all_goals grind
  | succ n ih =>
    have diag := hz n (by omega)
    have prev := ih (fun i h => hz i (by omega))
    unfold form estimate at *
    simp only [total, total_add, trace, edges, noise_join,
      new_column]
    rw [prev]
    grind

theorem form_mean (A : Mat) (n : Nat) :
    avg n (form A n) = trace A n := by
  rw [← unbiased A n]
  apply avg_congr
  exact expansion A n

theorem form_error (A : Mat) (n : Nat) :
    avg n (fun z => (form A n z - trace A n)^2) =
      energy (weights A) (edges n) := by
  rw [← variance A n]
  apply avg_congr
  intro z hz
  rw [expansion A n z hz]

end C26.Trace

/-!
# 29. Certificates for shifted solves
-/

namespace C26.Solve
open C26.Regression

/-!
## A quadratic objective

Use B for the shifted matrix in Chapter 23. Only
its leading square of size n enters these identities.
We assume symmetry in bilinear form and a positive
lower bound a on the Rayleigh quotient. A trial
family is a predicate on vectors. Galerkin means
membership together with residual orthogonality.
No closure property is needed for the comparison.
-/

variable (B : Design) (n : Nat) (z y x : Vec)

def sub (v w : Vec) : Vec := fun i => v i - w i

theorem dot_sub (v : Vec) :
    dot n v (sub y x) = dot n v y - dot n v x := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [dot, sub] at *
    grind

theorem sub_dot (v : Vec) :
    dot n (sub y x) v = dot n y v - dot n x v := by
  rw [dot_comm, dot_sub, dot_comm n v y,
    dot_comm n v x]

theorem fit_sub :
    fit B n (sub y x) = sub (fit B n y) (fit B n x) :=
  funext fun i => dot_sub n y x (B i)

def symmetric : Prop :=
  ∀ v w, dot n v (fit B n w) = dot n w (fit B n v)

def energy (v : Vec) := dot n v (fit B n v)

def lower (a : Rat) : Prop :=
  ∀ v, a * dot n v v ≤ energy B n v

def defect (v : Vec) := sub z (fit B n v)

def value (v : Vec) :=
  2 * dot n z v - energy B n v

def galerkin (T : Vec → Prop) (v : Vec) : Prop :=
  T v ∧ ∀ w, T w → dot n w (defect B n z v) = 0

variable {B n z y x} {a : Rat}
variable {T U : Vec → Prop}

theorem on_trial (hy : galerkin B n z T y) (hx : T x) :
    dot n z x = dot n x (fit B n y) := by
  have h := hy.2 x hx
  unfold defect at h
  rw [dot_sub] at h
  rw [dot_comm]
  grind

theorem at_galerkin (hy : galerkin B n z T y) :
    value B n z y = dot n z y := by
  unfold value energy
  rw [on_trial hy hy.1]
  grind

theorem gap (hs : symmetric B n)
    (hy : galerkin B n z T y) (hx : T x) :
    dot n z y - value B n z x =
      energy B n (sub y x) := by
  unfold value energy
  rw [fit_sub, sub_dot, dot_sub, dot_sub,
    hs y x, on_trial hy hy.1, on_trial hy hx]
  grind

theorem positive (ha : 0 < a) (hl : lower B n a)
    (v : Vec) : 0 ≤ energy B n v := by
  have h := hl v
  have h0 := Rat.mul_nonneg (show 0 ≤ a by grind)
    (sq_nonneg n v)
  grind

theorem nested (hs : symmetric B n)
    (ha : 0 < a) (hl : lower B n a)
    (hx : galerkin B n z T x) (hy : galerkin B n z U y)
    (inc : ∀ w, T w → U w) :
    dot n z x ≤ dot n z y := by
  have h := gap hs hy (inc x hx.1)
  rw [at_galerkin hx] at h
  have h0 := positive ha hl (sub y x)
  grind

/-!
## An upper bound from the observed residual

A Galerkin answer for all vectors is an exact
solution in weak form. Its equation tested against
the error identifies the energy gap with a pairing
of error and residual. To bound that pairing,
subtract the scaled error from the residual and
expand its nonnegative squared length. This avoids
square roots and division in rational arithmetic.
-/

def exactFit (B : Design) (n : Nat) (z y : Vec) :=
  galerkin B n z (fun _ => True) y

theorem pairing (hy : exactFit B n z y) (x : Vec) :
    dot n (sub y x) (defect B n z x) =
      energy B n (sub y x) := by
  have h := on_trial (T := fun _ => True)
    (x := sub y x) hy trivial
  unfold energy defect
  rw [fit_sub, dot_sub, dot_sub, dot_comm n _ z, h]

theorem scaled_error (n : Nat) (r e : Vec) (a : Rat) :
    2 * a * dot n e r ≤
    dot n r r + a * a * dot n e e := by
  have h := sq_nonneg n (sub r (scale e a))
  rw [sub_dot, dot_sub, dot_sub, scaled_sq,
    dot_comm n (scale e a), dot_scale,
    dot_comm n r e] at h
  grind

theorem posterior (hs : symmetric B n) (ha : 0 < a)
    (hl : lower B n a) (hy : exactFit B n z y)
    (x : Vec) :
    let d := dot n z y - value B n z x
    let r := defect B n z x
    0 ≤ d ∧ a * d ≤ dot n r r := by
  dsimp only
  rw [gap hs (T := fun _ => True) hy trivial]
  refine ⟨positive ha hl _, ?_⟩
  have h := scaled_error n (defect B n z x) (sub y x) a
  rw [pairing hy x] at h
  have hl' := hl (sub y x)
  have hm := Rat.mul_nonneg (show 0 ≤ a by grind)
    (show 0 ≤ energy B n (sub y x) -
      a * dot n (sub y x) (sub y x) by grind)
  grind

theorem galerkin_bound (hs : symmetric B n)
    (ha : 0 < a) (hl : lower B n a)
    (hy : exactFit B n z y) (hx : galerkin B n z T x) :
    let d := dot n z y - dot n z x
    let r := defect B n z x
    0 ≤ d ∧ a * d ≤ dot n r r := by
  have h := posterior hs ha hl hy x
  dsimp only at h
  rw [at_galerkin hx] at h
  exact h

/-!
## Clipping a poor estimate

Exercise 23.4 permits clipping a negative objective
to zero even without trial orthogonality. The gap
can only shrink. These certificates presume a valid
lower spectral bound and exact rational entries.
They do not estimate rounding or sampling errors.
-/

theorem clip (hs : symmetric B n) (ha : 0 < a)
    (hl : lower B n a) (hy : exactFit B n z y)
    (x : Vec) :
    let d := dot n z y - max 0 (value B n z x)
    0 ≤ d ∧ d ≤ dot n z y - value B n z x := by
  have h := (posterior hs ha hl hy x).1
  have he := on_trial (T := fun _ => True)
    (x := y) hy trivial
  have hp := positive ha hl y
  unfold energy at hp
  dsimp only
  grind

end C26.Solve

/-!
# Source guide

\[A-MT\] Per-Gunnar Martinsson and Joel A. Tropp. Randomized Numerical Linear Algebra: Foundations and Algorithms. Survey of sketching and matrix approximation. [Source](https://arxiv.org/abs/2002.01387)

\[A-DG\] Sanjoy Dasgupta and Anupam Gupta. An Elementary Proof of a Theorem of Johnson and Lindenstrauss. Theorem 2.1 and Lemma 2.2. [Source](https://cseweb.ucsd.edu/~dasgupta/papers/jl.pdf)

\[A-NN\] Jelani Nelson and Huy L. Nguyễn. Lower bounds for oblivious subspace embeddings. Theorem 6. [Source](https://arxiv.org/abs/1308.3280)

\[A-H\] Joel A. Tropp. Improved Analysis of the Subsampled Randomized Hadamard Transform. Theorem 3.1, Lemma 3.3 and the coupon collector example. [Source](https://arxiv.org/abs/1011.1595)

\[A-Tail\] Joel A. Tropp. User-Friendly Tail Bounds for Sums of Random Matrices. Equation (2.6) and Corollary 5.2. [Source](https://arxiv.org/abs/1004.4389)

\[A-CW\] Kenneth L. Clarkson and David P. Woodruff. Low Rank Approximation and Regression in Input Sparsity Time. Sparse embeddings and fast multiplication. [Source](https://arxiv.org/abs/1207.6365)

\[A-OS\] Jelani Nelson and Huy L. Nguyễn. OSNAP: Faster numerical linear algebra algorithms via sparser subspace embeddings. Theorem 3. [Source](https://arxiv.org/abs/1211.1002)

\[A-DKM\] Petros Drineas, Ravi Kannan and Michael W. Mahoney. Fast Monte Carlo Algorithms for Matrices I: Approximating Matrix Multiplication. Lemma 4 and equation (8). [Source](https://doi.org/10.1137/S0097539704442684)

\[B-L\] P. Drineas, M. Magdon-Ismail, M. W. Mahoney and D. P. Woodruff. Fast approximation of matrix coherence and statistical leverage. Algorithm 1. [Source](https://arxiv.org/abs/1109.3843)

\[B-D\] P. Drineas, M. W. Mahoney, S. Muthukrishnan and T. Sarlós. Faster least squares approximation. Numerische Mathematik 117 (2011), §3.1. [Source](https://doi.org/10.1007/s00211-010-0331-6)

\[B-A\] D. Ahfock, W. J. Astle and S. Richardson. Statistical properties of sketching algorithms. §3.1, complete Gaussian sketching. [Source](https://arxiv.org/abs/1706.03665)

\[B-RM\] G. Raskutti and M. W. Mahoney. Statistical and Algorithmic Perspectives on Randomized Sketching for Ordinary Least-Squares. ICML (2015), pp. 617–625. [Source](https://proceedings.mlr.press/v37/raskutti15.html)

\[B-B\] H. Avron, P. Maymounkov and S. Toledo. Blendenpik. Supercharging LAPACK’s least-squares solver. SIAM Journal on Scientific Computing 32 (2010), pp. 1217–1236. [Source](https://dspace.mit.edu/entities/publication/5fda68e7-5bf9-4029-bdb1-4ddfcc30e712)

\[B-PS\] C. C. Paige and M. A. Saunders. LSQR. An algorithm for sparse linear equations and sparse least squares. ACM Transactions on Mathematical Software 8 (1982), pp. 43–71. [Source](https://web.stanford.edu/group/SOL/software/lsqr/lsqr-toms82a.pdf)

\[B-E\] A. El Alaoui and M. W. Mahoney. Fast Randomized Kernel Methods With Statistical Guarantees. §3.3, Definition 1. [Source](https://arxiv.org/abs/1411.0306)

\[B-SV\] T. Strohmer and R. Vershynin. A randomized Kaczmarz algorithm with exponential convergence. Theorem 2. [Source](https://arxiv.org/abs/math/0702226)

\[B-PW\] M. Pilanci and M. J. Wainwright. Iterative Hessian sketch. Fast and accurate solution approximation for constrained least-squares. Equation (24) and Theorem 2. [Source](https://arxiv.org/abs/1411.0347)

\[C-HMT\] N. Halko, P. G. Martinsson and J. A. Tropp. Finding structure with randomness. Probabilistic algorithms for constructing approximate matrix decompositions. §§3–5, 9–10. [Source](https://arxiv.org/abs/0909.4061)

\[C-MM\] C. Musco and C. Musco. Randomized block Krylov methods for stronger and faster approximate singular value decomposition. Theorem 1 and §§4–6. [Source](https://arxiv.org/abs/1504.05477)

\[C-Pr\] J. A. Tropp, A. Yurtsever, M. Udell and V. Cevher. Practical sketching algorithms for low-rank matrix approximation. Algorithm 4 and Theorem 4.3. [Source](https://arxiv.org/abs/1609.00048)

\[C-Str\] J. A. Tropp, A. Yurtsever, M. Udell and V. Cevher. Streaming low-rank matrix approximation with an application to scientific simulation. §§2 and 5. [Source](https://arxiv.org/abs/1902.08651)

\[C-CUR\] P. Drineas, M. W. Mahoney and S. Muthukrishnan. Relative-error CUR matrix decompositions. Theorem 2 and §§4–5. [Source](https://arxiv.org/abs/0708.3696)

\[C-PSD\] J. A. Tropp, A. Yurtsever, M. Udell and V. Cevher. Fixed-rank approximation of a positive-semidefinite matrix from streaming data. Theorem 4.1 and Appendix A. [Source](https://arxiv.org/abs/1706.05736)

\[C-Nys\] C. Musco and C. Musco. Recursive sampling for the Nyström method. §§2, 4.3, Algorithm 2 and Theorem 8, equation (14). [Source](https://arxiv.org/abs/1605.07583)

\[D-CK\] A. Cortinovis and D. Kressner. On randomized trace estimates for indefinite matrices with an application to determinants. Rademacher and Gaussian bounds and the log determinant. [Source](https://arxiv.org/abs/2005.10009)

\[D-HPP\] R. A. Meyer, C. Musco, C. Musco and D. P. Woodruff. Hutch++. Optimal stochastic trace estimation. Algorithm 1 and Theorem 5. [Source](https://arxiv.org/abs/2010.09649)

\[D-X\] E. N. Epperly, J. A. Tropp and R. J. Webber. XTrace. Making the most of every sample in stochastic trace estimation. Exchangeable estimators and diagonal estimation. [Source](https://arxiv.org/abs/2301.07825)

\[D-Q\] K. Wimmer, Y. Wu and P. Zhang. Optimal query complexity for estimating the trace of a matrix. Lower bounds in the quadratic-form model. [Source](https://arxiv.org/abs/1405.7112)

\[D-J\] S. Jiang, H. Pham, D. P. Woodruff and Q. Zhang. Optimal sketching for trace estimation. The nonadaptive matrix-vector model. [Source](https://arxiv.org/abs/2111.00664)

\[D-SLQ\] T. Chen, T. Trogdon and S. Ubaru. Analysis of stochastic Lanczos quadrature for spectrum approximation. Cumulative spectral measures and Wasserstein error. [Source](https://arxiv.org/abs/2105.06595)

\[D-Quad\] T. Chen, T. Trogdon and S. Ubaru. Randomized matrix-free quadrature. Unified and uniform bounds for stochastic Lanczos quadrature and the kernel polynomial method. [Source](https://arxiv.org/abs/2204.01941)

\[D-Stab\] M. Meier, Y. Nakatsukasa, A. Townsend and M. Webb. Are sketch-and-precondition least squares solvers numerically stable? Explicit application of the preconditioner and backward error. [Source](https://arxiv.org/abs/2302.07202)

\[D-E\] E. N. Epperly. Fast and forward stable randomized algorithms for linear least-squares problems. Iterative sketching in floating point. [Source](https://arxiv.org/abs/2311.04362)

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

Access models · 1.1, 5.1, 16.1, 20.5

Adaptive queries · 1.4, 8.5, 21.4

Affine changes of variables · 10.1, 23.1

Approximate matrix multiplication · 6.1, 6.5, 8.2

Averaging over signs · 19.2, 25.3, 28.1

Backward error · 1.5, 10.5, 24.5

Block Kaczmarz · 12.4

Block Krylov spaces · 15.4, 15.6, 22.2

Bounded variables · 23.3

Bucket assignment · 5.1, 5.2, 25.2

Chebyshev polynomials · 10.3, 15.4, 23.1

Chi-square variables · 2.1, 9.2, 14.3, 21.3

Cholesky and QR · 10.1, 18.3

Clipping a lower estimate · 23.6, 29.3

Coherence · 4.2, 7.1, 7.4

Collisions · 5.2, 5.4, 25.3

Column selection · 17.1, 17.2

Compressed regression · 8.1, 9.1

Condition numbers · 10.1, 18.5, 24.5

Conditional expectation · 9.1, 20.2, 21.4

Confidence amplification · 6.4, 20.5, 21.4

Conjugate gradients · 10.3, 23.4

CountSketch · 5.1, 5.3, 25.3

Coupon collector · 4.5, 7.4

Covering numbers · 3.2

Cross products · 6.5, 8.2

CUR decomposition · 17.3, 17.4

Diagonal estimation · 19.5

Effective dimension · 11.2, 18.4

Eigenvalue counting · 22.1, 22.5

Embedding dimension · 2.3, 3.3, 5.4

Energy preservation · 1.3, 5.2, 25.3

Excess loss · 8.2, 11.4, 26.3

Exchangeability · 20.4

Failure probability · 2.2, 14.4, 21.4

Finite precision · 1.5, 10.5, 18.3, 22.5, 24.5

Frobenius error · 6.2, 13.2, 14.2, 21.3

Galerkin approximation · 23.4, 29.1, 29.2

Gaussian quadrature · 22.2, 22.3

Gaussian sketch · 2.1, 3.3, 9.1, 14.1

Gram matrix · 1.1, 3.5, 5.3, 27.2

Hadamard transform · 4.1, 4.4, 24.2

Hessian sketch · 12.5

High probability · 1.4, 7.3, 14.4

Hoeffding inequality · 23.3

Holdout probes · 16.6, 21.1, 24.3

Hutch++ · 20.1, 20.3, 24.2

Hutchinson estimator · 19.1, 19.2, 24.2, 28.6

Independent probes · 19.1, 20.2, 21.4

Input sparsity · 1.1, 5.1, 10.2

Interpolative decomposition · 17.1, 17.2

Inverse moments · 9.2, 14.1

Inverse trace · 23.4, 23.5

Isotropy · 1.4, 19.1, 28.2

Iterative methods · 10.2, 12.1, 12.5

Johnson and Lindenstrauss · 2.3, 2.4, 3.1

Kaczmarz iteration · 12.1, 12.3, 26.4

Krylov subspace · 10.3, 15.4, 22.2

Lanczos recurrence · 22.2, 22.3, 24.4

Leverage scores · 7.1, 7.6, 11.3, 18.4

Log determinant · 23.1, 23.5, 24.4

Low-rank approximation · 13.2, 14.2, 16.3

LSQR · 10.4

Matrix Chernoff bound · 4.3, 7.3

Matrix functions · 22.1, 23.2

Matrix-vector products · 1.1, 13.1, 20.5

Moments of a spectral measure · 22.1, 22.3

Monte Carlo error · 6.2, 19.3, 24.1

Nested trial spaces · 27.3, 29.1

Nets · 3.2, 3.3

Normal equations · 8.2, 24.5, 26.2

Nyström approximation · 18.1, 18.2, 18.4

Oblivious embedding · 3.1, 3.4

One-pass algorithms · 1.1, 16.1, 16.4

Operator norm test · 13.6, 21.1

Orthogonal projection · 13.2, 20.1, 27.2

Oversampling · 14.2, 14.3, 16.2

Paired experiments · 24.1, 24.6

Penalized least squares · 11.1, 26.3

Polynomial filters · 15.4, 23.1

Power iteration · 15.1, 15.2, 21.2

Preconditioning · 10.1, 11.6, 18.5, 24.5

Prediction error · 8.2, 9.5

Principal angles · 15.3

Probability of failure · 3.3, 21.4

Probing the diagonal · 19.5

Projection cost · 13.2, 27.3

Pseudoinverse · 13.3, 14.1, 16.2

QR factorization · 10.1, 13.1, 24.5

Quadratic form · 19.1, 22.1, 28.6

Quadrature error · 22.4, 23.2, 24.4

Randomized SVD · 13.1, 14.2, 15.1

Rank deficiency · 8.6, 12.1, 17.4

Rectangle rule · 23.5

Regularization · 11.1, 18.4, 23.4

Relative error · 6.3, 14.2, 19.3

Reorthogonalization · 15.1, 22.5, 24.4

Residual certificate · 10.5, 21.1, 29.2

Ridge leverage · 11.2, 11.3, 18.4

Row rescaling · 7.2, 12.2

Sampling with replacement · 4.3, 6.1, 7.2

Shifted systems · 23.4, 23.5, 29.1

Sign cancellation · 25.1, 28.2, 28.4

Singular values · 1.2, 13.2, 15.3

Sketch and solve · 8.1, 9.3

Sparse embedding · 5.1, 5.5

Spectral measure · 22.1, 22.5

Statistical efficiency · 9.3, 9.5

Stopping rules · 10.5, 21.4

Streaming updates · 1.1, 16.1, 16.5

Subspace embedding · 3.1, 4.4, 7.3

Tail energy · 14.2, 18.2, 20.3

Trace estimation · 19.1, 20.1, 22.4, 24.2

Trace loss · 18.2, 27.4

Truncation · 13.2, 16.3

Uniform approximation · 22.4, 23.1

Validation · 16.6, 21.1, 24.3

Variance reduction · 6.6, 20.3, 24.2

Variational argument · 23.4, 29.1

Volume and column selection · 17.2

Wishart inverse · 9.2, 14.1

XTrace · 20.4

-/
