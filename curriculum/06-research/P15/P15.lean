import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# High-Dimensional Statistics

Estimation, selection and uncertainty

AItoBit Mathematics Series · Research · P15 · Working edition

# Preface

The largest observation in a survey of fifty independent, uninformative features is rarely ordinary. If we report the feature with the largest absolute standardized score and give it a conventional 95 percent normal interval, the interval covers its true zero mean less than eight percent of the time. A large sample does not fix the problem. In a Gaussian model one can increase the sample size by a factor of a thousand, rescale the means by their standard errors, and repeat precisely the same experiment.

This book asks what changes when a statistical procedure has many chances to be right or wrong. A search can make a rare fluctuation almost inevitable. It can also find a real pattern too weak to see one coordinate at a time. Shrinking thousands of estimates together can reduce their collective risk, even when each coordinate is measured independently. A method that predicts accurately can choose the wrong variables. A confidence interval that survives selection can have infinite expected length. Each conclusion comes from a different choice of target, loss and probability statement.

## How the four parts fit together

The first eight chapters begin with a normal means experiment. We calculate the cost of locating an unknown support and distinguish estimation, exact recovery and detection. A test that recognizes the presence of a sparse signal need not be able to name a single reliable coordinate. The same experiment leads to lower bounds through pairs, cubes, codes and mixtures. The last two chapters of the part ask what can be learned when even the right amount of regularization is unknown.

Chapters 9 through 16 move to regression. In the sequence experiment each coordinate has its own observation. In regression many coefficient vectors can have exactly the same fitted values. We derive the cone of errors that a penalized optimum can make, then ask whether the design can distinguish those directions. The distinction between selecting a support and estimating a linear functional will return when a confidence statement is required.

Chapters 17 through 24 make the unknown object a matrix or a direction. The best estimate of a covariance depends on whether the loss concerns one entry, all entries, an inverse, or a principal subspace. We follow a weak spike through a phase transition, compare the recovery of a low-rank array with and without missing entries, and examine what survives heavy tails and deliberate replacements.

Chapters 25 through 32 return to the problem of making a report. A single calibration can protect many intervals. Conditioning on the selection event gives another answer. A guarantee on the expected fraction of false discoveries gives still another. We develop these alternatives, then use orthogonal scores, ranks and auxiliary predictions to study what a learned function can contribute to an inferential procedure. Five reproducible experiments conclude the statistical text. Three longer research projects follow them.

## A seminar plan

*Statistical limits.* Read Chapters 1 through 6 in sequence. Compare the block prior in Chapter 5 with the product mixture in Chapter 6 before reading the confidence-set argument in Chapter 8. End with Chapter 21. The useful question for a final presentation is which loss or probability changes each time a threshold moves.

*Structure and algorithms.* Begin with Chapters 2, 7 and 9 through 11. Work out the failed sign recovery example in Chapter 12. Use Chapters 14 and 15 to separate the geometry of a penalty from curvature of a loss. Compare this analysis to nuclear-norm shrinkage and matrix completion in Chapters 22 and 23. Include the number of observations, the cost of the computation and the assumptions on the design in any comparison.

*Inference with a fitted model.* Start with Chapters 8 and 16. Read Chapters 25 through 31 in pairs or individually according to the intended report. Before consulting Chapter 32, predict the direction and approximate size of each failure. A useful seminar assignment is to change one assumption in an experiment and identify the exact proof step affected by that change.

# A guide to assumptions and notation

The catalogue prerequisite is P7, Mathematical Statistics. Readers should be comfortable with conditional expectation, likelihood ratios, convergence in probability, weak convergence and the central limit theorem. We use basic linear algebra including the spectral theorem, singular values and orthogonal projections. Chapter 2 derives the probability inequalities that recur most frequently. Results from empirical process theory, random matrix theory and contemporary statistics that we invoke without proof are identified in the text and linked in the source guide.

*Dimension.* The sample size is usually $`n` and the number of coordinates $`p`. The sparsity $`s` bounds a support size. All may vary together. In the sequence model a single vector has noise scale $`\tau=\sigma/\sqrt n`. In regression the design is $`n` by $`p`, the loss is normalized by $`2n` and $`\lambda` is the coefficient of the penalty. In a data matrix with observations in columns, as in Chapter 22, the dimensions are stated anew. The notation $`\log` denotes a natural logarithm.

*Norms.* A subscript on a vector norm ordinarily denotes its exponent. We use $`\|v\|_0` for the number of nonzero entries and $`\|v\|_n` for the root mean square of an observation vector in regression. For matrices the operator norm uses Euclidean lengths, the Frobenius norm squares and sums all entries, and the nuclear norm sums singular values. An entrywise maximum is written explicitly when confusion with an induced matrix norm is possible. For a function $`h`, its $`L^r` norm integrates $`|h|^r` against the stated population law before taking the $`r`th root.

*Rates.* A numerical constant $`C` can change from one bound to the next. Dependence on a model parameter is important when that parameter is allowed to move. Write $`a_n=O_{\Pr}(b_n)` when $`a_n/b_n` is bounded in probability, and $`a_n=o_{\Pr}(b_n)` when that ratio converges to zero in probability. A pointwise limit for every fixed law need not hold uniformly over a changing class. In a minimax statement the supremum over the class occurs before the limit.

*Conditioning.* A fixed-design regression statement takes probability over the response noise with the design fixed. A random-design guarantee can instead combine a design event and a noise event. A training-conditional prediction guarantee can still average over the calibration set. An experiment reporting its performance in one subgroup is asking yet another question. Whenever a proof conditions on some part of the data, identify what randomness remains before using independence or a tail bound.

## Reading the proofs and the source guide

All 136 numbered exercises include a hint and a solution. Some solutions finish an argument from the chapter. Others give counterexamples that explain why its assumptions enter. The subject index links to sections in their order of appearance, with page numbers in print. Figures are numbered by the chapters that contain them. The cover shows 256 independent unit-variance Gaussian observations with a shift of $`4.6` at nine predetermined positions. Gold marks the observations above the one-sided threshold $`\sqrt{2\log256}`. The colors encode the observed decisions, leaving the true support hidden.

The last seven chapters are executable Lean 4. They check finite decision bounds, sparse optimization inequalities, covariance identities, false discovery control, weighted ranks, orthogonal score expansions and optimal use of an auxiliary mean. Each chapter states the domain and assumptions of its calculations. The separate proof index gives the source line and print page of each declaration. The axiom report records its foundational dependencies.

The formal coverage has limits. For instance the rank proof checks the weighted comparison for a fixed bag of observations and its averaging over finite laws. Deriving the weights under a population sampling model requires the argument in Chapter 30. Continuous distributions, asymptotic limits, imported theorems and software experiments also rely on the statistical text. Citations to recent preprints identify research directions and claims made in those manuscripts. They should be read with their stated assumptions and version history. This working edition is offered for mathematical review.

*A replication exercise.* Run the companion studies once with their recorded seeds. Then change the number of candidate coordinates in the first experiment while keeping the signal identically zero. Compute the new coverage prediction before rerunning the code. In the fourth experiment change only the prevalence of the rare group. Check the pooled rate and the probability of obtaining an unbounded group interval separately. The stored data provide a check on the original runs. Preserve them when reporting a variation, and state which observations or random draws were shared between procedures.

# 1. A thousand means and one decision

A laboratory measures a panel of $`p` quantities on each of $`n` independent specimens. It can report each mean, identify a small set of altered quantities, or announce that at least one alteration exists. All three reports can begin with the same vector of sample averages. They expose the laboratory to different errors. Missing a tiny alteration matters little for total squared error and can make a claimed list of all altered quantities wrong. A test may reliably detect an alteration even when nobody can tell which coordinates changed.

How should a mathematical analysis specify the task before optimizing the report? We begin with a case in which every coordinate has an elementary solution in isolation. The first surprise is that assembling those solutions produces a decision that can be improved at every parameter value.

## Experiments, actions and risk

A statistical experiment is a measurable observation space together with a family of probability laws $`P_\theta`, indexed by $`\theta\in\Theta`. Its specification includes the information available to the statistician. Knowing a noise variance or knowing a bound on the number of nonzero coefficients changes that information. An estimand $`T(\theta)` is the quantity we want. A decision rule $`d` maps the observation measurably to an action. Its risk under a nonnegative loss $`L` is

$$`R(\theta,d)=\mathbb E_\theta L(T(\theta),d(X)).`

The expectation includes any auxiliary randomness used by the rule. We distinguish the realized loss on one data set from the risk over hypothetical repetitions. For squared Euclidean error, replacing a randomized estimate by its conditional mean given the data can only reduce risk, by the conditional variance identity, provided the mean exists and is an allowed action. A mean of two proposed subsets need not be a subset. The action space matters.

A rule is admissible if no competitor has risk at most as large everywhere and strictly smaller somewhere. A different criterion asks for the minimax risk

$$`\mathcal R(\Theta)=\inf_d\sup_{\theta\in\Theta} R(\theta,d).`

A probability law $`\pi` supported on $`\Theta` gives the lower bound

$$`\mathcal R(\Theta)\ge \inf_d\int R(\theta,d)\,d\pi(\theta).`

Indeed each supremum dominates the corresponding average. The infimum of the averages is the Bayes risk. Priors used for this lower bound can be chosen for mathematical convenience even when the scientific parameter is fixed. To establish an upper bound we exhibit a single implementable rule, with all tuning quantities available in the experiment.

For $`T(\theta)=\theta` and squared error, let $`m(X)=\mathbb E[\theta\mid X]` under a prior with finite second moment. Conditional on $`X`, expand the loss around $`m(X)`. The mixed term integrates to zero, leaving

$$`\begin{aligned} \mathbb E[\|\theta-d(X)\|_2^2\mid X] &=\mathbb E[\|\theta-m(X)\|_2^2\mid X]\\ &\quad+\|m(X)-d(X)\|_2^2. \end{aligned}`

Thus the posterior mean is optimal for unrestricted vector actions and the Bayes risk is the expected trace of the posterior covariance. A loss for selecting one label would instead ask for a label of greatest posterior probability. Chapter 5 will need both decisions under the same prior.

## The price of a coordinate

Suppose each specimen produces $`X_i\in\mathbb R^p` independently with law $`N(\theta,\sigma^2 I_p)` for known $`\sigma>0`. Write

$$`\begin{aligned} Y&=\frac1n\sum_{i=1}^n X_i=\theta+\tau Z,\\ \tau&=\sigma/\sqrt n,\qquad Z\sim N(0,I_p). \end{aligned}`

This is the Gaussian sequence experiment used throughout Part I. In it the coordinates are independent. Unless specified otherwise, logarithms are natural. Both $`p` and the parameter class can vary with $`n`. The scale $`\tau` keeps explicit how many independent observations produced each coordinate.

Why is it safe to work only with $`Y`? Choose an orthogonal transformation in specimen space with first row $`n^{-1/2}(1,\ldots,1)`. Applied to the data matrix it gives first row $`\sqrt n\,Y^\top` and remaining rows with mean zero. Gaussianity and the transformed covariance imply independence of all the rows, with covariance $`\sigma^2 I_p` for each. Starting with $`Y`, one can regenerate the remaining rows from their known law and invert the transformation. This simulates the full data exactly. Conversely averaging recovers $`Y` from the data. Under a criterion allowing randomized decisions the two experiments have identical attainable risks.

For the estimate $`d(Y)=Y` the sum of the coordinate risks is $`p\tau^2`. If $`p/n` stays away from zero and $`\sigma` is fixed, this total need not vanish, even though each coordinate becomes precise as $`n` grows. Reporting the loss per coordinate would divide the risk by $`p` and change the consistency question. We use total squared error unless another loss is stated explicitly.

*Proposition 1.1.* In the unrestricted Gaussian sequence experiment the minimax total squared error equals $`p\tau^2`.

*Proof.* The observation itself achieves the upper bound. Give $`\theta` the independent normal prior $`N(0,v^2 I_p)`. Completing the square in the product of prior and likelihood gives posterior mean $`aY` and covariance $`a\tau^2I_p`, where $`a=v^2/(v^2+\tau^2)`. Indeed the posterior precision is $`(v^{-2}+\tau^{-2})I_p` and the coefficient of $`\theta` in the linear part of the log density is $`Y/\tau^2`. The resulting Bayes risk $`pa\tau^2` is a lower bound for every $`v>0`. Let $`v` tend to infinity. This argument uses a sequence of proper priors, so each averaging step involves a genuine probability distribution.

An oracle knowing that $`\theta` lies in a fixed $`s`-dimensional linear subspace can project onto it. In orthonormal coordinates the same proof gives minimax risk $`s\tau^2`, since the orthogonal noise coordinates are independent of the informative ones. A promise that *some* $`s` coordinates contain all the signal does not reveal this subspace. The cost of that missing information is a main question of Chapters 3–5.

## Shrinking toward the origin

For a constant $`a`, expanding the error gives

$$`R(\theta,aY)=(1-a)^2\|\theta\|_2^2+a^2p\tau^2.`

The best choice at a given $`\theta` is $`\|\theta\|_2^2/(\|\theta\|_2^2+p\tau^2)`. The denominator equals $`\mathbb E_\theta\|Y\|_2^2`. This suggests shrinking more when the observed squared length is small. Substituting a random denominator into a constant-coefficient risk formula is unjustified because the multiplier and noise are dependent. The following identity measures that dependence.

*Lemma 1.2.* Let $`g:\mathbb R^p\to\mathbb R^p` be continuously differentiable with $`g` and its derivatives growing at most polynomially. For $`d(Y)=Y+g(Y)`,

$$`\begin{aligned} R(\theta,d)&=p\tau^2+\mathbb E_\theta\|g(Y)\|_2^2\\ &\quad+2\tau^2\mathbb E_\theta\operatorname{div}g(Y), \end{aligned}`

where $`\operatorname{div}g=\sum_j\partial_j g_j`.

*Proof.* The derivative of the normal density $`f` in coordinate $`j` equals $`-(y_j-\theta_j)f(y)/\tau^2`. Integrating the derivative of $`g_j f` in that coordinate gives zero by the boundary decay. The growth assumptions justify integration in all other coordinates. Hence $`\mathbb E_\theta[(Y_j-\theta_j)g_j(Y)]=\tau^2\mathbb E_\theta\partial_j g_j(Y)`. Sum and expand the squared loss. This is the normal integration by parts behind Stein's risk calculation \[A-Stein\].

*Theorem 1.3.* For $`p\ge3` and $`c\in\mathbb R`, set $`d_c(0)=0` and elsewhere let

$$`d_c(y)=\left(1-\frac{c}{\|y\|_2^2}\right)y.`

Its exact risk is

$$`\begin{aligned} R(\theta,d_c)&=p\tau^2\\ &\quad+\big(c^2-2c(p-2)\tau^2\big) \mathbb E_\theta\|Y\|_2^{-2}. \end{aligned}`

Consequently $`c=(p-2)\tau^2` gives a James–Stein estimate \[A-JS\] that strictly improves the risk of $`Y` at every $`\theta`.

*Proof.* The field $`g(y)=-cy/\|y\|_2^2` has squared norm $`c^2/\|y\|_2^2`. Differentiating yields divergence $`-c(p-2)/\|y\|_2^2` away from zero. To justify the singularity, replace the denominator by $`\|y\|_2^2+h` for $`h>0`. Lemma 1.2 applies. The squared norm and the absolute divergence are bounded respectively by $`c^2/\|y\|_2^2` and $`|c|(p+2)/\|y\|_2^2`. These bounds are integrable. On the unit ball the density is bounded and the radial integral is proportional to $`\int_0^1 r^{p-3}\,dr`, and on its complement the inverse square is bounded. The loss is dominated by twice the squared noise plus twice the bound on the squared field. Dominated convergence now gives the formula as $`h` decreases to zero. Minimizing the quadratic in $`c` proves the claim.

At $`\theta=0`, polar integration gives $`\mathbb E\|Y\|_2^{-2}=1/((p-2)\tau^2)` by integrating $`r^{p-2}e^{-r^2/(2\tau^2)}` by parts through its derivative. The risk falls to $`2\tau^2`. For $`p=100` this is a fiftyfold improvement at the origin. Yet Proposition 1.1 still forces the supremum risk to be $`100\tau^2`. Both rules are minimax and one is inadmissible. The example exposes a limitation of comparing rules only through the order of their largest risks.

The shrinkage rule uses the geometry of the whole vector. Its guarantee concerns a sum of errors. A scientist interested only in coordinate one should demand a separate argument before accepting it. The next exercises show how strongly the answer can depend on the estimand and the class.

## What a change of coordinates preserves

Let $`Q` be a known orthogonal matrix. Sending $`Y` to $`QY` turns the law at $`\theta` into the law at $`Q\theta`, and sending an estimate back by $`Q^\top` preserves Euclidean error. More precisely the rule $`d_Q(y)=Q^\top d(Qy)` satisfies $`R(\theta,d_Q)=R(Q\theta,d)`. Taking suprema and then infima, and using the reverse transformation, proves

$$`\mathcal R(Q\Theta)=\mathcal R(\Theta).`

This identity compares two tasks in which the parameter set is specified. It says nothing about a third task in which the orientation is unknown. Consider the coordinate axes and their rotations. A vector on the first axis can be estimated with risk $`\tau^2` if that axis is known. If its direction could be any unit vector and no length restriction is supplied, the union of the possible parameter spaces is all of $`\mathbb R^p`. The minimax cost is now $`p\tau^2`. Even though each candidate space is one dimensional, allowing a continuum of orientations with no further restriction consumes the entire advantage.

There is a similar issue with choosing the origin for shrinkage. For a fixed reference vector $`m`, translation gives the rule $`m+d_c(Y-m)`. Its risk at $`\theta` is the risk in Theorem 1.3 evaluated at $`\theta-m`. If $`m` comes from an independent pilot experiment, condition on the pilot to obtain the improvement over $`Y`, then average. Choosing $`m=Y` instead returns $`Y` identically. Conditioning on the chosen center in this last construction fixes the very noise to which the theorem would have been applied.

Here is a way to use part of the data as a center without an independent pilot. Project onto a specified subspace of dimension $`q` and leave that projection unchanged. In an orthonormal basis of its orthogonal complement apply James–Stein shrinkage to the remaining $`p-q` coordinates, assuming $`p-q\ge3`. The loss is the sum of the two block losses, and the second block has the normal sequence law in its own dimension. Hence the total risk is strictly below $`p\tau^2` throughout. Taking the first subspace to be the constant direction leaves the overall average intact and shrinks deviations toward that average.

## Exercises on decisions

*Exercise 1.1.* Suppose the parameter belongs to the Euclidean ball of radius $`B>0`. Find the smallest worst-case risk among scalar rules $`aY`. Show that it is within a factor two of the better of the zero rule and $`Y`. Is this a minimax lower bound over all rules?

*Hint.* The worst point for each fixed multiplier can be taken on the boundary.

*Solution 1.1.* Minimize $`(1-a)^2 B^2+a^2p\tau^2`. The derivative vanishes at $`a=B^2/(B^2+p\tau^2)` and the second derivative is positive. The risk is $`B^2p\tau^2/(B^2+p\tau^2)`. For positive $`u,v`, $`uv/(u+v)` lies between $`\min(u,v)/2` and $`\min(u,v)`. The scalar rule gives an upper bound over all rules. Limiting the competitors to scalar rules cannot give a lower bound for the unrestricted decision problem.

*Exercise 1.2.* Estimate $`T(\theta)=v^\top\theta` for a known vector $`v` on the unrestricted parameter space. Find the minimax squared error. What does this say about using the vector risk to judge one contrast?

*Hint.* Project the posterior covariance in Proposition 1.1.

*Solution 1.2.* The action $`v^\top Y` has constant risk $`\tau^2\|v\|_2^2`. For a centered spherical normal prior with variance $`b^2` per coordinate the posterior variance of the contrast is $`\tau^2 b^2\|v\|_2^2/(b^2+\tau^2)`. Let $`b` diverge to match the upper bound. A unit contrast costs only $`\tau^2` even with arbitrarily many nuisance coordinates. A bound of $`p\tau^2` inherited from the vector estimate would conceal this fact.

*Exercise 1.3.* For $`c>0` replace the multiplier in Theorem 1.3 by its positive part. Show that this strictly reduces the risk for every $`\theta` when $`p\ge3`.

*Hint.* On the ball where the original multiplier is negative, pair $`y` with $`-y` in the risk integral.

*Solution 1.3.* Write $`a(y)=1-c/\|y\|_2^2`. On the ball $`\|y\|_2^2<c`, the original loss minus that of zero is $`a(y)^2\|y\|_2^2-2a(y)y^\top\theta`. The first term has positive integral. For the second, $`a` is even and negative, and $`y^\top\theta` has the same sign as $`f_\theta(y)-f_\theta(-y)` by the Gaussian density formula. Pairing opposite points therefore gives a nonnegative contribution. Integrability follows from the inverse-square bound in Theorem 1.3. Outside the ball the actions agree.

*Exercise 1.4.* Suppose $`\theta` is known to equal $`t\mathbf 1` for some unknown $`t`. Compare the minimax risks for estimating $`\theta` under total squared loss and estimating $`t` under scalar squared loss. Compare both with treating all coordinates separately.

*Hint.* Normalize the constant vector before taking its inner product with $`Y`.

*Solution 1.4.* The normalized constant direction has coefficient $`\sqrt p\,t` observed with variance $`\tau^2`. The remaining directions contain only independent noise. Estimating that one coefficient has minimax risk $`\tau^2` by Proposition 1.1 in dimension one. This equals the vector risk of projecting onto the constant direction. Dividing the coefficient by $`\sqrt p` gives scalar risk $`\tau^2/p`, also minimax by the same scaling. Reporting $`Y` has vector risk $`p\tau^2`, and reporting any one coordinate for $`t` has risk $`\tau^2`.

# 2. How large is the largest noise coordinate?

If a laboratory examines ten thousand independent standard normal contrasts, a value above three standard deviations is almost inevitable. The expected number of positive exceedances at three is about $`13.5`. Yet the standard deviation of any prespecified contrast is still one. To calibrate simultaneous procedures we need a calculation that keeps the number of opportunities visible. To prove their limitations we need a lower tail estimate as well.

Throughout, $`\phi` denotes the density of a standard normal variable $`Z`, $`\Phi` its distribution function and $`\bar\Phi=1-\Phi`. The notation $`a_p=o(b_p)` for positive $`b_p` means $`a_p/b_p\to0`. We use $`o(1)` for deterministic quantities tending to zero.

## The missing factor in a Gaussian tail

Completing the square gives $`\mathbb E e^{tZ}=e^{t^2/2}`. For $`x>0`, Markov's inequality at $`t=x` yields $`\Pr(Z\ge x)\le e^{-x^2/2}`. For fine questions about maxima, the factor lost in this bound matters.

*Lemma 2.1.* For $`x>0`,

$$`\frac{x}{1+x^2}\phi(x)\le\bar\Phi(x) \le\frac{\phi(x)}x.`

*Proof.* Write $`\phi(u)=-\phi'(u)/u` in the integral from $`x` to infinity. Integration by parts gives

$$`\bar\Phi(x)=\frac{\phi(x)}x -\int_x^\infty \frac{\phi(u)}{u^2}\,du.`

The integral is nonnegative and at most $`\bar\Phi(x)/x^2`. Rearranging gives both bounds. In particular $`\bar\Phi(x)/(\phi(x)/x)` tends to one as $`x` diverges.

Suppose $`Z_1,\ldots,Z_p` are independent standard normals. Write $`M_p=\max_j Z_j` and $`u_p=\sqrt{2\log p}` for $`p\ge2`. For every real $`x`,

$$`\Pr(M_p\le x)=\Phi(x)^p \le \exp(-p\bar\Phi(x)).`

A union bound in the other direction gives $`\Pr(M_p>x)\le p\bar\Phi(x)`. These inequalities let us locate the maximum by determining where the expected number of exceedances passes through one.

*Proposition 2.2.* Both $`M_p/u_p` and $`\max_j|Z_j|/u_p` converge in probability to one. Moreover $`\Pr(\max_j|Z_j|>u_p)\to0`.

*Proof.* The last probability is at most $`2p\phi(u_p)/u_p=2/(\sqrt{2\pi}u_p)` by Lemma 2.1. For $`0<a<1`, put $`x=au_p`. The lower bound of the lemma gives

$$`p\bar\Phi(x)\ge \frac{au_p}{1+a^2u_p^2} \frac{p^{1-a^2}}{\sqrt{2\pi}}\to\infty.`

Thus $`M_p` exceeds $`au_p` with probability tending to one. The maximum absolute value dominates it, giving both assertions.

The upper argument uses only the marginal tails. If all variables coincide, the lower assertion fails. In that case the expected number above $`au_p` still diverges, yet the probability of even one exceedance vanishes. The count is either zero or $`p`. This distinction will recur for dependent families of tests.

## A second-order location

For the one-sided maximum set

$$`b_p=u_p-\frac{\log\log p+\log(4\pi)}{2u_p}.`

For each fixed real $`z` let $`x_p=b_p+z/u_p`. Squaring the expression gives

$$`\frac{x_p^2}2=\log p+z -\frac{\log\log p+\log(4\pi)}2+o(1).`

The discarded square has size $`O((\log\log p)^2/\log p)`, where $`O` denotes a bound by a fixed multiple for large $`p`. Substituting into $`\phi` and using $`x_p/u_p\to1` yields $`p\phi(x_p)/x_p\to e^{-z}`. Lemma 2.1 transfers the same limit to $`p\bar\Phi(x_p)`. Since $`\log(1-t)/t\to-1` as $`t\downarrow0`,

$$`\Pr\{u_p(M_p-b_p)\le z\}\to \exp(-e^{-z}).`

The leading order $`u_p` locates the maximum to relative error tending to zero. The correction matters for probabilities strictly between zero and one. For a desired one-sided exceedance probability $`\alpha` the limiting calibration uses $`z=-\log(-\log(1-\alpha))`. With fully specified independent Gaussian coordinates the exact finite-dimensional cutoff is $`\Phi^{-1}((1-\alpha)^{1/p})`. Using a limit when an exact computation is available makes sense primarily to understand the scale.

## Bounds that survive a change of law

Call a centered variable $`X` subgaussian with proxy $`v^2` if

$$`\mathbb E e^{tX}\le \exp(t^2v^2/2) \quad\text{for all real }t.`

The proxy can exceed the variance. A standard normal has proxy one, as does a fair random sign because $`\cosh t\le e^{t^2/2}`. Compare series coefficients using $`(2k)!\ge 2^k k!`. Independent centered subgaussian variables with proxies $`v_i^2` give a weighted sum with proxy $`\sum_i a_i^2v_i^2` by multiplying moment bounds at $`ta_i`. For a single variable with positive proxy, Markov's inequality optimized at $`t=x/v^2` gives the upper tail $`e^{-x^2/(2v^2)}` for $`x>0`. Apply it to $`-X` for the lower tail. A zero proxy forces a zero variable by taking arbitrarily large $`t`.

*Proposition 2.3.* Let $`X_1,\ldots,X_p` each have proxy $`v^2` with $`v>0`. For $`0<\delta<1`,

$$`\begin{aligned} \Pr\{\max_j|X_j|>v\sqrt{2\log(2p/\delta)}\} &\le\delta,\\ \mathbb E\max_j|X_j|&\le v\sqrt{2\log(2p)}. \end{aligned}`

*Proof.* Sum the two tails for each variable. For the expectation, Jensen's inequality and the bound on the exponential of a maximum by a sum give for $`t>0`

$$`\exp(t\mathbb E\max_j|X_j|) \le \sum_j \mathbb E(e^{tX_j}+e^{-tX_j}) \le 2p e^{t^2v^2/2}.`

Take logs, divide by $`t` and use $`t=\sqrt{2\log(2p)}/v`. Independence between coordinates is unnecessary.

For instance, suppose the $`n` observed rows are independent, and every centered entry has proxy $`\sigma^2`. Then each centered column average has proxy $`\sigma^2/n` regardless of dependence inside a row. Simultaneous absolute error at most $`h` follows with confidence $`1-\delta` if $`n\ge 2\sigma^2 h^{-2}\log(2p/\delta)`. If the rows are repeated copies of a single random row, the division by $`n` in the proxy fails. The two uses of dependence in this calculation are different.

## When large deviations cost more

Squared noise and likelihood terms often have exponential moments only locally. We isolate a useful one-sided bound.

*Lemma 2.4.* If $`V>0`, $`c\ge0` and

$$`\log\mathbb E e^{tX}\le \frac{Vt^2}{2(1-ct)}`

for $`t>0` with $`ct<1`, then for $`x>0`,

$$`\Pr\{X\ge\sqrt{2Vx}+cx\}\le e^{-x}.`

*Proof.* Set $`a=\sqrt{2x/V}` and $`t=a/(1+ca)`. Then $`1-ct=1/(1+ca)`. The log moment bound becomes $`x/(1+ca)`. Subtracting $`t(\sqrt{2Vx}+cx)` leaves exactly $`-x`, the desired Markov exponent.

*Theorem 2.5 (Bernstein bound).* Suppose independent mean-zero $`X_i` satisfy $`|X_i|\le B` almost surely and $`V=\sum_i\mathbb E X_i^2>0`. Then

$$`\Pr\left\{\left|\sum_i X_i\right| \ge\sqrt{2Vx}+\frac{Bx}3\right\}\le2e^{-x}`

for $`x>0`.

*Proof.* For $`k\ge2`, $`\mathbb E|X_i|^k\le B^{k-2}\mathbb E X_i^2`, and $`k!\ge2\cdot 3^{k-2}` by induction. Expand the exponential, use the centering to discard the linear term and sum the geometric upper bound for $`0<t<3/B`. This gives

$$`\mathbb E e^{tX_i} \le1+\frac{t^2\mathbb E X_i^2}{2(1-Bt/3)}.`

Taking logs uses $`\log(1+u)\le u`. Add across independent variables and apply Lemma 2.4 with $`c=B/3`. Repeat for the negatives and add probabilities.

For an average of binary observations with rare success probability $`q`, one has $`V=nq(1-q)` for the centered sum and $`B=1`. The bound for the average is therefore $`\sqrt{2q(1-q)x/n}+x/(3n)`. Replacing the variance by its maximum $`1/4` can make the square-root term much larger. The linear term remains significant when $`nq` is of order $`x` or smaller. An observed count of zero alone does not justify setting the unknown variance to zero.

## Quadratic noise

Let $`a_j\ge0` be fixed, with at least one positive weight, and put $`Q=\sum_j a_j(Z_j^2-1)` for independent standard normals. Write $`A^2=\sum_j a_j^2` and $`b=\max_j a_j`. The weighted chi-square inequalities of Laurent and Massart \[A-LM\] take the form

$$`\begin{aligned} \Pr(Q\ge2A\sqrt x+2bx)&\le e^{-x},\\ \Pr(Q\le-2A\sqrt x)&\le e^{-x}. \end{aligned}`

To prove the first inequality, integrate a normal density with its quadratic coefficient changed to obtain

$$`\log\mathbb E e^{tQ} =\frac12\sum_j[-2ta_j-\log(1-2ta_j)]`

when $`0<2tb<1`. For $`0\le u<1`, the series for $`-u-\log(1-u)` is at most $`u^2/(2(1-u))`. Thus the log moment is at most $`A^2t^2/(1-2bt)`. Lemma 2.4 gives the claim. For $`-Q`, use $`u-\log(1+u)\le u^2/2` for $`u\ge0`, which follows by integrating $`u/(1+u)\le u`. This yields $`A^2t^2` for every $`t>0` and removes the linear term.

The asymmetry reflects the fact that positive weights allow a single coordinate to become arbitrarily large on the upper side. Each summand has a finite lower endpoint. One can diagonalize a positive semidefinite matrix and apply this calculation to centered Gaussian quadratic forms because orthogonal transformations preserve independent standard normal coordinates.

## A variance estimate for many instruments

Suppose the rows of a data matrix are independent and identically distributed, and column $`j` has marginal law $`N(\theta_j,v_j^2)` with $`v_j>0`. No joint normal assumption across columns is needed. For $`n\ge2`, let $`\widehat v_j^2` denote the usual sample variance with denominator $`n-1`. A simultaneous relative error bound will allow us to replace unknown scales by estimates in a test.

For one column apply the orthogonal transformation of Chapter 1 in specimen space. The last $`n-1` transformed observations have zero means and independent normal noises of variance $`v_j^2`. Their squared length equals the centered sum of squares. Consequently $`(n-1)\widehat v_j^2/v_j^2` has the law of a sum of $`n-1` independent squared standard normals. Put $`x=\log(4p/\delta)`, $`h=x/(n-1)`, and apply the preceding two bounds with all weights one. A union bound gives simultaneously

$$`1-2\sqrt h\le\frac{\widehat v_j^2}{v_j^2} \le 1+2\sqrt h+2h`

with failure probability at most $`\delta/2`. For $`n-1>4x` the lower comparison is positive. We can solve it for $`v_j` and insert the resulting upper bound into simultaneous normal intervals. Indeed, with additional failure probability at most $`\delta/2`, all sample means $`\bar X_j` satisfy $`|\bar X_j-\theta_j|\le v_j\sqrt{2x/n}`. On the intersection,

$$`|\bar X_j-\theta_j|\le \widehat v_j\sqrt{\frac{2x}{n(1-2\sqrt h)}}`

for every $`j`. No independence between the two simultaneous events enters the proof. This makes the argument usable when the laboratory has shared sources of noise across instruments. The unknown scales disappear because the lower comparison prevents severe underestimation.

For $`p=1000` and $`\delta=0.05`, one has $`x=\log(80000)`, about $`11.29`. With $`n=101`, the multiplicative inflation relative to using $`\widehat v_j` as if exact is about $`1.75`. With $`n=1001` the inflation falls to about $`1.13`. Exact marginal Student intervals with a multiple-testing correction give another calibration for this Gaussian problem. The argument by intersection reveals which side of the variance estimate is critical and how its cost depends on $`p`.

If the observations in a column have only finite variance, the same reasoning needs a replacement for the chi-square step and for the Gaussian mean tail. This cannot be repaired by merely declaring the variance finite. A single very large observation can move an ordinary mean appreciably while occurring more often than an exponential bound predicts. When designing a simultaneous procedure it is worth listing every event that must hold across all columns and checking the probabilistic inputs separately.

## Choosing a confidence budget

Suppose the analyst will inspect a new batch of $`n` rows every week and may stop as soon as an interval excludes zero. An interval calibrated to a single fixed batch need not have its nominal error probability at that stopping time. Under a true zero mean and independent batches, a false exclusion with fixed probability $`\alpha>0` in each batch occurs eventually with probability one, since $`(1-\alpha)^k\to0`.

One remedy uses a separate error allowance $`\delta_k=\delta/(k(k+1))` for week $`k`. The sum telescopes to $`\delta`. Apply Proposition 2.3 within week $`k` with this allowance, assuming the same subgaussian marginal bound for every week. A countable union bound protects every column in every batch, hence the batch at any finite stopping time, with total failure probability at most $`\delta`. This argument needs no independence between weeks. Its radius grows with the logarithm of the number of weeks inside the square root. If each report instead uses the cumulative $`kn` independent rows, the same argument also divides the radius by $`\sqrt k` relative to a single batch with the same error allowance.

*Figure 2. When a fixed cutoff is applied many times.*

The chance of at least one exceedance is $`1-0.95^p` for $`p` independent tests of individual size $`0.05`. With perfect copies the chance stays at $`0.05`. The horizontal axis counts tests.

## Exercises on simultaneous deviations

*Exercise 2.1.* Find the limiting distribution of $`u_p(\max_j|Z_j|-b_p)` for the independent normals of this chapter. How should one change the centering to recover the same limit as the one-sided maximum?

*Hint.* Count both tails before taking the $`p`th power.

*Solution 2.1.* At $`x_p=b_p+z/u_p` the probability that one absolute value exceeds the cutoff is $`2\bar\Phi(x_p)` for large $`p`. Multiplying by $`p` gives limit $`2e^{-z}`, so the probability of no exceedance tends to $`\exp(-2e^{-z})`. Adding $`\log 2/u_p` to $`b_p` replaces $`z` by $`z+\log 2` inside this expression and gives $`\exp(-e^{-z})`.

*Exercise 2.2.* Let $`X_j=\sqrt\rho\,G+\sqrt{1-\rho}\,Z_j` with fixed $`0\le\rho\le1` and all underlying normals independent. Determine the probability limit of $`\max_j X_j/u_p`. Compare with the marginal union bound.

*Hint.* Take the common shift outside the maximum.

*Solution 2.2.* The maximum equals $`\sqrt\rho\,G+\sqrt{1-\rho}\,M_p`. After division by $`u_p` the first term tends to zero in probability by its bounded second moment. The second tends to $`\sqrt{1-\rho}`. Each marginal is standard normal, so a union bound gives the same upper scale $`u_p` for every $`\rho`. At $`\rho=1` it misses the order of the actual maximum.

*Exercise 2.3.* Let $`X` be centered and supported in $`[a,b]`. Prove it has subgaussian proxy $`(b-a)^2/4`. Use this to give a distribution-free simultaneous bound for averages of $`p` columns of independent rows with entries in $`[0,1]`.

*Hint.* Differentiate the log moment twice and bound a variance under a changed law.

*Solution 2.3.* For $`K(t)=\log\mathbb E e^{tX}`, boundedness permits differentiation. The second derivative is the variance of $`X` under density proportional to $`e^{tX}` relative to its original law. Under any such law the variance is no larger than the mean squared distance from $`(a+b)/2`, at most $`(b-a)^2/4`. Since $`K(0)=K'(0)=0`, integrating twice gives $`K(t)\le t^2(b-a)^2/8` for either sign of $`t`. A centered column average has proxy $`1/(4n)`, so Proposition 2.3 gives simultaneous radius $`\sqrt{\log(2p/\delta)/(2n)}`.

*Exercise 2.4.* Let $`Z` have $`p` independent standard normal entries and $`B` be a fixed real symmetric matrix with both positive and negative eigenvalues. Give a two-sided bound on $`Z^\top BZ-\operatorname{tr}B` in terms of the eigenvalues.

*Hint.* Retain the signed weights in the log moment calculation and bound the higher powers by absolute values.

*Solution 2.4.* Diagonalize $`B` and write its eigenvalues as $`\lambda_j`. Orthogonal invariance gives weights $`\lambda_j` in the sum defining $`Q`. Set $`A^2=\sum_j\lambda_j^2` and $`b=\max_j|\lambda_j|`. For $`|u|<1` the absolute sum of the series starting at order two is bounded by $`u^2/(2(1-|u|))`. Thus both log moments are bounded by $`A^2t^2/(1-2bt)` when $`0<2bt<1`. Lemma 2.4 gives absolute error at most $`2A\sqrt x+2bx` except on an event of probability at most $`2e^{-x}`.

# 3. Recovering a sparse vector

Consider $`p` noisy means and a budget for investigating a few promising coordinates. A natural strategy is to discard estimates close to zero. Doing so creates bias, which may be large for values near the cutoff. Retaining every large observation creates a second cost from exceptionally large noise variables at null coordinates. A thresholding rule has to price both mistakes.

Let $`Y=\theta+\tau Z` as in Chapter 1, with $`\tau=\sigma/\sqrt n>0`. Write $`S(\theta)=\{j:\theta_j\ne0\}` and denote its cardinality by $`\|\theta\|_0`. The zero subscript is conventional. This count fails the homogeneity property of a norm. Our parameter set is

$$`\Theta_s=\{\theta\in\mathbb R^p:\|\theta\|_0\le s\}, \qquad 1\le s\le p.`

There is no upper bound on a signal amplitude. Missing even one very large signal would be disastrous under total squared error. A useful bound must control how the probability of missing it decreases with its size.

## Hard and soft decisions

For a scalar $`y` and $`\lambda\ge0`, define hard and soft thresholding by

$$`\begin{aligned} H_\lambda(y)&=y\,\mathbf 1_{\{|y|>\lambda\}},\\ D_\lambda(y)&=\operatorname{sign}(y)(|y|-\lambda)_+. \end{aligned}`

Here $`u_+=\max(u,0)` and $`\operatorname{sign}(0)=0`. We use the same symbols for coordinatewise application. The hard rule preserves the magnitude of each retained coordinate. The soft rule moves every retained observation inward by exactly $`\lambda`. Both choose the same support except on immaterial choices of ties.

These rules solve two distinct optimization problems. For the hard rule minimize $`(y-a)^2/2+(\lambda^2/2)\mathbf 1_{\{a\ne0\}}`. Compare the value $`y^2/2` at zero with the value $`\lambda^2/2` at a nonzero observation $`a=y`. Choosing zero on a tie gives $`H_\lambda`. For the soft rule minimize $`(y-a)^2/2+\lambda|a|`. On the positive side the derivative vanishes at $`a=y-\lambda` if that number is positive. On the negative side it vanishes at $`a=y+\lambda` if negative. When neither condition holds, zero is the minimizer by the signs of the one-sided derivatives. Summing these scalar criteria gives the corresponding vector formulations. Separability here relies on observing the coefficients directly.

For either rule $`T` the pointwise inequality $`|T(y)-y|\le\lambda` gives

$$`|T(Y_j)-\theta_j|\le\lambda+\tau|Z_j|.`

This simple estimate avoids multiplying an unknown and unbounded signal amplitude by a poorly controlled probability of a miss. After squaring and averaging, each nonzero coordinate contributes at most $`\tau^2(t^2+2t+1)` for $`\lambda=\tau t`, since $`\mathbb E|Z_j|\le1`. At zero we can obtain a much smaller bound.

*Lemma 3.1.* For $`t>0`, the null risks in units of $`\tau^2` are

$$`\begin{aligned} r_H(t)&=2(t\phi(t)+\bar\Phi(t)),\\ r_D(t)&=2((1+t^2)\bar\Phi(t)-t\phi(t)). \end{aligned}`

Moreover $`r_D(t)\le4\phi(t)/t^3`.

*Proof.* Symmetry reduces both expectations to integrals over $`[t,\infty)` with a factor two. The integrands apart from the density are $`z^2` and $`(z-t)^2`. The first moment integral equals $`\phi(t)` and the second moment integral equals $`t\phi(t)+\bar\Phi(t)` by integration by parts. Expand the soft square to obtain the formulas. For its bound, put $`z=t+u`. Then

$$`r_D(t)\le2\phi(t)\int_0^\infty u^2 e^{-tu}\,du =\frac{4\phi(t)}{t^3},`

where we dropped $`e^{-u^2/2}` and integrated twice by parts.

## A bound with the leading constant

*Theorem 3.2.* Assume $`s<p` and set $`t=\sqrt{2\log(p/s)}` and $`\lambda=\tau t`. For either thresholding rule,

$$`\begin{aligned} \sup_{\theta\in\Theta_s} R(\theta,T) &\le \tau^2 s\left[(t+1)^2\right.\\ &\qquad\left.+\sqrt{2/\pi}(t+1/t)\right]. \end{aligned}`

In particular, along any sequence with $`p/s\to\infty` the supremum is at most $`(2+o(1))\tau^2s\log(p/s)`.

*Proof.* Bound each of at most $`s` active risks by the pointwise argument. Bound every remaining risk by the hard null risk, since $`|D_\lambda(y)|\le |H_\lambda(y)|`. Lemmas 3.1 and 2.1 give $`r_H(t)\le2(t+1/t)\phi(t)`. By design $`p\phi(t)=s/\sqrt{2\pi}`. Adding the costs proves the inequality. When $`t` diverges, all the terms other than $`t^2` in the bracket are negligible relative to it.

For all $`s` one can use the same rule when $`p/s\ge e` and otherwise return $`Y`. This gives a universal upper bound $`C\tau^2s\log(ep/s)`, including the dense endpoint. Indeed, in the first region $`t\ge\sqrt2` so the bracket is at most a fixed multiple of $`t^2`, and in the other $`p<es` while $`\log(ep/s)\ge1`. The extra one inside $`\log(ep/s)=1+\log(p/s)` records a cost even when no search is necessary. Chapter 5 proves a matching lower bound and the sharp asymptotic constant in the sparse regime. The connection between near sparsity and thresholding risk goes back to work including \[A-DJHS\].

For a numerical scale, take $`p=10^6`, $`s=100` and $`\tau=0.1`. The threshold is about $`0.429`. The leading risk term is about $`18.4`, compared with oracle risk $`1` if the active coordinates were revealed and risk $`10\,000` for $`Y`. The explicit bound, including the other terms, is about $`31.6`. These are different quantities. The leading term is useful for comparing a sequence of experiments, while the finite bound is a certificate at this particular dimension.

## Many tiny coefficients

The vector of true means may contain no exact zeros. To see what survives, consider a constraint $`\sum_j|\theta_j|^q\le B^q` with $`0<q<2`. The scalar soft threshold is continuous with slopes between zero and one away from its two corners. Consequently it is Lipschitz with constant one. Comparing a shifted and an unshifted noise realization gives

$$`|D_\lambda(\theta_j+\tau Z_j)-\theta_j| \le |D_\lambda(\tau Z_j)|+2|\theta_j|.`

Squaring gives an expected cost at most $`2\tau^2 r_D(t)+8\theta_j^2`. Together with the earlier active bound this yields, for $`t=\lambda/\tau\ge1`,

$$`\begin{aligned} R(\theta,D_\lambda) &\le 2p\tau^2 r_D(t)\\ &\quad+8\sum_j\min(\theta_j^2,\lambda^2)\\ &\le 2p\tau^2 r_D(t)+8B^q\lambda^{2-q}. \end{aligned}`

For the first step use the Lipschitz comparison on coordinates of magnitude at most $`\lambda` and the active bound $`\tau^2(t+1)^2\le4\lambda^2` on the others. For the second, $`\min(u^2,\lambda^2)\le|u|^q\lambda^{2-q}` follows by considering each side of the cutoff separately.

For example, take $`q=1` and put $`k=B/\tau`. If $`1\le k\le p/e`, choose $`t=\sqrt{2\log(p/k)}`. Then $`p\phi(t)=k/\sqrt{2\pi}`. Lemma 3.1 bounds the first term by $`8k\tau^2/(\sqrt{2\pi}t^3)` and the second is $`8k\tau^2t`. This bound uses a budget on total absolute signal and makes no reference to a smallest nonzero coordinate. The same argument estimates a transformed vector if the signal is small in this sense after a known orthogonal change of basis. One transforms the observations, applies soft thresholding and rotates back. The Gaussian noise remains standard in the new coordinates and the inverse rotation preserves the loss.

## A small risk does not give an exact list

Let every true signal be enormous. Even then the threshold of Theorem 3.2 can include many inactive coordinates. With exactly $`s` signals, the expected number of false positives is $`2(p-s)\bar\Phi(t)`. If $`s=\lfloor\sqrt p\rfloor`, Lemma 2.1 shows this grows like $`\sqrt{2/\pi}\,s/t`. Independence implies that the probability of no false positives is at most the exponential of the negative expectation and tends to zero. Each such mistake can be inexpensive in squared error, particularly under soft thresholding.

For an exact list we measure the risk $`\Pr_\theta(\widehat S\ne S(\theta))`. Small nonzero values arbitrarily close to zero make a uniform guarantee impossible. For example, compare $`\theta=0` with $`\theta=h e_1`. The data laws approach one another as $`h\downarrow0`, whereas the correct lists are distinct for every positive $`h`. Chapter 4 gives a quantitative testing bound for this pair. Here we assume exactly $`s` signals of absolute size at least $`a>0`, with $`1\le s<p`. Denote this smaller class by $`\Theta_{=s}(a)`.

*Proposition 3.3.* For $`0<\delta<1`, define

$$`u=\sqrt{2\log(4(p-s)/\delta)},\qquad v=\sqrt{2\log(2s/\delta)}.`

If $`a\ge\tau(u+v)`, selecting $`|Y_j|>\tau u` recovers the exact support with probability at least $`1-\delta`, uniformly on $`\Theta_{=s}(a)`. On the same event all selected signs are correct.

*Proof.* The chance that any null coordinate crosses the threshold is at most $`2(p-s)e^{-u^2/2}=\delta/2`. At an active coordinate multiply the observation by its true sign. Its mean is at least $`a` and the resulting noise is still centered normal of variance $`\tau^2`. Failure to exceed the positive threshold after this multiplication has probability at most $`e^{-v^2/2}`. A union bound over the active set completes the proof. The signs are used in the analysis alone.

## The weakest signal and the strongest null

There is a sharper asymptotic interpretation of the sum of the two square roots. Assume both $`s` and $`p-s` tend to infinity, and put

$$`b=\sqrt{2\log(p-s)}+\sqrt{2\log s}.`

*Theorem 3.4.* Fix $`0<\eta<1`. If $`a/\tau\ge(1+\eta)b`, the worst probability of a support error tends to zero for a threshold rule. If $`a/\tau\le(1-\eta)b`, the infimum over all rules of the worst probability of error tends to one. This leading separation agrees with the exact recovery scale studied in \[A-BN\].

*Proof.* For the upper bound use the threshold $`\tau\sqrt{2\log(p-s)}`. By Proposition 2.2 all inactive observations are within the threshold with probability tending to one. The largest adverse signed noise among the active coordinates is at most $`\tau\sqrt{2\log s}` with probability tending to one by the same result. The assumed gap makes every signed active observation exceed the threshold on their intersection.

For the converse restrict to signals all equal to $`a`, positive, and take the support uniformly among subsets of size $`s`. The posterior weight of a proposed subset $`J` is proportional to

$$`\exp\left(\frac a{\tau^2}\sum_{j\in J}Y_j\right),`

since its quadratic norm term is constant across subsets. A most probable support minimizes the conditional probability of any error. It selects the largest $`s` observations, with ties having probability zero. Conditional on any true support, success requires its lowest observation to exceed the largest null observation. In distribution the gap divided by $`\tau` is

$$`a/\tau-M_{p-s}-M'_s,`

where the two maxima are independent maxima of standard normal variables, the second using negated active noises. Each exceeds $`1-\eta/2` times its leading scale with probability tending to one. The gap is then negative under the assumed lower regime. Thus even the optimal average probability of success tends to zero. The worst error probability of any selector dominates its average error on this prior.

The converse uses knowledge of the common amplitude and sign to make the statistician's job easier. The upper bound handles either sign at each coordinate. Neither statement settles the narrow region where the leading terms cancel. The centering and fluctuation scales of Chapter 2 become relevant there.

*Figure 3. What is lost at the threshold.*

The horizontal axis is one observed coordinate, the vertical axis its estimate. Hard thresholding at one discards small values and keeps the rest. Soft thresholding moves both tails toward zero by one unit. The open circles mark excluded endpoints of the hard rule with a strict cutoff.

## Exercises on sparsity

*Exercise 3.1.* Improve the active-coordinate risk bound for soft thresholding to $`\tau^2+\lambda^2`. Show that the supremum over unrestricted scalar means attains this value as a limit.

*Hint.* Write $`D_\lambda(y)=y-g(y)` with $`g` the truncation of $`y` to $`[-\lambda,\lambda]`. Integrate by parts on three intervals.

*Solution 3.1.* The cross term is $`-2\mathbb E[(Y-\theta)g(Y)]`. The integration by parts of Lemma 1.2 holds piecewise and the internal boundary terms cancel by continuity. Hence the cross term equals $`-2\tau^2\Pr(|Y|<\lambda)`, which is nonpositive. Also $`g^2\le\lambda^2`. As $`\theta` tends to positive infinity the probability tends to zero and $`\mathbb E g^2\to\lambda^2` by bounded convergence after writing $`Y=\theta+\tau Z`. This gives the limit. The case $`\lambda=0` is immediate.

*Exercise 3.2.* A procedure retains every coordinate exceeding $`\tau\sqrt{2\log p}` in absolute value. For $`s=\lfloor p/\log p\rfloor`, show that its worst squared-error risk need not be within a constant factor of the bound achieved by tuning to $`s`.

*Hint.* Give all $`s` signals amplitude half the threshold and count missed signals.

*Solution 3.2.* The probability of missing any specified active coordinate tends to one since both boundaries in centered noise units recede from zero. Each miss costs $`\tau^2\log p/2`. By linearity the worst risk is at least $`(1-o(1))s\tau^2\log p/2` irrespective of the reported amplitudes on selected coordinates, provided omitted coordinates are set to zero. The tuned bound is of order $`s\tau^2\log\log p`. The ratio diverges.

*Exercise 3.3.* Take exactly one positive signal of size $`a` and $`p-1` nulls. Under a uniform prior on its location, compute the limiting optimal probability of correct selection when $`a/\tau=\sqrt{2\log(p-1)}+c` for fixed $`c`.

*Hint.* The centered null maximum differs from its leading term by a quantity tending to zero in probability.

*Solution 3.3.* The optimal selector chooses the largest observation. The second-order limit in Chapter 2 implies $`M_{p-1}-u_{p-1}\to0` in probability, since $`b_{p-1}-u_{p-1}\to0` and the fluctuations have scale $`1/u_{p-1}`. Conditional on the null maximum, success has probability $`\Phi(c+u_{p-1}-M_{p-1})`. This bounded quantity converges in probability to $`\Phi(c)`, hence its expectation converges to that value. The requirement that both block sizes diverge in Theorem 3.4 avoids this fixed active block.

*Exercise 3.4.* When $`s` is known, retain the $`s` largest absolute observations. Under the hypotheses of Proposition 3.3 does its support have the same guarantee? Show by example that reducing the output to exactly $`s` coordinates can be harmful when only an upper bound is known.

*Hint.* Compare the ordering of active and null observations on the event proved there.

*Solution 3.4.* On that event every active observation exceeds the threshold in magnitude and no null does, so the top $`s` rule has the same support and signs. With only an upper bound the true vector can be zero. A rule forced to report $`s\ge1` labels then makes a support error with probability one. Conversely a fixed cutoff chosen to control all $`p` null tails by a union bound can report the empty set correctly with high probability.

# 4. Turning estimation into a test

An estimator is often judged by evaluating its risk. A lower bound must judge every possible estimator, including procedures that have yet to be invented. A useful way to do this is to construct two scientific situations that demand different answers but generate nearly indistinguishable observations. If an estimate were accurate in both situations, it would provide a way to distinguish their laws. The best test tells us how often such a construction must fail.

We use densities relative to a common measure. Even for two arbitrary probability laws $`P,Q` we may take the dominating measure $`P+Q`. Write $`f,g` for their densities. A randomized test is a measurable function $`\psi` with values in $`[0,1]`. At observation $`x` it reports the second hypothesis with probability $`\psi(x)`. The two error probabilities are $`P\psi` and $`Q(1-\psi)`, where applying a law to a function means taking its expectation.

## The overlap of two laws

*Lemma 4.1.* Define total variation by $`\operatorname{TV}(P,Q)=\sup_B|P(B)-Q(B)|` over measurable events. Then

$$`\begin{aligned} \operatorname{TV}(P,Q)&=\frac12\int|f-g|,\\ \inf_\psi\{P\psi+Q(1-\psi)\} &=\int\min(f,g)\\ &=1-\operatorname{TV}(P,Q). \end{aligned}`

*Proof.* The integral of $`f-g` is zero, so its positive and negative parts have the same integral, equal to half the absolute integral. The set $`\{f\ge g\}` achieves the largest positive difference, and its complement the largest difference of opposite sign. For testing, the pointwise contribution $`\psi f+(1-\psi)g` is a convex combination. It is minimized by choosing the smaller density, achieved by $`\psi=\mathbf 1_{\{g>f\}}`. Finally $`2\min(f,g)=f+g-|f-g|`.

Under equal prior probabilities the average error is half this overlap. For unequal prior masses $`\pi` and $`1-\pi`, minimize the same expression with densities weighted by those masses. Confusion about a factor two often comes from interchanging a sum of two conditional error probabilities and their average. For identical laws the former has infimum one and the latter one half.

In the Gaussian sequence experiment compare $`\theta_0,\theta_1` at distance $`d=\|\theta_1-\theta_0\|_2>0`. Expanding the log likelihood ratio shows that the optimal test with equal costs compares

$$`\left\langle Y-\frac{\theta_0+\theta_1}2,\, \frac{\theta_1-\theta_0}d \right\rangle`

with zero. This scalar is normal with variance $`\tau^2` and mean $`-d/2` or $`d/2`. The two errors are both $`\bar\Phi(d/(2\tau))`. Thus any pair of means at a fixed multiple of the noise scale has an overlap bounded away from zero, independently of how many other coordinates we observe.

## The two-point method

*Theorem 4.2.* Let the two target values $`t_0,t_1` belong to a metric space with distance $`d>0` between them. For any estimator $`\widehat t` with values in that space,

$$`\max_{i=0,1}P_i\{\operatorname{dist}(\widehat t,t_i)\ge d/2\} \ge\frac{1-\operatorname{TV}(P_0,P_1)}2.`

For expected squared distance one has the stronger direct bound

$$`\max_{i=0,1}\mathbb E_i\operatorname{dist}(\widehat t,t_i)^2 \ge\frac{d^2}{4}(1-\operatorname{TV}(P_0,P_1)).`

*Proof.* Construct a test by choosing a closest target to the estimate, resolving ties deterministically. An error requires distance at least $`d/2` from the true target by the triangle inequality. Average the two probabilities and apply Lemma 4.1. For squared loss, write $`a,b` for the two distances from the estimate. Pointwise $`a+b\ge d` implies $`a^2+b^2\ge d^2/2`. Integrating the sum of losses against the smaller density bounds the sum of risks below by $`d^2\int\min(f,g)/2`. Divide by two. Randomized estimates satisfy the same inequality by averaging the pointwise calculation over their conditional action distribution.

This is Le Cam's two-point method. For a comparison with the other lower-bound techniques used here see \[A-Yu\]. Multiplying just the probability bound by $`d^2/4` would lose another factor two in expected loss. For identical laws and real targets a constant report at their midpoint achieves the direct bound.

Consider the Gaussian sequence class $`\Theta_1`. Choose the two points $`0,2\tau e_1`. The lower bound for vector squared error is $`2\tau^2\bar\Phi(1)`, about $`0.317\tau^2`. It proves a nonzero cost even when the possible active coordinate is known. It has missed the logarithmic cost of finding an unknown coordinate among $`p`. Increasing the distance between two points cannot supply that logarithm, because the Gaussian overlap declines exponentially once $`d/\tau` is large.

For exact support on the same class choose $`0,h e_1` and take the target to be the support under the discrete metric. The first inequality gives worst error at least $`\bar\Phi(h/(2\tau))`. As $`h` decreases to zero this approaches one half. A uniform exact recovery claim therefore needs a restriction on small signals.

## A finite experiment in integer arithmetic

The overlap proof has a version that needs neither integration nor division. Take a finite list of outcomes $`x`, each with two nonnegative integer weights $`f(x),g(x)`. Suppose the weight totals agree and equal $`N>0`. Divide each weight by $`N` to interpret these as probability laws. For integer targets $`u,v` and a scalar report $`a(x)` let $`R_f,R_g` denote the two sums of weighted squared errors before normalization. Put $`W=\sum_x\min(f(x),g(x))`. Then

$$`4\max(R_f,R_g)\ge (u-v)^2 W .`

Indeed the identity

$$`\begin{aligned} 2((a-u)^2+(a-v)^2) &=(u-v)^2\\ &\quad+(2a-u-v)^2 \end{aligned}`

can be multiplied by the smaller weight at each outcome. Replacing that weight by the corresponding larger weight wherever applicable only increases the left side. Summing and bounding the sum of two risks by twice their maximum proves the claim. Dividing by $`4N` recovers Theorem 4.2. The integer inequality itself does not require equal totals. The Lean chapter on finite decisions uses this unnormalized form.

As a small experiment, take weights $`(4,1,0)` and $`(0,1,4)` at three outcomes and targets $`-2,2`. An observation at either extreme identifies the true target. At the middle outcome both weights are one. Report zero there and the identified target at either extreme. The two unnormalized risks are both four. The overlap weight is one, so the displayed bound is attained with equality. After normalization the minimax squared error is $`4/5`. Always deciding for a single target at the ambiguous outcome would quadruple the larger of these two risks.

## Comparing laws without an explicit test

Several bounds permit calculation when the optimal decision region has a complicated shape. Define the affinity and squared Hellinger distance in the following convention,

$$`A(P,Q)=\int\sqrt{fg},\qquad H^2(P,Q)=2-2A(P,Q).`

Cauchy–Schwarz applied to $`|\sqrt f-\sqrt g|(\sqrt f+\sqrt g)` gives

$$`\operatorname{TV}(P,Q)\le\sqrt{1-A(P,Q)^2}.`

Indeed the two integrals of squares are $`2-2A` and $`2+2A`. The affinity of product laws is the product of the individual affinities by factorization of the integrand. In repeated experiments this converts a bound near one into an explicit sample-size dependence.

If $`P` has density ratio $`L=dP/dQ`, define

$$`D(P\|Q)=\mathbb E_P\log L,\qquad \chi^2(P\|Q)=\mathbb E_Q(L-1)^2.`

The first is relative entropy and the second is chi-square divergence. If absolute continuity fails, set both to infinity. On the support of $`P`, the affinity equals $`\mathbb E_P L^{-1/2}`. Jensen's inequality therefore gives $`A\ge e^{-D(P\|Q)/2}` for finite relative entropy. Also $`\operatorname{TV}(P,Q)=\mathbb E_Q|L-1|/2\le\sqrt{\chi^2(P\|Q)}/2`. Consequently either small relative entropy or a small second moment of the centered likelihood ratio suffices for indistinguishability.

For independent repetitions relative entropies add since log likelihood ratios add. The uncentered second moment $`1+\chi^2` multiplies because the likelihood ratios multiply. For Gaussian laws with common covariance $`\tau^2I_p` the likelihood ratio of a shift $`h` relative to zero is

$$`L_h(Y)=\exp\left( \frac{\langle h,Y\rangle}{\tau^2} -\frac{\|h\|_2^2}{2\tau^2} \right).`

Taking its logarithm under the shifted law gives divergence $`\|h\|_2^2/(2\tau^2)`. Under the null, the Gaussian exponential moment yields the useful identity

$$`\mathbb E_0 L_hL_k=e^{\langle h,k\rangle/\tau^2}.`

Putting $`k=h` gives $`1+\chi^2`. Keeping distinct shifts will be essential when comparing one null with a mixture of many alternatives.

## A nuisance parameter and a useful mixture

Suppose each of two collections of parameters carries a distribution $`\pi_i` and the corresponding mixture law of the data is $`Q_i`. If every member in collection $`i` has target $`t_i`, then Theorem 4.2 applies to the two mixtures. Indeed the risk computed under $`Q_i` equals the average over that collection. Each such average is bounded above by the largest original risk. A mixture law need not itself be an observation law in the original model. What matters is that its risk has this averaging interpretation.

Take $`T(\theta)=\|\theta\|_2^2`. Compare the zero mean with vectors having all coordinates independently equal to $`a` or $`-a` with probability one half. Each alternative has target $`pa^2`. Under the null the second moment of the mixture likelihood ratio is the average of $`\mathbb E_0 L_hL_k` over two independent such vectors. Their coordinatewise products are independent fair signs times $`a^2`. Thus

$$`1+\chi^2(Q_1\|Q_0) =\cosh(a^2/\tau^2)^p \le e^{pa^4/(2\tau^4)}.`

Set $`a=\tau p^{-1/4}`. The total variation is at most $`\sqrt{e^{1/2}-1}/2<1/2`. Theorem 4.2 gives a lower bound $`p\tau^4/8` for squared error in estimating the squared norm on this finite class. Each alternative is far from zero compared with a single noise standard deviation, yet the unknown signs prevent a reliable aggregate distinction. A single fixed direction with that length would have been much easier to detect.

## Adding errors across a cube

The preceding mixture treats all the alternatives as having one estimand. Sometimes a single parameter encodes many separate decisions. We can charge for the difficulty of each while preserving a common average over parameters.

*Theorem 4.3 (Assouad bound).* Index parameters by $`\omega\in\{-1,1\}^m`. Let $`Q_{j,+}` and $`Q_{j,-}` be the uniform mixtures of the observation laws over the two faces with bit $`j` fixed. Suppose every action $`a` can be decoded measurably into $`m` signs $`b(a)` and

$$`L(\omega,a)\ge c\sum_{j=1}^m \mathbf 1_{\{b_j(a)\ne\omega_j\}}`

with $`c>0`. Then minimax risk is at least

$$`\frac c2\sum_{j=1}^m \big(1-\operatorname{TV}(Q_{j,+},Q_{j,-})\big).`

*Proof.* Use the uniform prior on the cube. Average the pointwise loss bound over data and parameters. For bit $`j` the average error is exactly the equal-prior testing error for the two face mixtures, hence is at least half their overlap. Add these contributions. Each action has the stated decoding, so the resulting bound survives the infimum over all decision rules.

A convenient upper bound on the face distance is the average distance between matched vertices differing only at bit $`j`. To see this, pair the terms in the two mixtures in that order and apply the triangle inequality to the density differences before integration. The same nuisance bits occur on both sides of each pair, which can make the pairwise calculation much simpler.

Apply the theorem with $`m=s` to means whose first $`s` coordinates equal $`a\omega_j`, $`a>0`, and remaining coordinates vanish. Decode a sign from each reported coordinate. A wrong sign costs at least $`a^2`, ties included whenever decoded incorrectly. Neighbors are at Euclidean distance $`2a`. The Gaussian overlap calculation gives

$$`\mathcal R(\Theta_s)\ge s a^2\bar\Phi(a/\tau).`

Unlike the single-pair bound, this scales linearly in the number of uncertain coordinates. It still uses a known support. To make the search over locations visible we need alternatives with many more than two choices per signal.

*Figure 4. A test pays for the overlap.*

The shaded area under the smaller of the two normal densities is the sum of the two errors of the best simple test with equal costs. For means $`-1` and $`1` and variances one the area is $`2\Phi(-1)`. The dividing point is zero.

## Exercises on lower bounds

*Exercise 4.1.* For a Bernoulli observation with success probabilities $`1/2-h` and $`1/2+h`, $`0<h<1/2`, compute the affinity for $`n` independent repetitions. Use it to lower-bound the risk for estimating the success probability. Take $`h=1/(4\sqrt n)`.

*Hint.* There are two equal contributions to the one-observation affinity.

*Solution 4.1.* The affinity is $`(1-4h^2)^{n/2}` by multiplication. Total variation is at most $`\sqrt{1-(1-4h^2)^n}`. With the stated $`h`, Bernoulli's inequality gives $`(1-1/(4n))^n\ge3/4`, so total variation is at most $`1/2`. The targets are $`2h` apart. The direct squared-error bound is at least $`h^2/2=1/(32n)`.

*Exercise 4.2.* Two parameter points yield exactly the same distribution of the observations but have real targets $`u<v`. Characterize the minimax estimator on this pair under squared loss, including randomized competitors.

*Hint.* Expand the average of both losses around the midpoint.

*Solution 4.2.* Under their common law and any auxiliary randomness, the average risk equals $`(v-u)^2/4+\mathbb E(\widehat t-(u+v)/2)^2`. The constant midpoint achieves equal risks $`(v-u)^2/4`. Every minimax competitor must have the extra expectation zero, hence report that midpoint almost surely. Randomization cannot circumvent a lack of identifiability.

*Exercise 4.3.* Use the sign cube to bound the minimax squared error on a Euclidean ball of radius $`B`. Combine it with Exercise 1.1 to obtain the minimax order for all $`B>0`.

*Hint.* Balance $`a` against the noise and the radius constraint.

*Solution 4.3.* Set $`m=p` and $`a=\min(\tau,B/\sqrt p)`. The cube fits inside the ball because each vertex has length $`\sqrt p\,a`. Its lower bound is $`pa^2\bar\Phi(a/\tau)\ge\bar\Phi(1)\min(p\tau^2,B^2)`. Reporting zero or the observations, chosen in advance by comparing the two costs, achieves the same minimum up to that constant. The scalar shrinkage rule of Exercise 1.1 improves the upper bound further.

*Exercise 4.4.* On the sign mixture and null used for estimating the squared norm, compute the risk of $`\widehat T=\|Y\|_2^2-p\tau^2` and compare its order with the lower bound.

*Hint.* Expand in the independent noises and use the vanishing third Gaussian moment.

*Solution 4.4.* The centered error is $`2\tau\langle\theta,Z\rangle+\tau^2\sum_j(Z_j^2-1)`. Both terms have expectation zero. Their covariance vanishes by symmetry. Their variances are $`4\tau^2\|\theta\|_2^2` and $`2p\tau^4`, since a squared standard normal has variance two. For $`\|\theta\|_2^2` either zero or $`\tau^2\sqrt p` the risk is at most $`6p\tau^4`. Thus the mixture captured the order of the risk on this class. On an unrestricted class the variance term depending on $`\theta` can be arbitrarily large.

# 5. The information cost of finding the support

Imagine dividing a long list of coordinates into $`s` blocks. We are promised exactly one signal in each block. Even with this extra information, each signal could occupy any of about $`p/s` positions. The number of possible messages describing all locations is roughly $`(p/s)^s`. Its logarithm is the factor that entered the upper bound in Chapter 3.

Counting candidate vectors alone would be misleading. Two locations with infinitesimal signals yield different messages but essentially the same point under squared loss. A lower bound needs the candidates far apart in the loss and close in the information their observations reveal. We will first make that balance quantitative in finite dimensions. Then a more precise calculation on the blocks will recover the asymptotic leading constant.

## The entropy of an unknown label

For a probability vector $`\pi` on $`M` labels define $`H(\pi)=-\sum_j\pi_j\log\pi_j`, with $`0\log0=0`. Its maximum is $`\log M`, since concavity of the logarithm gives

$$`\sum_{\pi_j>0}\pi_j\log(1/\pi_j) \le \log\left(\sum_{\pi_j>0}1\right).`

For a random label $`J` write $`H(J)` for the entropy of its law. Given data $`X`, conditional entropy $`H(J\mid X)` is the expectation of the entropy of the posterior probabilities. Thus it is a number. The information $`I(J;X)=H(J)-H(J\mid X)` measures the average reduction in uncertainty.

Suppose $`J` is uniform and $`X` has law $`P_j` given $`J=j`. Let $`\bar P=M^{-1}\sum_j P_j` and let $`f_j,\bar f` denote densities relative to a common dominating measure. Bayes' rule gives posterior weights $`f_j(X)/(M\bar f(X))` almost surely. Substituting into the entropy definition gives

$$`I(J;X)=\frac1M\sum_{j=1}^M D(P_j\|\bar P).`

For any reference law $`Q` making all $`D(P_j\|Q)` finite, insert the mixture density in each log likelihood ratio. The terms involving only the ratio of $`\bar P` to $`Q` average under $`\bar P`, giving

$$`\frac1M\sum_j D(P_j\|Q) =I(J;X)+D(\bar P\|Q).`

Relative entropy is nonnegative by Jensen's inequality for $`u\log u` applied to a density ratio under its denominator law. Thus even a reference law outside the candidate list can supply a useful upper bound on information. If all candidates are Gaussian shifts of equal length, centering the reference at zero avoids computing a mixture integral.

## How a decoder makes mistakes

*Theorem 5.1 (Fano inequality).* With the uniform prior on $`M\ge2` labels, any decoder $`\widehat J` based on $`X` has average error probability $`P_e` satisfying

$$`P_e\ge 1-\frac{I(J;X)+\log 2}{\log M}.`

*Proof.* Include any independent random seed of the decoder in the data. The seed does not alter the posterior. Given the enlarged data the decoder chooses one particular label. Let $`q` be the conditional probability of error. The chosen label has posterior mass $`1-q`, with the rest distributed according to some probability vector $`\nu` on at most $`M-1` possibilities, scaled by $`q`. Expanding entropy gives

$$`H(\text{posterior})=h(q)+qH(\nu),`

where $`h(q)=-q\log q-(1-q)\log(1-q)`. When $`q=0` the last term is zero regardless of the choice of $`\nu`. The binary entropy is at most $`\log2` and $`H(\nu)\le\log(M-1)\le\log M`. Taking expectations and using $`\mathbb E q=P_e` yields $`\log M-I(J;X)\le\log2+P_e\log M`. Rearrangement proves the result.

Suppose the candidate targets $`t_j` in a metric space have pairwise distances at least $`d>0`. Such a family is called a packing at separation $`d`. Decode by choosing a target nearest the estimate. Whenever the decoder is wrong, the estimation error is at least $`d/2`. Combining this with the reference law identity gives

$$`\begin{aligned} \sup_j\mathbb E_j\operatorname{dist}(\widehat t,t_j)^2 &\ge\frac{d^2}{4}\left(1-\frac{K+\log2}{\log M}\right),\\ K&=\frac1M\sum_jD(P_j\|Q). \end{aligned}`

The same proof gives the expression inside parentheses as a lower bound for the worst probability of error at least $`d/2`. Yang and Barron \[A-YB\] develop the relation between information bounds and the size of parameter classes in a range of statistical problems. Here we build the packing explicitly to see which geometry it uses.

## An alphabet for each signal

Put $`m=\lfloor p/s\rfloor`. Use $`s` disjoint blocks of $`m` coordinates, leaving any extra positions fixed at zero. A word $`w\in\{1,\ldots,m\}^s` places a positive signal $`a` at position $`w_j` of block $`j`. Let $`\theta(w)` be the resulting mean vector. If two words differ in exactly $`h` positions their squared Euclidean distance is $`2a^2 h`, since each changed block moves a signal from one coordinate to a different one.

*Lemma 5.2.* For $`m\ge16` one can choose $`M` words with pairwise Hamming distances greater than $`s/4` and $`\log M\ge(s/2)\log m`. One can also ensure $`M\ge m`.

*Proof.* Begin with the $`m` constant words, which have mutual distance $`s`. Greedily add new words of distance greater than $`s/4` from all those chosen until none remain. Then balls of Hamming radius $`\lfloor s/4\rfloor` around the chosen points cover all $`m^s` words. Each ball has size

$$`\sum_{j=0}^{\lfloor s/4\rfloor} \binom sj(m-1)^j\le 2^s m^{s/4}.`

Divide the size of the full alphabet product by this upper bound. Taking logs gives at least $`s((3/4)\log m-\log2)`, which is at least $`(s/2)\log m` for $`m\ge16`. No divisibility assumption on $`s` is needed.

*Theorem 5.3.* For universal constants $`c,C>0` and every $`1\le s\le p`,

$$`c\tau^2s\log(ep/s)\le\mathcal R(\Theta_s) \le C\tau^2s\log(ep/s).`

One may take $`c=1/256`.

*Proof.* The upper bound follows from Theorem 3.2 and its dense-case extension. If $`m\ge16`, set $`a^2=\tau^2\log m/4`. For the packing in Lemma 5.2 take reference law $`P_0` with mean zero. Each candidate has squared norm $`sa^2`, so

$$`K=\frac{sa^2}{2\tau^2} =\frac{s\log m}{8}\le\frac{\log M}{4}.`

Also $`\log2/\log M\le1/4`. Hence every decoder has average error at least $`1/2`. The squared separation exceeds $`sa^2/2`, giving risk at least $`sa^2/16=\tau^2s\log m/64`. Since $`p/s<m+1\le2m`, we have $`\log(ep/s)\le2\log m` in this range. This is already stronger than claimed.

If $`m<16`, then $`p/s<16`. The cube bound of Chapter 4 with $`a=\tau` gives risk at least $`s\tau^2\bar\Phi(1)`. By Lemma 2.1, $`\bar\Phi(1)\ge\phi(1)/2>1/10`, and $`\log(ep/s)<4`, so the stated constant works here too.

The proof charged for only those support changes that moved at least a quarter of the signals. Choosing all possible words without controlling their separation would allow two candidates differing in just one block. The minimum squared distance in that argument would fall by a factor of order $`s`. Conversely two alternatives at very large separation can make $`K` too large to give a positive bound. Both sides of the calculation must use the same family.

## A sharp result by averaging over all words

The preceding proof paid several constant factors for decoding and separation. We now avoid both losses. Under a uniform prior on all words, the posterior probability of locating one signal measures how much of its squared length can be recovered by a posterior mean. The two losses remain different, but they are linked by an inequality in the useful direction.

*Lemma 5.4.* Let a random vector be $`ae_J` in one block of size $`m` with a posterior probability vector $`\pi(X)` for $`J`. Its Bayes squared-error risk is

$$`a^2(1-\mathbb E\|\pi(X)\|_2^2).`

It is at least $`a^2` times the error probability of an optimal label decoder.

*Proof.* The posterior mean is $`a\pi(X)`. The conditional mean squared length of the parameter is $`a^2`. Subtract the squared length of the posterior mean by the conditional variance identity. Since $`\sum_j\pi_j^2\le(\max_j\pi_j)\sum_j\pi_j`, the expected recovered fraction is at most $`\mathbb E\max_j\pi_j`. This last number is precisely the optimal success probability for decoding the label.

*Theorem 5.5.* Along every sequence with $`p/s\to\infty`,

$$`\frac{\mathcal R(\Theta_s)} {2\tau^2s\log(p/s)}\longrightarrow1.`

*Proof.* Fix $`0<\eta<1`. Give each block one independent, uniformly located positive signal of amplitude

$$`a=(1-\eta)\tau\sqrt{2\log m}.`

All realizations belong to $`\Theta_s`. The likelihood factors across blocks, as does the prior, and the unused coordinates contribute a common factor. Thus the posterior law of a given location depends only on its own block. Under the uniform prior, the optimal decoder chooses the largest observation by the Gaussian likelihood ratio. Its probability of success is

$$`\Pr\{a/\tau+Z>M_{m-1}\},`

with $`Z` standard normal independent of the null maximum. Divide by $`\sqrt{2\log m}`. The left random quantity after division tends to $`1-\eta` in probability and the right to one by Proposition 2.2 and $`\log(m-1)/\log m\to1`. The probability tends to zero.

Lemma 5.4 and additivity of squared error give total Bayes risk at least $`sa^2(1-o(1))`. The small term is the one-block decoding probability, identical in every block. It is unnecessary for $`s` times this probability to vanish. Since $`\log m/\log(p/s)\to1`, division by the target scale gives a lower limit at least $`(1-\eta)^2`. This holds for each fixed positive $`\eta`, so take the supremum of the lower bounds as $`\eta` decreases to zero. Theorem 3.2 gives the upper limit of one.

This sparse asymptotic agrees with the nearly black sequence benchmark \[A-DJHS\]. The proof identifies a difficult family explicitly. Huge signals are easy to locate, and tiny signals cost little to suppress. Near the largest noise in a block of candidate positions, a signal can carry almost the entire benchmark energy while remaining unlocatable.

## A consequence for experimental design

Consider a sequence of experiments where $`s` and $`p` both grow and $`\sigma` stays fixed. Since $`\tau^2=\sigma^2/n`, Theorem 5.3 gives a necessary and sufficient condition for the minimax expected squared error to tend to zero,

$$`s\log(ep/s)=o(n).`

A coordinatewise mean might be estimated consistently long before the entire vector can be recovered in total squared error. Conversely $`p` can exceed $`n` enormously without precluding consistency under a sufficiently strong sparsity restriction.

For instance, choose $`p=\lceil\exp(n^{1/3})\rceil` and $`s=\lfloor n^\gamma\rfloor` with $`\gamma\ge0` fixed. Since $`\log s=O(\log n)`, the logarithmic term is asymptotic to $`n^{1/3}`. Theorem 5.5 gives leading risk $`2\sigma^2 n^{\gamma-2/3}`. At $`\gamma=2/3` the expected loss stays away from zero despite the vanishing marginal noise. The impossibility concerns unrestricted amplitudes under the stated loss. If every admissible signal were uniformly tiny, a zero report might succeed for a different reason.

## Exercises on packings and information

*Exercise 5.1.* In a packing of Gaussian shifts, show that among reference laws with covariance $`\tau^2 I_p` and arbitrary Gaussian mean, the best upper bound $`K` uses the centroid. Express the minimized bound through the average squared pairwise distance.

*Hint.* Decompose the squared deviations about the centroid.

*Solution 5.1.* Let $`\bar\theta=M^{-1}\sum_j\theta_j`. For reference mean $`u` the sum of squared distances equals $`\sum_j\|\theta_j-\bar\theta\|_2^2+M\|u-\bar\theta\|_2^2` because the centered vectors sum to zero. Thus the minimum occurs at $`u=\bar\theta`. The sum of squared distances over all ordered pairs equals $`2M\sum_j\|\theta_j-\bar\theta\|_2^2` by expansion. Dividing by $`4M^2\tau^2` gives the minimized $`K`. The unrestricted best reference is the mixture by the entropy identity.

*Exercise 5.2.* A decoder may output a list of at most $`k<M` labels. Prove an information lower bound on the probability that the true label is absent.

*Hint.* Split the posterior into its mass inside and outside the list.

*Solution 5.2.* For conditional miss probability $`q`, the posterior entropy is at most $`h(q)+(1-q)\log k+q\log M` by splitting into the two groups and bounding each entropy by its log cardinality. Empty groups have weight zero. Take expectations, use $`h(q)\le\log2` and rearrange to obtain $`P_{\mathrm{miss}}\ge1-(I(J;X)+\log2)/\log(M/k)`. The bound has content when the information is small compared with the remaining log compression after allowing the list.

*Exercise 5.3.* Suppose a genie identifies the block of each signal and also narrows its position to one of $`m'` known coordinates per block, with $`m'\to\infty`. Exactly one signal is present per block. Find the sharp asymptotic minimax squared error when amplitudes and signs are unrestricted.

*Hint.* Remove all forbidden coordinates and check that the prior of Theorem 5.5 still satisfies the promise.

*Solution 5.3.* The relevant dimension is $`sm'` with sparsity $`s`. Theorem 3.2 applies and gives the upper bound $`(2+o(1))\tau^2s\log m'`. For the lower bound use independent uniform positions on the allowed coordinates with positive amplitudes just below $`\tau\sqrt{2\log m'}`. The block calculation of Theorem 5.5 applies verbatim because each realization has exactly one active position per block. Hence the same leading constant holds. Forbidden coordinates contain independent noise and cannot improve the Bayes estimate.

*Exercise 5.4.* In one block with a uniform prior, compare the posterior mean action with the action placing the entire known amplitude at the most probable label. Show that the latter can have almost twice the risk.

*Hint.* Their losses differ whenever the posterior spreads its mass over many coordinates.

*Solution 5.4.* Given the posterior vector $`\pi`, the single-label action has conditional risk $`2a^2(1-\max_j\pi_j)` since any wrong label gives squared distance $`2a^2`. Lemma 5.4 gives posterior mean risk $`a^2(1-\sum_j\pi_j^2)`. The first is at most twice the second by the same inequality on $`\sum_j\pi_j^2` and is no smaller by optimality. Under the amplitude choice of Theorem 5.5 the expected maximum posterior probability tends to zero. Thus the two risks divided by $`a^2` tend respectively to two and one.

# 6. Detecting a sparse mixture

Suppose an assay is intended to answer just one question. Is there evidence that any of a large number of measured features has shifted upward? A convincing result need not name a single affected feature with high confidence. An excess of moderately large observations may be more informative than the most spectacular observation in the experiment.

We study a specific asymptotic experiment in which these alternatives can be compared sharply. Standardize the Gaussian sequence by writing $`X_j=Y_j/\tau`. Under $`P_0` the $`p` coordinates are independent $`N(0,1)`. Under $`P_1` they are independent draws from

$$`(1-\epsilon_p)N(0,1)+\epsilon_p N(\mu_p,1),`

where

$$`\epsilon_p=p^{-\beta},\qquad \mu_p=\sqrt{2r\log p},\qquad 1/2<\beta<1,\quad r>0 .`

Equivalently each coordinate receives an independent activation indicator and the activated means are shifted by $`\mu_p`. The expected number shifted is $`p^{1-\beta}`, diverging but smaller than $`\sqrt p`. The number itself is random. Throughout this chapter $`r` measures signal strength. In original units a shifted mean equals $`\tau\mu_p`.

A test is consistent if its type I error plus its probability of accepting the null under this mixture tends to zero. Indistinguishability means the infimum of this sum tends to one. By Lemma 4.1 the distinction is whether total variation tends to one or zero. This formulation addresses average performance over the latent indicators. A uniform guarantee over a deterministic sparsity class requires an additional argument.

## An initial calculation with the likelihood ratio

Write $`\epsilon=\epsilon_p` and $`\mu=\mu_p`. For one coordinate let

$$`W(x)=e^{\mu x-\mu^2/2},\qquad \ell(x)=1+\epsilon(W(x)-1).`

The likelihood ratio $`L` of $`P_1` relative to $`P_0` is the product of $`\ell(X_j)`. The Gaussian moment gives $`\mathbb E_0 W=1` and $`\mathbb E_0 W^2=e^{\mu^2}=p^{2r}`. Independence gives

$$`\begin{aligned} \mathbb E_0L^2 &=(1+\epsilon^2(p^{2r}-1))^p\\ &\le\exp(p^{1-2\beta+2r}). \end{aligned}`

For $`r<\beta-1/2` this upper bound tends to one. Since $`\mathbb E_0 L=1`, the chi-square divergence tends to zero and the two experiments are indistinguishable.

A tempting inference would declare detection possible wherever the second moment diverges. But $`L` might take exceptional values on an event with tiny probability under both laws. These values can carry the entire explosion of $`\mathbb E_0 L^2` while contributing little to $`\mathbb E_0|L-1|`. In fact an improved lower bound comes precisely from discarding an extreme event.

## The boundary and its lower side

Define the curve

$$`\rho(\beta)= \begin{cases} \beta-1/2,&1/2<\beta\le3/4,\\ (1-\sqrt{1-\beta})^2,&3/4<\beta<1. \end{cases}`

*Theorem 6.1.* For each fixed $`\beta,r` in the stated model, $`r<\rho(\beta)` implies indistinguishability. If $`r>\rho(\beta)` a single sequence of tests independent of $`\beta,r` is consistent. No assertion at equality is made.

This is the classical sparse normal mixture boundary discussed by Donoho and Jin \[A-DJ\]. Their higher criticism test scans standardized exceedance counts using ordered significance levels. For the achievability proof we use a deterministic grid and a conservative threshold. This avoids needing a fine limit theorem for the null maximum.

*Proof of the lower side.* The preceding second moment settles the region $`r<\beta-1/2`. In the remaining region below the curve, $`\beta>3/4` and $`1/4<r<1`. Put $`u=\sqrt{2\log p}` and let $`E=\{\max_j X_j\le u\}`. Proposition 2.2 gives $`P_0(E)\to1`. Under the alternative,

$$`P_1(E^c)\le p\bar\Phi(u) +p^{1-\beta}\bar\Phi(u-\mu).`

For any fixed $`c>0`, Lemma 2.1 gives $`\bar\Phi(cu)=p^{-c^2+o(1)}`. The second term thus tends to zero because $`1-\beta-(1-\sqrt r)^2<0`. This follows by taking square roots in the assumed strict inequality on $`r`. The first term also tends to zero by the sharper $`1/u` factor in Lemma 2.1.

Use the truncated ratio $`\widetilde L=L\mathbf 1_E`. Its mean under the null is $`P_1(E)\to1`. Squaring and integrating a single factor over $`x\le u`, the constant and linear terms in $`W` contribute at most $`(1-\epsilon)^2+2\epsilon(1-\epsilon)\le1`. For the quadratic term completing the square gives

$$`\mathbb E_0[W^2\mathbf 1_{\{X\le u\}}] =e^{\mu^2}\Phi(u-2\mu).`

Consequently independence and $`1+x\le e^x` yield

$$`\mathbb E_0 \widetilde L^2 \le\exp\big(p^{1-2\beta+2r}\Phi(u-2\mu)\big).`

Now $`2\sqrt r>1`. The power of $`p` in the exponent, up to a vanishing correction, is

$$`\begin{aligned} 1-2\beta+2r-(2\sqrt r-1)^2 &=2(2\sqrt r-r-\beta)\\ &=2(1-\beta-(1-\sqrt r)^2)<0 . \end{aligned}`

It follows that $`\mathbb E_0(\widetilde L-1)^2\to0` by expanding the square and using the mean limit. Finally,

$$`\mathbb E_0|L-1| \le P_1(E^c)+\sqrt{\mathbb E_0(\widetilde L-1)^2}\to0.`

This proves indistinguishability throughout the lower region. Checking the alternative probability of the discarded event was essential. Small null probability alone cannot justify throwing away a possible source of power.

## The calculation that selects a threshold

Fix $`0<q<1`. Count how often $`X_j` exceeds $`u\sqrt q`. Define

$$`\begin{aligned} N_q&=\sum_j\mathbf 1_{\{X_j>u\sqrt q\}},\\ a_q&=\bar\Phi(u\sqrt q),\\ b_q&=\bar\Phi(u(\sqrt q-\sqrt r)). \end{aligned}`

Under the null the count is binomial with mean $`m_q=pa_q` and variance $`v_q=pa_q(1-a_q)`. Under the mixture its mean is $`m_q+\Delta_q` with

$$`\Delta_q=p^{1-\beta}(b_q-a_q).`

The alternative variance is at most its mean by the binomial formula. For fixed $`q,r` the null mean and variance both equal $`p^{1-q+o(1)}`. If $`q>r`, the shifted tail has exponent $`-(\sqrt q-\sqrt r)^2`. If $`q\le r`, the shifted tail is at least one half. In either case $`a_q/b_q\to0`. Thus

$$`\begin{aligned} \frac{\Delta_q}{\sqrt{v_q}} &=p^{F(q)+o(1)},\\ F(q)&=\frac12-\beta+\frac q2 -(\sqrt q-\sqrt r)_+^2 . \end{aligned}`

A positive $`F(q)` means a polynomial departure from the center in null standard deviations. To understand the best choice, extend $`F` continuously to $`[0,1]`. Up to $`q=r` the function increases with slope $`1/2`. For $`q>r` it equals $`1/2-\beta-r-q/2+2\sqrt{qr}`, whose derivative is $`-1/2+\sqrt{r/q}`. Hence the maximizer is $`q_*=\min(4r,1)`. The maximum is

$$`\begin{cases} 1/2-\beta+r,&r\le1/4,\\ 1-\beta-(1-\sqrt r)^2,&1/4<r<1,\\ 1-\beta,&r\ge1. \end{cases}`

The first expression crosses zero below or at $`r=1/4` exactly when $`\beta\le3/4`. Otherwise the second crosses zero at $`(1-\sqrt{1-\beta})^2`. The maximum is positive precisely above the boundary. Continuity ensures that whenever it is positive there is a fixed $`q_0` strictly inside $`(0,1)` with $`F(q_0)>0`, even when the maximum occurs at the endpoint.

## A higher criticism test on a grid

*Proof of the upper side of Theorem 6.1.* Let $`K=\lceil\log p\rceil` and take grid points $`q=j/K` for $`1\le j<K`, for sufficiently large $`p`. Reject if

$$`\max_q\frac{N_q-m_q}{\sqrt{v_q}}>\log p.`

Under the null each statistic has mean zero and variance one. Chebyshev and the union bound give size at most $`(K-1)/(\log p)^2\to0`. The standardized counts are strongly dependent across thresholds, which does not affect this bound.

Above the boundary choose $`q_0` as before and let $`q_p` be a nearest grid point. The test itself never uses this choice. Because $`q_p\to q_0` in the interior, the same exponents hold with $`q_0` in the limiting powers. For the possible equality $`q_0=r`, the argument of $`\bar\Phi` defining $`b_{q_p}` is $`O(u/K)` and tends to zero. Otherwise Lemma 2.1 or convergence to one gives the stated exponent directly. Thus $`\Delta_{q_p}/\sqrt{v_{q_p}}` grows faster than $`\log p`, and $`v_{q_p}` diverges.

Suppress the subscript at this one grid point. For all large $`p` the rejection cutoff for its count lies at least $`\Delta/2` below the alternative mean. Chebyshev gives miss probability at most

$$`\frac{4(m+\Delta)}{\Delta^2} =\frac{4m}{\Delta^2}+\frac4\Delta\to0.`

Indeed $`v/m\to1` and $`\Delta/\sqrt v\to\infty`. A miss for the entire scan implies a miss here. This proves consistency without knowing the parameters.

The grid occupies only logarithmically many thresholds. Sorting the observations costs $`O(p\log p)` comparisons and permits a single scan through the ordered thresholds and data. Counting independently at every grid point has the same order of elementary comparisons for this grid. For an actual significance level at modest $`p`, the threshold $`\log p` can be conservative. Under a fully specified null one can calibrate the maximum by exchangeable simulation as in Exercise 6.4.

## Reading the phase diagram

Take $`\beta=0.60` and $`r=0.12`. The boundary is $`0.10`, and $`q=4r=0.48` gives $`F(q)=0.02`. The threshold near the null maximum has exponent $`F(1)=0.40-(1-\sqrt{0.12})^2<0`. Thus the scan can succeed in a regime where waiting for an observation above $`u` fails. The positive exponent $`0.02` is tiny. A statement about eventual consistency can be a poor guide to power at a feasible sample size.

For $`\beta=0.90` the linear boundary extrapolated from the first region would give $`0.40`, while the actual boundary is about $`0.468`. At $`r=0.43` the untruncated likelihood second moment diverges and nevertheless total variation tends to zero. A large second moment by itself does not certify detectability.

The scale for exact support recovery tells a different story. With deterministic $`s=\lfloor p^{1-\beta}\rfloor` active positions, the leading separation from Chapter 3 in these units is $`u(1+\sqrt{1-\beta}+o(1))`. In contrast a sparse mixture can be detectable with $`\mu` strictly below $`u`. The models differ in their treatment of the number of signals. Exercise 6.3 makes a comparison within one deterministic class.

## A check with both signs present

Consider changing the mixture so that an active coordinate is shifted by $`+\mu` or $`-\mu` with equal probabilities, independently across active coordinates. Does the positive tail calculation still have enough power? Under this alternative the chance of crossing the same upper threshold, conditional on activation, becomes

$$`b'_q=\tfrac12 b_q+ \tfrac12\bar\Phi(u\sqrt q+\mu).`

In particular $`b_q/2\le b'_q\le b_q`. Since $`a_q/b_q\to0` at the selected interior grid points, the mean increment has exactly the same limiting exponent. Independence and the variance bound by the mean also survive. The one-sided grid test remains consistent above the same boundary. A two-sided count can use more of the available departures, though this argument only compares limiting exponents.

For the converse start from the positive-shift experiment and independently multiply each observation by a fresh fair sign. The null law is unchanged by symmetry. The positive mixture becomes the equally signed mixture because a reflected standard Gaussian remains standard Gaussian. Any successful test for the new experiment would therefore give a randomized test with the same two errors in the original experiment. The lower side of Theorem 6.1 rules this out below the boundary.

This example illustrates a useful way of transferring impossibility results. An operation with known randomness, applied without knowing the true hypothesis, may turn one pair of laws into another. The operation can be incorporated into a decision rule for the original pair. Detectability of the transformed pair then implies detectability of the original pair. The reverse implication would require its own argument, supplied here by the count calculation.

*Figure 6. The sparse normal mixture boundary.*

The horizontal coordinate is the sparsity exponent and the vertical coordinate the signal exponent. Above the curve consistent testing is possible. Below it the two experiments become indistinguishable. The linear and curved pieces meet at $`(3/4,1/4)`.

## Exercises on detection

*Exercise 6.1.* Compare the linear sum test with the count scan. Show that $`p^{-1/2}\sum_j X_j` has the same limiting distribution under the null and alternative for every fixed $`\beta>1/2` in this model. What happens when $`0<\beta<1/2`?

*Hint.* Represent the shift by a binomial count independent of the Gaussian noises.

*Solution 6.1.* Write the statistic as $`G+\mu B/\sqrt p`, where $`G` is standard normal and $`B` is binomial with parameters $`p,p^{-\beta}`. For $`\beta>1/2` the nonnegative extra term has expectation $`\mu p^{1/2-\beta}\to0`, so it tends to zero in probability. For $`\beta<1/2`, $`B/p^{1-\beta}\to1` in probability by its variance. The extra term grows polynomially up to the square-root log factor. A cutoff $`\log p` gives vanishing errors in that denser regime.

*Exercise 6.2.* Find the region of consistency of the test that rejects only when some coordinate exceeds $`u`. Explain when its threshold is suboptimal.

*Hint.* Compute the probability that none of the independent coordinates exceeds $`u`.

*Solution 6.2.* The null error tends to zero by Proposition 2.2. Under the alternative the expected count is $`p(1-\epsilon)\bar\Phi(u)+p^{1-\beta}\bar\Phi(u-\mu)`. For $`r\ge1` it diverges. For $`r<1` it diverges exactly when $`1-\beta>(1-\sqrt r)^2`, tending to zero even at equality because of the tail prefactor. A diverging mean gives probability of no exceedance bounded by the exponential of its negative. A vanishing mean gives no exceedance with probability tending to one. Hence consistency requires $`r>(1-\sqrt{1-\beta})^2`, a stricter condition than Theorem 6.1 when $`\beta<3/4`.

*Exercise 6.3.* Fix exactly $`s=\lfloor p^{1-\beta}\rfloor` positive shifts of known magnitude $`\mu` at arbitrary locations. Verify that the grid test still succeeds uniformly above $`\rho(\beta)`. Give an interval of $`r` where exact localization nevertheless fails.

*Hint.* The count under the alternative is a sum of two independent binomial variables.

*Solution 6.3.* For a fixed support the count has probabilities $`a_q` on $`p-s` positions and $`b_q` on $`s` positions. Its mean increment $`s(b_q-a_q)` has the same exponent as before, and the variance is at most the mean. Thus the upper proof applies and the error bound is independent of the support. For $`\rho(\beta)<r<(1+\sqrt{1-\beta})^2`, the amplitude is a fixed fraction below the exact support scale eventually. The converse of Theorem 3.4 used precisely positive, equal signals. Some support therefore has error approaching one even though the test detects a departure uniformly.

*Exercise 6.4.* At fixed $`p` simulate $`B` independent null scans and compare with the observed scan. Explain how to control type I error despite ties and a finite simulation budget.

*Hint.* Give each of the $`B+1` values an independent continuous random tie breaker.

*Solution 6.4.* Sort the observed and simulated statistics in decreasing order, breaking ties by independent uniform random variables. Under the null the pairs are exchangeable and distinct almost surely. The rank of the observation is uniform on $`1,\ldots,B+1`. Reject for ranks at most $`\lfloor\alpha(B+1)\rfloor` to obtain size at most $`\alpha`. Randomizing at the next rank with probability equal to the fractional part of $`\alpha(B+1)` gives exact size for $`0<\alpha<1`. The scan and all its tuning steps must be applied in the same way to each data set.

# 7. Controlling an entire class of averages

A model trained on observations typically depends on their noise. A deviation bound for a single fixed model can therefore give a falsely optimistic account of its performance. One remedy controls the discrepancy between empirical and population averages simultaneously over a prespecified class. The quality of that remedy depends on how many genuinely distinct functions the sample can see.

In this chapter $`X_1,\ldots,X_n` are independent observations with common law $`P` on a measurable space. For an integrable real function $`f`, put

$$`Pf=\mathbb E f(X_1),\qquad P_nf=\frac1n\sum_{i=1}^n f(X_i).`

Let $`\mathcal F` be a nonempty finite class for the first arguments. Countable classes follow by increasing finite subclasses when the indicated expectations are finite. In examples with continuous parameters we exhibit a countable dense subclass yielding the same suprema. These conditions ensure measurability. Arbitrary uncountable collections of measurable functions need not have measurable pointwise suprema.

## From uniform deviations to decisions

A loss function evaluated at different candidate actions gives a class of functions of one observation. Suppose $`\widehat f` is chosen with empirical loss at most $`\xi\ge0` above the infimum in the class. For every fixed candidate $`g`,

$$`\begin{aligned} P\widehat f-Pg &=(P-P_n)\widehat f\\ &\quad+(P_n\widehat f-P_n g)+(P_n-P)g\\ &\le 2\sup_{f\in\mathcal F}|(P_n-P)f|+\xi . \end{aligned}`

Taking the infimum of $`Pg` gives a bound on excess population loss. Here $`P\widehat f` means the integral against a new observation with the selected function held fixed. An empirical minimizer could exploit noise in any member of the class. Uniform control protects its choice, at a possible cost in sharpness if many candidates had little chance of selection.

## Replacing the unknown law by signs

Let $`\varepsilon_i` be independent fair signs independent of the data. Define the conditional Rademacher average in the absolute convention by

$$`\widehat{\mathcal R}_n(\mathcal F) =\mathbb E_\varepsilon\sup_{f\in\mathcal F} \left|\frac1n\sum_i\varepsilon_i f(X_i)\right|.`

The expectation averages only over the signs. This quantity depends on the observed data values. Different conventions place a factor of two inside the definition or omit the absolute value. We keep all such constants explicit. For data-dependent complexity bounds see Bartlett and Mendelson \[A-BM\].

*Theorem 7.1 (symmetrization).* One has

$$`\mathbb E\sup_{f\in\mathcal F}|(P_n-P)f| \le2\mathbb E\widehat{\mathcal R}_n(\mathcal F).`

*Proof.* Introduce a second independent sample $`X'_1,\ldots,X'_n` with the same law and empirical measure $`P'_n`. Conditionally on the original sample, $`Pf=\mathbb E'[P'_n f]`. Move the expectation through the absolute value and then the supremum as inequalities. The expected deviation is bounded by

$$`\mathbb E\sup_f\left| \frac1n\sum_i(f(X_i)-f(X'_i))\right|.`

For any fixed pattern of signs, swap $`X_i` with $`X'_i` wherever the sign is negative. The joint distribution of the pairs is unchanged. All function differences in the corresponding position change sign together. Thus inserting $`\varepsilon_i` into the sum and averaging over signs gives exactly the same expression. Apply the triangle inequality and take a separate supremum for each sample. The two expected sign averages are equal by identical distribution.

For a class of $`M` functions whose empirical squared norms $`P_nf^2` are at most $`B^2`, each signed average has conditional subgaussian proxy at most $`B^2/n`. Indeed the signs have proxy one and the values are fixed given the data. Proposition 2.3 gives

$$`\widehat{\mathcal R}_n(\mathcal F) \le B\sqrt{2\log(2M)/n}.`

This method works with a random upper bound $`B` known after conditioning. One can then take an ordinary expectation. Using a separate sign pattern for each function would lose the common random fluctuations in nearby functions. The next arguments exploit exactly that commonality.

## An observable upper bound

Suppose each function takes values in $`[0,1]`. With probability at least $`1-\delta` the random deviation $`D_n=\sup_f|(P_n-P)f|` satisfies

$$`D_n\le2\widehat{\mathcal R}_n(\mathcal F) +3\sqrt{\frac{\log(2/\delta)}{2n}}.`

The sign average on the right is evaluated on the same sample as the deviation. To prove the bound, first observe that changing a single observation changes either $`D_n` or $`\widehat{\mathcal R}_n` by at most $`1/n`. For every fixed sign vector and function the change is at most this amount. Absolute values, suprema and averages preserve the bound.

Let $`H` denote either quantity. Reveal the observations successively and put $`H_i=\mathbb E[H\mid X_1,\ldots,X_i]`, starting with $`H_0=\mathbb E H`. Given the past, $`H_i` as a function of the new observation has range of length at most $`1/n`, since the future is averaged with the same independent distribution for every possible current value. Hence the centered increment $`H_i-H_{i-1}` has conditional subgaussian proxy $`1/(4n^2)` by Exercise 2.3. In the exponential moment of the sum of increments, condition first on the initial $`n-1` observations. Bound the last conditional moment by its deterministic proxy estimate, then repeat. This gives proxy $`1/(4n)` for $`H-\mathbb E H`.

Use the resulting upper tail for $`D_n` and lower tail for the sign average, each with failure budget $`\delta/2`. On their intersection substitute Theorem 7.1 between the two estimates. The square-root term occurs once for the deviation and twice for the sign average, giving the stated coefficient. Computing the conditional sign expectation exactly may itself be expensive. A Monte Carlo estimate needs its own error allocation.

## Contraction one coordinate at a time

For the moment take a finite set $`T\subset\mathbb R^n`. A map $`\psi:\mathbb R\to\mathbb R` is $`L`-Lipschitz if the difference between any two outputs in absolute value is at most $`L` times the distance between their inputs.

*Lemma 7.2.* For $`L`-Lipschitz functions $`\psi_i`,

$$`\mathbb E_\varepsilon\sup_{t\in T}\sum_i\varepsilon_i\psi_i(t_i) \le L\mathbb E_\varepsilon\sup_{t\in T}\sum_i\varepsilon_i t_i.`

If also $`\psi_i(0)=0`, the version with absolute values inside both suprema holds with factor $`2L`.

*Proof.* Hold all signs except the last fixed and call the partial sum for each vector $`A_t`. Twice the conditional expectation of the supremum is

$$`\sup_{t,u\in T} \{A_t+A_u+\psi_n(t_n)-\psi_n(u_n)\}.`

This is at most the corresponding supremum with $`L|t_n-u_n|` in place of the last difference. Since exchanging $`t,u` preserves $`A_t+A_u`, the new supremum equals the one with $`L(t_n-u_n)`. Reversing the calculation replaces $`\psi_n(t_n)` by $`Lt_n`. Repeat one coordinate at a time. The other summands need only be fixed during the conditional calculation, so the order of replacement does not matter.

For absolute values, first include the zero vector in $`T`. This preserves both absolute suprema because all transformed coordinates vanish at zero. The supremum of the sum and that of its negative are now nonnegative. The absolute supremum is at most their sum. Their expectations agree by symmetry. Apply the first part and bound the resulting one-sided supremum by the original absolute supremum. This proves the factor two.

For a concrete application, write one observation as $`(x,y)` with $`x\in\mathbb R^p`. Consider linear predictions $`x^\top b` with $`\|b\|_1=\sum_j|b_j|\le R`. Suppose the loss $`\ell(y,z)` is $`L`-Lipschitz in $`z` and $`\ell(y,0)` is integrable. Center each loss by subtracting $`\ell(y,0)`. This changes neither the empirical minimizers nor the excess population loss. The transformed maps now vanish at zero. Absolute loss has $`L=1` by the triangle inequality. Squared loss has no global finite Lipschitz constant, so it needs restrictions on observations and predictions or a different analysis.

Condition on the data and let $`x_{ij}` denote coordinate $`j` of row $`i`. For the underlying linear class,

$$`\sup_{\|b\|_1\le R}\left| \frac1n\sum_i\varepsilon_i x_i^\top b\right| =R\max_{j\le p}\left|\frac1n\sum_i\varepsilon_i x_{ij}\right|.`

The upper bound follows by summing absolute products. A vector supported at a maximizing coordinate achieves equality. Put $`B^2=\max_j n^{-1}\sum_i x_{ij}^2`. Proposition 2.3 bounds the expected right side conditionally by $`RB\sqrt{2\log(2p)/n}`. Combining contraction, symmetrization and the excess loss inequality yields for an empirical minimizer

$$`\mathbb E[\text{excess loss}] \le 8LR\,\mathbb E B\sqrt{2\log(2p)/n}.`

For example, bounded coordinates give a deterministic bound on $`B`. More generally assume $`\mathbb E B<\infty`. Continuity of the empirical functions and integrable domination by $`LR\max_j|x_j|` for centered losses give the same suprema over a fixed countable dense subset of the coefficient ball. The displayed guarantee assumes a measurable choice of minimizer and also holds with additive $`\xi` for a measurable approximate minimizer. One can always search a countable enumeration for the first candidate within a fixed positive tolerance of the empirical infimum.

## Measuring how many functions are different

The finite-class bound treats a million tiny perturbations like a million unrelated candidates. A better analysis can use the empirical metric

$$`d_n(t,u)=\left(\frac1n\sum_i(t_i-u_i)^2\right)^{1/2}`

on the vectors $`t=(f(X_1),\ldots,f(X_n))`. For any bounded nonempty $`T\subset\mathbb R^n` let $`N(T,h)` be the least number of closed balls of radius $`h>0` centered in $`T` needed to cover $`T` in this metric. The logarithm of this number is its metric entropy at scale $`h`. Define the signed process $`Z_t=n^{-1}\sum_i\varepsilon_i t_i`. Its increment $`Z_t-Z_u` has proxy $`d_n(t,u)^2/n`, and deterministically $`|Z_t-Z_u|\le d_n(t,u)` by Cauchy–Schwarz.

*Theorem 7.3 (a chaining bound).* Fix $`t_0\in T` with $`d_n(t,t_0)\le D` for every $`t\in T`, $`D>0`. Put $`h_j=2^{-j}D`, $`N_j=N(T,h_j)` and $`N_0=1`. For any positive integer $`J`,

$$`\begin{aligned} \mathbb E_\varepsilon\sup_{t\in T}|Z_t-Z_{t_0}| &\le h_J\\ &\quad+\frac3{\sqrt n}\sum_{j=1}^J h_j\sqrt{2\log(2N_jN_{j-1})}. \end{aligned}`

*Proof.* Choose a cover of minimum size at each scale through $`J`, using only $`t_0` at scale zero. For every $`t` select a covering center $`\pi_j(t)`. Telescope the process along these approximations,

$$`\begin{aligned} Z_t-Z_{t_0}&=Z_t-Z_{\pi_J(t)}\\ &\quad+\sum_{j=1}^J (Z_{\pi_j(t)}-Z_{\pi_{j-1}(t)}). \end{aligned}`

The final approximation costs at most $`h_J` deterministically. At level $`j` the two selected centers have distance at most $`h_j+h_{j-1}=3h_j`. Consider only the center pairs that occur along some chain, of which there are at most $`N_jN_{j-1}`. Bound the expected maximum absolute increment over those pairs by Proposition 2.3 with proxy $`9h_j^2/n`. Summing the bounds proves the claim. Since the sign space is finite, the supremum for fixed $`T` presents no measurability problem.

Writing $`N(h)=N(T,h)`, monotonicity gives

$$`\sqrt{2\log(2N_jN_{j-1})}\le2\sqrt{\log(2N_j)}.`

The latter square root without the factor two is bounded above by $`\sqrt{\log(2N(h))}` throughout $`[h_j/2,h_j]`. Integrating over these disjoint interiors and letting $`J` grow gives

$$`\mathbb E_\varepsilon\sup_{t\in T}|Z_t-Z_{t_0}| \le\frac{12}{\sqrt n}\int_0^D\sqrt{\log(2N(h))}\,dh .`

This entropy integral follows the multiscale idea of Dudley \[A-Dudley\]. The finite sum is often more useful when one knows a tractable entropy estimate only above some scale. No infinite-level limit is needed in that case.

## When a single net wastes a logarithm

Take $`T` to be the empirical unit ball of a $`d`-dimensional subspace of $`\mathbb R^n` with $`1\le d\le n`. Thus $`T` is a Euclidean ball of radius $`\sqrt n` in that subspace. Use $`t_0=0` and $`D=1`. A maximal collection of points separated by more than $`h` is a cover. Disjoint balls of empirical radius $`h/2` about these points lie inside the ball of radius $`1+h/2`. Comparing $`d`-dimensional volumes gives $`N(h)\le(1+2/h)^d`.

For $`0<h\le1` this yields $`\log(2N(h))\le d\log(6/h)`. Its square root is integrable, since $`h=e^{-u}` changes the integral to a constant times an exponential-weighted integral of $`\sqrt{\log6+u}`. The chaining bound is of order $`\sqrt{d/n}`. A single cover at resolution $`1/\sqrt n` with a union bound would instead give an extra square root of a logarithm.

There is a direct verification in this example. For the orthogonal projector $`P_V` onto the subspace,

$$`\sup_{t\in T}|Z_t|=\frac{\|P_V\varepsilon\|_2}{\sqrt n}.`

The expected squared numerator is $`\operatorname{tr}P_V=d` because $`\mathbb E\varepsilon\varepsilon^\top=I_n`. Jensen gives the upper bound $`\sqrt{d/n}` without an unspecified constant. On the subspace spanned by the first $`d` coordinate vectors the numerator equals $`\sqrt d` for every sign realization. Thus the scale of the entropy argument cannot in general be improved. Its advantage is that it also applies when no convenient projector represents the class.

## Exercises on random functions

*Exercise 7.1.* Suppose $`\mathcal F` contains only the constant function $`f=1`. Compute the left and right sides of Theorem 7.1 up to order in $`n`. Explain how to eliminate the discrepancy for a larger class containing a shared deterministic offset.

*Hint.* The signed mean has second moment $`1/n` and fourth moment at most $`3/n^2`.

*Solution 7.1.* The empirical deviation is zero. For $`W=n^{-1}\sum_i\varepsilon_i`, expanding the fourth power gives $`\mathbb E W^4=(3n^2-2n)/n^4` because only paired indices contribute. Hölder gives $`\mathbb E W^2\le(\mathbb E|W|)^{2/3}(\mathbb E W^4)^{1/3}`, so $`\mathbb E|W|\ge1/\sqrt{3n}`. Cauchy–Schwarz gives the reverse upper bound $`1/\sqrt n`. Subtracting a fixed constant from every function leaves empirical deviations unchanged and can eliminate sign fluctuations due solely to that offset.

*Exercise 7.2.* Show why the normalization at zero matters in the absolute contraction inequality. Can the same counterexample invalidate its one-sided expectation version?

*Hint.* Use the class containing just the zero vector and a constant transformation.

*Solution 7.2.* Take $`T=\{0\}` and $`\psi_i(t)=1` for every $`i`. These maps satisfy the Lipschitz condition even with $`L=1`, but the absolute signed sum has strictly positive expectation, for instance on the event of all positive signs. The original sum vanishes. In the one-sided expression the transformed sum has expectation zero, so there is no contradiction. More generally a coordinatewise additive constant independent of the vector adds a common mean-zero random shift to a one-sided supremum.

*Exercise 7.3.* Suppose a class with $`D=1` satisfies $`\log(2N(h))\le A h^{-2}` for $`0<h\le1`. Obtain a finite bound from Theorem 7.3 even though the corresponding entropy majorant has divergent integral at zero.

*Hint.* Choose the final resolution near $`1/\sqrt n`.

*Solution 7.3.* Each summand $`h_j\sqrt{2\log(2N_jN_{j-1})}` is at most $`2\sqrt A`. Take $`J=\max(1,\lceil\log n/(2\log2)\rceil)`. Then $`h_J\le1/\sqrt n`, and the bound becomes $`(1+6J\sqrt A)/\sqrt n`. The deterministic control of unresolved scales prevents an infinite bound. The rate obtained may still be improved when more geometry is available.

*Exercise 7.4.* Replace the coefficient constraint in the linear prediction example by $`\|b\|_2\le R`. Prove a conditional sign bound and compare with the previous result if each observation has Euclidean norm at most one.

*Hint.* Use Euclidean duality and compute the expectation of the squared length of a signed sum.

*Solution 7.4.* The supremum is $`R\|\sum_i\varepsilon_i x_i\|_2/n`. Its expectation is at most $`R(\sum_i\|x_i\|_2^2)^{1/2}/n` because the cross terms vanish. With unit row bounds this is at most $`R/\sqrt n`. The Euclidean coefficient ball contains the absolute-sum ball of the same radius, so this also bounds its complexity. The maximum-coordinate formula can be sharper when the data are spread over many columns, for instance when all entries have magnitude $`1/\sqrt p`. Then its bound gains a factor of order $`\sqrt{\log(2p)/p}`.

# 8. Learning the sparsity and reporting uncertainty

The threshold in Theorem 3.2 uses the sparsity budget $`s`. What if the investigator does not know it? A natural proposal is to try many possible rules and report the one with the smallest estimated risk. When those estimates use the same data as the fits, the selected risk can be badly optimistic. We will construct a different procedure by averaging fits with weights whose dependence on the data can be analyzed exactly.

Return to $`Y=\theta+\tau Z` with $`Z\sim N(0,I_p)` and known $`\tau=\sigma/\sqrt n`. The first goal is one estimator with a near-optimal expected squared error on every $`\Theta_s`. The second is a confidence region whose coverage holds over a large class while its diameter shrinks on each simpler subclass. A method that achieves the first goal can leave a genuine obstacle to the second.

## An unbiased way to estimate risk

Let $`d:\mathbb R^p\to\mathbb R^p` be continuously differentiable, with $`d` and its derivatives of at most polynomial growth. Lemma 1.2 applied to $`g(y)=d(y)-y` gives Stein's unbiased risk estimate \[A-Stein\],

$$`\begin{aligned} U_d(y)&=\|y-d(y)\|_2^2\\ &\quad+2\tau^2\operatorname{div}d(y)-p\tau^2,\\ \mathbb E_\theta U_d(Y)&=R(\theta,d). \end{aligned}`

The correction for sensitivity to the data is explicit. For a fixed orthogonal projector $`P` of rank $`k`, let $`d_P(y)=Py`. Its divergence is the trace $`k`. Since $`Y-PY` has noise only in the complementary space,

$$`\begin{aligned} U_P(y)&=\|(I-P)y\|_2^2+(2k-p)\tau^2,\\ R(\theta,d_P)&=\|(I-P)\theta\|_2^2+k\tau^2. \end{aligned}`

The risk splits into approximation error and the cost of estimating $`k` coordinates. The observable estimate itself can be negative. For instance at $`P=0` the estimate $`\|Y\|_2^2-p\tau^2` is negative whenever the observed energy falls below its null expectation.

To see the danger of selection consider $`p=1` and the two rules zero and identity. Their risk estimates are $`Y^2-\tau^2` and $`\tau^2`. Minimization returns the identity if $`|Y|>\sqrt2\,\tau` and zero otherwise. At $`\theta=0` the expected minimum is strictly negative since it is strictly below $`Y^2-\tau^2` with positive probability and never greater. The risk of the selected rule is strictly positive because it returns a nonzero observation with positive probability. Using the derivative of whichever candidate was selected would miss jumps at the decision boundaries. The hypotheses justifying integration by parts must be checked for the entire procedure.

## A weighted average of projections

Fix a finite collection of deterministic orthogonal projectors $`P_j`, with ranks $`k_j` and positive prior weights $`\pi_j` summing to one. The spaces may intersect or be nested. Let $`T>0` be a tuning constant in units of squared length. Define

$$`\begin{aligned} d_j(y)&=P_jy,\qquad U_j=U_{P_j},\\ Z_T(y)&=\sum_j\pi_j e^{-U_j(y)/T},\\ w_j(y)&=\pi_j e^{-U_j(y)/T}/Z_T(y),\\ d(y)&=\sum_j w_j(y)d_j(y). \end{aligned}`

The normalized weights favor small estimated risks and can still distribute mass over many models. For numerical evaluation, subtract the smallest $`U_j` from every $`U_j` before exponentiating. This multiplies numerator and denominator by the same positive number and keeps the exponents nonpositive.

*Theorem 8.1.* For $`T\ge4\tau^2`, the aggregate satisfies the oracle inequality

$$`\begin{aligned} R(\theta,d)\le\min_j\{& \|(I-P_j)\theta\|_2^2+k_j\tau^2\\ &+T\log(1/\pi_j)\}. \end{aligned}`

The constant on the risk of the comparison rule is one. This projection argument follows the mixing method of Leung and Barron \[A-LB\].

*Proof.* Suppress the argument $`y`. Orthogonality and idempotence of the projectors give $`\nabla U_j=2(y-d_j)`. Differentiating the normalized weights,

$$`\nabla w_j=\frac{2w_j}{T}(d_j-d).`

These derivatives grow at most linearly because every fit has norm at most $`\|y\|_2` and the weights lie in $`[0,1]`. The aggregate and its derivatives therefore satisfy the hypotheses of the risk identity. Define the nonnegative dispersion of the fitted values around their average by

$$`V=\sum_jw_j\|d_j-d\|_2^2 =\sum_jw_j\|d_j\|_2^2-\|d\|_2^2.`

Apply the product rule to the divergence and use $`\sum_jw_jd_j=d` to get

$$`\begin{aligned} \operatorname{div}d &=\sum_jw_j k_j+\sum_j d_j^\top\nabla w_j\\ &=\sum_jw_j k_j+2V/T. \end{aligned}`

The residual identity for a weighted mean gives $`\|y-d\|_2^2=\sum_jw_j\|y-d_j\|_2^2-V`. Combining these two calculations yields a pointwise equality,

$$`U_d=\sum_j w_j U_j+(4\tau^2/T-1)V.`

For the stated $`T` the last term is nonpositive. The choice $`T=4\tau^2` exactly cancels the improvement due to averaging residuals against the sensitivity of the chosen weights.

For probability vectors $`w,\pi`, define $`D(w\|\pi)=\sum_jw_j\log(w_j/\pi_j)`. The formula for $`w_j` implies

$$`\sum_jw_jU_j+T D(w\|\pi)=-T\log Z_T.`

Drop the nonnegative entropy term on the left. For any fixed $`k` the normalizing sum on the right includes $`\pi_k e^{-U_k/T}`, giving $`-T\log Z_T\le U_k+T\log(1/\pi_k)`. Thus the aggregate's risk estimate is bounded by every comparison estimate plus its penalty. Take expectations for each fixed competitor using unbiasedness, then take the minimum. No equality between expectation of a minimum and minimum of expectations has been assumed.

The same argument gives a stronger comparison with a fixed distribution $`q` over the models. Expanding $`T D(q\|w)` gives $`\sum_j q_j U_j+T D(q\|\pi)+T\log Z_T`. Nonnegativity therefore allows comparison with $`\sum_j q_j R(\theta,d_j)+T D(q\|\pi)`. When a whole group of models is good, paying for its total prior mass can be cheaper than identifying one winner.

## Buying adaptation with a probability distribution

Take all coordinate subsets $`J\subseteq\{1,\ldots,p\}` as models. Let $`P_J` keep the coordinates in $`J` and zero out the rest. To assign mass to a model of size $`k`, first allocate a total probability proportional to $`2^{-k}` to size $`k` and then split it equally among its subsets. Explicitly,

$$`\pi_J=\frac{2^{-|J|}}{C_p\binom p{|J|}}, \qquad C_p=\sum_{k=0}^p2^{-k}<2.`

The empty model has prior mass exceeding one half. For a set of size $`k\ge1`,

$$`\log(1/\pi_J) \le(k+1)\log2+k\log(ep/k).`

Indeed $`\binom pk\le p^k/k!` and $`\log(k!)\ge\int_1^k\log x\,dx\ge k\log k-k`. The expression $`k\log(ep/k)` increases on $`[1,p]` because its derivative is $`\log(p/k)\ge0`.

*Corollary 8.2.* The aggregate at $`T=4\tau^2` with the preceding prior, constructed without $`s`, satisfies for every $`1\le s\le p`,

$$`\sup_{\theta\in\Theta_s}R(\theta,d) \le 11\tau^2s\log(ep/s).`

At the origin it satisfies $`R(0,d)\le4\tau^2\log2`.

*Proof.* Compare with the model containing exactly the nonzero coordinates. Its approximation error is zero. For size $`k\ge1` the total bound divided by $`\tau^2` is at most $`k+4(k+1)\log2+4k\log(ep/k)`. This is at most $`(5+8\log2)k\log(ep/k)` since $`k+1\le2k` and $`\log(ep/k)\ge1`. Now use monotonicity and $`5+8\log2<11`. Comparing with the empty model gives the asserted bound at zero.

This achieves the minimax order simultaneously by Theorem 5.3. The numerical constant does not reproduce the sharp sparse limit of Theorem 5.5. The comparison is also useful outside exact sparsity. Keeping the $`k` largest absolute true coordinates yields an upper bound involving the sum of the remaining squared coordinates plus a search penalty. These true coordinates enter only the proof. The rule averages over all models without access to the true ordering.

## Computing the aggregate without enumerating subsets

A generic family of $`2^p` projectors would be costly. For coordinate subsets the special form of the weights allows a polynomial calculation. Write

$$`z_i=\exp((Y_i^2-2\tau^2)/T),\qquad c_k=2^{-k}/\binom pk .`

After dropping common factors the weight of $`J` is $`c_{|J|}\prod_{i\in J}z_i`. Define $`E_{j,k}` as the sum of all products of $`k` distinct $`z_i` among the first $`j` indices, including $`E_{j,0}=1` and setting out-of-range values to zero. Partition subsets according to membership of the last coordinate to obtain

$$`E_{j,k}=E_{j-1,k}+z_j E_{j-1,k-1}.`

The normalizer $`Z=\sum_k c_k E_{p,k}` is computed in $`O(p^2)` arithmetic operations. The desired fitted coordinate is $`Y_i` times the total probability of subsets containing $`i`. Differentiating the finite sum of monomials shows this probability equals $`z_i(\partial Z/\partial z_i)/Z`.

All these derivatives can be computed together. Store the forward array and initialize $`B_{p,k}=c_k`, where $`B_{j,k}` denotes the derivative of the final normalizer with respect to the intermediate value $`E_{j,k}`, treating row $`j` as independent inputs to the remaining computation. Moving backward through the recurrence gives

$$`\begin{aligned} B_{j-1,k}&=B_{j,k}+z_j B_{j,k+1},\\ \frac{\partial Z}{\partial z_j} &=\sum_{k=1}^j B_{j,k} E_{j-1,k-1}. \end{aligned}`

The first equation uses both entries of row $`j` influenced by $`E_{j-1,k}`. The second uses all direct occurrences of $`z_j` at this stage. The reverse sweep therefore costs another $`O(p^2)` operations and storage is $`O(p^2)` with the indicated implementation. Products can overflow in floating point. Since the sums and products are positive on their valid indices, log-domain addition with a common maximum subtracted gives an alternative representation. The operation counts describe exact arithmetic.

## Why confidence requires a second calculation

A random set $`C(Y)` is honest at coverage $`1-\alpha` on $`\Theta` if

$$`\inf_{\theta\in\Theta}P_\theta\{\theta\in C(Y)\} \ge1-\alpha.`

Assume all events below are measurable. Write $`\operatorname{diam}C` for the supremum of Euclidean distances between its elements, with diameter zero for the empty set. An adaptive confidence question asks how small that diameter can be at a simple point while maintaining the stated coverage over more complicated points. The relation between testing and adaptive confidence regions is developed in \[A-RV\].

*Proposition 8.3.* Suppose $`C` is honest on $`\mathbb R^p`. For any $`c>0`,

$$`\begin{aligned} P_0\{\operatorname{diam}C\ge c\tau p^{1/4}\} &\ge 1-2\alpha\\ &\quad-\tfrac12\sqrt{\exp(c^4/2)-1}. \end{aligned}`

*Proof.* Use the uniform prior on vectors all of whose coordinates are $`\pm c\tau p^{-1/4}`, and denote the mixture law by $`Q`. Each alternative is at distance $`c\tau p^{1/4}` from the origin. Let $`E` be the event that $`C` contains at least one of the alternatives. Under each alternative, coverage of that particular vector implies $`E`. Thus $`Q(E)\ge1-\alpha`, and $`P_0(E)\ge1-\alpha-\operatorname{TV}(Q,P_0)`. Under $`P_0` the set also contains zero with probability at least $`1-\alpha`. On the intersection its diameter is at least the stated distance. The sign mixture calculation of Chapter 4 bounds $`1+\chi^2(Q\|P_0)` by $`\exp(c^4/2)`. Apply the total variation inequality there.

For $`\alpha=0.05` and $`c=1` the lower bound is greater than $`0.49`. Consequently at the origin the expected squared diameter of an honest set has a lower bound proportional to $`\tau^2\sqrt p`. Corollary 8.2 produced a point estimator with expected squared loss at that same point bounded by a constant times $`\tau^2`. Multiplying an estimate of that small local risk by a universal inflation factor cannot generally deliver an honest small region. Reducing the coverage class or separating easy and difficult parts of it changes the question.

There is a concrete way to see the same scale in a validation calculation. Generate $`G\sim N(0,I_p)` independently and form $`Y_+=Y+\tau G` and $`Y_-=Y-\tau G`. Both have mean $`\theta` and covariance $`2\tau^2 I_p`. Their cross covariance is zero, so joint Gaussianity makes them independent. Fit a rule $`d` using only $`Y_+` and estimate its realized squared error with

$$`V_-=\|Y_--d(Y_+)\|_2^2-2p\tau^2.`

Given $`Y_+` put $`L_+=\|\theta-d(Y_+)\|_2^2`. The calculation of Exercise 4.4, now with variance $`2\tau^2` per coordinate, gives

$$`\begin{aligned} \mathbb E[V_-\mid Y_+]&=L_+,\\ \operatorname{Var}(V_-\mid Y_+)&=8p\tau^4+8\tau^2 L_+. \end{aligned}`

Even a perfect fit leaves conditional standard deviation $`\sqrt{8p}\,\tau^2` in this estimate of squared error. The artificial split costs a factor two in the variance available for fitting, but makes the uncertainty in validating a fitted point particularly transparent. A confidence set requires a tail calculation in addition to unbiasedness.

*Figure 8. The variance paid for keeping coordinates.*

Projecting onto the first $`k` coordinates of a ten-dimensional vector with means $`3/i` and noise variance one costs $`k` units in variance and leaves squared bias $`\sum_{i>k}9/i^2`. The risk has two equal minima. Retaining coordinate three trades exactly one unit of squared bias for one unit of variance.

## Exercises on adaptive procedures

*Exercise 8.1.* For $`p=1` take the empty and full models with equal weights. Express the aggregated estimate as a smooth shrinkage of $`Y`. Determine its large-observation limit and explain why it differs from the rule that selects the smaller risk estimate.

*Hint.* Form the ratio of the two exponential weights.

*Solution 8.1.* The difference between the empty and full risk estimates is $`Y^2-2\tau^2`. The aggregate is $`Y/(1+\exp((2\tau^2-Y^2)/T))`. The multiplier tends to one as $`|Y|\to\infty` and the difference from $`Y` tends to zero by exponential decay. At the switching points of the minimizing rule the aggregate has multiplier one half and varies continuously. The derivatives of the weights therefore contribute to the risk calculation on an ordinary interval of data values.

*Exercise 8.2.* Place independent Bernoulli prior probabilities $`b\in(0,1)` on inclusion of each coordinate. Compute the aggregate in linear time and evaluate the penalty for a set of size $`s` at $`b=s/p` when $`0<s<p`.

*Hint.* Expand a product of two-term factors to get the normalizer.

*Solution 8.2.* With $`z_i` as before the normalizer after removing common factors is $`\prod_i(1-b+bz_i)`. The inclusion probability is $`bz_i/(1-b+bz_i)`, so each fitted value costs constant arithmetic. The penalty divided by $`T` equals $`s\log(p/s)+(p-s)\log(p/(p-s))`. The second term is at most $`s` by $`\log(1+u)\le u`. Hence the penalty has the desired order, but this choice of $`b` uses the unknown sparsity. A fixed $`b` bounded away from zero assigns exponentially small mass to the empty model.

*Exercise 8.3.* Suppose a fixed group of models of total prior mass $`a>0` all have risk at most $`R_0` at the parameter of interest. Bound the aggregate risk in terms of $`a`, even if the group has millions of members.

*Hint.* Compare with the prior conditioned on the group.

*Solution 8.3.* Take $`q_j=\pi_j/a` on the group and zero outside. Then $`D(q\|\pi)=\sum_j q_j\log(1/a)=\log(1/a)`. The distributional comparison after Theorem 8.1 bounds aggregate risk by $`R_0+T\log(1/a)`. The comparison distribution may depend on the parameter for a pointwise bound, since at that parameter it remains fixed when taking expectation over $`Y`.

*Exercise 8.4.* Adapt Proposition 8.3 to coverage only over the origin and all vectors with at most $`s` nonzero coordinates. Give a bound using one nonzero coordinate at a uniformly random location of amplitude $`a=\tau\sqrt{(\log p)/2}` for $`p\ge2` and $`s\ge1`.

*Hint.* Compute the mixture second moment by separating equal and unequal locations.

*Solution 8.4.* With probability $`1/p` two independent locations coincide and their likelihood product has expectation $`\exp(a^2/\tau^2)=\sqrt p` under the null. Otherwise the expectation is one. Thus the chi-square divergence equals $`(\sqrt p-1)/p`. The event that the set contains at least one of these alternatives has probability under zero at least $`1-\alpha-\tfrac12\sqrt{(\sqrt p-1)/p}`. Intersect with coverage at zero to get probability at least $`1-2\alpha-\tfrac12\sqrt{(\sqrt p-1)/p}` of diameter at least $`a`. This lower bound uses only one-coordinate alternatives and makes no optimality claim for larger $`s`.

# 9. The geometry of the Lasso

An engineer fits a response to a collection of spectra. Two columns of the library are identical. If a procedure reports one of the corresponding substances and assigns zero weight to the other, how much support does the data give that decision? We will see that a fit can be uniquely determined down to its last decimal place while the identity of its active variables remains entirely unresolved.

Throughout this part $`X` is an $`n\times p` real matrix, $`X_j` its $`j`th column, and $`Y\in\mathbb R^n`. Write $`\langle u,v\rangle_n=u^\top v/n` and $`\|u\|_n^2=\langle u,u\rangle_n` for observation vectors. Coefficient norms use their ordinary unnormalized definitions. Unless otherwise indicated the design is fixed and the intercept has already been removed. Our convention for the Lasso is

$$`\begin{aligned} P(b)&=\tfrac12\|Y-Xb\|_n^2+\lambda\|b\|_1,\\ \widehat\beta&\in\arg\min_{b\in\mathbb R^p}P(b), \qquad \lambda>0 . \end{aligned}`

The original constrained formulation \[B-T\] restricts $`\|b\|_1` to a prescribed budget. Every solution above minimizes squared loss within its own attained budget. Otherwise a competitor would lower the penalized objective. Conversely, a constrained fit solves a penalized problem for a nonnegative multiplier that can depend on $`Y`. At a least-squares fit the multiplier may be zero.

## Faces of a norm ball

A minimizer exists because $`P` is continuous and $`P(b)\ge\lambda\|b\|_1` forces every sublevel set to be bounded. Let $`r=Y-Xb` and $`c=X^\top r/n`. A change by $`h` satisfies the exact identity

$$`\begin{aligned} P(b+h)-P(b) &=\tfrac12\|Xh\|_n^2-c^\top h\\ &\quad+\lambda(\|b+h\|_1-\|b\|_1). \end{aligned}`

If $`b_j` is nonzero, an infinitesimal move in either coordinate direction sees an ordinary derivative of $`|b_j|`. At zero the right and left slopes differ. This is the source of a whole interval of residual correlations for which fitting a coefficient at zero is optimal.

*Theorem 9.1 (optimality conditions).* A vector $`b` minimizes $`P` exactly when

$$`\begin{cases} c_j=\lambda\,\operatorname{sign}(b_j)& b_j\ne0,\\ |c_j|\le\lambda& b_j=0 . \end{cases}`

All minimizers have the same fitted vector, residual and $`\ell_1` norm.

*Proof.* Necessity follows by taking $`h=t e_j` in the identity, dividing by $`|t|` and letting $`t` approach zero from each side. Conversely put $`g=c/\lambda`. Then $`|g_j|\le1` and $`g_j b_j=|b_j|`. Consequently $`|b_j+h_j|\ge g_j(b_j+h_j)`, and summing gives $`\|b+h\|_1-\|b\|_1\ge g^\top h`. The objective difference is at least $`\|Xh\|_n^2/2`. If the two objectives are both minimal this last quantity must vanish, so the fits and residuals agree. Subtract the common squared loss from the common objective and divide by $`\lambda` to recover the norm.

The displayed conditions are often called the KKT equations, after Karush, Kuhn and Tucker. In convex terminology $`g` is a subgradient of the norm at $`b`. The supporting hyperplane $`g^\top u=\|b\|_1` at a nonzero solution can touch an entire face of the norm ball. Which points of that face give exactly the same fit is a question about the null space of $`X`.

Write $`\widehat r` for the unique residual. The set

$$`E=\{j:|X_j^\top\widehat r/n|=\lambda\}`

contains the support of every solution. Equality need not hold. If $`X_E` has independent columns, agreement of fits implies agreement of coefficients. This sufficient test for uniqueness is available after a fit and can work even for $`p` much larger than $`n`. The finer geometry of nonuniqueness is studied in \[B-Unique\].

## A coordinate calculation

For a nonzero column fix all coefficients except $`b_j`. Put $`r_{-j}=Y-\sum_{k\ne j}X_k b_k` and $`d_j=\|X_j\|_n^2`. The one-dimensional objective, up to an additive constant, is

$$`\tfrac12d_j t^2-\langle X_j,r_{-j}\rangle_n t +\lambda |t|.`

Apply Theorem 9.1 in that coordinate to obtain the unique update

$$`t=d_j^{-1}S_\lambda(\langle X_j,r_{-j}\rangle_n), \quad S_\lambda(u)=\operatorname{sign}(u)(|u|-\lambda)_+ .`

Here $`v_+=\max(v,0)`. A zero column always receives coefficient zero. The update is called soft thresholding. Cycling through coordinates while maintaining the residual costs order $`np` arithmetic per dense sweep. After each change subtract the column times the change in coefficient from the residual. Solving one coordinate exactly does not give a stopping rule for the whole fit. Later changes can undo earlier optimality conditions.

If $`X^\top X/n=I_p` the scores in these updates no longer depend on the other coordinates. For $`X^\top Y/n=(2,-0.7,0.5)^\top` and $`\lambda=0.5` the solution is $`(1.5,-0.2,0)^\top`. The third residual correlation attains the threshold exactly, so the third variable belongs to $`E` even though its coefficient vanishes.

Now suppose $`X_1=X_2=x`, $`\|x\|_n=1` and these are the only columns. The fitted vector depends only on $`t=b_1+b_2`. The smallest possible norm for this sum is $`|t|`, achieved by any split with both parts of the same weak sign. Hence $`t=S_\lambda(\langle x,Y\rangle_n)`. If the answer is positive, every point $`(a,t-a)` with $`0\le a\le t` is optimal. Coordinate order can determine which endpoint an implementation returns.

## A dual certificate in observation space

A residual $`u` is dual feasible if $`\|X^\top u/n\|_\infty\le\lambda`. Define

$$`D(u)=\langle Y,u\rangle_n-\tfrac12\|u\|_n^2.`

*Proposition 9.2.* The maximum of $`D` over feasible $`u` equals the minimum of $`P`. The unique maximizer is $`\widehat r`, the Euclidean projection of $`Y` onto the intersection of the feasible slabs. For every candidate $`b` and feasible $`u`,

$$`\begin{aligned} P(b)-D(u) &=\tfrac12\|Y-Xb-u\|_n^2\\ &\quad+\lambda\|b\|_1-\langle Xb,u\rangle_n . \end{aligned}`

*Proof.* Expand the square to obtain the identity. The second line is nonnegative since each coordinate of $`X^\top u/n` has magnitude at most $`\lambda`. Taking $`b=\widehat\beta`, $`u=\widehat r` makes the first term zero. The optimality conditions make every coordinate contribution in the second line zero as well. Thus the two extrema agree. Completing the square in $`D` leaves a constant minus $`\|Y-u\|_n^2/2`. The feasible set is closed and convex, and strict convexity of squared distance gives uniqueness.

At any iterate take $`r=Y-Xb`, $`t=\|X^\top r/n\|_\infty` and $`u=r/\max(1,t/\lambda)`. The gap $`G=P(b)-D(u)` is now computable and bounds the objective suboptimality from above. The projection inequality

$$`\langle Y-\widehat r,u-\widehat r\rangle_n\le0`

follows by differentiating squared distance along the feasible segment from $`\widehat r` to $`u`. Expanding that distance gives $`D(\widehat r)-D(u)\ge\|\widehat r-u\|_n^2/2`. It follows that if

$$`|\langle X_j,u\rangle_n|+ \|X_j\|_n\sqrt{2G}<\lambda ,`

every minimizer has zero coordinate $`j`. This is a safe screening rule in exact arithmetic. It uses the full gap, which must itself be based on a feasible dual vector. Rounding a nearly feasible vector as if it were feasible can invalidate a borderline decision.

## What happens between two penalty values

Suppose a solution has active set $`A` and signs $`v\in\{-1,1\}^{|A|}` with $`X_A` of full column rank. Write $`G_A=X_A^\top X_A/n`. Solving the active equalities gives

$$`b_A(\lambda)=G_A^{-1}(X_A^\top Y/n-\lambda v), \qquad b_{A^c}(\lambda)=0.`

Maintaining the assumed signs amounts to a finite list of strict linear inequalities in $`\lambda`. The inactive inequalities are also linear after resolving each absolute value into two inequalities. Their common feasible region is therefore an interval, possibly empty or a singleton. In its interior the same formula continues to give a solution. A coordinate can reach zero or a new residual correlation can reach a boundary. At such a point one must check the conditions again. Extrapolating the formulas blindly to smaller penalties can give an invalid path.

Consider normalized columns with mutual inner product $`1/2` and response correlations $`3` and $`2` in the same units. The threshold for the zero fit is $`3`. With the first coordinate alone active and positive, its value is $`3-\lambda` and the second residual correlation is

$$`2-(3-\lambda)/2=(1+\lambda)/2 .`

Thus the one-variable fit remains valid down to $`\lambda=1`. Below that value both coordinates are positive. Inverting the two by two Gram matrix gives

$$`b_1=(8-2\lambda)/3,\qquad b_2=(2-2\lambda)/3.`

These branches agree at one. The second coordinate has raw correlation two but does not enter at two because the fitted first column accounts for part of that correlation. A rule thresholding the raw scores independently would give the wrong answer throughout most of the path.

There is a monotonicity statement requiring no invertibility. Take $`0<\lambda_1<\lambda_2`, with minimizers $`b_1,b_2` at the respective penalties. Compare the first objective at both vectors and then the second objective in reverse order. Adding the inequalities cancels the losses and leaves

$$`(\lambda_2-\lambda_1) (\|b_2\|_1-\|b_1\|_1)\le0 .`

The norm therefore decreases weakly as the penalty grows. Substituting this back into the inequality for $`\lambda_1` shows that the training loss increases weakly. These arguments control two aggregate quantities. They impose no monotonicity on an individual coefficient. Even with fixed signs the slope is a coordinate of $`-G_A^{-1}v`, which can point toward a larger coefficient magnitude when the columns are correlated. Nor do these inequalities order the prediction errors on an independent validation sample.

For a concrete slope reversal take $`n=p=2` and an invertible design with Gram matrix having rows $`(1,3/2)` and $`(3/2,4)`. The determinant is $`7/4>0`, so a scaled Cholesky factor realizes it. With both signs positive the inverse Gram matrix applied to the vector of ones has entries $`10/7` and $`-2/7`. Choose $`Y` with $`X^\top Y/n=G(1,1)^\top+(1,1)^\top`, where $`G` is this Gram matrix. The solution at penalty one has both coordinates equal to one. For a small positive increase in the penalty, the first decreases at rate $`10/7` and the second increases at rate $`2/7`. Their sum falls, as required. This example also shows why the scales of the columns must be reported when comparing paths.

## Prediction with no rank assumption

Suppose $`Y=X\beta^*+\varepsilon`. Define $`\Delta=\widehat\beta-\beta^*` and the score magnitude $`Z=\|X^\top\varepsilon/n\|_\infty`. Optimality against the feasible competitor $`\beta^*` gives the basic inequality

$$`\begin{aligned} \tfrac12\|X\Delta\|_n^2 &\le \langle\varepsilon,X\Delta\rangle_n\\ &\quad+\lambda(\|\beta^*\|_1-\|\widehat\beta\|_1). \end{aligned}`

*Theorem 9.3 (slow rate).* On the event $`Z\le\lambda` every solution satisfies $`\|X\Delta\|_n^2\le4\lambda\|\beta^*\|_1`. In fact the constant four can be replaced by two.

*Proof.* Bound the inner product by $`\lambda\|\Delta\|_1` and use $`\|\Delta\|_1\le\|\widehat\beta\|_1+\|\beta^*\|_1`. This proves the first assertion. For the sharper version return to the proof of Theorem 9.1. It gives $`P(\beta^*)-P(\widehat\beta)\ge\|X\Delta\|_n^2/2`. Keeping this term doubles the coefficient on the left of the basic inequality. The same triangle inequality now gives the second assertion.

Assume $`\|X_j\|_n\le1` for every $`j` and independent errors satisfying $`\mathbb E\exp(t\varepsilon_i)\le\exp(\sigma^2 t^2/2)` for all real $`t`. Independence gives the same bound for each score with variance proxy $`\sigma^2\|X_j\|_n^2/n`. Applying exponential Markov inequalities for both signs and taking a union bound gives

$$`\Pr\{Z>t\}\le2p\exp(-nt^2/(2\sigma^2)).`

Choosing $`t=\sigma\sqrt{2\log(2p/\delta)/n}` controls the score with probability at least $`1-\delta`. Correlations among the scores can be arbitrary. The resulting prediction guarantee is called slow because the squared error bound scales as $`\sqrt{\log(2p/\delta)/n}` for a fixed norm budget and noise level. It remains useful when the design makes any coefficient bound impossible. Prediction here is measured on the observed design. Transferring it to a fresh observation requires further information.

*Figure 9. A corner of the constraint set.*

Contours of equal squared loss for a two-coordinate orthogonal design are centered at $`(2,1/2)`. The closest point in the unit absolute-sum ball is $`(1,0)`. A circle touching the corner explains how a nonzero observed coordinate can receive an exactly zero fitted coefficient.

## Exercises

*Exercise 9.1.* Determine the smallest nonnegative penalty for which zero is optimal. When that value is positive, can another solution coexist at the threshold?

*Hint.* Test the zero vector directly, then compare norms.

*Exercise 9.2.* An unpenalized intercept is added. Eliminate it analytically and identify the extra equality in the residual dual.

*Hint.* Vary the intercept while the slope is fixed.

*Exercise 9.3.* Suppose $`\|X_j\|_n=1` and the score of a feasible dual point is $`0.77\lambda` in absolute value. What gap suffices to screen this variable? Is equality at the threshold sufficient by this test?

*Hint.* Compare the uncertainty radius with the remaining margin.

*Exercise 9.4.* Let the mean be an arbitrary vector $`f` and $`Y=f+\varepsilon`. Show that on $`Z\le\lambda` the prediction error is at most $`\|f-Xb\|_n^2+4\lambda\|b\|_1` simultaneously for all $`b`.

*Hint.* Compare objectives before expanding around the mean.

## Solutions

*Solution 9.1.* At zero the residual is $`Y`. The threshold is $`\lambda_{\max}=\|X^\top Y/n\|_\infty`. A positive threshold forces every minimizer there to have the same norm as zero by Theorem 9.1, so all coordinates vanish. If the threshold is zero, zero solves unpenalized least squares and every vector in the null space also minimizes that objective. This explains why the positivity condition matters.

*Solution 9.2.* The conditional optimum for the intercept is $`\overline Y-\sum_j\overline X_j b_j`, where bars denote column means. Substituting it centers both response and design. The residual has sum zero, so the dual gains the equality $`\mathbf1^\top u=0`. Conversely this equality makes the intercept term disappear in the dual gap identity, and centered optimality plus the fitted intercept makes the gap zero. Column norms used in calibration should be computed after centering.

*Solution 9.3.* We require $`\sqrt{2G}<0.23\lambda`, or $`G<0.02645\lambda^2`. Equality only places the true score in a closed interval reaching the threshold. An active variable must attain the threshold, which remains possible at that endpoint. One cannot certify exclusion by this strict inequality test when it fails.

*Solution 9.4.* By optimality and cancellation of $`\|\varepsilon\|_n^2/2`,

$$`\begin{aligned} \tfrac12\|f-X\widehat\beta\|_n^2 &\le\tfrac12\|f-Xb\|_n^2\\ &\quad+\langle\varepsilon,X(\widehat\beta-b)\rangle_n\\ &\quad+\lambda(\|b\|_1-\|\widehat\beta\|_1). \end{aligned}`

The random term is bounded by $`\lambda(\|\widehat\beta\|_1+\|b\|_1)` on the same event for every $`b`. Cancel the estimated norm and multiply by two. Taking the infimum afterwards permits a choice of approximant balancing deterministic error and norm cost. No sparse representation of $`f` was assumed.

# 10. Cones and fast prediction bounds

Take two almost identical measurements of one quantity. The contrast between their coefficients is hard to estimate because a large change in that contrast barely alters the fit. A different pair of measurements may be nearly identical while neither is involved in the target signal. Should the latter pair condemn an entire prediction problem? Global eigenvalues treat both cases alike. A useful curvature condition should instead look at the possible directions of error.

## A restriction imposed by optimality

Continue with $`Y=X\beta^*+\varepsilon`, $`\Delta=\widehat\beta-\beta^*` and $`Z=\|X^\top\varepsilon/n\|_\infty`. For a set $`S\subseteq\{1,\ldots,p\}` let $`v_S` denote restriction to that set, extended by zeros when needed in a full-dimensional expression. Write $`s=|S|\ge1`. If $`S` contains the support of $`\beta^*`, the triangle inequality inside $`S` and the exact penalty outside it give

$$`\|\beta^*\|_1-\|\widehat\beta\|_1 \le \|\Delta_S\|_1-\|\Delta_{S^c}\|_1.`

*Lemma 10.1.* On $`Z\le\lambda/2`,

$$`\|X\Delta\|_n^2+\tfrac{\lambda}{2}\|\Delta_{S^c}\|_1 \le\tfrac{3\lambda}{2}\|\Delta_S\|_1 .`

*Proof.* The strengthened basic inequality from Theorem 9.3 bounds the squared prediction norm by the noise inner product and the penalty difference. The former is at most $`(\lambda/2)(\|\Delta_S\|_1+\|\Delta_{S^c}\|_1)`. Insert the preceding split in the penalty difference and collect coefficients.

Dropping the squared prediction norm shows that the error belongs to the cone

$$`\mathcal C(S,L)= \{v:\|v_{S^c}\|_1\le L\|v_S\|_1\}`

with $`L=3`. The set is invariant under scalar multiplication. It need not be convex since opposite active components can cancel under addition. There is no claim that the error itself has at most $`s` nonzeros. Its small coordinates outside $`S` can be numerous. What is bounded is their total mass compared with that on $`S`.

More generally $`Z\le t\lambda` with $`0\le t<1` gives the ratio $`(1+t)/(1-t)`. Calibrating $`\lambda` barely above the score level makes this cone much wider. Choosing a very large penalty narrows it while increasing shrinkage. The choice $`t=1/2` keeps both costs explicit.

## Two curvatures for two losses

Define the compatibility constant $`\phi(S,L)` and a restricted eigenvalue constant $`\kappa(S,L)` by

$$`\begin{aligned} \phi(S,L)&=\inf_{v\in\mathcal C(S,L),\,v\ne0} \frac{\sqrt{s}\|Xv\|_n}{\|v_S\|_1},\\ \kappa(S,L)&=\inf_{v\in\mathcal C(S,L),\,v\ne0} \frac{\|Xv\|_n}{\|v\|_2}. \end{aligned}`

These conventions matter. Some definitions replace the full denominator in the second quotient by the Euclidean norm on $`S` or on an enlarged active set. See \[B-BRT\] for restricted eigenvalues and oracle inequalities. Here the full denominator makes the coefficient conclusion especially direct. Both quotients are well defined since $`v_S=0` forces a cone vector to vanish. Cauchy–Schwarz gives $`\phi\ge\kappa`. Conversely $`\|v\|_2\le(1+L)\|v_S\|_1` on the cone, so $`\kappa\ge\phi/((1+L)\sqrt s)`. The constants can have different orders as $`s` grows even though they vanish simultaneously.

*Theorem 10.2.* Suppose $`\beta^*` is supported on $`S` and $`Z\le\lambda/2`. Use $`L=3` and suppress $`(S,3)` in the constants. When $`\phi>0`,

$$`\begin{aligned} \|X\Delta\|_n^2&\le 9s\lambda^2/(4\phi^2),\\ \|\Delta\|_1&\le 2s\lambda/\phi^2 . \end{aligned}`

With $`\kappa>0` one also has

$$`\|\Delta\|_2\le 3\sqrt s\,\lambda/(2\kappa^2).`

*Proof.* Put $`d=\|X\Delta\|_n`. If the error is nonzero then $`d>0` by compatibility. Lemma 10.1 gives $`d^2\le3\lambda\sqrt{s}\,d/(2\phi)`. Divide by $`d` and square. For the second claim add $`\lambda\|\Delta_S\|_1/2` on both sides of the lemma. We obtain

$$`\begin{aligned} \tfrac\lambda2\|\Delta\|_1 &\le2\lambda\sqrt s\,d/\phi-d^2\\ &\le s\lambda^2/\phi^2 , \end{aligned}`

by completing a square. Divide by $`\lambda/2` to obtain the asserted bound. Finally, replace $`\|\Delta_S\|_1` by $`\sqrt{s}\|\Delta\|_2` in the lemma and bound the left side below by $`\kappa^2\|\Delta\|_2^2`. Division proves the last claim. All bounds are automatic if the error is zero.

For normalized columns and the independent sub-Gaussian errors of Chapter 9 choose

$$`\lambda=2\sigma\sqrt{2\log(2p/\delta)/n}.`

With probability at least $`1-\delta` the squared prediction error is bounded above by

$$`\frac{18\sigma^2 s\log(2p/\delta)}{n\phi^2}.`

 This is the fast rate when compatibility stays bounded below. Comparing with Theorem 9.3 reveals a regime where the earlier guarantee remains preferable. If $`\|\beta^*\|_1` is tiny compared with $`s\lambda/\phi^2`, a norm budget can be much more informative than a support count. On a common score event both estimates hold and their minimum is valid.

## Geometry that global rank misses

Let $`x,z` be orthogonal unit vectors in the empirical norm and put $`X=[x,z,z]`. The global Gram matrix has a zero eigenvalue. Take $`S=\{1\}`. For every $`v`,

$$`\|Xv\|_n^2=v_1^2+(v_2+v_3)^2 .`

The compatibility constant is exactly one, with equality at $`e_1`. On the cone $`\|v\|_2^2\le(1+L^2)v_1^2`, so $`\kappa\ge1/\sqrt{1+L^2}`. Taking $`S=\{2\}` instead and $`L\ge1` admits the null vector $`(0,1,-1)^\top`. Both constants vanish. A statement uniform over all supports of size one would lose the valid conclusion for the first coordinate.

To see a gap in scale, take $`p=s`, $`S` the whole set, and an orthogonal design with first column of empirical length $`s^{-1/2}` and other lengths one. Then $`\kappa=s^{-1/2}`. For a diagonal Gram matrix with positive diagonal $`d_j`, weighted Cauchy–Schwarz gives

$$`\|v\|_1^2\le \left(\sum_j d_j^{-1}\right)\sum_j d_j v_j^2 .`

Choosing $`|v_j|=d_j^{-1}` attains equality. Thus $`\phi^2=s/(2s-1)` here, bounded below by one half. The example uses unequal scales deliberately. It demonstrates why a prediction theorem can survive a loss of Euclidean precision in one direction.

## Approximate sparsity

An exact zero is a strong modeling assumption. Let $`S` now be any set of size $`s` and define the omitted mass $`R=\|\beta^*_{S^c}\|_1`. The inequality on the inactive coordinates changes to

$$`\|\beta^*_{S^c}\|_1-\|\widehat\beta_{S^c}\|_1 \le 2R-\|\Delta_{S^c}\|_1 .`

The factor two comes from subtracting a vector that can oppose the true tail. The conclusion of Lemma 10.1 therefore has the additive term $`2\lambda R` on the right. The resulting error need no longer lie in the original cone, even on the good score event.

*Proposition 10.3.* If $`Z\le\lambda/2` and $`\phi(S,6)>0`, then

$$`\|X\Delta\|_n^2 \le\frac{9s\lambda^2}{4\phi(S,6)^2} +4\lambda R .`

*Proof.* If $`\|\Delta_{S^c}\|_1>6\|\Delta_S\|_1`, the negative inactive term absorbs the positive active term and $`d^2\le2\lambda R`. Otherwise apply compatibility on the enlarged cone. The bound becomes $`d^2\le ad+2\lambda R` for $`a=3\lambda\sqrt s/(2\phi(S,6))`. Since $`ad\le(a^2+d^2)/2`, rearranging proves the claim.

The score event is independent of which set is used in this comparison. One can take the best bound over all admissible $`S` without paying a separate failure budget per set. To interpret this, suppose $`\sum_j|\beta_j^*|^q\le M` for $`0<q<1` and select indices with $`|\beta_j^*|>\lambda`. Their count is at most $`M\lambda^{-q}`. For each remaining coordinate, $`|\beta_j^*|\le\lambda^{1-q}|\beta_j^*|^q`, so $`R\le M\lambda^{1-q}`. Under a uniform compatibility lower bound at these support sizes the prediction error is of order $`M\lambda^{2-q}`. When the threshold selects no indices, Theorem 9.3 alone gives the same order. This argument does not require knowing $`q` to run the estimator.

## An oracle inequality with leading constant one

The last calculation approximated a coefficient vector by discarding small coordinates. There are problems where the approximation of the mean is much better than the sum of discarded magnitudes suggests. Two sizeable omitted terms can have opposite effects on the fitted vector. We would like a comparison that charges only their combined effect in observation space.

Let $`Y=f+\varepsilon` for an arbitrary deterministic mean $`f`. Keep the definition of $`Z` and suppose $`Z\le\lambda/2`. Choose any comparator $`b` supported on a nonempty set $`S`. Write $`h=\widehat\beta-b` and $`d=\|Xh\|_n`. The sharper objective comparison from Chapter 9 gives

$$`\begin{aligned} &\|f-X\widehat\beta\|_n^2-\|f-Xb\|_n^2\\ &\qquad\le3\lambda\|h_S\|_1 -\lambda\|h_{S^c}\|_1-d^2 . \end{aligned}`

Indeed, expand both squared losses about $`f`, multiply by two and bound the noise term by $`\lambda\|h\|_1`. The penalty difference contributes at most $`2\lambda(\|h_S\|_1-\|h_{S^c}\|_1)`. The last negative square is precisely the improvement obtained from optimality at the estimated point.

If the right side is nonpositive we are done. Otherwise the error relative to this comparator must belong to $`\mathcal C(S,3)`. With $`\phi(S,3)>0` the right side is bounded by $`3\lambda\sqrt{s}\,d/\phi(S,3)-d^2`. Maximization over $`d` yields

$$`\begin{aligned} \|f-X\widehat\beta\|_n^2 &\le\|f-Xb\|_n^2\\ &\quad+\frac{9\lambda^2|S|}{4\phi(S,3)^2}. \end{aligned}`

For the empty comparator take $`b=0` and set the complexity term to zero. The earlier comparison then has a nonpositive right side. Taking the infimum over these choices compares the fit with a hypothetical procedure that knows which subspace provides the best compromise between approximation error and the displayed complexity cost. Such a comparison is called an oracle inequality. Its leading constant one refers to the coefficient of the approximation term. Inflating this coefficient can swamp the contribution one wants to understand when the best sparse approximation still leaves a large residual.

For example, let the columns be orthonormal in empirical norm. Decompose $`f` into a component perpendicular to the entire design and components along the columns, with coordinates $`a_j=\langle X_j,f\rangle_n`. For each selected set, the best comparator keeps its coordinates unchanged and zeros the others. Compatibility is one. Minimizing the bound coordinate by coordinate gives the perpendicular energy plus

$$`\sum_{j=1}^p\min\{a_j^2,9\lambda^2/4\}.`

The comparison adapts to a mixture of tiny and large coordinates. Thresholding the unknown $`a_j` defines the benchmark. Soft thresholding the noisy scores defines the attainable estimate. Conflating the two would let the fitting procedure observe the unknown mean.

Finally, the infimum over supports can be taken on a single event because every noise inner product in the derivation is controlled by the same dual norm. If each competing model used an independently estimated noise level or a different preprocessing of the response, this simultaneity would require a fresh proof. The number of comparisons alone does not determine the probability cost. Their dependence on the underlying event does.

## Bounding the size of the fitted model

The cone only bounds mass outside the true support, so at first sight it permits arbitrarily many tiny false coefficients. The optimality conditions can add a count bound when the design has suitable upper spectral control. Put $`A=\operatorname{supp}(\widehat\beta)` and $`m=|A|`. For $`m>0` let $`\Lambda(A)` be the largest eigenvalue of $`X_A^\top X_A/n`. Each active residual correlation has magnitude $`\lambda`. On $`Z\le\lambda/2` the corresponding correlation with the prediction error therefore has magnitude at least $`\lambda/2` by the reverse triangle inequality. Squaring and summing gives

$$`\frac{m\lambda^2}{4} \le\|X_A^\top X\Delta/n\|_2^2 \le\Lambda(A)\|X\Delta\|_n^2 .`

Inserting Theorem 10.2 yields $`m\le9\Lambda(A)s/\phi^2`. The upper eigenvalue is evaluated on a random support, but the inequalities hold deterministically for every realization on the score event. If the whole Gram matrix has bounded largest eigenvalue, the count is proportional to $`s` for fixed positive compatibility.

An alternative argument needs only a bound on submatrices of one predetermined size $`k`. If $`m\ge k`, choose any $`k` of the active coordinates and repeat the same calculation on them. A uniform upper eigenvalue bound $`B` at that size forces $`k\le9Bs/\phi^2`. Thus if that numerical inequality is violated, $`m<k`. This reasoning avoids assuming a bound at the unknown size of the fitted model. Even a sharp upper bound on the count does not identify which coordinates have been selected.

*Figure 10. The error cone in two dimensions.*

For support containing coordinate one, the condition $`|h_2|\le 3|h_1|` leaves two sectors. A vertical null direction lies outside them. A design can therefore lack global curvature and still be well conditioned on the admissible errors.

## Exercises

*Exercise 10.1.* Show that $`\kappa(S,L)>0` exactly when the null space meets the cone only at zero. Explain why this criterion alone does not give a uniform asymptotic rate.

*Hint.* Normalize in Euclidean norm and use compactness.

*Exercise 10.2.* Suppose $`\|X_j\|_n=1` and every off-diagonal absolute Gram entry is at most $`\mu`. Prove $`\kappa(S,L)^2\ge1+\mu-\mu(1+L)^2s`. When does this suffice at $`L=3`?

*Hint.* Bound the entire off-diagonal quadratic form by an expression involving $`\|v\|_1^2-\|v\|_2^2`.

*Exercise 10.3.* Suppose the computed objective is within $`\xi` of its minimum. Derive a prediction bound on $`Z\le\lambda/2` assuming exact sparsity and $`\phi(S,6)>0`. Do not assume KKT conditions for the computed vector.

*Hint.* Use the unstrengthened basic inequality and split into two cone cases.

*Exercise 10.4.* Let $`p=s`, $`X^\top X/n=I_s` and take noiseless data with every coefficient larger than $`\lambda`. Determine the exact prediction error. Does the factor $`s` merely reflect a loose inequality?

*Hint.* Compute every fitted coordinate.

## Solutions

*Solution 10.1.* The unit sphere intersected with the cone is compact and nonempty since $`S` is nonempty. The continuous map $`v\mapsto\|Xv\|_n` attains its minimum there. The minimum is zero exactly when an admissible unit null vector exists. Along a sequence of designs this positive minimum may approach zero arbitrarily quickly. For instance two normalized columns of correlation tending to one give contrast length tending to zero on a cone containing their difference. Rates require a quantitative lower bound.

*Solution 10.2.* The diagonal terms sum to $`\|v\|_2^2`. The remaining ordered pairs contribute at least $`-\mu(\|v\|_1^2-\|v\|_2^2)`. On the cone $`\|v\|_1\le(1+L)\sqrt s\|v\|_2`. Substitution and division give the claim. For $`L=3` one needs $`\mu<1/(16s-1)` for positivity by this argument. A single highly correlated pair far from the target can spoil the test, as the duplicated-column example illustrates.

*Solution 10.3.* For the computed error the inequality is

$$`\tfrac12d^2+\tfrac\lambda2\|\Delta_{S^c}\|_1 \le\tfrac{3\lambda}2\|\Delta_S\|_1+\xi .`

Outside the larger cone we obtain $`d^2\le2\xi`. Inside it, $`d^2\le3\lambda\sqrt s\,d/\phi(S,6)+2\xi`. Completing the square as in Proposition 10.3 yields $`d^2\le9s\lambda^2/\phi(S,6)^2+4\xi`. A feasible dual gap from Chapter 9 can supply $`\xi`. Solving to many orders below the statistical scale may give little benefit for this objective.

*Solution 10.4.* Soft thresholding subtracts $`\lambda` from every coordinate. Orthogonality therefore gives squared prediction error $`s\lambda^2`. Since compatibility equals one, the dependence on support size in Theorem 10.2 is attained up to a constant even without observational noise. This is a bias calculation for a fixed penalty. It does not assert that noiseless data require such a penalty.

# 11. Random designs and the number of observations

A lower bound on a restricted eigenvalue is a statement about a particular realized matrix. In many experiments that matrix is itself a sample. How many independent rows make the lower bound credible before the experiment starts? The answer will depend on whether the requirement concerns one model fixed in advance, all sparse models at once, or the larger collection of directions permitted by a penalty.

We begin with independent standard Gaussian entries. This model has identity population covariance. The empirical covariance $`G=X^\top X/n` is singular whenever $`p>n`, irrespective of sample quality. Our task is to control a collection of smaller principal submatrices and then extend that control to vectors that can have all coordinates nonzero.

## A uniform sparse event

For $`1\le k\le p` put

$$`\delta_k(X)= \max_{|J|=k}\|G_{JJ}-I_k\|_{\mathrm{op}},`

where the operator norm is induced by Euclidean length. Smaller sets are also controlled by padding a vector with zeros. Thus $`\delta_k\le u` means that every vector supported on at most $`k` coordinates has empirical squared image length between $`1-u` and $`1+u` times its own squared length.

*Lemma 11.1.* For $`0<u<1` and independent standard Gaussian entries,

$$`\begin{aligned} \Pr\{\delta_k(X)>u\} &\le 2\exp\bigg(k\log\frac{9ep}{k} -\frac{nu^2}{32}\bigg). \end{aligned}`

*Proof.* For a fixed Euclidean unit vector $`v`, $`n\|Xv\|_n^2` has a chi-square law on $`n` degrees of freedom. If $`W` has that law, integration of the Gaussian density gives $`\mathbb E e^{tW}=(1-2t)^{-n/2}` for $`t<1/2`. Exponential Markov bounds with $`t=a/(2(1+a))` and $`t=-a/(2(1-a))` respectively give upper and lower tail exponents

$$`-\tfrac n2(a-\log(1+a)),\qquad -\tfrac n2(-a-\log(1-a)).`

For $`0<a<1`, each parenthesis is at least $`a^2/4` by integrating its derivative from zero. The probability of an absolute deviation of $`W/n` from one exceeding $`a` is therefore at most $`2e^{-na^2/8}`.

Fix a coordinate set $`J` of size $`k`. Choose a maximal subset of its unit sphere with pairwise distances larger than $`1/4`. Balls of radius $`1/8` centered at these points have disjoint interiors and lie in the ball of radius $`9/8` around zero. Comparing volumes bounds the cardinality by $`9^k`. Maximality makes this set a net with covering radius $`1/4`.

Let $`M=G_{JJ}-I_k`. Choose a unit vector $`x` attaining the maximum absolute quadratic form and a net point $`v` within $`1/4` of it. The difference of quadratic forms is $`(x-v)^\top Mx+v^\top M(x-v)`, of magnitude at most $`\|M\|_{\mathrm{op}}/2`. Consequently the largest absolute quadratic form on the net controls at least half the operator norm. Apply the fixed-vector inequality with $`a=u/2` and sum over net points and supports. Finally $`\binom pk\le(ep/k)^k`, obtained from $`k!\ge(k/e)^k` by integrating $`\log x` up to $`k`. This proves the lemma.

The logarithm has two origins. The factor $`9^k` covers directions inside each coordinate space. The larger term at small $`k/p` counts the possible locations of that space. For a single known set we can omit the binomial factor entirely. Doing so for a support selected from the same data would change the probability statement.

## From sparse matrices to a cone

A successful sparse event does not directly apply to the Lasso error. That error can lie outside every coordinate subspace of dimension $`k`. The extension below uses the absolute sum of its block lengths.

*Lemma 11.2.* Put $`k=\min(2s,p)`, $`1\le s\le p`. For every $`v\in\mathbb R^p`,

$$`|v^\top(G-I_p)v| \le\delta_k(X) \left(\|v\|_2+\frac{\|v\|_1}{\sqrt s}\right)^2 .`

*Proof.* Sort the coordinates by decreasing absolute value and divide them into consecutive blocks $`J_1,J_2,\ldots` of size $`s`, with a possibly shorter last block. For any two blocks the restriction of $`G-I_p` to their union has operator norm at most $`\delta_k`. Expanding the quadratic form as a sum over ordered pairs therefore bounds its magnitude by

$$`\delta_k\left(\sum_i\|v_{J_i}\|_2\right)^2 .`

The first block contributes at most $`\|v\|_2`. For $`i\ge2` the largest magnitude in block $`i` is bounded by the average magnitude in the preceding full block. Hence $`\|v_{J_i}\|_2\le\|v_{J_{i-1}}\|_1/\sqrt s`. Sum this estimate once per block. The argument is deterministic and permits sorting the vector after the matrix is observed.

*Theorem 11.3.* For Gaussian $`X` with $`k=\min(2s,p)`, a sufficient sample size for $`\kappa(S,3)\ge1/\sqrt2` simultaneously over all nonempty $`S` of size at most $`s`, with probability at least $`1-\delta`, is

$$`n\ge80000\left(k\log(9ep/k)+\log(2/\delta)\right).`

*Proof.* On each such cone $`\|v\|_1\le4\sqrt s\|v\|_2`. Lemma 11.2 bounds the quadratic error by $`25\delta_k\|v\|_2^2`. Use $`\delta_k\le1/50`, whose probability is controlled by Lemma 11.1. Subtract the error from $`\|v\|_2^2` to obtain the required lower bound.

The constant is intentionally explicit and conservative. Several losses compound. We discretized every coordinate sphere, took worst cases in all block interactions, and used a single small distortion for every submatrix. The theorem explains the scale $`s\log(ep/s)` and is a poor way to forecast a practical transition point. In a study with $`p=10000`, $`s=10` and $`n=1000`, this sufficient condition is far from met. It makes no prediction of failure in that study.

## Combining design and noise events

On the sparse event above, every column has empirical squared length at most $`1+1/50`. This addresses a detail of the preceding chapter's normalization. A Gaussian design has expected squared column lengths one, but imposing a deterministic upper bound of one without rescaling would be unjustified. Assume independent errors with variance proxy $`\sigma^2` independent of the design. Conditional on the design event, the score bound of Chapter 9 holds with proxy $`(1+1/50)\sigma^2/n` for each coordinate. Take

$$`\lambda=2\sigma\sqrt{ \frac{2(1+1/50)\log(4p/\delta)}{n}} .`

Use Theorem 11.3 with failure budget $`\delta/2` and charge another $`\delta/2` for the conditional noise event. With probability at least $`1-\delta`, Theorem 10.2 then yields $`\|\Delta\|_2\le3\sqrt s\lambda`. For an independent new feature vector $`x` of identity covariance and zero mean,

$$`\mathbb E[(x^\top\Delta)^2\mid X,Y] =\|\Delta\|_2^2 .`

Thus here we do obtain an out-of-sample conditional guarantee for predicting the noiseless mean. Predicting a noisy new observation adds its independent noise variance. The argument would fail if the new features were chosen to align with the fitted error.

There is a logarithmic distinction worth retaining. The sample size for a geometric property involves $`\log(ep/s)`. Controlling the largest of $`p` individual scores in this proof costs $`\log p` at fixed confidence. These logarithms are comparable if $`s\le p^{1-c}` for fixed $`c>0`. If $`s` is close to proportional to $`p`, they can differ in order. A theorem about random matrix geometry alone cannot close that statistical gap.

## Normalizing after the draw

Suppose a practitioner forms $`\widetilde X=XD^{-1}` with $`D` diagonal and $`D_{jj}=\|X_j\|_n`. The data model becomes $`Y=\widetilde X\theta^*+\varepsilon` with $`\theta^*=D\beta^*`. Fitting an unweighted Lasso in $`\theta` corresponds to a weighted penalty $`\lambda\sum_j D_{jj}|b_j|` in the original units. The support is unchanged by the transformation when all columns have positive length. A unit of coefficient error in one model need not represent the same error in the other.

For a quantitative comparison suppose $`\delta_k(X)\le u<1`. Every $`k`-sparse $`v` gives a $`k`-sparse $`D^{-1}v`, with squared length between $`\|v\|_2^2/(1+u)` and $`\|v\|_2^2/(1-u)`. Applying the sparse event once more shows

$$`\frac{1-u}{1+u}\|v\|_2^2 \le\|\widetilde Xv\|_n^2 \le\frac{1+u}{1-u}\|v\|_2^2 .`

Thus $`\delta_k(\widetilde X)\le2u/(1-u)`. With $`u=1/101` this is at most $`1/50` and the cone proof applies directly to the normalized design. The score calibration now uses unit column lengths exactly. Meanwhile any Euclidean coefficient bound in the normalized problem can be translated back at a cost at most $`1/\sqrt{1-u}`. This way of analyzing normalization avoids pretending that the entries within a normalized Gaussian column are independent. The sum of their squares is fixed, precluding that independence. All randomness in the proof was handled before dividing by the random lengths.

## A converse by packing outputs

We can prove a necessary sample size for uniform two-sided geometry without assuming any design distribution. Take $`p\ge16s` and suppose every $`2s`-sparse vector satisfies

$$`\alpha\|v\|_2\le\|Xv\|_n\le B\|v\|_2, \qquad 0<\alpha\le B .`

Choose a family of size-$`s` subsets with pairwise intersections smaller than $`q=\lceil s/2\rceil`. To bound its attainable size, hold one set fixed and draw a uniform size-$`s` subset. The probability of containing any specified $`q` of the fixed indices is

$$`\prod_{j=0}^{q-1}\frac{s-j}{p-j}\le(s/p)^q .`

A union bound over choices of the $`q` indices gives probability at most $`2^s(s/p)^{s/2}` of an intersection of size at least $`q`. Greedily select one set and discard all sets with such an intersection, continuing until none remain. Each step discards at most this fraction of the original collection. Consequently the number $`M` selected satisfies

$$`\log M\ge\tfrac s2\log(p/s)-s\log 2 \ge\tfrac s4\log(p/s).`

Associate to each selected set its indicator divided by $`\sqrt s`. These are unit vectors with pairwise distances at least one. Their differences are $`2s`-sparse. Their images under $`X/\sqrt n` lie in the Euclidean ball of radius $`B` and have pairwise distances at least $`\alpha`. Comparing volumes of disjoint interiors of balls of radius $`\alpha/2` in the enlarged output ball now proves

$$`n\ge\frac{s\log(p/s)}{4\log(1+2B/\alpha)} .`

For a bounded distortion ratio this matches the sparsity and dimension dependence of the sufficient sparse event. The upper inequality was used to confine the outputs to a fixed ball. The proof does not give this conclusion for a one-sided restricted eigenvalue alone. Nor is this an impossibility theorem for estimating a single fixed coefficient vector.

## Correlated populations

An isotropic design can be unrealistic when features represent adjacent time points. A useful result from \[B-RWY, Theorem 1\] applies to independent centered Gaussian rows with covariance $`\Sigma`. Write $`\rho^2=\max_j\Sigma_{jj}`. For $`p\ge2`, with failure probability at most $`c_1 e^{-c_2 n}` for universal positive constants, simultaneously for every $`v`,

$$`\|Xv\|_n\ge \tfrac14\|\Sigma^{1/2}v\|_2 -9\rho\sqrt{\frac{\log p}{n}}\|v\|_1 .`

This is an imported result. It controls an empirical length from below with an additive tolerance depending on the vector. If the population length dominates $`\tau\|v\|_2` on the cone of interest, the displayed inequality gives empirical constant at least $`\tau/4-36\rho\sqrt{s\log p/n}` there. The tolerance becomes small at a rate governed by the scales and geometry of the population. Perfect duplication inside the target set can make $`\tau=0` permanently. Drawing more samples cannot make a population null direction visible.

## Exercises

*Exercise 11.1.* Derive an explicit sufficient sample size for all eigenvalues of $`X_J^\top X_J/n` to lie in $`[1/2,3/2]` with failure probability $`\delta` on one prescribed support of size $`s`.

*Hint.* Stop the proof of Lemma 11.1 before counting supports.

*Exercise 11.2.* Show that when $`p\ge2s` and $`n<2s` there are distinct $`s`-sparse coefficient vectors producing the same mean for every realized design.

*Hint.* Split a linear dependence into two parts.

*Exercise 11.3.* For the correlated Gaussian result, take $`\Sigma=(1-\theta)I_p+\theta\mathbf1\mathbf1^\top` with $`0\le\theta<1`. Give a sufficient $`n` for empirical restricted eigenvalue at least $`\sqrt{1-\theta}/8` on all cones of width three and support size $`s`.

*Hint.* Use the population quadratic form directly.

*Exercise 11.4.* If $`\delta_{2s}<1` and $`p\ge2s`, show that the best subset fit of size at most $`s` is stable under deterministic perturbation of the response by a vector of empirical length at most $`u`. Assume an exactly $`s`-sparse true mean representation.

*Hint.* Bound the distance between the two fitted means by comparing each with the noisy observation.

## Solutions

*Solution 11.1.* At distortion $`1/2` the net bound on this support is $`2\exp(s\log9-n/128)`. Taking $`n\ge128(s\log9+\log(2/\delta))` suffices. This choice remains valid for a random support chosen independently of $`X`, by conditioning on its value. A support selected from high empirical correlations of columns of $`X` generally changes the conditional design law.

*Solution 11.2.* Any $`2s` columns are dependent in $`\mathbb R^n`. Let $`v` be a nonzero kernel vector supported there. Partition those indices into two size-$`s` sets $`S,T`. Then $`v_S` and $`-v_T` are distinct and satisfy $`Xv_S=X(-v_T)`. Even an exact observation cannot identify both. The packing lower bound asks for quantitative stability, which is stronger than this injectivity property.

*Solution 11.3.* The diagonal entries are one. The population squared length is $`(1-\theta)\|v\|_2^2+\theta(\sum v_j)^2`, so $`\tau=\sqrt{1-\theta}` works globally. Requiring $`36\sqrt{s\log p/n}\le\tau/8` gives $`n\ge288^2s\log p/(1-\theta)`. The probability is the one in the imported theorem. The deterioration as $`\theta` approaches one reflects the near invisibility of contrasts.

*Solution 11.4.* Let $`\widetilde\beta` minimize squared loss over all vectors with at most $`s` nonzeros. The true vector is admissible, so the fitted residual has empirical length at most $`u`. By the triangle inequality $`\|X(\widetilde\beta-\beta^*)\|_n\le2u`. The difference has at most $`2s` nonzeros. Hence its Euclidean length is at most $`2u/\sqrt{1-\delta_{2s}}`. This proof is independent of computational cost. Finding a best subset can require a combinatorial search.

# 12. Recovering a support and its signs

A hospital has enough measurements to predict a laboratory outcome accurately. It now asks which assays could be removed from the panel. An accurate predictor gives one way to economize, but a claim that it has found all and only the assays with nonzero population coefficients is substantially stronger. Even small biases become decisive when the target is a collection of exact zeros.

We study recovery of $`\operatorname{sign}(\beta^*)`, with zero assigned sign zero. Throughout this chapter the true support $`S` has size $`1\le s<p` and $`X_S` has full column rank. Use $`v=\operatorname{sign}(\beta_S^*)`, $`G=X^\top X/n`, $`C=G_{SS}` and $`P_S=X_S C^{-1}X_S^\top/n`. The last matrix projects orthogonally onto the span of the active columns. These quantities are tools of analysis. The fitting procedure does not receive $`S` or $`v`.

## Guess the active equations first

What would the solution have to be if the desired signs were correct? Set every inactive coefficient to zero. The active equations of Theorem 9.1 then force a single candidate

$$`\begin{aligned} b_S&=\beta_S^*+C^{-1}(W-\lambda v),\\ W&=X_S^\top\varepsilon/n . \end{aligned}`

There are two possible failures. The active coefficients can cross zero, or the inactive residual correlations can exceed the penalty. Substituting this candidate into the residual separates the two effects.

*Theorem 12.1 (signed witness).* A Lasso solution with the prescribed signs exists if and only if both

$$`\begin{aligned} \operatorname{sign}(b_S)&=v,\\ \|U+\lambda d\|_\infty&\le\lambda , \end{aligned}`

where

$$`U=X_{S^c}^\top(I-P_S)\varepsilon/n,\qquad d=G_{S^c S}C^{-1}v .`

If the second inequality is strict, the candidate is the unique solution.

*Proof.* Any solution with these signs must have the displayed coefficients by invertibility of $`C`. Its residual is

$$`Y-X_S b_S=(I-P_S)\varepsilon+ \lambda X_S C^{-1}v .`

Multiplication by $`X_{S^c}^\top/n` gives the inactive score. Therefore both conditions are necessary, and when they hold the candidate satisfies every optimality condition. Strict inequality makes all inactive coefficients zero for every solution because the residual is unique. The active design is injective, so agreement of fits implies equality of coefficients.

The vector $`d` measures how shrinkage of the active variables alone creates an apparent incentive to include inactive ones. For an inactive column $`X_j`, the coefficients of its projection onto $`X_S` are $`C^{-1}X_S^\top X_j/n`. Their inner product with $`v` is $`d_j`. A small Euclidean projection can still combine many coefficients in the same sign direction. The condition $`\|d\|_\infty<1` is the strict irrepresentable condition for the specified signs \[B-ZY\]. A uniform condition over signs replaces each signed sum by a sum of absolute values. This replacement can be expensive when individual contributions cancel.

## A finite-sample sufficient condition

Assume $`\|X_j\|_n\le1` and $`\varepsilon\sim N(0,\sigma^2 I_n)` with $`\sigma>0`. Suppose

$$`\|d\|_\infty\le1-\eta,\qquad 0<\eta\le1.`

Put $`m_C=\max_{j\in S}(C^{-1})_{jj}` and let $`\beta_{\min}` denote the smallest magnitude of an active coefficient. The following calibration treats the two failure mechanisms separately.

*Corollary 12.2.* For $`0<\delta<1`, signed recovery by the unique solution has probability at least $`1-\delta` if

$$`\begin{aligned} \lambda&>\frac{\sigma}{\eta} \sqrt{\frac{2\log(4(p-s)/\delta)}n},\\ \beta_{\min}&>\lambda\|C^{-1}v\|_\infty\\ &\quad+\sigma\sqrt{\frac{2m_C\log(4s/\delta)}n}. \end{aligned}`

*Proof.* The covariance of $`C^{-1}W` is $`\sigma^2 C^{-1}/n`. A Gaussian tail bound in each of its $`s` coordinates and a union bound control its maximum magnitude by the second term in the signal threshold with failure probability at most $`\delta/2`. The first term pays for the deterministic shrinkage displacement. Together these keep every active coordinate within its original sign interval. For the inactive part each coordinate of $`U` has variance $`\sigma^2\|(I-P_S)X_j\|_n^2/n\le\sigma^2/n`. A second union bound gives $`\|U\|_\infty<\eta\lambda` except with probability at most $`\delta/2`. The claimed strict inequality follows by the triangle inequality, so Theorem 12.1 applies.

In fact the two noise vectors in this calculation are independent for Gaussian noise. They are linear functions of orthogonal projections of the noise. The proof only used a union bound. The variance in the inactive calculation can also be replaced by the largest squared length of a residualized inactive column times $`\sigma^2/n`. This smaller variance does not remove the deterministic margin requirement.

The factor $`\|C^{-1}v\|_\infty` deserves attention. A lower eigenvalue bound $`\lambda_{\min}(C)\ge c` gives $`m_C\le1/c` but only $`\|C^{-1}v\|_\infty\le\sqrt s/c` by a direct Euclidean argument. A prediction theorem based solely on a restricted eigenvalue may hide an expensive signal threshold. Corollary 12.2 is sufficient and uses worst-case magnitudes. In a particular coordinate, shrinkage may actually move the estimate away from zero.

## A full-rank design that selects a false variable

Let $`x_1,x_2,x_0` be orthonormal in empirical norm. Use the three columns $`x_1,x_2` and

$$`x_3=0.6x_1+0.6x_2+\sqrt{0.28}\,x_0 .`

All have unit length. The design is injective, and the smallest Gram eigenvalue is $`1-0.6\sqrt2>0`. Indeed the contrast $`x_1-x_2` corresponds to eigenvalue one, and the remaining two-dimensional Gram block has off-diagonal entry $`0.6\sqrt2` and diagonal entries one.

Take noiseless coefficients $`(B,B,0)` with $`B>0`. For $`0<\lambda<B` the restricted estimate is $`(B-\lambda,B-\lambda,0)`. Its inactive correlation is $`1.2\lambda`. Raising $`B` cannot restore the inactive inequality because the shrinkage remains unchanged. At $`\lambda\ge B` the restricted solution vanishes, so the prescribed signs are impossible at every positive penalty.

We can identify the actual solution for small penalties. Suppose its first two entries are both $`a>0` and its third is $`c>0`. The active equations reduce to

$$`B-a-0.6c=\lambda,\qquad 1.2(B-a)-c=\lambda .`

Hence $`c=5\lambda/7` and $`a=B-10\lambda/7`. For $`0<\lambda<7B/10` these values satisfy all signs, so they are the unique solution. The false coefficient approaches zero linearly and the squared prediction loss approaches zero quadratically. The support error remains one. Reversing the sign of the second true coefficient makes $`d=0` and restores the correct signed solution for $`0<\lambda<B`. The same Gram matrix has sharply different selection properties at two nearby modeling choices.

## Why the boundary matters

In the noiseless model Theorem 12.1 makes the weak condition $`\|d\|_\infty\le1` necessary whenever the prescribed signs occur. Under centered Gaussian noise a stronger obstruction appears. If $`d_j\ge1` for some inactive $`j` with nonzero residualized column, the inactive inequality implies $`U_j\le\lambda(1-d_j)\le0`. That event has probability one half or less for any positive penalty, even one selected from the data. For $`d_j\le-1` use the opposite sign. Thus along a sequence retaining such a coordinate, the chance of exact signed recovery cannot tend to one. When $`X_j` lies entirely in the active span, $`U_j=0` and this probability argument is unavailable. A deterministic boundary tie can instead produce multiple minimizers.

For random designs, both the inverse active Gram matrix and the inactive projections become random. A fixed-design statement may still be used conditionally, provided the conditional noise assumptions hold. The high-dimensional Gaussian threshold analysis in \[B-W\] resolves a finer question about the joint fluctuations of those projections. In applying such results, the number of irrelevant variables, signal size, covariance conditions and penalty sequence are all part of the regime. A sample size that ensures good prediction is no substitute for checking them.

## Detecting a weak signal

There is a separate obstruction independent of the Lasso. Consider testing $`\beta=0` against $`\beta=t e_j` for a known normalized column, $`t>0`, under Gaussian noise. The log density ratio is

$$`\frac{t X_j^\top Y}{\sigma^2} -\frac{nt^2}{2\sigma^2}.`

With equal prior probabilities the best rule chooses the alternative when $`\langle X_j,Y\rangle_n>t/2`, since pointwise this chooses the larger density. The two conditional error probabilities are both $`\Phi(-\sqrt n\,t/(2\sigma))`, where $`\Phi` denotes the standard normal distribution function. Any support estimator distinguishing these two supports would give a test by checking whether $`j` was selected. At least one of its error probabilities is therefore at least this value.

In particular if $`t` is a constant multiple of $`\sigma/\sqrt n`, uniform support recovery over the two models is impossible even for a known location. Searching many unknown locations introduces an additional cost. The next exercises distinguish this statistical cost from the bias of a particular convex estimator.

## Unknown location in an orthogonal dictionary

Assume $`X^\top X/n=I_p`. Let $`P_0` be the null distribution and let $`Q` be the uniform mixture of alternatives $`t e_j` over all $`p` coordinates. If $`L_j` is the corresponding density ratio against $`P_0`, then the ratio for $`Q` is $`L=p^{-1}\sum_jL_j`. Under the null the variables $`L_j` are independent since the Gaussian scores are independent. Their means equal one. Squaring the exponential of the preceding log ratio and integrating the normal score gives $`\mathbb E_0 L_j^2=\exp(nt^2/\sigma^2)`. It follows that

$$`\mathbb E_0(L-1)^2= \frac{\exp(nt^2/\sigma^2)-1}{p}.`

For any event $`A` the difference $`Q(A)-P_0(A)` equals $`\mathbb E_0[(L-1)\mathbf1_A]`, bounded above by the square root of this second moment by Cauchy–Schwarz. Let $`A` be the event that a proposed support estimator outputs a nonempty set. Its probability of a support error under the null plus its average error across the alternatives is at least

$$`P_0(A)+Q(A^c) \ge1-\sqrt{\frac{\exp(nt^2/\sigma^2)-1}{p}}.`

Consequently for $`nt^2/\sigma^2\le(1-c)\log p` with fixed $`0<c<1`, some model in this finite family has failure probability at least $`(1-p^{-c/2})/2`. We only asked the procedure to detect whether any coordinate is active, an easier decision than recovering its index. This proves the necessity of a logarithmic cost in one explicit setting. The argument cannot determine the sharp constant in a transition because the second moment can be dominated by rare very large density ratios. It also relies on $`p\le n` for the orthogonal design. Its purpose is to isolate the effect of searching many locations without the confounding effect of correlation.

## Exercises

*Exercise 12.1.* For a design with $`X^\top X/n=I_p` and $`q=p-s` null coordinates, compute the exact probability of no false positives under Gaussian noise. Give its limit if $`q` grows and $`\lambda=\sigma\sqrt{\log q/n}`.

*Hint.* Use independence and integrate a short interval under the normal density for a lower tail bound.

*Exercise 12.2.* In the three-column example replace both coefficients $`0.6` by $`1/2` and the last multiplier by $`\sqrt{1/2}`. Determine signed recovery for noiseless positive signals and compare it with arbitrarily small nondegenerate Gaussian noise.

*Hint.* The active Gram matrix remains the identity.

*Exercise 12.3.* Suppose a different argument guarantees $`\|\widehat\beta-\beta^*\|_2\le R`. Show how a postprocessing threshold recovers the support for $`\beta_{\min}>2R`. Is strict irrepresentability required for this statement?

*Hint.* Compare coordinatewise errors to the Euclidean error.

*Exercise 12.4.* After selection, regress $`Y` by ordinary least squares on the selected support. Suppose that support equals $`S` with probability at least $`1-\delta` and a fixed-support least-squares error bound holds with failure probability $`\gamma`. Give a valid bound on failure for the refit. Why cannot one generally use the original Gaussian noise law conditional on the selection event?

*Hint.* Put the two events on the same probability space.

## Solutions

*Solution 12.1.* Each null score is $`N(0,\sigma^2/n)` and the scores are independent since their joint law is Gaussian and their covariance is diagonal. Soft thresholding makes the probability $`(1-2\Phi(-\sqrt n\lambda/\sigma))^q`. At $`u=\sqrt{\log q}\ge1`, integration from $`u` to $`u+1/u` gives $`\Phi(-u)\ge c e^{-u^2/2}/u` with $`c=e^{-3/2}/\sqrt{2\pi}`. Thus $`q\Phi(-u)` tends to infinity and the displayed probability tends to zero by $`1-x\le e^{-x}`. A vanishing individual error probability can coexist with almost certain error somewhere.

*Solution 12.2.* Here $`d=1`. With no noise and $`0<\lambda<B` the restricted solution has positive entries and the inactive inequality holds at equality. Full column rank forces uniqueness even at the tie. With Gaussian noise of any positive variance the residualized column has positive length, so the inactive inequality forces $`U_3\le0`. Signed recovery has probability at most one half. The probability of satisfying a closed inequality at a deterministic boundary need not be continuous as the noise collapses.

*Solution 12.3.* Keep exactly the coordinates of magnitude strictly greater than $`R`. Every inactive estimated coordinate has magnitude at most $`R`, while every active one has magnitude at least $`\beta_{\min}-R>R` and the correct sign. This implication only uses the error bound. A restricted eigenvalue estimate can supply $`R` even in designs where the unthresholded Lasso fails to select exactly. Its resulting sufficient signal level often contains a factor $`\sqrt s`, an important cost of relying on a global norm.

*Solution 12.4.* Define the fixed-support fit using the true $`S` for every data set, whether or not it was selected. On the intersection of correct selection and its error event of probability at least $`1-\gamma`, the refit equals this fixed fit and meets the bound. Failure has probability at most $`\delta+\gamma`. Conditional on selection, the noise has passed inequalities involving the response. For a single orthogonal null coordinate selected by soft thresholding its score has been restricted to magnitude exceeding $`\lambda`. The unconditioned normal law assigns positive probability to the excluded interval. Treating these laws as identical can give seriously misleading uncertainty statements.

# 13. Adapting to scale and sparsity

Two unknown quantities have appeared repeatedly. The penalty for the score event depends on the noise level. The statistical price of searching for signals depends on how many there are. An experiment with ten true signals dispersed among a thousand coordinates has a different effective search problem from one with three hundred signals. This chapter examines two procedures, each designed to remove one kind of prior knowledge from the tuning rule.

## The square root changes the score

For a fixed design consider the estimator of \[B-Root\] written in our normalization,

$$`\widetilde\beta\in\arg\min_b \left\{\|Y-Xb\|_n+\lambda\|b\|_1\right\}.`

A positive penalty again makes sublevel sets bounded. For $`r=Y-Xb\ne0` the gradient of the first term is $`-X^\top r/(n\|r\|_n)`. At the true coefficient the dual norm of this gradient is

$$`Z_0=\frac{\|X^\top\varepsilon/n\|_\infty} {\|\varepsilon\|_n}.`

When $`\varepsilon=\sigma g` for some known distribution of $`g` and unknown positive scale, the scale cancels completely. If the direction law of $`g` is known conditionally on $`X`, one can calibrate the penalty from a conditional quantile of $`Z_0`. This property is called pivotality. It does not make the law insensitive to all changes in the error distribution. A change in heteroskedasticity can change the directional law even at the same total variance.

For a concrete analytic choice assume $`g` has independent standard Gaussian entries and $`\|X_j\|_n\le1`. With failure probability at most $`\delta/2`,

$$`\|X^\top g/n\|_\infty \le\sqrt{2\log(4p/\delta)/n}.`

The lower chi-square tail from Chapter 11 gives $`\|g\|_n^2\ge1/2` except with probability at most $`e^{-n/32}`. Hence for $`n\ge32\log(2/\delta)`, the choice

$$`\lambda=4\sqrt{\log(4p/\delta)/n}`

ensures $`Z_0\le\lambda/2` with probability at least $`1-\delta`. The two events can be dependent. Their union bound is valid because both probabilities refer to the same unscaled Gaussian vector.

## An error inequality with a random scale

Put $`\Delta=\widetilde\beta-\beta^*`, $`d=\|X\Delta\|_n`, $`a=\|\varepsilon\|_n>0` and $`\widehat a=\|\varepsilon-X\Delta\|_n`. Assume exact support $`S` with $`s` entries. Let $`\phi=\phi(S,3)>0` and $`t=\lambda\sqrt{s}/\phi`.

*Theorem 13.1.* On $`Z_0\le\lambda/2` the error belongs to $`\mathcal C(S,3)`. If $`t<1`,

$$`d\le\frac{3ta}{1-t^2}.`

*Proof.* Write $`A=\|\Delta_S\|_1` and $`B=\|\Delta_{S^c}\|_1` for the duration of the proof. Optimality gives $`\widehat a-a\le\lambda(A-B)`. Cauchy–Schwarz, applied to $`\varepsilon` and $`\varepsilon-X\Delta`, gives a lower estimate

$$`\widehat a-a\ge -\langle\varepsilon,X\Delta\rangle_n/a \ge-\tfrac\lambda2(A+B).`

Combining yields $`B\le3A`, hence $`\lambda A\le td`. In particular $`\widehat a\le a+td`. We need to preserve the negative inactive contribution when we square the residual. Use the identity

$$`\begin{aligned} d^2&=2\langle\varepsilon,X\Delta\rangle_n+ (\widehat a-a)(\widehat a+a)\\ &\le a\lambda(A+B)+ \lambda(A-B)(\widehat a+a)\\ &=\lambda A(2a+\widehat a)-\lambda B\widehat a\\ &\le td(3a+td). \end{aligned}`

The last step uses $`\widehat a\ge0`. If $`d>0`, bring the quadratic term to the left and divide. At $`d=0` the conclusion already holds.

The random scale is harmless for Gaussian noise. An upper chi-square tail controls $`a` by a constant times $`\sigma` with exponentially high probability. For example $`a^2\le3\sigma^2/2` outside an event of probability $`e^{-n/32}`. If $`t\le1/2`, the theorem gives $`d\le4ta`, recovering the familiar prediction scale. The extra hypothesis on $`t` prevents the upper bound on the fitted residual from feeding too much prediction error back into the inequality.

The gradient formula at the start of the chapter fails when an iterate interpolates. The proof above never differentiates at the estimate, so it includes this possibility. A useful computational representation for $`r\ne0` is

$$`\|r\|_n=\min_{u>0} \left(\frac{\|r\|_n^2}{2u}+\frac u2\right).`

Subtract $`\|r\|_n` from the expression to obtain $`(u-\|r\|_n)^2/(2u)`. The minimizer is the residual scale. For fixed $`u` the coefficient update solves an ordinary Lasso at penalty $`u\lambda`. If $`r=0`, the displayed minimum becomes an unattained infimum over positive $`u`. Imposing a positive minimum scale is a possible algorithmic choice that changes the objective near exact interpolation.

## A penalty on ranks

We turn to a different modification and return to squared loss. Let $`|b|_{(1)}\ge\cdots\ge|b|_{(p)}` denote the decreasing absolute coordinates. Given $`w_1\ge\cdots\ge w_p\ge0` with $`w_1>0`, define

$$`J_w(b)=\sum_{j=1}^p w_j |b|_{(j)} .`

The SLOPE estimator \[B-Slope\] minimizes $`\|Y-Xb\|_n^2/2+J_w(b)`. The weights include the entire regularization scale. Constant weights give the ordinary Lasso. A decreasing sequence assigns the highest prices to the largest ranks. A later discovery faces a smaller marginal penalty than the first one, but the ranks themselves are determined by the fit.

*Proposition 13.2.* The function $`J_w` is a norm, with dual norm

$$`J_w^*(u)=\max_{1\le k\le p} \frac{\sum_{j=1}^k |u|_{(j)}}{\sum_{j=1}^k w_j}.`

*Proof.* Pairing larger weights with larger magnitudes maximizes the sum over permutations. Swapping an inverted pair changes the value by the product of the two positive differences. Thus $`J_w` is the maximum of weighted sums of absolute coordinates, each subadditive and absolutely homogeneous. Positivity follows from its first term.

By the same interchange argument, maximize $`u^\top b` at fixed magnitudes of $`b` by aligning signs and orders. Write $`b_j^\downarrow=|b|_{(j)}` and $`b_{p+1}^\downarrow=0`. Summation by parts gives

$$`\sum_{j=1}^p |u|_{(j)}b_j^\downarrow =\sum_{k=1}^p(b_k^\downarrow-b_{k+1}^\downarrow) \sum_{j=1}^k |u|_{(j)} .`

Bound the last sum by the claimed maximum times the partial sum of weights. Reversing summation by parts now gives that maximum times $`J_w(b)`. Equality occurs for equal nonzero magnitudes on a maximizing initial segment and zeros elsewhere, with the appropriate signs.

The zero vector therefore solves the sorted problem exactly when every leading partial sum of the absolute response scores is at most the corresponding weight sum. This follows by considering all directional slopes at zero or applying the dual inequality. Checking each rank against its individual weight would impose a stronger condition.

## Computing the orthogonal solution

Assume $`X^\top X/n=I_p` and write $`y=X^\top Y/n`. Completing the square leaves $`\|y-b\|_2^2/2+J_w(b)` up to a constant. For fixed ordered magnitudes, the best signs and assignment again align with $`y`. The remaining minimization is

$$`\min_{t_1\ge\cdots\ge t_p\ge0} \frac12\sum_{i=1}^p(t_i-d_i)^2,\qquad d_i=|y|_{(i)}-w_i .`

The input $`d` may increase. Simply clipping its negative entries can return magnitudes out of order and fail to minimize the problem. The required projection is an instance of isotonic regression.

Start with one block per index and its mean $`d_i`. Whenever the mean of a block is strictly below that of the following block, pool them and replace their means by the mean over the entire union. Continue until block means are nonincreasing, then truncate negative block means to zero. Each merge reduces the number of blocks. Using a stack, append one index at a time and merge the last two blocks as long as necessary. Each block is created once and removed at most once, so the additional work after sorting is linear.

To verify the projection, observe that each block before clipping has the following property. The mean of any nonempty prefix is at most the full block mean. It holds initially. When merging adjacent means $`a<b`, a prefix within the first block has mean at most $`a`. A longer prefix averages the entire first block with some portion of the second of mean at most $`b`. Using fewer than all entries at the larger mean cannot push this average above the merged mean. This proves the invariant.

Let $`t` be the final clipped vector and $`D_k=\sum_{i\le k}(d_i-t_i)`. The invariant gives $`D_k\le0`, with equality at the ends of all positive blocks. Clipping can only decrease residual sums and affects a terminal segment. For any feasible $`v`, summation by parts gives

$$`(d-t)^\top v=\sum_{k=1}^p D_k(v_k-v_{k+1})\le0`

with $`v_{p+1}=0`. For $`v=t` the expression is zero because positive drops occur at the ends of positive blocks. Therefore $`(d-t)^\top(v-t)\le0`, precisely the projection inequality. Expanding $`\|d-v\|_2^2` proves optimality, with uniqueness by strict convexity.

For instance let the sorted score magnitudes be $`(6,5,2,1.9)` and the weights $`(4,2,1.8,1.6)`. The differences are $`(2,3,0.2,0.3)`, so pooling produces $`(2.5,2.5,0.25,0.25)`. The fitted magnitudes can tie even when no scores tie. Restoring the signs and original locations completes the computation.

## Two distinct adaptation guarantees

For independent Gaussian noise of known scale $`\sigma` in this orthogonal problem, $`y` has law $`N(\beta^*,\tau^2 I_p)` with $`\tau=\sigma/\sqrt n`. Fix $`0<q<1` and use

$$`w_i=\tau\Phi^{-1}(1-iq/(2p)).`

These are the two-sided normal thresholds associated with the Benjamini–Hochberg testing rule. The sorted convex optimization and the testing procedure need not select the same coordinates. Two results from the primary literature describe what the optimization achieves.

First, let $`R` be the number of nonzero estimated coordinates, $`V` the number among those whose true coefficient is zero, and $`p_0` the number of true zeros. In this orthogonal Gaussian model \[B-Slope, Theorem 1.1\] proves

$$`\mathbb E\frac{V}{\max(R,1)}\le q\,p_0/p .`

This controls the expected false discovery proportion. With many discoveries it can permit a substantial absolute number of false inclusions. It is not a guarantee of exact recovery. Orthogonality matters because it gives independent score noise before sorting. Correlated designs require additional analysis.

Second, for $`p\to\infty` and integers $`1\le s` with $`s/p\to0`, \[B-Su, Theorem 1.1\] proves the asymptotic minimax identity

$$`\sup_{\|\beta^*\|_0\le s} \mathbb E\|\widehat\beta-\beta^*\|_2^2 =(1+o(1))\,2\tau^2s\log(p/s).`

Here $`\|b\|_0` counts the nonzeros. The normalization follows by dividing the sequence problem by $`\tau` and rescaling the solution. The same fixed $`q` works across these sparsity levels without supplying $`s` to the algorithm. This result concerns risk in a sequence of orthogonal models and is imported separately from the discovery guarantee. A bound on a ratio of counts alone cannot control the magnitudes of missed signals or biased estimates.

The distinction between these two adaptations is practical. The square-root objective removed a common unknown noise scale from its score calibration. The sorted weights above still require that scale, while adapting the risk to unknown sparsity. Estimating the scale from the selected residuals and substituting it into the weights changes the joint distribution in both theorems. Neither result by itself proves validity of that substitution.

## Calibrating a pivotal score by simulation

Conditional on a fixed design, suppose the noise direction can be simulated exactly. Let $`Z_1,\ldots,Z_B` be independent copies of $`Z_0`, obtained without using the responses. Write $`Z_{[k]}` for the $`k`th smallest simulated value. In a continuous model the rank of the unseen $`Z_0` among these $`B+1` values is uniform by exchangeability. Consequently

$$`\Pr\{Z_0>Z_{[k]}\mid X\}=\frac{B+1-k}{B+1}.`

For distributions with atoms, use independent continuous labels to order tied scores. The strict exceedance event implies the corresponding rank exceedance, so the same fraction is an upper bound. Taking $`k=\lceil(1-\delta)(B+1)\rceil` when $`k\le B`, and setting $`\lambda=2Z_{[k]}`, controls the desired event over both the observation noise and the simulation. For $`B=999` and $`\delta=0.05` one uses order statistic $`950`. If $`k>B` this finite calibration cannot resolve the requested tail probability.

There are two subtleties. First, the guarantee averages over simulation randomness. Reusing a fixed simulated quantile across an indefinite sequence of new data sets does not convert the statement into conditional coverage given that quantile. Second, Theorem 13.1 still requires $`\lambda\sqrt{s}<\phi`. A random penalty that controls the score can occasionally be too large for the curvature argument. One can cap it at the deterministic Gaussian choice when that model is justified and split the failure budget between the two calibrations. On their intersection both thresholds dominate twice the score, so their minimum does also.

*Figure 13. Pooling adjacent fitted magnitudes.*

Four sorted magnitudes $`(5,4,3,1)` minus weights $`(3.5,2,1.5,1.25)` give $`(1.5,2,1.5,-0.25)`. Projection onto the nonincreasing nonnegative cone pools the first pair at $`1.75` and clips the last entry at zero.

## Exercises

*Exercise 13.1.* For $`n=p=1`, $`X=1` and $`Y>0`, find the square-root Lasso solution set for every $`\lambda>0`. What happens at interpolation?

*Hint.* Examine the slopes on the intervals cut by zero and $`Y`.

*Exercise 13.2.* Show that a square-root Lasso solution with nonzero residual solves an ordinary Lasso at a data-dependent penalty. Prove the converse for a candidate obeying the resulting fixed-point relation.

*Hint.* Compare the two subgradient conditions.

*Exercise 13.3.* Take $`p=2`, $`w=(3,1)` and sorted positive scores $`(2.5,1.4)`. Does the second score exceeding its own weight imply any discovery? Verify the answer in two ways.

*Hint.* Compute cumulative sums and then the pooled estimate.

*Exercise 13.4.* Prove $`\sum_{i\le s}w_i^2\le2\tau^2s\log(2ep/(qs))` for the normal weights. Explain why this calculation suggests a risk scale but cannot establish the imported minimax theorem.

*Hint.* Use an exponential normal tail bound and a lower bound for $`s!`.

## Solutions

*Solution 13.1.* The objective is $`|Y-b|+\lambda|b|`. Its outer slopes are $`-1-\lambda` and $`1+\lambda`. On $`[0,Y]` the slope is $`\lambda-1`. Thus for $`\lambda<1` only $`Y` minimizes, for $`\lambda>1` only zero minimizes, and at one the entire segment minimizes. A residual of zero is possible even for a strictly positive penalty. The squared-loss proof of unique fitted values used strict convexity, absent here along this segment.

*Solution 13.2.* At residual $`r\ne0` optimality requires $`X^\top r/(n\|r\|_n)=\lambda g` for a norm subgradient $`g` at the candidate. Multiplying by $`\|r\|_n` gives the ordinary KKT equations at penalty $`\lambda\|r\|_n`. Conversely any ordinary solution at that very penalty satisfies the original equation after division by its positive residual length. Convexity makes the condition sufficient. Mere convergence of a sequence of proposed penalties is not by itself this equation.

*Solution 13.3.* The partial score sums are $`2.5` and $`3.9`, below $`3` and $`4`. The dual condition therefore certifies zero. The subtracted sequence $`(-0.5,0.4)` violates monotonicity and pools to mean $`-0.05`. Clipping gives two zeros. Entrywise positive-part thresholding would have reported a spurious nonzero second rank.

*Solution 13.4.* For $`u_i=w_i/\tau>0` the one-sided tail $`iq/(2p)` is at most $`\exp(-u_i^2/2)`, giving $`u_i^2\le2\log(2p/(iq))`. Summing produces $`2s\log(2p/q)-2\log(s!)`. Apply $`s!\ge(s/e)^s` and restore the scale. This bounds a possible aggregate shrinkage contribution over early ranks. A proof of minimax risk must additionally control the random order, pooling and false inclusions, uniformly over all sparse signal magnitudes, and establish a matching lower benchmark.

# 14. Selecting groups and decomposing a penalty

A categorical factor with six levels may enter a design through five contrasts. A periodic feature can enter through a sine and a cosine. A smooth term can require a dozen spline coefficients. In each example the scientific choice is whether to retain the whole term. Selecting coordinates one at a time can make that decision depend on the basis used to write the term. A penalty that respects the intended unit of selection changes both the geometry and the scale of the noise to which one must compare it.

## A norm for a partition

Let $`\mathcal G` be a partition of $`\{1,\ldots,p\}` into $`M` nonempty groups. For $`g\in\mathcal G` write $`d_g=|g|` and let $`X_g` denote the corresponding block of columns. Assign a positive weight $`w_g` to each group. The group Lasso \[B-Group\] uses

$$`\begin{aligned} R(b)&=\sum_{g\in\mathcal G} w_g\|b_g\|_2,\\ P_G(b)&=\tfrac12\|Y-Xb\|_n^2+\lambda R(b). \end{aligned}`

The norm is unchanged under orthogonal changes of basis inside a block. Indeed if $`Q_g` is orthogonal one can replace $`X_g` by $`X_gQ_g` and $`b_g` by $`Q_g^\top b_g` while preserving both the fit and the penalty. A nonsingular but nonorthogonal change preserves the set of possible fits and can alter the penalty substantially. A basis chosen for computational convenience therefore still needs a metric.

For example, encode a single time of day by $`x_1=\cos t` and $`x_2=\sin t`. Moving the origin of time rotates the two columns. A coefficient initially equal to $`(1,0)` can become $`(1/\sqrt2,1/\sqrt2)` up to signs. The ordinary Lasso assigns costs one and $`\sqrt2` to the same function in the two descriptions. The group cost with unit weight is one in both. This invariance concerns descriptions of a fixed sampled function, with no assumption that the observed times are themselves evenly spaced.

*Lemma 14.1.* For the dual norm,

$$`R^*(z)=\max_g\|z_g\|_2/w_g.`

For a minimizer $`\widehat\beta` let $`r=Y-X\widehat\beta`. Each block satisfies

$$`\begin{aligned} X_g^\top r/n&=\lambda w_g \widehat\beta_g/\|\widehat\beta_g\|_2 &&\text{if active},\\ \|X_g^\top r/n\|_2&\le\lambda w_g &&\text{otherwise}. \end{aligned}`

Conversely these relations imply optimality.

*Proof.* Apply Cauchy–Schwarz in each group and extract the largest ratio to bound $`z^\top b` by $`R^*(z)R(b)`. For nonzero $`z` attain equality with $`R(b)=1` by taking just a maximizing block, parallel to its score and of length $`1/w_g`. For optimality, vary one block along any direction. A nonzero Euclidean norm has gradient equal to its unit vector. At the origin its directional derivative is the length of the direction. Requiring nonnegative one-sided derivatives gives the two displayed tests. For sufficiency, divide all block scores by $`\lambda`. Their combination has dual norm at most one and pairs with $`\widehat\beta` to give $`R(\widehat\beta)`. Thus it supports the norm there. Expanding squared loss proves that changing the coefficient by $`h` increases the objective by at least $`\|Xh\|_n^2/2`.

## Shrinking an entire component

If $`X_g^\top X_g/n=I_{d_g}`, fixing the other groups leads to the smaller problem

$$`\min_t \tfrac12\|t-z\|_2^2+\lambda w_g\|t\|_2, \qquad z=X_g^\top r_{-g}/n ,`

with $`r_{-g}` the partial residual excluding the group. At any fixed length the best direction is parallel to $`z` by Cauchy–Schwarz. Minimizing over nonnegative lengths gives

$$`t=\left(1-\frac{\lambda w_g}{\|z\|_2}\right)_+z`

for $`z\ne0` and zero otherwise. The entire block survives or disappears. The unit direction inside a surviving block has not been thresholded coordinate by coordinate. With $`z=(3,4)^\top` and $`\lambda w_g=2`, the new vector is $`(1.8,2.4)^\top`. Scalar soft thresholding at two would instead give $`(1,2)^\top`, with a different direction.

One can achieve within-group normalization for a full-rank block by writing $`X_g=Q_g T_g` with $`Q_g^\top Q_g/n=I`. Applying the ordinary Euclidean penalty to $`\theta_g=T_g b_g` is equivalent to charging $`\|X_gb_g\|_n` in the original coordinates. This defines the size of an effect in observation space and is invariant under all invertible basis changes within the block. It is a different statistical choice from charging $`\|b_g\|_2`. When the original block is rank deficient, a thin basis for its column space permits the same effect penalty without identifying a unique vector of original coefficients.

## The price of a large block

Suppose $`\varepsilon\sim N(0,\sigma^2 I_n)` and all blocks have within-group normalization. For each block $`X_g^\top\varepsilon/n` is distributed as $`\sigma z_g/\sqrt n`, where $`z_g` is a standard Gaussian vector of length $`d_g`. Different blocks can be dependent. Calibrating against the maximum of their lengths requires accounting for the typical size of each length as well as the search across blocks.

*Lemma 14.2.* For a standard Gaussian $`z` in dimension $`d` and $`t>0`,

$$`\Pr\{\|z\|_2\ge\sqrt d+\sqrt{2t}\}\le e^{-t}.`

*Proof.* For $`0<u<1/2`, put $`W=\|z\|_2^2`. The chi-square moment formula gives

$$`\begin{aligned} \log\mathbb E e^{u(W-d)} &=\tfrac d2[-\log(1-2u)-2u]\\ &\le\frac{d u^2}{1-2u}. \end{aligned}`

To obtain the inequality, bound $`1/k` by $`1/2` for every term of order $`k\ge2` in the logarithmic series and sum the resulting geometric series. Put $`v=\sqrt{t/d}` and choose $`u=v/(1+2v)`. Applying exponential Markov at threshold $`W-d\ge2\sqrt{dt}+2t` gives exponent at most

$$`\frac{dv^2}{1+2v} -\frac{2dv^2(1+v)}{1+2v}=-t .`

The square of $`\sqrt d+\sqrt{2t}` is at least the resulting threshold for $`W`.

Take $`t=\log(M/\delta)`, $`w_g=\sqrt{d_g}+\sqrt{2t}` and $`\lambda=2\sigma/\sqrt n`. Then with probability at least $`1-\delta`,

$$`R^*(X^\top\varepsilon/n)\le\lambda/2.`

A simple generalization treats blocks without normalization. Set $`L_g=\|X_g^\top X_g/n\|_{\mathrm{op}}^{1/2}`. The score then has the law of $`\sigma (X_g^\top X_g/n)^{1/2} z_g/\sqrt n`, whose length is bounded pointwise in this representation by $`\sigma L_g\|z_g\|_2/\sqrt n`. Multiplying the corresponding weight by $`L_g` suffices for every nonzero block. A zero design block may be discarded. Bounding all directions by the largest scale can be conservative if most block eigenvalues are small.

## The prediction theorem

Let $`\mathcal A` be the set of active groups, assumed nonempty, and define

$$`W_{\mathcal A}^2=\sum_{g\in\mathcal A}w_g^2,\qquad R_{\mathcal A}(v)=\sum_{g\in\mathcal A}w_g\|v_g\|_2.`

The group cone consists of directions satisfying $`R_{\mathcal A^c}(v)\le3R_{\mathcal A}(v)`. Let $`\kappa_G` be the infimum of $`\|Xv\|_n/\|v\|_2` over its nonzero elements.

*Theorem 14.3.* For the group Lasso in the exact linear model, assume the dual score event displayed above and $`\kappa_G>0`. Then

$$`\begin{aligned} \|X\Delta\|_n&\le \frac{3\lambda W_{\mathcal A}}{2\kappa_G},\\ \|\Delta\|_2&\le \frac{3\lambda W_{\mathcal A}}{2\kappa_G^2}. \end{aligned}`

*Proof.* Compare the fitted objective with that at $`\beta^*` using the strengthened inequality at the end of Lemma 14.1. The inner product with noise is at most $`\lambda R(\Delta)/2`. The group norm difference is at most $`R_{\mathcal A}(\Delta)-R_{\mathcal A^c}(\Delta)` because the true inactive blocks vanish. Hence

$$`\|X\Delta\|_n^2+\tfrac\lambda2R_{\mathcal A^c}(\Delta) \le\tfrac{3\lambda}2R_{\mathcal A}(\Delta).`

The cone follows. By Cauchy–Schwarz and disjointness, $`R_{\mathcal A}(\Delta)\le W_{\mathcal A}\|\Delta\|_2`. The lower bound on the empirical length now gives the first assertion by dividing by that length when positive. A second application gives the Euclidean assertion. A zero empirical length forces a zero cone vector.

For the normalized Gaussian calibration let $`h` denote the number of active groups and $`D` their total number of coordinates. Then $`W_{\mathcal A}^2\le2D+4h\log(M/\delta)`, giving squared prediction bound

$$`\frac{9\sigma^2}{n\kappa_G^2} \left(2D+4h\log(M/\delta)\right).`

There is a cost for estimating all coordinates of the chosen blocks and another for locating the blocks. Scalar sparsity would charge a search cost for every active coordinate. Group structure can improve that accounting when the effects really are dense within a few groups. Conversely, if each active group of one hundred features contains just one nonzero coefficient, paying for a hundred directions per discovery can be a large loss. The two restricted eigenvalues may also differ. Comparing only logarithms can lead to a poor modeling decision.

## What decomposability contributes

The argument can be separated from squared loss and from a partition. Let $`\mathcal M\subseteq\mathcal N` be subspaces of a finite-dimensional Euclidean parameter space. Write $`u_{\mathcal N}` for orthogonal projection and define $`u_{\mathcal N^\perp}` similarly. A norm $`R` is decomposable for $`(\mathcal M,\mathcal N^\perp)` if

$$`R(u+v)=R(u)+R(v) \quad(u\in\mathcal M,\ v\in\mathcal N^\perp).`

For disjoint active groups take both subspaces to be the active coordinate space. The distinction between the two subspaces allows an enlarged space of perturbations around a smaller model. This formulation follows \[B-Neg\].

Let $`\ell` be a convex differentiable empirical loss. Define its first-order remainder at the truth by

$$`D(h)=\ell(\beta^*+h)-\ell(\beta^*) -\nabla\ell(\beta^*)^\top h .`

Suppose $`\beta^*\in\mathcal M`, $`R^*(\nabla\ell(\beta^*))\le\lambda/2` and $`\ell(\beta^*+h)+\lambda R(\beta^*+h)` is at most its value at $`h=0`. Then

$$`D(h)+\tfrac\lambda2 R(h_{\mathcal N^\perp}) \le\tfrac{3\lambda}2R(h_{\mathcal N}).`

Indeed, first decompose the norm of $`\beta^*+h_{\mathcal N^\perp}` exactly. Adding $`h_{\mathcal N}` can reduce that norm by at most $`R(h_{\mathcal N})`. The linear part of the loss is bounded below by $`-\lambda R(h)/2`, and subadditivity finishes the proof. Convexity makes $`D(h)\ge0`, so the same cone argument applies.

Define $`\Psi=\sup_{u\in\mathcal N,\|u\|_2=1}R(u)` for nonzero $`\mathcal N`. If $`D(h)\ge c\|h\|_2^2` on the cone for some $`c>0`, division gives $`\|h\|_2\le3\lambda\Psi/(2c)`. More generally a lower bound $`D(h)\ge c\|h\|_2^2-\tau R(h)^2` yields the same result with $`c` replaced by $`c-16\tau\Psi^2` when positive, since $`R(h)\le4R(h_{\mathcal N})` on the cone and $`\tau\ge0`. This tolerance quantifies how much failure of global curvature is affordable.

The proof deliberately used only an objective comparison, so it also applies to points on the segment from the truth to a minimizer. This will matter in logistic regression, where quadratic curvature can deteriorate far from the truth. A global bound on the first-order remainder is stronger than the argument ultimately needs.

## A matrix example of the two subspaces

Consider a rectangular parameter matrix of rank $`r` with left and right singular spaces spanned by the columns of $`U` and $`V`. Use the nuclear norm, the sum of singular values. In orthonormal bases beginning with $`U` and $`V`, take $`\mathcal M` to consist of matrices supported in the upper-left $`r` by $`r` block. Take $`\mathcal N` to consist of matrices with the lower-right block zero. Orthogonality for the entrywise inner product makes $`\mathcal N^\perp` exactly the matrices supported in that lower-right block.

A sum of one matrix from $`\mathcal M` and another from $`\mathcal N^\perp` is block diagonal in these bases. Its transpose times itself is also block diagonal, so the singular values are the pooled singular values of the two blocks, including any required zeros. The nuclear norm is therefore additive for this pair. A perturbation in the upper-right block would share a column space with the original signal, making this argument fail. The larger space $`\mathcal N` reserves room for precisely such interactions.

Every member of $`\mathcal N` is a sum of a matrix supported on the first $`r` rows and one supported on the first $`r` columns. Its rank is at most $`2r`. Cauchy–Schwarz on the singular values bounds the nuclear norm by $`\sqrt{2r}` times the Frobenius norm. Thus $`\Psi\le\sqrt{2r}` in the corresponding Euclidean matrix geometry. This calculation gives the model complexity term. A statistical theorem for a specific observation operator must still establish a dual noise bound and curvature on the resulting cone.

## Exercises

*Exercise 14.1.* Show that the unweighted group norm lies between the Euclidean norm and $`\sqrt M` times that norm. Characterize equality at both ends and compute $`\Psi` on the active subspace with arbitrary positive weights.

*Hint.* Work with the vector of block lengths.

*Exercise 14.2.* For overlapping groups $`\{1,2\}` and $`\{2,3\}` with unit weights, test decomposability of the sum of group norms for the model space spanned by $`e_1` and its orthogonal complement.

*Hint.* Examine a perturbation along the shared coordinate.

*Exercise 14.3.* Assume the block Gram matrix has identity diagonal blocks and every off-diagonal block has operator norm at most $`\mu`. With equal weights and $`h` active groups, find a sufficient condition for positive $`\kappa_G`.

*Hint.* Compare each pairwise inner product with the product of the corresponding block lengths.

*Exercise 14.4.* Suppose all blocks have size $`d` and the truth uses at most $`h` full groups. Exhibit two regimes, using the rates proved here and in Chapter 10, where the preferred bound reverses when the within-group sparsity changes. Assume comparable positive restricted eigenvalue constants.

*Hint.* Take $`M=d` growing and fix the failure probability.

## Solutions

*Solution 14.1.* Put $`a_g=\|v_g\|_2`. Then $`\|a\|_2=\|v\|_2` and the unweighted group norm is $`\|a\|_1`. Squaring the latter shows equality at the lower end exactly when at most one block has positive length. Cauchy–Schwarz gives the upper end with equality when all block lengths agree. On an active subspace the weighted sum is maximized at unit length by choosing $`a_g` proportional to $`w_g` on those blocks. Therefore $`\Psi=W_{\mathcal A}`.

*Solution 14.2.* Here $`R(e_1)=1`, $`R(e_2)=2` but $`R(e_1+e_2)=\sqrt2+1<3`. The orthogonal perturbation interacts with the model inside the first group, destroying the additivity step. Merely allowing an index to occur twice in the formulas for a partition cannot justify the theorem. One would need a different choice of subspaces, a different penalty representation or another argument.

*Solution 14.3.* Put $`a_g=\|v_g\|_2`. Expanding the quadratic form over ordered block pairs gives $`\|Xv\|_n^2\ge(1+\mu)\|a\|_2^2-\mu\|a\|_1^2`. On the cone $`\|a\|_1\le4\sqrt h\,\|a\|_2`. Thus $`\kappa_G^2\ge1-(16h-1)\mu`. The condition $`\mu<1/(16h-1)` suffices. This is a uniform sufficient test, so a single problematic pair can make the test inconclusive even when the target cone is well behaved.

*Solution 14.4.* With $`M=d`, one has $`p=d^2`. For $`h` dense active groups, the group bound has dimension factor $`h(d+\log d)` and the scalar bound has factor $`hd\log(d^2)`. The group bound wins by a logarithmic factor in this comparison. If only one coordinate per active group is nonzero, the group bound remains of order $`hd` while the scalar factor becomes $`h\log(d^2)`. The comparison reverses. These statements concern sufficient upper bounds and leave open the realized errors of either method on a particular sample.

# 15. Sparse logistic regression and local curvature

A binary response brings two geometries into the same problem. The design determines whether two coefficient vectors create distinguishable linear predictors. The response law determines whether a change in a linear predictor produces a measurable change of probability. When nearly every outcome is already predictable with overwhelming confidence, even a well-conditioned design can carry little information about the size of a coefficient.

## The score and the information

For independent Bernoulli observations conditional on $`X`, write $`x_i^\top` for row $`i` and suppose

$$`\begin{aligned} \Pr\{Y_i=1\mid X\}&=\pi(\theta_i^*),\\ \theta_i^*&=x_i^\top\beta^*,\qquad \pi(t)=\frac{e^t}{1+e^t}. \end{aligned}`

The negative log likelihood per observation is

$$`\ell(b)=\frac1n\sum_{i=1}^n [A(x_i^\top b)-Y_i x_i^\top b], \qquad A(t)=\log(1+e^t).`

Use the estimator minimizing $`\ell(b)+\lambda\|b\|_1` over all coefficients, with $`\lambda>0`. Each summand is nonnegative, so the objective is coercive and attains its minimum. The argument here penalizes every component. An unpenalized intercept requires a separate existence check. For example if every response is one, increasing that intercept indefinitely reduces the loss without changing a penalty on the slopes.

Since $`A'=\pi` and $`A''(t)=\pi(t)(1-\pi(t))`, writing $`w(t)=A''(t)` gives

$$`\begin{aligned} \nabla\ell(\beta^*)&=X^\top(\pi^*-Y)/n,\\ \nabla^2\ell(b)&=X^\top W(b)X/n , \end{aligned}`

where $`\pi_i^*=\pi(\theta_i^*)` and $`W(b)` is diagonal with entries $`w(x_i^\top b)`. The Hessian is independent of $`Y` for this canonical link. Its weights never exceed $`1/4`, and there is no positive lower bound over the real line.

For $`\|X_j\|_n\le1`, conditional on the design each coordinate of the score is a sum of independent centered variables whose interval lengths are $`|X_{ij}|/n`. The scalar bound for a centered variable in an interval of length $`d` is $`\mathbb E e^{tZ}\le e^{t^2d^2/8}`. To see this, the second derivative of the log moment generating function is a variance under exponential tilting. It is at most $`d^2/4` by comparing with squared distance from the midpoint. Integrate twice with zero initial value and slope. Multiplying the bounds over observations gives variance proxy at most $`1/(4n)` and hence

$$`\Pr\{\|\nabla\ell(\beta^*)\|_\infty>u\mid X\} \le 2p e^{-2nu^2}.`

The choice $`\lambda=\sqrt{2\log(2p/\delta)/n}` therefore ensures the dual score event at level $`\lambda/2` with probability at least $`1-\delta`. A noise variance estimate is unnecessary here. This convenience is separate from the deterioration of the information matrix near extreme probabilities.

## What the likelihood remainder measures

For a direction $`h`, set $`u_i=x_i^\top h` and let $`D(h)` be the first-order remainder from Chapter 14. The terms linear in $`Y` cancel, giving

$$`\begin{aligned} D(h)=\frac1n\sum_i \big[A(\theta_i^*+u_i)-A(\theta_i^*)-\pi_i^*u_i\big]. \end{aligned}`

The summand equals the Kullback–Leibler divergence of the true Bernoulli distribution from the one with logit $`\theta_i^*+u_i`. Indeed the log probability of $`y` at parameter $`\theta` is $`y\theta-A(\theta)`. Subtract the candidate log probability from the true one and take expectation under the latter. Thus $`D` is exactly the excess conditional log loss averaged over the given design, even at a coefficient chosen from the observed responses, when assessed on fresh outcomes at those design points.

There is also a probability interpretation in squared error. For $`0<p_0,q_0<1` the divergence as a function of its first argument has derivative zero at $`p_0=q_0` and second derivative $`1/(p_0(1-p_0))\ge4`. Integrating twice yields a lower bound $`2(p_0-q_0)^2`. Consequently

$$`\frac1n\sum_i |\pi(\theta_i^*+u_i)-\pi_i^*|^2\le D(h)/2 .`

This direction of comparison needs no lower bound on response probabilities. The reverse comparison can deteriorate if the fitted model assigns a very small probability to an event with substantial true probability.

## Controlling curvature along a line

Let $`H_*=\nabla^2\ell(\beta^*)` and $`M(h)=\|Xh\|_\infty`. A useful observation from the analysis of logistic loss in \[B-Bach\] is that the third derivative is bounded by the second derivative in absolute value. Here it has an elementary proof,

$$`A'''(t)=w(t)(1-2\pi(t)),\qquad |(\log w)'(t)|\le1 .`

Integration gives $`w(t+v)\ge e^{-|v|}w(t)`. This compares curvature along an entire segment to curvature at its known starting parameter.

*Lemma 15.1.* For every $`h`,

$$`\begin{aligned} D(h)&\ge \psi(M(h))\,h^\top H_* h,\\ \psi(m)&=\frac{e^{-m}+m-1}{m^2} \quad(m>0),\qquad \psi(0)=1/2. \end{aligned}`

In particular $`\psi(m)\ge e^{-m}/2`.

*Proof.* Taylor's integral formula gives

$$`D(h)=\frac1n\sum_i u_i^2 \int_0^1(1-t)w(\theta_i^*+t u_i)\,dt .`

Bound each weight below by $`e^{-tM(h)}w(\theta_i^*)`. The common integral of $`(1-t)e^{-tm}` equals $`\psi(m)` by direct integration and is $`1/2` at zero. Replacing the exponential by $`e^{-m}` gives the simpler estimate. Summing the remaining terms yields the information quadratic form.

A uniform quadratic bound for all $`h` would be false. With a single normalized intercept at true logit zero, $`D(h)=\log(1+e^h)-\log 2-h/2` grows only linearly as $`h` tends to positive infinity. The exact factor $`\psi(h)` then decays like $`1/h`, consistent with this behavior. For a fixed radius, say $`M(h)\le1`, the simpler bound gives a useful constant. The next argument makes sure the estimator actually stays at that radius.

## Localization without assuming the answer

Assume $`\beta^*` is supported on $`S` with $`s\ge1`. Suppose $`|X_{ij}|\le K` and there is a positive $`\kappa_*` satisfying

$$`h^\top H_*h\ge\kappa_*^2\|h\|_2^2 \quad\text{for }h\in\mathcal C(S,3).`

For example, if $`|\theta_i^*|\le B` then the smallest weight is at least $`w(B)` by symmetry and monotonicity on the positive half-line. The restricted eigenvalue of Chapter 10 gives $`\kappa_*^2=w(B)\kappa(S,3)^2` as one admissible value when positive. A direct weighted bound can be larger if the few rows with small weights carry little of the design energy.

*Theorem 15.2.* Suppose $`\|\nabla\ell(\beta^*)\|_\infty\le\lambda/2` and

$$`24eK s\lambda\le\kappa_*^2 .`

For any penalized minimizer with error $`\Delta`,

$$`\begin{aligned} \|\Delta\|_2&\le\frac{3e\lambda\sqrt{s}}{\kappa_*^2},\\ \|\Delta\|_1&\le\frac{12e\lambda s}{\kappa_*^2},\\ D(\Delta)&\le\frac{9e s\lambda^2}{2\kappa_*^2}. \end{aligned}`

*Proof.* Let $`F` be the penalized objective. For $`0\le t\le1` convexity gives $`F(\beta^*+t\Delta)\le F(\beta^*)`. Apply the last argument of Chapter 14 to each $`h=t\Delta`. It gives the cone condition and

$$`D(h)\le\tfrac{3\lambda}2\|h_S\|_1 \le\tfrac{3\lambda}2\sqrt{s}\|h\|_2 .`

For any segment point with $`M(h)\le1`, Lemma 15.1 bounds the left side below by $`\kappa_*^2\|h\|_2^2/(2e)`. Thus the first Euclidean bound holds for that point. The cone implies $`\|h\|_1\le4\sqrt s\|h\|_2`, giving the second. It follows that

$$`M(h)\le K\|h\|_1\le \frac{12eKs\lambda}{\kappa_*^2}\le\tfrac12.`

If $`M(\Delta)\ge1`, the segment would contain a point with $`M(h)=1` by positive homogeneity. The preceding implication rules this out. Hence the bounds apply at $`h=\Delta`, and substitution into the upper bound for $`D` gives the final claim.

The factor $`s\lambda` in the localization condition is restrictive. With bounded scales and fixed positive information curvature, this proof can require sample size of order $`s^2\log p` for the chosen calibration. It bounds every logit change by the same worst possible coordinate sum, ignoring cancellations across the rows. A less demanding random-design theory must control how much curvature is supplied by many moderately sized projections. One cannot silently drop the localization condition after proving only the local inequality.

## Separation and numerical behavior

Consider a column $`x` with entries $`x_i=2Y_i-1`. Every observation is perfectly separated by a positive coefficient on this column. For this one-dimensional fit the loss is $`\log(1+e^{-b})`, strictly decreasing in $`b`. The unpenalized problem has infimum zero and no finite minimizer. Adding $`\lambda|b|` gives

$$`\widehat b= \begin{cases} \log((1-\lambda)/\lambda),&0<\lambda<1/2,\\ 0,&\lambda\ge1/2 . \end{cases}`

Differentiate on the positive half-line and check the one-sided slopes at zero. For small $`\lambda`, the fitted probability of each observed label is $`1-\lambda` and the Hessian is $`\lambda(1-\lambda)`. The coefficient diverges as the penalty is removed. This deterministic example describes a realized separation pattern. It does not license selecting a column by looking at $`Y` and then applying the preceding fixed-design concentration theorem.

For computation, evaluate $`A(t)` as $`\max(t,0)+\log(1+e^{-|t|})` and use a routine for the logarithm of one plus a small number. One may compute $`\pi(t)` from $`1/(1+e^{-t})` when $`t\ge0` and $`e^t/(1+e^t)` otherwise. In a weighted least-squares step, very small weights make explicit division by $`w(t)` dangerous. The quadratic expansion can instead be stored through the gradient and Hessian products. A proposed step solving a penalized quadratic approximation still needs a check against the actual objective.

There is a simple alternative using the global upper bound $`w(t)\le1/4`. Put $`L=\|X\|_{\mathrm{op}}^2/(4n)` for a nonzero design. Taylor expansion gives

$$`\ell(b+h)\le\ell(b)+\nabla\ell(b)^\top h +L\|h\|_2^2/2 .`

Minimize the right side plus $`\lambda\|b+h\|_1` over $`h`. The new vector is coordinatewise soft thresholding of $`b-\nabla\ell(b)/L` at $`\lambda/L`. Comparing the surrogate value at its minimizer with the value at $`h=0` proves descent of the actual penalized objective. This argument uses only upper curvature. It gives an implementable update even when a statistical lower curvature proof is difficult.

## Other canonical links

For a canonical exponential family with unit dispersion, the log likelihood contribution has form $`y\theta-A(\theta)` plus a term independent of the parameter. Where the normalizing integral can be differentiated twice, differentiation gives conditional mean $`A'(\theta)` and variance $`A''(\theta)`. The same deterministic remainder and Hessian calculations then hold. What changes are the distribution of the score and the behavior of the variance function.

For Poisson regression $`A(\theta)=e^\theta`. The derivative of the log curvature equals one, so Lemma 15.1 holds without alteration. The responses, however, are unbounded. A bounded-interval score argument would be invalid. At conditional mean $`\mu` the centered moment generating function is $`\exp(\mu(e^t-1-t))`. Thus even before using an exponential tail inequality one sees a dependence on the weighted design and on the largest admissible increment. Replacing the link requires a new probability calculation even when the deterministic proof transfers verbatim.

## Comparing observed and population weights

There is a useful consequence of localization for the Hessian that a numerical routine actually sees. Write $`\widehat H=\nabla^2\ell(\widehat\beta)` and $`m=\|X\Delta\|_\infty`. The logarithmic derivative bound on each weight applies in both directions, so every vector $`v` satisfies

$$`e^{-m}v^\top H_*v \le v^\top\widehat H v \le e^m v^\top H_*v .`

The proof multiplies the scalar comparisons by $`(x_i^\top v)^2` and averages. Under Theorem 15.2 we already established $`m\le1/2`, so the same comparison holds with the deterministic factors $`e^{-1/2}` and $`e^{1/2}`. It follows that curvature at the fitted point cannot collapse along an informative direction on this event.

The dependence on $`m` explains a limitation of using the observed Hessian as an automatic certificate. Although its entries are computable, the comparison needs a bound on the maximum logit error, and the proof of that bound used a curvature assumption at the true parameter. Replacing the unknown constant there by its empirical analogue without controlling the ratio would be circular. A separate bound on the true logits or a valid neighborhood argument can break this dependence.

*Figure 15. How information vanishes under separation.*

The success probability at linear predictor $`z` is $`\pi(z)=1/(1+e^{-z})`. The plot shows the curvature $`4\pi(z)(1-\pi(z))` on a unit scale. The largest information contribution is at zero. Near certainty about the response can coincide with weak curvature.

## Exercises

*Exercise 15.1.* Prove a bound on excess conditional classification error in terms of $`D(h)` for the plug-in rule that predicts one when the fitted probability is at least one half. Average over the observed feature vectors.

*Hint.* At a disagreement with the optimal label the true probability and the estimate straddle one half.

*Exercise 15.2.* When every true logit has magnitude at most two and $`\kappa(S,3)\ge1/2`, give an admissible information curvature constant and the resulting localization requirement.

*Hint.* Evaluate the smallest logistic weight on this interval.

*Exercise 15.3.* Under the separation pattern above, compute the exact penalty threshold for a zero solution if one uses loss summed over the observations. What happens to the fitted coefficient when the penalty is held fixed and the rows are replicated many times?

*Hint.* Divide the entire objective by the sample size.

*Exercise 15.4.* For Poisson regression assume $`\mu_i\le M`, $`|X_{ij}|\le K` with $`K>0` and $`\|X_j\|_n\le1`. Give a quadratic upper bound for the log moment generating function of one score for $`|t|\le n/K`, and deduce a moderate-deviation tail.

*Hint.* For $`|u|\le1`, the power series gives $`e^u-1-u\le u^2`.

## Solutions

*Solution 15.1.* At feature vector $`i` the cost of predicting the worse label is $`|2\pi_i^*-1|`. When that occurs, this quantity is at most twice the absolute probability error. On agreement the excess is zero. Average, apply Cauchy–Schwarz and use the divergence lower bound to get excess at most $`\sqrt{2D(h)}`. Ties at the true probability one half cost nothing. A bound on classification error alone cannot imply accurate probability estimates because decisions discard the size of the margin.

*Solution 15.2.* One may take $`\kappa_*^2=w(2)/4=e^2/[4(1+e^2)^2]`. Thus $`Ks\lambda\le e/[96(1+e^2)^2]` suffices. This number is small because both the worst observed weight and a worst-case logit displacement were used. The theorem gives a sufficient region of validity. Failure of this numerical check says nothing by itself about existence or quality of the fitted solution.

*Solution 15.3.* With summed loss the penalty after division is $`\lambda/n`. The zero threshold becomes $`\lambda=n/2`. At a fixed positive penalty and $`n>2\lambda` the coefficient is $`\log((n-\lambda)/\lambda)`, diverging as $`\log n` up to a bounded term. Replication changed the relative penalty and created no genuinely new information. This is why the normalization of a reported regularization parameter matters.

*Solution 15.4.* Write $`Z_j=\sum_i X_{ij}(\mu_i-Y_i)/n`. Independence gives the sum of the centered log moment functions at $`u_i=-tX_{ij}/n`. Each argument has magnitude at most one in the stated range. The log moment function is at most $`\sum_i\mu_i u_i^2\le Mt^2/n`. For $`M>0` choose $`t=nx/(2M)` at threshold $`0<x\le2M/K` and use both signs. The resulting probability of $`|Z_j|\ge x` is at most $`2e^{-nx^2/(4M)}`. Beyond that range the optimizing value exceeds the interval where we justified the moment bound.

For $`K>0` the endpoint $`t=n/K` is still available. Substitution gives, for $`x>2M/K`,

$$`\Pr\{|Z_j|\ge x\} \le 2\exp(-nx/K+nM/K^2) \le 2\exp(-nx/(2K)).`

Thus the exponent changes from quadratic to linear at a scale fixed by the column bound and the means. If $`M=0`, every summand with a nonzero loading is deterministic under the Poisson model. If $`K=0`, the score itself vanishes. These cases require no optimization.

# 16. Correcting shrinkage for inference

A sparse estimator is useful partly because it can return exactly zero. A statistic for inference faces a different demand. It must distinguish a zero parameter from alternatives separated by only a standard error, including cases in which a selection rule discards the coordinate under both models. The useful first step is to fix the target before examining the response.

Return to $`Y=X\beta^*+\varepsilon` with Gaussian noise of covariance $`\sigma^2 I_n` independent of the design. For now $`\sigma>0` is known. Write $`G=X^\top X/n`. We seek an interval for $`a^\top\beta^*`, where $`a` is a specified nonzero loading vector. The important case $`a=e_j` asks for one coefficient. The methods of \[B-VdG\] and \[B-JM\] use approximate inverse directions to remove the leading shrinkage error.

## The failure of a naive center

In an empirically orthogonal design the least-squares score for coordinate $`j` has law $`\beta_j^*+\sigma Z/\sqrt n` with $`Z` standard normal. The Lasso soft thresholds this score at $`\lambda`. Suppose $`\sqrt n\lambda/\sigma\to\infty`. At $`\beta_j^*=0` the estimated coordinate is zero with probability tending to one. An interval centered there of radius $`1.96\sigma/\sqrt n` covers with probability tending to one as well.

Now take $`\beta_j^*=3\sigma/\sqrt n`. The estimated coordinate is still zero with probability tending to one, but the same interval then misses the truth. Coverage tends to zero along this sequence. Checking coverage only for a large fixed signal and the exact null would miss the transition region. For a fixed large signal the bias itself also matters, since subtracting $`\lambda` can exceed many standard errors.

The orthogonal remedy is to add back the score of the residual in the desired coordinate. At any starting vector $`b`, one has

$$`b_j+X_j^\top(Y-Xb)/n=X_j^\top Y/n .`

This identity does not involve selection. General designs require a direction that reproduces the desired linear functional while keeping sensitivity to all other coordinates small.

## An exact decomposition

Let $`\widehat\beta` be an initial estimator. Choose $`u\in\mathbb R^n` using only $`X` and the preassigned loading. Define

$$`\begin{aligned} T_a&=a^\top\widehat\beta+ u^\top(Y-X\widehat\beta)/n,\\ \mu(u)&=\|a-X^\top u/n\|_\infty,\\ v(u)&=\|u\|_n . \end{aligned}`

The vector $`u` plays the role of an instrument in observation space. Writing it as $`Xm` for a coefficient vector $`m` transforms the approximation problem into $`Gm\approx a`.

*Proposition 16.1.* Conditional on $`X`,

$$`\begin{aligned} T_a-a^\top\beta^* &=u^\top\varepsilon/n+R_a,\\ R_a&=(a-X^\top u/n)^\top (\widehat\beta-\beta^*),\\ |R_a|&\le\mu(u)\|\widehat\beta-\beta^*\|_1 . \end{aligned}`

The first term is exactly normal with mean zero and variance $`\sigma^2 v(u)^2/n`.

*Proof.* Substitute the model in the residual, combine the two terms involving $`\widehat\beta-\beta^*`, and apply the dual inequality for the maximum norm. The remaining term is a fixed linear combination of independent Gaussian errors conditional on $`X`. Its variance follows by summing the squared coefficients.

The remainder and the Gaussian variable need not be independent. The term “debiased” refers to this cancellation calculation. Exact unbiasedness does not follow unless the remainder has expectation zero. In particular tuning $`u` after looking at large response correlations can destroy the claimed conditional Gaussian law even if the displayed algebra remains true.

If $`a` lies in the row space, exact cancellation is possible. Otherwise $`X^\top u/n=a` has no solution. The maximum norm is a natural way to tolerate the discrepancy because the initial estimator may come with an $`\ell_1` bound. The Euclidean distance from a coordinate vector to a low-dimensional random row space can be large even when its maximum-coordinate approximation error is small.

## Designing the correction

For a prescribed tolerance $`\mu` one can solve the convex problem

$$`\min_u \|u\|_n^2 \quad\text{subject to}\quad \|X^\top u/n-a\|_\infty\le\mu .`

When feasible, the solution exists and is unique by coercivity and strict convexity. Projecting any feasible vector onto the column space leaves its constraints unchanged and cannot increase its norm. Thus the optimizer lies in that space. With $`u=Xm` the objective becomes $`m^\top Gm`. A minimizing $`m` need not be unique, but the correction is. This formulation is closely related to the minimum variance direction in \[B-JM\].

For $`a=e_j` with $`\|X_j\|_n=1` the constraints force $`v(u)\ge1-\mu` by Cauchy–Schwarz. In a normalized design whose off-diagonal Gram entries in column $`j` have absolute values at most $`\mu`, the simple direction $`u=X_j` is feasible with $`v(u)=1`. Hence the optimal variance factor lies between $`(1-\mu)^2` and one for $`0\le\mu<1`. This argument exhibits the lower as well as the upper variance bound needed for standardization.

Here is a direct random-design calculation for that example. Start with independent $`N(0,I_n)` columns and normalize each to empirical length one. Conditional on $`X_j`, any other normalized column has the form $`\sqrt n\,g/\|g\|_2` with an independent standard Gaussian $`g`. Its empirical correlation with $`X_j` has the same distribution as $`g_1/\|g\|_2` by rotation. Consequently

$$`\begin{aligned} \Pr\{|G_{kj}|>t\mid X_j\} &\le\Pr\{\|g\|_2^2<n/2\}\\ &\quad+\Pr\{|g_1|>t\sqrt{n/2}\}\\ &\le e^{-n/32}+2e^{-nt^2/4}. \end{aligned}`

A union bound over columns makes $`t` of order $`\sqrt{\log p/n}` sufficient when $`\log p=o(n)` and $`p` grows. This is one concrete setting where a coordinate correction can have small maximum imbalance and controlled variance with many more columns than rows. Normalizing a model changes coefficient units as discussed in Chapter 11. The target here is the coefficient in the normalized design.

## Regressing one column on the others

When marginal correlations are large, a more useful direction can come from a separate regression of feature $`j` on the remaining features. This is often called nodewise regression. For $`\lambda_j>0` fit

$$`\widehat\gamma\in\arg\min_c \left\{\tfrac12\|X_j-X_{-j}c\|_n^2+ \lambda_j\|c\|_1\right\}`

and let $`r_j=X_j-X_{-j}\widehat\gamma`. A normalization suggested by \[B-VdG\] is

$$`\tau_j^2=\|r_j\|_n^2+\lambda_j\|\widehat\gamma\|_1 .`

*Lemma 16.2.* If $`X_j\ne0`, then $`\tau_j^2=\langle X_j,r_j\rangle_n>0`. Setting $`u=r_j/\tau_j^2` gives

$$`\langle X_j,u\rangle_n=1,\qquad \max_{k\ne j}|\langle X_k,u\rangle_n| \le\lambda_j/\tau_j^2.`

Moreover $`v(u)^2\le1/\tau_j^2`.

*Proof.* The KKT equations give $`\|X_{-j}^\top r_j/n\|_\infty\le\lambda_j`. Multiplying each equality on an active coordinate by the corresponding fitted coefficient and summing shows $`\langle X_{-j}\widehat\gamma,r_j\rangle_n=\lambda_j\|\widehat\gamma\|_1`. Add the squared residual norm. The two nonnegative terms could both vanish only if $`\widehat\gamma=0` and $`X_j=0`. Divide by $`\tau_j^2` for the correlation bounds. Finally $`\|r_j\|_n^2\le\tau_j^2` gives the variance claim.

Using $`\|r_j\|_n^2` alone in the denominator would overlook the penalty term and generally fail to normalize the target correlation to one. The lemma is deterministic. To infer asymptotic performance one still needs control of the random normalizer. A nearly deterministic relation between $`X_j` and the other features can make a low-variance correction impossible. A tuning parameter tending to zero is not enough to ensure that its ratio to $`\tau_j^2` tends to zero.

## Finite intervals and normal limits

Suppose an event of conditional probability at least $`1-\delta` gives $`\|\widehat\beta-\beta^*\|_1\le B`, where $`B` is a fixed bound given $`X`. Let $`z_{1-\alpha/2}` be the standard normal quantile. A conservative interval has center $`T_a` and radius

$$`z_{1-\alpha/2}\frac{\sigma v(u)}{\sqrt n} +\mu(u) B .`

Its conditional coverage is at least $`1-\alpha-\delta`. Indeed the Gaussian part and remainder part are each bounded at their respective failure levels. On the intersection the triangle inequality gives coverage. A zero correction vector is allowed, but in that case the entire interval relies on the initial bound. For target failure $`\gamma` one may choose $`\alpha+\delta=\gamma` before fitting.

For example, suppose $`a=e_j`, the columns are normalized and compatibility is at least $`\phi_0>0` on every relevant support of size $`s`. Use the conservative penalty from Theorem 10.2. On the score event one may take $`B=2s\lambda/\phi_0^2`. A known bound on sparsity is needed to turn this expression into a numerical certificate. Substituting the selected model size can underestimate $`B` precisely on samples with missed signals. An analyst who knows only the observed support has not thereby established this interval.

The asymptotic version separates the assumptions more sharply. Suppose along a sequence of models $`v(u)` is bounded away from zero with probability tending to one, and

$$`\begin{aligned} \mu(u)&=O_{\mathbb P}(\sqrt{\log p/n}),\\ \|\widehat\beta-\beta^*\|_1 &=O_{\mathbb P}(\sigma s\sqrt{\log p/n}). \end{aligned}`

Then the standardized remainder is $`O_{\mathbb P}(s\log p/\sqrt n)`. If $`s\log p=o(\sqrt n)`, it tends to zero in probability. Provided $`\widehat\sigma/\sigma\to1` in probability, the statistic

$$`\frac{\sqrt n(T_a-a^\top\beta^*)} {\widehat\sigma v(u)} \ \Longrightarrow\ N(0,1).`

The statistic can be defined arbitrarily on exceptional zero denominators of vanishing probability. To justify the limit first use the exact conditional Gaussian law with $`\sigma` in the denominator. Its unconditional distribution is the same standard law up to the exceptional event. Add the negligible standardized remainder and apply Slutsky's theorem to the scale ratio. Neither step requires independence of the initial estimator, scale estimate and Gaussian term.

One possible scale estimate in the exact Gaussian model is the empirical residual norm of the initial estimator. The reverse triangle inequality bounds its difference from $`\|\varepsilon\|_n` by $`\|X(\widehat\beta-\beta^*)\|_n`. If the prediction error in norm is $`o_{\mathbb P}(\sigma)`, the chi-square law gives ratio consistency. This argument presupposes an initial fit for which prediction consistency is proved without circular reliance on the proposed scale estimate. The square-root estimator is one route under the conditions of Chapter 13.

## What honesty demands

For a class $`\Theta_n` of data-generating parameters with target $`T(\theta)`, an honest interval at finite sample size satisfies

$$`\inf_{\theta\in\Theta_n} \Pr_\theta\{T(\theta)\in I_n\}\ge1-\alpha .`

An asymptotic version places a limit inferior outside this infimum. Pointwise convergence at each fixed parameter need not imply either statement. The proof of the preceding normal limit gives a uniform conclusion if the probability bounds, variance control and scale consistency hold uniformly. To see the role of uniformity, compare the standardized statistic with its Gaussian leading part on an event where their difference is at most $`t`. The distribution functions differ by at most the probability of the complementary event plus $`2t/\sqrt{2\pi}`, using the largest standard normal density. A common bound tending to zero after letting $`t` decrease proves uniform convergence. Individual convergence speeds may not provide one.

There is a basic mechanism that forces length. Let $`P_0,P_1` be two laws in the class with target values $`t_0,t_1`. Define total variation distance by $`\operatorname{TV}(P_0,P_1)=\sup_A|P_0(A)-P_1(A)|`. Under $`P_0` an honest interval contains $`t_0` with probability at least $`1-\alpha` and contains $`t_1` with probability at least $`1-\alpha-\operatorname{TV}(P_0,P_1)`. On the intersection its length is at least the distance between these targets. Therefore

$$`\begin{aligned} \mathbb E_0|I_n|&\ge |t_1-t_0|\\ &\quad\cdot(1-2\alpha-\operatorname{TV}(P_0,P_1))_+ . \end{aligned}`

The second law can also be a mixture over many parameter values sharing the same alternative target. Honesty at every component ensures the required mixture coverage. Constructing such mixtures that move the target and remain hard to distinguish is the technical work behind stronger lower bounds.

*Theorem 16.3 (imported length obstruction).* Consider independent Gaussian design rows with unknown precision matrix $`\Omega`, meaning covariance $`\Omega^{-1}`. Take independent centered Gaussian noise with unknown standard deviation $`\sigma`. Let $`\Theta(s)` restrict the support size to at most $`s`, the eigenvalues of $`\Omega` to $`[1/M_1,M_1]` for fixed $`M_1>1`, and $`0<\sigma\le M_2` for fixed $`M_2>0`. For fixed $`0<\alpha<1/2` and the sparsity range

$$`s\le c\min\{p^\gamma,n/\log p\}, \qquad 0\le\gamma<1/2 ,`

with a sufficiently small fixed $`c>0`, \[B-CG, Theorem 1 and Corollary 1\] give the following implications for the first coordinate. The minimum over honest intervals of the worst expected length on $`\Theta(s)` has order

$$`n^{-1/2}+s\log(p)/n .`

More strongly, fix $`0<\zeta<1` and a smaller sparsity level $`s_1\le(1-\zeta)s-1`. At each parameter $`(\beta^*,I_p,\sigma)\in\Theta(s_1)` the expected length of any interval honest over $`\Theta(s)` is at least a constant times

$$`\sigma\left(n^{-1/2}+s\log(p)/n\right).`

The constants in these comparisons can depend on the fixed class and confidence parameters. This is a statement about the specified random-design class. It allows uncertainty about both design covariance and noise level across the class even at a point where the actual covariance is identity. It does not claim the same obstruction for a known covariance or every fixed orthogonal design.

When $`s\log p` is much larger than $`\sqrt n`, the second term dominates. A procedure promising uniform coverage over that large class cannot usually revert to parametric expected length just because the realized parameter happens to be much sparser. The order of the simple correction remainder therefore identifies a genuine boundary for this formulation of honest inference. The implication is about the combination of class, coverage and length. It does not prohibit pointwise inferential improvements with additional information.

## Exercises

*Exercise 16.1.* For fixed $`X` and $`a` in the row space, find the minimum variance direction among those with zero imbalance. Identify the resulting center for full column rank.

*Hint.* Project the solution onto the column space and use a singular value decomposition.

*Exercise 16.2.* Suppose two normalized columns have correlation $`\rho\in[0,1)` and the target is the first coefficient. For a direction with imbalance at most $`\mu<1/2`, show $`v(u)\ge(1-2\mu)/\sqrt{2(1-\rho)}`. Interpret the limit.

*Hint.* Pair the direction with the contrast of the columns.

*Exercise 16.3.* For $`m` preassigned loadings sharing one initial estimator and one bound $`B`, construct simultaneous intervals with overall failure at most $`\gamma`. Can a loading be selected afterwards from these $`m` using observed values of the centers?

*Hint.* Pay once for the common remainder event.

*Exercise 16.4.* For an orthogonal design and known variance, calculate the total variation distance between the zero model and $`\beta^*=t e_1` for $`t>0`. Use the length argument to show a positive lower bound of order $`\sigma/\sqrt n` at the zero model.

*Hint.* The densities cross at the testing boundary from Chapter 12.

## Solutions

*Solution 16.1.* Write $`X=U D V^\top` with positive singular values in $`D` and $`a=Vc`. The constraints require $`U^\top u=nD^{-1}c`. Any orthogonal component increases the length without affecting them, so $`u=nU D^{-1}c` is optimal. The initial estimator cancels exactly from the center, leaving $`c^\top D^{-1}U^\top Y=a^\top X^\dagger Y`. With full column rank this is the ordinary least-squares contrast and the conditional variance is $`\sigma^2 a^\top(X^\top X)^{-1}a`.

*Solution 16.2.* The first correlation is at least $`1-\mu` and the second is at most $`\mu`. Hence $`\langle X_1-X_2,u\rangle_n\ge1-2\mu`. The empirical norm of the contrast is $`\sqrt{2(1-\rho)}`. Cauchy–Schwarz gives the claim. As $`\rho` approaches one, controlling approximate cancellation with fixed tolerance below one half forces the variance to grow. At exact duplication the constraints are infeasible.

*Solution 16.3.* Choose a remainder failure level $`\delta<\gamma` and use a two-sided Gaussian threshold at tail probability $`(\gamma-\delta)/m` for each loading. Add the corresponding $`\mu(u)B` to each Gaussian radius. A union bound over the Gaussian deviations and the one common remainder event gives coverage of all targets simultaneously. Therefore selecting any of these intervals afterwards retains coverage for its corresponding selected target in the unconditional sense. This is not conditional coverage given which target was selected. Constructing a new loading outside the family would also require additional analysis.

*Solution 16.4.* The maximizing event for the difference of probabilities is the region on which the alternative density exceeds the null density, since integrating their difference over that region collects its entire positive part. The event is $`\langle X_1,Y\rangle_n>t/2`. Its alternative and null probabilities differ by $`2\Phi(\sqrt n\,t/(2\sigma))-1`. Take $`t=c\sigma/\sqrt n` for a sufficiently small fixed $`c>0` that $`2\Phi(c/2)-1<1-2\alpha`. The two-point inequality now gives a fixed positive multiple of $`\sigma/\sqrt n` at zero. Establishing the larger sparsity-dependent term requires alternatives beyond this simple shift.

# 17. Covariance as an operator

A scientist records a vector of readings from a large sensor panel. The scientific question concerns the variance of a weighted average of the readings. If the weights are specified in advance, this is a one-dimensional estimation problem. If the weights will be chosen to maximize the observed variance, an error analysis for a predetermined average can be badly misleading. The direction of largest observed variance preferentially selects positive fluctuations.

Write $`X_1,\ldots,X_n` for independent copies of a centered random vector in $`\mathbb R^p` with covariance $`\Sigma`. Start with a known mean. Put

$$`S=\frac1n\sum_{i=1}^n X_i X_i^\top,\qquad E=S-\Sigma .`

For a symmetric matrix $`M`, write $`\|M\|_{\mathrm{op}}` for its largest absolute eigenvalue. By diagonalization,

$$`\|E\|_{\mathrm{op}} =\max_{\|u\|_2=1}|u^\top S u-u^\top\Sigma u|.`

This loss protects all unit contrasts simultaneously in absolute variance units. The normalization by $`\|\Sigma\|_{\mathrm{op}}` expresses the error relative to the strongest direction. A much stricter question asks that every contrast have a small error relative to its own variance. For invertible $`\Sigma` this second loss equals $`\|\Sigma^{-1/2}E\Sigma^{-1/2}\|_{\mathrm{op}}`. Whitening puts weak directions on the same footing as strong ones. That change can destroy an opportunity for accurate estimation.

## Exact calculations for Gaussian observations

Assume $`X_i` are Gaussian in this chapter. Orthogonal invariance of the loss permits us to diagonalize $`\Sigma` with eigenvalues $`\lambda_1\ge\cdots\ge\lambda_p\ge0`. In these coordinates $`X_{ij}=\sqrt{\lambda_j}g_{ij}` for independent standard normals. The diagonal sample variances have variance $`2\lambda_j^2/n`. For $`j\ne k`, the off-diagonal entries have mean zero and variance $`\lambda_j\lambda_k/n`. Summing over ordered pairs gives

$$`\mathbb E\|E\|_F^2 =\frac{(\operatorname{tr}\Sigma)^2+ \operatorname{tr}(\Sigma^2)}{n}.`

For $`\Sigma\ne0` define the effective rank

$$`r=\frac{\operatorname{tr}\Sigma}{\lambda_1}.`

It lies between one and the algebraic rank. The preceding formula gives a root mean squared Frobenius error between $`\lambda_1 r/\sqrt n` and $`\sqrt2\lambda_1 r/\sqrt n`. Replacing operator loss by Frobenius loss would therefore require $`n` much larger than $`r^2` for this argument to give a small normalized error.

Now inspect the first column only. Multiplication by the fixed leading eigenvector has expected squared error

$$`\mathbb E\|Ee_1\|_2^2 =\frac{\lambda_1^2(r+1)}{n}.`

Since $`\|E\|_{\mathrm{op}}\ge\|Ee_1\|_2`, we have identified a lower bound of order $`\lambda_1\sqrt{r/n}` for the root mean squared operator error. This calculation uses no maximization over random directions.

The same lower scale persists for expected loss. We include the argument because taking a square root of a second moment gives an upper bound for the mean, and reversing it without additional information would be false.

*Lemma 17.1.* In the Gaussian model with $`\lambda_1>0`,

$$`\mathbb E\|E\|_{\mathrm{op}} \ge\frac{\lambda_1}{60} \sqrt{\frac{r+1}{2n}} .`

*Proof.* Each coordinate $`Y` of $`Ee_1` is an average of independent centered variables. Up to scale a summand is either $`g^2-1` or $`gh` for independent standard normals. For the first variable the second and fourth moments are $`2` and $`60`, using $`\mathbb E g^{2j}=(2j-1)\mathbb E g^{2j-2}` from integration by parts. For the second variable they are one and nine. The fourth moment is thus at most fifteen times the squared second moment in both cases. The same inequality holds for their independent sums. On expanding the fourth power only individual fourth moments and six times the pairwise products of second moments remain. The latter coefficients are bounded by those of fifteen times the square of the sum of variances.

Put $`Z=\|Ee_1\|_2^2`. Apply Cauchy–Schwarz to each $`\mathbb E Y_j^2Y_k^2` and use the fourth moment bound. This yields $`\mathbb E Z^2\le15(\mathbb E Z)^2` even though different coordinates can be dependent. On the event $`D=\{Z\ge\mathbb E Z/2\}` we have $`\mathbb E[Z\mathbf1_D]\ge\mathbb E Z/2`, by bounding the contribution of the complement. A second Cauchy–Schwarz inequality implies $`\Pr(D)\ge1/60`. Lower bound $`\mathbb E\sqrt Z` by its contribution from $`D` and substitute the first-column calculation.

A second phenomenon occurs when $`r` is large relative to $`n`. The positive semidefinite order gives $`S\succeq X_1X_1^\top/n`, and so

$$`\mathbb E\|S-\Sigma\|_{\mathrm{op}} \ge \lambda_1(r/n-1).`

This is useful for $`r\ge2n`, when it gives at least $`\lambda_1 r/(2n)`. A single typical observation can have high energy across many coordinates. The sample covariance gives that observation's own direction a variance of at least its squared length divided by the number of observations. Combining with Lemma 17.1 gives the larger of the square root and linear rates up to an absolute constant, for every $`r,n`.

## An elementary upper bound

For a unit vector $`u` put $`v=u^\top\Sigma u`. If $`v=0`, both the observed and true variances vanish almost surely. Otherwise $`nu^\top Su/v` has the chi-square law with $`n` degrees of freedom. For $`t>0` set

$$`h_n(t)=2\sqrt{t/n}+2t/n.`

*Lemma 17.2.* For any fixed vector $`u`, of any length,

$$`\Pr\{|u^\top Eu|>v h_n(t)\}\le2e^{-t}.`

*Proof.* For a chi-square variable $`W` on $`n` degrees of freedom,

$$`\log\mathbb E e^{a(W-n)} =\frac n2\big(-\log(1-2a)-2a\big).`

For $`0<a<1/2`, bound $`1/j` by $`1/2` for $`j\ge2` in the logarithmic series. Summing the geometric majorant gives $`na^2/(1-2a)`. The same majorant holds for $`n-W` by taking absolute values in the series. Apply exponential Markov at $`a=\sqrt t/(\sqrt n+2\sqrt t)` with threshold $`2\sqrt{nt}+2t`. Each tail is at most $`e^{-t}`. Rescaling proves the claim.

Let $`d` be the algebraic rank of $`\Sigma`. All observations belong almost surely to its $`d`-dimensional range. On that space take a Euclidean net of radius $`1/4` on the unit sphere, with cardinality at most $`9^d`. Indeed a maximal separated set covers, and disjoint balls of radius $`1/8` about its points lie in a ball of radius $`9/8`. For any unit vector $`x` and net neighbor $`y`,

$$`|x^\top Ex-y^\top Ey| \le 2\|E\|_{\mathrm{op}}\|x-y\|_2 .`

Expand the difference as two bilinear forms to see this. Applying the inequality to a maximizing $`x` bounds the operator norm by twice the largest absolute net value. Thus, with probability at least $`1-\delta`,

$$`\|E\|_{\mathrm{op}} \le2\lambda_1 h_n(d\log9+\log(2/\delta)).`

For equal positive eigenvalues this agrees with our lower scales at fixed confidence. For unequal eigenvalues the proof loses information when it replaces every directional variance by $`\lambda_1`. A net fine enough to cover a very large sphere charges for directions whose typical variance may be negligible.

## The effective rank theorem

*Theorem 17.3 (imported Gaussian bound).* For the Gaussian observations above, all $`t\ge1` and an absolute constant $`C`, with probability at least $`1-e^{-t}`,

$$`\|S-\Sigma\|_{\mathrm{op}} \le C\lambda_1 \left(\sqrt{\frac{r+t}{n}}+\frac{r+t}{n}\right).`

The expected loss is bounded above by $`C'\lambda_1(\sqrt{r/n}+r/n)` for an absolute $`C'`.

This is a finite-dimensional consequence of \[C-KL, Theorem 4 and Corollary 2\]. The paper uses a general effective dimension involving $`(\mathbb E\|X\|_2)^2/\|\Sigma\|_{\mathrm{op}}`, bounded above by our $`r` by Jensen's inequality. The probability bound with the maximum of four terms there implies the displayed sum. For the expectation one may also integrate the tail. Split the positive half-line into the bound at $`t=1` and increments over successive integer $`t`, multiplied by exponentially decaying probabilities. Their sum is bounded by a constant times the initial scale because $`r\ge1`. The lower bounds above show that this dependence on effective rank cannot be improved in general for the sample covariance.

*Example 17.4.* Consider $`\Sigma=\operatorname{diag}(1,p^{-1},\ldots,p^{-1})` with $`p\ge2`. Its effective rank is $`2-1/p`. Even if $`p` grows exponentially in $`n`, the operator error tends to zero in probability at the usual $`n^{-1/2}` scale. For $`p>n` there is a unit vector in the kernel of $`S`. Its population variance is at least $`1/p` but the data assign it zero variance. Thus simultaneous relative accuracy at any tolerance below one is impossible. Accurate estimation of a covariance operator can coexist with complete failure of its inverse.

The effective rank is itself unknown. The theorem is immediately useful when a structural bound on it is available. Substituting the sample effective rank in the right side is a separate procedure. When $`p` is large the sample rank is at most $`n`, and its effective rank is likewise capped. Such a substitution could conceal precisely the regime where the linear term matters most.

## Centering as a matrix identity

For arbitrary observations $`x_i` and any candidate center $`c`, write

$$`B(c)=\sum_{i=1}^n(x_i-c)(x_i-c)^\top .`

For $`n>0` let $`\bar x` be the arithmetic mean. Each summand can be expanded about $`\bar x`. The mixed terms vanish in the sum because the centered vectors sum to zero, leaving

$$`B(c)=B(\bar x)+n(\bar x-c)(\bar x-c)^\top .`

This is stronger than minimum total squared distance at the mean. It states that the mean minimizes the scatter simultaneously for every linear contrast, in positive semidefinite order. Equality of the two scatter matrices forces $`c=\bar x` by taking traces. Equality along just one contrast $`u` forces only $`u^\top(c-\bar x)=0`.

Another expression uses pairs of observations. Expand the outer products to see that

$$`\begin{aligned} \sum_{i,j}(x_i-x_j)(x_i-x_j)^\top &=2nB(0)-2n^2\bar x\bar x^\top\\ &=2nB(\bar x). \end{aligned}`

There are $`n^2` ordered pairs including zeros. This representation removes a common location without estimating it explicitly. It does not create $`n^2` independent measurements. Two differences sharing an observation are correlated in general. For example, for three independent observations with common covariance $`\Sigma`, the cross covariance of $`X_1-X_2` and $`X_1-X_3` equals $`\Sigma`. Treating the list of pairs as an independent sample could give an illusion of an additional factor $`n` in precision.

Under independent observations with common mean and covariance, each squared difference outer product for distinct indices has expectation $`2\Sigma`. Summing gives $`\mathbb E B(\bar X)=(n-1)\Sigma`. This calculation justifies the unbiased divisor without any Gaussian assumption. The distributional shortcut in the next section requires the stronger model.

## Removing an unknown mean

Arrange the observations as rows of a data matrix $`D`. Centering replaces $`D` by $`HD`, where $`H=I_n-\mathbf1\mathbf1^\top/n`. Choose an orthogonal matrix whose last row is $`\mathbf1^\top/\sqrt n`. In these row coordinates $`H` becomes diagonal with $`n-1` ones and a final zero. For independent Gaussian rows with common mean $`\mu`, the first $`n-1` transformed rows have zero mean and covariance $`\Sigma`. Their cross covariances vanish by orthogonality and their joint law is Gaussian, so they are independent. The final row is $`\sqrt n\,\bar X^\top`.

It follows that $`D^\top HD/(n-1)` for $`n\ge2` has exactly the preceding known-mean distribution with sample size $`n-1`. It is also independent of $`\bar X`. For general observations the algebraic identity for centering survives. Independence of the transformed rows generally fails. In that setting, one route is to write the centered estimator with divisor $`n` as the known-mean estimator minus $`(\bar X-\mu)(\bar X-\mu)^\top`. The extra operator error is at most $`\|\bar X-\mu\|_2^2`. This reduction connects mean estimation directly to covariance estimation.

*Figure 17. A long spectrum with small effective rank.*

For eigenvalues $`1/j`, the algebraic rank grows by one for every added dimension, while effective rank equals a harmonic sum. At twenty coordinates the latter is only about $`3.60`. Both axes are linear.

## Exercises

*Exercise 17.1.* In the Gaussian model calculate $`\mathbb E\|Eu\|_2^2` for an arbitrary fixed unit vector $`u`. Which direction maximizes this quantity?

*Hint.* In an eigenbasis of $`\Sigma`, use reflections of single coordinates to identify the off-diagonal entries of $`\mathbb E E^2`.

*Solution 17.1.* Reflecting one coordinate preserves the data law and conjugates $`E^2` by the reflection. Each off-diagonal expectation must therefore equal its negative. The $`j`th diagonal expectation is the expected squared length of column $`j`, equal to $`(\lambda_j\operatorname{tr}\Sigma+\lambda_j^2)/n`. Consequently the desired answer is $`u^\top(\Sigma\operatorname{tr}\Sigma+\Sigma^2)u/n`. The coefficient increases with $`\lambda_j`, so every leading unit eigenvector maximizes it.

*Exercise 17.2.* Suppose $`\lambda_j=j^{-\alpha}` for $`1\le j\le p` and fixed $`\alpha>0`. Give the growth of $`r` and the condition on $`n` for the expected operator error to vanish along $`p\to\infty`.

*Hint.* Compare the decreasing sum with its integral.

*Solution 17.2.* The sum lies between $`\int_1^{p+1}x^{-\alpha}\,dx` and $`1+\int_1^p x^{-\alpha}\,dx`. Thus $`r` stays bounded for $`\alpha>1`, grows like $`\log p` for $`\alpha=1` and like $`p^{1-\alpha}` for $`\alpha<1`. Since $`\lambda_1=1`, the lower and upper estimates agree that $`r/n\to0` is necessary and sufficient. The respective requirements are $`n\to\infty`, $`n/\log p\to\infty` and $`n/p^{1-\alpha}\to\infty`.

*Exercise 17.3.* For a fixed nonzero Gaussian covariance, find the relative variance of $`\operatorname{tr}S`. Bound it using $`r`. Does accurate estimation of trace certify small operator loss?

*Hint.* Compare a sum of independent scaled chi-square variables with the rank of $`S`.

*Solution 17.3.* The trace has mean $`\operatorname{tr}\Sigma` and variance $`2\sum_j\lambda_j^2/n`. Divide by the squared mean and use $`\sum_j\lambda_j^2\le\lambda_1\operatorname{tr}\Sigma` to bound the relative variance by $`2/(nr)`. For $`\Sigma=I_p` this ratio tends to zero even with one observation. The rank-one sample covariance then has operator error at least one for $`p>1`, and its only positive eigenvalue has mean $`p`.

*Exercise 17.4.* Suppose $`A` and $`B` are positive definite, $`\lambda_{\min}(A)=a>0` and $`\|B-A\|_{\mathrm{op}}\le a/2`. Bound the inverse error. Show that an inverse square of $`a` in the bound is unavoidable.

*Hint.* Factor the inverse difference without diagonalizing both matrices together.

*Solution 17.4.* The quadratic form of $`B` on every unit vector is at least $`a/2`, so $`\|B^{-1}\|_{\mathrm{op}}\le2/a`. The identity $`B^{-1}-A^{-1}=B^{-1}(A-B)A^{-1}` yields an upper bound $`2\|B-A\|_{\mathrm{op}}/a^2`. In one dimension take $`A=a` and $`B=a/2`. The inverse error is $`1/a`, exactly the bound. Operator accuracy at the leading eigenvalue scale alone cannot provide this control.

# 18. Deleting small covariances

A thinly connected covariance matrix can have enormous effective rank. The identity is the extreme example. It has effective rank $`p`, but estimating it within the class of diagonal matrices requires estimating only $`p` separate variances. A maximum of scalar errors now determines operator accuracy. The challenge is to exploit a comparable structure when the locations of the nonzero off-diagonal entries are unknown.

We will first construct a confidence event for all entries and then study a purely deterministic map on that event. The distinction is useful when ordinary sample averages must be replaced by robust estimates. Any method giving the same entrywise event can feed the second stage. The thresholding principle and sparse matrix classes in this chapter follow \[C-BL\].

## Calibrating an entrywise noise level

Write $`\|M\|_{\max}=\max_{j,k}|M_{jk}|` and $`\|M\|_{\mathrm{row}}=\max_j\sum_k|M_{jk}|`. For a symmetric matrix,

$$`\|M\|_{\max}\le\|M\|_{\mathrm{op}} \le\|M\|_{\mathrm{row}}.`

The first inequality tests on coordinate vectors. For the second, take an eigenvector of largest absolute eigenvalue and consider its coordinate of largest magnitude. The absolute value of that coordinate times the eigenvalue magnitude is at most the same coordinate magnitude times the largest row sum. Cancel the nonzero coordinate. Symmetry matters because for a general matrix the operator norm can exceed every eigenvalue magnitude.

Let $`S` be the Gaussian sample covariance of Chapter 17 and assume $`\max_j\Sigma_{jj}\le M`, with $`M>0`. We need no control on $`\|\Sigma\|_{\mathrm{op}}` at this stage. For each $`j<k`, apply Lemma 17.2 to the vectors $`u=e_j+e_k` and $`v=e_j-e_k`. Polarization gives

$$`\begin{aligned} 4|E_{jk}|&=|u^\top Eu-v^\top Ev|\\ &\le h_n(t)(u^\top\Sigma u+v^\top\Sigma v)\\ &=2h_n(t)(\Sigma_{jj}+\Sigma_{kk}) \end{aligned}`

on the intersection of their two events. The cross covariances cancel from the variance sum. Applying the same lemma to each coordinate handles the diagonal.

*Proposition 18.1.* Put $`t=\log(2p^2/\delta)` and $`a=Mh_n(t)`. The simultaneous event

$$`\mathcal E_a=\{\|S-\Sigma\|_{\max}\le a\}`

has probability at least $`1-\delta`.

*Proof.* There are $`p+2\binom p2=p^2` vectors in the preceding argument. Each event fails with probability at most $`2e^{-t}`. Sum the failure probabilities and divide the polarization estimate by four. For Gaussian data with an unknown mean, use the unbiased centered covariance and replace $`n` by $`n-1` throughout.

If $`\log(p/\delta)=o(n)` the level has order $`M\sqrt{\log(p/\delta)/n}`. The logarithm pays for simultaneous validity even when the estimated locations of the active entries depend on the data. There is no independence assumption among coordinates of an observation.

## A deterministic threshold inequality

Keep diagonal entries unchanged. For $`j\ne k` set

$$`\widehat\Sigma_{jk} =S_{jk}\mathbf1_{\{|S_{jk}|>2a\}} .`

Assume $`S` is symmetric. For $`0<q<1` describe approximate sparsity by the bound

$$`\max_j\sum_{k\ne j}|\Sigma_{jk}|^q\le s .`

At $`q=0` interpret the sum as the count of nonzero off-diagonal entries, so a zero entry contributes zero. The parameter $`s` need not be integral for positive $`q`. It then depends on the measurement units. The bound allows long rows of small entries if their combined contribution is controlled.

*Theorem 18.2.* On $`\mathcal E_a` with $`a>0`, for any $`0\le q<1` satisfying the preceding sparsity assumption,

$$`\|\widehat\Sigma-\Sigma\|_{\mathrm{op}} \le a+s(3a)^{1-q}.`

All true zeros off the diagonal are set to zero. Every true off-diagonal magnitude strictly larger than $`3a` is retained with the correct sign.

*Proof.* A retained entry has true magnitude greater than $`a` by the reverse triangle inequality. Its error is at most $`a`, less than its true magnitude, and the sign is right. A deleted entry has true magnitude at most $`3a`, and its error equals that magnitude. In both cases

$$`|\widehat\Sigma_{jk}-\Sigma_{jk}| \le \min(|\Sigma_{jk}|,3a)`

for $`j\ne k`. For any $`x>0` and $`b>0`, $`\min(x,b)\le x^q b^{1-q}` by considering $`x\le b` and $`x>b` separately. The zero case uses the count convention. Sum over a row, add $`a` for the diagonal and bound the operator norm by the maximum row sum. The support conclusions follow from the same two cases.

For exact sparsity, this gives a sufficient sample size of order $`(1+s)^2\log p` times a diverging factor for consistency at fixed variance scale and failure probability polynomially small in $`p`. In particular, with bounded row degree the ambient dimension can greatly exceed sample size. Without sparsity an entrywise estimate by itself could give a factor $`p` in operator norm. The improvement is visible at the deterministic step.

*Example 18.3.* Consider the tridiagonal covariance with diagonal entries one and off-diagonal neighbors $`\rho` for $`|\rho|<1/2`. All other entries are zero. Its quadratic form is bounded below by $`(1-2|\rho|)\|x\|_2^2` because $`2|x_jx_{j+1}|\le x_j^2+x_{j+1}^2`. Its largest eigenvalue is at most $`1+2|\rho|`, so the effective rank is at least $`p/(1+2|\rho|)`. The threshold estimate has operator error at most $`7a` on $`\mathcal E_a` independently of $`p` apart from the logarithm. If $`|\rho|>3a` the entire adjacency pattern is recovered. Permuting the coordinate labels arbitrarily preserves this argument. No knowledge of the ordering was used.

The distinction between loss and support is important. In the same family take $`0<|\rho|\le a`. On the event $`\mathcal E_a` all neighbor entries are deleted, so support recovery fails at every edge. Nevertheless replacing the population off-diagonal entries by zero changes the operator norm by at most $`2a`. A procedure can estimate the matrix well while estimating its support poorly.

## Why sparsity needs a scale

Suppose the units vary by coordinate. Changing one reading from meters to millimeters multiplies all entries involving that reading by a thousand, and its diagonal by a million. A common threshold tuned to the new maximum variance may discard genuine relationships among all other coordinates. Standardizing the data can help. The following argument gives a fully observable threshold with the correct transformation under positive changes of scale.

Let $`\sigma_j=\sqrt{\Sigma_{jj}}>0`, $`D=\operatorname{diag}(\sigma_j)` and $`R=D^{-1}\Sigma D^{-1}`. The population standardization is for analysis only. Apply Proposition 18.1 to the standardized observations with $`M=1`. Writing $`h=h_n(t)<1`, we obtain simultaneously

$$`\begin{aligned} |S_{jk}-\Sigma_{jk}|&\le h\sigma_j\sigma_k,\\ (1-h)\sigma_j^2&\le S_{jj} \le(1+h)\sigma_j^2 . \end{aligned}`

Thus the sample correlation $`\widehat R_{jk}=S_{jk}/\sqrt{S_{jj}S_{kk}}` satisfies

$$`\|\widehat R-R\|_{\max}\le\frac{2h}{1-h}.`

Indeed $`b_{jk}=\sqrt{S_{jj}S_{kk}}/(\sigma_j\sigma_k)` lies between $`1-h` and $`1+h`. After division the sampling error contributes at most $`h/(1-h)`. The change of denominator contributes at most $`|R_{jk}||1/b_{jk}-1|\le h/(1-h)` by Cauchy–Schwarz. The diagonal is exactly one. Apply Theorem 18.2 to the correlations with level $`2h/(1-h)` and omit the diagonal charge. The resulting support rule compares $`|S_{jk}|` with $`4h\sqrt{S_{jj}S_{kk}}/(1-h)`, requiring no unknown $`\sigma_j`.

This transformation changes the sparsity assumption to one about the correlation matrix. It also changes the target loss. To return to covariance units, let $`\widetilde R` be the thresholded correlation and $`\widehat D` the diagonal matrix of sample standard deviations. Split

$$`\begin{aligned} \widehat D\widetilde R\widehat D-DRD &=\widehat D(\widetilde R-R)\widehat D\\ &\quad+(\widehat D-D)R\widehat D\\ &\quad+DR(\widehat D-D). \end{aligned}`

The first operator norm is at most $`M(1+h)\|\widetilde R-R\|_{\mathrm{op}}`. Since $`|\sqrt{1+z}-1|\le |z|` for $`z\ge-1`, $`\|\widehat D-D\|_{\mathrm{op}}\le h\sqrt M`. The remaining two terms together cost at most $`Mh(1+\sqrt{1+h})\|R\|_{\mathrm{op}}`. Estimation of the normalization can therefore matter even when the sparsity pattern has been perfectly selected. A zero population variance corresponds to a deterministic centered coordinate. It should be removed before dividing by standard deviations.

## Choosing a threshold on independent data

The simultaneous level from Proposition 18.1 may be conservative. Suppose a training sample produces a finite list of symmetric candidates $`T_1,\ldots,T_K` from different thresholds. Reserve $`m` fresh Gaussian observations and form their known-mean sample covariance $`S'`. To compare Frobenius errors, choose the candidate minimizing

$$`C_j=\|T_j\|_F^2-2\operatorname{tr}(T_j S').`

Conditional on training, the expectation of $`C_j` is $`\|T_j-\Sigma\|_F^2-\|\Sigma\|_F^2`. The unknown final term is common to all candidates. This does not imply that the minimum observed score is an unbiased estimate of the minimum expected score.

For two candidates put $`D=T_j-T_k`. Diagonalizing $`\Sigma^{1/2}D\Sigma^{1/2}` shows that a single validation quadratic form $`X^\top D X` has variance $`2\|\Sigma^{1/2}D\Sigma^{1/2}\|_F^2`. Indeed the form is a weighted sum of independent squared standard normals, with weights the eigenvalues, possibly signed. The centered score difference thus has conditional variance

$$`\frac8m\|\Sigma^{1/2}D\Sigma^{1/2}\|_F^2.`

Let $`k` be a best candidate for the true squared Frobenius loss, fixed after conditioning on training. Suppose $`\|\Sigma\|_{\mathrm{op}}\le L` and all pairwise candidate distances are at most $`R` in Frobenius norm. Chebyshev and a union bound over the comparisons with $`k` imply that every centered difference is at most $`LR\sqrt{8K/(m\delta)}` in absolute value with probability at least $`1-\delta`. Since the selected score is no larger than $`C_k`, its true squared Frobenius loss is at most the best true loss plus that amount.

This argument targets an average of squared entry errors. A threshold selected for this purpose need not be best for preserving the smallest eigenvalue or the support. The comparison also requires validation observations independent of the entire candidate list. If the same data are used repeatedly to build new candidates, the conditional variance calculation no longer applies as written.

## Keeping the result positive

Deleting entries can take a matrix outside the positive semidefinite cone. Consider

$$`S=\begin{pmatrix} 1&0.8&0.4\\ 0.8&1&0.8\\ 0.4&0.8&1 \end{pmatrix}.`

Its leading principal minors are $`1`, $`0.36` and $`0.072`, so it is positive definite. Thresholding off-diagonal entries at $`0.5` removes the two corners of size $`0.4`. The resulting determinant is $`1-2(0.8)^2=-0.28`. Positive diagonal and reasonable pairwise correlations have failed to preserve the joint constraint.

If $`\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}\le b` and $`\Sigma\succeq0`, every eigenvalue of $`\widehat\Sigma` is at least $`-b`. Let $`\gamma=\max(0,-\lambda_{\min}(\widehat\Sigma))`. Then $`\widehat\Sigma+\gamma I` is positive semidefinite, retains all off-diagonal zeros and differs from $`\Sigma` by at most $`2b` in operator norm. Adding a further $`\eta I` with $`\eta>0` guarantees invertibility at the cost of another $`\eta`. Alternatively, replace each negative eigenvalue by zero. This correction also costs at most $`b` beyond the original error, by diagonalization. It need not preserve the selected zeros. A strictly positive lower bound on the estimated eigenvalues is useful for inversion, but as Exercise 17.4 shows it does not by itself guarantee that the estimated inverse is accurate.

## Exercises

*Exercise 18.1.* Replace hard deletion by the soft rule $`T(x)=\operatorname{sign}(x)(|x|-2a)_+` off the diagonal. Prove the same operator bound as Theorem 18.2. How does the bias on large entries differ?

*Hint.* Bound the shrinkage and the sampling error separately, then use the sign of each retained entry.

*Solution 18.1.* On deletion the previous argument is unchanged. On retention the sign agrees with that of the population entry $`z`, and $`|S_{jk}|\le|z|+a`. Hence $`0<|T(S_{jk})|\le|z|-a`, giving absolute error at most $`|z|`. The error is also at most $`a+2a=3a` by the triangle inequality. The same minimum bound suffices. For a large positive entry always retained on the event, the soft rule subtracts $`2a` from the observed value. Hard thresholding leaves that observed value unchanged. Even sampling error of size at most $`a` cannot cancel the full shrinkage on this event.

*Exercise 18.2.* Suppose the population satisfies $`|\Sigma_{jk}|\le L(1+|j-k|)^{-\alpha}` for $`j\ne k`, $`\alpha>1`. Use the entrywise minimum in the proof of Theorem 18.2 to derive an operator rate without choosing $`q`.

*Hint.* Split each row at an integer distance $`d`.

*Solution 18.2.* The entries at distance at most $`d` contribute at most $`6ad` in a row. More distant ones contribute at most $`2L\int_d^\infty x^{-\alpha}\,dx=2Ld^{1-\alpha}/(\alpha-1)`. Add $`a` for the diagonal. For $`0<a\le L` take $`d=\lceil(L/a)^{1/\alpha}\rceil`. The resulting error is at most $`a+C_\alpha L^{1/\alpha}a^{1-1/\alpha}`. If $`d` exceeds the dimension, the same bound remains valid since the tail sum is empty.

*Exercise 18.3.* Let $`p` be divisible by $`s+1`. Construct a symmetric error with zero diagonal, exactly $`s` nonzeros in every row, and $`\|E\|_{\mathrm{op}}=s\|E\|_{\max}`. Can it be the difference of two positive definite matrices?

*Hint.* Use disjoint blocks with constant off-diagonal entries.

*Solution 18.3.* For $`s\ge1` put a block $`a(\mathbf1\mathbf1^\top-I)` of size $`s+1` on each diagonal block, with $`a>0`. Each block has eigenvalues $`sa` once and $`-a` with multiplicity $`s`. The row sum bound is attained. For any $`c>a`, both $`cI+E` and $`cI` are positive definite. Their difference is the specified error. No deterministic argument using just the sparsity and entrywise error can eliminate the factor $`s` in general.

*Exercise 18.4.* Suppose true variances equal one. A procedure has selected a symmetric matrix $`T` with diagonal one and smallest eigenvalue $`-\gamma<0`. Produce a positive semidefinite matrix retaining diagonal one and all off-diagonal zeros. Bound its operator error relative to the true correlation $`R` in terms of $`b=\|T-R\|_{\mathrm{op}}` and $`\|R\|_{\mathrm{op}}`.

*Hint.* Rescale after the diagonal shift.

*Solution 18.4.* Take $`U=(T+\gamma I)/(1+\gamma)`. This is positive semidefinite with diagonal one and the same zeros. Since $`\gamma\le b`,

$$`\|U-R\|_{\mathrm{op}} \le\frac{b+\gamma\|I-R\|_{\mathrm{op}}}{1+\gamma}.`

The eigenvalues of $`R` lie in $`[0,\|R\|_{\mathrm{op}}]` and $`\|R\|_{\mathrm{op}}\ge1` by the trace constraint, so $`\|I-R\|_{\mathrm{op}}\le\|R\|_{\mathrm{op}}`. A simple upper bound is $`b(1+\|R\|_{\mathrm{op}})`. The diagonal constraint introduces a global rescaling absent from the diagonal shift alone.

# 19. Conditional structure and sparse precision

## What a missing edge means

A pair of variables can be correlated entirely through a third. For instance let $`Z,E_1,E_2` be independent standard normals and set $`X_1=Z+E_1`, $`X_2=Z+E_2`, $`X_3=Z`. The first two measurements have covariance one. Given the third they are independent. If a graph is meant to display dependencies that remain after conditioning on all other measured variables, selecting large marginal covariances can draw a spurious edge.

Assume throughout the Gaussian interpretation that $`X` has a centered normal distribution with positive definite covariance $`\Sigma`. Its precision matrix is $`\Theta=\Sigma^{-1}`. The joint density is proportional to $`\exp(-x^\top\Theta x/2)`. Fix all coordinates other than $`j` and $`k`. In the conditional log density, the only mixed term involving these two coordinates is $`-\Theta_{jk}x_jx_k`. Thus a zero entry yields a product of univariate densities. Conversely a product of positive densities must satisfy the cross identity

$$`f(a,b)f(c,d)=f(a,d)f(c,b)`

almost everywhere, and here continuity extends it to all arguments. Taking logarithms shows $`-\Theta_{jk}(a-c)(b-d)=0` for all choices, forcing $`\Theta_{jk}=0`.

Consequently the undirected graph joining $`j` and $`k` whenever $`\Theta_{jk}\ne0` represents pairwise conditional dependence given all remaining variables. Conditioning on a different subset can yield a different graph. The interpretation relies on the Gaussian law. For a symmetric standard normal $`Z` the variables $`Z` and $`Z^2-1` have a diagonal positive definite covariance but are deterministically dependent.

*Proposition 19.1.* The regression of coordinate $`j` on the remaining coordinates in the Gaussian model has coefficient vector and innovation variance

$$`b_j=-\Theta_{-j,j}/\Theta_{jj}, \qquad v_j=1/\Theta_{jj}.`

The conditional correlation of $`X_j,X_k` given all remaining variables equals

$$`-\Theta_{jk}/\sqrt{\Theta_{jj}\Theta_{kk}} .`

*Proof.* Complete the square in $`x_j` in the log density. The conditional mean is $`-\sum_{k\ne j}\Theta_{jk}x_k/\Theta_{jj}` and the variance is the reciprocal diagonal. For the pair, the conditional precision is the principal two-by-two submatrix. Invert it and divide the off-diagonal covariance by the geometric mean of the two diagonal covariances. The common determinant cancels, giving the stated sign and normalization.

For the three-variable example the exponent is minus one half times

$$`(x_1-x_3)^2+(x_2-x_3)^2+x_3^2 .`

The precision diagonal is $`(1,1,3)`, the edges to the third variable each have entry $`-1`, and the first pair has entry zero. Removing the third variable from the study gives the covariance with diagonal $`(2,2)` and off-diagonal one. Its inverse has off-diagonal $`-1/3`. An unmeasured common variable changes the graph even with infinitely many observations.

## Sparse inverse fitting by linear constraints

Suppose a symmetric covariance estimate $`S` satisfies $`\|S-\Sigma\|_{\max}\le a`. The event could arise from Proposition 18.1. Assume a known bound $`\|\Theta\|_{\mathrm{row}}\le M` and set $`\lambda=Ma` with $`a,M>0`. Symmetry gives the same bound for every absolute column sum. Although $`S` can be singular, the systems $`S\theta_j\approx e_j` are feasible within this tolerance for the true columns. Indeed

$$`\|(S-\Sigma)\Theta\|_{\max}\le aM .`

One can exploit feasibility without ever taking the inverse of $`S`.

For each $`j`, choose a minimizer

$$`\begin{aligned} \widetilde\theta_j &\in\arg\min_{v\in\mathbb R^p}\|v\|_1\\ &\text{subject to }\|Sv-e_j\|_\infty\le\lambda . \end{aligned}`

This is the columnwise formulation of CLIME \[C-CL\]. The objective has compact sublevel sets and the constraints are closed, so a minimizer exists on the event under discussion. Introducing variables $`u_k\ge|v_k|` gives a linear program with objective $`\sum_k u_k`. Different columns can be fitted separately. Outside the confidence event a program may be infeasible. Reporting this fact or defining a fallback estimator is necessary for an implementation.

Write $`\widetilde\Theta` for the matrix of fitted columns. It need not be symmetric, even when $`S` is symmetric. Form $`T=(\widetilde\Theta+\widetilde\Theta^\top)/2`. This symmetrization differs from choosing the estimate of smaller absolute magnitude in \[C-CL\]. Either rule preserves the entrywise guarantee proved next. The average is convenient because our subsequent threshold rule will provide sparsity.

*Theorem 19.2.* Under the event and parameter bounds above,

$$`\|T-\Theta\|_{\max}\le 2M\lambda=2M^2a .`

*Proof.* Fix $`j` and put $`v=\widetilde\theta_j`. Feasibility of $`\Theta e_j` and optimality imply $`\|v\|_1\le M`. Hence

$$`\begin{aligned} \|\Sigma v-e_j\|_\infty &\le \|Sv-e_j\|_\infty\\ &\quad+\|(\Sigma-S)v\|_\infty\\ &\le\lambda+aM=2\lambda . \end{aligned}`

Multiply by $`\Theta` on the left. For any vector $`z`, $`\|\Theta z\|_\infty\le M\|z\|_\infty` by the absolute row bound. Since $`\Theta\Sigma=I`, the result is $`\|v-\Theta e_j\|_\infty\le2M\lambda`. This holds for every column on the same event. Each symmetrized entry averages two numbers within the same interval about the true entry.

The two factors of $`M` come from separate steps. One controls the residual of the true column under perturbation of $`\Sigma`. The other converts a small residual into a small coefficient error. A bound on the number of neighbors alone controls neither step. A graph consisting of isolated nodes has degree zero even when one marginal variance is arbitrarily close to zero, giving a large inverse diagonal.

If every row has at most $`s` nonzero off-diagonal entries, write $`b=2M^2a` and delete off-diagonal $`T_{jk}` with $`|T_{jk}|\le2b`. The deterministic argument of Theorem 18.2 applies to $`\Theta`. The final estimate has operator error at most $`(1+3s)b` and no false edges, and it has the correct signed graph if every nonzero edge magnitude exceeds $`3b`. If this operator bound is smaller than $`\lambda_{\min}(\Theta)`, the final matrix is positive definite by a quadratic form comparison. Otherwise a diagonal shift can restore positivity without changing the selected graph. The result is a sufficient guarantee for this procedure. It leaves open whether the factor $`M^2` is affordable over a particular graph family.

## Likelihood and the graphical lasso

A different strategy fits one positive definite matrix directly. The negative Gaussian log likelihood, after multiplication by $`2/n` and removal of constants, is $`\operatorname{tr}(S H)-\log\det H` for trial precision $`H\succ0`. For $`\rho>0` define the objective

$$`L(H)=\operatorname{tr}(SH)-\log\det H +\rho\sum_{j\ne k}|H_{jk}|.`

Both orders of each off-diagonal pair are counted. Diagonal entries are unpenalized, and $`S` is assumed positive semidefinite with strictly positive diagonal. These assumptions deserve attention if $`S` has first been thresholded.

*Proposition 19.3.* The objective has a unique minimizer on the positive definite cone. A matrix $`H` is that minimizer precisely when there exists a symmetric $`Z` satisfying

$$`H^{-1}=S+\rho Z,`

where $`Z_{jj}=0`, $`Z_{jk}=\operatorname{sign}(H_{jk})` for nonzero off-diagonal entries and $`|Z_{jk}|\le1` for the remaining off-diagonal entries.

*Proof.* For a symmetric direction $`D`, diagonalize $`H^{-1/2}DH^{-1/2}` with eigenvalues $`d_i`. Then

$$`\log\det(H+tD)=\log\det H+\sum_i\log(1+td_i)`

for sufficiently small $`|t|`. The derivative at zero is $`\operatorname{tr}(H^{-1}D)`. The second derivative of the negative logarithm is $`\sum_i d_i^2>0` when $`D\ne0`. Thus the smooth part is strictly convex. Adding the convex penalty leaves strict convexity and makes the stated subgradient equation necessary and sufficient. With symmetric directions both the smooth off-diagonal differential and the penalty contribution count an unordered pair twice, so no factor of two remains in the equation.

For existence, choose $`0<\eta<1` small enough that $`\eta|S_{jk}|\le\rho` off the diagonal and write

$$`B=(1-\eta)S+\eta\operatorname{diag}(S).`

This matrix has smallest eigenvalue at least $`c=\eta\min_j S_{jj}>0`. The penalty dominates $`\operatorname{tr}((B-S)H)`, so

$$`L(H)\ge\sum_i(c h_i-\log h_i)`

for the positive eigenvalues $`h_i` of $`H`. The scalar function is bounded below and tends to infinity at both endpoints of the positive half-line. Each sublevel set therefore keeps every eigenvalue bounded above and away from zero. A minimizing sequence has a convergent subsequence in the domain, proving attainment.

The equation fixes the fitted covariance diagonal to the sample diagonal. It allows a box of radius $`\rho` around each observed off-diagonal covariance. For an observed covariance with all $`|S_{jk}|\le\rho` off the diagonal, the diagonal precision with entries $`1/S_{jj}` solves the equation by taking $`Z_{jk}=-S_{jk}/\rho`. In higher dimensions an individual small sample covariance does not force a missing edge. Other entries must cooperate to produce an inverse matrix with the required zero.

## Testing the compatibility of nodewise regressions

To make the compatibility issue explicit, write $`b_{jk}` for the coefficient of variable $`k` in the regression of $`j` on all remaining variables. If these numbers come from a positive definite precision, there exist positive $`d_j=\Theta_{jj}` such that $`d_j b_{jk}=d_k b_{kj}` for all distinct pairs. In particular the two directions must have the same sign when nonzero, and either both or neither must vanish. Even these tests are insufficient. Along any cycle of nonzero coefficients, the product of the ratios $`b_{jk}/b_{kj}=d_k/d_j` must equal one by cancellation.

For example choose three nodes with $`b_{12}=b_{23}=b_{31}=0.2` and the three reverse coefficients equal to $`0.1`. Each pair passes the sign test, but the product around the triangle is eight. There is no symmetric precision with these regressions. This obstruction arises before numerical questions about inverting a nearly singular matrix.

Conversely, if the zero and sign tests hold and every cycle product is one, choose a positive starting value of $`d` in each connected component. Propagate the ratios along paths. Two paths from the same initial node give the same result because one path followed by the reverse of the other has product one. This constructs a symmetric candidate with diagonal $`d_j` and off-diagonal entries $`-d_j b_{jk}`. It remains to test positive definiteness. For two nodes and both coefficients equal to two, symmetry forces equal diagonals, but the resulting determinant is negative. Thus compatibility of the local linear equations and existence of a joint Gaussian law are separate conditions.

## Reading sign recovery claims

The likelihood equation suggests why a sparsity assumption alone can be insufficient for support recovery by a penalized estimator. At the population precision the differential of $`H\mapsto H^{-1}` in direction $`D` is $`-\Sigma D\Sigma`, by differentiating $`HH^{-1}=I`. After arranging entries into a column vector, the map $`D\mapsto\Sigma D\Sigma` is represented by $`\Gamma=\Sigma\otimes\Sigma`. Index the diagonal and nonzero precision positions by $`J`, counting ordered pairs. A perturbation supported on $`J` affects the other equations through $`\Gamma_{J^c J}`.

For example, solving the linearized active equations for a specified perturbation $`w_J` gives $`d_J=\Gamma_{JJ}^{-1}w_J`. The induced inactive perturbation is $`\Gamma_{J^c J}\Gamma_{JJ}^{-1}w_J`. Its maximum norm is at most the largest absolute row sum of that product times $`\|w_J\|_\infty`. A row bound strictly below one leaves room for the inactive subgradient inequalities. This is the origin of an incoherence condition in \[C-RW\]. A complete analysis additionally controls sampling deviations, the nonlinear inverse remainder, minimum nonzero magnitudes and norms of the population matrices. The linearization here explains the condition without asserting a graph recovery theorem from the derivative alone.

A graph estimated from separate regressions poses a related issue. Each directed fit supplies a decision about a pair. Taking the intersection of the decisions reduces false inclusions relative to their union. The resulting undirected edge list need not be the graph of a positive definite matrix having all the original fitted coefficients. An additional compatibility requirement is $`\Theta_{jj} b_{j,k}=\Theta_{kk}b_{k,j}` from Proposition 19.1. It can fail badly for separately regularized regressions. A request for a network and a request for a joint probability density therefore lead to distinct checks on the output.

*Figure 19. Marginal association across a missing edge.*

In a Gaussian chain with neighboring correlations $`0.7`, the first and third coordinates have correlation $`0.49` but zero partial correlation given the middle one. The chain and the triangle represent different statistical questions about the same three variables.

## Exercises

*Exercise 19.1.* In a three-variable Gaussian model let

$$`\Sigma=\begin{pmatrix} 1&a&ab\\ a&1&b\\ ab&b&1 \end{pmatrix},\qquad |a|,|b|<1.`

Construct the model from independent standard normals. Identify the missing precision edge and calculate the conditional variance of the middle coordinate given both others.

*Hint.* Treat the middle coordinate as a common predictor with unit variance.

*Solution 19.1.* Let $`X_2=Z`, $`X_1=aZ+\sqrt{1-a^2}E_1` and $`X_3=bZ+\sqrt{1-b^2}E_3` with independent standard normals $`Z,E_1,E_3`. The first and third coordinates are independent given the second. Thus $`\Theta_{13}=0`. Completing the square in $`Z` gives conditional precision $`1+a^2/(1-a^2)+b^2/(1-b^2)`. Its reciprocal simplifies to $`(1-a^2)(1-b^2)/(1-a^2 b^2)`. When $`ab\ne0` the missing edge would be invisible from exact marginal zero tests.

*Exercise 19.2.* For $`p=2` write $`S` with positive diagonal $`d_1,d_2` and off-diagonal $`c`, assuming $`S\succeq0`. Solve the graphical lasso explicitly for $`\rho>0`.

*Hint.* Let $`w` be the off-diagonal entry of the fitted covariance and compare its sign to the corresponding inverse entry.

*Solution 19.2.* The fitted covariance has diagonal $`d_1,d_2`. If $`|c|\le\rho`, take $`w=0`. Otherwise the inverse has off-diagonal sign opposite to $`w`, so the equation is $`w=c-\rho\operatorname{sign}(w)`. Thus $`w=\operatorname{sign}(c)(|c|-\rho)_+`. Since $`|c|\le\sqrt{d_1d_2}`, the new determinant $`d_1d_2-w^2` is positive. Divide the matrix with diagonal $`d_2,d_1` and off-diagonal $`-w` by this determinant to obtain the fitted precision. The reduction to entrywise soft thresholding uses dimension two.

*Exercise 19.3.* Show that an unpenalized diagonal in the graphical lasso can destroy existence when $`S_{jj}=0`. Then explain why penalizing every diagonal entry restores existence for arbitrary positive semidefinite $`S`.

*Hint.* First try a diagonal precision with a single entry tending to infinity.

*Solution 19.3.* Set the remaining diagonal entries to one and the $`j`th to $`t`. The trace term is constant and the off-diagonal penalty is zero. The objective tends to minus infinity as $`-\log t` does. With an additional diagonal penalty of size $`\rho>0`, the objective is instead bounded below by $`\sum_i(\rho h_i-\log h_i)` because the diagonal sum equals the sum of eigenvalues and $`\operatorname{tr}(SH)\ge0`. The compactness proof of Proposition 19.3 applies.

*Exercise 19.4.* Suppose bounds on the true precision are available only through its maximum degree $`s` and $`\lambda_{\min}(\Sigma)\ge c>0`. Give an explicit choice of $`M` for Theorem 19.2 and deduce a sufficient edge magnitude for sign recovery.

*Hint.* Bound each absolute row sum using the Euclidean length of the row on its support.

*Solution 19.4.* Every row contains at most $`s+1` nonzero entries including its diagonal. Its Euclidean norm is at most $`\|\Theta\|_{\mathrm{op}}\le1/c`, so $`M=\sqrt{s+1}/c` is valid. With $`\lambda=Ma` the maximum entry error is bounded by $`b=2(s+1)a/c^2`. Deletion at level $`2b` recovers all signs when each nonzero edge exceeds $`6(s+1)a/c^2` in magnitude. A tighter absolute row sum bound could substantially lower this sufficient signal requirement.

# 20. Which principal directions can be estimated?

A covariance estimate can be accurate even when its leading eigenvector is nearly orthogonal to the population eigenvector. The simplest example exchanges the diagonal entries of $`\operatorname{diag}(1+\eta,1)` for small positive $`\eta`. The operator perturbation is $`\eta`. The leading unit vectors before and after the change have zero inner product. Yet the loss of explained variance when the second vector is used instead of the first is only $`\eta`.

A statement about principal component analysis needs to specify the quantity of interest. Recovering coordinates of individual eigenvectors, recovering a subspace and achieving nearly optimal reconstruction can require very different assumptions. This chapter treats the subspace and reconstruction problems together. A separate calculation at a simple eigenvalue will recover the first-order behavior of one eigenvector.

## Projectors and principal angles

Let $`\Sigma` be a population covariance with ordered eigenvalues $`\lambda_1\ge\cdots\ge\lambda_p` and orthonormal eigenvectors $`u_j`. Fix $`1\le k<p`. Write $`U=[u_1,\ldots,u_k]`, $`P=UU^\top` and let $`\widehat U` span a leading $`k`-dimensional eigenspace of $`S=\Sigma+E`, with orthonormal columns. Write $`\widehat P=\widehat U\widehat U^\top`. Ties can be resolved by any fixed convention. The projector $`P` is uniquely determined by $`\Sigma` if $`\lambda_k>\lambda_{k+1}`, even when there are ties within the leading group.

The singular values of $`U^\top\widehat U` lie in $`[0,1]` and are written $`\cos\theta_j` with $`0\le\theta_j\le\pi/2`. These are the cosines of the principal angles. Multiplying either basis by an orthogonal matrix leaves the singular values invariant. A convenient loss is

$$`\begin{aligned} D^2&=\sum_{j=1}^k\sin^2\theta_j\\ &=k-\operatorname{tr}(P\widehat P)\\ &=\|(I-P)\widehat U\|_F^2\\ &=\tfrac12\|P-\widehat P\|_F^2 . \end{aligned}`

The first equality after the definition uses the squared Frobenius norm of the overlap. The next uses the idempotent complement and the last expands the squared distance of two projectors, each of trace $`k`. In particular $`D\le\sqrt k`. We can replace this by $`\sqrt{\min(k,p-k)}` since taking orthogonal complements leaves the projector distance unchanged.

There is a related loss for aligning two reported bases. Orthogonal changes of basis should not be charged if the identified quantity is just the subspace. Let $`U^\top\widehat U=L\operatorname{diag}(\cos\theta_j)R^\top`. For an orthogonal $`O`,

$$`\|\widehat U O-U\|_F^2 =2k-2\operatorname{tr}(U^\top\widehat U O).`

By cyclicity the trace is a sum of the cosines times diagonal entries of $`R^\top O L`, each at most one. Taking $`O=RL^\top` attains the maximum. Thus the optimal squared alignment loss is $`2\sum_j(1-\cos\theta_j)`, between $`D^2` and $`2D^2`. For a single eigenvector this optimization merely fixes the arbitrary sign.

## Reconstruction risk and curvature

Let $`X` be a fresh centered observation independent of the training data. For any fixed orthogonal projector $`Q` of rank $`k`, define

$$`\mathcal R(Q)=\mathbb E\|(I-Q)X\|_2^2 =\operatorname{tr}\Sigma-\operatorname{tr}(\Sigma Q).`

When evaluating a fitted projector, take the expectation conditionally on its training data. The optimal projector keeps the largest eigenvalues, as the following decomposition proves.

*Lemma 20.1.* Write $`a_j=u_j^\top Q u_j` and $`\Delta=\lambda_k-\lambda_{k+1}`. Then for every real $`b`,

$$`\begin{aligned} \mathcal R(Q)-\mathcal R(P) &=\sum_{j\le k}(\lambda_j-b)(1-a_j)\\ &\quad+\sum_{j>k}(b-\lambda_j)a_j\\ &\ge \Delta(k-\operatorname{tr}(PQ)). \end{aligned}`

*Proof.* The numbers $`a_j` are squared projected lengths and hence belong to $`[0,1]`. Their sum is $`k`, so the total missing mass $`\sum_{j\le k}(1-a_j)` equals the incoming mass $`\sum_{j>k}a_j`. Both equal $`k-\operatorname{tr}(PQ)`. Expanding the traces gives the displayed identity because the terms in $`b` cancel. Choose any $`b` between $`\lambda_{k+1}` and $`\lambda_k`. Lower bound the two sums by $`(\lambda_k-b)` and $`(b-\lambda_{k+1})` times that common mass. This also proves optimality when the gap vanishes.

The same argument with $`S` in place of $`\Sigma` yields $`\operatorname{tr}(S\widehat P)\ge\operatorname{tr}(SP)`. Therefore the excess population loss $`\mathcal L=\mathcal R(\widehat P)-\mathcal R(P)` satisfies the basic inequality

$$`0\le\mathcal L \le\operatorname{tr}(E(\widehat P-P)).`

This is useful because it charges the noise only on directions that change. Bounding the two trace terms separately gives the simple gap-free bound $`\mathcal L\le2k\|E\|_{\mathrm{op}}`. The effect of the gap emerges when we keep the difference together.

*Theorem 20.2.* When $`\Delta>0`,

$$`\begin{aligned} D&\le 2\sqrt k\,\|E\|_{\mathrm{op}}/\Delta,\\ \mathcal L&\le 4k\|E\|_{\mathrm{op}}^2/\Delta. \end{aligned}`

One may replace $`2\sqrt k\,\|E\|_{\mathrm{op}}` in the first bound by $`\sqrt2\|E\|_F`.

*Proof.* The symmetric difference $`\widehat P-P` has rank at most $`2k`. Diagonalize it, bound the absolute quadratic form of $`E` on each eigenvector by $`\|E\|_{\mathrm{op}}` and use Cauchy–Schwarz on its at most $`2k` nonzero eigenvalues. This gives

$$`\begin{aligned} \Delta D^2&\le\mathcal L\\ &\le\sqrt{2k}\,\|E\|_{\mathrm{op}} \|\widehat P-P\|_F\\ &=2\sqrt k\,\|E\|_{\mathrm{op}}D . \end{aligned}`

If $`D>0`, divide and then substitute the resulting bound for $`D` into the upper bound for $`\mathcal L`. If $`D=0` the projectors coincide and both conclusions are immediate. Direct Cauchy–Schwarz on matrix entries in the basic inequality gives $`\mathcal L\le\sqrt2\|E\|_F D`, yielding the final assertion.

This is a leading-subspace perturbation bound using the population gap. Yu, Wang and Samworth \[C-YWS, Theorem 2\] treat a group of consecutive eigenvalues, possibly in the interior of the spectrum. An interior group no longer maximizes the full trace over rank-$`k` projections. Its two external gaps must be considered. Neither result asks for separation of individual eigenvalues inside the group.

Combining Theorems 17.3 and 20.2, write $`w=\sqrt{(r+t)/n}+(r+t)/n` with the effective rank $`r` of Chapter 17. In the Gaussian model, with probability at least $`1-e^{-t}` for $`t\ge1`,

$$`\frac{D^2}{k} \le\min\left(1,\frac{4C^2\lambda_1^2 w^2} {\Delta^2}\right).`

This sufficient condition for average angle consistency can be quite conservative for an individual mode of a large matrix. The operator perturbation takes its worst value in any direction, even one having little interaction with the group of interest.

## A local residual comparison

It is possible to charge just the interaction across the population split in the numerator. Write $`U_0=[u_{k+1},\ldots,u_p]`. Express the estimated leading basis as $`U A+U_0B` where $`A=U^\top\widehat U` and $`B=U_0^\top\widehat U`. Then $`D=\|B\|_F`. Write $`S_{22}=U_0^\top S U_0`, $`E_{21}=U_0^\top E U` and let $`\widehat\Lambda` be the diagonal matrix of the estimated leading eigenvalues in this basis. Project the equation $`S\widehat U=\widehat U\widehat\Lambda` onto the complement to obtain

$$`B\widehat\Lambda-S_{22}B=E_{21}A .`

The smallest estimated leading eigenvalue is at least $`\lambda_k-\|E\|_{\mathrm{op}}`. This follows by testing the variational maximum of minimum quadratic forms on the true leading subspace. The largest eigenvalue of $`S_{22}` is at most $`\lambda_{k+1}+\|E\|_{\mathrm{op}}` by restricting to the true complement. Consequently if $`2\|E\|_{\mathrm{op}}<\Delta`, diagonalization of $`S_{22}` makes each entry on the left a coefficient times a transformed entry of $`B`, with coefficient at least $`\Delta-2\|E\|_{\mathrm{op}}`. Squaring and summing gives

$$`D\le \frac{\|U_0^\top E U\|_F} {\Delta-2\|E\|_{\mathrm{op}}}.`

Here $`\|A\|_{\mathrm{op}}\le1`. If $`E` preserves both subspaces, its cross block vanishes and the angle is exactly zero as long as ordering is protected. A large change within the selected block can completely rotate the individual eigenvectors without changing this loss.

For Gaussian observations the cross-block energy has exact expectation

$$`\mathbb E\|U_0^\top E U\|_F^2 =\frac1n\left(\sum_{j\le k}\lambda_j\right) \left(\sum_{j>k}\lambda_j\right).`

Indeed each cross entry averages products of independent centered Gaussian coordinates. On $`\|E\|_{\mathrm{op}}\le\Delta/4` the squared loss is bounded by $`4\|U_0^\top E U\|_F^2/\Delta^2`. On the complement use $`D^2\le k`. Splitting expectation gives a bound with the displayed smaller energy plus $`k` times a tail probability. Dropping the exceptional event without charging it would be an error because a diagonal perturbation can exchange entire eigenspaces.

## Evaluating a fitted subspace on new observations

For a fitted projector $`Q` from independent training data, use $`m` validation observations to estimate its deployment loss by their average squared residual length. Conditional on training and under the Gaussian model, this is a weighted average of chi-square variables. More precisely let $`A_Q=\Sigma^{1/2}(I-Q)\Sigma^{1/2}`. Its eigenvalues $`\nu_j` are nonnegative. The validation estimate has the law

$$`\widehat{\mathcal R}(Q) \sim \sum_j\nu_j W_j/m,`

for independent $`W_j` with chi-square law on $`m` degrees of freedom. Write a fresh observation as $`\Sigma^{1/2}g`, diagonalize $`A_Q` and sum over validation observations to obtain the formula. The mean is $`\mathcal R(Q)` and the variance is $`2\sum_j\nu_j^2/m`. If the residual energy is spread across many orthogonal directions, this variance can be small compared with the square of the risk.

A subtlety arises in comparing two fitted subspaces on a common validation set. The two risks are correlated. Let $`Q_1,Q_2` be rank-$`k` projectors chosen on the training set. Their loss difference on one validation observation is $`X^\top(Q_2-Q_1)X`, and the same diagonalization with signed eigenvalues gives the variance of the average difference as

$$`\frac2m\|\Sigma^{1/2}(Q_2-Q_1) \Sigma^{1/2}\|_F^2 .`

This is at most $`2\|\Sigma\|_{\mathrm{op}}^2\|Q_2-Q_1\|_F^2/m`. Thus comparison of two nearby subspaces can be considerably more precise than two separate error bars suggest. In the extreme case $`Q_1=Q_2` the paired difference vanishes exactly even though both risk estimates fluctuate. Independent validation samples for the two fits would lose that cancellation.

The same calculation can assess an algorithmic approximation to the empirical optimum. The paired difference evaluates its out-of-sample cost. The training objective difference instead measures how well the numerical optimization was solved. Both are useful, but minimizing the latter does not guarantee uniform improvement of the former.

For a practical scale calculation, suppose $`\|\Sigma\|_{\mathrm{op}}\le2`, $`\|Q_2-Q_1\|_F\le0.1` and $`m=800`. The conditional standard deviation of the paired difference is then at most $`0.01`. A Chebyshev interval with radius $`0.05` misses its target with conditional probability at most $`0.04`. This calculation presumes that the population scale bound is justified independently and that the two projectors were chosen before inspecting the validation observations. Choosing the most favorable pair from a long list after seeing the differences changes the probability question.

## A simple eigenvalue at first order

Let $`k=1`, $`u=u_1`, $`g=\lambda_1-\lambda_2>0` and $`e=\|E\|_{\mathrm{op}}\le g/4`. Choose the sign of the leading sample vector $`\widehat u` so $`\alpha=u^\top\widehat u\ge0`. Set $`w=(I-uu^\top)\widehat u` and

$$`R=\sum_{j>1}\frac{u_ju_j^\top}{\lambda_1-\lambda_j}.`

Then $`\|R\|_{\mathrm{op}}=1/g` and $`R(\lambda_1 I-\Sigma)=I-uu^\top`. Applying $`R` to the eigenvector equation gives

$$`w=RE\widehat u-(\widehat\lambda_1-\lambda_1)Rw.`

By Theorem 20.2, $`\|w\|_2\le2e/g`. The alignment formula gives $`\|\widehat u-u\|_2\le\sqrt2\|w\|_2`, and the variational principle bounds the eigenvalue difference by $`e`. Subtracting $`REu` therefore yields

$$`\|w-REu\|_2\le 2(1+\sqrt2)e^2/g^2.`

Finally $`1-\alpha=\|w\|_2^2/(1+\alpha)\le4e^2/g^2`. Thus $`\widehat u-u=REu` up to a remainder of norm at most $`9e^2/g^2`.

The leading term for Gaussian data has mean squared length

$$`\frac1n\sum_{j>1} \frac{\lambda_1\lambda_j}{(\lambda_1-\lambda_j)^2}.`

This displays separate gaps to each direction. In fixed dimension with fixed positive gap, $`\sqrt n` times the remainder tends to zero in probability by the covariance bound. A scalar central limit theorem for each contrast of the leading term then gives the corresponding linearized limit. If dimension grows, a sufficient condition to ignore the remainder at this scale is $`\sqrt n(e/g)^2\to0` in probability. Consistency of the direction by itself does not imply that stronger condition.

## Exercises

*Exercise 20.1.* Let $`\Sigma` have just two eigenvalues $`\lambda>\mu` of multiplicities $`k,p-k`. Show exactly how the excess reconstruction loss determines the subspace loss. What changes when $`\lambda=\mu`?

*Hint.* Use the equality in Lemma 20.1.

*Solution 20.1.* All terms in the first sum have common coefficient $`\lambda-b` and all in the second have common coefficient $`b-\mu`. Both masses equal $`D^2`, so $`\mathcal L=(\lambda-\mu)D^2` exactly. When the values coincide every rank-$`k` projector achieves the same risk. No choice of leading subspace is identifiable from the covariance alone and the loss no longer bounds a distance to a particular choice.

*Exercise 20.2.* Take $`\Sigma=\operatorname{diag}(\lambda,\mu)` for $`\lambda>\mu` and $`E` with zero diagonal and both off-diagonal entries $`t`. Compute the angle of the perturbed leading line exactly. Compare its small-$`t` behavior with the linearization.

*Hint.* Maximize the quadratic form on $`(\cos\theta,\sin\theta)` for $`|\theta|<\pi/4`.

*Solution 20.2.* The variable part is $`(\lambda-\mu)\cos(2\theta)/2+t\sin(2\theta)`. Its maximum occurs at $`2\theta=\arctan(2t/(\lambda-\mu))`. Thus $`\theta=t/(\lambda-\mu)+O(t^3)` at fixed gap, and the second coordinate of the leading vector has the same first derivative as $`REu=t e_2/(\lambda-\mu)`. The angle approaches a right angle divided by two in magnitude as the gap tends to zero at fixed nonzero $`t`. If one requires a covariance interpretation for the perturbed matrix, also impose $`t^2\le\lambda\mu`.

*Exercise 20.3.* Suppose the available algorithm returns a projector $`Q` whose empirical captured variance is within $`\eta\ge0` of the empirical maximum. Bound $`D_Q=\|(I-P)Q\|_F` when $`\Delta>0`.

*Hint.* Retain the optimization error in the basic inequality.

*Solution 20.3.* Assuming $`Q` is orthogonal of rank $`k`, Lemma 20.1 and the approximate empirical inequality give $`\Delta D_Q^2\le2\sqrt k\|E\|_{\mathrm{op}}D_Q+\eta`. With $`a=\sqrt k\|E\|_{\mathrm{op}}` the positive root gives $`D_Q\le(a+\sqrt{a^2+\Delta\eta})/\Delta\le2a/\Delta+\sqrt{\eta/\Delta}`. Numerical improvements below the statistical scale may have little effect on this guarantee.

*Exercise 20.4.* In fixed dimension with Gaussian data, compute the variance of the limiting law of $`\sqrt n\,v^\top(\widehat u-u)` for a fixed vector $`v` under the sign convention of the chapter.

*Hint.* Expand the linearization in the population eigenbasis and consider one observation at a time.

*Solution 20.4.* The leading term is a normalized sum of independent copies of $`(u^\top X)\sum_{j>1}(v^\top u_j)(u_j^\top X)/(\lambda_1-\lambda_j)`. The first factor is independent of the second. Both are centered Gaussian, and the variance of their product is

$$`\lambda_1\sum_{j>1} \frac{\lambda_j(v^\top u_j)^2}{(\lambda_1-\lambda_j)^2}.`

The classical central limit theorem and the remainder estimate yield a normal limit of this variance, with the point mass at zero in the degenerate case. For $`v=u` the variance vanishes, consistent with the leading change being tangential to the unit sphere.

# 21. A spike in many dimensions

## When a fixed gap is insufficient

Take $`n` independent observations from a centered Gaussian distribution with covariance

$$`\Sigma_v=I_p+\theta vv^\top,\quad \|v\|_2=1,\quad\theta>0.`

This is the rank-one spiked covariance model. A useful representation is $`X_i=\sqrt\theta\,g_i v+Z_i`, with independent scalar standard normals $`g_i` and independent standard normal noise vectors $`Z_i`, the two families independent. The latent scalar produces a shared mode of variation. Its population eigenvalue is $`1+\theta`, the remaining values are one and the eigengap is $`\theta`.

Suppose $`\theta` is fixed while $`p/n` tends to a positive constant. The effective rank $`(p+\theta)/(1+\theta)` is of order $`n`. The perturbation bounds of Chapters 17 and 20 no longer imply consistency for ordinary principal component analysis. A failed bound would leave several outcomes possible. Sample PCA might still be consistent, it might preserve some information about $`v`, or the estimated direction might be nearly orthogonal to $`v`. The actual answer changes at a positive signal strength.

*Theorem 21.1 (imported spiked covariance limits).* Assume $`p/n\to\gamma\in(0,1)` and $`\theta>0` is fixed. Let $`\widehat\lambda` and $`\widehat v` be a leading eigenvalue and corresponding unit eigenvector of the sample covariance. In the Gaussian model with deterministic population direction, the following limits hold almost surely \[C-Paul, Theorems 1, 2 and 4\]. When $`\theta\le\sqrt\gamma`,

$$`\begin{aligned} \widehat\lambda&\longrightarrow(1+\sqrt\gamma)^2,\\ |\widehat v^\top v|^2&\longrightarrow0 . \end{aligned}`

When $`\theta>\sqrt\gamma`,

$$`\begin{aligned} \widehat\lambda&\longrightarrow (1+\theta)(1+\gamma/\theta),\\ |\widehat v^\top v|^2&\longrightarrow \frac{1-\gamma/\theta^2}{1+\gamma/\theta}. \end{aligned}`

An orthogonal change of coordinates carries the deterministic direction to the first coordinate of the diagonal model in \[C-Paul\]. The Gaussian sample then has exactly the law required there. Centering at the sample mean with divisor $`n-1` has the same limits in probability by the degrees-of-freedom calculation of Chapter 17. We have stated the aspect-ratio range in that source. The asymptotic assertion does not give a confidence interval for a finite sample close to the transition.

The critical value compares spike strength with sampling noise. Below it the largest sample eigenvalue sits at the upper edge of the identity-noise spectrum. Above it an isolated sample eigenvalue appears, although for every finite $`\theta` the limiting overlap is strictly below one. Separating an eigenvalue and estimating its eigenvector consistently are distinct statistical tasks.

## A calculation just above the transition

Write $`L(\theta)=(1+\theta)(1+\gamma/\theta)`. A cancellation gives

$$`L(\theta)-(1+\sqrt\gamma)^2 =\frac{(\theta-\sqrt\gamma)^2}{\theta}.`

The separation is quadratic in the distance from criticality. The limiting squared overlap is

$$`\frac{(\theta-\sqrt\gamma)(\theta+\sqrt\gamma)} {\theta(\theta+\gamma)},`

which increases linearly to first order just above the transition. These facts help explain why an attempt to estimate a spike by inverting a sample eigenvalue becomes sensitive near the edge.

In the supercritical branch a limiting observed value $`y` determines the spike as

$$`\theta=\frac{z+\sqrt{z^2-4\gamma}}{2}, \qquad z=y-1-\gamma.`

The other root is $`\gamma/\theta`, below $`\sqrt\gamma`, where the assumed relationship between sample eigenvalue and population spike no longer holds. The derivative $`L'(\theta)=1-\gamma/\theta^2` vanishes at criticality. Below the threshold all positive spikes of the model have the same leading limit. Inverting that limit cannot identify the signal strength.

*Example 21.2.* Let $`\gamma=1/4`. At $`\theta=1` the population leading variance is two, the limiting sample leading variance is $`5/2` and the squared overlap tends to $`3/5`. A fresh observation projected on the learned direction has conditional variance $`1+\theta|\widehat v^\top v|^2`, tending to $`8/5`. Thus the value $`5/2` seen during fitting overstates even the population optimum and overstates the deployed variance by $`9/10`. At $`\theta=1/4` the training variance still tends to $`9/4`, while the deployed variance tends to one. Reusing the training covariance to evaluate the selected direction can severely exaggerate its value.

## Restricting the scientific model

Assume now that $`v` has at most $`s` nonzero coordinates in a known measurement basis. The support is unknown. A natural estimator maximizes the sample quadratic form over

$$`\mathcal V_s=\{u\in\mathbb R^p: \|u\|_2=1,\ \|u\|_0\le s\},`

where $`\|u\|_0` counts nonzero coordinates. An exact maximizer $`\widetilde v` exists by compactness. One implementation enumerates all size-$`s` supports and computes the largest eigenvalue on each principal submatrix. The best of these gives the result, since every smaller support is contained in one of them. This exact implementation can require $`\binom ps` eigensolves. In the statistical argument that large search contributes its logarithm.

For $`1\le d\le p` define

$$`R_d(E)=\max_{|J|=d}\|E_{JJ}\|_{\mathrm{op}}.`

This maximum controls every smaller support by extending a vector with zeros. A union bound over the elementary net argument of Chapter 17 gives, with probability at least $`1-\delta`,

$$`\begin{aligned} R_d(E)&\le2(1+\theta)h_n(t_d),\\ t_d&=d\log9+d\log(ep/d)+\log(2/\delta). \end{aligned}`

Indeed each of the $`\binom pd\le(ep/d)^d` principal submatrices has population operator norm at most $`1+\theta`. This calculation holds for any $`p,n`, including $`p>n`.

*Proposition 21.3.* Put $`d=\min(2s,p)` and $`D^2=1-(v^\top\widetilde v)^2`. For every sample,

$$`D\le\min(1,2R_d(E)/\theta).`

*Proof.* The estimated and population directions together have support of size at most $`d`. On this union, the exact population excess reconstruction loss is $`\theta D^2` by Exercise 20.1. Empirical optimality compares $`\widetilde v` to the feasible $`v`. Thus the excess is no larger than the inner product of the restricted error with $`\widetilde v\widetilde v^\top-vv^\top`. This difference has rank at most two and Frobenius norm $`\sqrt2D`, so the inner product is at most $`2R_d(E)D` by the argument of Theorem 20.2. Divide when $`D>0`.

Consequently for bounded positive spikes bounded away from zero, consistency in probability follows if $`s\log(ep/s)=o(n)`. For each fixed confidence the extra $`\log(2/\delta)` is constant. More generally, for $`0<\theta\le1` the sufficient condition $`s\log(ep/s)=o(n\theta^2)` follows by substitution. A direction invisible to ordinary PCA can be estimable under a structural assumption, even without knowing its support. The noise bound had to hold on unions of supports. A calculation on the true support alone would protect an oracle that knows the answer to the combinatorial part of the problem.

## What information separates nearby spikes?

For two unit directions $`u,v` at the same spike strength, let $`P_u^{(n)}` and $`P_v^{(n)}` denote their full data laws. The exact relative entropy is

$$`\begin{aligned} \operatorname{KL}(P_u^{(n)},P_v^{(n)}) &=\frac{n\theta^2}{2(1+\theta)} (1-(u^\top v)^2). \end{aligned}`

To prove this, the determinants of the two covariances are both $`1+\theta`, so the normalizing terms cancel in the logarithmic density ratio. For one observation the expected difference of quadratic forms under $`u` is $`\operatorname{tr}(\Sigma_v^{-1}\Sigma_u)-p`, before the factor $`1/2`. Substitute $`\Sigma_v^{-1}=I-\theta vv^\top/(1+\theta)`, expand and use $`\operatorname{tr}(vv^\top uu^\top)=(u^\top v)^2`. Multiply by $`n` for independent observations.

This identity gives an information scale $`n\theta^2/(1+\theta)` per unit squared angle. For small spikes it is quadratic in the spike, while for large spikes it becomes approximately linear. The direct support bound used the full variance $`1+\theta` in all directions and therefore loses this strong-signal improvement. A statistical limit established in a bounded-signal regime deserves a separate proof before being extended to arbitrarily large signals.

Here is one precise comparison. Specialize \[C-CMW, Theorem 1\] to rank one with unit noise, exact sparsity at most $`s`, and spike in a fixed constant multiple range $`[\theta,C_0\theta]` with $`C_0>1`. In the regime $`s\ge2`, $`0<\theta\le1`, $`\theta\gtrsim\sqrt{\log n/n}` and $`n\gtrsim s\log(ep/s)`, the minimax expected squared Frobenius distance of rank-one projectors has order

$$`\frac{1+\theta}{n\theta^2}\,s\log(ep/s)`

when this expression is below a sufficiently small constant. Here the comparison symbols allow fixed numerical constants as in that theorem. Its additional support condition is automatic up to constants since $`s-1\ge s/2`. Projector distance squared is twice our $`D^2`. The order describes worst-case risk over the model. It does not supply a guarantee for every algorithm called sparse PCA, nor an exact support recovery threshold.

## Why a diagonal screen can fail

Consider a direction with exactly $`s` equal-magnitude nonzeros. Its active coordinate variances are $`1+\theta/s` and the others are one. Proposition 18.1 gives a sufficient condition for selecting the correct support by keeping the $`s` largest observed variances. It suffices that

$$`2(1+\theta/s)h_n(\log(2p^2/\delta)) <\theta/s .`

For bounded spikes and polynomially small failure probability this condition calls for $`n` on the order of $`s^2\log p/\theta^2` with a sufficiently large constant. If support selection succeeds, a leading eigenvector on that support can exploit the full spike. But selection was based on a much smaller diagonal shift. Unequal signals make the smallest active shift still harder to certify. This calculation is only sufficient for the diagonal procedure. It cannot prove a limitation on all efficient methods.

## A conditional computational boundary

The distinction between searching many supports and using a small number of marginal summaries has motivated conditional lower bounds. We describe one precise scope of the literature so the logical status of such a statement is clear. In \[C-GMZ, §5.1\] the authors study the Gaussian single-spike model with at most $`s` nonzero loadings and unknown spike in $`[\lambda,3\lambda]`. Their Hypothesis A concerns testing a random graph with independent edge probability one half against the same model with a uniformly located planted clique. It asserts a lower bound of $`2/3` on the limiting inferior sum of testing errors for randomized polynomial-time tests when the clique size grows with logarithmic exponent strictly below one half in the graph size.

Under that hypothesis their Theorem 5.3 excludes uniform consistency in specified sequences of the Gaussian model. In particular take $`p=2n`, $`s=\lfloor n^{2/5}\rfloor` and their prescribed

$$`\lambda=\frac{s^2}{2430n(\log(12n))^2}.`

The dimensional conditions hold eventually. In fact $`n(\log n)^5/s^4\to0`, and for their exponent parameter $`1/4`,

$$`\frac{s^{2-1/4}\log p}{n\lambda^2} \longrightarrow\infty .`

The conditional conclusion is that for randomized polynomial-time estimators in the paper's computational model, the worst-case probability of squared projector error greater than $`1/3` is bounded away from zero asymptotically. The paper treats finite precision separately. An unrestricted exact real-arithmetic oracle would require its own computational model.

For the same sequence, $`n\lambda^2` has order $`n^{3/5}/(\log n)^4`, so $`s\log(ep/s)/(n\lambda^2)\to0`. Proposition 21.3 certifies the exhaustive estimator in this regime. These statements are compatible because the estimator searches a growing family of supports. The conditional result concerns a specified average-case hypothesis and a particular sequence of statistical classes. It is neither an unconditional impossibility theorem nor a proof that diagonal screening achieves the exact efficient boundary. The distinction between testing for any spike and estimating its direction also matters. One may test successfully without producing a vector having substantial overlap.

*Figure 21. Alignment across the spike transition.*

For limiting aspect ratio $`1/4`, the limiting squared alignment stays zero up to a spike of size $`1/2`. Above the transition it equals $`(1-1/(4\theta^2))/(1+1/(4\theta))`. The population direction remains only partially recovered at any fixed supercritical spike.

## Exercises

*Exercise 21.1.* For $`\gamma=1/4` and a limiting leading sample eigenvalue $`y=3`, compute the spike strength on the separated branch and the limiting squared overlap. Why is the second algebraic root inadmissible?

*Hint.* Use $`z=7/4` and the product of the two roots.

*Solution 21.1.* The spike is $`(7+\sqrt{33})/8`, approximately $`1.593`. The other root is $`(7-\sqrt{33})/8`, less than $`1/2`. A subcritical spike gives limiting leading value $`9/4`, so it cannot explain $`y=3`. Substituting the larger root into $`(1-1/(4\theta^2))/(1+1/(4\theta))` gives an overlap squared of approximately $`0.779`.

*Exercise 21.2.* Let $`s=1`. If the spike strength is known, compute the maximum likelihood estimator of the population line. Give a sufficient condition for exact recovery using the scalar variance event rather than all pairs.

*Hint.* Compare Gaussian log densities for the coordinate axes.

*Solution 21.2.* The determinant is common. For candidate $`e_j` the part of the log likelihood depending on $`j` is $`n\theta S_{jj}/(2(1+\theta))`. Select the largest sample variance. With probability at least $`1-\delta`, each sample variance differs from its expectation by at most its expectation times $`h=h_n(\log(2p/\delta))`. A sufficient strict separation is $`(1+\theta)(1-h)>1+h`, or $`h<\theta/(2+\theta)`. Exact recovery of the line is possible because the parameter set has only $`p` distinct lines.

*Exercise 21.3.* Fix a support of size $`s` and suppose it is revealed before fitting. Compare the angle bound with Proposition 21.3. Explain why estimating the support exactly is stronger than obtaining a small angle.

*Hint.* Use only one net and construct two supports differing by a small loading.

*Solution 21.3.* On the given support take $`t=s\log9+\log(2/\delta)` in the net estimate and apply Theorem 20.2 with $`k=1`. The support-search term is absent. For $`s=2` take unit vectors $`(\sqrt{1-b^2},b,0)` and $`(\sqrt{1-b^2},0,b)` for $`0<b<1`. Their supports differ for every $`b` but their squared sine distance is $`1-(1-b^2)^2\to0`. Without a lower bound on the active magnitudes, near-perfect angular accuracy need not reveal the last active coordinate.

*Exercise 21.4.* Suppose one estimates a fixed one-dimensional spike direction on training data, then uses $`m` fresh Gaussian observations to estimate its deployment variance. Compute the conditional mean and variance of this validation estimate. Does it estimate $`1+\theta` without bias?

*Hint.* Condition on the fitted unit vector.

*Solution 21.4.* Conditional on a fit $`w`, each projected observation is Gaussian with mean zero and variance $`v_w=1+\theta(v^\top w)^2`. The average of the $`m` squared projections has conditional mean $`v_w` and variance $`2v_w^2/m`. It estimates the deployed variance without conditional bias. Its unconditional difference in expectation from $`1+\theta` is $`-\theta\,\mathbb E[1-(v^\top w)^2]`, zero only for exact recovery of the line almost surely. More validation data improve measurement of the deployed variance but cannot repair angular error.

# 22. Denoising a low-rank matrix

## Observing the whole array

Suppose a matrix of intensities is observed with independent noise in each cell. Several unknown spatial patterns may contribute, with coefficients varying across observations. Unlike a covariance problem, we want the underlying array of means itself. No positivity or symmetry is assumed. A low-rank model says that a small collection of patterns explains all columns, and fitting the same patterns across columns might reduce noise even when no cell is measured twice.

Write

$$`Y=M+W,\qquad M,W\in\mathbb R^{p\times n}.`

In this chapter each of the $`n` observations is a full column. The signal $`M` is fixed. Write $`\sigma_j(A)` for ordered singular values, $`\|A\|_*=\sum_j\sigma_j(A)` for the nuclear norm, and $`\langle A,B\rangle=\operatorname{tr}(A^\top B)`. We will separate deterministic perturbation arguments from assumptions on the random matrix $`W`. The basic error criterion is squared Frobenius loss, sometimes divided by $`pn` for error per cell.

For any $`A,B`,

$$`|\langle A,B\rangle|\le\|A\|_{\mathrm{op}}\|B\|_* .`

Indeed express $`B` as a sum of unit singular outer products weighted by its singular values. The pairing of $`A` with one such product is bounded by its operator norm. Equality in the dual representation of $`\|B\|_*` is attained by the matrix obtained from the compact singular value decomposition of $`B` by replacing all its positive singular values by one. Also $`\|B\|_*\le\sqrt{\operatorname{rank}(B)}\|B\|_F` by Cauchy–Schwarz. These inequalities allow a stochastic term to be bounded by the size of a structured error, without assuming the error is independent of the noise.

## A finite-sample benchmark

Let $`[Y]_k` retain the $`k` largest singular values with their vectors. To see why this minimizes Frobenius error, fix any column space of dimension $`k` with orthogonal projector $`P`. The closest matrix in that space is $`PY`, by orthogonality of the residual. Maximizing the captured squared norm $`\operatorname{tr}(PYY^\top)` chooses a leading eigenspace of $`YY^\top` by Lemma 20.1. This proves the claim, including ties. A smaller column space can be enlarged to dimension $`k` without raising the residual.

*Proposition 22.1.* Let $`1\le k\le\min(p,n)`. If $`\operatorname{rank}(M)\le k`, then

$$`\|[Y]_k-M\|_F^2\le 8k\|W\|_{\mathrm{op}}^2.`

*Proof.* Let $`D=[Y]_k-M`. The best approximation inequality gives $`\|W-D\|_F^2\le\|W\|_F^2`, hence $`\|D\|_F^2\le2\langle W,D\rangle`. Use the dual norm inequality and $`\operatorname{rank}(D)\le2k` to bound the right side by $`2\sqrt{2k}\|W\|_{\mathrm{op}}\|D\|_F`. Divide if the loss is positive and square.

For independent $`N(0,\sigma^2)` entries of $`W`, a direct bound follows from nets. Choose radius-$`1/4` nets on the two unit spheres of cardinalities at most $`9^p` and $`9^n`. Approximating a maximizing pair $`u,v` in $`u^\top Wv` by their net neighbors costs at most $`\|W\|_{\mathrm{op}}/2` by changing one argument at a time. For each net pair the scalar is centered Gaussian with variance $`\sigma^2`, because the squared coefficients sum to one. The scalar tail bound and a union bound give

$$`\begin{aligned} \|W\|_{\mathrm{op}}&\le 2\sigma\sqrt{2t},\\ t&=(p+n)\log9+\log(2/\delta) \end{aligned}`

with probability at least $`1-\delta`. Thus the total squared loss is at most $`64k\sigma^2t`. The unprocessed data have expected squared error $`pn\sigma^2`. At small rank the denoising bound scales with the number of row and column coordinates in the factors, instead of their product.

The order can be understood from a simpler submodel. Restrict $`M` to have nonzero entries only in its first $`k` rows, with no bound on their magnitudes. Every such matrix has rank at most $`k`. Give each of the $`kn` unknown entries an independent $`N(0,\tau^2)` prior. Completing the square gives posterior variance $`\sigma^2\tau^2/(\sigma^2+\tau^2)` for each, and the remaining observed rows give no information about them. The posterior mean minimizes conditional squared loss. The maximum expected loss of any estimator is at least its average under this prior, hence at least the sum of the posterior variances. Letting $`\tau\to\infty` gives a lower bound $`kn\sigma^2`. Restricting instead to the first $`k` columns gives $`kp\sigma^2`. Together these force expected worst-case risk at least $`k\max(p,n)\sigma^2`. Integrating the preceding noise tail yields an upper bound of the same order when $`k` is supplied.

## Fitting the rank through a penalty

If $`k` is unavailable, one can trade residual energy against complexity. For a singular value decomposition $`Y=U\operatorname{diag}(y_j)V^\top` consider

$$`\widehat M_\lambda =U\operatorname{diag}((y_j-\lambda)_+)V^\top`

with $`\lambda>0`. This is soft singular value thresholding. It solves the convex problem

$$`\min_A\ \tfrac12\|Y-A\|_F^2+\lambda\|A\|_*.`

*Proof.* Put $`H=(Y-\widehat M_\lambda)/\lambda`. Its singular coefficients in the data basis are $`\min(1,y_j/\lambda)`. Thus $`\|H\|_{\mathrm{op}}\le1` and $`\langle H,\widehat M_\lambda\rangle=\|\widehat M_\lambda\|_*`. For every $`A` the dual norm inequality gives

$$`\|A\|_*-\|\widehat M_\lambda\|_* \ge\langle H,A-\widehat M_\lambda\rangle .`

On expanding the quadratic term about $`\widehat M_\lambda`, its linear term cancels the right side multiplied by $`\lambda`. The objective difference is at least $`\|A-\widehat M_\lambda\|_F^2/2`, proving uniqueness.

There is an elementary performance guarantee even for a signal with no exact rank. Let $`\lambda\ge\|W\|_{\mathrm{op}}`. Since $`\|Y-\widehat M_\lambda\|_{\mathrm{op}}\le\lambda`, the operator error is at most $`2\lambda`. If the signal has rank $`k`, at most $`k` observed singular values can exceed $`\lambda`. Indeed on the kernel of $`M` the data act as $`W`, and the singular-value variational principle applies. The error then has rank at most $`2k`, giving the same squared bound $`8k\lambda^2` for soft thresholding.

*Proposition 22.2.* For general $`M`, if $`\lambda\ge2\|W\|_{\mathrm{op}}`,

$$`\|\widehat M_\lambda-M\|_F^2 \le64\sum_j\min(\sigma_j(M)^2,\lambda^2).`

*Proof.* Set $`k` equal to the number of signal singular values strictly greater than $`\lambda/2`. On the orthogonal complement of their right singular subspace the signal norm is at most $`\lambda/2`. Thus the data have at most $`k` singular values above $`\lambda` and the fitted rank is at most $`k`. Let $`M_k=[M]_k`. The rank of $`\widehat M_\lambda-M_k` is at most $`2k`, and its operator norm is at most

$$`\lambda+\|W\|_{\mathrm{op}} +\|M-M_k\|_{\mathrm{op}}\le2\lambda.`

By the squared triangle bound the loss is at most $`16k\lambda^2+2\sum_{j>k}\sigma_j(M)^2`. For $`j\le k` each term of the proposed sum is at least $`\lambda^2/4`, and for $`j>k` it is the squared signal value. The factor $`16` is thus multiplied by at most four, proving the claim. The case $`k=0` uses the zero matrix as $`M_k`.

The comparison pays the smaller of a squared signal size and a noise threshold squared for each component. The observed spectrum chooses the components. The proof makes no assumption that estimated singular vectors are close to the true ones. Several nearly tied singular values may have an unstable basis but still contribute a small total reconstruction error.

## Which coefficient belongs on an empirical direction?

Suppose for a moment that $`M=xuv^\top` has rank one with $`x>0` and unit vectors $`u,v`. Let $`\widehat u,\widehat v` be the leading unit singular vectors of $`Y` with a coupled choice of signs. For an estimate $`t\widehat u\widehat v^\top`, direct expansion gives

$$`\begin{aligned} \mathcal L(t)&=x^2+t^2-2tx c_Lc_R,\\ c_L&=u^\top\widehat u,\qquad c_R=v^\top\widehat v. \end{aligned}`

The optimal real coefficient for this observed pair would be $`t_*=x c_Lc_R`. Its error is $`x^2(1-c_L^2c_R^2)`, and using a different coefficient costs precisely $`(t-t_*)^2` more. The singular value $`x` of the signal itself is generally too large for the fitted direction. Correcting an upward bias in the observed singular value is only part of the task. One must also account for imperfect alignment on both sides.

The same calculation for several observed singular pairs separates over the coefficients, since the fitted outer products are orthonormal in Frobenius inner product. The optimal coefficient along pair $`j` is $`\widehat u_j^\top M\widehat v_j`, depending on an unknown signal. High-dimensional asymptotics offer a way to estimate that coefficient when the rank stays fixed and the noise is isotropic.

For a fixed singular direction there is a simple way to estimate its optimal coefficient if an independent noisy replicate $`Y'=M+W'` is available. Condition on the original fit and suppose $`W'` has independent centered entries of common variance $`\sigma^2`. The scalar $`\widehat u^\top Y'\widehat v` has conditional mean $`t_*` and variance $`\sigma^2`, because the squared product coefficients sum to one. Substituting this estimate for the oracle coefficient adds exactly $`\sigma^2` to the conditional expected reconstruction loss. For $`k` orthonormal fitted outer products, fitting all coefficients by the replicate adds $`k\sigma^2` to the corresponding oracle loss. This calculation needs no Gaussian assumption.

A replicate can therefore remove the optimism produced by reusing the original data, while introducing a new source of estimation noise. If the original data were used instead, the projected scalar would equal the observed leading singular value by construction. Conditional centering of the errors in that random direction would generally fail. This comparison motivates the search for a rule requiring just one observed matrix.

## A rectangular noise transition

Now change to normalized units. Let $`p\le n`, $`p/n\to\beta\in(0,1]` and $`W_{ij}` be independent $`N(0,1/n)`. Keep $`M=xuv^\top` with fixed $`x>0` and deterministic unit vectors possibly changing with dimension. The following limits are imported from the singular vector and value results collected in \[C-GD, §3\]. For $`x>\beta^{1/4}` the leading data singular value tends almost surely to

$$`y(x)=\frac{\sqrt{(x^2+1)(x^2+\beta)}}{x}.`

With compatible singular vector signs the limiting cosines are nonnegative and their squares are

$$`c_L^2\longrightarrow\frac{x^4-\beta}{x^4+\beta x^2}, \qquad c_R^2\longrightarrow\frac{x^4-\beta}{x^4+x^2}.`

For $`x\le\beta^{1/4}` the leading singular value tends to $`1+\sqrt\beta` and the limiting overlaps vanish. The limit is at the upper noise edge. The transition parameter here is a singular value of a mean matrix. It is expressed differently from the spike parameter of Chapter 21, which was an excess eigenvalue of a covariance.

Combining the supercritical formulas,

$$`\begin{aligned} y^2-1-\beta&=x^2+\beta/x^2,\\ x c_Lc_R&\longrightarrow \frac{x^2-\beta/x^2}{y(x)} . \end{aligned}`

Eliminating $`x` gives the Frobenius shrinkage function of \[C-GD, §4\],

$$`\eta_\beta(y)= \frac{\sqrt{(y^2-1-\beta)^2-4\beta}}{y}`

for $`y>1+\sqrt\beta`, with value zero below and at the edge. It is continuous there. Applied to the leading data singular pair, its coefficient approaches the oracle coefficient almost surely. This proves the comparison for that fitted pair. An assertion for an estimator applying a rule to the *entire* empirical spectrum requires additional control of noise singular values near the edge. Pointwise convergence of one coefficient cannot justify summing a growing number of squared errors.

For raw independent noise of standard deviation $`\sigma`, divide $`Y` by $`\sigma\sqrt n`, apply the normalized rule and restore that scale. This assumes $`\sigma` known or consistently calibrated for the limiting calculation. Unequal entry variances or correlated noise can change both the spectral edge and the singular vector overlaps. Estimating a common variance from an arbitrary residual cannot justify the white noise model.

*Example 22.3.* Let $`\beta=1` and $`x=2`. The leading observed singular value tends to $`5/2`. Both limiting squared cosines are $`3/4`, so the oracle coefficient tends to $`3/2`. The limiting oracle squared loss is $`4-9/4=7/4`. Using the population value two costs an additional $`1/4`, and retaining the observed singular value costs one additional unit. Setting the estimate equal to zero costs four in total. Thus all three nonzero estimates identify exactly the same pair of directions but entail visibly different losses.

## Exercises

*Exercise 22.1.* Show that minimizing $`\|Y-A\|_F^2+\lambda^2\operatorname{rank}(A)` is solved by retaining exactly the observed singular values above $`\lambda`. Describe the ambiguity at equality.

*Hint.* Minimize at every possible rank first.

*Solution 22.1.* At rank at most $`j` the best approximation has squared residual $`\sum_{i>j}y_i^2`. For positive singular values the change in penalized cost of increasing the retained rank from $`j-1` to $`j` is $`\lambda^2-y_j^2`. Since these changes are nondecreasing, include all strictly negative ones and no strictly positive ones. Zero increments at the threshold allow any number of tied directions to be retained, with arbitrary compatible orthogonal choices within that singular subspace.

*Exercise 22.2.* Under the square asymptotic model $`\beta=1` find the signal strength above which retaining the observed leading singular value is preferable to the zero matrix for a rank-one estimate. Express the resulting decision threshold in observed units.

*Hint.* For $`x>1`, compare the limiting data coefficient $`x+1/x` with twice the limiting oracle coefficient $`x-1/x`.

*Solution 22.2.* For a positive coefficient $`y` the gain over zero is $`y(2t_*-y)`. In the separated regime this is positive precisely when $`x+1/x<2x-2/x`, or $`x>\sqrt3`. At the boundary $`y=\sqrt3+1/\sqrt3=4/\sqrt3`. For $`x\le1` the limiting oracle is zero. Thus the best decision between keeping the *full* observed value and deleting it waits beyond the noise edge at two. Continuous shrinkage faces a different choice.

*Exercise 22.3.* Derive an upper bound for the expected loss in Proposition 22.1 under Gaussian noise with variance $`\sigma^2`, including an explicit constant. Compare with the prior lower bound.

*Hint.* Integrate a tail for $`\|W\|_{\mathrm{op}}^2` beyond the deterministic net term.

*Solution 22.3.* Put $`a=(p+n)\log9+\log2`. For $`u\ge0`, $`\Pr\{\|W\|_{\mathrm{op}}^2>8\sigma^2(a+u)\}\le e^{-u}`. Integrating the tail gives expectation at most $`8\sigma^2(a+1)` for the squared norm. The resulting expected loss is at most $`64k\sigma^2(a+1)`. Since $`p+n\le2\max(p,n)`, the prior lower bound has the same order. The net and rank inequalities leave room for substantial improvement in constants.

*Exercise 22.4.* A signal has $`\sigma_j(M)\le L j^{-\alpha}` with $`\alpha>1/2`. For $`0<\lambda\le L` bound the sum in Proposition 22.2 uniformly in the dimensions. Which singular indices determine the transition in the bound?

*Hint.* Divide the series where the power envelope meets $`\lambda`.

*Solution 22.4.* Set $`J=\lceil(L/\lambda)^{1/\alpha}\rceil`. The first $`J` terms contribute at most $`J\lambda^2` and the remaining sum is bounded by $`L^2 J^{1-2\alpha}/(2\alpha-1)` by integration. Both terms are bounded by constants depending on $`\alpha` times $`L^{1/\alpha}\lambda^{2-1/\alpha}`. The effective cutoff is of order $`(L/\lambda)^{1/\alpha}`. If fewer singular values exist, the bound remains valid because extending the envelope by further positive terms can only increase the sum.

# 23. Noisy observations of selected entries

## What the sampling mechanism identifies

In a ratings system a row represents an individual and a column represents an item. The unobserved entries are the very quantities we would like to predict. Coding an unobserved rating as zero changes the target. In addition, individuals choose what to rate, so the observed pairs may be disproportionately easy or difficult to predict. We begin with an idealized design that specifies how the pairs are generated.

Let $`M\in\mathbb R^{p\times q}` be fixed. Observation $`i` consists of a pair $`(J_i,K_i)` drawn independently and uniformly from the $`pq` cells and a measurement

$$`Y_i=M_{J_i K_i}+\xi_i,\qquad 1\le i\le n ,`

where the errors are independent $`N(0,\sigma^2)` variables independent of all pairs. Sampling is with replacement. Repeated measurements at a cell have independent noise. The loss for predicting an independent uniform cell is

$$`d(A,M)^2=\frac{\|A-M\|_F^2}{pq}.`

If the target is a fresh noisy measurement, its conditional prediction risk is $`\sigma^2+d(A,M)^2`. The irreducible term should not be counted as a failure of completion.

Write $`\mathcal A(D)_i=D_{J_i K_i}` and $`\|D\|_n^2=\|\mathcal A(D)\|_2^2/n`. The map $`\mathcal A` extracts a vector of observed entries. Its adjoint sums vector entries assigned to the same cell. The identity $`\mathbb E\|D\|_n^2=d(D,0)^2` holds for each fixed $`D`. If $`n<pq`, every realization leaves some cell unobserved. A matrix supported at that cell has rank one and zero empirical norm. Thus an exact lower isometry on *all* rank-one matrices is impossible. The order of sampling and choosing the test matrix matters.

## A lower bound from an unseen entry

Compare $`M_0=0` and $`M_1=b e_1e_1^\top`, interpreting the two coordinate vectors in dimensions $`p` and $`q`. The event $`H` that the upper-left entry is never sampled has probability $`(1-1/(pq))^n`. On $`H` the data laws coincide for the two alternatives, for every $`\sigma\ge0`. For any output $`T` the parallelogram identity gives

$$`\frac{d(T,M_0)^2+d(T,M_1)^2}{2} \ge\frac{b^2}{4pq}.`

Integrate over the common conditional law on $`H` and take the larger of the two risks. It is at least $`b^2\Pr(H)/(4pq)`. If $`pq>1`, any finite budget therefore gives infinite worst-case expected loss over the class of unrestricted rank-at-most-one matrices. Even perfect measurements cannot control unbounded missing entries.

A bound $`|M_{jk}|\le a` changes this calculation. Missing one cell then has limited impact on average error. This permits useful guarantees in normalized Frobenius loss without any restriction on the alignment of the singular vectors with the coordinate axes. Uniform control of every missing entry or exact reconstruction in the noiseless case is a stronger objective. Such differences explain why assumptions from one completion theorem cannot be carried casually into another.

## A finite family of candidates

The next proof constructs a statistical benchmark directly. It separates an empirical comparison using the observed noise from a comparison of empirical and population errors. Let $`\mathcal F` be any fixed finite set of matrices whose entries have absolute value at most $`a>0`. Assume also $`\|M\|_{\max}\le a`. Put $`N=|\mathcal F|\ge1` and choose

$$`\widehat M\in\arg\min_{A\in\mathcal F} \sum_{i=1}^n(Y_i-A_{J_iK_i})^2 .`

Suppose $`A_0\in\mathcal F` is a deterministic reference candidate with $`d(A_0,M)\le\tau`.

*Theorem 23.1.* For $`0<\delta<1`, with probability at least $`1-\delta`,

$$`\begin{aligned} d(\widehat M,M)^2 &\le12\tau^2\\ &\quad+32(a^2+\sigma^2) \frac{\log(4N/\delta)}{n}. \end{aligned}`

*Proof.* Write $`t=\log(4N/\delta)` and $`D_A=A-M`. First condition on the sampled cells. For fixed $`A`,

$$`Z_A=\frac2n\langle\xi,\mathcal A(D_A)\rangle`

is centered Gaussian of variance $`4\sigma^2\|D_A\|_n^2/n`. By the Gaussian tail and a union bound, with conditional failure probability at most $`2Ne^{-t}`, all candidates satisfy

$$`\begin{aligned} |Z_A|&\le2\sigma\sqrt{2t/n}\|D_A\|_n\\ &\le\tfrac12\|D_A\|_n^2+4\sigma^2t/n . \end{aligned}`

At zero empirical norm the inequality holds deterministically. Expanding the fitted and reference squared errors and canceling the pure noise gives

$$`\|D_{\widehat M}\|_n^2 \le\|D_{A_0}\|_n^2+Z_{\widehat M}-Z_{A_0}.`

Substitution and absorption of half the left side yield

$$`\|D_{\widehat M}\|_n^2 \le3\|D_{A_0}\|_n^2+16\sigma^2t/n .`

Next remove the conditioning and compare the two losses. For any fixed candidate define one draw $`X=(D_A)_{JK}^2/(4a^2)`. It lies in $`[0,1]` and has mean $`m_A=d(A,M)^2/(4a^2)`. Convexity bounds the exponentials by the chords through the endpoints, so

$$`\begin{aligned} \mathbb E e^{-X} &\le1-(1-e^{-1})m_A\le e^{-m_A/2},\\ \mathbb E e^X &\le1+(e-1)m_A\le e^{2m_A}. \end{aligned}`

Independence and exponential Markov give $`\sum_i X_i\ge nm_A/2-t` except with probability $`e^{-t}`. Similarly $`\sum_i X_i\le2nm_A+t` except with probability $`e^{-t}`. Apply the lower bound to every candidate, and the upper bound only to the fixed reference. After restoring the scale,

$$`\begin{aligned} d(A,M)^2&\le2\|D_A\|_n^2+8a^2t/n,\\ \|D_{A_0}\|_n^2&\le2\tau^2+4a^2t/n . \end{aligned}`

The two stages together have failure probability at most $`(2N+N+1)e^{-t}\le\delta`. Insert the empirical comparison into the first inequality with $`A=\widehat M`, and substitute the reference bound. Collecting constants proves the theorem.

The term $`a^2t/n` makes the lower empirical comparison compatible with rank-one matrices missed completely by the observation map. The argument permits empirical error zero while charging a controlled population error. Demanding uniform relative accuracy would have ruled out this possibility and failed on the same sampling design.

## Covering a bounded rank class

Let $`1\le r\le\min(p,q)` and define

$$`\mathcal M_{r,a} =\{A:\operatorname{rank}(A)\le r,\ \|A\|_{\max}\le a\}.`

For $`\tau>0` we seek a finite family in this class approximating every member within distance $`\tau`. The family must be chosen before seeing which cells are sampled.

*Lemma 23.2.* There is such a family with

$$`\begin{aligned} \log N&\le pr\log(1+8a\sqrt r/\tau)\\ &\quad+qr\log(1+8a/\tau). \end{aligned}`

*Proof.* Write every member as $`UV^\top` with $`U` of size $`p\times r` having orthonormal columns and $`V` of size $`q\times r`. Pad deficient ranks by adding orthonormal columns to $`U` and zeros to $`V`. Then $`\|U\|_F=\sqrt r` and $`\|V\|_F\le a\sqrt{pq}`. Cover the orthonormal factors in Frobenius distance at radius $`\tau/(4a)` and the second factors at radius $`\tau\sqrt{pq}/4`. Choose net points inside the respective sets. In a Euclidean ball of radius $`R` in dimension $`d` the volume argument gives a net of size at most $`(1+2R/b)^d` at radius $`b` for any subset, using a maximal separated set in the subset. This gives the two factors of the claimed cardinality.

If $`U_0,V_0` are the selected neighbors, then

$$`\begin{aligned} \|UV^\top-U_0V_0^\top\|_F &\le\|U-U_0\|_F\|V\|_{\mathrm{op}}\\ &\quad+\|U_0\|_{\mathrm{op}}\|V-V_0\|_F\\ &\le\tau\sqrt{pq}/2. \end{aligned}`

The product of the net points may violate the entry bound. Group all original matrices by their chosen pair of neighbors and keep one original matrix for each nonempty group. Two members of the same group are at distance at most $`\tau` by the triangle inequality. These representatives satisfy the entry bound by construction.

Take $`\tau=a/\sqrt n`. Then the preceding two results give an estimator with probability at least $`1-\delta` satisfying

$$`\begin{aligned} d(\widehat M,M)^2 &\le 12a^2/n+32(a^2+\sigma^2)L/n,\\ L&=r(p+q)\log(1+8\sqrt{rn})\\ &\qquad+\log(4/\delta). \end{aligned}`

The number of parameters in a factorization appears up to a logarithm. For a square matrix with $`p=q` and fixed $`r`, this upper bound can vanish when $`n` is much smaller than $`p^2`. For instance $`n=\lceil p^{3/2}\rceil` suffices at fixed $`a,\sigma` and $`\delta=p^{-1}`. The expected fraction of cells observed is at most $`n/p^2`, which vanishes. The conclusion concerns average prediction in a bounded structured class, even though the fraction of missing cells tends to one.

## A change of design

Suppose the cell probabilities $`\pi_{jk}` are known and strictly positive, but the task still values each cell equally. Assign observation $`i` the weight $`w_i=1/(pq\,\pi_{J_iK_i})`. For every fixed $`D`,

$$`\mathbb E[w_i D_{J_iK_i}^2]=d(D,0)^2 .`

These weights correct the target of the empirical comparison. The price of correction can be read directly from the finite-family proof. Write $`B=\max_{jk}1/(pq\,\pi_{jk})`, at least one. Fit by weighted squared errors and write $`\|D\|_{n,w}^2=n^{-1}\sum_i w_i D_{J_iK_i}^2`.

Conditional on the sampled cells, the weighted noise cross term $`2\sum_i w_i\xi_i(D_A)_{J_iK_i}/n` has variance bounded by $`4\sigma^2B\|D_A\|_{n,w}^2/n`, because $`w_i^2\le B w_i`. The same Gaussian calculation therefore inserts $`B` in the noise term. For comparison with population loss replace the bounded variable in the second half of the proof by $`X=w D_{JK}^2/(4a^2 B)`. It lies in $`[0,1]` and its expectation is $`d(D,0)^2/(4a^2 B)`. The exponential chord bounds give the same inequalities with the weighted empirical norm and a factor $`B` in the additive sampling terms. In total the right side of Theorem 23.1 becomes

$$`12\tau^2+32B(a^2+\sigma^2) \frac{\log(4N/\delta)}{n}.`

This result quantifies a design tradeoff. A rare cell can make the bound large even though the weighted criterion is unbiased for fixed candidate comparisons. If the intended future population actually has distribution $`\pi`, the unweighted criterion targets its risk directly. In that case the original finite-family argument applies with a design-weighted population norm and no inflation factor, provided the reference candidate is accurate in that norm.

## A convex alternative

The search over representatives is an existence argument. A practical alternative enforces the entry bound in the following nuclear norm penalized problem.

$$`\begin{aligned} \min_{\|A\|_{\max}\le a}\ \frac1n\|Y-\mathcal A(A)\|_2^2 +\lambda\|A\|_* . \end{aligned}`

Here $`Y` is the vector of the $`n` measurements. In the fully observed case the quadratic term is proportional to Frobenius distance to a data matrix. With missing cells and repeated observations it becomes a weighted entrywise quadratic, so a single soft singular value truncation of a zero-filled data matrix does not solve this problem.

Klopp \[C-Klo, Theorem 7\] gives a high-probability guarantee for this convex program under independent draws with replacement, including certain nonuniform designs. In the uniform Gaussian case let $`d=p+q`, $`m=\min(p,q)` and $`b=\max(p,q)`. For $`n>2m(\log d)^2` and $`\sigma>0` one may take the paper's tuning $`\lambda=3C_*\sigma\sqrt{2\log(d)/(mn)}` with its numerical Gaussian constant. With probability at least $`1-3/d` the squared normalized error is bounded by a numerical constant times

$$`\max\left\{ (a^2\vee\sigma^2)\frac{rb\log d}{n}, \ a^2\sqrt{\frac{\log d}{n}} \right\}.`

This imported statement is a sufficient bound for the specified estimator. The finite-net proof does not establish it. In particular the last term is specific to the quoted analysis and should not be read as a necessary error floor.

To see where new work enters, write $`D=\widehat M-M`. Optimality for the convex problem implies

$$`\begin{aligned} \|D\|_n^2 &\le \frac2n\langle\mathcal A^*(\xi),D\rangle\\ &\quad+\lambda(\|M\|_*-\|M+D\|_*). \end{aligned}`

If the noise matrix on the right has operator norm at most $`n\lambda/4`, the first term is at most $`\lambda\|D\|_*/2`. Controlling the difference of nuclear norms then restricts the geometry of admissible errors. A separate comparison of $`\|D\|_n^2` with the population norm on that restricted set is essential. The proof for full observation could invoke the exact Frobenius norm at this point, which is why carrying it over without modification would be invalid.

## Exercises

*Exercise 23.1.* Let $`\pi_{jk}` be known nonuniform cell probabilities, all positive, and write $`\pi_{\min}=\min_{jk}\pi_{jk}`. Identify the population error corresponding to the unweighted empirical loss. Give a conversion to uniform error and a counterexample when one probability vanishes.

*Hint.* Take expectation for a fixed difference and compare sums term by term.

*Solution 23.1.* The expected squared empirical norm is $`\sum_{jk}\pi_{jk}D_{jk}^2`. It dominates $`pq\,\pi_{\min}d(D,0)^2`. Thus a bound in the design loss can be divided by $`pq\,\pi_{\min}` to bound uniform loss. When one probability is zero, the zero matrix and a nonzero matrix supported on that missing cell have identical observed laws but different uniform predictions. A bounded entry assumption limits the damage and does not identify the missing value.

*Exercise 23.2.* Give a stronger unseen-data lower bound for matrices constant within each row, with row values in $`\{-a,a\}`. Average over independent uniform signs on the rows. How does the result depend on $`q`?

*Hint.* An unobserved row retains its prior sign distribution conditional on all observations.

*Solution 23.2.* Each such matrix has rank one. A fixed row is unseen with probability $`(1-1/p)^n`. Conditional on its absence all $`q` true entries still have mean zero and variance $`a^2`, so every prediction incurs conditional squared error at least $`a^2` per cell in that row. Sum and normalize by $`pq` to get Bayes risk at least $`a^2(1-1/p)^n`, hence the same lower bound on worst-case risk. Repeating the same signal across more columns cannot replace a missing row observation. The dependence on $`q` cancels.

*Exercise 23.3.* Describe $`\mathcal A^*\mathcal A` exactly and derive the unconstrained, unpenalized least squares estimate on observed cells. Is the solution unique?

*Hint.* Group the observations by their sampled pair.

*Solution 23.3.* If $`N_{jk}` is the number of occurrences of cell $`(j,k)`, the composite multiplies that entry of any matrix by $`N_{jk}`. For $`N_{jk}>0` the scalar quadratic is minimized by the average of the measurements at that cell. A cell with count zero contributes no term, so its fitted value is arbitrary. The full least squares solution is unique precisely when all counts are positive. Zero-filling chooses one representative without statistical justification for the missing entries.

*Exercise 23.4.* Under uniform sampling, show that partitioning an independent validation sample from the same design estimates the fitted population risk. Derive a conditional variance bound for one validation residual square when both signal and fit are bounded by $`a`.

*Hint.* Condition first on the trained fit and then on the new cell.

*Solution 23.4.* For fixed fit let $`d` denote the difference between its prediction and the population value at the random validation cell. The squared residual has conditional mean $`d^2+\sigma^2` and variance $`4d^2\sigma^2+2\sigma^4` given the cell, by Gaussian moments. Averaging the mean over cells gives $`d(\widehat M,M)^2+\sigma^2`, where the first $`d` now denotes the normalized distance. Total variance adds $`\operatorname{Var}(d^2)` to the average conditional variance. Since $`|d|\le2a`, the sum is at most $`16a^2\sigma^2+2\sigma^4+16a^4`. Independent validation observations divide that bound by their number. Reusing them to select a fit requires a simultaneous argument.

# 24. Robust inference across many directions

## Two reasons a mean can be unreliable

A large observation might be an entirely legitimate draw from a long-tailed population. It might instead be a measurement that someone replaced after seeing the data. A method designed to make the first situation unlikely has to survive the second even when the replacements concentrate on the most damaging directions. The distinction affects both assumptions and the best accuracy one can request.

Let $`X_1,\ldots,X_n` be independent copies of a clean random vector $`X` in $`\mathbb R^p` with mean $`\mu` and covariance $`\Sigma`. We observe $`Y_1,\ldots,Y_n` after an adversary has replaced at most $`\lfloor\eta n\rfloor` of the clean observations by arbitrary vectors. The indices and replacements may depend on the whole clean sample. This is a deterministic bound on the number of changes, often called strong contamination. The case $`\eta=0` permits heavy tails without any corruption. Another model draws independently from a mixture $`(1-\eta)P+\eta Q` for clean law $`P` and arbitrary law $`Q`. Its number of contaminated observations is random. A theorem for the deterministic budget applies on a suitable count event with an adjusted budget.

Even with no replacements, the sample mean satisfies only a simple second moment identity without extra assumptions,

$$`\mathbb E\|\bar X-\mu\|_2^2 =\operatorname{tr}\Sigma/n .`

Markov gives a confidence radius $`\sqrt{\operatorname{tr}\Sigma/(n\delta)}`. Heavy tails can make the inverse square root dependence on $`\delta` a real concern. In the contaminated setting a single unbounded replacement can move $`\bar Y` arbitrarily far. The empirical covariance is even more sensitive because it squares large coordinates.

## A scalar building block with an adversarial budget

Choose an odd integer $`b\le n`, partition $`bm` observations into disjoint blocks of size $`m=\lfloor n/b\rfloor` and discard the remaining observations. Fix the partition without inspecting the clean sample. For a scalar function $`f` let $`T(f)` be the median of its $`b` observed block averages. The construction is nonlinear in the observations, but its confidence argument uses elementary variance estimates.

*Lemma 24.1.* Suppose $`b\ge8\eta n` and $`\operatorname{Var}(f(X))\le v^2`. Then with probability at least $`1-e^{-b/8}` over the clean sample, simultaneously for every permitted corruption,

$$`|T(f)-\mathbb E f(X)|\le\sqrt{8/m}\,v .`

*Proof.* Before contamination, a block average has variance at most $`v^2/m`. By Chebyshev the probability that it leaves the stated interval is at most $`1/8`. When $`v=0` it is exact almost surely. The clean bad-block indicators are independent. Hoeffding's inequality shows that the probability of at least $`3b/8` clean bad blocks is at most $`\exp(-2b(1/4)^2)=e^{-b/8}`. A replacement can affect only its own block, and there are at most $`b/8` replacements. Outside the exceptional event fewer than half the final block means can be outside the interval, so the median belongs to it.

The argument counts bad clean blocks before any changes, so the adversary's ability to inspect the sample creates no independence problem. An alternative proof that treats the set of unmodified observations as an independent subsample could be invalid. For example, removing the largest observations leaves a systematically truncated sample.

For a fixed family of $`N` functions, choose $`b\ge8\log(N/\delta)` as well. The conclusions then hold for all $`N` functions with probability at least $`1-\delta`, using the same partition. The functions need not be independent. Because $`m\ge n/(2b)`, the radius is bounded by $`4v\sqrt{b/n}`. The smallest odd integer satisfying both requirements is economical whenever it fits within $`n`. At a specified contamination budget this proof limits the confidence range and the family size. Choosing more blocks than observations does not define the estimator.

## Recovering a vector from directional medians

Coordinatewise medians of block means need a separate union bound over the coordinates. Under only a spectral bound $`\|\Sigma\|_{\mathrm{op}}\le L`, the Euclidean error bound from that method would multiply the scalar radius by $`\sqrt p`. In particular it could charge $`\sqrt{p\eta}` for contamination. A common set of corrupted observations affects all coordinates, so it is worth trying to control entire directions instead.

Fix a radius-$`1/4` net $`\mathcal T` on the unit sphere of cardinality at most $`9^p`. Define $`m_u=T(x\mapsto u^\top x)` and fit

$$`\widehat\mu\in\arg\min_{z\in\mathbb R^p} \max_{u\in\mathcal T}|u^\top z-m_u|.`

Different directional medians need not be evaluations of one linear functional. This minimax fit reconciles them. The objective is continuous and grows without bound as $`\|z\|_2` tends to infinity, since $`\max_{u\in\mathcal T}|u^\top z|\ge3\|z\|_2/4` by taking a net point close to the normalized vector. A minimizer therefore exists.

*Proposition 24.2.* Suppose $`b` is an odd integer at most $`n` with

$$`b\ge 8\max\{\eta n,p\log9+\log(1/\delta)\}.`

Then with probability at least $`1-\delta`,

$$`\|\widehat\mu-\mu\|_2\le \frac{32}{3}\sqrt{\frac{Lb}{n}}.`

*Proof.* Every tested linear functional has variance at most $`L`. Lemma 24.1 gives a simultaneous directional radius $`a=4\sqrt{Lb/n}`. Thus the true $`\mu` has objective at most $`a`, so the fitted vector also has objective at most $`a`. By the triangle inequality every net projection of $`\widehat\mu-\mu` has magnitude at most $`2a`. Use the lower net bound on the vector norm to conclude.

With the smallest feasible $`b` this bound has order

$$`\sqrt L\left( \sqrt{(p+\log(1/\delta))/n}+\sqrt\eta \right)`

for fixed numerical constants. It is an existence proof based on exponentially many directions. The radius contains the full dimension, although many directions may have much smaller variance. The Euclidean net argument discards that information by charging $`L` to every direction.

For comparison, here is a sharper result for independent clean data. Lugosi and Mendelson \[C-LM, Theorem 1\] construct a confidence-dependent mean estimator under only finite covariance. In the regime where their prescribed blocks fit, it satisfies with probability at least $`1-\delta` a bound of order

$$`\sqrt{\frac{\operatorname{tr}\Sigma}{n}} +\sqrt{\frac{\|\Sigma\|_{\mathrm{op}}\log(2/\delta)}{n}} .`

One may use their $`b=\lceil360\log(2/\delta)\rceil` and take equal-sized blocks, restricting to sample sizes divisible by $`b` for this statement. The trace term charges the actual spread of the population. Only the high-confidence term pays for the largest directional variance. The construction uses comparisons between candidate means across blocks and is stronger than our elementary net proof. A confidence-dependent estimator need not offer all confidence levels simultaneously for one fixed fit.

## Estimating quadratic forms under fourth moments

Assume first that the mean is known to be zero. Suppose for all unit vectors $`u` the fourth moment satisfies

$$`(\mathbb E|u^\top X|^4)^{1/4} \le\kappa(u^\top\Sigma u)^{1/2}.`

This is a uniform comparison between fourth and second moments. It is stronger than existence of a fourth moment in each coordinate without a quantitative bound. In a direction of zero variance both sides vanish. The variance of $`(u^\top X)^2` is at most $`\kappa^4(u^\top\Sigma u)^2`. Thus the block median of directional squares has a tractable noise level even when the squares themselves have no exponential moments.

Define $`q_u=T(x\mapsto(u^\top x)^2)` on the same net and let

$$`\widehat\Sigma\in\arg\min_{H\succeq0} \max_{u\in\mathcal T}|u^\top H u-q_u|.`

The net argument of Chapter 17 bounds the operator norm of every symmetric $`H` by twice the largest absolute net value. Hence the objective tends to infinity with $`\|H\|_{\mathrm{op}}`, and the closed positive cone permits a minimizer.

*Proposition 24.3.* With the same block requirement as Proposition 24.2, with probability at least $`1-\delta`,

$$`\|\widehat\Sigma-\Sigma\|_{\mathrm{op}} \le 16\kappa^2\|\Sigma\|_{\mathrm{op}}\sqrt{b/n}.`

*Proof.* Lemma 24.1 with $`v=\kappa^2\|\Sigma\|_{\mathrm{op}}` bounds the absolute error of every net median by $`a=4v\sqrt{b/n}`. The population covariance is feasible, so the fitted objective is at most $`a`. The difference of the two quadratic forms has magnitude at most $`2a` on the net. Applying the factor two from the symmetric net comparison yields the result.

For an unknown mean one can avoid estimating the mean by dividing the sample into deterministic disjoint pairs. Let

$$`Z_i=(X_{2i}-X_{2i-1})/\sqrt2 .`

The clean pairs are independent, centered and have covariance $`\Sigma`. Write $`A=u^\top(X-\mu)` and assume the fourth moment condition for centered variables. For an independent copy $`A'`,

$$`\mathbb E\left[\left(\frac{A-A'}{\sqrt2}\right)^4\right] =\tfrac12\mathbb E A^4 +\tfrac32(\mathbb E A^2)^2 ,`

where the expectation on the left denotes the fourth moment of the displayed difference. The odd cross terms vanish by centering. Thus the new fourth moment constant can be taken as $`((\kappa^4+3)/2)^{1/4}`. Each original replacement spoils at most one pair. The new contamination budget is the number of original replacements divided by $`\lfloor n/2\rfloor`, capped at one. Accounting for this increase is necessary when checking feasibility of the block requirement.

## Effective rank and the price of contamination

A sharper covariance theorem is available when the moment assumption holds in all directions with a sufficiently high exponent. To avoid confusing dimension with moment order, write that exponent as $`h>4` and assume

$$`(\mathbb E|u^\top X|^h)^{1/h} \le\kappa_h(u^\top\Sigma u)^{1/2}`

for centered observations. Let $`r=\operatorname{tr}\Sigma/\|\Sigma\|_{\mathrm{op}}` when $`\Sigma\ne0`. In the strong contamination model, Abdalla and Zhivotovskiy \[C-AZ, Theorems 1 and 5\] establish existence of an estimator with probability at least $`1-\delta` satisfying

$$`\begin{aligned} \frac{\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}} {\|\Sigma\|_{\mathrm{op}}} \le C\left(\sqrt{\frac{r+\log(1/\delta)}{n}} +\kappa_h^2\eta^{1-2/h}\right) \end{aligned}`

for $`n>c_h(r+\log(1/\delta))`. Here $`c_h` depends on the moment order and comparison constant, and $`C` can depend on the fourth moment comparison. The cited paper also treats the fourth moment endpoint separately. The effective rank and the exponent of the contamination term improve at different steps. One controls ordinary fluctuations of a clean sample, while the other measures the amount of second moment that can hide in a small fraction of a population.

A one-dimensional construction explains the exponent. For $`0<\alpha<1/2` take $`P_0` to be the law of a fair sign. Let $`P_1` be a mixture giving probability $`1-\alpha` to $`P_0` and probability $`\alpha` to a fair sign times $`\alpha^{-1/h}`. Both means are zero, both variances are at least one and both $`h`th absolute moments are at most two. The variance difference is

$$`\alpha^{1-2/h}-\alpha .`

Thus the law of a clean draw from $`P_1` is also the law of a contaminated draw from $`P_0` in the independent mixture model at level $`\alpha`. Even infinitely many observations from that common law cannot tell the two clean variances apart. For small $`\alpha` their difference has order $`\alpha^{1-2/h}`.

The deterministic contamination model has a related finite-sample obstruction. Couple a clean $`P_0` sample and a clean $`P_1` sample by generating independent replacement indicators of probability $`\alpha=\eta/2` and using the same ordinary signs wherever no change is indicated. The expected number of replacements is $`\eta n/2`. With probability at least one half the count does not exceed $`\eta n` by Markov. A randomized adversary applied to the first sample can make the indicated changes on that event, and make none otherwise. The observed arrays then coincide with probability at least one half under the coupling. For any estimator, on coincidence at least one of the two absolute errors is at least half the variance gap. Thus one of the failure probabilities is at least one quarter. Since randomized adversaries average deterministic choices, a uniform guarantee against deterministic changes would also apply to them. This example locates an obstruction that increasing the clean sample size alone cannot remove.

## Exercises

*Exercise 24.1.* With $`n=20000`, $`p=20`, $`\delta=0.01` and $`\eta=0.01`, choose the smallest admissible odd $`b` in Proposition 24.2. How many replacements could spoil distinct blocks and how many observations are discarded?

*Hint.* Compare the two lower bounds for $`b` before rounding.

*Solution 24.1.* The contamination condition gives $`1600`, while $`8(20\log9+\log100)` is below $`389`. Take $`b=1601`. Then $`m=12` and $`20000-1601\cdot12=788` observations are unused. At most $`200` distinct blocks can be affected. This example illustrates how an adversarial budget can determine the effective block size even with many observations.

*Exercise 24.2.* Construct a lower bound of order $`\sqrt\eta` for estimating a scalar mean in the mixture model with variance at most one. Your two clean laws should lead to exactly the same observed distribution.

*Hint.* Start with a point mass and hide a large positive value in a small fraction of the second law.

*Solution 24.2.* Let $`P_0` be the point mass at zero and $`P_1=(1-\eta)P_0+\eta\delta_{\eta^{-1/2}}`, where $`0<\eta<1`. The second law has mean $`\sqrt\eta` and variance $`1-\eta`. Its clean observations agree in law with contaminated observations from $`P_0`. If a mixture fraction exactly $`\eta` is required on both sides, contaminate $`P_1` by itself. Intervals of radius strictly below $`\sqrt\eta/2` about the two means are disjoint, so even a randomized estimator must fail for one target with probability at least one half.

*Exercise 24.3.* Suppose only coordinate fourth moments are bounded by $`B^4` for centered data. Derive a simultaneous maximum-entry covariance bound under strong contamination, and explain how to obtain an operator estimate if every row has at most $`s` nonzero off-diagonal entries.

*Hint.* Apply Lemma 24.1 to the products of coordinates and reuse Theorem 18.2.

*Solution 24.3.* Cauchy–Schwarz gives $`\mathbb E X_j^2X_k^2\le B^4`. Use the common partition with odd $`b\ge8\max\{\eta n,\log(p^2/\delta)\}`, assuming $`b\le n`. Every product median has error at most $`a=4B^2\sqrt{b/n}` simultaneously outside a failure event of probability $`\delta`. The matrix is symmetric because the product is unchanged by exchanging coordinates. Deleting off-diagonal entries of magnitude at most $`2a` gives operator error at most $`(1+3s)a`. The median matrix need not be positive semidefinite, but the diagonal correction of Chapter 18 applies.

*Exercise 24.4.* Can one obtain a uniform vanishing covariance error over centered scalar laws having only a finite second moment bounded by one, even without adversarial changes? Give a two-law argument depending on $`n`.

*Hint.* Put a fixed amount of variance in an atom pair unlikely to appear in the sample.

*Solution 24.4.* Compare the point mass at zero with a law placing total mass $`1/(4n)` equally at $`\pm2\sqrt n` and the rest at zero. Its variance is one. By the union bound the second sample consists entirely of zeros with probability at least $`3/4`. Coupling it to the always-zero first sample gives coincidence with at least that probability. At coincidence at least one variance estimate has absolute error at least $`1/2`. Hence one failure probability is at least $`3/8`. This rules out uniform consistency over the stated class. It does not contradict pointwise convergence of empirical second moments for each fixed integrable square.

# 25. One critical value for many coordinates

A laboratory reports a standardized change for each of ten thousand features. Comparing every change to the familiar two-sided critical value $`1.96` is an invitation to find a large signal. If the changes were independent standard normals, the chance that all of them passed this screen in absolute value would be about $`0.95^{10000}`. At the opposite extreme, ten thousand copies of one standard normal would pass together with probability about $`0.95`. An adjustment using only the number of coordinates cannot be equally sharp in both experiments.

This chapter constructs a critical value for the maximum. The statistical obstacle is that the dependence structure is unknown. The mathematical obstacle is that a maximum is not differentiable at a tie, exactly where small perturbations can change the winning coordinate. We will separate these difficulties. First we bound the chance of landing in a short interval. Then we replace a maximum by a smooth surrogate and compare distributions through their moments.

## A maximum with a bounded density

Let $`G` be centered Gaussian with unit marginal variances, and $`M=\max_{j\le p}G_j`. No inverse covariance will be needed. Write $`\phi,\Phi` for the standard normal density and distribution function and $`\bar\Phi=1-\Phi`. Remove duplicate coordinates that agree almost surely. The remaining pairs tie with probability zero, including a pair with correlation minus one.

*Lemma 25.1.* The law of $`M` has a density bounded by $`C\sqrt{\log(ep)}`, where $`C` is a numerical constant. In particular, any interval of length $`h` has probability at most $`Ch\sqrt{\log(ep)}`.

*Proof.* Partition by the winning coordinate, condition on its value, and integrate. A version of the density is

$$`f(t)=\phi(t)\sum_j \Pr\{G_k-\rho_{jk}G_j \le (1-\rho_{jk})t\ \text{for every }k\ne j\},`

where $`\rho_{jk}=\mathbb E G_jG_k`. The vector of residuals is independent of $`G_j` by joint normality and zero covariance. Every coefficient $`1-\rho_{jk}` is nonnegative. Hence the sum, denoted by $`H(t)`, is nondecreasing and at most $`p`. Integrating $`f` from $`t` to infinity gives $`H(t)\bar\Phi(t)\le1`. Thus

$$`f(t)\le\min\{p\phi(t),\phi(t)/\bar\Phi(t)\}.`

For negative $`t` the second bound is at most $`2\phi(0)`. For $`t\ge0` integrate $`\phi` from $`t` to $`t+1/(1+t)`. The density throughout that interval is at least $`e^{-3/2}\phi(t)`, so the ratio is at most $`e^{3/2}(1+t)`. Use this bound up to $`\sqrt{2\log p}` and $`p\phi(t)` beyond it.

The lemma works for an absolute maximum by stacking $`G` and $`-G`. The resulting covariance is singular even if the original matrix was invertible. The broader theory of Gaussian comparison and anti-concentration appears in \[D-AC\]. The proof above uses equal variances in an essential way. Subtracting a common threshold need not leave all the conditional inequalities monotone under an unequal scaling.

## Smoothing the rejection region

Put $`L=\log(ep)` and, for $`b>0`, define

$$`F_b(x)=b^{-1}\log\sum_{j=1}^p e^{b x_j}.`

Factoring out the largest exponential proves $`\max x_j\le F_b(x)\le\max x_j+(\log p)/b`. This manipulation also avoids overflow in numerical evaluation. The gradient entries $`\pi_j=e^{b x_j}/\sum_k e^{b x_k}` are a probability vector. The Hessian entries are $`b\pi_j(\mathbf 1_{j=k}-\pi_k)`, so their absolute sum is at most $`2b`. Differentiating once more and using $`\sum_{j,l}|\partial_l\pi_j|\le 2b` gives an absolute sum at most $`6b^2` for the third derivatives. Indeed the derivative can hit one factor of the diagonal term or either of two factors of the product term.

Choose a nonincreasing three-times continuously differentiable function $`g` equal to one on $`(-\infty,0]` and zero on $`[1,\infty)`. For instance integrate a density proportional to $`u^3(1-u)^3` on the unit interval from the argument to one, extending by constants. Put $`b=L/h` and $`f_t(x)=g((F_b(x)-t)/h)`. With $`m(x)=\max_j x_j`,

$$`\mathbf 1_{m(x)\le t-h}\le f_t(x) \le\mathbf 1_{m(x)\le t+h}.`

The chain rule and the preceding sums imply

$$`\sum_{j,k}|\partial_{jk}f_t|\le CL/h^2,\qquad \sum_{j,k,l}|\partial_{jkl}f_t|\le CL^2/h^3.`

For the third derivative, the three groups have bounds proportional to $`h^{-3}`, $`b h^{-2}` and $`b^2 h^{-1}`. The use of sums of absolute derivatives means a Taylor remainder can be bounded by a power of the largest coordinate of an increment. A bound on every derivative individually would introduce an unnecessary factor of $`p^3`.

## The price of replacing a covariance

*Theorem 25.2.* Let $`G` be as in Lemma 25.1 and $`H` another centered Gaussian vector. Put $`\Delta=\max_{j,k}|\mathbb E G_jG_k-\mathbb E H_jH_k|`. Then

$$`\sup_t|\Pr\{m(H)\le t\}-\Pr\{m(G)\le t\}| \le C\Delta^{1/3}L^{2/3}.`

*Proof.* Realize independent versions of $`H,G`. For $`0<u<1` interpolate with $`Z_u=\sqrt u H+\sqrt{1-u}G`. Differentiating the smooth expectation and integrating by parts in the independent underlying normal coordinates gives

$$`\frac{d}{du}\mathbb E f_t(Z_u) =\frac12\sum_{j,k}(\Sigma_H-\Sigma_G)_{jk} \mathbb E\partial_{jk}f_t(Z_u).`

For example, the term involving $`H_j` is divided by $`2\sqrt u` on differentiation. Gaussian integration by parts differentiates the gradient through $`Z_u` and contributes $`\sqrt u` times the covariance row. Factoring a singular covariance as $`BB^\top` and writing the vector as a linear image of independent normals proves the same identity without an inverse. The bound on the right is integrable through both endpoints. Integrate and use continuity there.

The smooth expectation difference is bounded uniformly by $`C\Delta L/h^2`. For the upper distribution bound use $`f_{t+h}`, and for the lower use $`f_{t-h}`. The resulting Gaussian thresholds differ from $`t` by at most $`2h`. Lemma 25.1 contributes $`Ch\sqrt L`. Equating the two terms gives $`h=\Delta^{1/3}L^{1/6}`. Identical covariances give identical laws when $`\Delta=0`.

An entrywise covariance error can vanish while the operator error remains large. That distinction reverses the priorities of principal component estimation. For a maximum over coordinates it can be unnecessary to estimate any eigenvector consistently.

## A replacement proof for independent rows

Let $`X_i` be independent centered vectors, $`Y_i` independent centered Gaussian copies in the sense of matching each covariance, and take the two arrays independent. Set $`S=n^{-1/2}\sum_i X_i`, $`G=n^{-1/2}\sum_i Y_i` and suppose $`G` has unit coordinate variances. Define

$$`B=\frac1n\sum_i \mathbb E(\|X_i\|_\infty^3+\|Y_i\|_\infty^3).`

*Proposition 25.3.* For all $`h>0` the uniform distance between the distribution functions of $`m(S)` and $`m(G)` is at most

$$`C\left(h\sqrt L+\frac{B L^2}{\sqrt n h^3}\right).`

*Proof.* Replace the summands one at a time. Condition on the sum of all the terms other than the one being replaced. Expand the smoothed function about this sum to second order. The linear terms have conditional mean zero and the quadratic terms agree by the covariance match. Taylor's formula along the line of each increment and the absolute third derivative sum bound the two remainders by $`CL^2/h^3` times the cubed maximum norm of the respective scaled increments. Sum these bounds and apply the same sandwich as in Theorem 25.2.

Taking $`h=(B L^{3/2}/\sqrt n)^{1/4}` gives order $`B^{1/4} L^{7/8}n^{-1/8}`. This elementary rate is deliberately explicit about its loss. Uniformly bounded coordinates with a fixed bound give $`B=O(L^{3/2})` by integrating the Gaussian maximum tail. The resulting sufficient condition is $`L^{10}/n\to0`. It is a poor guide to the largest allowable dimension. Compare the refinements in \[D-CLT\] and \[D-Refine\]. Recent work \[D-Sharp\] studies rectangle approximations without a lower bound on the smallest covariance eigenvalue. Its conclusions have different tail hypotheses. In reading a rate, check whether a moment condition is on each coordinate or on the maximum over a whole row.

## Multiplier calibration and a random quantile

In the identically distributed case, take independent standard normal multipliers $`\xi_i` independent of the observations. For the centered data rows form

$$`S^*=n^{-1/2}\sum_i\xi_i(X_i-\bar X).`

Given the data this vector is exactly Gaussian with covariance $`\widehat\Sigma=n^{-1}\sum_i(X_i-\bar X)(X_i-\bar X)^\top`. One multiplier is used per row. Drawing independent multipliers for every matrix entry would erase dependence across coordinates. The comparison theorem applies conditionally on any event on which $`\|\widehat\Sigma-\Sigma\|_{\max}\le d`, giving conditional distribution error at most $`b=Cd^{1/3}L^{2/3}` relative to $`m(G)`. Here the matrix maximum norm is the largest absolute entry.

Let $`F` be the continuous reference distribution of $`m(G)`, $`a` the bound in Proposition 25.3, and $`\eta` the probability of missing the covariance event. Write $`\widehat c` for the conditional quantile of $`m(S^*)` at $`u=1-\alpha`. If $`2b<\min(u,1-u)` and $`b>0`, monotonicity brackets it between the deterministic $`F`-quantiles at $`u-2b` and $`u+2b`. Therefore

$$`|\Pr\{m(S)\le\widehat c\}-u|\le a+2b+\eta.`

The slack avoids ambiguity about generalized inverses. The key step is to bracket the random threshold before taking probabilities. Substituting an observed threshold into a fixed-threshold distribution bound without this argument can be invalid. Simulated quantiles require a further allowance for Monte Carlo error.

An additive bound of $`0.01` could be useful for a central probability and useless at a tail probability of $`10^{-5}`. The preprint \[D-Rare\] investigates relative Gaussian and bootstrap errors for rare rectangular exits. The difference between additive and relative approximation is statistical, even when the same statistic and the same multiplier code appear in both problems.

*Figure 25. Correlation changes the critical value.*

With independent unit normals the two-sided simultaneous 95 percent cutoff grows with the number of coordinates. With exact copies it remains the single-coordinate cutoff. The upper curve uses the probability product in Exercise 25.1.

## Exercises on simultaneous bands

*Exercise 25.1.* For independent standard normal coordinates find the exact threshold $`c` with $`\Pr\{\max_j |G_j|\le c\}=1-\alpha`. Compare it to the Bonferroni threshold.

*Hint.* Multiply the central probabilities before inverting.

*Solution 25.1.* The central probability is $`(2\Phi(c)-1)^p`. Thus $`c=\Phi^{-1}((1+(1-\alpha)^{1/p})/2)`. A union bound makes $`\Phi^{-1}(1-\alpha/(2p))` sufficient. It is at least the exact threshold and can be much larger than necessary under strong positive dependence.

*Exercise 25.2.* For independent rows with mean zero, unit marginal variances and $`|X_{ij}|\le K`, show that the covariance error is of order $`K^2\sqrt{\log(ep)/n}` in probability when $`\log(ep)\le n`.

*Hint.* Bound the uncentered product averages and the empirical means separately.

*Solution 25.2.* Hoeffding's inequality and a union bound over $`p^2` entries give failure at most $`2p^2\exp(-nt^2/(2K^4))` at threshold $`t` for the uncentered error. For the means the analogous probability is at most $`2p\exp(-nu^2/(2K^2))`. Centering costs at most $`u^2`. Choose the thresholds to make each probability smaller than half any prescribed constant. The additional order $`K^2\log(ep)/n` is absorbed.

*Exercise 25.3.* Give an example where replacing one multiplier per row with one per entry changes the limiting critical value.

*Hint.* Duplicate a feature.

*Solution 25.3.* Give two coordinates identical nondegenerate observations of unit variance. The common multipliers produce equal coordinates, converging in conditional law to $`(Z,Z)`. Independent entrywise multipliers give a diagonal conditional covariance converging to the identity. At zero the limiting probabilities for the one-sided maximum are $`1/2` and $`1/4` respectively.

*Exercise 25.4.* An estimator equals $`S+R` after normalization, where $`\Pr\{\|R\|_\infty>\rho\}\le\gamma`. Bound the extra cost of transferring Proposition 25.3.

*Hint.* The maximum is Lipschitz in the maximum norm.

*Solution 25.4.* Outside the exceptional event, sandwich the distribution by those of $`m(S)` at $`t-\rho` and $`t+\rho`. Compare each to $`m(G)` and apply Lemma 25.1 to the remaining interval. The new cost is at most $`\gamma+C\rho\sqrt L`. A coordinatewise remainder tending to zero can be insufficient for joint inference.

*Exercise 25.5.* Show how a replicated rectangle converts an additive approximation into a question about relative error. Take $`r` independent copies of an experiment with exit probability $`x`.

*Hint.* Differentiate the chance of no exits.

*Solution 25.5.* The probability of no exits is $`(1-x)^r`. On $`0\le x\le1/r` with $`r\ge2` the derivative magnitude is at least $`r(1-1/r)^{r-1}\ge r/e`. If two exit probabilities lie in this interval and their replicated no-exit probabilities differ by at most $`d`, their absolute difference is at most $`ed/r`. For $`x` of order $`1/r` this is relative accuracy of order $`d`. Applying a rectangle theorem now requires checking its assumptions in the enlarged dimension $`rp`.

# 26. Inference after choosing a model

A scientist measures $`p` effects and announces an interval for the largest observed one. Under a global null, a two-sided interval of the form $`Z_j\pm1.96` for the coordinate with the largest absolute standardized effect covers zero only when every coordinate is within the critical band. With fifty independent standard normals the probability is about $`0.077`. The interval a reader sees may look identical to one constructed before the data were collected. Its meaning has changed.

There are three defensible responses. Protect all candidate intervals simultaneously, reserve independent observations for the reported interval, or use a distribution conditional on the selection event. These produce different guarantees and can even refer to different parameters. We begin with that more basic problem.

## Which coefficient was selected?

Suppose $`Y\sim N(\mu,\sigma^2 I_n)` with fixed design $`X`. For a full-column-rank subset $`M` write

$$`\beta^M=(X_M^\top X_M)^{-1}X_M^\top\mu.`

This is the least-squares projection of the mean onto the chosen model, defined even under misspecification. If $`x_1,x_2` are unit columns with correlation $`\rho` and $`\mu=x_1 b_1+x_2 b_2`, then $`\beta_1^{\{1\}}=b_1+\rho b_2`, while the first coefficient of the two-column model is $`b_1` when $`|\rho|<1`. A method that covers the former accurately can be badly misleading about the latter.

Let $`\widehat M` be a random model. A conditional guarantee for every event $`\{\widehat M=M\}` of positive probability can yield unconditional coverage of a randomly selected target by averaging. It does not thereby become a confidence interval for a fixed structural effect. One can instead protect all coordinates of a common, predetermined parameter. Chapter 25 is useful when the candidate family admits a joint linear approximation. These alternatives should be decided before debating the width of an interval.

## Independent information and its price

In a split experiment choose a direction using the first block. Use the second block for estimation. With independent Gaussian responses and fixed designs on the two blocks, conditioning on the selection data leaves a fixed contrast in the second block. A normal interval is then valid for the corresponding projection of the second mean. A common parameter interpretation across blocks requires a common model or a sampling argument. The full model may be correctly specified while the selected submodel has different projections on the two designs.

With a single observation vector and known $`\sigma`, one can generate an independent $`W\sim N(0,\sigma^2 I_n)` and use

$$`Y_1=Y+\tau W,\qquad Y_2=Y-\tau^{-1}W,\quad \tau>0.`

The vectors are jointly Gaussian with zero cross-covariance. Both have mean $`\mu`. Their variances are $`\sigma^2(1+\tau^2)I_n` and $`\sigma^2(1+\tau^{-2})I_n`. Select using $`Y_1` and form an interval with $`Y_2`. For a nonzero contrast $`\eta` fixed by the first vector the half-width is

$$`z_{1-\alpha/2}\sigma\|\eta\|_2\sqrt{1+\tau^{-2}}.`

A small $`\tau` preserves the quality of selection and leaves a noisy second vector. The identity $`(1+\tau^2)^{-1}+(1+\tau^{-2})^{-1}=1` accounts for all the location information in each direction. The artificial randomization redistributed the information. It cannot increase the total. An estimated scale used to generate $`W` can spoil independence. A very accurate estimate may support an approximation but the displayed exact argument requires the correct variance.

## Conditioning on linear inequalities

Consider a selection event $`\mathcal E=\{AY\le b\}` of positive probability for $`Y\sim N(\mu,\Sigma)` with known covariance. The matrix of constraints and the target contrast $`\eta` are fixed on this event. Assume $`v=\eta^\top\Sigma\eta>0`. Define

$$`T=\eta^\top Y,\qquad c=\Sigma\eta/v,\qquad Z=Y-cT.`

The variables $`Z` and $`T` are independent by a covariance calculation. For fixed $`Z=z` write $`d=Ac` and $`w=b-Az`. The constraints read $`d_iT\le w_i`. Define the lower and upper endpoints

$$`L(z)=\max_{d_i<0} w_i/d_i,\qquad U(z)=\min_{d_i>0} w_i/d_i,`

using infinite endpoints for empty sets. Rows with $`d_i=0` require $`w_i\ge0`. They can rule out a value of $`z` completely.

*Theorem 26.1.* Conditional on $`\mathcal E` and $`Z`, the law of $`T` is normal with pre-truncation mean $`\theta=\eta^\top\mu` and variance $`v`, restricted to $`[L(Z),U(Z)]`. For almost every feasible $`Z` the statistic

$$`P_\theta(T)= \frac{\Phi((T-\theta)/\sqrt v)-\Phi((L-\theta)/\sqrt v)} {\Phi((U-\theta)/\sqrt v)-\Phi((L-\theta)/\sqrt v)}`

is uniform under the conditional law at the true value of $`\theta`.

*Proof.* Independence gives the original normal law after conditioning on $`Z`. At a fixed feasible value of $`Z`, the extra event keeps precisely the stated interval. Normalizing the density gives the displayed conditional distribution function. The probability integral transform applies since it is continuous and strictly increasing on the interval interior. Integrating the conditional uniform law over feasible $`Z` preserves uniformity given $`\mathcal E` alone.

To invert the pivot, keep the observed $`z` and the interval endpoints fixed. The density ratio at two means $`\theta_2>\theta_1` on that same interval is a positive constant times $`\exp((\theta_2-\theta_1)t/v)`. Its strict increase forces the second distribution function below the first in the interior. Invert $`\alpha/2\le P_\theta(T)\le1-\alpha/2` by one-dimensional root finding. The lower confidence endpoint solves the equation with the larger probability. Near a far tail, differences of two numbers both rounded to one are meaningless. Use differences of survival probabilities or a logarithmic evaluation of the integrals.

## A winner and a runner-up

Take independent $`N(\mu_j,1)` coordinates and select the largest signed observation. Conditional on the winning index $`j` and the values of all other coordinates, the lower truncation point is the runner-up value $`l`. The upper endpoint is infinite. A one-sided test against a positive mean at $`\theta=0` uses the ratio $`\bar\Phi(t)/\bar\Phi(l)`. For $`t=2.4` and $`l=2.1` this ratio is about $`0.459`. The unadjusted one-sided tail is about $`0.0082`. With the same winner but runner-up zero the conditional tail falls to about $`0.0164`. The evidence depends on the competition that the winner had to survive.

The width of an inverted interval can be explosive. Fix a finite $`l`, with $`t=l+d` and $`d` small and positive. For unit variance set $`\theta=l-a/d` with $`a>0`. The conditional survival probability is

$$`\frac{\bar\Phi(a/d+d)}{\bar\Phi(a/d)} \longrightarrow e^{-a}.`

This follows by using $`\bar\Phi(x)\sim\phi(x)/x` as $`x\to\infty`. For a fixed tail probability $`u\in(0,1)` monotonicity and a bracket around $`a=-\log u` imply that the corresponding mean is $`l+(\log u+o(1))/d`. Thus the equal-tailed interval length grows like $`\log((1-\alpha/2)/(\alpha/2))/d`. The conditional density at the finite threshold is positive for each finite true mean. Integrating $`1/d` over a right neighborhood of zero diverges. In this example a perfectly calibrated procedure has infinite expected length. Related results for model-selection intervals appear in \[D-Length\].

## The Lasso event as a polyhedron

Fix a positive penalty $`\lambda` in the normalization of Chapter 9. For a proposed active set $`M` with full column rank and a sign vector $`s`, stationarity requires

$$`\widehat\beta_M=(X_M^\top X_M)^{-1} (X_M^\top Y-n\lambda s).`

Impose $`\operatorname{diag}(s)\widehat\beta_M>0` coordinate by coordinate. The remaining stationarity conditions are

$$`-n\lambda\mathbf 1\le X_{M^c}^\top(Y-X_M\widehat\beta_M) \le n\lambda\mathbf 1.`

All these inequalities are affine in the response. With a unique solution the event is characterized by them. Open faces can be replaced by closed faces when the boundary events have probability zero. In degenerate designs, verify the tie-breaking rule and rank assumptions first. The target for active coordinate $`k` is the projection contrast obtained with $`\eta=X_M(X_M^\top X_M)^{-1}e_k`. It usually differs from the mean of the penalized coefficient itself.

Conditioning on the model and signs gives a single interval along a line. Conditioning only on the model may give a union of intervals. For a common contrast one can intersect the line with every feasible sign event, merge overlaps, integrate the normal density on each component and renormalize. A penalty chosen by cross-validation on the same responses introduces another event. Reporting the pivot for a fixed penalty after this extra search needs additional justification. The polyhedral method and its Lasso specialization are developed in \[D-Poly\].

*Figure 26. A winner fixed at two point four.*

For a positive winning observation of $`2.4`, the conditional one-sided tail probability increases with the runner-up value along the horizontal axis. The large difference between runner-up values zero and $`2.1` is the information discarded by an unadjusted report.

## Exercises on selection

*Exercise 26.1.* Suppose the report uses the largest absolute coordinate and records its positive sign. Derive the truncation interval for that coordinate with independent standard-variance noise.

*Hint.* Write a pair of inequalities for each competitor.

*Solution 26.1.* The selected value must be nonnegative and exceed both signs of every other coordinate. Conditioning on those coordinates gives lower endpoint $`\max(0,\max_{k\ne j}|Y_k|)` and upper endpoint infinity. If the sign is unreported, the event retains both outer tails. Keeping only the observed tail conditions on additional information.

*Exercise 26.2.* For two unit-variance Gaussian measurements with correlation $`\rho\in(-1,1)` select the first when $`Y_1\ge Y_2`. Derive the lower endpoint for $`T=Y_1`.

*Hint.* The independent residual from the second coordinate is $`Y_2-\rho Y_1`.

*Solution 26.2.* Write $`Z_2=Y_2-\rho T`. The inequality is $`(1-\rho)T\ge Z_2`. Thus the lower endpoint is $`Z_2/(1-\rho)`. Treating the observed $`Y_2` as independent of $`T` would use the wrong conditional law except when $`\rho=0`.

*Exercise 26.3.* Allocate a fraction $`f` of the original location information to the randomized selection vector, where $`0<f<1`. Determine $`\tau` and the inflation of the inference standard error.

*Hint.* The information of a normal location observation is inverse variance.

*Solution 26.3.* Set $`1/(1+\tau^2)=f`. This gives $`\tau=\sqrt{(1-f)/f}`. The second standard error is inflated by $`1/\sqrt{1-f}`. Giving selection three quarters of the original information doubles the inference standard error.

*Exercise 26.4.* Show why an interval covering each selected target with conditional probability $`1-\alpha` for every selected model does not necessarily cover a simultaneous collection of selected targets.

*Hint.* Consider a deterministic model containing two coordinates.

*Solution 26.4.* Even without random selection, two independent intervals each having coverage $`1-\alpha` have joint coverage $`(1-\alpha)^2`. Conditional validity for each member still needs a multiplicity argument. Conditional Bonferroni allocation at $`\alpha/|M|` works on each nonempty model when the component guarantees hold at those levels.

*Exercise 26.5.* For $`X^\top X=nI`, characterize the selection event for a positive coefficient in the Lasso with known fixed penalty. What happens to the pivot if the observed correlation barely clears the threshold?

*Hint.* Write the coordinate optimizer as a soft threshold.

*Solution 26.5.* Positivity means $`x_j^\top Y/n>\lambda`. With independent Gaussian noise of variance $`\sigma^2` the correlation has variance $`\sigma^2/n`. Orthogonality makes the other correlations independent. The truncated law has lower endpoint $`\lambda`. For a fixed candidate mean the conditional distribution function tends to zero as the observed correlation decreases to $`\lambda`. The inverted confidence interval consequently extends far into negative parameter values.

# 27. False discoveries and evidence budgets

Imagine two procedures for testing a thousand hypotheses. The first makes exactly one false discovery in every experiment and always finds ninety-nine true effects. The second reports a single false discovery in one experiment out of twenty and otherwise reports nothing. The first is disastrous under a requirement that any false discovery be rare. The second has a larger expected fraction of false discoveries. A ranking of procedures makes sense only after the loss is defined.

Let $`\mathcal H_0` be the set of $`p_0` true nulls among $`p` hypotheses, $`\mathcal R` the reported set, $`R=|\mathcal R|`, and $`V=|\mathcal R\cap\mathcal H_0|`. Define

$$`\operatorname{FDP}=\frac{V}{R\vee1},\qquad \operatorname{FDR}=\mathbb E\operatorname{FDP}.`

The false discovery proportion is zero for an empty report. Under the global null the false discovery rate is exactly the probability of a nonempty report. With many alternatives it can be much smaller than $`\Pr(V>0)`. The ratio $`\mathbb E V/\mathbb E R`, when defined, weights each experimental run in proportion to its number of discoveries. It answers a different question.

## A step-up rule for probabilities

A valid null $`p`-value $`P_i` satisfies $`\Pr(P_i\le t)\le t` on $`[0,1]`. Equalities are typical in continuous exact models. Let $`q\in(0,1)`. Sort the values in increasing order and take

$$`R=\max\left(\{k:P_{(k)}\le qk/p\}\cup\{0\}\right).`

Here candidate ranks range from one to $`p`. Reject all values at most $`qR/p` when $`R>0`. There are exactly $`R` of them because any additional rejection would make a larger rank feasible. When no rank passes, report nothing. This is the Benjamini–Hochberg rule \[D-BH\].

*Example 27.1.* For $`p=6`, $`q=0.12` and ordered values $`0.013,0.042,0.055,0.081,0.40,0.75`, rank two fails its comparison to $`0.04` but rank three passes at $`0.06`. No larger rank passes. The discoveries are the first three. Stopping at the first failure would change the result. The term step-up refers to the rule for choosing the largest successful rank.

*Theorem 27.2.* If each true-null $`P_i` is independent of the vector of all other values, then $`\operatorname{FDR}\le qp_0/p`. Equality holds for uniform true-null values under this independence condition.

*Proof.* For a true null $`i` replace $`P_i` by zero and let $`R_i` be the resulting rejection count. It is at least one and independent of $`P_i`. Lowering a value cannot reduce the largest successful rank. On the event of rejection, $`P_i\le qR/p`. For every larger candidate rank, replacing this already small value by zero changes no count below the larger threshold. Thus rejection implies $`R_i=R`. Conversely if $`P_i\le qR_i/p`, restoring $`P_i` preserves feasibility of rank $`R_i` and cannot create a larger successful rank. It follows that

$$`\frac{\mathbf 1_{i\in\mathcal R}}{R\vee1} =\frac{\mathbf 1_{P_i\le qR_i/p}}{R_i}.`

Condition on $`R_i`. Superuniformity bounds the conditional expectation by $`q/p`, with equality for a uniform null. Sum over the fixed set of true nulls.

Independence was used at exactly one point. Replacing it with zero correlation is generally invalid. The count $`R_i` depends nonlinearly on the entire collection of other values. Positive dependence conditions can suffice, but they must be stated for the relevant statistics. For instance turning one-sided tests into two-sided tests can change those conditions.

## How dependence uses multiple thresholds

For any level coefficient $`c` with $`cp\le1`, suppose the rule only rejects values $`P_i\le cR`. For a null value in $`((k-1)c,kc]`, rejection requires $`R\ge k`. A valid null has no atom at zero. Its expected contribution is therefore at most

$$`\sum_{k=1}^p\frac{F_i(kc)-F_i((k-1)c)}{k} =\frac{F_i(pc)}p+\sum_{k=1}^{p-1} F_i(kc)\left(\frac1k-\frac1{k+1}\right).`

Every coefficient of a cumulative probability on the right is nonnegative. Substitute $`F_i(t)\le t` to obtain $`c H_p`, where $`H_p=\sum_{k=1}^p 1/k`. Bounding each interval mass by its length directly would be unjustified for conservative discrete tests. Choosing $`c=q/(pH_p)` now gives FDR at most $`qp_0/p` without any assumption on dependence. The harmonic correction is studied in \[D-BY\].

*Example 27.3.* Under the global null take $`c=q/p` with $`qH_p\le1`. With probability $`q/k` choose a uniformly random subset of size $`k`, assign its members the value $`kq/p` and all others the value one. Use mutually exclusive cases for $`k=1,\ldots,p`. In the remaining probability mass assign all values one. For any coordinate the probability of value $`kq/p` is $`(q/k)(k/p)=q/p`. Hence its cumulative probability at the first $`j` grid points is $`jq/p` and it is superuniform everywhere. In case $`k` the ordinary step-up rule rejects exactly the designated subset. Its FDR equals $`qH_p`. This construction explains where the harmonic sum enters. Disjoint rare events spend the marginal probability allowance at different rejection counts.

## A rule for evidence with bounded expectation

An e-value $`E_i` is a nonnegative random variable with $`\mathbb E E_i\le1` whenever its null is true. For a simple null with density $`f_0` and a fixed alternative density $`f_1`, the likelihood ratio on the support of $`f_0` qualifies by integration. For a composite null the expectation bound must hold throughout the null family. Taking the maximum over many fitted alternatives in the numerator can violate it.

Order e-values from largest to smallest, and let $`R` be the largest positive rank for which

$$`E_{[R]}\ge p/(qR).`

Use zero if no rank succeeds. Reject all values meeting the selected threshold for a nonempty report. As before maximality includes all ties at the boundary. This is the e-BH procedure of \[D-ER\].

*Theorem 27.4.* For arbitrary dependence, every rule satisfying $`E_i\ge p/(qR)` on rejection of $`i` obeys

$$`\operatorname{FDR}\le \frac qp\sum_{i\in\mathcal H_0}\mathbb E E_i.`

In particular, individual e-values yield $`qp_0/p`. A weaker aggregate budget of $`p` still gives control at $`q`.

*Proof.* In each outcome a rejected null contributes $`1/R\le q E_i/p`. An unrejected null contributes zero, also at most this amount. Sum over true nulls and take expectations. The zero-rejection case needs no division by zero. The order of these two operations is the reason no independence assumption is needed.

The proof has an important asymmetry. The e-values support a pointwise inequality with a single linear envelope for all thresholds. Probability values bound the mass of separate events, and dependence can arrange those events differently. A user cannot exchange a valid $`p`-value for its reciprocal without checking integrability. The reciprocal of a uniform value has infinite expectation.

## Calibration, aggregation and selection

For $`0<\gamma<1`, a valid conversion is $`E=(1-\gamma)P^{-\gamma}`. A true-null $`P` is stochastically at least uniform, so its expectation under this decreasing transformation is at most the integral of $`(1-\gamma)t^{-\gamma}` from zero to one, equal to one. This conversion can be expensive. For $`\gamma=1/2` and $`p=100`, $`q=0.1`, the rank-one e-threshold is $`1000`. A calibrated probability must be at most $`2.5\cdot10^{-7}` to meet it, while the ordinary rank-one probability threshold is $`0.001`.

Given multiple analyses on the same sample, let $`E_i^{(b)}` satisfy an aggregate null budget $`p` for each $`b`. For fixed nonnegative weights summing to one their weighted average has the same budget by linearity. The runs may use the same responses. This observation will let us pool randomized variable selections in Chapter 28. Data-dependent weights need a new argument, for example a budget conditional on the information used to choose the weights. Picking the largest e-value after inspection has no such automatic protection.

A reporting rule that deletes rejections while holding the evidence fixed can invalidate the self-consistency inequality because the threshold rises as the set shrinks. A safe approach is to specify eligibility first, zero out ineligible e-values, and rerun the step-up rule. Even an adaptive zeroing step preserves the upper expectation bound by pointwise domination. This distinction is useful when results must pass an additional subject-matter screen.

*Figure 27. A failed rank followed by a successful one.*

The first four ordered probabilities in Example 27.1 are compared with the increasing rejection line. Rank two exceeds its own limit but rank three satisfies its comparison. The remaining two observations are far above the line and are omitted.

## Exercises on error criteria

*Exercise 27.1.* For the second procedure in the opening example compute FDR, familywise error and the ratio of expectations. Explain why a zero-discovery convention matters.

*Hint.* List the two possible reports.

*Solution 27.1.* With probability $`0.05` both counts are one, and otherwise both are zero. FDR and familywise error are each $`0.05`. Both expected counts equal $`0.05` so their ratio is one. Conditioning the false fraction on a nonempty report would also give one in this example.

*Exercise 27.2.* In Example 27.3 take $`p=2` and $`q=0.1`. List the full joint law and verify marginal validity.

*Hint.* Split the one-element case evenly.

*Solution 27.2.* The pairs $`(0.05,1)`, $`(1,0.05)` and $`(0.1,0.1)` each have probability $`0.05`. The pair $`(1,1)` has probability $`0.85`. Each marginal cumulative probability is $`0.05` at $`0.05`, $`0.1` at $`0.1` and constant until one. FDR is $`0.15`. The increase above $`q` occurs despite marginal validity.

*Exercise 27.3.* Construct two e-values whose maximum fails to be an e-value. Give a universal rescaling that restores validity.

*Hint.* Use disjoint high-evidence events.

*Solution 27.3.* On a fair coin let the first equal two on heads and zero otherwise, and the second equal two on tails and zero otherwise. Both have expectation one. The maximum equals two surely. Half the maximum is bounded by the average and is always valid for two e-values. With $`B` values use $`1/B` times their maximum.

*Exercise 27.4.* Let $`T` have a standard normal null law. Verify that $`\exp(\lambda T-\lambda^2/2)` is a valid e-value for fixed $`\lambda`. What if $`\lambda` is chosen to maximize the expression over the real line after seeing $`T`?

*Hint.* Complete the square before integrating.

*Solution 27.4.* Multiplication by the null density produces the density of $`N(\lambda,1)`, so the expectation is one. The maximizing value is $`T`, giving $`\exp(T^2/2)` whose product with the null density is constant and has infinite integral. A mixture over a probability distribution on $`\lambda` fixed before observing $`T` integrates to one by nonnegativity.

*Exercise 27.5.* Suppose an FDR bound is $`q`. Derive an upper bound for the probability that FDP exceeds $`t\in(0,1)` and explain the loss for a stringent guarantee.

*Hint.* Use one nonnegative variable.

*Solution 27.5.* Markov gives $`\Pr(\operatorname{FDP}>t)\le\min(1,q/t)`. At $`q=0.1` and $`t=0.2` this only gives one half. A guarantee on large realized false fractions is a stronger design objective. Perfect dependence can keep the fraction highly variable even as the number of hypotheses grows.

# 28. Negative controls made from the design

Two recorded features almost duplicate one another. A marginal screen finds both strongly predictive. A variable selection procedure is asked whether either contributes information after observing the other. When exact duplication makes each feature a function of the rest, both conditional nulls are true. The pair can still predict the response extremely well. This example matters when a list of discoveries is interpreted as a list of causes or of all useful predictors.

In the model-X framework \[D-MX\], the null for feature $`j` is conditional independence,

$$`H_j:\quad Y\perp X_j\mid X_{-j}.`

The rows of $`(X,Y)` are independent copies of a pair. We use the same symbols for the full arrays when discussing the algorithm. The response law can be highly nonlinear. In return, generating the negative controls requires information about the joint feature distribution. A knockoff is a synthetic feature competing with an original one under exactly specified symmetries.

## Exchangeability under swaps

Generate $`\widetilde X` using $`X` and independent randomness, so $`\widetilde X\perp Y\mid X`. Require that exchanging any subset of corresponding columns of $`(X,\widetilde X)` preserves its law. Global exchange of the two whole blocks is insufficient. For example take an independent copy of a pair of correlated Gaussian features. The two blocks are exchangeable, yet swapping the first columns changes the within-block correlation to zero.

*Lemma 28.1.* Under a true conditional null, exchanging just the $`j`th original and its knockoff preserves the joint law including $`Y`.

*Proof.* First integrate any bounded test function with respect to the conditional response law given the two blocks. By construction this is the response law given $`X`. Under the null it depends on the original features only through $`X_{-j}`. These are unchanged by the swap. The remaining expectation is taken against the swap-invariant feature-pair law. Composing this argument for several true nulls gives invariance under the whole group of null swaps.

Build statistics $`W_j` such that swapping any column pair negates its own statistic and leaves every other statistic unchanged. One possibility is to fit a unique symmetric penalized regression to the augmented design and take differences of absolute coefficients. Any preprocessing, tuning, and tie-breaking must respect the symmetry. Randomized algorithms may use extra randomness coupled equivariantly or satisfy the property in distribution. Fitting a predictor only to the originals before comparing them to the synthetic features can destroy the argument.

Conditional on the magnitudes and the nonnull statistics, the nonzero true-null signs are independent fair signs. To see this, every two assignments of those signs are related by a null swap. The finite group assigns equal conditional probability to each sign pattern on its orbit. Zero statistics have no sign and will never be selected. The proof below actually uses only single-coordinate sign symmetry.

## A Gaussian construction

For a row $`X` with known $`N(0,\Sigma)` law and $`\Sigma` positive definite, choose diagonal $`D` with $`0\preceq D\preceq2\Sigma`. Specify the joint Gaussian covariance

$$`\begin{pmatrix} \Sigma&\Sigma-D\\ \Sigma-D&\Sigma \end{pmatrix}.`

The orthogonal sum and difference transform reduces it to the two blocks $`2\Sigma-D` and $`D`. Hence the displayed matrix is positive semidefinite. For distinct indices all four original and synthetic cross-covariances agree. Swapping one pair preserves the joint covariance and therefore the full Gaussian law.

For column-vector rows the conditional construction is

$$`\widetilde X=(I-D\Sigma^{-1})X+\zeta,\qquad \zeta\sim N(0,2D-D\Sigma^{-1}D)`

with independent noise. Multiply out the cross-covariance and the marginal variance to check the formula. A singular noise covariance is allowed. Take $`D=0` and the construction makes perfect copies. Any deterministic flip statistic must then vanish. At the other extreme $`\Sigma=I`, $`D=I` allows independent copies. Power depends on how successfully the synthetic feature can be separated from the original while maintaining the exact symmetry.

For two standardized coordinates correlated by $`\rho`, choosing $`D=dI` requires $`0\le d\le2(1-|\rho|)`. With $`\rho=0.99` the largest admissible $`d` is $`0.02`. The within-pair correlation is then $`0.98`. Weak power on a collinear design may reflect a fundamental feature of the question even for an exactly known feature law.

## A data-dependent threshold

For $`t>0` define $`P(t)=\#\{j:W_j\ge t\}` and $`N(t)=\#\{j:W_j\le-t\}`. To avoid any ambiguity about ties, candidates are distinct positive observed magnitudes. Let $`T` be the smallest candidate with

$$`\frac{1+N(t)}{P(t)\vee1}\le q,`

where $`0<q<1`. If there is no such threshold put $`T=\infty` and report nothing. Otherwise report all $`W_j\ge T`. The extra one is the correction in knockoff+ \[D-K\]. For $`q=0.1` even a list with no negative competitors needs at least ten positive statistics to pass. With one negative statistic it needs at least twenty.

The count of negatives estimates how many nulls might have won by chance. That intuition for a fixed threshold is incomplete because the threshold itself scanned every candidate. To account for selection we derive an aggregate expectation inequality. It will also explain why evidence from separate randomized runs can be combined.

## A proof by changing one sign

For each index let $`T_j` be the threshold computed after replacing $`W_j` by $`|W_j|`. A zero statistic can be ignored. Define

$$`E_j=\frac{p\,\mathbf1_{W_j\ge T}}{1+N(T)}`

with value zero on an empty report. These quantities need only obey the aggregate budget from Chapter 27.

*Theorem 28.2.* Under null sign symmetry,

$$`\sum_{j\in\mathcal H_0}\mathbb E E_j\le p.`

Consequently knockoff+ has FDR at most $`q`.

*Proof.* A positive $`W_j` leaves the threshold unchanged when forced positive. Let $`N_{-j}(t)` count negatives excluding $`j`. With infinite-threshold summands interpreted as zero, the expectation of $`E_j/p` equals

$$`\mathbb E\frac{\mathbf1_{W_j\ge T_j}}{1+N_{-j}(T_j)} =\mathbb E\frac{\mathbf1_{W_j\le -T_j}}{1+N_{-j}(T_j)}`

for each null, since the threshold with forced sign and the denominator on the left are unchanged by flipping $`W_j`.

Fix any outcome and collect the null indices satisfying $`W_j\le-T_j` at finite thresholds into $`J`. If $`i,j\in J` with $`T_i<T_j`, both original statistics are negative with magnitude at least $`T_i`. At threshold $`T_i`, forcing either one positive changes the two counts in exactly the same way. This would make $`T_i` feasible in the construction of $`T_j`, contradicting its minimality. Thus when $`J` is nonempty all its members have one common threshold $`t`.

For every member, $`1+N_{-j}(t)=N(t)`. The sum on the negative side for this outcome is $`|J|/N(t)\le1`. It is zero for empty $`J`. Take expectations and multiply by $`p`. Finally at any selected coordinate $`p/(1+N(T))\ge p/(qR)` by feasibility of the threshold. Apply Theorem 27.4.

This proof keeps the index $`j` in the denominator until its contribution is known. Replacing the adaptive threshold by a fixed one halfway through the proof would lose the main difficulty. The structure is close to the leave-one-out argument used for ordinary step-up testing, but here the comparison is between two signs on the same orbit.

## Repeated runs and approximate symmetry

Generate several knockoff matrices for the same data, possibly with dependent random seeds. For each run use the displayed evidence construction at a prespecified internal level. Average these evidences with deterministic nonnegative weights summing to one and apply e-BH at the desired reporting level. The aggregate guarantee survives averaging. A feature that survives only occasionally can still be selected if it appears on runs with a small negative count. A threshold on raw selection frequencies has a different mathematical form. The e-value argument behind derandomized knockoffs is developed in \[D-DK\].

In applications one often estimates the feature law. To see where errors enter, suppose that for every null the conditional chance of a positive sign given the magnitudes and all other signs is at most $`e^\epsilon` times the chance of a negative sign whenever its magnitude is positive. In the proof, replace the equality of expectations by an upper bound with that factor. The same pathwise sum yields an FDR bound $`q e^\epsilon`. This sufficient condition is strong. A fitted Gaussian covariance close in a convenient matrix norm need not imply it.

Alternatively, if the actual joint law of the full experiment has total variation distance at most $`\eta` from an ideal swap-invariant law with the same designated nulls, expectations of losses in $`[0,1]` differ by at most $`\eta`. This gives $`q+\eta`. For many observations, joint total variation can become large even when each row is well fitted. Featurewise likelihood comparisons and more refined robustness results appear in \[D-Rob\]. In every version the analysis must identify a probability law under which the fitting and swapping operations are justified.

## Exercises on synthetic controls

*Exercise 28.1.* Give an example of a globally exchangeable pair of blocks for which a single-coordinate swap is detectable from second moments.

*Hint.* Use two independent copies of a correlated pair.

*Solution 28.1.* Take within-block covariance $`\rho=1/2` and independent blocks. The covariance of the first and second coordinates in the first block is $`1/2`. After swapping the first pair it is zero. The two-block exchange still preserves the distribution. A statistic based on estimated within-block covariance can distinguish the two mechanisms.

*Exercise 28.2.* With $`q=1/2` and statistics $`5,4,-3,2,1,-0.5`, compute the threshold and the evidence values.

*Hint.* Search from the smallest positive magnitude.

*Solution 28.2.* At $`0.5` the ratio is $`3/4`. At one it is $`2/4=1/2`, so $`T=1`. The four positive statistics receive $`6/2=3` each, and the others zero. At rank four the e-BH threshold is $`6/((1/2)4)=3`, which admits these four.

*Exercise 28.3.* Why is a scalar $`D=dI` with $`d>0` impossible for a singular feature covariance in the Gaussian construction?

*Hint.* Test the positive semidefinite inequality in a null direction.

*Solution 28.3.* For a unit null vector $`u`, $`u^\top(2\Sigma-dI)u=-d<0`. The sum block would have a negative variance. A nonconstant diagonal can be possible only if it vanishes on the support of every null direction, as follows by the same argument with $`u^\top D u`.

*Exercise 28.4.* Suppose an analyst chooses the run with the largest number of discoveries from $`B` runs. Give a valid, possibly conservative correction at the evidence level.

*Hint.* Dominate the chosen evidence coordinatewise by a sum.

*Solution 28.4.* Divide the chosen evidence vector by $`B`. Each coordinate is then at most the ordinary average of that coordinate over all runs. The aggregate expected null sum is at most $`p`. Apply e-BH to the corrected vector. This proof makes no assumptions about the selection mechanism or dependence of the runs.

*Exercise 28.5.* If all true-null signs are independent fair coins conditional on the magnitudes and nonnull statistics, show that the probability of the event that the first $`k` nonzero nulls in decreasing order of magnitude are all positive is $`2^{-k}` when at least $`k` exist.

*Hint.* Resolve ties by an ordering fixed before seeing the signs.

*Solution 28.5.* The ordering and eligibility are fixed under the conditioning. The designated signs then have the product fair-coin law. Multiplication gives the probability stated, which is unchanged on averaging over configurations with at least $`k` such nulls. Ordering tied nulls by their signs would invalidate the calculation.

# 29. Learning a nuisance without losing a standard error

Suppose observations include an outcome $`Y`, a scalar exposure $`D` and thousands of features $`X`. The features help predict both $`Y` and $`D`. A regression trained to minimize squared prediction error can give an excellent fit while assigning a badly biased coefficient to $`D`. If most of the exposure is predictable from the other features, a penalized algorithm can trade its coefficient against many small adjustments without paying much prediction loss.

This chapter constructs a score for which the first-order errors of two fitted regressions have mean zero. The remaining mean error is a product. Its size, the fluctuation around it and the scaling of the score are three different problems. The method is a setting of double or debiased machine learning \[D-DML\]. We give sufficient assumptions under which the limiting calculation can be proved directly.

## The target and its information

Assume independent identically distributed observations and the partially linear model

$$`Y=\theta_0D+g_0(X)+U,\qquad \mathbb E[U\mid D,X]=0.`

Write $`m_0(X)=\mathbb E[D\mid X]`, $`\ell_0(X)=\mathbb E[Y\mid X]` and $`V=D-m_0(X)`. Then

$$`Y-\ell_0(X)=\theta_0 V+U,\qquad J=\mathbb E V^2.`

Provided $`J>0` and the moments exist, the ratio of $`\mathbb E[V(Y-\ell_0)]` to $`J` identifies the slope. With $`J=0` one can absorb any change of slope into the nuisance function. Even with positive $`J`, values near zero inflate uncertainty. One may read the ratio as a partial linear projection when the conditional mean model is wrong, but the conditions on the residual and the variance analysis then deserve a fresh check. Interpreting the slope as a causal effect requires substantive assumptions on how the exposure was assigned and which variables are admissible controls.

To see the role of $`J`, imagine the regressions are known and $`\mathbb E[U^2\mid D,X]=\sigma^2`. The score $`VU` has variance $`\sigma^2J`. Linearizing the slope gives asymptotic variance $`\sigma^2/J` on the square-root sample scale. A feature set that nearly determines $`D` may improve exposure prediction yet leave little information for estimating its partial slope.

## Orthogonality calculated exactly

Use the score

$$`\psi(W;\theta,m,\ell) =(D-m(X))\{Y-\ell(X)-\theta(D-m(X))\}`

for $`W=(Y,D,X)`. Write $`h=m-m_0`, $`k=\ell-\ell_0` and $`a=k-\theta_0 h`. Then at the true slope

$$`\psi(W;\theta_0,m,\ell)=VU-hU-Va+ha.`

For fixed functions the first three terms have expectation zero, using the conditional mean assumptions. Thus the population discrepancy is $`\mathbb E[ha]` and

$$`|\mathbb E\psi|\le\|h\|_{L^2} \left(\|k\|_{L^2}+|\theta_0|\|h\|_{L^2}\right).`

Here the norm integrates over a new draw of $`X`. Moving from the true regressions in a fixed direction by a factor $`t` multiplies the discrepancy by $`t^2`. The derivative at zero vanishes. This is Neyman orthogonality for the nuisance directions. The derivative in the slope is $`-J` at the truth and must remain nonzero.

A common mistake is to require only a product involving the two fitted prediction errors. Setting $`k=0` leaves $`-\theta_0\mathbb E h^2`. Perfect knowledge of the conditional outcome mean does not erase the second use of the estimated exposure regression. Another formulation uses $`g_0` directly and the score $`(D-m)(Y-\theta D-g)`. Its mean remainder at $`\theta_0` is $`\mathbb E[(m-m_0)(g-g_0)]`. It has a different nuisance target and a different empirical denominator. One must use the rate condition of the implemented score.

## Holding out observations without discarding them

Partition the indices independently of the observations into a fixed number $`K\ge2` of folds whose fractions stay bounded away from zero. For fold $`b` train both regressions on the complement. This includes tuning, imputation and any supervised feature selection. For $`i` in that fold define $`\widehat V_i=D_i-\widehat m_b(X_i)` and $`\widehat L_i=Y_i-\widehat\ell_b(X_i)`. Pool the out-of-fold residuals and set

$$`\widehat J=\frac1n\sum_i\widehat V_i^2,\qquad \widehat\theta= \frac{\sum_i\widehat V_i\widehat L_i}{n\widehat J}.`

When the denominator is zero declare failure. In the theorem below this event has probability tending to zero. The pooled estimate weights the slopes from separate folds in proportion to their residual exposure sums of squares. An unweighted mean of fold slopes can differ in small samples.

The data are reused across folds. Conditional on the training observations for one fold, its validation observations are independent and the fitted functions fixed. Conditioning jointly on every fitted function could reveal much of every validation observation. We will prove a bound separately in each fold, then use the fixed number of folds to sum the bounds. No independence between the fitted functions is required.

## A proof on the square-root scale

*Theorem 29.1.* Suppose $`J>0`, $`\mathbb E[V^2\mid X]` and $`\mathbb E[U^2\mid X]` are bounded by a constant, and $`0<\Omega=\mathbb E[V^2U^2]<\infty`. In each fold let $`h_b,k_b,a_b` be the errors just defined. Assume their $`L^2` norms converge in probability to zero and

$$`\sqrt n\,\|h_b\|_{L^2}\|a_b\|_{L^2}\longrightarrow0 \quad\text{in probability}.`

Then $`\widehat J\to J` in probability and

$$`\sqrt n(\widehat\theta-\theta_0) =\frac{1}{J\sqrt n}\sum_i V_i U_i+o_{\Pr}(1) \ \Longrightarrow\ N(0,\Omega/J^2).`

*Proof.* In one validation fold, condition on its training data. The conditional expectation of the average of $`h_b(X_i)^2` is its squared population norm. Conditional Markov gives convergence of this average to zero in probability. To justify the passage from random bounds to unconditional statements, split according to whether the norm squared exceeds $`\varepsilon\eta`. The probability of exceeding $`\varepsilon` in the empirical average is bounded by the probability of that exceptional event plus $`\eta`. Take the limit in $`n` and then let $`\eta` decrease to zero. Summing over the fixed folds gives the pooled result. Empirical Cauchy–Schwarz controls the cross term with $`V`, and the law of large numbers for $`V^2` proves consistency of $`\widehat J`.

The exact slope identity gives

$$`\widehat J\sqrt n(\widehat\theta-\theta_0) =n^{-1/2}\sum_i\widehat V_i (\widehat L_i-\theta_0\widehat V_i).`

Expand the summand. In one fold the terms $`h_b U` have conditional mean zero and the variance of their sum divided by $`\sqrt n` is at most $`C\|h_b\|_{L^2}^2`. The terms $`Va_b` obey the analogous bound. Conditional Chebyshev and the preceding exceptional-event argument make both negligible. For the product term the conditional expected sum of absolute values divided by $`\sqrt n` is bounded by $`\sqrt n\|h_b\|_{L^2}\|a_b\|_{L^2}` using Cauchy–Schwarz. Conditional Markov suffices even without fourth moments of the fitted functions. Sum the fold contributions. The ordinary independent scalar central limit theorem applies to the remaining $`V_iU_i`. Divide by the consistent denominator.

This calculation gives pointwise asymptotic normality under an explicit data law. Uniform coverage over a growing family of distributions requires uniform control of the remainders, the denominator and the normal approximation. The distinction is material when the number of candidate learners or targets grows.

## Studentization and what the rates require

Form $`\widehat\psi_i=\widehat V_i(\widehat L_i-\widehat\theta\widehat V_i)` and $`\widehat\Omega=n^{-1}\sum_i\widehat\psi_i^2`. A sufficient additional condition for consistency of this variance estimator is bounded fourth moments of $`U,V` together with $`\|h_b\|_{L^4}+\|a_b\|_{L^4}=o_{\Pr}(1)` in every fold. Indeed the empirical fourth moments of the errors vanish by the same conditional Markov argument. For the score difference use

$$`\widehat\psi_i-V_iU_i=-h_b U_i-V_i a_b+h_ba_b -(\widehat\theta-\theta_0)\widehat V_i^2.`

Each of the first three terms has vanishing empirical squared norm by Cauchy–Schwarz on squared factors. The fourth does too because the empirical fourth moment of $`\widehat V` is bounded in probability and the slope is consistent. The reverse triangle inequality for empirical norms and the law of large numbers for $`V^2U^2` finish the argument. The resulting standard error is $`\sqrt{\widehat\Omega/n}/\widehat J`.

For sparse linear nuisance regressions suppose both prediction errors are of order $`\sqrt{s\log(ep)/n}` in population norm. The sufficient product condition becomes $`s\log(ep)=o(\sqrt n)`. This substitution presumes a prediction theorem for new observations. A bound only on the training design needs a generalization argument. If one error has rate $`n^{-1/3}` and the other relevant error has rate $`n^{-1/5}`, their exponents add to more than one half. Equal rates exactly at $`n^{-1/4}` need not suffice. Chapter 32 exhibits the boundary bias in a controlled experiment.

*Figure 29. How quickly the residual bias disappears.*

The noiseless contribution $`\sqrt n\,h^2` stays constant when $`h=n^{-1/4}` and declines as $`n^{-1/6}` when $`h=n^{-1/3}`. The points use the sample sizes of Experiment three. The sign of the actual displacement also depends on the slope and the second nuisance error.

## Exercises on nuisance fitting

*Exercise 29.1.* Let $`h=c n^{-1/4}` be constant and $`k=0`. Find the limiting mean displacement of the normalized slope under the conditions of Theorem 29.1 apart from the product rate.

*Hint.* Keep the product term in the expansion.

*Solution 29.1.* The product equals $`-\theta_0c^2/\sqrt n` per observation. The two centered errors are negligible as before and the denominator still converges to $`J`. The limiting displacement is $`-\theta_0 c^2/J`. At the boundary a fixed centering error can survive studentization.

*Exercise 29.2.* Give a fitted nuisance with zero population error conditional on training and severe error on the training observations themselves.

*Hint.* Use a nonatomic feature law and memorize finitely many observations.

*Solution 29.2.* Start with the true $`m_0` and replace its values at the observed feature points by their observed exposures. A new feature equals one of those points with probability zero. On the training sample every estimated exposure residual vanishes, making the slope undefined. A held-out fold with distinct new feature values avoids this construction.

*Exercise 29.3.* For the score using $`g` directly, derive the empirical slope and its limiting denominator.

*Hint.* Expand the moment equation before solving.

*Solution 29.3.* The numerator is the sum of $`(D_i-\widehat m_i)(Y_i-\widehat g_i)` and the denominator the sum of $`(D_i-\widehat m_i)D_i`. After division by $`n` the latter tends to $`\mathbb E VD=J` under finite second moments and consistent cross-fitted $`m`, because $`\mathbb E[V m_0(X)]=0`. It need not be positive in every finite sample.

*Exercise 29.4.* Give the effective number of observations in the homoskedastic oracle variance when $`D` has variance one and $`m_0` explains 96 percent of that variance.

*Hint.* Use the law of total variance.

*Solution 29.4.* Here $`J=0.04`. The leading variance is $`\sigma^2/(0.04n)`, the same as that of an exposure with residual variance one observed $`0.04n` times. The standard error is multiplied by five relative to the latter design at the same sample size.

*Exercise 29.5.* Suppose $`K` grows with $`n`. Explain why a proof of negligibility for each fixed fold does not justify the pooled theorem.

*Hint.* Consider the exceptional-event probabilities of the training procedures.

*Solution 29.5.* A failure probability $`1/K` for each learner tends to zero but a union bound permits a constant probability of at least one failure. If a failure produces an arbitrarily large score contribution, its small fold weight does not protect the sum. One needs quantitative rates that survive aggregation or an argument exploiting stability or dependence across the learners.

# 30. Predicting a new response

An interval for a conditional mean can shrink toward a point as the sample grows. An interval intended to contain the next observation must also cover the noise in that observation. A third object, an interval for a coefficient of a selected predictor, need not cover either quantity. The distinction becomes particularly sharp for flexible algorithms trained with more features than observations. One can sometimes give a finite-sample prediction guarantee even when the fitted coefficients have no useful interpretation.

This chapter develops the guarantee by conditioning on a bag of scores. The rank argument is short enough to invite overinterpretation. We will use it to establish precisely which randomness is averaged, how ties enter, and what change is needed when the test population differs from the calibration population.

## The held-out rank

Fit any measurable prediction function $`\widehat f` using a training sample. Freeze it. Take $`m` calibration pairs and one future pair exchangeable conditional on the training sample. Write $`S_i=|Y_i-\widehat f(X_i)|` for their scores. For a desired miscoverage $`\alpha\in(0,1)` let

$$`k=\lceil (m+1)(1-\alpha)\rceil.`

The radius $`Q` is the $`k`th smallest calibration score, with $`Q=\infty` when $`k=m+1`. Report the interval centered at $`\widehat f(x)` with radius $`Q`. This is the split conformal construction \[D-Split\].

*Theorem 30.1.* Conditional on the training data, the probability that the future response belongs to the reported interval is at least $`1-\alpha`. With no ties it is exactly $`k/(m+1)`.

*Proof.* Break ties by independent continuous auxiliary uniforms and order the pairs consisting of score and tie breaker. Exchangeability makes the future rank uniform on $`1,\ldots,m+1`. If the rank is at most $`k`, the future score cannot exceed the $`k`th calibration score. If the scores are distinct the event is equivalent. When $`k=m+1` both assertions are immediate.

The extra position in the ceiling is essential. With $`m=9` and nominal coverage $`0.9`, $`k=9` and the calibration maximum suffices. At nominal coverage $`0.95` one must use the infinite radius under this prescription. When the predictor is inaccurate the method can be statistically valid and practically useless. The role of high-dimensional learning is to make the scores small or to make their distribution less heterogeneous across the feature space.

## Designing a score

Suppose training produces a positive scale estimate $`\widehat s(x)`. Use scores $`|Y_i-\widehat f(X_i)|/\widehat s(X_i)` and multiply the calibrated quantile by $`\widehat s(x)` at prediction time. The rank proof still applies with a common score function. To avoid a division by zero, impose a positive floor selected in training. For independent identically distributed pairs in the model $`Y=f(X)+s(X)Z` with $`Z` independent of $`X`, the oracle choices make the scores distributed as $`|Z|` in every group. Then the conditional-on-feature coverage averaged over calibration is constant. This extra conclusion uses both the noise model and independence across pairs.

*Counterexample.* Take independent uniform variables $`U_1,U_2` on $`[0,1]` and independent fair signs $`\varepsilon_1,\varepsilon_2`, also independent of the uniforms. Define $`X_1=U_2`, $`X_2=U_1` and $`Y_i=\varepsilon_i U_i`. The two pairs are exchangeable and each response is independent of its own feature. With fitted center zero, scale one, one calibration observation and nominal coverage one half, the radius is $`U_1`. Given the future feature $`X_2=x`, coverage is $`\Pr(U_2\le x)=x`. Marginal coverage is still one half. The test feature has revealed the calibration score.

One can instead fit lower and upper quantile functions $`l(x),u(x)` and use $`S(x,y)=\max\{l(x)-y,y-u(x)\}`. Solving $`S(x,y)\le Q` returns $`[l(x)-Q,u(x)+Q]` with the empty-set convention if endpoints cross. The score can be negative and a conservative initial band can shrink. The general rank argument only needs an ordering of scores. It never used nonnegativity.

A search over many score functions using the same calibration pairs is another selection problem. If each function separately has marginal miscoverage at most $`\alpha`, a union bound for $`M` functions gives an upper bound $`M\alpha` for the error of the selected one. Sharper protection can come from selecting on a separate validation set and reserving fresh calibration data. A model with millions of fitted parameters can be harmless once frozen, while a single choice between two models using the wrong sample can matter.

## Two distinct conditioning questions

For independent and identically distributed continuous scores with distribution function $`F` conditional on the training data, freeze the calibration scores as well. The realized probability of covering the next observation is $`F(Q)`. For $`k\le m` its conditional distribution over calibration samples is

$$`F(Q)\sim\operatorname{Beta}(k,m+1-k).`

Transforming the calibration scores to uniforms proves this by the order-statistic density. Equivalently $`\Pr(F(Q)<u)=\Pr\{\operatorname{Binomial}(m,u)\ge k\}`. At $`m=9`, $`k=9`, the mean is $`0.9` but the chance that the actual deployed coverage falls below $`0.8` is $`0.8^9`, about $`0.134`. To require a high-probability lower bound on deployed coverage, use the binomial tail to choose a more conservative rank or collect more observations.

Now condition on the future feature vector instead. A region carrying mass $`\alpha` can bear essentially all misses while the marginal guarantee stays true. One elementary illustration uses a binary group and an oracle center zero. In one group every response is zero and in the other its magnitude is one. If the rare group has mass strictly below $`\alpha`, the population quantile is zero. As calibration size increases the interval degenerates to zero with probability tending to one. The rare group's coverage tends to zero even as the overall coverage exceeds its target.

For a partition fixed in training, calibrate separately inside each cell. Given the group assignments, independent observations in each cell follow the corresponding conditional law. The rank proof works at the random within-cell sample size and gives a guarantee for the future group. Empty cells require an unrestricted set under this recipe. The price of conditioning becomes visible as the partition gets finer. Distribution-free conditioning over much richer collections has substantive limitations \[D-Cond\].

## A weighted rank lemma

*Lemma 30.2.* Fix scores $`s_i` and nonnegative weights $`w_i` with positive total $`W`. Select an index $`J` with probabilities $`w_i/W`. Define

$$`P_j=W^{-1}\sum_{i:s_i\ge s_j}w_i.`

Then $`\Pr(P_J\le\alpha)\le\alpha` for every $`\alpha\in[0,1]`.

*Proof.* If no index has $`P_j\le\alpha` the claim is trivial. Otherwise choose a smallest score among the indices satisfying this inequality. All failing indices lie in its upper tail, whose total mass is at most $`\alpha W`. Divide by $`W`. Ties count in full. The proof is checked for arbitrary rational arrays and mixtures of bags in Chapter 37.

Under covariate shift, suppose that conditional on the training data, the calibration pairs are independent draws from $`P` and the independent test pair has law $`Q` with the same conditional response law. Assume $`Q_X` is absolutely continuous with respect to $`P_X` and the density ratio $`w=dQ_X/dP_X` is known. Given an unordered bag of all $`m+1` pairs, the test position has probability proportional to $`w(X_i)`. One rigorous construction permutes the pairs uniformly at random. Relative to an all-$`P` product sample with an independent uniform distinguished position, the joint density conditional on that position is $`w(X_i)`. Bayes' rule gives the stated weights even when equal observations appear in several positions. The denominator is positive almost surely under the sampling experiment.

At a proposed pair $`(x,y)`, include its weight in its own upper tail. Retain the candidate when

$$`\frac{w(x)+\sum_{i=1}^m w(X_i) \mathbf 1_{S_i\ge S(x,y)}}{w(x)+\sum_{i=1}^m w(X_i)} >\alpha.`

Applied to the true future pair, the lemma gives coverage at least $`1-\alpha`. This is the weighted-rank mechanism behind \[D-Shift\]. If the candidate alone has weight above an $`\alpha` fraction of the total, every response is retained. A test observation in an underrepresented region can therefore force a vacuous prediction set. With estimated weights one needs an error analysis or a revised guarantee. A model trained on separate data does not make a misspecified density ratio exact.

## From miscoverage to monotone loss

Consider exchangeable loss curves $`L_i(t)` on a common finite ordered grid, each nonincreasing and bounded between zero and $`B`. Suppose the largest grid point gives zero loss and $`B/(m+1)\le\alpha`. Choose the smallest $`t` such that

$$`\frac{B+\sum_{i=1}^m L_i(t)}{m+1}\le\alpha.`

Call it $`\widehat t`. For a proof-only comparison let $`t_*` be the smallest grid point making the actual average of all $`m+1` losses at most $`\alpha`. At every point the observable corrected average dominates that full average. Consequently $`\widehat t\ge t_*` and $`L_{m+1}(\widehat t)\le L_{m+1}(t_*)`. By permutation symmetry the expectation of the latter equals the expected full average at $`t_*`, at most $`\alpha`. This finite-grid form of conformal risk control \[D-Risk\] avoids any continuity assumptions. A risk guarantee on a bounded loss still leaves the distribution of the realized loss to be understood.

*Figure 30. One radius for two noise scales.*

The ordinate gives conditional coverage of a symmetric fixed radius in the two normal groups from Experiment four. The marked radius is the observed median pooled radius. The group curves are population calculations and have no Monte Carlo noise.

## Exercises on coverage

*Exercise 30.1.* With $`m=99` and no ties, compare the coverage obtained using the empirical 95th order statistic to that obtained using the 94th. Find the variance of the deployed coverage for the former under independent continuous scores.

*Hint.* Count all hundred possible positions.

*Solution 30.1.* The two coverages are $`0.95` and $`0.94`. The first realized coverage has a beta law with parameters $`95,5` and variance $`95\cdot5/(100^2\cdot101)`. Coverage averaged over calibration thus conceals fluctuations of order two percentage points.

*Exercise 30.2.* Let the calibration scores be $`1,2,2,4` with weights $`1,2,1,1`. At $`\alpha=0.3` and test weight one determine the acceptance condition on a test score $`s`.

*Hint.* The denominator includes the test weight.

*Solution 30.2.* The denominator is six. Acceptance requires numerator strictly above $`1.8`. For $`s>4` only the candidate contributes, giving one. For $`s=4` the numerator is two and it only grows as $`s` decreases. Thus all scores at most four are accepted.

*Exercise 30.3.* Suppose an estimated conditional law for the distinguished position differs from its true probabilities by total variation at most $`\eta` for every bag. Give a coverage guarantee using the estimated weights.

*Hint.* The failing subset is fixed once the bag and weight rule are fixed.

*Solution 30.3.* Assume the estimated weights are calculated symmetrically from the bag or fixed externally. The lemma bounds the estimated mass of the failing set by $`\alpha`. Its true mass is at most $`\alpha+\eta`. Average over bags to obtain coverage at least $`1-\alpha-\eta`. A random conditional discrepancy can be replaced by its expectation.

*Exercise 30.4.* Give a failure example for the rank construction in which every calibration score omits the response of the point it assesses, yet the test score has a very different distribution.

*Hint.* Use unequal training sizes.

*Solution 30.4.* Take all responses equal to one. Define an algorithm predicting one when trained on $`m-1` examples and zero when trained on $`m` examples. Leave-one-out calibration scores are all zero while the absolute residual for the full-sample predictor is one. With a finite zero radius coverage is zero. Omitting an observation from its own training set does not by itself give an exchangeable score array.

*Exercise 30.5.* In the finite-grid risk proof identify the exact use of monotonicity and show why symmetry alone is insufficient for that step.

*Hint.* Compare two ordered tuning values on one loss curve.

*Solution 30.5.* Domination of corrected over true averages orders the two minimal acceptable tuning values. Turning that order into an inequality between the two test losses uses nonincrease of the individual curve. A curve that jumps from zero to $`B` at the larger tuning value reverses the required inequality. Permuting observations leaves that possibility intact.

# 31. Using predictions as auxiliary data

A survey has features for hundreds of thousands of cases. Only a small random sample has the expensive label of interest. A prediction system can produce a label for every case in minutes. Averaging these predictions to many decimal places may estimate the wrong population mean with great precision. Yet throwing them away wastes information. The question is how to use the predictions while retaining the measured outcomes as the source of identification.

We first solve the problem for one mean. We then examine simultaneous estimation of many means and the risk of choosing the best auxiliary predictor from a large collection. The basic estimators belong to the prediction-powered inference framework \[D-PPI\]. The geometry of the variance calculation is also that of a control variate whose population mean has to be estimated.

## Subtract a bias measured in the right population

Let $`(X_i,Y_i)` for $`i=1,\ldots,n` be independent copies from a target law. An independent sample $`\widetilde X_j`, $`j=1,\ldots,N`, follows its feature marginal. A prediction rule $`f` has been fixed externally or trained on separate data. Write $`F=f(X)`, $`\mu=\mathbb E Y`, and use bars with subscripts to distinguish the samples. For a fixed real $`t` put

$$`\widehat\mu_t=\bar Y_n+t(\bar F_N-\bar F_n) =\overline{(Y-tF)}_n+t\bar F_N.`

The correction has mean zero. In particular $`t=1` averages predictions on the large sample and adds the average observed residual from the small sample. The predictor can be biased at every feature value. What is needed for unbiasedness is equality of its two expected sample means. A common feature law is a sufficient condition. The formula also shows that the large-sample average must be computed on observations correctly distinguished from the ones in the residual average when using the independence variance below.

A shift of feature populations by itself can break the method. If the labeled sample has law $`P`, the unlabeled sample has law $`Q`, and the target is $`\mathbb E_P Y`, then the bias is $`t(\mathbb E_Q F-\mathbb E_P F)`. With fixed nonzero shift an interval whose width tends to zero can have coverage tending to zero. A more accurate variance calculation cannot repair this centering problem. A known density ratio may allow reweighting, at the cost of a new variance term and a support condition.

## How much should a prediction count?

Let $`v=\operatorname{Var}(F)>0`, $`c=\operatorname{Cov}(Y,F)`, $`u=\operatorname{Var}(Y)` and $`\rho=n/N`. Independence of the two samples yields

$$`n\operatorname{Var}(\widehat\mu_t) =u-2ct+(1+\rho)vt^2.`

*Proposition 31.1.* The minimum over real $`t` occurs at $`t_*=c/((1+\rho)v)`, and the excess scaled variance equals $`(1+\rho)v(t-t_*)^2`. For $`u>0` the minimum divided by $`u` equals

$$`1-\frac{\operatorname{Corr}(Y,F)^2}{1+\rho}.`

*Proof.* Complete the square in $`t`. The covariance inequality bounds $`c^2` by $`uv`, so the minimum is nonnegative and at least $`u\rho/(1+\rho)`.

For a perfect predictor $`F=Y`, the optimal estimator pools the two samples, giving the usual variance $`u/(n+N)`. For an uncorrelated predictor the optimum is to discard it. For a negatively correlated predictor a negative weight may recover the same gain as flipping the predictor and using a positive weight. A requirement that the coefficient lie in $`[0,1]` changes the solution by projection onto that interval. The unrestricted solution is useful even when the word prediction would suggest only positive weights.

Take unit variances and correlation $`0.8` with $`N=9n`. The unrestricted coefficient is $`0.72`. The scaled variance is $`0.424`, compared with $`1` for the labeled mean and $`0.5111` for unit weight. If the correlation is $`-0.8` instead, the unit-weight variance becomes $`3.7111`. A large unlabeled sample is valuable only through information carried by its relationship with the labeled outcomes.

## Learning the weight

Suppose $`n,N\to\infty` with $`n/N\to\rho_0<\infty`, and the joint distribution of $`(Y,F)` is fixed with finite second moments. Estimate $`c,v` by their labeled sample versions and substitute them into the formula for $`t_*`. Assign weight zero if the sample variance is zero. Consistency gives $`\widehat t-t_*=o_{\Pr}(1)`, with the deterministic optimum evaluated at the actual sample ratio. Even reusing the labeled sample to estimate the scalar coefficient causes no first-order cost, since

$$`\sqrt n(\widehat\mu_{\widehat t}-\widehat\mu_{t_*}) =(\widehat t-t_*)\sqrt n(\bar F_N-\bar F_n) =o_{\Pr}(1).`

The second factor has bounded second moment. The product argument needs no independence between the factors and does not prove exact unbiasedness of the plug-in estimator. The independent-sample central limit theorem, with the unlabeled fluctuation negligible when $`\rho_0=0`, gives a normal limit with the variance of Proposition 31.1 at $`\rho_0`. Assume this limit is positive for studentization. A consistent estimate of the variance of the mean is

$$`s_n^2(Y-\widehat tF)/n+\widehat t^2s_N^2(F)/N.`

Expand the first sample variance as a quadratic in the fitted weight and use the law of large numbers. Efficient tuning and extensions beyond a single mean are developed in \[D-Plus\]. More general moment constraints can be combined by empirical likelihood \[D-EL\]. The scalar argument here does not by itself justify optimization over a growing collection of parameters.

## Many candidate auxiliary variables

Let $`F` now denote a vector of $`d` auxiliary predictions with covariance $`V` and cross-covariance $`c=\mathbb E[(F-\mathbb E F)(Y-\mu)]`. For a fixed vector $`t`, the correction is $`t^\top(\bar F_N-\bar F_n)`. Its scaled variance is $`u-2t^\top c+(1+\rho)t^\top Vt`. A minimizer satisfies $`(1+\rho)Vt_*=c`. If $`V` is singular, every null direction of $`V` gives a constant centered linear combination equal to zero almost surely and is orthogonal to $`c`. Hence the system remains solvable. Any two solutions differ only in an irrelevant direction.

For a plug-in solution Hölder's inequality gives

$$`\sqrt n|\widehat\mu_{\widehat t}-\widehat\mu_{t_*}| \le \|\widehat t-t_*\|_1 \sqrt n\|\bar F_N-\bar F_n\|_\infty.`

With uniformly subgaussian coordinates and bounded sample ratio the second factor is $`O_{\Pr}(\sqrt{\log(ed)})` by a union bound. A sufficient condition on the first is $`o_{\Pr}(1/\sqrt{\log(ed)})`. In a sparse regression model, a coefficient error of order $`s\sqrt{\log(ed)/n}` gives the familiar condition $`s\log(ed)=o(\sqrt n)`. Check that the chosen sparse target is the auxiliary projection coefficient, including the sample-ratio factor. A good predictor selected by apparent labeled correlation can violate the bound when $`d` is enormous.

Alternatively, use an independent training block to learn $`t`. Conditional on this block, the excess scaled variance is exactly $`(1+\rho)(\widehat t-t_*)^\top V(\widehat t-t_*)`. Prediction consistency is now enough for this variance difference to vanish. The training observations have a price. A comparison with a method using all labels must include the change of $`n` in both the leading variance and the optimum.

## Simultaneous reporting of many targets

Suppose the labels are vectors of $`p` bounded targets and each has an auxiliary prediction with a weight fixed before seeing either sample. Write $`A_{ij}=Y_{ij}-t_j F_{ij}` and $`B_{lj}=t_j\widetilde F_{lj}`. Suppose the ranges of these variables have known lengths at most $`a_j` and $`b_j`. Within-row dependence is unrestricted. For a fixed coordinate the moment generating function argument behind Hoeffding's inequality bounds the tail of the centered estimator by

$$`2\exp\left(\frac{-2x^2}{a_j^2/n+b_j^2/N}\right).`

Indeed the labeled terms in the average contribute a sum of squared range lengths $`a_j^2/n`, and the independent unlabeled terms contribute $`b_j^2/N`. A union bound gives simultaneous half-widths

$$`r_j=\sqrt{\frac12(a_j^2/n+b_j^2/N)\log(2p/\alpha)}.`

Zero ranges give zero error directly. This conservative calculation gives finite-sample protection without modeling coordinate dependence. If the predictions have small variance but the certified ranges are large, the widths may show little benefit. For a sharper approximation, stack the centered contributions into one array of independent vectors and consider Chapter 25. Account for both sample sizes, possible unequal variances and any estimated weights before applying a maximum theorem.

*Figure 31. Tuning the prediction weight.*

With unit marginal variances, correlation $`0.8` and nine unlabeled observations per labeled case, the scaled variance reaches its minimum at $`t=0.72`. The horizontal line gives the variance of the uncorrected estimator. A large positive coefficient can give away the whole gain.

## Exercises on auxiliary information

*Exercise 31.1.* Replace $`F` by $`a+bF` with $`b\ne0`. Track the optimal coefficient and the corrected estimator.

*Hint.* The difference of the two means removes the intercept.

*Solution 31.1.* The covariance is multiplied by $`b` and the variance by $`b^2`. Thus the optimal coefficient is divided by $`b`. The mean difference is multiplied by $`b`, leaving the optimum estimator unchanged sample by sample. The same property holds for a plug-in coefficient using sample covariance and variance with the same convention.

*Exercise 31.2.* Let the labeled observations also be included in the large feature average. There are $`N` additional independent unlabeled observations. Express the resulting estimator in the independent-sample notation.

*Hint.* Decompose the combined feature average into two averages.

*Solution 31.2.* The combined difference is $`N/(N+n)` times $`\bar F_N-\bar F_n`. A coefficient $`t` on the combined difference is equivalent to the earlier coefficient $`tN/(N+n)`. Its optimal value on the combined scale is $`c/v`. Plugging the combined sample size into the independent formula would double-count information.

*Exercise 31.3.* With unit marginal variances find the correlation for which the unit-weight correction starts improving on the labeled mean. What if $`N=n`?

*Hint.* Compare the two variances directly.

*Solution 31.3.* Improvement requires $`2c>1+n/N`. At equal sizes this requires $`c>1`, which is impossible. Equality is possible for perfect positive correlation. A tuned weight can still improve on the labeled mean for every nonzero correlation.

*Exercise 31.4.* Fix the weight and let $`A` and $`B` denote the positive variances of the residual and weighted prediction. A label costs $`c_L` and an auxiliary observation costs $`c_U`. Under a continuous cost constraint $`c_L n+c_U N=C`, find the optimal ratio $`N/n`.

*Hint.* Equate reduction in variance per additional unit of cost.

*Solution 31.4.* With variance $`A/n+B/N`, stationarity gives $`A/(c_L n^2)=B/(c_U N^2)`. Thus $`N/n=\sqrt{B c_L/(A c_U)}`. The objective is strictly convex on positive sizes. When the optimal weight also depends on the sizes one must optimize them jointly or re-evaluate the objective along the weight optimum.

*Exercise 31.5.* Suppose $`Y` is a fair sign and $`d` independent auxiliary features are fair signs independent of $`Y`. Compute the chance that some auxiliary feature agrees with every labeled observation by accident.

*Hint.* Condition on the full response vector.

*Solution 31.5.* Each column matches with probability $`2^{-n}` independently conditional on the responses. The probability of at least one match is $`1-(1-2^{-n})^d`. At $`d=2^n` it approaches $`1-e^{-1}`. An exact match on the labeled sample can thus coexist with zero population correlation.

# 32. Five attempts to break a guarantee

A numerical study of a statistical procedure should have an outcome that would make its author suspicious of the implementation. In this chapter the tests include an exactly computable error probability, a dependence structure designed to defeat an independence argument, and a vanishing regression error that leaves a nonvanishing bias. Each experiment has a control calculation. The runs are intentionally small enough to reproduce on an ordinary workstation.

The companion file experiments.py implements the designs using Python 3.12 and NumPy 2.6.0. The file results.json records the reference run. Running the program without arguments prints fresh results. The --check option compares the reported quantities with the record. Five independent pseudorandom streams are initialized separately with PCG64 seeds 1501 through 1505 in the order below. Each experiment has $`B=2000` replications. The code uses shared draws within several comparisons, so differences between methods should be assessed as paired differences.

For a measurement $`Z_b` from replication $`b`, the reported mean is $`\bar Z` and its estimated Monte Carlo standard error is

$$`\left(\frac{\sum_b(Z_b-\bar Z)^2}{B(B-1)}\right)^{1/2}.`

These standard errors describe the precision of the experimental summaries. They do not measure uncertainty of a regression coefficient on an individual dataset. A zero empirical standard error for a binary event with no observed occurrences requires particular caution. Only a mathematical argument can identify a structural zero.

## Experiment one. A selected coordinate

Draw fifty independent standard normals and let $`M,L` be the largest and second largest absolute values. Under this global null every selected mean is zero. The naive interval covers if $`M\le z_{0.975}`. The simultaneous Bonferroni interval covers if $`2\bar\Phi(M)\ge0.05/50`. The conditional interval of Chapter 26, conditioning also on the winning sign, covers if $`\bar\Phi(M)/\bar\Phi(L)` lies between $`0.025` and $`0.975`. For comparison an independent second measurement of the selected coordinate is tested against the ordinary critical value. It can be generated as a single independent standard normal under this null.

The naive coverage was $`0.0870` with standard error $`0.0063`, against the prediction $`0.95^{50}=0.07694` to five decimal places. The Bonferroni coverage was $`0.9520` with standard error $`0.0048`, close to its exact independent-coordinate value $`0.999^{50}=0.95121`. The conditional and independent second measurements gave $`0.9455` and $`0.9465`, each with standard error about $`0.005`. All three corrections appear well calibrated in this experiment. The interval constructions differ substantially in what they condition on, and an independent second measurement has an additional data cost.

An implementation of the conditional calculation that used the third largest observation as its lower endpoint would omit a surviving competitor. A stronger check than global coverage is to plot conditional coverage against the runner-up value. The conditional pivot should be uniform within every prespecified runner-up bin under this model. With only two thousand replications, fine bins make this check noisy. Prespecifying a small number of bins keeps the diagnostic interpretable.

## Experiment two. A dependence construction

Use $`p=20`, $`q=0.1`, and all nulls true. Compare the ordinary step-up procedure on independent uniforms to its behavior under Example 27.3. Generate a random size $`K` with probabilities $`q/k` for $`1\le k\le20` and remaining probability at zero. Choose a random subset of that size by the ranks of independent continuous uniforms. The designated probabilities are $`qK/p` with all others one. The experiment records whether there are any discoveries.

Under independence the observed fraction was $`0.0900` with standard error $`0.0064`, compared with the exact target $`0.1`. The dependent construction produced $`0.3560` with standard error $`0.0107`, compared with $`0.1H_{20}=0.35977`. A single marginal at its smallest threshold gave frequency $`0.0055` against the prediction $`0.005`. The marginal diagnostic alone would give little reason to suspect the failure.

For the harmonic correction the observed error was exactly zero in this design. When $`K>0`, the smallest reported probability is $`qK/p`. At every rank up to $`K`, the corrected threshold is strictly smaller. At later ranks the probability is one. Thus no rank can pass. This example witnesses the need for a correction over a broad class while leaving the corrected rule conservative on this particular member.

The designated values are exactly on the uncorrected boundary. In the program both the construction and the testing rule form the product with the rank before dividing by $`p`. Different orders of floating-point operations can round a boundary in opposite directions. The program asserts that the uncorrected number of discoveries equals $`K` in every trial. This assertion is more diagnostic than matching the Monte Carlo mean.

## Experiment three. The quarter-power boundary

Work in the residual coordinates of Chapter 29. Set $`\theta_0=1`, take independent $`V,U` with standard normal laws, and use $`Y-\ell_0=V+U`. Instead of training a black-box regression, deliberately insert a known perturbation $`h` in the exposure regression and set the outcome mean error to zero. This isolates the product remainder. Compute

$$`T_n(h)=\sqrt n\left\{ \frac{\sum_i(V_i-h)(V_i+U_i)}{\sum_i(V_i-h)^2}-1 \right\}.`

The three errors are $`0,n^{-1/4},n^{-1/3}`. Use common draws at each $`n` and record whether $`|T_n(h)|\le1.959964`, using the limiting oracle scale. This checks the centering argument independently of a variance estimator. The code works in blocks of forty replications to limit working memory.

At sample sizes $`64,256,1024,4096` the empirical mean for the boundary perturbation was respectively $`-0.895,-0.920,-1.010,-1.002`. For the faster perturbation the values were $`-0.476,-0.364,-0.351,-0.266`. The mean standard errors were about $`0.022` to $`0.023`. The fitted slope can be consistent in both sequences. The normalized errors have different limits.

At $`n=4096` the empirical coverages were $`0.9515` for the oracle, $`0.8250` at the boundary, and $`0.9430` with the faster decay. The boundary expansion predicts a normal variable shifted by minus one. Its limiting central coverage against the unshifted critical values is $`\Phi(2.96)-\Phi(-0.96)`, about $`0.830`. For $`n^{-1/3}` the leading displacement scales as $`-n^{-1/6}`, which at $`4096` is still $`-0.25`. A sequence that satisfies the asymptotic rate condition can approach the oracle slowly.

## Experiment four. The hidden group

Use $`199` identically distributed calibration scores from a two-component mixture. The first group has mass $`0.9` and scores distributed as $`|Z|`. The second has mass $`0.1` and scores distributed as $`6|Z|`, for standard normal $`Z`. Use a pooled radius equal to the 180th smallest score. Its marginal coverage is exactly $`180/200` by exchangeability. In each replication draw one new score from each group separately. Estimate the population coverage by weighting their empirical coverages by the known group proportions.

The pooled radius had sample median $`2.149`. The two coverage estimates were $`0.9690` and $`0.3025`. Their weighted mean was $`0.90235`. A report with one pooled number would have concealed the practical consequence of the scale disparity. For a diagnostic, plug a radius of $`2.149` into the two conditional distribution functions $`2\Phi(r)-1` and $`2\Phi(r/6)-1`. The smaller value is only about $`0.28`. The actual averages also integrate over the randomness of the radius.

Now use the same calibration data and calculate the split conformal rank within each group. The observed coverages became $`0.9080` and $`0.9205`. The rare group required the unrestricted set in $`0.0025` of runs. With its random cell size $`M`, whenever $`M<9` the desired rank exceeds the available number of finite calibration scores. Reporting a large finite fallback in those cases changes the procedure. A comparison of efficiency should count unbounded sets explicitly, since a positive probability of an infinite radius makes the ordinary expected radius infinite.

## Experiment five. A badly oriented prediction

Draw $`X` and $`Z` independently from standard normal laws and put $`Y=0.8X+0.6Z`. There are $`n=100` labeled cases and $`N=900` independent unlabeled features. Use $`F=X` or $`F=-X`, and compare the scaled squared error $`n\widehat\mu_t^2` for the true mean zero. With a common set of draws the sign of the prediction can be changed exactly.

The labeled mean gave average loss $`1.014` against the prediction one. Unit weight on $`X` gave $`0.508` against $`0.511`. Weight $`0.72` gave $`0.428` against $`0.424`, with standard error $`0.013`. Unit weight on $`-X` gave $`3.715` against $`3.711`, with standard error $`0.116`. Weight $`-0.72` on the reversed predictor reproduced the positive optimum on each replication. The code uses the known population weight. Estimating it on the small sample introduces a further random component, as discussed in Chapter 31.

All five studies compare a specified procedure to a derivation under a specified data law. One useful continuation is to change only a single assumption and repeat the calculations. In the first experiment, for instance, equicorrelation changes the runner-up conditioning law. A disagreement with the independent formula in the modified study can be the correct behavior of the code.

*Figure 32. A pooled guarantee can conceal misses.*

The bars give observed coverage in the two groups of Experiment four, with a target of $`0.90`. The circles mark the estimates and the vertical whiskers extend two Monte Carlo standard errors on either side. The intervals describe replication uncertainty for each group separately.

## Exercises on experimental design

*Exercise 32.1.* In the winner experiment, about how many independent replications are required for a standard error of $`0.001` when coverage equals $`0.95`?

*Hint.* Use the Bernoulli variance.

*Solution 32.1.* Solve $`0.95(0.05)/B\le10^{-6}`. This requires at least $`47500` runs. For a worst-case guarantee over all Bernoulli parameters use $`250000` instead. These are calculations of precision of the sample mean.

*Exercise 32.2.* Give an exact independent prediction for the probability that a rare-group interval in Experiment four must be unrestricted.

*Hint.* Express the cell-size event before generating any response values.

*Solution 32.2.* The cell size has the binomial law with parameters $`199` and $`0.1`. The probability is $`\sum_{j=0}^8\binom{199}{j}0.1^j0.9^{199-j}`. The event is determined by the group assignments. The numerical scale of six affects interval lengths and pooled coverage but leaves this particular probability unchanged.

*Exercise 32.3.* In Experiment five calculate the exact standard error of the empirical risk of the oracle weight using normality.

*Hint.* A squared standard normal has variance two.

*Solution 32.3.* The corrected mean is a linear combination of independent normals, so its scaled squared error is $`0.424` times a chi-square variable with one degree of freedom. The standard error of its mean over two thousand runs is $`0.424\sqrt{2/2000}\approx0.0134`. This independently checks the reported standard error.

*Exercise 32.4.* Replace the treatment perturbation in Experiment three by $`h=n^{-1/4}` and choose $`k=h`. Predict the limiting displacement for $`\theta_0=1`.

*Hint.* The adjusted error is $`k-\theta_0h`.

*Solution 32.4.* The adjusted error vanishes exactly. The product term and the centered term involving $`V` times that error disappear. The remaining perturbation $`-hU` has scaled-sum variance $`h^2\to0`. The denominator converges to one and the limiting displacement is zero. Two equally inaccurate nuisance regressions can thus cancel for a particular slope.

*Exercise 32.5.* The same two thousand datasets are used to compare two interval rules. Express the standard error of the difference in terms of discordant coverage counts.

*Hint.* Each paired difference of indicators lies in $`\{-1,0,1\}`.

*Solution 32.5.* If $`a` runs are covered only by the first rule and $`b` only by the second, the mean difference is $`d=(a-b)/B`. The sum of squares of the paired differences is $`a+b`. The estimated standard error is $`\sqrt{(a+b-Bd^2)/(B(B-1))}`. Counting discordances preserves information lost by reporting only the two marginal coverage rates.



# Research projects

These projects extend the arguments of the book. They start from calculations that can be checked before any simulation. Each ends in a design choice that needs mathematical or numerical investigation. The questions are offered as research training without a claim that they are open in every formulation.

## A common factor in sparse detection

Observe $`Y_j=\theta_j+\sqrt{\rho}\,Z_0+\sqrt{1-\rho}\,Z_j` for $`j=1,\ldots,p`, with independent standard normal $`Z` variables and known $`0<\rho<1`. Under the null all means vanish. Under the alternative exactly $`s` coordinates have common positive mean $`\mu`. If the common factor were observed, subtracting it and dividing by $`\sqrt{1-\rho}` would reduce the experiment to independent unit noise. What can be recovered without observing the factor?

A natural estimator of the additive common term is $`\bar Y`. Subtraction changes the signal vector by the constant $`s\mu/p` and gives the exact representation

$$`\frac{Y_j-\bar Y}{\sqrt{1-\rho}} = Z_j-\bar Z+\frac{\theta_j-s\mu/p}{\sqrt{1-\rho}}.`

Here $`\bar Z` averages the idiosyncratic coordinates only. Under the null the maximum differs from the independent maximum by $`-\bar Z`, of order $`p^{-1/2}` in probability. The scale of fluctuations in Chapter 2 is $`1/\sqrt{\log p}`. The ratio tends to zero. Thus centering has no first-order cost for this null limit. The same comparison for the alternative has the extra deterministic displacement $`s\mu/(p\sqrt{1-\rho})`. State a regime in which it too is negligible on the fluctuation scale.

The average contains information that centering discards. Its variance is $`\rho+(1-\rho)/p` and its alternative mean is $`s\mu/p`. For $`\rho` fixed and a sparse alternative of logarithmic signal size this direction has weak power. If $`\rho` decreases with $`p`, the balance can change. Construct a combined test that splits its size between the mean and a centered maximum. Prove its size bound without needing independence, then use the Gaussian projection structure to determine whether an exact product calibration is possible.

For the more demanding part, replace the centered maximum with a scan over exceedance counts as in Chapter 6. The common perturbation moves every coordinate. A small change in maximum value does not ensure a small change in a count. Sandwich a perturbed count at a threshold between the unperturbed counts at two neighboring thresholds on a high-probability event for $`\bar Z`. Estimate the number in the intervening strip and compare it with the null standard deviation of the count at each grid point. Report separately which claims are uniform over the grid and which hold at one predetermined point. A useful numerical control simulates the common shock and records both raw and centered scans on the same draws.

## A conditional interval with a chance of being very long

Return to the winner calculation in Chapter 26. Conditional on a finite runner-up value $`l`, the winning coordinate has a unit-variance normal law with mean $`\theta` truncated below at $`l`. For $`T=l+d` let $`W` be the length of the equal-tailed conditional interval with confidence $`1-\alpha`. The proof in that chapter gives

$$`dW\longrightarrow A,\qquad A=\log((1-\alpha/2)/(\alpha/2))`

as $`d` decreases to zero. This already suggests a diagnostic that is more informative than the sample average of the lengths.

Fix a small $`d_0>0` and restrict attention to $`0<d<d_0`. The density of $`d` at zero from the right is $`f_0=\phi(l-\theta)/\bar\Phi(l-\theta)`. For every sufficiently small $`\epsilon>0` the interval width lies between $`(A-\epsilon)/d` and $`(A+\epsilon)/d` in some neighborhood of the boundary. On the remaining compact part of $`(0,d_0]` the width is bounded by continuity of the inverted endpoints. Integrating the two bounds and letting $`\epsilon` decrease to zero proves

$$`x\Pr\{W>x,\ 0<d<d_0\mid T\ge l\} \longrightarrow A f_0.`

Here the conditional law is that of the chosen coordinate at fixed competitor values. The formula exhibits an actual tail constant. For a truncated length $`W\wedge B` restricted to this neighborhood, integration of the survival probability gives expectation asymptotic to $`Af_0\log B`. Derive that implication by bounding the integral above a fixed threshold. Then determine the behavior of the second moment as a function of $`B`.

A simulation can draw from the truncated law by multiplying the survival probability at $`l` by a uniform variable and inverting the survival function. Record the product $`dW`, high quantiles of $`W` and the running truncated average for a prespecified sequence of caps. A root solver should compare normal tail ratios on a logarithmic scale. Do not silently drop failed inversions. A solver that fails only near the selection boundary can create the illusion of a finite mean.

Compare this procedure to selection using an independent randomized component as in Chapter 26. Fix the target and total information before evaluating power or width. With a fixed amount of information reserved, the split interval has a deterministic length for a fixed contrast. The probability of selecting the scientifically interesting coordinate may decrease. A useful report shows the two quantities side by side across a grid of information allocations.

## Evidence borrowed across repeated selections

Suppose $`B` analysis runs generate nonnegative evidence vectors with individual aggregate budgets as in Chapter 28. An analyst wants to favor stable runs or runs whose predictions generalize well. A weight chosen using the observed evidence can defeat an unconditional guarantee. Start with the simplest finite example. In each of $`B` equally likely states, one of $`B` single-hypothesis e-values equals $`B` and all the others equal zero. Each is valid. The selected maximum has expectation $`B`.

One way forward is to exploit a common conditioning variable $`Z`. Suppose nonnegative weights $`w_b(Z)` sum to one and each run satisfies

$$`\sum_{j\in\mathcal H_0}\mathbb E[E_j^{(b)}\mid Z]\le p.`

Then the weighted sum satisfies the same conditional budget. Multiply the inequalities by the weights, add and integrate. If the conditional bound is available only for some summaries, the choice of $`Z` is part of the method. In a knockoff problem, an auxiliary summary that reveals original-versus-copy labels can be fatal to the sign-flip proof. Identify a common summary that preserves the null symmetry for each run, or use a genuinely independent experiment to learn the weights.

A second route needs no conditioning. Fix deterministic caps $`c_b\ge0` with sum $`C>0` and allow the observed weights to satisfy $`0\le w_b\le c_b`. Pointwise, the mixture divided by $`C` is dominated by the fixed mixture with weights $`c_b/C`. The aggregate theorem applies. For equal caps $`1/k` and weights summing to one, a selection of $`k` runs out of $`B` can therefore pay a factor $`B/k`. Construct finite examples to determine where this correction is attained. Compare it to a conditional method when an independent pilot has limited sample size.

For a reproducible extension, use a Gaussian feature law with small equicorrelated blocks and nonlinear responses depending on one feature per active block. Prespecify the true conditional nulls by deriving the conditional response law. For each replication record the full matrix of per-run evidence, all selected sets, their false fractions and an agreement measure between pairs of runs. Separate variability over repeated controls on the same sample from variability over fresh datasets. Two procedures with equal FDR can differ substantially in stability and power. The final report should make those differences interpretable even on datasets with no discoveries.
-/

/-!
# 33. Finite experiments and two competing decisions
-/

namespace P15.Decision

/-!
## The common weight of two laws

Lemma 4.1 and Theorem 4.2 compare two laws on the
same observation space. Here a list enumerates the
outcomes. Each of the two weight functions assigns a
natural number to each outcome. Equal positive totals
give two probability laws after normalization.

All results below keep the totals in the formulas.
There is no division and the inequalities also hold
with unequal totals. Repeated entries in the list
count with multiplicity.
-/

variable {X : Type}

def sumOn (f : X → Int) : List X → Int
  | [] => 0
  | x :: xs => f x + sumOn f xs

theorem sumAdd (f g : X → Int) (xs : List X) :
    sumOn (fun x => f x + g x) xs =
      sumOn f xs + sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOn, sumOn, sumOn, ih]
    omega

theorem sumScale (c : Int) (f : X → Int)
    (xs : List X) :
    sumOn (fun x => c * f x) xs =
      c * sumOn f xs := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    rw [sumOn, sumOn, ih, Int.mul_add]

theorem sumOrder (f g : X → Int) (xs : List X)
    (h : ∀ x, f x ≤ g x) :
    sumOn f xs ≤ sumOn g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [sumOn, sumOn]
    exact Int.add_le_add (h x) ih

abbrev Weight (X : Type) := X → Nat

def mass (f : Weight X) := sumOn (fun x => (f x : Int))

def common (f g : Weight X) (x : X) : Int :=
  min (f x : Int) (g x : Int)

def overlap (f g : Weight X) := sumOn (common f g)

def gap (f g : Weight X) :=
  sumOn (fun x => ((f x : Int) - (g x : Int)).natAbs)

theorem splitWeight (f g : Weight X) (x : X) :
    2 * common f g x +
      ((f x : Int) - (g x : Int)).natAbs =
      (f x : Int) + (g x : Int) := by
  unfold common
  omega

theorem overlapGap (f g : Weight X) (xs : List X) :
    2 * overlap f g xs + gap f g xs =
      mass f xs + mass g xs := by
  unfold mass overlap gap
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOn]
    have h := splitWeight f g x
    omega

/-!
## Optimal testing

The answer true chooses the second law. The testing
cost counts errors from both experiments. Choosing
the larger weight at each observation gives a
deterministic minimizer, even at ties.
-/

def cost (f g : Weight X) (d : X → Bool)
    (x : X) : Int :=
  if d x then (f x : Int) else (g x : Int)

def choose (f g : Weight X) (x : X) : Bool :=
  decide (f x ≤ g x)

theorem costBound (f g : Weight X) (d : X → Bool)
    (x : X) : common f g x ≤ cost f g d x := by
  unfold cost common
  split <;> omega

theorem optimalAt (f g : Weight X) (x : X) :
    cost f g (choose f g) x = common f g x := by
  simp only [cost, choose, common, decide_eq_true_eq]
  split <;> omega

theorem bestCost (f g : Weight X) (xs : List X) :
    sumOn (cost f g (choose f g)) xs =
      overlap f g xs := by
  have h := funext (optimalAt f g)
  rw [h]
  rfl

theorem testOptimal (f g : Weight X) (d : X → Bool)
    (xs : List X) :
    sumOn (cost f g (choose f g)) xs ≤
      sumOn (cost f g d) xs := by
  rw [bestCost]
  exact sumOrder _ _ xs (costBound f g d)

/-!
## Squared loss

A report and both target values are integers.
Twice the sum of the two losses is the squared
target separation plus the square of twice the
displacement from the midpoint. The identity works
even when the midpoint is not an integer.
-/

theorem squareNonneg (a : Int) : 0 ≤ a^2 := by
  have e : a^2 = a * a := by grind
  rw [e]
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have p := Int.mul_nonneg hn hn
    have t : -a * -a = a * a := by grind
    rw [t] at p
    exact p

theorem midpoint (u v a : Int) :
    2 * ((a - u)^2 + (a - v)^2) =
      (u - v)^2 + (2*a - u - v)^2 := by
  grind

theorem separated (u v a : Int) :
    (u - v)^2 ≤ 2 * ((a - u)^2 + (a - v)^2) := by
  rw [midpoint]
  have h := squareNonneg (2*a - u - v)
  omega

def loss (f : Weight X) (u : Int) (d : X → Int)
    (x : X) : Int :=
  (f x : Int) * (d x - u)^2

def risk (f : Weight X) (u : Int) (d : X → Int) :=
  sumOn (loss f u d)

theorem localBound (f g : Weight X) (u v : Int)
    (d : X → Int) (x : X) :
    (u - v)^2 * common f g x ≤
      2 * (loss f u d x + loss g v d x) := by
  unfold loss
  let w := common f g x
  have hw : 0 ≤ w := by unfold w common; omega
  have hf : w ≤ (f x : Int) := by unfold w common; omega
  have hg : w ≤ (g x : Int) := by unfold w common; omega
  have a := Int.mul_le_mul_of_nonneg_right hf
    (squareNonneg (d x - u))
  have b := Int.mul_le_mul_of_nonneg_right hg
    (squareNonneg (d x - v))
  have c := Int.mul_le_mul_of_nonneg_left
    (separated u v (d x)) hw
  rw [Int.mul_comm ((u - v)^2)]
  rw [Int.mul_left_comm w 2, Int.mul_add] at c
  exact Int.le_trans c (Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add a b) (by decide))

/-!
## The two point decision bound

Normalize by a common total to obtain the squared
loss statement of Theorem 4.2 on a finite table.
The theorem covers any report function on the
outcome type. It does not assume that the report
chooses one of the two target values.
-/

theorem summedBound (f g : Weight X) (u v : Int)
    (d : X → Int) (xs : List X) :
    (u - v)^2 * overlap f g xs ≤
      2 * (risk f u d xs + risk g v d xs) := by
  unfold risk overlap
  rw [← sumAdd, ← sumScale, ← sumScale]
  exact sumOrder _ _ xs (localBound f g u v d)

theorem twoPoint (f g : Weight X) (u v : Int)
    (d : X → Int) (xs : List X) :
    (u - v)^2 * overlap f g xs ≤
      4 * max (risk f u d xs) (risk g v d xs) := by
  have h := summedBound f g u v d xs
  omega

end P15.Decision

/-!
# 34. A checked Lasso comparison in arbitrary dimensions
-/

namespace P15.Sparse

/-!
## Linear maps and scores

Use the first n entries of an observation vector and
the first p entries of a coefficient vector. All
entries are rational. The variable L denotes n times
the penalty parameter in Chapter 9. We work with sums
of squares to avoid divisions by sample size. The
design X stores a family of rows.
-/

abbrev V := Nat → Rat
abbrev Mat := Nat → V

def dot : Nat → V → V → Rat
  | 0, _, _ => 0
  | n + 1, x, y => dot n x y + x n * y n

def mass : Nat → V → Rat
  | 0, _ => 0
  | p + 1, b => mass p b + max (b p) (-b p)

def plus (u v : V) : V := fun i => u i + v i
def diff (b x : V) : V := fun i => b i - x i

def fit (X : Mat) (p : Nat) (b : V) : V :=
  fun i => dot p (X i) b

def score (X : Mat) (n : Nat) (r : V) : V :=
  fun j => dot n r (fun i => X i j)

variable (X : Mat) (n p : Nat) (r v x b : V)

theorem pairing :
    dot n r (fit X p v) = dot p (score X n r) v := by
  induction n with
  | zero =>
    unfold score
    simp only [dot]
    induction p with
    | zero => rfl
    | succ p ih => rw [dot, ← ih]; grind
  | succ n ih =>
    rw [dot, ih]
    clear ih
    unfold fit score
    simp only [dot]
    induction p with
    | zero => simp only [dot]; grind
    | succ p ihp =>
      simp only [dot] at *
      grind

theorem square_shift :
    dot n (plus r v) (plus r v) =
    dot n r r + 2 * dot n r v + dot n v v := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [dot, plus] at *
    grind

theorem cross :
    dot n (plus r v) v = dot n r v + dot n v v := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [dot, plus] at *
    grind

theorem nonneg : 0 ≤ dot n v v := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot]
    by_cases h : 0 ≤ v n
    · have hh := Rat.mul_nonneg h h
      grind
    · have hn : 0 ≤ -v n := by grind
      have hh := Rat.mul_nonneg hn hn
      grind

/-!
## A coordinate certificate

The fitted vector of coefficients is b and its
residual is r. The comparator x may be arbitrary.
The score is bounded on both sides and the scalar
pairing at each fitted coefficient saturates the
penalty bound. These are precisely the conditions
in Theorem 9.1 when L is positive.
-/

def cert (p : Nat) (z b : V) (L : Rat) : Prop :=
  ∀ i, i < p →
    -L ≤ z i ∧ z i ≤ L ∧
    z i * b i = L * max (b i) (-b i)

def small (p : Nat) (z : V) (L : Rat) : Prop :=
  ∀ i, i < p → -L ≤ 2 * z i ∧ 2 * z i ≤ L

variable {X n p r v x b} {L : Rat}

theorem scalar {a t c : Rat}
    (lo : -c ≤ a) (hi : a ≤ c) :
    a * t ≤ c * max t (-t) := by
  by_cases ht : 0 ≤ t
  · have h := Rat.mul_le_mul_of_nonneg_right hi ht
    have hm : max t (-t) = t := by grind
    rw [hm]; exact h
  · have hn : 0 ≤ -t := by grind
    have h := Rat.mul_le_mul_of_nonneg_right lo hn
    have hm : max t (-t) = -t := by grind
    rw [hm]
    grind

theorem support {z : V} (hc : cert p z b L) (x : V) :
    L * (mass p b - mass p x) ≤ dot p z (diff b x) := by
  induction p with
  | zero => simp only [dot, mass]; grind
  | succ p ih =>
    have h := ih (fun i hi => hc i (by omega))
    obtain ⟨lo, hi, eq⟩ := hc p (by omega)
    have hx := scalar (t := x p) lo hi
    rw [mass, mass, dot]
    simp only [diff] at *
    grind

theorem noise {z : V} (hs : small p z L) (h : V) :
    2 * dot p z h ≤ L * mass p h := by
  induction p with
  | zero => simp only [dot, mass]; grind
  | succ p ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    obtain ⟨lo, hi⟩ := hs p (by omega)
    have hx := scalar (t := h p) lo hi
    rw [dot, mass]
    grind

/-!
## Objective comparison and the noise event

Let v be the fitted displacement X times b minus x
with the subtraction performed before multiplication.
The comparator has residual r plus v. The first
inequality compares twice n times each objective
and retains the extra squared prediction term.
At the true comparator the residual is the noise.
The second result assumes the score event at half
the penalty. It makes no probabilistic assertion.
-/

theorem objective
    (hc : cert p (score X n r) b L)
    (hv : v = fit X p (diff b x)) :
    dot n r r + 2 * L * mass p b + dot n v v ≤
    dot n (plus r v) (plus r v) + 2 * L * mass p x := by
  have h := support hc x
  rw [← pairing, ← hv] at h
  rw [square_shift]
  grind

theorem basic
    (hc : cert p (score X n r) b L)
    (hv : v = fit X p (diff b x))
    (hs : small p (score X n (plus r v)) L) :
    2 * dot n v v ≤ L * mass p (diff b x) +
      2 * L * (mass p x - mass p b) := by
  have h := support hc x
  have h0 := noise hs (diff b x)
  rw [← pairing, ← hv] at h
  rw [← pairing, ← hv, cross] at h0
  grind

/-!
## The sparse cone

A Boolean mask marks the proposed active coordinates.
Inside and outside masses are sums over complementary
indices. The cone statement is Lemma 10.1 with its
prediction term retained, followed by the implication
for the relative masses. These results assume a
certificate and do not construct a minimizing vector.
-/

abbrev Mask := Nat → Bool

def part (s : Mask) (a : Bool) : Nat → V → Rat
  | 0, _ => 0
  | p + 1, h => part s a p h +
      if s p = a then max (h p) (-h p) else 0

def sparse (s : Mask) (p : Nat) (x : V) : Prop :=
  ∀ j, j < p → s j = false → x j = 0

variable {s : Mask}

theorem split_mass (hx : sparse s p x) (b : V) :
    mass p (diff b x) + 2 * (mass p x - mass p b) ≤
    3 * part s true p (diff b x) -
    part s false p (diff b x) := by
  induction p with
  | zero => simp only [mass, part]; grind
  | succ p ih =>
    have h := ih (fun j hj => hx j (by omega))
    have he := hx p (by omega)
    have ht : max (b p - x p) (-(b p - x p)) ≥
        max (x p) (-x p) - max (b p) (-b p) := by
      grind
    simp only [mass, part, diff] at *
    cases hp : s p <;> grind

theorem cone_bound
    (hc : cert p (score X n r) b L)
    (hv : v = fit X p (diff b x))
    (hs : small p (score X n (plus r v)) L)
    (hx : sparse s p x) (hl : 0 < L) :
    2 * dot n v v + L * part s false p (diff b x) ≤
    3 * L * part s true p (diff b x) := by
  have h := basic hc hv hs
  have h0 := Rat.mul_le_mul_of_nonneg_left
    (split_mass hx b) (show 0 ≤ L by grind)
  grind

theorem cone
    (hc : cert p (score X n r) b L)
    (hv : v = fit X p (diff b x))
    (hs : small p (score X n (plus r v)) L)
    (hx : sparse s p x) (hl : 0 < L) :
    part s false p (diff b x) ≤
    3 * part s true p (diff b x) := by
  have h := cone_bound hc hv hs hx hl
  have h0 := nonneg n v
  apply Rat.le_of_mul_le_mul_left _ hl
  grind

end P15.Sparse

/-!
# 35. Why centering minimizes every contrast
-/

namespace P15.Covariance

/-!
## Two finite dimensions

Chapter 17 compares scatter matrices about competing
centers. Here all entries are rational, the sample
size and dimension are arbitrary, and indices start
at zero. A matrix is read by row, then column.
A total uses only the indicated finite prefix.
This lets us keep the number of observations and
the number of coordinates separate in every sum.
-/

abbrev Vec := Nat → Rat
abbrev Mat := Nat → Vec

def total : Nat → Vec → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr (n : Nat) (f g : Vec)
    (e : ∀ i, f i = g i) :
    total n f = total n g := by
  rw [funext e]

theorem total_add (n : Nat) (f g : Vec) :
    total n (fun i => f i + g i) =
    total n f + total n g := by
  induction n with
  | zero => simp only [total] <;> grind
  | succ n ih =>
    rw [total, total, total, ih]
    grind

theorem total_sub (n : Nat) (f g : Vec) :
    total n (fun i => f i - g i) =
    total n f - total n g := by
  induction n with
  | zero => simp only [total] <;> grind
  | succ n ih =>
    rw [total, total, total, ih]
    grind

theorem total_mul (n : Nat) (f : Vec) (a : Rat) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp only [total] <;> grind
  | succ n ih =>
    rw [total, total, ih]
    grind

theorem total_const (n : Nat) (a : Rat) :
    total n (fun _ => a) = a * (n : Rat) := by
  induction n with
  | zero => simp only [total] <;> grind
  | succ n ih =>
    rw [total, ih]
    grind

theorem swap (n p : Nat) (f : Mat) :
    total n (fun i => total p (f i)) =
    total p (fun j => total n (fun i => f i j)) := by
  induction p with
  | zero =>
    simp only [total, total_const]
    grind
  | succ p ih =>
    simp only [total]
    rw [total_add, ih]

theorem square_pos (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have a : 0 ≤ -x := by grind
    have b := Rat.mul_nonneg a a
    grind

/-!
## Scatter about the sample mean

The sample mean is defined by division. We prove
that centered observations sum to zero and derive
the full correction for any two coordinates. In
particular the result includes off-diagonal entries,
where the correction need not be positive.
-/

def mean (n : Nat) (x : Mat) : Vec :=
  fun j => total n (fun i => x i j) / (n : Rat)

def residual (x : Mat) (c : Vec) : Mat :=
  fun i j => x i j - c j

def scatter (n : Nat) (x : Mat) (c : Vec) : Mat :=
  fun j k => total n (fun i =>
    residual x c i j * residual x c i k)

theorem centered (n : Nat) (x : Mat) (hn : 0 < n)
    (j : Nat) :
    total n (fun i => residual x (mean n x) i j)
    = 0 := by
  have h := Rat.ne_of_gt (Rat.natCast_pos.mpr hn)
  unfold residual mean
  rw [total_sub, total_const, Rat.div_mul_cancel h]
  grind

theorem translated (n : Nat) (f g : Vec)
    (hf : total n f = 0) (hg : total n g = 0)
    (a b : Rat) :
    total n (fun i => (f i + a) * (g i + b)) =
    total n (fun i => f i * g i) +
      a * b * (n : Rat) := by
  have eq : (fun i => (f i + a) * (g i + b)) =
      fun i =>
        f i * g i + b * f i + a * g i + a * b := by
    funext i
    grind
  rw [eq, total_add, total_add, total_add,
    total_mul, total_mul, hf, hg, total_const]
  grind

theorem recenter (n : Nat) (x : Mat) (c : Vec)
    (hn : 0 < n) (j k : Nat) :
    scatter n x c j k =
    scatter n x (mean n x) j k +
    (mean n x j - c j) * (mean n x k - c k) *
      (n : Rat) := by
  unfold scatter
  rw [← translated n _ _ (centered n x hn j)
      (centered n x hn k)]
  apply total_congr
  intro i
  unfold residual
  grind


/-!
## The correction in an arbitrary direction

The quadratic form sums over both coordinates.
For an outer product its value factors into two
copies of the same contrast. This is what gives
a sign to the correction after summing even though
an individual mixed entry can have either sign.
-/

def dot (p : Nat) (u v : Vec) : Rat :=
  total p (fun j => u j * v j)

def form (p : Nat) (a : Mat) (u : Vec) : Rat :=
  total p (fun j => u j * dot p u (a j))

theorem form_add (p : Nat) (a b : Mat) (u : Vec) :
    form p (fun j k => a j k + b j k) u =
    form p a u + form p b u := by
  unfold form dot
  simp only [Rat.mul_add, total_add]

theorem dot_outer (p : Nat) (u v : Vec)
    (a b : Rat) :
    dot p u (fun k => a * v k * b) =
    a * b * dot p u v := by
  unfold dot
  rw [← total_mul]
  apply total_congr
  intro k
  grind

theorem form_outer (p : Nat) (u v : Vec) (b : Rat) :
    form p (fun j k => v j * v k * b) u =
    b * (dot p u v * dot p u v) := by
  unfold form
  simp only [dot_outer]
  rw [← Rat.mul_assoc]
  conv => rhs; arg 2; unfold dot
  rw [← total_mul]
  apply total_congr
  intro j
  grind

def shift (n : Nat) (x : Mat) (c : Vec) : Vec :=
  fun j => mean n x j - c j

theorem contrast_split (n p : Nat) (x : Mat)
    (u c : Vec) (hn : 0 < n) :
    form p (scatter n x c) u =
    form p (scatter n x (mean n x)) u +
      (n : Rat) * (dot p u (shift n x c) *
        dot p u (shift n x c)) := by
  have e : scatter n x c = fun j k =>
      scatter n x (mean n x) j k +
      shift n x c j * shift n x c k * (n : Rat) :=
    funext fun j => funext fun k =>
      recenter n x c hn j k
  rw [e, form_add, form_outer]

theorem mean_minimizes (n p : Nat) (x : Mat)
    (u c : Vec) (hn : 0 < n) :
    form p (scatter n x (mean n x)) u ≤
    form p (scatter n x c) u := by
  rw [contrast_split n p x u c hn]
  have a := Rat.le_of_lt (Rat.natCast_pos.mpr hn)
  have h := Rat.mul_nonneg a
    (square_pos (dot p u (shift n x c)))
  grind


/-!
## A variance is a sum of projected squares

Exchanging the observation and coordinate sums
identifies the quadratic form with the scatter of
the scalar measurements along the chosen direction.
No distributional assumptions enter. The proofs
do not include the Gaussian concentration bounds
or a floating point implementation of centering.
-/

theorem scatter_action (n p : Nat) (x : Mat)
    (c u : Vec) (j : Nat) :
    dot p u (scatter n x c j) =
    total n (fun i =>
      residual x c i j * dot p u (residual x c i)) := by
  unfold dot scatter
  simp only [← total_mul]
  rw [swap]
  apply total_congr
  intro i
  apply total_congr
  intro k
  grind

theorem projected_energy (n p : Nat) (x : Mat)
    (u c : Vec) :
    form p (scatter n x c) u =
    total n (fun i =>
      dot p u (residual x c i) *
      dot p u (residual x c i)) := by
  unfold form
  simp only [scatter_action, ← total_mul]
  rw [swap]
  apply total_congr
  intro i
  conv => rhs; arg 2; unfold dot
  rw [← total_mul]
  apply total_congr
  intro j
  grind

end P15.Covariance

/-!
# 36. The finite false discovery guarantee
-/

namespace P15.Discovery

/-!
## The two finite sums

This chapter checks the self-consistency argument
in Chapter 27. The null family, the rejection rule
and all of the dependence between tests may be
arbitrary. The sample space is a list of outcomes
with nonnegative rational weights. A probability
interpretation requires total weight one. The
inequalities below even allow unnormalized weights.

Use one entry per hypothesis in the list of tests.
Repetitions count as distinct copies. In particular
the proofs never need a canonical ordering of tied
observations.
-/

variable {I W : Type}

def total : List I → (I → Rat) → Rat
  | [], _ => 0
  | i :: is, f => f i + total is f

theorem add_total (is : List I) (f g : I → Rat) :
    total is (fun i => f i + g i) =
      total is f + total is g := by
  induction is with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    grind

theorem factor (is : List I) (b : Rat) (f : I → Rat) :
    total is (fun i => b * f i) = b * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total, ih]
    grind

theorem zero_total (is : List I) :
    total is (fun _ => 0) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [total, ih]; grind

theorem mono (is : List I) (f g : I → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) :
    total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

def mean (ws : List W) (w f : W → Rat) :=
  total ws (fun x => w x * f x)

theorem mean_mono (ws : List W) (w f g : W → Rat)
    (hw : ∀ x ∈ ws, 0 ≤ w x)
    (h : ∀ x ∈ ws, f x ≤ g x) :
    mean ws w f ≤ mean ws w g := by
  apply mono
  intro x hx
  exact Rat.mul_le_mul_of_nonneg_left (h x hx) (hw x hx)

theorem mean_add (ws : List W) (w f g : W → Rat) :
    mean ws w (fun x => f x + g x) =
      mean ws w f + mean ws w g := by
  unfold mean
  rw [← add_total]
  congr 1
  funext x
  grind

theorem mean_factor (ws : List W) (w f : W → Rat)
    (b : Rat) :
    mean ws w (fun x => b * f x) = b * mean ws w f := by
  unfold mean
  rw [← factor]
  congr 1
  funext x
  grind

theorem exchange (ws : List W) (w : W → Rat)
    (is : List I) (f : W → I → Rat) :
    mean ws w (fun x => total is (f x)) =
      total is (fun i => mean ws w (fun x => f x i)) := by
  induction is with
  | nil =>
    simp only [total, mean, Rat.mul_zero, zero_total]
  | cons i is ih =>
    simp only [total]
    rw [mean_add, ih]

/-!
## Counting the false rejections

A flag has value one when its predicate holds. The
denominator is the larger of one and the rejection
count. The score is the e-value on a null and zero
elsewhere. Thus an aggregate budget only constrains
scores on true nulls.
-/

def flag (b : Bool) : Rat := if b then 1 else 0

def number (is : List I) (r : I → Bool) :=
  total is (fun i => flag (r i))

def denom (is : List I) (r : I → Bool) : Rat :=
  max 1 (number is r)

def falseCount (is : List I) (h r : I → Bool) :=
  number is (fun i => h i && r i)

def fraction (is : List I) (h r : I → Bool) : Rat :=
  falseCount is h r / denom is r

def score (h : I → Bool) (e : I → Rat) (i : I) :=
  if h i then e i else 0

def consistent (is : List I) (a : Rat)
    (r : I → Bool) (e : I → Rat) : Prop :=
  ∀ i ∈ is, r i = true → 1 ≤ a * e i * denom is r

theorem denom_pos (is : List I) (r : I → Bool) :
    0 < denom is r := by
  unfold denom
  grind

theorem charge (is : List I) (a : Rat)
    (h r : I → Bool) (e : I → Rat)
    (ha : 0 ≤ a) (he : ∀ i ∈ is, 0 ≤ e i)
    (hc : consistent is a r e) (i : I) (hi : i ∈ is) :
    flag (h i && r i) ≤
      denom is r * (a * score h e i) := by
  have hd := Rat.le_of_lt (denom_pos is r)
  have hn := Rat.mul_nonneg ha (he i hi)
  have hp := Rat.mul_nonneg hd hn
  cases hh : h i with
  | false => simp [flag, score, hh]
  | true =>
    cases hr : r i with
    | false => simpa [flag, score, hh] using hp
    | true =>
      have c := hc i hi hr
      simp [score, hh, flag]
      grind

theorem pathwise (is : List I) (a : Rat)
    (h r : I → Bool) (e : I → Rat)
    (ha : 0 ≤ a) (he : ∀ i ∈ is, 0 ≤ e i)
    (hc : consistent is a r e) :
    fraction is h r ≤ a * total is (score h e) := by
  have hd := denom_pos is r
  have hn : denom is r ≠ 0 := by grind
  have b := mono is _ _ (charge is a h r e ha he hc)
  rw [factor, factor] at b
  apply Rat.le_of_mul_le_mul_right _ hd
  unfold fraction falseCount number
  rw [Rat.div_mul_cancel hn, Rat.mul_comm _ (denom is r)]
  exact b

/-!
## Expected error under arbitrary dependence

For a level q and p hypotheses use a equal to q
divided by p. The first theorem accepts the
aggregate null budget of Chapter 28. The second
takes the separate expectation bounds of Chapter 27.
The pointwise comparison is valid for any selection
satisfying the threshold inequality, even if it is
chosen after seeing the whole vector.
-/

theorem aggregate (ws : List W) (w : W → Rat)
    (is : List I) (a budget : Rat) (h : I → Bool)
    (r : W → I → Bool) (e : W → I → Rat)
    (hw : ∀ x ∈ ws, 0 ≤ w x) (ha : 0 ≤ a)
    (he : ∀ x ∈ ws, ∀ i ∈ is, 0 ≤ e x i)
    (hc : ∀ x ∈ ws, consistent is a (r x) (e x))
    (hb : total is (fun i =>
      mean ws w (fun x => score h (e x) i)) ≤ budget) :
    mean ws w (fun x => fraction is h (r x)) ≤
      a * budget := by
  have b := mean_mono ws w _ _ hw
    (fun x hx => pathwise is a h (r x) (e x)
      ha (he x hx) (hc x hx))
  rw [mean_factor, exchange] at b
  exact Rat.le_trans b
    (Rat.mul_le_mul_of_nonneg_left hb ha)

theorem null_budget (ws : List W) (w : W → Rat)
    (is : List I) (h : I → Bool) (e : W → I → Rat)
    (hv : ∀ i ∈ is, h i = true →
      mean ws w (fun x => e x i) ≤ 1) :
    total is (fun i =>
      mean ws w (fun x => score h (e x) i)) ≤
        number is h := by
  apply mono
  intro i hi
  cases hh : h i with
  | false =>
    simp [flag, score, hh, mean, zero_total]
  | true =>
    simpa [flag, score, hh] using hv i hi hh

theorem control (ws : List W) (w : W → Rat)
    (is : List I) (a : Rat) (h : I → Bool)
    (r : W → I → Bool) (e : W → I → Rat)
    (hw : ∀ x ∈ ws, 0 ≤ w x) (ha : 0 ≤ a)
    (he : ∀ x ∈ ws, ∀ i ∈ is, 0 ≤ e x i)
    (hc : ∀ x ∈ ws, consistent is a (r x) (e x))
    (hv : ∀ i ∈ is, h i = true →
      mean ws w (fun x => e x i) ≤ 1) :
    mean ws w (fun x => fraction is h (r x)) ≤
      a * number is h :=
  aggregate ws w is a _ h r e hw ha he hc
    (null_budget ws w is h e hv)

/-!
## A step-up rule without sorting

Scan candidate rejection counts. For a positive count
k the corresponding rejection set consists of all
coordinates whose evidence times a times k reaches
one. The count is feasible if at least k tests pass.
Choose the largest feasible candidate, defaulting to
zero. For the usual e-BH procedure take all integers
from one through the family size. The proof allows
any list of candidates. Ties at the boundary are
all included.
-/

def accept (a : Rat) (e : I → Rat) (k : Rat)
    (i : I) : Bool :=
  decide (1 ≤ a * e i * k)

def best (is : List I) (a : Rat) (e : I → Rat) :
    List Rat → Rat
  | [] => 0
  | k :: ks =>
    if k ≤ number is (accept a e k) then
      max k (best is a e ks)
    else best is a e ks

theorem number_nonneg (is : List I) (r : I → Bool) :
    0 ≤ number is r := by
  unfold number
  rw [← zero_total is]
  apply mono
  intro i _
  unfold flag
  split <;> grind

theorem feasible (is : List I) (a : Rat) (e : I → Rat)
    (ks : List Rat) :
    best is a e ks ≤
      number is (accept a e (best is a e ks)) := by
  induction ks with
  | nil => exact number_nonneg is _
  | cons k ks ih =>
    rw [best]
    split
    · grind
    · exact ih

theorem largest (is : List I) (a : Rat) (e : I → Rat)
    (ks : List Rat) (k : Rat) (hk : k ∈ ks)
    (hf : k ≤ number is (accept a e k)) :
    k ≤ best is a e ks := by
  induction ks with
  | nil => simp at hk
  | cons l ls ih =>
    rw [best]
    rcases List.mem_cons.mp hk with h | h
    · subst l
      split <;> grind
    · have t := ih h
      split <;> grind

def stepUp (is : List I) (a : Rat) (e : I → Rat)
    (ks : List Rat) :=
  accept a e (best is a e ks)

theorem admissible (is : List I) (a : Rat) (e : I → Rat)
    (ks : List Rat) (ha : 0 ≤ a)
    (he : ∀ i ∈ is, 0 ≤ e i) :
    consistent is a (stepUp is a e ks) e := by
  intro i hi hr
  have b := feasible is a e ks
  have t : best is a e ks ≤
      denom is (stepUp is a e ks) := by
    unfold denom stepUp
    grind
  simp only [stepUp, accept, decide_eq_true_eq] at hr
  exact Rat.le_trans hr
    (Rat.mul_le_mul_of_nonneg_left t
      (Rat.mul_nonneg ha (he i hi)))

theorem step_control (ws : List W) (w : W → Rat)
    (is : List I) (a : Rat) (h : I → Bool)
    (e : W → I → Rat) (ks : List Rat)
    (hw : ∀ x ∈ ws, 0 ≤ w x) (ha : 0 ≤ a)
    (he : ∀ x ∈ ws, ∀ i ∈ is, 0 ≤ e x i)
    (hv : ∀ i ∈ is, h i = true →
      mean ws w (fun x => e x i) ≤ 1) :
    mean ws w (fun x =>
      fraction is h (stepUp is a (e x) ks)) ≤
          a * number is h :=
  control ws w is a h _ e hw ha he
    (fun x hx => admissible is a (e x) ks ha (he x hx)) hv

end P15.Discovery

/-!
# 37. Conformal ranks with ties and weights
-/

namespace P15.Rank
open P15.Discovery

/-!
## A minimum on the failing set

The score of each observation is rational. An upper
tail counts the full weight of every observation
tied with the candidate. The proof uses a smallest
failing score, so it needs neither a sorting routine
nor any assumption that scores are distinct. This
also covers repetitions of an observation.
-/

variable {I : Type}

theorem least (is : List I) (s : I → Rat)
    (bad : I → Prop) [DecidablePred bad] :
    (∀ i ∈ is, ¬bad i) ∨
    (∃ j ∈ is, bad j ∧
      ∀ i ∈ is, bad i → s j ≤ s i) := by
  induction is with
  | nil => exact .inl (by simp)
  | cons k ks ih =>
    rcases ih with none | ⟨j, hj, bj, low⟩
    · by_cases h : bad k
      · right
        refine ⟨k, by simp, h, ?_⟩
        intro i hi bi
        rcases List.mem_cons.mp hi with e | e
        · subst i
          exact Rat.le_refl
        · exact False.elim (none i e bi)
      · left
        intro i hi bi
        rcases List.mem_cons.mp hi with e | e
        · subst i
          exact h bi
        · exact none i e bi
    · right
      by_cases h : bad k ∧ s k ≤ s j
      · refine ⟨k, by simp, h.1, ?_⟩
        intro i hi bi
        rcases List.mem_cons.mp hi with e | e
        · subst i
          exact Rat.le_refl
        · exact Rat.le_trans h.2 (low i e bi)
      · refine ⟨j, by simp [hj], bj, ?_⟩
        intro i hi bi
        rcases List.mem_cons.mp hi with e | e
        · subst i
          grind
        · exact low i e bi

def upper (is : List I) (s w : I → Rat) (t : Rat) :=
  total is (fun i => if t ≤ s i then w i else 0)

def misses (is : List I) (s w : I → Rat) (b : Rat) :=
  total is (fun i =>
    if upper is s w (s i) ≤ b then w i else 0)

theorem tail_mono (is : List I) (s w : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i)
    (a b : Rat) (hab : a ≤ b) :
    upper is s w b ≤ upper is s w a := by
  apply mono
  intro i hi
  have h := hw i hi
  split <;> split <;> grind

theorem tied (is : List I) (s w : I → Rat)
    (i j : I) (h : s i = s j) :
    upper is s w (s i) = upper is s w (s j) := by
  rw [h]

/-!
## A bound before any averaging

Think of choosing one position of the list as
the test example. The event of a small upper rank
has total weight at most the threshold. If there
are no failures, the result uses only nonnegativity
of the threshold. Otherwise every failed candidate
lies in one upper tail already under budget.
-/

theorem weighted (is : List I) (s w : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i)
    (b : Rat) (hb : 0 ≤ b) :
    misses is s w b ≤ b := by
  rcases least is s (fun i => upper is s w (s i) ≤ b)
      with none | ⟨j, _, bj, low⟩
  · apply Rat.le_trans _ hb
    rw [← zero_total is]
    apply mono
    intro i hi
    have h := none i hi
    simp [h]
  · apply Rat.le_trans _ bj
    unfold misses upper
    apply mono
    intro i hi
    have hn := hw i hi
    split
    · rename_i h
      have l := low i hi h
      simp [l]
    · split <;> grind

theorem normalized (is : List I) (s w : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i)
    (ht : 0 < total is w)
    (a : Rat) (ha : 0 ≤ a) :
    misses is s w (a * total is w) / total is w ≤ a := by
  have hn : total is w ≠ 0 := by grind
  apply Rat.le_of_mul_le_mul_right _ ht
  rw [Rat.div_mul_cancel hn]
  exact weighted is s w hw _
    (Rat.mul_nonneg ha (Rat.le_of_lt ht))

/-!
## A random calibration bag

Consider any finite distribution on bags of scores.
Given a bag the distinguished test position must
have the stated normalized weights. We average the
conditional bound over bags. Deriving these weights
from an exchangeable sampling law or a density ratio
is the probabilistic step discussed in Chapter 30.
-/

variable {B : Type}

theorem mixture (bs : List B) (p : B → Rat)
    (hp : ∀ x ∈ bs, 0 ≤ p x) (ht : total bs p = 1)
    (is : List I) (s w : B → I → Rat)
    (hw : ∀ x ∈ bs, ∀ i ∈ is, 0 ≤ w x i)
    (hm : ∀ x ∈ bs, 0 < total is (w x))
    (a : Rat) (ha : 0 ≤ a) :
    mean bs p (fun x =>
      misses is (s x) (w x) (a * total is (w x)) /
        total is (w x)) ≤ a := by
  have b := mean_mono bs p _ (fun _ => a) hp
    (fun x hx => normalized is (s x) (w x)
      (hw x hx) (hm x hx) a ha)
  apply Rat.le_trans b
  unfold mean
  have t : (fun x => p x * a) = (fun x => a * p x) := by
    funext x
    exact Rat.mul_comm _ _
  rw [t, factor, ht]
  grind

/-!
## The test point in the denominator

Adding test mass to its own tail can convert a
rejection to acceptance. The following result is
the exact leave-one-out expression with the candidate
written as the head of the list.
-/

theorem own_weight (is : List I) (s w : I → Rat)
    (i : I) :
    upper (i :: is) s w (s i) =
      w i + upper is s w (s i) := by
  simp [upper, total]

theorem too_heavy (is : List I) (s w : I → Rat)
    (hw : ∀ j ∈ is, 0 ≤ w j)
    (i : I) (b : Rat) (h : b < w i) :
    b < upper (i :: is) s w (s i) := by
  have hp : 0 ≤ upper is s w (s i) := by
    rw [← zero_total is]
    apply mono
    intro j hj
    have h' := hw j hj
    split <;> grind
  rw [own_weight]
  grind

end P15.Rank

/-!
# 38. Orthogonal scores on a finite design
-/

namespace P15.Orthogonal
open P15.Discovery

/-!
## Exact expansion

The symbols v and u denote the true treatment and
outcome residuals in Chapter 29. The functions h
and k are errors in the treatment regression and
the conditional outcome mean. The outcome error
after partialling out the treatment is k minus
theta times h. This distinction matters for the
rate condition.
-/

variable {I : Type}

def shift (v h : I → Rat) := fun i => v i - h i

def adjusted (t : Rat) (h k : I → Rat) :=
  fun i => k i - t * h i

def prod (v u : I → Rat) := fun i => v i * u i

def perturbed (t : Rat) (v u h k : I → Rat) :=
  prod (shift v h) (shift u (adjusted t h k))

theorem expand (t : Rat) (v u h k : I → Rat) (i : I) :
    perturbed t v u h k i =
      v i * u i - h i * u i -
      v i * (k i - t * h i) +
      h i * (k i - t * h i) := by
  unfold perturbed prod shift adjusted
  grind

def inner (is : List I) (w f g : I → Rat) :=
  mean is w (prod f g)

theorem subtract_mean (is : List I) (w f g : I → Rat) :
    mean is w (shift f g) =
      mean is w f - mean is w g := by
  have h : shift f g =
      fun i => f i + (-1) * g i := by
    funext i
    unfold shift
    grind
  rw [h, mean_add, mean_factor]
  grind

theorem difference (is : List I) (w f g k : I → Rat) :
    inner is w (shift f g) k =
      inner is w f k - inner is w g k := by
  unfold inner
  rw [← subtract_mean]
  congr 1
  funext i
  unfold prod shift
  grind

theorem symmetry (is : List I) (w f g : I → Rat) :
    inner is w f g = inner is w g f := by
  unfold inner
  congr 1
  funext i
  unfold prod
  grind

theorem adjust_inner (is : List I)
    (w v h k : I → Rat) (t : Rat) :
    inner is w v (adjusted t h k) =
      inner is w v k - t * inner is w v h := by
  unfold inner
  rw [← mean_factor, ← subtract_mean]
  congr 1
  funext i
  unfold prod shift adjusted
  grind

theorem decomposition (is : List I)
    (w v u h k : I → Rat) (t : Rat) :
    mean is w (perturbed t v u h k) =
      inner is w v u - inner is w h u -
      inner is w v (adjusted t h k) +
      inner is w h (adjusted t h k) := by
  change inner is w (shift v h)
    (shift u (adjusted t h k)) = _
  rw [difference, symmetry is w v, symmetry is w h,
    difference, difference]
  rw [symmetry is w u v, symmetry is w u h,
    symmetry is w (adjusted t h k) v,
    symmetry is w (adjusted t h k) h]
  grind

/-!
## Population orthogonality

The next statements are deterministic implications.
For the population interpretation assume the three
orthogonality equations below. They need not hold
on the realized validation fold.
-/

theorem remainder (is : List I)
    (w v u h k : I → Rat) (t : Rat)
    (hu : inner is w h u = 0)
    (hv : inner is w v k = 0)
    (hm : inner is w v h = 0) :
    mean is w (perturbed t v u h k) -
      inner is w v u = inner is w h (adjusted t h k) := by
  rw [decomposition, adjust_inner is w v, hu, hv, hm]
  grind

def times (a : Rat) (f : I → Rat) := fun i => a * f i

theorem quadratic (is : List I)
    (w v u h k : I → Rat) (t a : Rat)
    (hu : inner is w h u = 0)
    (hv : inner is w v k = 0)
    (hm : inner is w v h = 0) :
    mean is w (perturbed t v u (times a h) (times a k))
      - inner is w v u =
        a^2 * inner is w h (adjusted t h k) := by
  have eq : perturbed t v u (times a h) (times a k) =
      fun i => prod v u i +
        ((-a) * prod h u i +
        ((-a) * prod v (adjusted t h k) i +
        a^2 * prod h (adjusted t h k) i)) := by
    funext i
    unfold perturbed prod shift times adjusted
    grind
  have hz := adjust_inner is w v h k t
  unfold inner at *
  rw [eq, mean_add, mean_add, mean_add, mean_factor,
    mean_factor, mean_factor]
  grind

/-!
## A finite product bound

Nonnegative weights give a positive quadratic
form, even if some observations have zero mass.
Completing a square gives a two-sided bound with
a free scale. This is enough for multiplying
prediction rates without requiring square roots
in the coefficient field.
-/

theorem sq_pos (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have hp := Rat.mul_nonneg hn hn
    grind

theorem energy (is : List I) (w f : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i) :
    0 ≤ inner is w f f := by
  unfold inner mean
  rw [← zero_total is]
  apply mono
  intro i hi
  exact Rat.mul_nonneg (hw i hi) (sq_pos (f i))

theorem bound (is : List I) (w h g : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i) (a : Rat) :
    2*a * inner is w h g ≤
      a^2 * inner is w h h + inner is w g g := by
  have hp := energy is w (shift g (times a h)) hw
  have he :
      prod (shift g (times a h)) (shift g (times a h)) =
      fun i => a^2 * prod h h i +
        (prod g g i + (-2*a) * prod h g i) := by
    funext i
    unfold prod shift times
    grind
  unfold inner at *
  rw [he, mean_add, mean_add, mean_factor,
    mean_factor] at hp
  grind

/-!
## The estimated slope

The last identity holds on every fold, with no
independence assumption. It says exactly where
the empirical score and the denominator appear
in the estimation error. The exact equation may
fail for a software solver stopped prematurely.
-/

def equation (is : List I) (w d y : I → Rat) (b : Rat) :=
  inner is w d y - b * inner is w d d

theorem solver (is : List I) (w d y : I → Rat)
    (b t : Rat) (he : equation is w d y b = 0) :
    (b - t) * inner is w d d = equation is w d y t := by
  unfold equation at *
  grind

theorem unique (is : List I) (w d y : I → Rat)
    (b t : Rat) (he : equation is w d y b = 0)
    (ht : equation is w d y t = 0)
    (hd : 0 < inner is w d d) : b = t := by
  have hh := solver is w d y b t he
  rw [ht] at hh
  rcases Rat.mul_eq_zero.mp hh with hz | hz
  · grind
  · grind

end P15.Orthogonal

/-!
# 39. A variance calculation for auxiliary data
-/

namespace P15.Auxiliary
open P15.Discovery P15.Orthogonal

/-!
## Correcting a labeled average

The sample space here consists of possible outcomes
of the whole experiment. The vector y gives the
labeled mean across outcomes. The vectors f and g
give the corresponding prediction means on the
labeled and unlabeled samples. If their expected
values agree, any fixed gain t leaves the expected
answer unchanged. The predictor may have a large
systematic error in estimating the label.
-/

variable {I : Type}

def estimate (y f g : I → Rat) (t : Rat) :=
  fun i => y i - t * (f i - g i)

theorem unbiased (is : List I) (w y f g : I → Rat)
    (t : Rat) (he : mean is w f = mean is w g) :
    mean is w (estimate y f g t) = mean is w y := by
  change mean is w (shift y (times t (shift f g))) = _
  rw [subtract_mean]
  unfold times
  rw [mean_factor, subtract_mean, he]
  grind

theorem constant_shift (y f g : I → Rat)
    (a t : Rat) :
    estimate y (fun i => f i + a) (fun i => g i + a) t
    = estimate y f g t := by
  funext i
  unfold estimate
  grind

theorem reverse (y f g : I → Rat) (t : Rat) :
    estimate y (fun i => -f i) (fun i => -g i) (-t) =
      estimate y f g t := by
  funext i
  unfold estimate
  grind

/-!
## A quadratic risk identity

Use y for the centered labeled mean below. The
difference d is the labeled prediction average
minus the unlabeled one, so a positive weight
subtracts a multiple of d. This formulation allows
arbitrary dependence, provided the two second
moments in the calculation have been identified.
-/

def risk (is : List I) (w y d : I → Rat) (t : Rat) :=
  let e := shift y (times t d)
  inner is w e e

theorem expand_risk (is : List I) (w y d : I → Rat)
    (t : Rat) :
    risk is w y d t =
      inner is w y y - 2*t * inner is w y d +
        t^2 * inner is w d d := by
  have he :
      prod (shift y (times t d)) (shift y (times t d)) =
      fun i => prod y y i +
        ((-2*t) * prod y d i + t^2 * prod d d i) := by
    funext i
    unfold prod shift times
    grind
  unfold risk
  dsimp only
  unfold inner
  rw [he, mean_add, mean_add, mean_factor,
    mean_factor]
  grind

theorem gap (is : List I) (w y d : I → Rat)
    (b t : Rat)
    (hb : b * inner is w d d = inner is w y d) :
    risk is w y d t - risk is w y d b =
      (t-b)^2 * inner is w d d := by
  rw [expand_risk, expand_risk, ← hb]
  grind

theorem optimal (is : List I) (w y d : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i)
    (b : Rat)
    (hb : b * inner is w d d = inner is w y d)
    (t : Rat) :
    risk is w y d b ≤ risk is w y d t := by
  have h := gap is w y d b t hb
  have he := energy is w d hw
  have hn := Rat.mul_nonneg (sq_pos (t-b)) he
  grind

theorem oracle (is : List I) (w y d : I → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i)
    (hv : 0 < inner is w d d) (t : Rat) :
    risk is w y d
      (inner is w y d / inner is w d d) ≤
        risk is w y d t := by
  apply optimal is w y d hw
  exact Rat.div_mul_cancel (by grind)

/-!
## The two independent samples

Suppose f and g have already been centered. Their
orthogonality and the orthogonality of g to y are
the consequences of independence needed here.
The moment assumptions in the two-sample theorem
use a common scaling, for example multiplying all
moments by the number of labels through the weights.
The calculation does not assume unit variance.
-/

theorem cross (is : List I) (w y f g : I → Rat)
    (hz : inner is w y g = 0) :
    inner is w y (shift f g) = inner is w y f := by
  rw [symmetry, difference, symmetry is w g y,
    symmetry is w f y, hz]
  grind

theorem spread (is : List I) (w f g : I → Rat)
    (hz : inner is w f g = 0) :
    inner is w (shift f g) (shift f g) =
      inner is w f f + inner is w g g := by
  rw [difference, cross is w f f g hz]
  rw [symmetry is w g (shift f g), difference, hz]
  grind

theorem two_samples (is : List I)
    (w y f g : I → Rat) (u c v r t : Rat)
    (hy : inner is w y y = u)
    (hc : inner is w y f = c)
    (hv : inner is w f f = v)
    (hr : inner is w g g = r*v)
    (ho : inner is w y g = 0)
    (hi : inner is w f g = 0) :
    risk is w y (shift f g) t =
      u - 2*c*t + (1+r)*v*t^2 := by
  rw [expand_risk, cross is w y f g ho,
    spread is w f g hi, hy, hc, hv, hr]
  grind

theorem scaled_gap (u c v r b t : Rat)
    (hb : b * ((1+r)*v) = c) :
    (u - 2*c*t + (1+r)*v*t^2) -
    (u - 2*c*b + (1+r)*v*b^2) =
      (1+r)*v*(t-b)^2 := by
  rw [← hb]
  grind

end P15.Auxiliary

/-!
# Source guide

\[A-Stein\] Charles M. Stein. Estimation of the Mean of a Multivariate Normal Distribution. Theorem 1, Annals of Statistics 9 (1981). [Source](https://doi.org/10.1214/aos/1176345632)

\[A-JS\] W. James and C. Stein. Estimation with Quadratic Loss. Section 2, Fourth Berkeley Symposium, volume 1 (1961). [Source](https://digicoll.lib.berkeley.edu/record/112898/files/math_s4_v1_article-19.pdf)

\[A-LM\] Béatrice Laurent and Pascal Massart. Adaptive Estimation of a Quadratic Functional by Model Selection. Lemma 1, equations (4.1) and (4.2). [Source](https://doi.org/10.1214/aos/1015957395)

\[A-DJHS\] D. L. Donoho, I. M. Johnstone, J. C. Hoch and A. S. Stern. Maximum Entropy and the Nearly Black Object. Theorem 1, equation (9), nonnegative signal model. [Source](https://doi.org/10.1111/j.2517-6161.1992.tb01864.x)

\[A-BN\] Cristina Butucea, Mohamed Ndaoud, Natalia A. Stepanova and Alexandre B. Tsybakov. Variable Selection with Hamming Loss. Section 4, exact recovery. [Source](https://arxiv.org/abs/1512.01832)

\[A-Yu\] Bin Yu. Assouad, Fano, and Le Cam. Festschrift for Lucien Le Cam (1997), 423–435. [Source](https://doi.org/10.1007/978-1-4612-1880-7_29)

\[A-YB\] Y. Yang and A. Barron. Information-Theoretic Determination of Minimax Rates of Convergence. Section 2, metric entropy and information. [Source](https://people.eecs.berkeley.edu/~jordan/courses/210B-spring06/readings/yang-barron.pdf)

\[A-DJ\] David Donoho and Jiashun Jin. Higher Criticism for Detecting Sparse Heterogeneous Mixtures. Section 1, detection boundary and Theorem 1.2. [Source](https://arxiv.org/abs/math/0410072)

\[A-BM\] Peter L. Bartlett and Shahar Mendelson. Rademacher and Gaussian Complexities: Risk Bounds and Structural Results. Journal of Machine Learning Research 3 (2002), 463–482. [Source](https://jmlr.csail.mit.edu/papers/v3/bartlett02a.html)

\[A-Dudley\] R. M. Dudley. The Sizes of Compact Subsets of Hilbert Space and Continuity of Gaussian Processes. Journal of Functional Analysis 1 (1967), 290–330. [Source](https://doi.org/10.1016/0022-1236(67)90017-1)

\[A-LB\] Gilbert Leung and Andrew R. Barron. Information Theory and Mixing Least-Squares Regressions. Theorem 1 and exponential weights, equation (16). [Source](https://www.stat.yale.edu/~arb4/publications_files/InformationTheoryAndMixingLeastSquaresRegressions.pdf)

\[A-RV\] James Robins and Aad van der Vaart. Adaptive Nonparametric Confidence Sets. Annals of Statistics 34 (2006), testing and confidence diameter. [Source](https://arxiv.org/abs/math/0605473)

\[B-T\] R. Tibshirani. Regression Shrinkage and Selection via the Lasso. Journal of the Royal Statistical Society B 58 (1996), pp. 267–288. [Source](https://doi.org/10.1111/j.2517-6161.1996.tb02080.x)

\[B-Unique\] R. J. Tibshirani. The Lasso Problem and Uniqueness. §§2–3. [Source](https://arxiv.org/abs/1206.0313)

\[B-BRT\] P. J. Bickel, Y. Ritov and A. B. Tsybakov. Simultaneous Analysis of Lasso and Dantzig Selector. §§3 and 6–7. [Source](https://arxiv.org/abs/0801.1095)

\[B-RWY\] G. Raskutti, M. J. Wainwright and B. Yu. Restricted Eigenvalue Properties for Correlated Gaussian Designs. Theorem 1, equation (3). [Source](https://www.jmlr.org/papers/v11/raskutti10a.html)

\[B-ZY\] P. Zhao and B. Yu. On Model Selection Consistency of Lasso. Journal of Machine Learning Research 7 (2006), pp. 2541–2563. [Source](https://jmlr.org/papers/v7/zhao06a.html)

\[B-W\] M. J. Wainwright. Sharp Thresholds for High-Dimensional and Noisy Recovery of Sparsity. Gaussian ensemble analysis. [Source](https://arxiv.org/abs/math/0605740)

\[B-Root\] A. Belloni, V. Chernozhukov and L. Wang. Square-Root Lasso. Pivotal Recovery of Sparse Signals via Conic Programming. §§1–3. [Source](https://arxiv.org/abs/1009.5689)

\[B-Slope\] M. Bogdan, E. van den Berg, C. Sabatti, W. Su and E. J. Candès. SLOPE. Adaptive Variable Selection via Convex Optimization. Theorem 1.1 and §2. [Source](https://arxiv.org/abs/1407.3824)

\[B-Su\] W. Su and E. Candès. SLOPE Is Adaptive to Unknown Sparsity and Asymptotically Minimax. Theorem 1.1. [Source](https://arxiv.org/abs/1503.08393)

\[B-Group\] M. Yuan and Y. Lin. Model Selection and Estimation in Regression with Grouped Variables. Journal of the Royal Statistical Society B 68 (2006), pp. 49–67. [Source](https://doi.org/10.1111/j.1467-9868.2005.00532.x)

\[B-Neg\] S. N. Negahban, P. Ravikumar, M. J. Wainwright and B. Yu. A Unified Framework for High-Dimensional Analysis of M-Estimators with Decomposable Regularizers. §§2–3. [Source](https://arxiv.org/abs/1010.2731)

\[B-Bach\] F. Bach. Self-Concordant Analysis for Logistic Regression. §2, Proposition 1. [Source](https://arxiv.org/abs/0910.4627)

\[B-VdG\] S. van de Geer, P. Bühlmann, Y. Ritov and R. Dezeure. On Asymptotically Optimal Confidence Regions and Tests for High-Dimensional Models. §2, nodewise regression. [Source](https://arxiv.org/abs/1303.0518)

\[B-JM\] A. Javanmard and A. Montanari. Confidence Intervals and Hypothesis Testing for High-Dimensional Regression. Construction of the debiased estimator. [Source](https://arxiv.org/abs/1306.3171)

\[B-CG\] T. T. Cai and Z. Guo. Confidence Intervals for High-Dimensional Linear Regression. Minimax Rates and Adaptivity. Equation (2.4), Theorem 1 and Corollary 1. [Source](https://arxiv.org/abs/1506.05539)

\[C-KL\] V. Koltchinskii and K. Lounici. Concentration inequalities and moment bounds for sample covariance operators. Theorem 4 and Corollary 2. [Source](https://arxiv.org/abs/1405.2468)

\[C-BL\] P. J. Bickel and E. Levina. Covariance regularization by thresholding. §2, Theorem 1. [Source](https://arxiv.org/abs/0901.3079)

\[C-CL\] T. Cai, W. Liu and X. Luo. A constrained ℓ1 minimization approach to sparse precision matrix estimation. §§2–3 and proof of Theorem 1. [Source](https://arxiv.org/abs/1102.2233)

\[C-RW\] P. Ravikumar, M. J. Wainwright, G. Raskutti and B. Yu. High-dimensional covariance estimation by minimizing ℓ1-penalized log-determinant divergence. §§2–3. [Source](https://arxiv.org/abs/0811.3628)

\[C-YWS\] Y. Yu, T. Wang and R. J. Samworth. A useful variant of the Davis–Kahan theorem for statisticians. §2, Theorem 2. [Source](https://arxiv.org/abs/1405.0680)

\[C-Paul\] D. Paul. Asymptotics of sample eigenstructure for a large dimensional spiked covariance model. Statistica Sinica 17 (2007), Theorems 1, 2 and 4. [Source](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A17n418.pdf)

\[C-CMW\] T. T. Cai, Z. Ma and Y. Wu. Sparse PCA. Optimal rates and adaptive estimation. §1, Theorem 1. [Source](https://arxiv.org/abs/1211.1309)

\[C-GMZ\] C. Gao, Z. Ma and H. H. Zhou. Sparse CCA. Adaptive estimation and computational barriers. §5.1, Theorems 5.3 and 5.4 and §8. [Source](https://arxiv.org/abs/1409.8565)

\[C-GD\] M. Gavish and D. L. Donoho. Optimal shrinkage of singular values. §§3–4, Lemmas 1–4. [Source](https://arxiv.org/abs/1405.7511)

\[C-Klo\] O. Klopp. Noisy low-rank matrix completion with general sampling distribution. §3, Theorem 7. [Source](https://arxiv.org/abs/1203.0108)

\[C-LM\] G. Lugosi and S. Mendelson. Sub-Gaussian estimators of the mean of a random vector. Theorem 1. [Source](https://arxiv.org/abs/1702.00482)

\[C-AZ\] P. Abdalla and N. Zhivotovskiy. Covariance estimation. Optimal dimension-free guarantees for adversarial corruption and heavy tails. Theorems 1, 4 and 5. [Source](https://arxiv.org/abs/2205.08494)

\[D-AC\] V. Chernozhukov, D. Chetverikov and K. Kato. Comparison and anti-concentration bounds for maxima of Gaussian random vectors. Theorems 1–3. [Source](https://arxiv.org/abs/1301.4807)

\[D-CLT\] V. Chernozhukov, D. Chetverikov and K. Kato. Central limit theorems and bootstrap in high dimensions. Hyperrectangles and multiplier bootstrap. [Source](https://arxiv.org/abs/1412.3661)

\[D-Refine\] V. Chernozhukov, D. Chetverikov, K. Kato and Y. Koike. Improved central limit theorem and bootstrap approximations in high dimensions. Randomized replacement. [Source](https://arxiv.org/abs/1912.10529)

\[D-Sharp\] V. Chernozhukov, D. Chetverikov, K. Kato and Y. Koike. Sharp high-dimensional Gaussian approximations over rectangles without covariance restrictions. Preprint, 2026. [Source](https://arxiv.org/abs/2611.21474)

\[D-Rare\] V. Chernozhukov and D. Chetverikov. High-dimensional moderate deviations and Gaussian bootstrap over rectangles. Replication and relative error. Preprint, 2026. [Source](https://arxiv.org/abs/2612.11551)

\[D-Poly\] J. D. Lee, D. L. Sun, Y. Sun and J. E. Taylor. Exact post-selection inference, with application to the Lasso. Polyhedral conditioning and sign events. [Source](https://arxiv.org/abs/1311.6238)

\[D-Length\] D. Kivaranovic and H. Leeb. On the length of post-model-selection confidence intervals conditional on polyhedral constraints. Truncation and interval length. [Source](https://arxiv.org/abs/1803.01665)

\[D-BH\] Y. Benjamini and Y. Hochberg. Controlling the false discovery rate. A practical and powerful approach to multiple testing. JRSS B 57 (1995), 289–300. [Source](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x)

\[D-BY\] Y. Benjamini and D. Yekutieli. The control of the false discovery rate in multiple testing under dependency. Annals of Statistics 29 (2001), 1165–1188. [Source](https://www.math.tau.ac.il/~ybenja/MyPapers/benjamini_yekutieli_ANNSTAT2001.pdf)

\[D-ER\] R. Wang and A. Ramdas. False discovery rate control with e-values. Self-consistency and e-BH under arbitrary dependence. [Source](https://arxiv.org/abs/2009.02824)

\[D-K\] R. F. Barber and E. J. Candès. Controlling the false discovery rate via knockoffs. The knockoff+ filter with fixed design. [Source](https://arxiv.org/abs/1404.5609)

\[D-MX\] E. Candès, Y. Fan, L. Janson and J. Lv. Panning for gold. Model-X knockoffs for high-dimensional controlled variable selection. Pairwise exchangeability and conditional nulls. [Source](https://arxiv.org/abs/1610.02351)

\[D-DK\] Z. Ren and R. F. Barber. Derandomized knockoffs. Leveraging e-values for false discovery rate control. Evidence aggregation. [Source](https://arxiv.org/abs/2205.15461)

\[D-Rob\] R. F. Barber, E. J. Candès and R. J. Samworth. Robust inference with knockoffs. Sensitivity to estimated conditionals. [Source](https://arxiv.org/abs/1801.03896)

\[D-DML\] V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins. Double/debiased machine learning for treatment and causal parameters. Partially linear regression. [Source](https://arxiv.org/abs/1608.00060)

\[D-Split\] J. Lei, M. G’Sell, A. Rinaldo, R. J. Tibshirani and L. Wasserman. Distribution-free predictive inference for regression. Split conformal bands. [Source](https://arxiv.org/abs/1604.04173)

\[D-Cond\] R. F. Barber, E. J. Candès, A. Ramdas and R. J. Tibshirani. The limits of distribution-free conditional predictive inference. Conditional guarantees over classes of sets. [Source](https://arxiv.org/abs/1903.04684)

\[D-Shift\] R. J. Tibshirani, R. F. Barber, E. J. Candès and A. Ramdas. Conformal prediction under covariate shift. Weighted exchangeability. [Source](https://arxiv.org/abs/1904.06019)

\[D-Risk\] A. N. Angelopoulos, S. Bates, A. Fisch, L. Lei and T. Schuster. Conformal risk control. Monotone losses and finite-sample correction. [Source](https://arxiv.org/abs/2208.02814)

\[D-PPI\] A. N. Angelopoulos, S. Bates, C. Fannjiang, M. I. Jordan and T. Zrnic. Prediction-powered inference. Mean estimation and estimating equations. [Source](https://arxiv.org/abs/2301.09633)

\[D-Plus\] A. N. Angelopoulos, J. C. Duchi and T. Zrnic. PPI++. Efficient prediction-powered inference. Tuning and variance reduction. [Source](https://arxiv.org/abs/2311.01453)

\[D-EL\] G. Wang, M. Wen and C. Zou. Empirical likelihood meets prediction-powered inference. Preprint on stacked moment constraints. [Source](https://arxiv.org/abs/2512.16363)

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

Active sets · 9.4, 12.1, 26.5

Adaptation to sparsity · 8.3, 13.5

Admissibility · 1.1, 1.3

Adversarial contamination · 24.1, 24.2, 24.5

Anti-concentration · 25.1

Approximate sparsity · 3.3, 10.4, 18.2

Assouad method · 4.6

Auxiliary predictions · 31.1, 31.4, 39.1

Bayes risk · 1.1, 1.2, 5.4

Benjamini-Hochberg procedure · 13.5, 27.1

Benjamini-Yekutieli correction · 27.2, 32.2

Bernstein inequality · 2.4

Bias correction · 16.2, 16.3, 31.1

Block thresholding · 14.2

Bounded differences · 7.3

Calibration samples · 30.1, 30.3, 37.3

Canonical links · 15.6

Centering · 17.4, 17.5, 35.2

Chaining · 7.5, 7.6

Chi-square concentration · 2.5, 17.2

Chi-square divergence · 4.4, 4.5, 6.1

CLIME · 19.2

Column normalization · 11.3, 11.4

Compatibility constant · 10.2, 10.3, 10.5

Computational lower bounds · 21.6

Conditional coverage · 30.3, 32.4

Conditional independence · 19.1, 28.1

Cone constraint · 10.1, 11.2, 34.4

Confidence diameter · 8.5

Confidence intervals · 16.5, 16.6, 26.4

Confidence spending · 2.7

Conformal prediction · 30.1, 30.2, 30.4

Conformal risk control · 30.5

Contraction inequality · 7.4

Coordinate descent · 9.2

Correlated designs · 11.6, 16.4

Correlation thresholding · 18.3

Covariance estimation · 17.1, 17.3, 18.2, 24.4

Covariance thresholding · 18.1, 18.2

Covariate shift · 30.4

Covering numbers · 7.5, 7.6, 23.4

Cross-fitting · 29.3, 29.4

Davis-Kahan bounds · 20.2

Debiased Lasso · 16.2, 16.4, 16.5

Decision rules · 1.1, 4.2, 33.4

Decomposable penalties · 14.5, 14.6

Dependence in multiple testing · 27.2, 32.2, 36.3

Detection boundary · 6.2, 6.5

Diagonal screening · 21.5

Dual certificates · 9.3, 34.2

E-values · 27.3, 27.4, 28.4, 36.2

Effective rank · 17.1, 17.3, 24.5

Eigenvector perturbation · 20.3, 20.5

Empirical processes · 7.1, 7.2, 7.5

Empirical risk minimization · 7.1, 23.3

Entropy integral · 7.5

Exact support recovery · 3.4, 3.5, 12.2, 21.5

Exceedance counts · 6.3, 6.4

Exchangeability · 28.1, 30.1, 30.5

Exponential weights · 8.2, 8.4

False discovery proportion · 27.1, 27.5, 36.2

False discovery rate · 27.1, 27.2, 28.4, 36.3

Fano inequality · 5.2, 5.3

Fitted model size · 10.6

Gaussian approximation · 25.3, 25.4

Gaussian comparison · 25.3

Gaussian knockoffs · 28.2

Gaussian maxima · 2.1, 2.2, 25.1

Gaussian random design · 11.1, 11.6

Gaussian sequence model · 1.2, 3.2, 5.4

Gaussian tail bounds · 2.1, 3.5, 6.2

Graphical Lasso · 19.3, 19.5

Group Lasso · 14.1, 14.3, 14.4

Hamming distance · 5.3

Hard thresholding · 3.1, 18.2, 22.6

Heavy tails · 24.1, 24.4

Hellinger distance · 4.4

Hessian comparison · 15.3, 15.7

Higher criticism · 6.2, 6.4

Honest confidence sets · 8.5, 16.6

Importance weighting · 23.5, 30.4

Irrepresentable condition · 12.1, 12.4

Isotonic regression · 13.4

James-Stein estimator · 1.3, 1.5

Karush-Kuhn-Tucker conditions · 9.1, 16.4

Lasso · 9.1, 9.5, 10.2, 34.3

Le Cam method · 4.2, 4.3, 33.4

Likelihood curvature · 15.2, 15.3

Likelihood ratios · 4.4, 6.1, 12.6, 27.3

Localization · 15.4

Log-sum-exp smoothing · 25.2

Logistic regression · 15.1, 15.4, 15.5

Low-rank denoising · 22.2, 22.3

Matrix completion · 23.1, 23.4, 23.6

Median of means · 24.2, 24.3

Mills ratio · 2.1

Minimax risk · 1.1, 1.2, 5.3, 21.4

Minimum signal strength · 3.5, 12.2, 12.5

Mixture priors · 4.5, 5.4, 8.5

Model aggregation · 8.2, 8.3, 8.4

Model-X knockoffs · 28.1, 28.3, 28.5

Multiplier bootstrap · 25.5

Mutual information · 5.1, 5.2

Neyman orthogonality · 29.2, 38.2

Nodewise regression · 16.4, 19.4

Nuclear norm · 14.6, 22.3, 23.6

Nuisance estimation · 29.2, 29.5, 32.3

Operator norm · 17.2, 18.1, 22.2

Oracle inequalities · 8.2, 10.5, 22.3

Orthogonal transformations · 1.2, 1.4, 17.5

P-values · 27.1, 27.2, 27.4

Packings · 5.3, 11.5

Partial correlation · 19.1

Partially linear model · 29.1, 29.4, 38.4

Penalty path · 9.4

Pivotal scores · 13.1, 13.6

Planted clique hypothesis · 21.6

Polyhedral selection · 26.3, 26.5

Positive semidefinite correction · 18.5

Post-selection inference · 26.1, 26.3, 32.1

Posterior mean · 1.1, 5.4

Precision matrix · 19.1, 19.2, 19.4

Prediction error · 9.5, 10.2, 14.4

Prediction-powered inference · 31.1, 31.2, 32.5

Principal angles · 20.1

Principal component analysis · 20.1, 20.2, 21.1

Product rate conditions · 29.4, 32.3, 38.3

Quadratic forms · 2.5, 2.8, 20.4, 24.4

Quadratic loss · 1.1, 4.3, 33.3

Rademacher averages · 7.2, 7.3, 7.4

Reconstruction risk · 20.2, 20.4, 22.4

Relative entropy · 4.4, 5.1, 21.4

Restricted eigenvalues · 10.2, 11.2, 15.4

Robust covariance · 24.4, 24.5

Robust mean estimation · 24.2, 24.3

Sample size requirements · 5.5, 11.5, 21.3

Sample splitting · 8.5, 26.2, 29.3

Scatter matrix · 17.4, 35.2, 35.3

Second moment method · 4.5, 6.1, 6.2

Separation in logistic models · 15.5

Shrinkage bias · 3.6, 16.1, 22.4

Sign flips · 28.1, 28.4

Sign recovery · 12.1, 12.2, 19.5

Signed witness · 12.1, 12.2

Simultaneous bands · 25.5, 25.6

Singular value shrinkage · 22.3, 22.5

SLOPE · 13.3, 13.4, 13.5

Soft thresholding · 3.1, 9.2, 14.2, 22.3

Sorted penalties · 13.3, 13.4

Sparse isometry · 11.1, 11.5

Sparse mixtures · 6.1, 6.2, 6.6

Sparse normal means · 3.2, 5.3, 5.4

Sparse PCA · 21.3, 21.4, 21.6

Spiked covariance model · 21.1, 21.2

Square-root Lasso · 13.1, 13.2, 13.6

Standardization · 11.4, 18.3

Stein risk estimate · 1.3, 8.1, 8.2

Step-up procedures · 27.1, 27.3, 36.4

Studentization · 29.5

Subgaussian variables · 2.3, 7.2

Symmetrization · 7.2

Testing errors · 4.1, 6.2, 12.5, 33.2

Total variation · 4.1, 4.4, 8.5, 33.1

Truncated likelihood · 6.2

Truncated normal pivot · 26.3, 26.4

Uniform deviations · 7.1, 7.3

Unlabeled data · 31.1, 31.3

Unobserved entries · 23.2, 23.7

Validation samples · 18.4, 20.4, 23.7

Variance estimation · 2.6, 17.2, 24.4

Weight estimation · 31.3, 31.4, 39.2, 39.3

Weighted ranks · 30.4, 37.1, 37.4

-/
