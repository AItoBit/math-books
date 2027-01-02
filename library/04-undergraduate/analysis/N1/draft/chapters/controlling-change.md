# Controlling a change

**Prerequisites.** [Secants and local bounds](secants-local-bounds.md),
the triangle inequality and Rolle's theorem. For Rolle's theorem, recall
that a function continuous on a closed interval with equal endpoint values
and differentiable on the open interval has an interior zero derivative.
The standard proof uses the extreme value theorem and Fermat's theorem:
if the function is constant every interior point works; otherwise a
maximum above the common endpoint value or a minimum below it is attained
inside, where Fermat's theorem gives zero derivative.

An input measured with error can be fed through a nonlinear function.
How large can the resulting error in output be? You will prove a sharp
bound for the square, exhibit what fails without an interval restriction,
and then obtain a general bound from derivative information in the interior.

## Exact factorization and uniform control

**N1-CC-01 · A bound for the square.** Let \(|x|,|y|\le M\). Then
\[
|y^2-x^2|\le 2M|y-x|.
\]
By factorization and multiplicativity of absolute value, the left side is
\(|y-x|\,|y+x|\). The triangle inequality gives
\(|y+x|\le|y|+|x|\le 2M\). Multiply by the nonnegative \(|y-x|\).
This proof covers \(x=y\) and \(M=0\), where both sides vanish.
The coefficient controls every pair on \([-M,M]\). A coefficient
of this kind is called a Lipschitz bound on that interval. \(\square\)

**N1-CC-02 · Sharpness on a bounded interval.** Assume \(M>0\).
For every real \(C<2M\), there is an \(x\in[0,M)\) with
\[
C|M-x|<|M^2-x^2|.
\]
To see how a pair could defeat \(C\), notice that dividing the change
by the distance gives \(M+x\) for \(0\le x<M\). Take
\(\delta=\min\{M,(2M-C)/2\}\) and set \(x=M-\delta\).
Both entries in the minimum are positive, so \(\delta>0\), while
\(\delta\le M\) gives \(x\ge0\). The bound on \(\delta\) gives
\(M+x=2M-\delta\ge (2M+C)/2>C\).
Multiplying by \(M-x>0\) and using the factorization proves the strict
inequality. Lean checks the witness and the sign of each absolute value
before the last multiplication. Together with N1-CC-01 this proves that
\(2M\) is the smallest admissible bound for \(M>0\). On the singleton
\(M=0\), zero is the smallest nonnegative Lipschitz bound. \(\square\)

**N1-CC-03 · Counterexample to a global bound.** For any proposed real
coefficient \(C\), set \(x=|C|+1\) and \(y=x+1\). Their distance is
one. Both endpoints are positive, and factorization gives absolute
change \(y+x=2|C|+3>C\), since \(|C|\ge C\) and \(|C|\ge0\).
This provides a pair defeating any proposed global coefficient,
even when the two readings are exactly one unit apart. \(\square\)

## From a derivative to an endpoint estimate

**N1-CC-04 · Mean value theorem.** Let \(a<b\). Suppose \(f\) is
continuous on \([a,b]\) and has derivative \(D(t)\) for every
\(t\in(a,b)\). Then some \(c\in(a,b)\) satisfies \(D(c)=S_f(a,b)\).

The proof removes the chord's slope to create equal endpoint values.
Write \(m=S_f(a,b)\), so \(m(b-a)=f(b)-f(a)\). Define
\(g(t)=f(t)-mt\). Both terms of \(g\) are continuous on \([a,b]\),
and \(g(b)-g(a)=f(b)-f(a)-m(b-a)=0\). At each interior point,
subtracting the derivative of \(mt\) gives \(g'(t)=D(t)-m\).
Rolle's theorem supplies an interior \(c\) with \(g'(c)=0\), hence
\(D(c)=m\). Lean constructs \(g\), checks continuity and its endpoint
identity, and passes its derivative explicitly to Rolle's theorem.
No derivative at either endpoint is needed. \(\square\)

**N1-CC-05 · Bounded derivative controls the change.** Let \(a\le b\).
Under the continuity and interior derivative hypotheses above, if
\(|D(t)|\le K\) for every \(t\in(a,b)\), then
\[
|f(b)-f(a)|\le K |b-a|.
\]
If \(a=b\), both sides are zero and the interior hypothesis is vacuous.
For \(a<b\), choose the point supplied by the mean value theorem.
Multiplication by the nonzero run gives
\(f(b)-f(a)=D(c)(b-a)\). Taking absolute values and multiplying
\(|D(c)|\le K\) by the nonnegative distance proves the bound.
Lean makes the endpoint split before using the theorem and cancels no
factor in the equal-endpoint case. \(\square\)

The factorization proof for the square guides the use of this general
result. Identify the factor that measures the distance, then bound the
remaining rate on the whole allowed interval. The bound controls the
output error even when the intermediate point cannot be located.

## Exercises

### E1 · ★ Calibrate the square

On \([-3,3]\), give a uniform Lipschitz bound for the square.
[Solution](#solution-e1)

**Hint 1.** Express the interval restriction using absolute values.

**Hint 2.** Substitute the resulting radius in N1-CC-01.

### E2 · ★★★ Meter a cubic

Let \(-1\le a\le b\le 1\). Prove that the change in the cubic from
\(a\) to \(b\) has magnitude at most \(3|b-a|\).
[Solution](#solution-e2)

**Hint 1.** The product \((1+t)(1-t)\) is nonnegative inside the interval.

**Hint 2.** Bound the magnitude of the cubic derivative before using N1-CC-05.

### E3 · ★★★ A zero rate

Suppose \(a\le b\), \(f\) is continuous on \([a,b]\) and its
derivative is zero on \((a,b)\). Prove that the endpoint values coincide,
including on an interval of length zero. [Solution](#solution-e3)

**Hint 1.** Treat a zero slope as a bound on the magnitude of the derivative.

**Hint 2.** Use the characterization of a real number whose absolute value is zero.

## Solutions

### Solution E1

Membership in \([-3,3]\) gives \(|x|,|y|\le3\). Substituting
\(M=3\) gives \(|y^2-x^2|\le6|y-x|\). This one coefficient applies
even if the two readings are on opposite sides of zero.
[Exercise](#e1---calibrate-the-square)

### Solution E2

The cubic is a polynomial and is continuous on \([a,b]\). Its derivative
at \(t\) is \(3t^2\), as established in N1-SL-07. For \(a<t<b\),
both \(1+t\) and \(1-t\) are nonnegative by the endpoint bounds.
Their product equals \(1-t^2\), so \(t^2\le1\). Thus
\(|3t^2|=3t^2\le3\). Apply N1-CC-05 with \(K=3\). Its equal-endpoint
case applies when \(a=b\). [Exercise](#e2---meter-a-cubic)

### Solution E3

Set \(D(t)=0\) and \(K=0\) in the derivative bound.
Then \(|f(b)-f(a)|\le0\). Absolute values are nonnegative, so
\(|f(b)-f(a)|=0\), whence \(f(b)-f(a)=0\). The bound already treats
\(a=b\). [Exercise](#e3---a-zero-rate)
