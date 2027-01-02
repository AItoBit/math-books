# A changing population

Suppose \(t\in[0,1]\) is the occupied fraction of a resource. In a simple growth model, \(rt(1-t)\) multiplies the occupied fraction by the free fraction and a fixed rate \(r\). The polynomial is also defined for every real \(t\), which lets us prove a global bound. The derivative measures how the growth expression responds to a change in fraction. The maximum is a separate question about its values.

**N1-LG-01 · Endpoint values.** For every real \(r\), the model has value zero at both endpoints. At \(t=0\), the occupied factor is zero, and at \(t=1\), the free factor is zero. In either case the product vanishes. \(\square\)

**N1-LG-02 · Derivative.** At any real \(x\), the derivative of \(g(t)=rt(1-t)\) is \(r(1-2x)\).

*Proof.* The first factor \(rt\) has derivative \(r\). The second factor \(1-t\) has derivative \(-1\), since 1 is constant and the identity has derivative 1. By the product rule the derivative is \(r(1-x)+(rx)(-1)=r(1-2x)\). The formal proof builds the two factor derivatives separately and then multiplies, before aligning the algebra with the displayed formula. \(\square\)

**N1-LG-03 · How the slope changes.** If \(r>0\), the derivative is positive exactly when \(x<1/2\) and negative exactly when \(x>1/2\). Divide each strict comparison by \(r>0\), preserving its direction. Then \(0<1-2x\) is equivalent to \(x<1/2\), and \(1-2x<0\) to \(1/2<x\). The strict signs are meaningful on both sides of the physical interval's midpoint. \(\square\)

**N1-LG-04 · Distance from the midpoint value.** For every real \(r,x\),
\[
r/4-rt(1-t)\big|_{t=x}=r(x-1/2)^2.
\]
Expanding the square on the right gives \(r(x^2-x+1/4)\), which is the left side after distributing \(-rx\) in the product. At \(x=1/2\) the right side is zero, so \(r/4\) is attained there. \(\square\)

**N1-LG-05 · A unique maximum for positive rate.** If \(r>0\), the largest value of \(g\) over the real line is \(r/4\), attained exactly at \(x=1/2\). This point belongs to \([0,1]\), so it also maximizes the model on the physical interval.

*Proof.* By N1-LG-04 the difference \(r/4-g(x)\) is nonnegative, since it is a positive constant times a square. If \(x\ne1/2\), the square is positive, making the comparison strict. At \(x=1/2\), the difference is zero. Thus both the global inequality and its equality case follow directly from the same identity. Lean first proves the upper bound and then checks the equality condition in both directions. \(\square\)

## Problems

**N1-LG-E1 · ★ A stationary point for every rate.** Compute the derivative at \(x=1/2\) for arbitrary real \(r\). See [Solution E1](#solution-e1).

- Hint 1. Use the derivative in N1-LG-02.
- Hint 2. Evaluate the expression in parentheses before multiplying by \(r\).

**N1-LG-E2 · ★★★ Reverse the rate.** For \(r<0\), prove that \(r/4\) is the minimum over the real line, attained only at \(x=1/2\). See [Solution E2](#solution-e2).

- Hint 1. Apply N1-LG-05 to the positive rate \(-r\).
- Hint 2. The new function is the negative of the old one. Negate the bound and trace equality separately.

**N1-LG-E3 · ★ Zero rate.** Find all values of the growth function for \(r=0\) and describe the set of maximizing points on \([0,1]\). See [Solution E3](#solution-e3).

- Hint 1. Inspect the constant factor of the polynomial.
- Hint 2. Check whether any value is strictly higher than another.

## Solutions

### Solution E1

For [N1-LG-E1](#problems), substitute \(x=1/2\) into \(r(1-2x)\). Twice the base point is 1, so the parenthesis and therefore the derivative are zero. The calculation does not use a sign hypothesis on \(r\). \(\square\)

### Solution E2

For [N1-LG-E2](#problems), apply N1-LG-05 to \(-r>0\) to obtain \((-r)x(1-x)\le(-r)/4\). Negation reverses the inequality and gives \(r/4\le g(x)\). If equality holds, the negated equality forces \(x=1/2\) by the positive-rate equality case. Substituting \(x=1/2\) gives equality for the original rate. \(\square\)

### Solution E3

For [N1-LG-E3](#problems), \(g(x)=0\cdot x(1-x)=0\) at every real \(x\), including all of \([0,1]\). Thus each point in the physical interval attains the largest value, zero. The pointwise equality checked in Lean applies at every candidate and every comparison point. \(\square\)
