# The square function

A square tile has side length \(x\). What does its area change per unit of added side length as the addition gets smaller? Allowing real \(x\) and signed increments gives the same question about secant slopes on the graph of \(t\mapsto t^2\). The algebra below applies even at \(x=0\) and to negative \(x\). You should be able to compute the slope from either side and say exactly where division requires a hypothesis.

**N1-SQ-01 · Definition.** For \(f:\mathbb R\to\mathbb R\), base point \(x\), and nonzero increment \(h\), its increment quotient is
\[
Q_f(x,h)=\frac{f(x+h)-f(x)}{h}.
\]
This is the secant slope from \(x\) to \(x+h\). Lean uses a total quotient of type \(\mathbb R\to\mathbb R\) once \(f,x\) are fixed. Every secant statement below restricts that function to \(h\ne0\).

[Figure SQ.1 — A secant through the two points on a square graph](../figures/square-secant.svg) shows the sign convention for a positive increment.

**N1-SQ-02 · Derivative criterion.** The function has derivative \(m\) at \(x\) exactly when \(Q_f(x,h)\to m\) as \(h\to0\) through nonzero real numbers. Mathlib gives the equivalent punctured-neighborhood criterion with the inverse increment multiplying the change in function value. To pass to the quotient form, rewrite division by \(h\) as multiplication by \(h^{-1}\), then commute the real factors. This preserves the source and target neighborhoods in both directions. In the formal statement, \(\mathcal N[\ne]0\) denotes the punctured neighborhood filter. \(\square\)

**N1-SQ-03 · Exact secant slope.** For \(h\ne0\), the square has \(Q_f(x,h)=2x+h\). Expanding gives \((x+h)^2-x^2=2xh+h^2=(2x+h)h\). Divide by the nonzero \(h\). Lean multiplies the proposed quotient by \(h\) to reduce the proof to precisely this polynomial identity. \(\square\)

**N1-SQ-04 · Derivative of the square.** The derivative at any real \(x\) is \(2x\).

*Proof.* By N1-SQ-03 the quotient agrees at every nonzero increment with the continuous affine function \(h\mapsto 2x+h\). Its value at zero is \(2x\), so its limit is \(2x\) on all increments and hence also on the punctured neighborhood. Replacing the affine function by the quotient there preserves the limit. Apply N1-SQ-02. Lean uses continuity of a constant plus the identity, restricts the limit, and then checks agreement before transferring it. This argument establishes the derivative before the later uses of power and product rules. \(\square\)

**N1-SQ-05 · A failed extension.** At \(x=3\) the quotient's total Lean definition gives \(Q_f(3,0)=0/0=0\), whereas the affine formula gives \(6\). The two values differ since \(6>0\). This is a counterexample to removing the nonzero-increment hypothesis from N1-SQ-03 for the Lean function. The derivative still uses a limit over the punctured domain. \(\square\)

## Problems

**N1-SQ-E1 · ★ A point derivative.** Find the derivative at \(x=3\). See [Solution E1](#solution-e1).

- Hint 1. Recall which variable in N1-SQ-04 is the base point.
- Hint 2. Substitute the base point for \(x\) before simplifying.

**N1-SQ-E2 · ★★ Error in a measured slope.** At \(x=3\), prove that the absolute discrepancy between the secant slope at any nonzero \(h\) and the derivative is exactly \(|h|\). See [Solution E2](#solution-e2).

- Hint 1. Use the same error expression for positive and negative increments.
- Hint 2. Substitute the exact quotient into \(|Q_f(3,h)-6|\).

## Solutions

### Solution E1

For [N1-SQ-E1](#problems), N1-SQ-04 gives a derivative of \(2\cdot3\), which equals \(6\). Here \(h\) is the increment tending to zero and \(3\) is fixed. \(\square\)

### Solution E2

For [N1-SQ-E2](#problems), N1-SQ-03 gives \(Q_f(3,h)=6+h\), so the discrepancy is \(|(6+h)-6|=|h|\). The same equality handles a secant from the left. For an error strictly below a positive tolerance \(\varepsilon\), one can therefore take any increment with \(0<|h|<\varepsilon\). \(\square\)
