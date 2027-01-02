# Quadratic polynomials

Changing the constant coefficient lifts a parabola vertically. Changing the other coefficients changes its sampled slopes. We will compute the derivative and use two samples at opposite increments to recover it exactly. The rules needed here are differentiation of sums and constant multiples, the derivative of the identity, and N1-SQ-04.

**N1-QP-01 · Quadratic derivative.** For real coefficients \(a,b,c\) and a real base point \(x\), the derivative of \(p(t)=at^2+bt+c\) at \(x\) is \(2ax+b\).

*Proof.* By N1-SQ-04 the square contributes \(a(2x)\) after multiplication by the constant \(a\). The identity function has derivative one, so \(bt\) contributes \(b\). The constant \(c\) contributes zero. Addition gives \(2ax+b\). Each step takes place at the same \(x\). In Lean, `const_mul`, `add` and `add_const` build these derivatives, and ring normalization aligns the coefficient order. This calculation includes \(a=0\), where the predicted derivative is the slope \(b\) of the affine function. \(\square\)

**N1-QP-02 · One sampled slope.** For real \(h\ne0\), the increment quotient of \(p\) is \(2ax+b+ah\).

*Proof.* In \(p(x+h)-p(x)\), the constants cancel. The square term contributes \(a(2xh+h^2)\) and the linear term contributes \(bh\). Their sum is \(h(2ax+b+ah)\). Because \(h\ne0\), the quotient has the claimed value. The term \(ah\) is the signed error relative to the derivative in N1-QP-01. It changes sign when the increment changes sign. \(\square\)

## Problems

**N1-QP-E1 · ★ Evaluate a derivative.** Find the derivative of \(3t^2-4t+7\) at \(t=2\). See [Solution E1](#solution-e1).

- Hint 1. Write down all three coefficients, keeping the sign of the linear one.
- Hint 2. Evaluate the slope formula in N1-QP-01.

**N1-QP-E2 · ★★★ Cancel sampling error.** Show that the arithmetic mean of the two quotients at increments \(h\) and \(-h\), for \(h\ne0\), equals the derivative at \(x\) for every quadratic polynomial. See [Solution E2](#solution-e2).

- Hint 1. Write both slopes using the same base point.
- Hint 2. Compare the signed error terms in N1-QP-02.

## Solutions

### Solution E1

For [N1-QP-E1](#problems), the coefficients are \(3,-4,7\). The derivative as a function of the base point is \(6x-4\), and its value at \(2\) is \(12-4=8\). Lean rewrites addition of \((-4)t\) as subtraction of \(4t\) and verifies the value. \(\square\)

### Solution E2

For [N1-QP-E2](#problems), both \(h\) and \(-h\) are nonzero. The two quotients are \((2ax+b)+ah\) and \((2ax+b)-ah\). Adding cancels the last terms and leaves \(2(2ax+b)\). Dividing the sum by two gives \(2ax+b\), precisely the derivative in N1-QP-01. This exact cancellation depends on the quadratic expression for \(p\). \(\square\)
