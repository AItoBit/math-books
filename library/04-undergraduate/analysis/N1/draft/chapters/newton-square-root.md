# A tangent step with an exact error

**Prerequisites.** The power rule for the derivative of a square, the tangent line, and the order rules for multiplication and division by positive numbers.

Given a target \(a>0\), how much does a tangent step improve an estimate for its square root? By the power rule the derivative of \(t\mapsto t^2\) at \(x\) is \(2x\). Subtracting a constant leaves the slope unchanged. Thus the derivative of \(t\mapsto t^2-a\) is \(2x\) too (**N1-NT-01**). Its tangent at \(x\), evaluated at \(t\), is
\[
T_{a,x}(t)=x^2-a+2x(t-x).
\]
The tangent passes through the graph at \(x\) and has slope \(2x\). This is the affine function used throughout the lesson (**N1-NT-02**).

## Where the tangent crosses the axis

**N1-NT-03 · The update.** For \(x\ne0\), define \(N_a(x)=(x+a/x)/2\). The algebraic definition is total in Lean because Lean defines real division by zero to be zero. Here the update represents a tangent-axis crossing only under the nonzero hypothesis.

**N1-NT-04 · Existence.** Substitute the update. The term \(2x(N_a(x)-x)\) is \(x(a/x-x)=a-x^2\), using \(x\ne0\). Adding \(x^2-a\) yields zero.

**N1-NT-05 · Uniqueness.** Suppose \(T_{a,x}(t)=0\). Subtract \(T_{a,x}(N_a(x))=0\). The constant terms cancel and the difference is \(2x(t-N_a(x))\). Since \(2x\ne0\), the second factor vanishes, giving \(t=N_a(x)\). Conversely, substitution yields zero by N1-NT-04. Lean cancels the slope using the zero-product law after explicitly calculating the difference of the tangent heights.

**N1-NT-06 · Flat tangent.** Setting \(x=0\) gives the constant function \(T_{a,0}(t)=-a\). **N1-NT-07 · Boundary cases.** Its value is zero at a given \(t\) exactly when \(a=0\). For a positive target the tangent has no axis crossing at zero. For target zero every \(t\) lies on the horizontal tangent and on the axis. This shows why tangency alone does not guarantee a unique Newton update.

## Where the error goes

**N1-NT-08 · Exact error.** Write \(a=r^2\), with \(r>0\). For \(x\ne0\), subtract \(r\) from the average and put all three terms over the common denominator \(2x\). The numerator is \(x^2+r^2-2xr=(x-r)^2\). Hence
\[
N_{r^2}(x)-r=\frac{(x-r)^2}{2x}.
\]
**N1-NT-09 · First upper estimate.** When \(x>0\), the denominator is positive and the square is nonnegative. It follows that \(N_{r^2}(x)\ge r\), even if the input is below the root.

**N1-NT-10 · The upper error at least halves.** If \(x\ge r>0\), set \(e=x-r\). Then \(0\le e\le x\), hence \(e^2\le xe\) by multiplication by \(e\). Dividing by \(2x>0\) gives \(N_{r^2}(x)-r\le e/2\). This estimate uses the unknown root. The [next lesson](newton-enclosures.md) derives an analogous bound from two endpoints that the reader can compute.

**N1-NT-11 · Negative fixed point.** At target \(4\) and input \(-2\), the numerator of the average is \(-2+4/(-2)=-4\), giving \(N_4(-2)=-2\). This input is nonzero and the tangent crossing exists, but it stays at the negative root. The positivity condition is essential for N1-NT-09.

## Problems

**N1-NT-E1 · ★ Fixed point.** With \(r>0\), show that a step leaves the positive root of target \(r^2\) fixed. See [Solution E1](#solution-e1).

- Hint 1. Use the error formula at \(x=r\).
- Hint 2. Evaluate the square in the numerator.

**N1-NT-E2 · ★★ Two steps for \(\sqrt{2}\).** Starting at \(3/2\), compute two steps and prove the second is an upper estimate less than \(1/1000\) above the positive root. See [Solution E2](#solution-e2).

- Hint 1. The first average combines \(3/2\) and \(4/3\).
- Hint 2. After the second step, compute the difference of the squares and factor it.

## Solutions

### Solution E1

For [N1-NT-E1](#problems), the error identity gives \(N_{r^2}(r)-r=0/(2r)=0\). The denominator is positive because \(r>0\). Thus \(N_{r^2}(r)=r\).

### Solution E2

For [N1-NT-E2](#problems), the first step is the average of \(3/2\) and \(4/3\), giving \(17/12\). The second step is the average of \(17/12\) and \(24/17\). Their sum has numerator \(17^2+2\cdot12^2=577\) over \(12\cdot17=204\), so the average is \(y=577/408\). These are the intermediate and final values registered in the formal solution.

For \(r>0\) with \(r^2=2\), we have \(y^2-r^2=(577^2-2\cdot408^2)/408^2=1/166464>0\). Write the left side as \((y-r)(y+r)\). Because \(y>1\) and \(r>0\), the sum \(y+r\) is greater than one. Dividing by it gives \(0<y-r<1/166464<1/1000\), as required.

The [obligation registry](../newton-certificates.tsv) links these results and solutions to their full proofs in the [canonical source](https://github.com/AItoBit/math-books/blob/main/MathBooks/Studies/CalculusNewton.lean).
