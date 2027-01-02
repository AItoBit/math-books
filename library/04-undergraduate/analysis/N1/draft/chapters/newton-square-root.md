# A tangent step with an exact error

**Prerequisites.** The derivative of the square function, the tangent line, and the order rules for multiplication and division by positive numbers.

Given a target \(a>0\), how much does a tangent step improve an estimate for its square root? Start at \(x>0\). The tangent to \(t^2-a\) at \(x\) takes the form \(x^2-a+2x(t-x)\). Its unique zero is
\[
N_a(x)=\frac{x+a/x}{2}.
\]
Indeed, setting the tangent to zero gives \(t=x-(x^2-a)/(2x)\), and collecting terms gives the displayed average. See `tangent_zero`.

## Where the error goes

Write \(a=r^2\), with \(r>0\). Subtract \(r\) from the average and put all three terms over the common denominator \(2x\). The numerator is \(x^2+r^2-2xr=(x-r)^2\). Hence
\[
N_{r^2}(x)-r=\frac{(x-r)^2}{2x}.
\]
This is `error_identity`. The denominator is positive. Even an estimate below the root therefore lands on or above it after one step (`step_above_root`). When \(x\ge r\), the current error \(e=x-r\) satisfies \(0\le e\le x\). Thus \(e^2\le xe\). Dividing by \(2x\) gives a new error at most \(e/2\) (`step_halves_upper_error`). The identity retains more information than the inequality: for estimates already near \(r\), the numerator is the square of a small number.

The positive starting value matters. For \(a=4\), the starting value \(-2\) gives \(N_4(-2)=-2\), a fixed point at the negative root (`negative_fixed_point`). At zero the tangent is horizontal and the formula with division is unavailable as a real-number argument.

## Worked exercises

**★ Fixed point.** Show that a step leaves the positive root fixed.  
*Hint 1.* Use the error formula with \(x=r\).  
*Hint 2.* The numerator becomes zero.  
**Solution.** The difference \(N_{r^2}(r)-r\) equals \(0/(2r)=0\), hence \(N_{r^2}(r)=r\). See `positive_fixed_point`.

**★★ Two steps for \(\sqrt{2}\).** Starting at \(3/2\), compute two steps and prove the second is an upper estimate less than \(1/1000\) above the positive root.  
*Hint 1.* The first average is the average of \(3/2\) and \(4/3\).  
*Hint 2.* After the second step, compute the difference of the squares and factor it.  
**Solution.** The first step is \(17/12\), and the second is \(577/408\). Their computation is `two_steps`. Set \(y=577/408>1\) and let \(r>0\) with \(r^2=2\). Since \(y^2-r^2=1/166464>0\) and \(y+r>0\), the identity \((y-r)(y+r)=y^2-r^2\) gives \(y>r\). Since \(y+r>1\), the same identity gives \(y-r<1/166464<1/1000\). See `two_steps_certificate`.
