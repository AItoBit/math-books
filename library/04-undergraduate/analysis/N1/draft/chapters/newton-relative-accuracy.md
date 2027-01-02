# Quadratic width and relative accuracy

A bracket of width \(10^{-3}\) is narrow on a metre scale and wide on a micrometre scale. This lesson develops two ways to decide what an interval means for an answer. One predicts the width of the **next** interval from the current computations. The other turns the width of the **current** interval into an error bound measured as a fraction of the root.

**Prerequisites and objectives.** Use the [tangent update](newton-square-root.md) and [bracket construction](newton-enclosures.md). Given a positive target \(a=r^2\), a positive root \(r\), and an upper estimate \(u\ge r\), set \(l=L_a(u)=a/u\) and \(v=N_a(u)=(u+l)/2\). The new lower endpoint is \(l'=L_a(v)\). By N1-NE-05, \(l\le l'\le r\le v\le u\). The endpoints in Figure N1-NE-F1 of the previous lesson have this order. The goals are to derive the next width from the arithmetic mean, choose an error tolerance relative to \(r\), and verify that the tolerance test is independent of the unit of measurement.

## The width contracts quadratically

**N1-NC-01 · Exact width identity.** For \(a\ge0\) and \(u>0\), define \(l=a/u\) and \(v=(u+l)/2\) as above. Then
\[
v-\frac{a}{v}=\frac{(u-l)^2}{4v}.
\]
The identity holds even when the input \(u\) is below the positive root. It describes the width of the bracket formed from \(v\), which is already an upper estimate by N1-NT-09 for a positive target.

*Proof.* Because \(u>0\) and \(a\ge0\), we have \(l\ge0\) and hence \(v>0\). The old pair satisfies \(ul=a\). Completing the square gives
\[
v^2-a=\left(\frac{u+l}{2}\right)^2-ul
=\frac{u^2+2ul+l^2-4ul}{4}=\frac{(u-l)^2}{4}.
\]
Since \(v>0\), dividing by \(v\) gives the claimed equality. In Lean, the intermediate equality for \(v^2-a\) separates the square completion from the division. For an upper estimate, the numerator uses the old bracket width and the left side is the new width.

**N1-NC-02 · A bound before computing the next update.** For \(r>0\) and \(u\ge r\),
\[
v-l'\le \frac{(u-l)^2}{4l}.
\]
*Proof.* Now \(l=r^2/u>0\). The nested bracket gives \(l\le r\le v\). Since \((u-l)^2\ge0\), replacing its positive denominator \(4v\) by the smaller positive number \(4l\) gives a weakly larger fraction. Apply N1-NC-01. The cross multiplication in Lean uses positivity of both denominators. The inequality is useful when the old width is small compared with the lower endpoint. The halving bound N1-NE-06 also applies and requires no assessment of that ratio.

**N1-NC-03 · Worked example.** For target \(10\), take \(u=4\). The width identity takes any positive input, so it applies to this choice. The lower endpoint is \(10/4=5/2\) and \(v=(4+5/2)/2=13/4\). The old width is \(3/2\). By the exact identity, the new width is \((3/2)^2/(4\cdot13/4)=9/52\). Direct subtraction gives \(13/4-40/13=(169-160)/52\), the same width. This calculation certifies the size of the interval without a decimal approximation to the root.

## Decide accuracy relative to the root

If \(0<l\le r\le u\) and \(m=(l+u)/2\), the **relative error** of \(m\) is \(|m-r|/r\). The denominator is the exact root, so a stopping test needs a computable upper bound for this ratio.

**N1-NC-04 · Relative midpoint error.** Under the stated hypotheses,
\[
\frac{|m-r|}{r}\le \frac{u-l}{2l}.
\]
*Proof.* The midpoint certificate N1-NE-10 gives \(|m-r|\le(u-l)/2\). Divide by \(r>0\). Then use \(0<l\le r\) and nonnegativity of \((u-l)/2\) to replace \(r\) in the denominator by \(l\). These two inequality steps correspond to the first two lines of the Lean calculation. This argument needs a positive lower endpoint even though the absolute certificate only needs ordering.

**N1-NC-05 · Relative stopping rule.** For a tolerance \(\tau\ge0\), test \(u-l\le 2l\tau\). If the test succeeds, the returned midpoint has relative error at most \(\tau\). Indeed, divide the test inequality by \(2l>0\) and apply N1-NC-04. The check is valid in exact arithmetic. A floating-point implementation would first have to justify that its stored endpoints enclose the root.

**N1-NC-06 · Why an absolute test cannot certify the same numerical relative tolerance.** Take \(l=1/10\), \(r=1/5\), and \(u=3/5\). These are positive and in order. The half-width is \(1/4\), so the absolute certificate passes for tolerance \(1/4\). The midpoint is \(7/20\), so the absolute error is \(3/20\) and the relative error is \((3/20)/(1/5)=3/4>1/4\). This counterexample uses a genuine enclosure. It applies to the general midpoint rule and does not require the interval to come from Newton updates.

## Problems

**N1-NC-E1 · ★ Collapsed interval.** For \(l=r=u>0\), calculate the relative error of the midpoint. This checks the case of zero width. See [Solution E1](#solution-e1).

- Hint 1. Substitute \(r\) for both endpoints in the midpoint.
- Hint 2. Keep the positive denominator when dividing the final error.

**N1-NC-E2 · ★★ Change units.** Let \(c>0\) and \(l>0\). Prove that the certificate \((u-l)/(2l)\) is unchanged when the endpoints are replaced by \(cl,cu\). See [Solution E2](#solution-e2).

- Hint 1. Factor the common scale out of the new width.
- Hint 2. Justify cancellation by checking \(c\ne0\) and \(l\ne0\).

**N1-NC-E3 · ★★★ Certify a fraction of the target length.** Use the two-step bracket from N1-NE-E3 to show that its midpoint has relative error below \(1/30000\) for \(\sqrt7\). See [Solution E3](#solution-e3).

- Hint 1. The exact lower endpoint \(336/127\) is positive, which is needed for N1-NC-04.
- Hint 2. Divide the previously computed width \(1/6096\) by twice that lower endpoint. Cancel the common factor \(127\) before comparing fractions.

## Solutions

### Solution E1

For [N1-NC-E1](#problems), the midpoint is \((r+r)/2=r\). The relative error is \(|r-r|/r=0/r=0\). No limiting argument is needed.

### Solution E2

For [N1-NC-E2](#problems), the new numerator is \(cu-cl=c(u-l)\) and the new denominator is \(2cl=c(2l)\). Both \(c\) and \(2l\) are nonzero. After cancellation the ratio is exactly \((u-l)/(2l)\). The numerical certificate therefore compares lengths in the same units even if the endpoints themselves change.

### Solution E3

For [N1-NC-E3](#problems), start with N1-NE-12 and apply the nesting theorem once. The endpoint calculations in N1-NE-E3 give \(l=336/127\) and \(u=127/48\), with \(u-l=1/6096\). The ordered bracket and \(l>0\) justify the application of N1-NC-04. Its bound is
\[
\frac{1/6096}{2(336/127)}
=\frac{1}{48\cdot672}
=\frac{1}{32256}
<\frac{1}{30000}.
\]
The cancellation uses \(6096=48\cdot127\), and the last comparison reverses the positive denominators. The bound also explains why the earlier absolute stopping test and the new relative test have different conclusions for the same rational midpoint.

The [obligation registry](../newton-certificates.tsv) points from the proofs, calculations, counterexample and exercises to the [canonical Lean source](https://github.com/AItoBit/math-books/blob/main/MathBooks/Studies/CalculusNewton.lean). For the next section, compare how long a halving budget and a quadratic budget take to guarantee the same tolerance.
