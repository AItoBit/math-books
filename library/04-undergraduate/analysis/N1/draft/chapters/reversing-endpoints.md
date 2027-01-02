# Reversing endpoints

**Prerequisites.** [Integrating a sum](integrating-a-sum.md) and
[Constant accumulation](constant-accumulation.md). We also use the
ordinary integral over a disjoint union: if both parts are measurable
and the function is integrable on each, the integral over the union
is the sum. Restricting an integrable function to a measurable subset
preserves integrability.

If a procedure walks beyond its target before returning to it, which
measurements have to be subtracted? The signed interval integral answers
this without asking the integrand to be nonnegative.

## Reversal and cancellation

**N1-RE-01 · Reversal.** For any real endpoints and any interval-integrable
real rate \(f\),
\[
I_f(b,a)=-I_f(a,b).
\]
Reversing the endpoints switches the two ordinary integrals in N1-IA-02,
and \(V-U=-(U-V)\) for any real \(U,V\). Lean rewrites both occurrences
by N1-IA-02 and applies this identity. The algebraic equality of the
formal expressions holds for every real function without an
integrability hypothesis. \(\square\)

**N1-RE-02 · An out-and-back path.** For any real \(a,b\), the accumulated
value on \(a\to b\to a\) is zero. Add \(I_f(a,b)\) to its negative
using N1-RE-01. No sign hypothesis on the rate enters the cancellation.
\(\square\)

**N1-RE-03 · An interval of zero width.** For any real \(a\), the value
\(I_f(a,a)\) is zero. Both ordinary integrals in N1-IA-02 are the
same, so their difference is zero. This argument applies to every real
function and requires no division by the width. \(\square\)

**N1-RE-04 · Counterexample to positivity without endpoint order.**
The constant rate \(1\) is positive at every real input and is integrable
on bounded slices. Its integral from \(2\) to \(0\) is \((0-2)1=-2<0\)
by N1-CA-02. Positivity of the rate therefore does not imply positivity
of the signed result with unrestricted endpoints. For increasing
endpoints the ordinary integral of a nonnegative integrable rate is
nonnegative, which is the signed statement after applying N1-IA-03.
\(\square\)

## Splitting a path

**N1-RE-05 · An ordered partition.** Let \(a\le b\le c\) and suppose
\(f\) is interval integrable from \(a\) to \(c\). Then
\[
I_f(a,b)+I_f(b,c)=I_f(a,c).
\]
By N1-IA-03 all three integrals can be taken over the corresponding
half-open slices. Both \((a,b]\) and \((b,c]\) are subsets of
\((a,c]\), giving integrability on each. They are disjoint because
membership in both would require \(x\le b<x\). Their union is
\((a,c]\): a point in the full slice belongs to the first piece when
\(x\le b\), and to the second when \(b<x\). Membership in either
piece implies \(a<x\le c\) by the endpoint order. Apply disjoint-union
additivity. Lean uses the standard half-open union identity and supplies
the integrability of both restrictions explicitly. At \(b=a\) or
\(b=c\), one of the intervals is empty and the proof still applies.
\(\square\)

**N1-RE-06 · A path that overshoots.** Under the same hypotheses,
\[
I_f(a,c)+I_f(c,b)=I_f(a,b).
\]
Substitute the right side of N1-RE-05 for \(I_f(a,c)\) and use N1-RE-01
to turn \(I_f(c,b)\) into \(-I_f(b,c)\). The two contributions on the
overshoot cancel. This is the identity pictured in Figure RE.1. \(\square\)

[Figure RE.1](../figures/integral-detour.svg) shows the forward path to \(c\) and the return to \(b\) relative to the direct path.

## Exercises

### E1 · ★ Use a reversed reading

If the integral of \(f\) from \(0\) to \(1\) is \(4\), find its
integral from \(1\) to \(0\). [Solution](#solution-e1)

**Hint 1.** The rate is unchanged.

**Hint 2.** Apply N1-RE-01 before substituting the reading.

### E2 · ★★ Separate magnitude from direction

Show that exchanging the endpoints preserves the magnitude of the
accumulated reading, including if that reading is zero.
[Solution](#solution-e2)

**Hint 1.** Express the new reading in terms of the old one.

**Hint 2.** Compare the absolute value of a real number and of its
additive inverse.

### E3 · ★★★ Recover a partial measurement

An interval-integrable rate on the slice from \(0\) to \(5\) accumulates
\(11\) from \(0\) to \(5\) and \(-7\) from \(5\) to \(2\). Recover the
integral from \(0\) to \(2\). [Solution](#solution-e3)

**Hint 1.** The intermediate target \(2\) lies between \(0\) and \(5\).

**Hint 2.** Apply N1-RE-06 with \(a=0,b=2,c=5\). The return measurement
already has its direction recorded in its sign.

## Solutions

### Solution E1

By N1-RE-01 the integral from \(1\) to \(0\) is the additive inverse of
the integral from \(0\) to \(1\). Its value is \(-4\).
[Exercise](#e1---use-a-reversed-reading)

### Solution E2

Taking absolute values in N1-RE-01 gives
\(\lvert I_f(b,a)\rvert=\lvert -I_f(a,b)\rvert=\lvert I_f(a,b)\rvert\).
The second equality uses \(\lvert-z\rvert=\lvert z\rvert\) for every
real \(z\), so no separate nonzero assumption is needed.
[Exercise](#e2---separate-magnitude-from-direction)

### Solution E3

The hypothesis provides integrability on the entire slice required by
N1-RE-06. Since \(0\le2\le5\), this result gives
\(I_f(0,2)=I_f(0,5)+I_f(5,2)=11+(-7)=4\).
[Exercise](#e3---recover-a-partial-measurement)
