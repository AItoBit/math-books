# Integrating a sum

**Prerequisites.** Real intervals and signed accumulation on a set. We
use two facts about the ordinary integral as background: the integral
over the empty set is zero, and integration on a fixed set is additive
for two functions integrable on that set. Here integrability means
measurability up to a set of length zero and finite integral of the
absolute value. All integrals use length measure.

Suppose two meters record rates at the same time. It is often easier to
integrate their readings separately. We will state precisely when this
is allowed and prove that the calculation still works when the readings
are accumulated along a reversed interval.

## The interval and its direction

**N1-IA-01 · Interval integrability.** For real endpoints \(a,b\), write
\((a,b]=\{x:a<x\le b\}\). A real-valued function \(f\) is *interval
integrable* from \(a\) to \(b\) when it is integrable on both \((a,b]\)
and \((b,a]\). At least one of these sets is empty. The condition on
the empty slice is automatic, so only the slice with increasing
endpoints needs an integrability argument. Lean's
`IntervalIntegrable f MeasureTheory.volume a b` is this conjunction
by definition.

**N1-IA-02 · The signed interval integral.** We write \(I_f(a,b)\)
for \(\int_a^b f(x)\,dx\), where
\[
I_f(a,b)=\int_{(a,b]} f-\int_{(b,a]} f.
\]
The two ordinary integrals on the right involve sets. Their order in
the subtraction records the direction of travel. Lean's interval
integral notation unfolds to this exact difference. In applications,
we establish integrability before interpreting the value as accumulated
change.

**N1-IA-03 · Increasing endpoints.** If \(a\le b\), then
\(I_f(a,b)=\int_{(a,b]}f\). Indeed, membership in \((b,a]\) would
require \(b<x\le a\le b\), which is impossible. The second ordinary
integral therefore vanishes. This includes \(a=b\), when both slices
are empty. \(\square\)

## Addition on each slice

**N1-IA-04 · Integrating a sum.** If \(f\) and \(g\) are interval
integrable from \(a\) to \(b\), then
\[
I_{f+g}(a,b)=I_f(a,b)+I_g(a,b),
\qquad (f+g)(x)=f(x)+g(x).
\]
On each of the two slices, apply ordinary additivity to the two
integrability hypotheses on that slice. Write \(F_+\) and \(G_+\) for
the resulting integrals of \(f\) and \(g\) over \((a,b]\), and \(F_-\)
and \(G_-\) for those over \((b,a]\). The signed integral of the sum is
\((F_++G_+)-(F_-+G_-)\). Rearranging gives
\((F_+-F_-)+(G_+-G_-)\), as required. The Lean proof applies the
two ordinary integral identities separately before running the final
algebraic rearrangement. \(\square\)

The argument distinguishes a sum of rates on the *same* interval from a
sum of measurements on *different* intervals. For the latter, the
partition law in [Reversing endpoints](reversing-endpoints.md) supplies
different conditions.

## Exercises

### E1 · ★ Combine two readings

Two interval-integrable rates have integrals \(2\) and \(3\) from \(0\)
to \(1\). Find the integral of their sum on that interval.
[Solution](#solution-e1)

**Hint 1.** Keep the same endpoints for both rates.

**Hint 2.** Apply N1-IA-04 before substituting the measured values.

### E2 · ★★★ Subtract a background rate

Under the hypotheses of N1-IA-04, prove
\(I_{f-g}(a,b)=I_f(a,b)-I_g(a,b)\). Use ordinary integrability and
integration under multiplication by the scalar \(-1\) as background.
[Solution](#solution-e2)

**Hint 1.** Treat subtraction as a sum with a negated rate.

**Hint 2.** Multiplication by \(-1\) preserves the absolute value on
both slices, and multiplication by that scalar also passes through the
ordinary integral.

## Solutions

### Solution E1

The two hypotheses permit addition on the same pair of endpoints.
Substitute the two integral values into N1-IA-04 to obtain \(2+3=5\).
[Exercise](#e1---combine-two-readings)

### Solution E2

On each slice, \(-g\) is integrable because scalar multiplication
preserves integrability. Ordinary scalar multiplication of the
integral gives \(I_{-g}(a,b)=-I_g(a,b)\): negate both ordinary integrals
and factor out the minus sign from their difference. Now write
\(f-g=f+(-g)\) and apply N1-IA-04. The Lean proof uses Mathlib's
interval negation identity for the scalar step after applying the
proved sum rule. [Exercise](#e2---subtract-a-background-rate)
