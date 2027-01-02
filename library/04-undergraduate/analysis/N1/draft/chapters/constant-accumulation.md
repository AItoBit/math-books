# Constant accumulation

**Prerequisites.** [Integrating a sum](integrating-a-sum.md), especially
the formula for increasing endpoints. We use the ordinary integral
of a constant over a set of finite length: the value is its length
times the constant. In Lean this is `MeasureTheory.setIntegral_const`
after converting the real scalar action to multiplication.

A meter has an offset that stays fixed throughout a measurement. We
want to quantify the accumulated error and determine whether a
measurement can recover that offset.

## A rectangle with a signed width

**N1-CA-01 · The ordinary rectangle.** Let \(a\le b\). For any real
constant \(c\), the ordinary integral of \(c\) over \((a,b]\) is
\((b-a)c\). Its length is \(b-a\), which is nonnegative by the
endpoint hypothesis. Multiply this length by the constant. Lean uses
the half-open interval length formula and discharges the nonnegativity
condition when converting the length to a real number. \(\square\)

**N1-CA-02 · The oriented rectangle.** Let \(a,b,c\) be real. Then
\[
I_{x\mapsto c}(a,b)=(b-a)c.
\]
If \(a\le b\), N1-IA-03 reduces the integral to N1-CA-01. If
\(b\le a\), the forward slice \((a,b]\) is empty. N1-IA-02 therefore
gives \(0-(a-b)c=(b-a)c\) by N1-CA-01 on \((b,a]\).
These computations agree when \(a=b\) and both give zero. This argument
is valid with a negative constant as well, because the ordinary
integral is signed. \(\square\)

**N1-CA-03 · Recovering a constant rate.** Suppose \(a\ne b\) and
the accumulated reading is \(A\). A constant \(c\) has this reading
if and only if
\[
c=\frac{A}{b-a}.
\]
N1-CA-02 turns the reading into the equation \((b-a)c=A\).
The width is nonzero. Division proves necessity, and multiplying the
proposed rate by \(b-a\) proves sufficiency. The sign of a reversed
width is carried through the same equation. \(\square\)

**N1-CA-04 · Worked example.** For a constant rate \(3\) traversed
from \(5\) to \(2\), the answer is \((2-5)3=(-3)3=-9\).
If this value is used as the accumulated reading, division by the
signed width \(-3\) recovers the positive rate \(3\) by N1-CA-03.
A positive rate and a negative reading are compatible.

## Exercises

### E1 · ★★ Correct a biased meter

An interval-integrable signal \(f\) is reported as \(x\mapsto f(x)+c\),
where \(c\) is constant. Prove that the recorded integral equals the
original plus the signed amount \((b-a)c\). [Solution](#solution-e1)

**Hint 1.** A constant is continuous and hence integrable on each bounded
slice.

**Hint 2.** Combine N1-IA-04 with N1-CA-02.

### E2 · ★★ A zero-length calibration test

Show that when both endpoints coincide, any two constant rates give the
same reading. Explain how this defeats uniqueness in N1-CA-03 without
its endpoint restriction. [Solution](#solution-e2)

**Hint 1.** Identify the common signed width.

**Hint 2.** Apply N1-CA-02 to each rate separately.

## Solutions

### Solution E1

The hypotheses give interval integrability of \(f\), and continuity on
a compact interval gives it for the constant rate. By N1-IA-04 the
recorded integral is \(I_f(a,b)+I_{x\mapsto c}(a,b)\). The second
term is \((b-a)c\) by N1-CA-02. For \(a=b\) the offset contributes
zero. For \(b<a\) the correction still uses \(b-a\).
[Exercise](#e1---correct-a-biased-meter)

### Solution E2

With both endpoints equal to \(a\), N1-CA-02 gives
\(I_{x\mapsto c}(a,a)=(a-a)c=0\) for any constant \(c\).
Thus the two readings agree even if the constants differ. A reading
of zero on this interval cannot single out a rate.
[Exercise](#e2---a-zero-length-calibration-test)
