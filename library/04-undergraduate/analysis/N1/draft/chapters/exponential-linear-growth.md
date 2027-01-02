# Exponential and linear growth

**Prerequisites.** Addition, subtraction and scalar multiplication of
derivatives, strict monotonicity of the real exponential, and the identity
\(e^{\log c}=c\) for \(c>0\). The natural logarithm is the inverse of
the exponential on positive inputs.

A recording circuit adds a linear correction \(bt\) to a unit exponential
signal \(e^t\). How should we choose the rate \(b\) to flatten the corrected
signal at a calibration time \(x\)? We first determine the slope and then solve
the inverse problem. Throughout, a stationary point means one with derivative
zero.

## Adding a constant rate

**Unit trend.** **(N1-EG-01)** The function \(t\mapsto e^t+t\) has slope
\(e^x+1\) at \(x\). The exponential term has slope \(e^x\) and the identity
term has slope one. Add these slopes using the sum rule.

**Variable trend coefficient.** **(N1-EG-02)** For any real \(b\),
\(t\mapsto e^t+bt\) has slope \(e^x+b\) at \(x\).
The constant-multiple rule changes the identity's slope to \(b\cdot1=b\).
Apply the sum rule to this term and the exponential. The formula includes
\(b=0\) and negative values of \(b\).

## Designing the correction

**Unique rate at a specified time.** **(N1-EG-03)** A correction of the form
\(bt\) makes the slope at \(x\) zero exactly when \(b=-e^x\).
If the slope \(e^x+b\) vanishes, subtract \(e^x\) from both sides to get
the required coefficient. Conversely, substituting that coefficient cancels
the two slope terms. This is a local design condition at the chosen time.
The two terms can have nonzero values even when their slopes cancel.

## Exercises

### E1 · ★ Subtract the time

Find the slope of \(t\mapsto e^t-t\) at an arbitrary \(x\).
[Solution](#solution-e1)

**Hint 1.** Separate the exponential from the identity.

**Hint 2.** Apply the subtraction rule with the identity's slope equal to one.

### E2 · ★★ Sign of the residual slope

For the function in E1, prove that the slope is negative exactly when
\(x<0\), and positive exactly when \(x>0\). [Solution](#solution-e2)

**Hint 1.** Compare \(e^x\) with one.

**Hint 2.** Express one as \(e^0\) and use strict monotonicity in both directions.

### E3 · ★★ Find the calibration time

Let \(c>0\). For a specified correction \(-ct\), certify that the slope
of \(e^t-ct\) is zero at \(\log c\). [Solution](#solution-e3)

**Hint 1.** Use the arbitrary-coefficient formula with \(b=-c\).

**Hint 2.** The positivity hypothesis permits cancellation through
\(\exp(\log c)=c\).

## Solutions

### Solution E1

The exponential and identity have slopes \(e^x\) and one, respectively.
The difference rule yields \(e^x-1\). [Exercise](#e1---subtract-the-time)

### Solution E2

By E1, the slope is negative exactly when \(e^x<1=e^0\), which by
strict monotonicity holds exactly when \(x<0\). It is positive exactly
when \(e^0<e^x\), which holds exactly when \(0<x\). The inequalities
are strict, so neither includes the equality case.
[Exercise](#e2---sign-of-the-residual-slope)

### Solution E3

The function is written in the formula as \(e^t+(-c)t\). At
\(x=\log c\), its slope is \(e^{\log c}+(-c)=c-c=0\).
Positivity of \(c\) enters precisely when replacing the exponential of
the logarithm by \(c\). [Exercise](#e3---find-the-calibration-time)
