# Squared oscillations

**Prerequisites.** Radian measure, the sine addition law, the identity
\(\sin^2 x+\cos^2 x=1\), and the derivative of sine. Here \(\sin^2 x\) means
\((\sin x)^2\). The rate has units of squared signal amplitude per radian.

One sensor records a signed displacement and another records its square. A half
turn reverses the displacement while leaving the second reading unchanged. We
will find a period of the squared signal, compute its instantaneous slope, and
use a second sensor displaced by a quarter turn to check the calculation.

## A half-turn period

**Half-turn invariance.** **(N1-SO-01)** For every real \(x\),
\(\sin^2(x+\pi)=\sin^2 x\). Indeed, the sine addition law with
\(\cos\pi=-1\) and \(\sin\pi=0\) gives \(\sin(x+\pi)=-\sin x\).
Squaring removes the minus sign. Thus \(\pi\) is a period. Establishing
that it is the least positive period would require a separate argument.

## Slopes and the peak

**Derivative.** **(N1-SO-02)** For every real \(x\), the derivative of
\(t\mapsto\sin^2 t\) at \(x\) is \(2\sin x\cos x\).
Use the power rule for the composition: the slope of the square at the
inner value \(\sin x\) is \(2\sin x\), and the slope of the inner function
is \(\cos x\). Multiplying these two slopes gives the formula.

**Exact gap from one.** **(N1-SO-03)** The identity
\(1-\sin^2 x=\cos^2 x\) follows by moving the sine square to the other side of
the Pythagorean identity.

**Worked example.** **(N1-SO-04)** The largest reading is attained at
\(x=\pi/2\). The exact gap from one is a square, so the reading is at most
one everywhere. At \(\pi/2\) the sine equals one, so equality is attained.
This proof establishes a global maximum directly from a value identity.

## Exercises

### E1 · ★ A zero reading and its slope

Compute the slope at zero. [Solution](#solution-e1)

**Hint 1.** Start with the derivative formula at an arbitrary point.

**Hint 2.** Substitute \(\sin 0=0\) before multiplying.

### E2 · ★★ Two phase-shifted readings

Show that \(\sin^2 x+\sin^2(x+\pi/2)=1\) for all real \(x\).
[Solution](#solution-e2)

**Hint 1.** Use the sine addition law with a shift of \(\pi/2\).

**Hint 2.** Replace the second sine by \(\cos x\) before squaring.

### E3 · ★★★ Two phase-shifted slopes

Prove that the slopes of the squared signal at \(x\) and \(x+\pi/2\)
sum to zero. Use the individual slope formulas. [Solution](#solution-e3)

**Hint 1.** Evaluate the same derivative formula at both angles.

**Hint 2.** The shifted sine is \(\cos x\) and the shifted cosine is
\(-\sin x\). Track the sign in the second product.

## Solutions

### Solution E1

The slope is \(2\sin 0\cos 0=2\cdot0\cdot\cos 0=0\). Only the sine
value is needed. [Exercise](#e1---a-zero-reading-and-its-slope)

### Solution E2

The sine addition law, with sine of the shift equal to one and cosine
of the shift equal to zero, gives \(\sin(x+\pi/2)=\cos x\).
The sum of squared readings therefore equals \(\sin^2 x+\cos^2 x=1\).
[Exercise](#e2---two-phase-shifted-readings)

### Solution E3

At the original phase the slope is \(2\sin x\cos x\). At the shifted
phase it is \(2\cos x(-\sin x)\), by the sine and cosine addition laws.
Adding the two products cancels them by commutativity of multiplication.
The cancellation holds even when either factor vanishes.
[Exercise](#e3---two-phase-shifted-slopes)
