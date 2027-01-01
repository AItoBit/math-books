# Chapter 57 probe threshold

This supplement strengthens the integer certificate in Exercise 57.2. It uses the same predicate as `trAdequate` in [the book](../C26.lean): the quadrature allowance must be strictly smaller than the total tolerance, and the cleared variance inequality must hold.

With total tolerance 50, allowance 10 and inverse failure probability 20, the inequality is 40v ≤ 1600m. For one probe this is equivalent to v ≤ 40. For two probes it is equivalent to v ≤ 80. At v = 41, one probe fails the certificate and two pass. Since a positive natural count below two must be one, two is the least positive count.

The [Lean supplement](ProbeThreshold.lean) also proves monotonicity in the variance and in the number of probes. This is a proof about the integer certificate. The probabilistic assumptions that justify the certificate remain separate obligations in the book's review.

Run `lean curriculum/06-research/C26/Lean/ProbeThreshold.lean` from the repository root with the pinned toolchain. The file prints its axiom dependencies. The checked declarations use only Lean's standard foundational axioms or no axioms.
