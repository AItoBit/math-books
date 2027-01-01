# Chapter 57 probe threshold

This supplement strengthens the integer certificate in Exercise 57.2. It uses the same predicate as `trAdequate` in [the book](../C26.lean): the quadrature allowance must be strictly smaller than the total tolerance, and the cleared variance inequality must hold.

With total tolerance 50, allowance 10 and inverse failure probability 20, the inequality is 40v ≤ 1600m. For one probe this is equivalent to v ≤ 40. For two probes it is equivalent to v ≤ 80. At v = 41, one probe fails the certificate and two pass. Since a positive natural count below two must be one, two is the least positive count.

The [Lean supplement](ProbeThreshold.lean) also proves monotonicity in the variance and in the number of probes.

## What does the integer test guarantee?

Freeze the pilot before choosing the final probes. Work in a unit in which the symmetric matrix entries and the accumulated quadrature error are integers. Use distinct coordinate labels for an ordinary matrix. For each unordered pair of different coordinates, record its weight once. Missing pairs have weight zero. Write $T$ for the trace and $e(z)=z^T A z-T$ for the error of one sign probe.

Choose each sign independently with equal probability. Two copies of each off-diagonal term appear in the quadratic form, while the diagonal cancels from the error since every sign squares to one. Changing the sign of a single coordinate cancels the average of each pair product. For two distinct pairs there is a coordinate in exactly one of them, so the same cancellation removes their cross term. The [sign calculation](C26Lab/Formalization.lean) gives

$$
\mathbb E e=0,\qquad s=\mathbb E e^2=4\sum_{i<j} A_{ij}^2.
$$

A bound $V$ on the squared Frobenius norm is sufficient because the two symmetric copies contribute $2\sum_{i<j}A_{ij}^2\le V$. In fact this last inequality is the only matrix bound used by [sign_certificate](ProbeRisk.lean).

### Why the sample count enters only once

Let $N$ be the size of the sign population. Draw $m>0$ times with replacement. A ticket is an ordered list of draws, so there are $N^m$ equally likely tickets, counting repeated values with their multiplicities. Write $S$ for the sum of their errors. Summing over the first draw leaves a problem with one fewer draw and a changed starting value. This explains the extra variable $c$ in the induction in `sum_squares`:

$$
\sum_{\text{tickets}}(c+S)^2=N^m(c^2+ms).
$$

For zero draws there is one empty ticket. For the next step, replace $c$ by $c+e(z)$ in the induction hypothesis and sum over $z$. The linear term vanishes by centering. The square term contributes $Ns$. Thus each draw adds exactly one copy of the second moment. Reusing the first sign vector in all positions would give $m^2s$ in the average of $S^2$ and would invalidate this step.

Let $q$ denote the **total** quadrature error on a ticket, with $|q|\le mb$. It may depend on all the draws. At total tolerance $a>b$, count equality as failure. Whenever $|S+q|\ge ma$, the triangle inequality gives $|S|\ge m(a-b)$. If $B$ tickets fail, summing the squared inequality and setting $c=0$ gives

$$
B m^2(a-b)^2\le N^m m s\le N^m m (2V).
$$

For a positive integer $h$, the test $2Vh\le m(a-b)^2$ therefore gives $hB\le N^m$. Division by the positive population size yields a conditional failure probability at most $1/h$. The Lean proof keeps the inequality in integer form. This result assumes a valid pilot bound and a uniform quadrature allowance. Verifying these inputs for a real matrix logarithm, or accounting for a pilot that can itself fail, requires further work.

### Exercise with solution

Take a three by three matrix with zero diagonal and every other entry equal to one. Let $a=4$, $b=0$ and $h=2$. Find the smallest positive sample count certified by the test. Then compute the actual failure probability at that count.

**Solution.** The squared Frobenius norm is six. With $V=6$ the test becomes $24\le16m$, so two probes suffice and one misses the test. A sign triple with all entries equal has error six. There are two such triples. Each of the remaining six has one agreeing pair and two disagreeing pairs, giving error $2(1-1-1)=-2$.

| Errors on the two draws | Ordered tickets | Average error | Fails at four? |
| --- | ---: | ---: | --- |
| Both six | 4 | 6 | Yes |
| One six and one minus two | 24 | 2 | No |
| Both minus two | 36 | −2 | No |

The four failures among 64 tickets give probability $1/16$, below the certified ceiling $1/2$. In fact one probe already has failure probability $2/8$. The least certified count can exceed the least count that meets the desired risk. The theorem `triangle_count` computes the two-probe count directly from sign vectors.

Run `python3 verify.py --probes` in this directory to check the book index, compile both supplements and inspect the axiom report for each public theorem.
