# N1 · Calculus review

**Status.** Draft on [PR #315](https://github.com/AItoBit/math-books/pull/315), branch `books/n1-calculus`. Year 1, Semester 1. The undergraduate catalogue assigns 550 pages. The supplied reading contains 607 PDF pages; the existing companion PDF contains 17 pages by its page tree. This draft increment has no rendered page count.

## Source and edition audit

- Page 9 of the planning PDF assigns [Real Analysis](https://aitobit.github.io/math-books/read/real-analysis/) to N1. The current [semester index](https://github.com/AItoBit/math-books/blob/7616f4c757950f272fb74bf5e982810bc2edcc12/curriculum/04-undergraduate/year-1/semester-1/README.md) agrees. Its chapters 7–15 already provide a route from limits through differentiation, mean values, integration and quadrature. Its N3 edition is excluded from this editing queue.
- Page 9 of the supplied N1 reading is a contents page. Section 13.4 begins on printed page 380, PDF page 391. It covers tangent iteration, Heron's special case and convergence. The new material develops a computable interval and width-based stopping certificate in the existing companion's gap between the algebra of the tangent and a guaranteed accuracy.
- The [Calculus Proof Companion](https://github.com/AItoBit/math-books/tree/7616f4c757950f272fb74bf5e982810bc2edcc12/curriculum/04-undergraduate/N1-calculus-companion) contains eleven results on derivative rules, secants, remainders and interval integration. Its [canonical published Lean/Verso module](https://github.com/AItoBit/math-books/blob/7616f4c757950f272fb74bf5e982810bc2edcc12/MathBooks/Studies/CalculusProofCompanion.lean) contains no Newton enclosure or certified stopping test. The modules named Calculus and CalculusPractice in `curriculum/library.csv` are N2, as the catalogue and Year 1, Semester 2 artifacts confirm.
- The N1 reading consulted for scope is Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, v0.1.90 (2026), §13.4, under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). It gives context for aligning the numerical-methods sequence. The new explanation, diagram, bracket example and exercises are written for this companion.

## Manuscript

1. [A tangent step with an exact error](chapters/newton-square-root.md) introduces the update and its error law.
2. [Guaranteed accuracy from two Newton endpoints](chapters/newton-enclosures.md) derives the enclosure, iteration invariant, finite width budget and midpoint test. It adds a diagram, a worked example and three graded exercises with two hints and a complete solution each.

The [new block registry](newton-enclosures.tsv) tracks 15 obligations against the [one canonical Lean file](proofs/NewtonSquareRoot.lean). Two rows define mathematical objects and thirteen are theorem declarations. The code names and axiom-query lines have been checked against the registry. The block has 0/15 kernel-verified obligations recorded. Coverage for the full book is undetermined. Code excerpts must be extracted from the compiled source using this mapping when integrating the chapter in the existing companion.

Notation follows the lessons. The target is \(a=r^2\), \(r>0\). The upper endpoint is \(u\), the updated upper endpoint is \(v=N_a(u)\), and \(L_a(u)=a/u\) is the corresponding lower endpoint. The dependency order is tangent step and error law, bracket construction, iteration invariant and width budget, then stopping test and exercises. Page allocations for the full 550-page volume remain provisional until the existing reading and companion have been inventoried. The numerical-methods increment will use its measured rendered space, including full proofs and code, as the first evidence for that allocation.

## Verification checkpoint

Reviewed branch parent 94684bc532c26cd05491d0e36e6047f98369efb1 against main 7616f4c757950f272fb74bf5e982810bc2edcc12. The main [reading-site build](https://github.com/AItoBit/math-books/actions/runs/53250847406) and [Pages deployment job](https://github.com/AItoBit/math-books/actions/runs/53250847406/job/164918041062) succeeded. The public URLs could not be fetched in this execution. The branch's draft workflow skipped the Books job at the parent SHA. The local execution environment failed to connect. No pinned Lean replay or axiom output has therefore been observed for the draft, and there is no new rendered edition.

Exact-rational checks in the execution tool covered 750 positive target/start pairs (targets \(a/7\) for \(a=1,\ldots,30\), initial estimates \(x/5\) for \(x=1,\ldots,25\)), each with the initial square-based enclosure and three nested-bracket/width checks, for 2,250 update checks. The \(\sqrt7\) endpoints, width and strict tolerance inequality were also compared exactly. These are arithmetic cross-checks. The kernel audit, semantic correspondence after elaboration and the full-volume obligation audit remain pending.

The exact-rational checks can be reproduced with Python:

~~~python
from fractions import Fraction as Q

def step(a, x):
    return (x + a / x) / 2

for a_index in range(1, 31):
    a = Q(a_index, 7)
    for x_index in range(1, 26):
        upper = step(a, Q(x_index, 5))
        lower = a / upper
        assert lower**2 <= a <= upper**2
        budget = upper - lower
        for _ in range(3):
            new_upper = step(a, upper)
            new_lower = a / new_upper
            budget /= 2
            assert lower <= new_lower <= new_upper <= upper
            assert new_lower**2 <= a <= new_upper**2
            assert new_upper - new_lower <= budget
            lower, upper = new_lower, new_upper

upper = step(Q(7), Q(3))
assert upper == Q(8, 3)
upper = step(Q(7), upper)
lower = Q(7) / upper
assert (lower, upper) == (Q(336, 127), Q(127, 48))
assert upper - lower == Q(1, 6096)
assert (upper - lower) / 2 < Q(1, 10000)
~~~

Reproduce the subject and project checks from a clean checkout after recovering the executor:

~~~sh
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/NewtonSquareRoot.lean
lake build
python tools/book_folders.py --check
python tools/test_curriculum.py
python3 tools/build.py
~~~

The repository pins Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Record the compiler and actual axiom output before starting the broader build. After listing extraction, generate the actual Verso, HTML, reproducible LaTeX/PDF and EPUB editions together. Check the rendered page count, clipping, download links, listing parity and EPUBCheck.

The author's first review covered the algebra, dependency order, motivation, statements and solutions, boundary cases and the scope of the source citation. The diagram source and registry received a source-level review. The visual review of rendered formats, kernel/axiom review, full bibliography review, scored editorial assessment and final publication audit are open. No external review has occurred.

**Next obligation.** Recheck the latest GitHub base, run the focused Newton module and save its axiom output. Then close the previous lesson's two unregistered obligations, uniqueness of the tangent zero and the horizontal tangent at zero, before extracting both sections into the existing companion.
