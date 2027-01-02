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

The [enclosure registry](newton-enclosures.tsv) tracks 15 obligations against the [one canonical Lean file](proofs/NewtonSquareRoot.lean). Two rows define mathematical objects and thirteen are theorem declarations. The code names and axiom-query lines have been checked against the registry. The block has 0/15 kernel-verified obligations recorded. Coverage for the full book is undetermined. Code excerpts must be extracted from the compiled source using this mapping when integrating the chapter in the existing companion.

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


## January 2 continuation

This checkpoint starts from draft commit 5f6829217e4aac4a3297cb3c52c40c0b6ca84bf1 and reviews main at 8dea0758677e7400957c6d65aa0a6ca6815b2ed6. The four intervening main commits touched research N37 paths. Those paths do not overlap this manuscript. F9 and the other open manuscripts continue in their own pull requests. The seventeen catalogue exclusions remain outside the scope of this branch.

The [revised tangent lesson](chapters/newton-square-root.md) now distinguishes the derivative, the tangent as an affine function, existence of its zero and uniqueness of that zero. It treats both cases at a flat tangent and records the intermediate rational iterate in the two-step solution. The [next chapter](chapters/newton-relative-accuracy.md) proves the exact quadratic width formula, derives a computable bound before the next update, and derives a positive-lower-endpoint certificate for relative error. It includes a direct check of a width, a counterexample to using the absolute threshold as a relative threshold, and three solutions with two hints each.

The [tangent and relative-accuracy registry](newton-certificates.tsv) contains 22 rows. Together with the 15 enclosure rows the manuscript has 37 registered obligations, with 40 distinct declarations and matching axiom queries. Multiple calculations and proof methods can appear in the same inventory row. Static checks matched identifiers to manuscript text and each declaration to its registry and axiom query. No declarations in this draft have a recorded pinned-kernel result yet. Therefore draft kernel coverage is 0/37 (0%) and full-volume coverage remains undetermined. The existing companion PDF has 17 rendered pages against the N1 volume target of 550. The new manuscript has no measured page count.

### Scope and provisional allocation

The undergraduate sequence is real numbers and limits, differential calculus, integral calculus, numerical methods, then elementary functions and introductory differential equations. The existing Real Analysis reading is a prerequisite and coverage reference, and its own edition is outside this PR. Use the provisional page budgets of 16 for front matter, 104 for real numbers, sequences and limits, 112 for differential calculus, 100 for integral calculus, 82 for numerical methods, 76 for elementary functions and first differential equations, and 60 for solutions, bibliography and indexes. Reallocate pages when the inventory of the existing companion and semester reading identifies the remaining gaps. The budget counts future typeset content and is not a measurement.

The current dependency path is the power rule → shifted-square tangent → exact upper error → reciprocal lower endpoint → nested brackets and midpoint error → quadratic width and relative accuracy. The relative certificate needs a positive lower endpoint. Its scale-invariance exercise applies the same fraction after changing both endpoints by a positive factor. The existing diagram records the nested ordering. Its text alternative names every endpoint.

### Checks for this increment

Exact-rational checks in the execution tool evaluated 750 positive input and target pairs for the tangent-zero algebra and width identity and 750 positive root and upper-estimate pairs for the quadratic budget, relative certificate and scaling identity. The second grid includes 30 zero-width pairs. The grids contributed 3,750 exact comparisons. Separate checks evaluated the worked width, rational endpoints for seven, the exact relative budget \(1/32256\), and the counterexample. To reproduce the arithmetic comparisons:

~~~sh
python3 - <<'PY'
from fractions import Fraction as Q

def step(target, estimate):
    return (estimate + target / estimate) / 2

for i in range(1, 31):
    for j in range(1, 26):
        a, u = Q(i, 7), Q(j, 5)
        l, v = a / u, step(a, u)
        assert v - a / v == (u - l)**2 / (4 * v)
        assert u**2 - a == 2 * u * (u - v)

for i in range(1, 31):
    for j in range(25):
        r = Q(i, 7)
        a, u = r**2, r + Q(j, 5)
        l, v = a / u, step(a, u)
        c = Q(j + 1, i + 1)
        assert v - a / v <= (u - l)**2 / (4 * l)
        assert abs((u + l) / 2 - r) / r <= (u - l) / (2 * l)
        assert (c * u - c * l) / (2 * c * l) == (u - l) / (2 * l)

assert Q(13, 4) - Q(40, 13) == Q(9, 52)
u = step(Q(7), step(Q(7), Q(3)))
l = Q(7) / u
assert (l, u) == (Q(336, 127), Q(127, 48))
assert (u - l) / (2 * l) == Q(1, 32256) < Q(1, 30000)
assert abs((Q(1, 10) + Q(3, 5)) / 2 - Q(1, 5)) / Q(1, 5) == Q(3, 4)
PY
~~~

The Lean source uses the power and constant-subtraction rules from the pinned Mathlib. Their signatures were inspected at the pinned revision. The executor failed to connect again, and the draft's [previous Books run](https://github.com/AItoBit/math-books/actions/runs/53257770233) was skipped. The [main build and Pages run for the reviewed base](https://github.com/AItoBit/math-books/actions/runs/53263204124) was in progress at review time. It does not cover this draft. The last confirmed successful deploy observed in the preceding checkpoint was at 7616f4c75795. The public reader could not be fetched in this execution.

### Editorial review and next obligation

| Pass | Evidence at this checkpoint |
| --- | --- |
| 1. Mathematics | Source review of sign hypotheses and independently computed rational identities |
| 2. Logical architecture | Dependencies checked from the tangent through the relative certificate |
| 3. Pedagogy | The absolute-to-relative transition starts from the same existing bracket |
| 4. Proof quality | Difference of tangent heights, square completion and positive cross multiplication appear explicitly |
| 5. Exercises | Checked three distinct relative-accuracy tasks, with two hints and a solution reference each |
| 6. Solutions | Recalculated the scale-free budget and the second-step bound for seven |
| 7. Lean | Registry and axiom-query presence checked. Elaboration, kernel replay and dependency audit remain open |
| 8. Boundary cases | Checked flat tangent at both zero and nonzero targets in prose, negative fixed point, and zero-width inputs |
| 9. Editorial quality | Reviewed the lesson sequence, notation and internal exercise links at source level |
| 10. Visual quality | Existing schematic order is cross-referenced. Rendered review remains open |
| 11. Bibliography | Matched the supplied calculus reading's §13.4 to the material used for scope. Full-volume bibliography audit remains open |
| 12. Publication | Awaiting compilation, listing extraction, clean builds, generated editions and public links |

This is author self-review. The numerical and static checks do not replace Lean. No independent review or final editorial score is recorded.

**First pending check.** Replay the single Newton module under the pinned toolchain with the command above and retain the actual output for the branch SHA. Audit the results before reusing them in the existing companion. For the next writing block, use the width bound to prove a finite stopping guarantee for positive tolerances and compare it with the quadratic width estimate, handling a collapsed interval separately. Then continue the semantic audit and integrate exact extracted listings into all formats once the source compiles.
