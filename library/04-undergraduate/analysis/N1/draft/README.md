# N1 · Calculus review

**Status.** Study draft on [PR #315](https://github.com/AItoBit/math-books/pull/315), branch
`books/n1-calculus`. Year 1, Semester 1. The undergraduate catalogue assigns 550 pages.

**Latest block.** [Secants and local bounds](chapters/secants-local-bounds.md) and
[Controlling a change](chapters/controlling-change.md). See the
[secants and change bounds checkpoint](#secants-and-change-bounds-checkpoint).
Earlier entries below record their respective checkpoints.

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

## Finite stopping checkpoint

The fourth lesson, [When a Newton computation is guaranteed to stop](chapters/newton-stopping.md), proves that one finite index suffices for both midpoint tolerances. It derives a positive width goal from the initial lower endpoint, proves eventual attainment with induction and the Archimedean property, and explains when the quadratic bound improves the global halving factor. It includes a two-tolerance example, three graded exercises with two hints and linked full solutions, and a counterexample to promising a finite zero-width certificate. The dependency path is the existing width invariant → dyadic comparison → positive width attainment → both midpoint certificates. The local rate comparison branches from the earlier quadratic width estimate and rejoins the exercise set through the nested-bracket invariant.

### Basis reviewed

- The planning PDF's page 9 points N1 to Real Analysis. The supplied Calculus PDF's page 9 is a contents page. The previously audited §13.4 remains the scope reference for the numerical-methods sequence.
- The [N1 directory on main](https://github.com/AItoBit/math-books/tree/8dea0758677e7400957c6d65aa0a6ca6815b2ed6/curriculum/04-undergraduate/N1) contains a 216-page Calculus II snapshot. Its Lean file has the same blob as the [canonical Calculus II source](https://github.com/AItoBit/math-books/blob/8dea0758677e7400957c6d65aa0a6ca6815b2ed6/MathBooks/Calculus.lean). The Year 1, Semester 2 index and module catalogue assign that edition to N2. The existing N1 proof companion is the 17-page study PDF, whose eleven named results do not cover the Newton stopping argument.
- The undergraduate volume catalogue specifies 550 pages and F1 as prerequisite. All seventeen exclusions from the planning PDF are present in the undergraduate volume catalogue and edition directories. This checkpoint compares draft parent b1d2a96846406c93af8eb55396d1b03088689dcb to main 8dea0758677e7400957c6d65aa0a6ca6815b2ed6. Their changed paths are disjoint. The F9 draft uses its own PR #113.
- The [main Books and Pages jobs](https://github.com/AItoBit/math-books/actions/runs/53263204124) succeeded for that main revision. Direct checks of the public reader URLs were unavailable. At the parent SHA the [draft PR's Books job](https://github.com/AItoBit/math-books/actions/runs/53263925059) was skipped by the draft condition.

### Inventory and reproducibility

The two TSV registries now track 47 mathematical obligations mapped to 51 distinct declarations in the same canonical Newton file. The fourth lesson adds 10 obligations and 11 declarations, including two declarations for the final exercise's proof. Source checks accounted for all 51 declarations and axiom-query lines and matched the new lesson identifiers and exercise anchors. No proof placeholders, new axioms or native decision shortcuts were found in the Lean source. For the draft, pinned-kernel verification remains at **0/47 obligations**. The complete-volume denominator remains undetermined. The existing companion measures **17 rendered pages** against the **550-page N1 target**. The augmented draft has no new rendered page count.

An exact rational cross-check used 192 root/initial-estimate pairs, including 12 brackets collapsed at the initial step. The largest stopping index in this grid was six. The check included the dyadic comparison for indices 0 through 40, lower and upper enclosure, strict width for nonexact starts, each available halving and quarter-width check, the two returned midpoint errors, and the worked certificate for the target 2. Equivalent arithmetic can be reproduced from the draft checkout as follows.

~~~sh
python3 - <<'PY'
from fractions import Fraction as Q

def step(target, upper):
    return (upper + target / upper) / 2

for n in range(41):
    assert Q(n + 1, 2**n) <= 1

maximum = 0
for i in range(1, 13):
    for j in range(16):
        r = Q(i, 8)
        target = r * r
        upper = r + Q(j, 8)
        lower = initial_lower = target / upper
        goal = min(Q(1, 80), 2 * initial_lower * Q(1, 25))
        for n in range(9):
            width = upper - lower
            assert initial_lower <= lower <= r <= upper
            assert (width == 0) if j == 0 else (width > 0)
            if width <= goal:
                break
            next_upper = step(target, upper)
            next_lower = target / next_upper
            next_width = next_upper - next_lower
            assert next_width <= width / 2
            if width <= lower:
                assert next_width <= width / 4 and next_width <= next_lower
            upper, lower = next_upper, next_lower
        else:
            raise AssertionError("The grid case exceeded its check budget")
        error = abs((lower + upper) / 2 - r)
        assert error <= Q(1, 160) and error / r <= Q(1, 25)
        maximum = max(maximum, n)
assert maximum == 6

upper = step(Q(2), Q(3, 2))
lower = Q(2) / upper
width = upper - lower
assert (lower, upper, width) == (Q(24, 17), Q(17, 12), Q(1, 204))
assert width / 2 <= Q(1, 400) and width / (2 * lower) <= Q(1, 560)
assert Q(2, 400) < Q(1, 6) and 2 * Q(4, 3) * Q(1, 560) < Q(1, 6)
PY
~~~

### Editorial and verification record

| Review | Evidence for this increment |
| --- | --- |
| Mathematics, logic and proof | Checked the induction at zero and successor, the monotonicity of division at positive denominators, and the two uses of the minimum. Checked the proof chain against the manuscript order. |
| Pedagogy and editing | Checked the distinction between certificate success and actual error. Reviewed notation and the exercise/solution links. |
| Exercises, solutions and boundary cases | Recomputed the rational worked example, reviewed the zero-width and strict-width cases, and checked persistence of the quarter-width hypothesis. |
| Lean | Inspected the Archimedean import and witness signature at the pinned Mathlib revision and matched the source registry. The executor was unavailable. No elaboration, kernel or transitive-axiom result is recorded. |
| Visual and bibliographic review | Confirmed the source-level reference to the existing bracket diagram and the previous reading attribution. The rendered diagram, typography and book-wide bibliography remain open. |
| Publication | Still a draft. The clean-build checks, exact listing extraction, rendered PDF inspection, EPUBCheck, listing parity and live URL checks for the new material remain open. |

This increment received author self-review. An external review and a release score remain pending until the evidence for the full rubric is available.

**Resume from Lean replay.** Use the focused command under the pinned Lean and Mathlib versions above. Save the actual compiler and axiom output against the tested SHA. Correct any elaboration failures and rerun the source map before extracting the four Newton lessons' complete listings into the existing companion. Review the rendered result before making catalogue changes. The next editorial section after that checkpoint is an audit of which numerical-integration error arguments remain uncovered by the companion and the semester reading.


## Quadrature checkpoint

**Source base.** Continued from `18519f116595aa8ccb8df2e3c7248de49d097f44` after comparing it with main `87c3fa567c55394ca029c604ca48db766debf0cf`. Main's intervening research and shared reader changes are outside the N1 paths. The current [main Books run](https://github.com/AItoBit/math-books/actions/runs/53274170438) was in progress at inspection. The previous [Books and Pages run](https://github.com/AItoBit/math-books/actions/runs/53263204124) succeeded for main `8dea0758677e`. Direct reader fetches could not be confirmed here. The prior [draft Books run](https://github.com/AItoBit/math-books/actions/runs/53270538263) skipped the Books job.

**Scope check.** Page 9 of the planning PDF points N1 to Real Analysis. The supplied 607-page N1 course PDF lists integration, quadrature and the later chapters on elementary functions and introductory differential equations. Its §§10.2–10.5 and 13.5 locate the relevant course prerequisites and quadrature section. On main, the [Calculus Proof Companion](https://github.com/AItoBit/math-books/blob/87c3fa567c55394ca029c604ca48db766debf0cf/curriculum/04-undergraduate/N1-calculus-companion/Calculus.md) gives integral linearity, the constant integral and reversal. The [Real Analysis module](https://github.com/AItoBit/math-books/blob/87c3fa567c55394ca029c604ca48db766debf0cf/MathBooks/RealAnalysis.lean) covers the Darboux gap, order of integration, finite sample comparisons, and exact trapezoid calculations for identity and square examples. This block adds a dyadic error certificate for a monotone integrable function, an explicit failure for a continuous nonmonotone function, and a separate bound for the reported approximation. The legacy `curriculum/04-undergraduate/N1/` folder links the related N2 Calculus II artifacts. The volume CSV assigns N1, Year 1, 550 pages with F1 as prerequisite. The 17 editions excluded in the planning PDF remain outside this branch.

**New lessons.**

1. [Endpoint certificates for signed area](chapters/quadrature-endpoints.md) establishes the single-panel enclosure, computes a counterexample and solves the degenerate-panel exercise.
2. [A provable trapezoid error budget](chapters/quadrature-dyadic.md) proves the dyadic enclosure by restriction and additivity, exploits cancellation of interior samples, and derives an error bound with a signed worked example and two further exercises. Each of the three exercises has two hints and a linked complete solution.

The dependency order is endpoint recursion → constant integral comparison → midpoint split → ordered enclosure and exact width → trapezoid error → combined error. The endpoint diagram is [editable SVG](figures/quadrature-endpoints.svg) with an embedded text description. These lessons use the existing numerical-methods page allocation. The companion PDF has 17 rendered pages against 550 for the intended volume. The additional manuscript has no measured page count.

### Evidence and reproduction

The [quadrature inventory](quadrature.tsv) has 12 obligations mapped to 12 declarations and 12 axiom queries in the [canonical Lean file](proofs/DyadicQuadrature.lean). Two declarations define the sums and estimate. The other ten state results including the counterexample, worked example and exercise solutions. Across all six lessons, the draft now has 59 registered obligations and 63 distinct declarations. Source identifiers, exercise links, and axiom-query presence were checked. Kernel and transitive axiom audit results remain at 0/59. The source review does not certify elaborated statement correspondence. The full-volume mathematical inventory is incomplete.

The [exact rational check](checks/quadrature.mjs) ran successfully against 1,176 flat-grid cases, including zero-length intervals, constant rates and negative signed heights, plus both worked endpoint examples. It compared each enclosure with a polynomial primitive, checked the exact width and tested the two error budgets. It does not evaluate Lean.

From a clean checkout, reproduce the checks in phases. Save the SHA and logs after each phase.

~~~sh
node library/04-undergraduate/analysis/N1/draft/checks/quadrature.mjs
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/NewtonSquareRoot.lean
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/DyadicQuadrature.lean
~~~

Both Lean files must use v4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The current checkout environment was unavailable. The pinned source signatures for interval monotonicity, restriction, additivity, constants, and polynomial integrals were inspected. The focused checks, actual axiom logs, and semantic review of each elaborated proof remain open. After integration into the existing companion, separately run `lake build`, `python tools/book_folders.py --check`, `python tools/test_curriculum.py` and `python3 tools/build.py` against current main. Build and inspect LaTeX/PDF, Verso, HTML and EPUB, run EPUBCheck and check listing parity and links. Insert the listings directly from the compiled source.

### Review record

| Pass | Evidence or open requirement |
| --- | --- |
| 1. Mathematics | Checked interval inclusion and signed comparisons. The exact test used values from a polynomial primitive. |
| 2. Logical architecture | Checked that endpoint sums precede their enclosure and cancellation precedes the final budget. |
| 3. Pedagogy | Reviewed the transition from Newton brackets to integral brackets, including what the samples can certify. |
| 4. Proof quality | Reviewed the two interval restrictions and the equality of child widths used for cancellation. |
| 5. Exercises | Checked three distinct tasks with exercise identifiers, two hints and reciprocal solution links. |
| 6. Solutions | Reviewed the degenerate recursion, exactness for constants, and composition with arithmetic error. |
| 7. Lean | Checked the source registry and pinned library signatures. Kernel replay, axiom output and elaborated correspondence are open. |
| 8. Boundary cases | Checked zero-length intervals and constants. The polynomial counterexample distinguishes endpoint agreement from order of the interior. |
| 9. Editorial quality | Reviewed notation, headings and progression at source level. |
| 10. Visual quality | Checked diagram labels and text alternative in source. Rendered-format review is open. |
| 11. Bibliography | Checked the course PDF section numbers and the existing companion's attribution. Full bibliography review is open. |
| 12. Publication | PDF, EPUBCheck, catalogue integration, listing parity and public-link validation for this draft are open. |

Author self-review only. An evidence-based final editorial score and external review remain open.

**Resume.** Begin with the focused Newton replay pending from the previous checkpoint, then replay DyadicQuadrature. Inspect and save the actual axiom output and reconcile the prose and Lean declarations. If those checks pass, extract the six lessons' complete listings and integrate them into the existing N1 companion. Its next numerical-integration topic is deriving smooth-function trapezoid error bounds and explaining when the monotone endpoint certificate still applies.

## Signed curvature checkpoint

This increment was prepared from N1 draft commit `d357a8c4fc983fec1a7e8b398e8a3c1039adc6ec` and compared with main at `f65c1695c9d7f0345ff92d0c96e936d5f1f409ff`. The branch comparison was eight commits behind main and five ahead before this checkpoint. The concurrent changes to the site, curriculum tests and research material do not overlap this draft. The planning PDF, the semester index and `curriculum/04-undergraduate/volumes.csv` place N1 in Year 1, Semester 1 with a 550-page target. All 17 editions excluded by the planning PDF are outside this change. The existing N1 companion was merged via [#123](https://github.com/AItoBit/math-books/pull/123). Its established PDF has 17 pages by the earlier page-tree inspection. The new manuscript has no measured rendered page count.

### Scope and manuscript

[Which side of the integral is the trapezoid on?](chapters/quadrature-signed.md) follows the two endpoint quadrature lessons. Real Analysis §75 gives elementary trapezoid calculations, and the supplied N1 reading, §13.5, gives the standard absolute error bound. This lesson develops a two-sided signed certificate from distinct lower and upper curvature bounds. It derives the exact weighted error using integration by parts twice, carries the lower and upper bounds through dyadic subdivision and recovers a computable interval for the integral. The worked example verifies sharpness on a symmetric square that has neither direction of monotonicity on the full panel. Two graded exercises include two hints and a complete solution each.

The block depends on differentiation and interval integration by parts, endpoint sums, and midpoint subdivision, in that order. The [weighted panel figure](figures/quadrature-weight.svg) supports the first two sections. Within the existing 82-page numerical-methods allocation, budget 2 pages for the weight and its integral, 3 for the signed panel theorem and full listings, 3 for subdivision and the independently calculated example, and 2 for the exercises and formal solutions. Reassess the provisional 10-page suballocation after typesetting.

### Verification checkpoint

The [signed registry](quadrature-signed.tsv) adds 14 obligations mapped to 12 distinct declarations in the [canonical quadrature file](proofs/DyadicQuadrature.lean). Two registry rows point to intermediate arguments inside their parent proofs. Together with the previous work, the draft inventory contains 73 obligations and 75 distinct Lean declarations. The confirmed pinned-kernel count remains 0 of 73 for the branch. Full-volume coverage remains undetermined. The existing edition's eleven declarations belong to a separate earlier check.

Source checks matched the new obligation identifiers, 12 declaration names, 12 axiom queries and reciprocal exercise links. The [exact-arithmetic script](checks/quadrature.mjs) passed 546 weighted panel identities, 2,730 signed dyadic enclosures, and both symmetric-square computations. The new check compares the flat-grid formula with polynomial primitives for affine, convex, concave and sign-changing curvature on ordered rational intervals, including degenerate panels. The pre-existing 1,176 cases and two endpoint examples also passed. These checks cover arithmetic and examples. The pinned Lean kernel has yet to check this draft.

The workspace executor failed to connect. The last confirmed [main Books and Pages run](https://github.com/AItoBit/math-books/actions/runs/53263204124) succeeded for both jobs. The Books workflow skips draft pull requests. The live reader and companion URLs could not be retrieved in this run.

Reproduce stages in sequence, recording commit, compiler output and axiom dependencies after each command:

~~~sh
node library/04-undergraduate/analysis/N1/draft/checks/quadrature.mjs
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/NewtonSquareRoot.lean
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/DyadicQuadrature.lean
~~~

Use Lean v4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The second proof file covers both endpoint sums and the new signed curvature block. Extract complete listings from the compiled source once the focused checks pass. Clean integration still needs the applicable workflows, `lake build`, `python tools/book_folders.py --check`, `python tools/test_curriculum.py` and `python3 tools/build.py`. Check the rendered LaTeX/PDF, Verso, HTML and EPUB, with EPUBCheck, listing parity and links, before releasing the companion.

### Editorial review record

| Pass | Evidence or open requirement |
| --- | --- |
| 1. Mathematics | Checked the sign in both applications of integration by parts, the cubic scaling of the panel weight and the two sign inequalities. |
| 2. Logical architecture | Weighted identity precedes panel comparison, which precedes child restriction and additive composition. |
| 3. Pedagogy | The example changes direction within the panel so the role of curvature is visible. |
| 4. Proof quality | Both integration-by-parts boundary terms and the weighted polynomial integral are derived in full. |
| 5. Exercises | Two graded tasks with two hints each and links to their solutions. |
| 6. Solutions | Verified the choice of bounds for a concave or affine function and checked the square against its primitive. |
| 7. Lean | Checked relevant pinned Mathlib signatures, source identifiers and axiom queries. Elaboration, transitive axiom output and compiled semantic correspondence remain open. |
| 8. Boundary cases | Checked zero panel width, negative second derivatives, constant curvature and curvature that changes sign. |
| 9. Editorial quality | Reviewed the sign convention, notation and source-level references. |
| 10. Visual quality | Reviewed the normalized weight diagram and its text alternative in source. Rendered review remains open. |
| 11. Bibliography | Checked the supplied reading's §13.5 and Real Analysis §75 against the audited sources. Full bibliography review remains open. |
| 12. Publication | Complete format builds, exact pagination, listing parity and public-link validation remain open. |

The review is an author self-review. Final scoring and external review are pending.

**Resume.** Recover the executor and begin with the pending Newton proof replay, followed by the complete quadrature file. Then integrate the seven lessons and extracted listings into the existing Calculus companion. The next authoring obligation is a composite certificate that combines separate curvature bounds on subintervals where the curvature changes sign.


## Local curvature checkpoint

This draft builds on `f318117d6180d559ed07b178bb156cf517232feb`. Main was `f65c1695c9d7f0345ff92d0c96e936d5f1f409ff` at the comparison. The starting draft was six commits ahead and eight behind main. The paths changed on main and the draft are disjoint. The F9 work remains on [its own branch and PR](https://github.com/AItoBit/math-books/pull/113). The [undergraduate catalogue](../../../../../curriculum/04-undergraduate/volumes.csv) confirms the 550-page N1 target and the 17 exclusions listed in the planning PDF. The sole existing N1 edition remains the 17-page companion merged in [#123](https://github.com/AItoBit/math-books/pull/123). The new material has no measured rendered page count.

### Scope and lesson

[Integrating across a change of curvature](chapters/quadrature-composite.md) addresses a gap in the existing N1 companion and its related Real Analysis reading. It proves that signed estimates with separate curvature ranges compose over adjacent blocks, derives the midpoint correction with a certified error radius, and compares local against global ranges on an identical mesh. The worked cubic checks the example directly by integration. Three exercises with two hints each cover a zero-width block, failure of odd cancellation on a nonsymmetric mesh, and comparison of two refinements.

This block depends on interval integrability and additivity, the signed dyadic theorem, then block composition and centering. The editable [sample diagram](figures/quadrature-split.svg) shows the curvature regions and quadrature nodes. Allocate 2 pages for definitions and prerequisites, 3 for the composition and centering proofs with listings, 3 for the cubic and diagram, and 3 for exercises, solutions and corresponding listings within the 82-page numerical-methods budget. These allocations are provisional until the editions render.

### Verification and reproducibility

The [local curvature registry](quadrature-composite.tsv) maps 19 mathematical obligations to 16 new declarations and axiom queries in the existing [canonical quadrature file](proofs/DyadicQuadrature.lean). The draft has 92 inventoried obligations and 91 distinct Lean declarations. Confirmed kernel coverage is 0 of 92 for this draft. Full-volume coverage remains undetermined. Source checks matched the 19 identifiers to the prose, the 16 declaration and query names to the registry, and exercise anchors to reciprocal solution links. The existing published companion's prior checking is separate.

The [exact rational check](checks/quadrature.mjs) passed 7,425 composite cases for five affine or polynomial rates on adjacent blocks of independently chosen depth, including degenerate blocks and sign changes in curvature. It computed the integral from a polynomial primitive and checked the signed and centered inequalities and the nesting relative to a single curvature range. The worked cubic split, odd cubic on an asymmetric mesh, and two refinement choices passed. The same execution also passed the previous 1,176 endpoint cases, 546 weighted identities, 2,730 signed enclosures and the earlier worked checks.

Reproduce in this order on the pinned checkout and save a separate log at each stage:

~~~sh
node library/04-undergraduate/analysis/N1/draft/checks/quadrature.mjs
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/NewtonSquareRoot.lean
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/DyadicQuadrature.lean
lake build
python tools/book_folders.py --check
python tools/test_curriculum.py
python3 tools/build.py
~~~

The executor failed before a shell was available. The branch's draft workflow [skipped at the parent](https://github.com/AItoBit/math-books/actions/runs/53282672372). The [Books and Pages run on main](https://github.com/AItoBit/math-books/actions/runs/53280789921) succeeded for both jobs. Direct retrieval of the live reader and companion failed in this execution. Lean stays pinned at v4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The pinned signatures of adjacent-interval integrability, integral additivity, the integral of a power, and the derivative of a power were inspected. The focused compilations, actual axiom logs, clean project checks and new formats are still open.

### Review record

| Pass | Evidence or open requirement |
| --- | --- |
| 1. Mathematics | Checked sign orientation, shared-endpoint additivity, translation to the center, and interval nesting against exact arithmetic. |
| 2. Logical architecture | Ordered the curvature factor, certificate, construction, composition, and recovery of the integral. |
| 3. Pedagogy | Held the samples fixed when comparing local and global bounds. Distinguished a depth budget from a panel-count budget. |
| 4. Proof quality | Both bounds are added separately. The signed certificate retains the integrability premise used by interval additivity. |
| 5. Exercises | Checked three different tasks, with difficulty, two hints, and reciprocal solution links. |
| 6. Solutions | Recomputed the cubic by integration and arithmetic, and computed both radii from the corresponding signed bounds. |
| 7. Lean | Checked the registry and pinned library source. Kernel, transitive axiom and elaborated correspondence reviews are pending. |
| 8. Counterexamples and boundary cases | Checked zero widths, a sign change in curvature, and an odd cubic on a mesh without reflection symmetry. |
| 9. Editorial quality | Reviewed the sign convention and extended the previous chapter's notation and ordering. |
| 10. Visual quality | Checked diagram coordinates, labels and description in source. Rendered review remains pending. |
| 11. Bibliography | Checked the pinned Mathlib source and the catalogue's Real Analysis link. Full reference audit is pending. |
| 12. Publication | Full builds, listing extraction, exact pagination, PDF inspection, EPUBCheck, listing parity and live links remain pending. |

These are author self-reviews. External review and final editorial scoring are open.

**Resume.** Begin with the pending pinned Lean replay of NewtonSquareRoot, then replay DyadicQuadrature with the local curvature results. Fix elaboration issues and save the actual axiom logs. Next integrate the eight lessons and complete extracted listings into the existing companion and run the project and format checks. The next unwritten numerical-methods section is a tolerance-based refinement rule that compares the reduction in certified radius against the number of new panels.


## Refinement and tolerance checkpoint

The ninth draft lesson, [Spending panels to meet an error tolerance](chapters/quadrature-refinement.md), follows the composite signed certificate. It develops additive radii, the exact quartering law with fixed curvature bounds, and a one-level tolerance test. It compares certified gain per new panel, works the cubic at tolerance (3/4), and gives a fixed-budget counterexample to choosing by rate. There is a figure and there are three graded exercises with two hints and a full solution each. The new dependency path is signed certificate → summed radius → quartering and panel count → tolerance and rate tests → worked example and budget counterexample. No new public edition was generated. The currently published companion has 17 rendered pages against the 550-page volume target.

The [new registry](quadrature-refinement.tsv) records 20 mathematical obligations linked to 18 declarations and axiom queries. The combined draft contains 112 inventoried obligations and 109 distinct declarations. Source checks matched identifiers, links and axiom queries. The independent exact-rational script reported 1,296 new refinement comparisons and the budget counterexample in addition to the earlier tests.

The [first pinned replay](https://github.com/AItoBit/math-books/actions/runs/53295004790) fetched the pinned imports and found errors in the Newton module. This checkpoint corrects the direction of the positive-denominator equivalence for the reciprocal bracket bound and removes the reported redundant tactics. The job had skipped quadrature after Newton failed. The revised branch-only workflow records separate results for both modules. This checkpoint makes no successful kernel claim for the changed sources. The workflow does not replace the integral project build or edition checks.

The planning PDF's page 9 links N1 to Real Analysis, and the semester index matches it. The undergraduate CSV fixes the 550-page target. The published companion's PDF, source and catalogue entry stay in their existing paths. Current main `f65c1695c9d7` was incorporated without overlapping edits outside this draft and its branch workflow. Its [Books and Pages run](https://github.com/AItoBit/math-books/actions/runs/53280789921) succeeded.

Reproduce the subject checks in a clean checkout after caching the Mathlib imports listed at the top of the modules.

~~~sh
git rev-parse HEAD
sha256sum library/04-undergraduate/analysis/N1/draft/proofs/*.lean
lake env lean --version
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/NewtonSquareRoot.lean
lake env lean library/04-undergraduate/analysis/N1/draft/proofs/DyadicQuadrature.lean
node library/04-undergraduate/analysis/N1/draft/checks/quadrature.mjs
python tools/book_folders.py --check
python tools/test_curriculum.py
~~~

| Review | Author's evidence for this increment |
| --- | --- |
| 1. Mathematics | Recalculated the signed-width decomposition, quartering law, and new sample budgets |
| 2. Logical architecture | Checked the five dependencies in the lesson order above |
| 3. Pedagogy | Used the same cubic to separate accuracy, panel costs, and the requested tolerance |
| 4. Proof quality | Made explicit the positive cost needed for the gain-rate equivalence |
| 5. Exercises | Checked prerequisite availability, difficulty progression, and hint and solution links |
| 6. Solutions | Independently checked the numerical comparisons at exact rationals |
| 7. Lean | Checked the registry and axiom query mapping. Compilation and semantic review of this source remain pending |
| 8. Boundary cases | Checked zero curvature spread, zero-width radius and equality at the tolerance |
| 9. Editorial quality | Reviewed the source in reading order and kept the notation from the signed certificate |
| 10. Visual quality | Reviewed the diagram source and alternative text. Rendered inspection remains pending |
| 11. Bibliography | Checked the pinned ordered-field equivalence and its two positivity hypotheses |
| 12. Publication | Awaiting full project build, code extraction, cross-format validation and public links |

The review is by the author. Full scoring awaits measured editions and pinned Lean evidence. External review is pending. Reconcile the first replay of the current SHA, including the axiom output, before extracting listings. The next writing obligation is a finite collection of blocks with integer costs and an exact allocation of a prescribed panel budget.

### Pinned replay repair

The [second replay](https://github.com/AItoBit/math-books/actions/runs/53295542813) compiled the Newton module successfully and reported only the standard foundational axioms. The quadrature module reported outdated integral names, a missing explicit measure, a mismatch between normalized and unnormalized statements, redundant tactics, and one natural-number subtraction goal. The fixes preserve the statements. The new midpoint ordering and zero-integrand derivative proofs bring this block to 22 obligations and 20 declarations, for 114 obligations and 111 declarations in the draft. Recheck quadrature and its axiom output before extracting listings. The exact numerical suite passed in the same run.

The clean folder check reported ten stale generated indexes, starting with A3. This draft does not own those catalogue files. The workflow now runs both required catalogue checks independently and compares the folder failure with a clean checkout of main. The complete format build and rendered edition checks remain pending.

The [third replay](https://github.com/AItoBit/math-books/actions/runs/53295968123) again passed Newton and the arithmetic suite, and reduced the quadrature errors to one rewrite at the panel-curvature comparison. The corrected proof exposes the pointwise products before pulling out the constants, identifies the weighted integral via integration by parts, and explicitly accounts for the factor of two. A clean checkout of main `f65c1695c9d7` reproduced the ten stale generated indexes. The curriculum test on the draft also reported five stale placement indexes, starting at Year 1, Semester 2. Those generated files are shared and need their own coordinated repair. The draft's branch workflow runs the repository build only after both proof modules pass.

## Finite panel allocation checkpoint

[Which refinements fit a fixed panel budget?](chapters/quadrature-allocation.md) continues the signed quadrature sequence. It derives the telescoping sample cost, proves the finite grid is exhaustive, and maintains a minimizing witness under finite-set induction. It works the entire two-panel decision and gives three exercises with two hints and a complete solution each. The proof of the minimum follows the comparison argument in the lesson. The exact-rational checker independently enumerates affordable one-step paths and agrees with the grid search in 1,872 cases, including zero radii and zero budgets, plus both worked budget comparisons.

Page 9 of the planning PDF points to Real Analysis. The current Year 1, Semester 1 index and the volume CSV agree on the placement and 550-page goal. The linked 273-page Real Analysis edition already proves a uniform trapezoidal error bound in lesson 75. Affordable choices across adjacent blocks with different starting depths and fixed curvature ranges are the gap addressed here. The existing N1 proof companion has 17 rendered PDF pages, 11 published declarations, and an established reader and download route. N2 is the catalogue entry for Calculus II. N3 Real Analysis and the other 16 excluded editions are outside the change.

The [allocation registry](quadrature-allocation.tsv) maps 14 obligations to 14 declarations. Both draft modules compiled under Lean v4.36.0 with Mathlib at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All 128 registry rows in the ten draft lessons now map to compiled declarations, and the 125 declaration-level axiom queries returned only approved foundations or no axioms. The [allocation axiom log](checks/allocation-axioms.txt) records the new results. These are counts of the current draft inventory. The remaining whole-volume inventory and semantic review are open.

| Module | SHA-256 of checked source |
| --- | --- |
| NewtonSquareRoot.lean | 4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3 |
| DyadicQuadrature.lean | 57687b14abd366d7b72f7272fd5a9cdae6897ab5ce45a566bd301b72e06ce59e |

Reproduce the focused replay and extract the 14 complete listings alongside their prose results and solutions.

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
lake env lean --version
python3 -c 'import json; print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"] == "mathlib"))'
sha256sum "$draft"/proofs/*.lean
lake exe cache get $(awk '/^import / {print $2}' "$draft"/proofs/*.lean | sort -u)
lake env lean "$draft/proofs/NewtonSquareRoot.lean"
lake env lean "$draft/proofs/DyadicQuadrature.lean"
node "$draft/checks/quadrature.mjs"
python3 "$draft/checks/allocation_listings.py" > /tmp/n1-allocation-with-listings.md
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
~~~

The prior [draft replay](https://github.com/AItoBit/math-books/actions/runs/53296298396/job/165051791559) passed both Lean steps and its full repository build. On a clean checkout of main at a35e52815c0ff87b17ea14b8d0e52363b078da47, the folder checker still reported ten stale indexes and the curriculum tests reported two errors, including five stale placement indexes. The [Pages reader](https://aitobit.github.io/math-books/read/calculus-proof-companion/) and its existing PDF returned HTTP 200 on January 2. This draft uses the existing PR and keeps the catalogue files outside the change.

| Review | Author's evidence for the allocation lesson |
| --- | --- |
| 1. Mathematics | Recalculated the cost recurrence, lower bound per extra level, witness invariant and tolerance equivalence. |
| 2. Logical architecture | Dependencies run from panel count and quartering to cost, membership, objective, minimum and tolerance. |
| 3. Pedagogy | Starts with the failed rate example and asks the reader to recover an exact choice with the same samples and bounds. |
| 4. Proof quality | Finite-set induction retains a witness and gains or retains it using explicit comparisons. |
| 5. Exercises | Checked three separate tasks with reciprocal solution links and two graduated hints per task. |
| 6. Solutions | Used the depth bound at budget zero, exact arithmetic at budget three and transitivity for nested budgets. |
| 7. Lean | Replayed both modules, matched the registry to the axiom output and reviewed the allocation statements against the prose. |
| 8. Boundary cases | Covered zero budget, zero radius, ties and a budget that leaves unused capacity. |
| 9. Editorial quality | Defined all cost and radius symbols before use and distinguished the estimate from its certified radius. |
| 10. Visual quality | Reviewed all seven rendered preview pages, the diagram, stars and code glyphs. Compared PDF code with the source after normalizing wrapping and whitespace. |
| 11. Bibliography | Checked the linked N3 lesson against its PDF and the finite-extrema reference at the pinned Mathlib commit. |
| 12. Publication | The full-volume listing and layout audit, Verso integration, PDF, EPUBCheck and deployment remain open. |

### Standalone preview and clean integration

The [preview builder](print/allocation-preview.sh) produces HTML, EPUB and LaTeX/PDF from the same extracted listings. This preview covers the allocation lesson within the N1 draft. It does not replace the live companion or a project-generated Verso edition. The clean render used Pandoc 3.1.11.1, Tectonic 0.17.0, Inkscape and the DejaVu Sans fonts. The PDF has seven pages. The log had no missing document glyphs or overfull boxes. EPUBCheck 5.3.0 found zero errors and zero warnings. All fourteen complete proof listings matched the canonical extraction in HTML and EPUB verbatim, and in PDF after ignoring indentation and line wrapping. The HTML has anchors for all three exercises and all three solutions. A final typography pass and link check in the companion itself remain open.

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
bash "$draft/print/allocation-preview.sh" /tmp/n1-allocation-preview
pdfinfo /tmp/n1-allocation-preview/Allocation.pdf
epubcheck /tmp/n1-allocation-preview/Allocation.epub
~~~

A clean test merge of the proof checkpoint into main a35e52815c0ff87b17ea14b8d0e52363b078da47 had no conflicts. Both catalogue checks reproduced the same errors seen on the clean main checkout. The later preview changes leave the audited Lean sources unchanged. The [GitHub proof replay](https://github.com/AItoBit/math-books/actions/runs/53301989688) passed both modules, the axiom output steps and the exact arithmetic, and also reported the shared catalogue failures.

This table records author self-review. Final scoring and independent external review remain open.

**Resume.** Integrate the compiled numerical lessons and extracted listings into the existing companion, using one authoritative source per proof, and audit the result across formats. The next writing block is several-block allocation by remaining budget, including the recurrence's feasibility and optimality proof.

### Catalogue link check

The live N1 companion reader, PDF, EPUB, Lean download and Verso all returned HTTP 200. The remote PDF, EPUB and Lean download matched the checked-in files byte for byte. EPUBCheck 5.3.0 found zero errors or warnings in the existing companion EPUB. The separate Lean source link on N1's catalogue card returned HTTP 404. The card now points to the existing Studies module in the draft branch. A direct rendering check compared every study card before and after the edit and found precisely the intended N1 source URL change. The correction will reach Pages when the complete N1 edition is merged.

## Newton companion integration checkpoint

The four Newton lessons now assemble into the existing Calculus companion in both the
reader's Markdown and the project's Verso module. They derive the tangent update,
construct a nested interval without knowing the root, compare absolute and relative
accuracy, and prove a finite stopping guarantee. Eleven graded exercises include two
hints and full solutions. The generator inserts the complete checked declarations
beside their arguments and solution sections. The Newton Lean file moved byte for
byte to [the Studies module](../../../../../MathBooks/Studies/CalculusNewton.lean),
which the existing companion imports.

The four lessons map 47 mathematical obligations to 51 Newton declarations. The
existing focused replay is still applicable to the unchanged proof contents.
The Mathlib pin is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the Lean version is
4.36.0. The Newton source SHA-256 is
`4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3`.
The previous focused replay records axioms from the approved foundations. Neither
this inventory nor that replay establishes whole-volume coverage.

The base is main `673ef476171b5c0d5617d2a4b2c409c049e25aff`. The two catalogue errors,
including the ten stale folder indexes and five stale placement indexes, were
reproduced on a clean checkout of that base. The public PDF matched the baseline
and has 17 pages against the target of 550. The print and reader outputs generated
for this assembly require their final validation before replacing the branch's
edition assets. See the project and output checks below.

```sh
draft=library/04-undergraduate/analysis/N1/draft
python3 "$draft/checks/newton_editions.py" --check
lake env lean MathBooks/Studies/CalculusNewton.lean
lake build MathBooks.Studies.CalculusProofCompanion
bash "$draft/print/calculus-companion.sh" /tmp/n1-companion
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
```

Author checks covered the Newton proof order, the exact-root and zero-width cases,
the positive denominator in both stopping rules, the eleven exercise/solution
pairs, and the registry-to-source correspondence. The plate shows the relative
order of the endpoints, with coincidence allowed. Full rendered inspection,
publication and independent external review are separate open checks.

**Resume.** Collect the PDF, EPUB and project-generated Verso results and compare
their complete listings with the canonical file. Incorporate the six checked
quadrature lessons through the same edition after resolving format and link issues.
The next writing obligation is the remaining-budget recurrence for allocating
refinement among several blocks, with an attained optimum and boundary cases.

### Reader and print evidence

The expanded companion PDF rendered to 25 pages with Pandoc 3.1.11.1 and
Tectonic 0.17.0. EPUBCheck 5.3.0 reported zero errors and zero warnings. Every
one of the 51 complete Newton bodies matches the compiled source in the reader
and EPUB, and matches the PDF after normalizing line wraps and page numbers.
The rebuilt reader preserved all 54 pre-existing heading and navigation IDs,
and all of its fragment links resolve. The manuscript, SVG, rendering script
and parity checker suffice to reconstruct and compare these outputs.

```sh
draft=library/04-undergraduate/analysis/N1/draft
python3 "$draft/checks/companion_parity.py" /tmp/n1-companion
pdfinfo /tmp/n1-companion/Calculus.pdf
epubcheck /tmp/n1-companion/Calculus.epub
```

[Branch proof replay](https://github.com/AItoBit/math-books/actions/runs/53308208334)
passed both pinned proof files, their axiom queries, the focused companion module,
and the exact rational checks. The edition is still a study draft. The rendered
Verso parity check, full integrated build, complete book inventory, six quadrature
sections and deployment remain open.

## Signed quadrature integration checkpoint

The six previously checked quadrature lessons are part of the existing companion
in both reader Markdown and the project's Verso source. The sequence starts with
integral monotonicity and endpoint cancellation, adds a signed curvature enclosure,
then combines adjacent blocks and allocates an integer sample budget. Their one
authoritative proof file is now [CalculusQuadrature.lean](../../../../../MathBooks/Studies/CalculusQuadrature.lean).
The branch retains the established URLs and includes that module in its scheduled
Pages staging alongside the companion and Newton sources.

The seventh quadrature lesson develops the feasible-plan rules and proves an attained
optimum by induction over the suffix of blocks. It includes a three-block witness, a
diagram, and four graded exercises with two hints, complete solutions and reciprocal
links. The [registry](quadrature-budget.tsv) maps 11 obligations to 12 declarations.
It is a separate count from the declarations surfaced in the generated editions.
The insert generator maps 139 registered obligations to 137 declarations over eleven
lessons. The whole-volume denominator, including the eleven introductory sections'
unregistered arguments and exercises, is still open.

### Architecture and provisional print budget

| Unit in reading order | Learning objective | Prerequisite | Target pages |
| --- | --- | --- | ---: |
| Real numbers, functions and notation | Work with intervals, rates, bounds and estimates | School algebra | 30 |
| Limits and continuity | Quantify approximation and use continuity for existence | Real order and algebra | 72 |
| Differentiation and inverse functions | Derive the rules from local linearity and justify inverse differentiation | Limits and continuity | 79 |
| Mean values and applications | Prove monotonicity, uniqueness and global bounds from derivatives | Differentiation | 66 |
| Taylor expansion and numerical roots | Control remainders and certify iterations | Mean values and polynomial algebra | 88 |
| Integration and accumulation | Construct the signed integral and apply both calculus theorems | Limits, continuity and differentiation | 90 |
| Quadrature and computed certificates | Control discretization and choose samples with a budget | Oriented integration, mean values and curvature | 69 |
| Series and approximation | Establish convergence tests and justify their use in approximation | Limits and Taylor expansion | 38 |
| References, notation and indexes | Trace arguments, solutions and proof declarations | All units | 18 |
| Total | | | 550 |

Each unit's provisional budget includes its exercises and solutions. Reconcile this
plan with the existing introductory material and the linked Real Analysis edition
before writing a new unit. The new dependency chain is the local radius law and the
cost bound, followed by affordable first depths, the plan rules, finite minima,
optimality with a witness, and the tolerance criterion. The symbols (s,r,k,b,L,V)
are introduced in the chapter before they are used in the recurrence.

### Checks and restart

The comparison base is main `673ef476171b5c0d5617d2a4b2c409c049e25aff`; the
previous draft head was `058c596e2a79980fc2b7885b6566153397e8a2ff`. Page 9 of
the planning PDF identified Real Analysis as the linked reading. Its live reader
and the 17-page public companion PDF returned HTTP 200 on 2 January 2027.
The two catalogue commands reproduced the same failures on clean main and the
draft: ten stale folder indexes and five stale placement indexes among two
curriculum test errors. The affected generated directories belong to multiple
volumes. The [published base build](https://github.com/AItoBit/math-books/actions/runs/53304365464)
succeeded.

Run from the root with Lean 4.36.0 and Mathlib pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
sha256sum MathBooks/Studies/Calculus{Newton,Quadrature,ProofCompanion}.lean
lake env lean --version
lake build MathBooks.Studies.CalculusProofCompanion
node "$draft/checks/quadrature.mjs"
python3 "$draft/checks/newton_editions.py" --check
bash "$draft/print/calculus-companion.sh" /tmp/n1-companion
pdfinfo /tmp/n1-companion/Calculus.pdf
epubcheck /tmp/n1-companion/Calculus.epub
python3 "$draft/checks/companion_parity.py" /tmp/n1-companion
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
python3 "$draft/checks/companion_parity.py" /tmp/n1-companion --verso \
  .lake/build/literate-html/MathBooks/Studies/CalculusProofCompanion/index.html
~~~


The focused Lake build succeeded. It checked the imported proof modules and the
assembled Verso source. All 137 declaration-level queries in the [axiom log](checks/companion-axioms.txt)
returned `propext`, `Classical.choice`, and `Quot.sound` as applicable, or no
axioms. The exact-rational checker added 65 comparisons of suffix tabulation
with independent refinement-step searches and the three-block example.

The generated study draft has **71 rendered PDF pages** against the 550-page goal.
All 137 complete declared definitions and proofs in the inserts matched their
canonical source in HTML, EPUB and PDF. The reader retained all 126 IDs from
the previous draft. EPUBCheck 5.3.0 found zero errors and zero warnings. A sampled
visual review checked the formula layout and wrapped listings in four pages of the
new chapter and five pages of the preceding integration preview. Final whole-volume
rendering and project-generated Verso parity are separate checks.

| Checked input | SHA-256 |
| --- | --- |
| `CalculusNewton.lean` | `4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3` |
| `CalculusQuadrature.lean` | `1a4e38c1034741229508cb8928de4bf6f60961973b2c4d7f5c688ad7ce46e78c` |
| `CalculusProofCompanion.lean` | `5c97146d48d53a6e551d7f0eb72fc975ec7c817174ff267d4dc26f71dde3edd9` |

| Review | Author's evidence and outstanding checks |
| --- | --- |
| 1. Mathematics | Recomputed the three-block witness as (1/4+2+3=21/4). Checked the direction of the radius criterion and inequalities under enlarged budgets. |
| 2. Logical architecture | Reused the established cost and radius laws. Recursion decreases the suffix length, including at a zero-cost transition. |
| 3. Pedagogy | Starts with costly and cheap blocks, introduces a state diagram, then makes the attainment argument precede exercises about budget changes. |
| 4. Proof quality | The optimality proof constructs a witness before bounding an arbitrary plan. Checked the need to keep the budget arbitrary in the induction. |
| 5. Exercises | Checked one empty-list task, one boundary proof, and two applications. Each has two hints and a reciprocal solution reference. |
| 6. Solutions | Worked the cases through the plan rules, checked budget subtraction, and verified the two tolerance implications separately. |
| 7. Lean | The registry links each new obligation to a declaration. The focused replay and axiom log report the checked state. |
| 8. Boundary cases | Empty suffix and zero budget are exercises, and equal candidate scores are allowed. The arithmetic comparison includes zero radii. |
| 9. Editorial quality | Reviewed the recurrence, notation and wording for the distinction between certificate radius and actual error. |
| 10. Visual quality | Check the print, web and EPUB listings and the figure against the generated assets. Final Verso figure and cross-reference parity remains open. |
| 11. Bibliography | Reused the pinned Mathlib finite-minimum definitions and the Real Analysis quadrature reading; no historical claims were added. |
| 12. Publication | Full project validation, whole-volume coverage and public deployment remain release gates. |

These are author self-reviews. Final scoring and independent external review remain open.

**Resume.** Read the full-build results for the latest SHA before starting a new
build. Verify generated Verso listings, figures and navigation, then align the
introductory proof companion's eleven sections with the published Lean proofs,
starting at the square derivative's difference-quotient proof and its exercises.

## Derivative foundations checkpoint

Page 9 of the planning PDF points N1 to Real Analysis. The linked edition's
Chapter 9, Sections 41–45 (PDF pp. 137–152), covers secants, differentiability,
linearity, the product rule and powers. Its square-slope example treats rational
increments. The N1 companion previously explained the difference-quotient
argument over the reals while its checked proof invoked the power rule. Its
first three exercises also lacked individual Lean solutions.

The revised [square](chapters/square-derivative.md),
[quadratic](chapters/quadratic-derivative.md), and
[population](chapters/logistic-derivative.md) lessons close those gaps. They
derive the derivative from a punctured limit, exhibit the failed extension at
zero, recover a quadratic derivative by paired measurements, and prove the
attainment and equality cases for positive, negative, and zero rates. Seven
graded exercises include two hints and a worked solution each. The new
[registry](intro-derivatives.tsv) records 19 obligations as 19 declarations,
including prerequisite identifiers and proof methods. The notation Q denotes
the signed increment quotient, h its increment, p a quadratic polynomial, and
g the population growth expression. The dependency chain runs from the
punctured limit criterion and exact quotient to the square derivative and then
to linearity. The population maximum comes from completing the square and
feeds the minimum exercise through negation.

The existing 550-page unit budget above still applies. These lessons belong
to Differentiation and inverse functions and Mean values and applications.
The manuscript has 77 rendered pages, up from 71. Its 14 registered lessons
contain 158 obligations mapped to 156 audited declarations. The remaining
eight short introductory lessons and subsequent units lack a complete
inventory. Whole-volume coverage is undetermined. The companion in the
public reader has 17 pages.

### Reproduce this checkpoint

The comparison uses draft parent `937a1355905a` and main `1a84156db3c1`.
Main was integrated without rewriting its files, and the changes in this
checkpoint are confined to N1. Lean is 4.36.0 and Mathlib is pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
sha256sum MathBooks/Studies/Calculus{Newton,Quadrature,ProofCompanion}.lean
lake env lean --version
lake build MathBooks.Studies.CalculusProofCompanion
python3 "$draft/checks/newton_editions.py" --check
node "$draft/checks/quadrature.mjs"
bash "$draft/print/calculus-companion.sh" /tmp/n1-derivatives
pdfinfo /tmp/n1-derivatives/Calculus.pdf
epubcheck /tmp/n1-derivatives/Calculus.epub
python3 "$draft/checks/companion_parity.py" /tmp/n1-derivatives
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
python3 "$draft/checks/companion_parity.py" /tmp/n1-derivatives --verso \
    .lake/build/literate-html/MathBooks/Studies/CalculusProofCompanion/index.html
~~~

The focused Lake build and the exact rational quadrature replay passed. The
[axiom log](checks/companion-axioms.txt) covers all 156 registered declarations
and records only the approved foundations. In order, the SHA-256 values of
the three Lean inputs are
`4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3`,
`1a4e38c1034741229508cb8928de4bf6f60961973b2c4d7f5c688ad7ce46e78c`, and
`5efb721467e578f2d22532279476ad5df4bf39218d41408afb4b1e5e0e2860fa`.
All 156 complete listings match the rendered PDF, EPUB and reader.
EPUBCheck 5.3.0 reported zero errors and warnings. The PDF uses the existing
LaTeX source pipeline. The selected pages show the secant diagram, the proof
across a page break, and exercise and solution layouts. Tectonic reported a
package UTF-8 warning and an underfull box in the existing Newton material.
The two catalogue commands still report the same stale indexes on clean
main and the draft (10 folder indexes and two curriculum test errors,
including five stale placement indexes). The
[parent replay](https://github.com/AItoBit/math-books/actions/runs/53315776574)
finished with these catalogue failures and passed its full build step.
Beginning deployment checks on 2 January 2027 returned HTTP 200 for the
existing Real Analysis reader and Calculus HTML, PDF, EPUB, Verso and
staged Lean endpoints. They serve the deployed edition.

### Author review

| Pass | Evidence or open issue |
| --- | --- |
| 1. Mathematics | Checked puncturing at zero, quotient equality, the signs of both sampled errors, and extremum equality cases. |
| 2. Logical architecture | Introduced the increment quotient before the criterion, then proved the square derivative before using it for general quadratics. |
| 3. Pedagogy | Followed a secant sketch with exact algebra and an explicit limit argument. Paired opposite increments in the second lesson. |
| 4. Proof quality | Matched cancellation after multiplication in Lean; the limit proof restricts the continuous affine limit before replacing the function. |
| 5. Exercises | Checked seven distinct tasks, each with a difficulty rating, two hints and a solution link in the reader source. |
| 6. Solutions | Re-derived the three pointwise values, symmetric cancellation, strict sign reasoning and the negated maximum argument. |
| 7. Lean | Focused build passed, with all 19 new or revised declarations present in the axiom log. |
| 8. Boundary cases | Checked zero increment, zero quadratic coefficient, negative rate and constant zero rate. |
| 9. Editorial quality | Reviewed the distinctions between derivative and secant, and between a stationary point and an extremum. |
| 10. Visual quality | Checked the secant figure, math, and wrapped proof on printed pp. 5–6 and verified the listings in PDF, EPUB and HTML. Verso figure and link parity remain open. |
| 11. Bibliography | Rechecked the existing attribution and the section map of the linked Real Analysis reader. Mathlib's exact slope criterion is cited in the exposition. |
| 12. Publication | Full build and Verso HTML verification for this checkpoint, site and download audit, and independent external review remain open. |

Author self-evaluation covers the three new lessons only. Final volume scoring
depends on the remainder of the inventory, rendered Verso parity and external
review. Resume with the full build and the generated Verso output for this
checkpoint, then continue the introductory inventory at *Squared oscillations*.
Formalize its period claim and the derivative at zero before expanding
*Exponential and linear growth* and *Exact remainder*.

## Elementary functions and error checkpoint

This increment continues [PR #315](https://github.com/AItoBit/math-books/pull/315)
from `97d6e23a7dce`, with main at `1a84156db3c1`. Page 9 of the planning
PDF points N1 to Real Analysis. Its Chapter 10, Sections 48–49, introduces
exponential and trigonometric differentiation, and Chapter 12, Section 59,
introduces Taylor remainders. Those readings supply the prerequisites. In
the existing N1 companion the claim that squared sine has period π and the
derivative at zero lacked checked proofs. The exponential and remainder
lessons had unregistered calculations and solutions. The N1 volume row
sets 550 pages and the semester index places it in Year 1, Semester 1.
The planning PDF lists 17 excluded editions. The catalogue's N3 Real
Analysis and N2 Calculus II rows explain the separate reading and module
names. Their editions stay outside this checkpoint.

| Lesson | Gap closed | Dependencies |
| --- | --- | --- |
| [Squared oscillations](chapters/squared-oscillations.md) | Half-turn invariance, derivative, peak gap, attained maximum, zero slope and two phase-shift exercises | Power rule, sine derivative, trigonometric addition |
| [Exponential and linear growth](chapters/exponential-linear-growth.md) | Exponential plus signed trend, unique cancelling coefficient, slope signs, logarithmic calibration | Sum, difference and constant-multiple rules, monotonicity of the exponential |
| [Exact remainder](chapters/exact-remainder.md) | Signed tangent error, normalized error, sharp uniform bound, two rational evaluations and an editable diagram | Square derivative, expansion, absolute-value order |

The draft renders to **83 pages of the 550-page volume target**. The six
added pages (12–17, with the last solution carrying onto page 18) belong
to Differentiation and inverse functions and Mean values and applications
in the existing page budget. The sequence moves from applying derivative
rules, to designing a zero slope, to certifying the error in using a slope.
Eight graded exercises have two hints and a complete solution each.

The [introductory registry](intro-derivatives.tsv) adds **19 obligations
mapped to 19 compiled declarations**, including the examples and exercises.
The registered portion of the draft contains **177 obligations, all mapped
to 175 compiled declarations**. This denominator covers the registered
portion. The rest of the companion and the full syllabus still require
inventory and review. The [axiom results](checks/companion-axioms.txt) cover
all 175 registered declarations and contain only approved foundations.
The focused Verso, HTML reader, PDF and EPUB contain all the complete
listings. Verso also resolves 110 companion links and includes nine SVGs
that match the editable sources byte-for-byte. The existing public PDF is
17 pages. The [main deployment](https://github.com/AItoBit/math-books/actions/runs/53320419917)
passed for the recorded main SHA.

### Reproduce this checkpoint

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
edition=curriculum/04-undergraduate/N1-calculus-companion
lake env lean --version
python3 "$draft/checks/newton_editions.py" --check
lake build MathBooks.Studies.CalculusProofCompanion:literate verso/verso-literate-html
node "$draft/checks/quadrature.mjs"
preview=$(mktemp -d)
sed '/^landing_page = /d' literate.toml > "$preview/config.toml"
printf '%s\t%s\t%s\n' MathBooks.Studies.CalculusProofCompanion \
  "$PWD/.lake/build/literate/MathBooks/Studies/CalculusProofCompanion.json" "$PWD" > "$preview/modules"
.lake/packages/verso/.lake/build/bin/verso-literate-html \
  "$preview/html" "$preview/modules" "$preview/config.toml"
bash "$draft/print/calculus-companion.sh" "$preview/edition"
pdfinfo "$preview/edition/Calculus.pdf"
epubcheck "$preview/edition/Calculus.epub"
python3 "$draft/checks/companion_parity.py" "$preview/edition" \
  --verso "$preview/html/MathBooks/Studies/CalculusProofCompanion/index.html"
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
~~~

Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` were
used for the focused build. EPUBCheck 5.3.0 reported zero errors or
warnings. PDF pages 13 and 17 were visually reviewed and pages 13–18
contain internal link annotations. Tectonic still reports a package
encoding warning and an underfull box in the existing Newton material.
Clean main and the draft both produced the same 10 stale folder indexes
and two curriculum test errors. The previous
[clean workflow replay](https://github.com/AItoBit/math-books/actions/runs/53322954246)
passed its repository-wide proof and site build with those separate
catalogue failures. The new checkpoint requires its own integrated replay.

### Author review

| Pass | Evidence or open issue |
| --- | --- |
| 1. Mathematical correctness | Checked the period equality, sign in the phase shift, strict slope inequalities, and remainder orientation for both signs of the increment. |
| 2. Logical architecture | Ordered the elementary-function rules before calibration and the error identity before the bound. |
| 3. Pedagogy | Used sensor phase, local calibration and approximation tolerance as the three motivating questions. |
| 4. Proof quality | Checked both directions of rate cancellation and the positive-input use of the logarithm. |
| 5. Exercises | Checked eight graded exercise statements, two hints each, and reciprocal references. |
| 6. Solutions | Recomputed the positive and negative step values and derived complementary slopes directly from the two products. |
| 7. Lean 4 | Replayed the focused build and checked 175 axiom queries. Compared each new statement and its proof method with the registry. |
| 8. Boundary cases | Checked zero increment separately, the zero trend, and the zero-radius witness for sharpness. |
| 9. Editorial quality | Reviewed the difference between specifying a period and establishing the least positive period. Checked that rates and values remain distinct. |
| 10. Visual quality | Checked the printed gap diagram, proof fonts and markers. EPUBCheck passed and the Verso assets match their sources. Full-book visual review remains open. |
| 11. Bibliography | Rechecked the [Real Analysis section map](https://aitobit.github.io/math-books/read/real-analysis/) for elementary functions and Taylor approximation. The pinned Mathlib sine, exponential and power rules are cited by declaration in the registry or listings. |
| 12. Publication | Full integrated replay, volume coverage, edition-wide link checks and release remain open. No external review has occurred. |

Author self-evaluation of this block records complete evidence for 9 of
the 12 review passes. Passes 10–12 retain whole-edition work. A final
100-point volume score requires the missing evidence and review.

**Resume.** Collect the latest GitHub replay before repeating the
integrated build. Continue at *Secants and local bounds* and *Controlling a
change*. Inventory the nonzero secant quotient, interval Lipschitz bound and
the two worked exercises, then audit the three oriented integration lessons.

Focused inputs and render artifacts (SHA-256):

~~~
4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3  MathBooks/Studies/CalculusNewton.lean
1a4e38c1034741229508cb8928de4bf6f60961973b2c4d7f5c688ad7ce46e78c  MathBooks/Studies/CalculusQuadrature.lean
e262696a945350d1078000dd3b055d4efc817e25bcda7d7791dc6bed339b24bf  MathBooks/Studies/CalculusProofCompanion.lean
02f7252411548c79e2dccef47da8c8b744c32d09f82b84c0a23742e9bd658fb2  curriculum/04-undergraduate/N1-calculus-companion/Calculus.pdf
833e68c11fbcbc4115a932726f622d84cbd037dca29cd50fe2964dbc1f3e8445  curriculum/04-undergraduate/N1-calculus-companion/Calculus.epub
a4d8669ea0e5280f67ade14946cc55543bb2e12e80dea4024b05f913f7f156b1  curriculum/04-undergraduate/N1-calculus-companion/index.html
~~~

## Secants and change bounds checkpoint

This continuation starts at `ffc3e70408b2`, with main at `1a84156db3c1`.
The [previous clean replay](https://github.com/AItoBit/math-books/actions/runs/53330244577)
passed the pinned Calculus and integrated site builds. Its folder and
curriculum checks failed, including the comparison on clean main. The
[main build and Pages deployment](https://github.com/AItoBit/math-books/actions/runs/53320419917)
passed. The public companion PDF still has 17 pages.

Page 9 of the planning PDF points N1 to
[Real Analysis, Chapter 11](https://aitobit.github.io/math-books/read/real-analysis/11/).
The existing chapter covers Rolle and mean values. This checkpoint expands
the two underdeveloped lessons in the Calculus companion, using the
explicit secant, midpoint and sharpness arguments to connect the
existing derivative computations to quantitative interval bounds. The
17 excluded editions and parallel book PRs are outside the patch.

| Lesson | Gap closed | Dependencies |
| --- | --- | --- |
| [Secants and local bounds](chapters/secants-local-bounds.md) | Two-point definition, equivalence with the increment quotient, cancellation at distinct endpoints, reversal, midpoint theorem for the square, cubic counterexample, two graded exercises | Square derivative, real algebra, product rule |
| [Controlling a change](chapters/controlling-change.md) | Sharp constant on a bounded interval, failure of a global constant, proof of the mean value theorem by subtracting the chord, derivative-to-change bound, three graded exercises | Secant identities, triangle inequality, Rolle, endpoint order |

The generated study draft has **91 rendered pages of the 550-page volume
target**, up from 83. The two expanded lessons occupy pages 19–27,
sharing the page where the first integration lesson begins. The existing
page budget assigns them to differentiation and mean values. Each
exercise has two hints, a complete solution and bidirectional references.
The [new registry](local-bounds.tsv) maps **18 mathematical obligations to
18 Lean declarations**, including five exercise solutions and two
counterexamples. Across 19 registered lessons, **195 of 195 inventoried
obligations map to 193 compiled declarations**. This measures the registered
part of the existing study companion. The three oriented integration
lessons and the outstanding full-volume syllabus still require inventory.

### Reproduce this checkpoint

Use the repository's pinned Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The focused Lake build
completed successfully using cached dependencies at the pinned revision.
The [axiom audit](checks/companion-axioms.txt) records only `propext`,
`Classical.choice`, and `Quot.sound` where used. The module-system
compatibility notices are still emitted by Lake.

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
lake env lean --version
python3 "$draft/checks/newton_editions.py" --check
lake build MathBooks.Studies.CalculusProofCompanion:literate verso/verso-literate-html
node "$draft/checks/quadrature.mjs"
preview=$(mktemp -d)
sed '/^landing_page = /d' literate.toml > "$preview/config.toml"
printf '%s\t%s\t%s\n' MathBooks.Studies.CalculusProofCompanion \
  "$PWD/.lake/build/literate/MathBooks/Studies/CalculusProofCompanion.json" "$PWD" > "$preview/modules"
.lake/packages/verso/.lake/build/bin/verso-literate-html \
  "$preview/html" "$preview/modules" "$preview/config.toml"
bash "$draft/print/calculus-companion.sh" "$preview/edition"
pdfinfo "$preview/edition/Calculus.pdf"
epubcheck "$preview/edition/Calculus.epub"
python3 "$draft/checks/companion_parity.py" "$preview/edition" \
  --verso "$preview/html/MathBooks/Studies/CalculusProofCompanion/index.html"
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
~~~

The three Lean source hashes at this checkpoint are:

~~~text
46a9cbe664ace28991fb28cf4f2ff6c720e14c140c2188369ad2504158125ba1  CalculusProofCompanion.lean
4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3  CalculusNewton.lean
1a4e38c1034741229508cb8928de4bf6f60961973b2c4d7f5c688ad7ce46e78c  CalculusQuadrature.lean
~~~

The four readers match all 193 complete listings. Focused Verso also
resolves 122 companion links and stages ten figures matching their editable
sources. The HTML preserves all 377 anchors from the preceding draft.
EPUBCheck 5.3.0 found zero errors or warnings. The isolated catalogue
staging resolves five Calculus card targets and verifies three
byte-identical Lean downloads. Tectonic still emits the encoding warning
in `lineno.sty` and an underfull box in unchanged Newton prose.

Both the draft and a clean checkout of main report ten stale folder
indexes and the same two curriculum test errors out of fifteen. The local
checks leave the shared indexes as found. Whole-site validation for the
new head uses the existing draft replay. Inspect its terminal result
before repeating the integrated build.

### Author review

| Pass | Check and evidence |
| --- | --- |
| 1. Mathematical correctness | Rechecked the equality of signed quotients, the sharpness witness, and conversion of the mean-value equality into a bound. |
| 2. Logical architecture | Placed the square factorization before cancellation, the cubic derivative before its counterexample, and the chord subtraction before the general bound. |
| 3. Pedagogy | The two-sample calculation motivates the midpoint test. The sharpness witness motivates the use of an interval, and the cubic supplies a prescribed-point counterexample. |
| 4. Proof quality | Verified division only for distinct points and mirrored the proof of the mean value theorem in Lean by constructing the same auxiliary function. |
| 5. Exercises | Checked all five statements, difficulty tags, two hints per problem, and solution links. |
| 6. Solutions | Recomputed the rise and run, the symmetric slope, the radius-three bound, and the cubic and zero-rate bounds. |
| 7. Lean 4 | Replayed and audited 193 declarations. The displayed statements and proof strategies were compared against the 18 new registry entries. |
| 8. Boundary cases | Checked equal endpoints, radius zero, proposed negative coefficients, and derivative assumptions only on the open interval. |
| 9. Editorial quality | Reviewed the sign conventions, named prerequisites and distinction between an attained derivative value and a prescribed midpoint. |
| 10. Visual quality | Inspected PDF pages 20, 21, 24 and 25, including the midpoint figure and wrapped proof listings. Full-volume visual review remains open. |
| 11. Bibliography | Rechecked the existing Real Analysis section map. The annotated formal reference is Mathlib's `Analysis/Calculus/LocalExtr/Rolle.lean` at the pinned revision, which supplies the precise equal-endpoint Rolle statement used here. The chapter's proofs, figure and exercises were written for this companion. |
| 12. Publication | Focused format and link audits passed. Whole-volume review, integrated CI on this head, and final deployment remain pending. |

This is an author self-review of two lessons. External review and a
100-point assessment of the whole volume remain open.

**Resume.** Collect the branch replay, then audit *Integrating a sum*,
*Constant accumulation*, and *Reversing endpoints*. Record the
interval-integrability hypotheses and orientation convention before adding
the omitted exercise proofs, boundary cases and listings. Retain the
existing reader path and chapter anchors.

## Oriented integration checkpoint

This increment resumes [draft PR #315](https://github.com/AItoBit/math-books/pull/315)
at `e127acbd59d5`. The current main comparison is `67e79c99988f`.
Main advanced through the N37 merge. Its changed paths do not overlap this
companion, and a Git three-way merge simulation reported no conflict.
The undergraduate volume catalogue contains all 37 assigned titles and all
17 excluded codes. Its N1 row specifies Year 1 and 550 pages, and the semester
index places the volume in Semester 1. This increment edits N1 only.

Page 9 of the planning PDF points to
[Real Analysis, Chapter 13, From samples to integrals](https://aitobit.github.io/math-books/read/real-analysis/13/).
The existing N1 companion had three one-page-or-shorter lessons with thin
arguments, three declarations without local complete listings, and three
one-line exercise answers. The Real Analysis material provides the reading
route into integration. The N1 gap here is the explicit connection between
the signed definition and proofs about addition, calibration and endpoint
partition. These lessons use ordinary integration on sets as declared
background. They belong to the existing 100-page budget for integral calculus.

| Lesson | Objective and dependencies |
| --- | --- |
| [Integrating a sum](chapters/integrating-a-sum.md) | Distinguish interval integrability from orientation, reduce an increasing interval to a single slice, and prove addition and subtraction from ordinary integral rules. |
| [Constant accumulation](chapters/constant-accumulation.md) | Compute the contribution of a constant using interval length, recover a rate from nonzero signed width, and diagnose loss of identifiability at width zero. |
| [Reversing endpoints](chapters/reversing-endpoints.md) | Prove reversal and cancellation, give a positive-rate counterexample, and prove the ordered partition and overshoot laws from disjoint half-open slices. |

The [obligation inventory](oriented-integration.tsv) records **21
obligations**, including seven graded exercises with two hints, complete
solutions, and links in both directions. Three rows strengthen and connect
existing declarations. The accumulated register has **216 obligations
mapped to 214 distinct declaration bodies** in 22 lessons. This count
covers the registered manuscript and does not measure unwritten syllabus.

The locally rendered candidate is **98 of 550 PDF pages**, up from 91.
The new lessons occupy pages 27–35, sharing page 35 with the scope statement.
HTML, PDF and EPUB each contain all 214 extracted bodies. The updated
reader preserves all 417 prior HTML anchors and contains 471 in total.
EPUBCheck 5.3.0 reported zero errors and warnings. Representative PDF pages
were visually inspected for mathematical typography, wrapped code and the
detour diagram. A first Pandoc process was killed; the same pinned print
workflow completed with `GHCRTS=-M450m`. The print script generates
reproducible LaTeX and vector diagrams.

### Reproduce and track remaining review

Use the commands in the preceding checkpoint and run the existing
`checks/newton_editions.py --check` before rendering. Keep the integrated
replay separate from the focused Lean and render steps.
The [previous GitHub replay](https://github.com/AItoBit/math-books/actions/runs/53336946054)
passed the focused proof and full site build steps and failed the two
catalogue checks. In this execution both the new candidate and a clean
checkout of main reproduced ten stale folder indexes and two curriculum
test errors out of fifteen. The exact numerical reference checks passed.
The public N1 reader, PDF, EPUB and Verso routes responded successfully;
the deployed PDF still has 17 pages. The new draft requires its own CI
result. No release or merge has been requested for this incomplete edition.

The mathematical checks use the repository's Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Mathlib's
[pinned interval integral source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean)
gives the exact signed definition and assumptions of `IntervalIntegrable`.
Its [set integral definitions and union laws](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean)
specify the ordinary integration laws used in the proofs. The applied
examples, exercises and diagram are original to this continuation.
Whole-volume bibliography and proof-coverage review remain open.

### Author review

| Pass | Evidence or open requirement |
| --- | --- |
| 1. Mathematical correctness | Rechecked the slice support, algebra of signs, nonzero signed width and recovery of the direct reading. |
| 2. Logical architecture | Put integrability and orientation before addition, constant calibration before its exercises, and ordered splitting before backtracking. |
| 3. Pedagogy | The two-meter example motivates addition, the bias task distinguishes rate from accumulated offset, and the diagram shows which segment cancels. |
| 4. Proof quality | Decomposed addition into ordinary slice integrals and gave the disjointness and union arguments explicitly. |
| 5. Exercises | Checked seven prompts, individual difficulty tags, two progressively revealing hints and bidirectional anchors. |
| 6. Solutions | Recomputed the reversed value, the zero-width degeneracy and the detour reading; traced each calculation back to its hypotheses. |
| 7. Lean 4 | See the current replay evidence below. The inventory records statements and proof strategies separately from declaration counts. |
| 8. Boundary cases | Checked equal endpoints, empty slices, reversal of a positive constant, and a partition point at either endpoint. |
| 9. Editorial quality | Reviewed the sign and endpoint vocabulary, mathematical definitions and chapter links. |
| 10. Visual quality | Checked pages 27, 29, 31, 33 and 35 for formula rendering, listings, white space and the grayscale figure. Whole-volume review is pending. |
| 11. Bibliography | Compared the relevant Real Analysis reading and the exact definitions and theorem hypotheses in pinned Mathlib. |
| 12. Publication | The local PDF, EPUB and HTML agree with the source listings. The new integrated CI result, full release audit and deployment remain open. |

This table records author self-review of the increment. Independent review
and a whole-volume assessment against the 100-point standard remain open.

**Resume.** Collect the latest GitHub replay before starting another
integrated build. Then teach the fundamental theorem of calculus from the
accumulation function: first derive the difference-of-integrals formula,
then prove the continuity-to-derivative step with a local bound and
complete its one-sided endpoint cases and exercises. Compare with
Real Analysis before extending the chapter. Keep N1 on this branch and PR.

### Verification handoff

The isolated site check resolved the HTML, PDF and EPUB paths and staged
three byte-identical Lean downloads at their existing paths. The Calculus
card points to the companion module and its Verso route. Full cross-format
parity includes a new Verso replay, which is pending for this checkpoint.

The first focused Lake session exited 124 while inspecting the reused
dependency worktrees. Their Git heads match the lockfile. A direct compiler
retry uses the pinned toolchain and the previous verified Newton and
quadrature dependencies, whose source hashes did not change.
The draft-only workflow runs the clean replay and integrated build.
The declared source SHA-256 values for this checkpoint are:

~~~text
a8132d47966c59c6850c3673b0bb0abc3563ddf1db910a279cb602095c3b60fc  CalculusProofCompanion.lean
4bf449299c3ba2957bdfa59e41b52f3d6615fe780e4e6ccffe8b69630d6f7cf3  CalculusNewton.lean
1a4e38c1034741229508cb8928de4bf6f60961973b2c4d7f5c688ad7ce46e78c  CalculusQuadrature.lean
~~~

## Differentiating accumulation checkpoint

N1 resumes in [draft PR #315](https://github.com/AItoBit/math-books/pull/315). Page 9 of the planning PDF points to [Real Analysis](https://aitobit.github.io/math-books/read/real-analysis/14/). Its Chapter 14 covers differentiating accumulated area and the two directions of calculus. The N1 companion previously stopped at signed partition and backtracking. The new lesson develops the secant error estimate, derives the derivative directly from the continuity radius, and treats both endpoints and the degenerate observation interval. It uses the existing 100-page integration allocation.

The [previous replay](https://github.com/AItoBit/math-books/actions/runs/53344798267) reported a type mismatch in the subtraction proof. The revised argument normalizes pointwise negation at the sum step, then explicitly rewrites the integral of the negated function. The mathematical statement and the argument from interval addition are preserved.

[The lesson](chapters/differentiating-accumulation.md) adds an original diagram, three graded exercises with two hints each, and complete linked solutions. Its [inventory](accumulation.tsv) has 12 new obligations mapped to 12 declaration bodies. In the 23 registered lessons, 228 obligations map to 226 distinct declaration bodies. The [pinned focused replay](https://github.com/AItoBit/math-books/actions/runs/53351401956/job/165226539768) passed for commit 615b5230d168dd15ba7812b448f7353fd7133871, including the Newton, quadrature and assembled companion modules. The Lean source hashes are unchanged by this print and verification update. The full build, individual axiom-log review and four-format parity are tracked separately.

The draft renders to **107 of 550 PDF pages**. The print script reserves space for the beginning of each Lean listing and widens the table-of-contents page-number column after the draft reached three-digit pagination. The reader preserves all 471 previous anchors. The HTML, EPUB and PDF contain all 226 complete source listings. EPUBCheck 5.3.0 reported zero errors and warnings. The public companion still has 17 pages. Both the draft and clean main at `67e79c99988f` reproduce ten stale folder indexes and two curriculum test errors out of 15 tests. The catalogue contains the 37 assigned titles and all 17 excluded editions. The three-way integration check with main had no conflicts.

### Reproduction and author review

Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
draft=library/04-undergraduate/analysis/N1/draft
python3 "$draft/checks/newton_editions.py" --check
lake build MathBooks.Studies.CalculusProofCompanion:literate verso/verso-literate-html
GHCRTS=-M450m bash "$draft/print/calculus-companion.sh" /tmp/n1-edition
python3 "$draft/checks/companion_parity.py" /tmp/n1-edition
epubcheck /tmp/n1-edition/Calculus.epub
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
~~~

Use the one-module Verso command from the derivative foundations checkpoint to audit generated listings, lesson links and the figure against the same source. The draft branch workflow runs the pinned focused proof and full repository build, then uses the generated Verso module for the same parity check. It queues behind the previous replay.

| Author review pass | Evidence or open requirement |
| --- | --- |
| Mathematical correctness | Checked the increment identity, common denominator, sign of signed width, and cancellation for both endpoint orders. |
| Logical architecture | Integrability and local change precede the secant estimate and the epsilon proof. |
| Pedagogy | A rate meter and a counter distinguish the instantaneous rate from the accumulated quantity. |
| Proof quality | The epsilon proof shows why each point of the segment lies inside the continuity radius. |
| Exercises | Reanchoring, a constant rate and a polynomial at an interior point use different parts of the development. |
| Solutions | Rechecked the equality after reanchoring, the nonzero factor in the constant case, and the polynomial value at one. |
| Lean 4 | Extracted declarations and axiom queries. The focused build passed for the unchanged Lean source. Review the terminal axiom log for foundation dependencies. |
| Counterexamples and boundary cases | Checked both endpoint directions and inventoried the empty punctured domain when the endpoints coincide. |
| Editorial quality | Reviewed the difference between signed width and absolute width and linked the chapter prerequisites. |
| Visual quality | Checked listing extraction across three formats. Whole-volume visual review remains open. |
| Bibliography | [Real Analysis, Chapter 14](https://aitobit.github.io/math-books/read/real-analysis/14/) provides the coverage comparison. The [pinned Mathlib integral source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean) gives the integrability, segment-additivity and norm-bound hypotheses. The exposition and exercises are original. |
| Publication | Draft artifact parity is checked. Full Verso, CI, independent review and Pages deployment remain pending. |

The companion Lean source SHA-256 is 767034f1eeaacf651bb9fbb62ea17df97c7b6da583bacc5fe1bff17de03d3e01. The table records author self-review. The whole-volume rubric and external review are pending.

**Resume.** Collect the exact-head replay and resolve any Lean or Verso failures. Then develop evaluation by antiderivatives from the accumulated-rate derivative and the zero-derivative comparison. Include a worked definite integral in both endpoint orders.
