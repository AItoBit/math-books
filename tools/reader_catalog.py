"""Join the README reading order to the Lean sources and print editions."""

import json
from pathlib import Path
import re


# The cover title and introduction are editorial. All navigational metadata
# comes from the same material as the printed books and the Verso edition.
_COVERS = {
    "Discrete": (
        "Discrete Mathematics",
        "Can five possible answers always be distinguished by two yes-or-no questions? "
        "Explore logic, algorithms, counting, graphs and machines in 94 lessons. "
        "All 188 exercises have hints, worked solutions and Lean proofs.",
    ),
    "LinearAlgebra": (
        "Linear Algebra",
        "How many unknowns can five equations determine? Start with row operations, "
        "then use kernels and rank to explain the answer. Follow seven reading routes "
        "through 120 chapters, 72 workshops, 80 practice labs and 629 exercises with hints, solutions "
        "and Lean 4 proofs.",
    ),
    "RealAnalysis": (
        "Real Analysis",
        "What turns a sequence of increasingly accurate guesses into a real limit? "
        "Selected proofs in this companion trace the role of completeness in convergence, "
        "continuity and the passage from finite sums to integrals.",
    ),
    "Statistics": (
        "Statistics",
        "A study starts with a choice about what to measure and whom to observe. "
        "Follow 259 numbered results, including 142 solved exercises, from sampling variation "
        "to regression, resampling methods and the monitoring of a process.",
    ),
    "StatisticsPractice": (
        "Statistics Practice",
        "Two series can have the same histogram and change at very different rates. "
        "This companion practice booklet pairs problems from all seventeen chapters "
        "with worked arguments about evidence, dependence and the limits of statistical summaries.",
    ),
    "Calculus": (
        "Calculus II",
        "Projection and linear maps provide the language for differentiation in several "
        "variables. Work through 194 results, including 73 solved exercises on "
        "constrained extrema, line integrals and flux across oriented surfaces.",
    ),
    "CalculusPractice": (
        "Calculus II Practice",
        "Try all 73 problems before opening the corresponding worked solutions. This "
        "practice booklet identifies the calculus step to supply on paper and checks the "
        "remaining algebra with exact arithmetic in Lean.",
    ),
    "Geometry": (
        "Geometry",
        "Why do two compass circles meet in exactly two points on a nonzero base? "
        "Use coordinates, incidence and signed area to study constructions, disk geometry "
        "and regular solids across 47 sections with 51 solved exercises.",
    ),
    "Operators": (
        "Linear Operators",
        "A well-chosen basis can expose the underlying structure of a linear transformation. "
        "Follow 72 lessons from coordinates to tensors. Try 153 problems, including nine "
        "workshops, with individual hints, written solutions and all 369 Lean proofs.",
    ),
    "Physics": (
        "Physics",
        "Can two light gates replace a broken clock? Explore what a measurement can establish "
        "in 48 chapters on motion, heat, fields, light and matter. Try 96 exercises and eight "
        "workshops with hints, worked solutions and executable Lean proofs.",
    ),
    "Manifolds": (
        "Analysis on Manifolds",
        "A change of coordinates can straighten a level set or reverse an orientation. "
        "Track the effect on tangent vectors, covectors and integrals, then see interior "
        "edges cancel in a proof of Stokes’ theorem on a fan of triangles.",
    ),
    "AbstractAlgebra": (
        "Abstract Algebra",
        "Which features of a group survive a homomorphism? Kernels, cosets and quotients "
        "give a first answer, while calculations with ideals, field extensions and "
        "characters show how algebra records different kinds of symmetry.",
    ),
    "FiniteProbability": (
        "Finite Probability",
        "Eight of ten defective parts trigger an alarm. How often does an alarm mean a defect? "
        "Work through conditional probability, squared error, binomial trials, the weak law "
        "and the long-run behavior of a two-state chain. Each lesson download includes the earlier proofs.",
    ),
    "ComplexPlane": (
        "The Complex Plane",
        "Why does a trip around a circle detect a pole? Begin with rotations and "
        "rational pairs. Work through logarithms, the Cayley map and geometric series "
        "to recover a holomorphic function from its boundary values.",
    ),
    "NumericalLinearAlgebra": (
        "Numerical Linear Algebra",
        "A computed solution can have a tiny residual and still be far from the answer. "
        "Reflections, singular directions and concrete iterations explain where errors "
        "enter a calculation and how a matrix can amplify them.",
    ),
    "LinearOptimization": (
        "Linear Optimization",
        "A feasible production plan comes with a second question about its optimality. "
        "Combine inequalities to price scarce resources, follow simplex pivots and "
        "construct certificates that rule out a better plan.",
    ),
    "Probability": (
        "Probability and Measure",
        "Can two instruments agree almost surely at each observation time and still "
        "produce different records? Countable unions, measurable functions and limits "
        "of integrals reveal how the choice of observation times affects the answer.",
    ),
    "Topology": (
        "General Topology",
        "Starting with open sets and closure, investigate which features of a space "
        "survive continuous maps and arbitrary products. Separation, compactness and countability "
        "help explain when a topology admits a metric.",
    ),
    "Loops": (
        "Loops and Coverings",
        "Count the turns of a loop, lift a path to another space and build a surface "
        "by identifying edges of a square. These constructions relate the geometry "
        "of covering spaces to subgroups of the fundamental group.",
    ),
    "Equations": (
        "Differential Equations",
        "A slope field prescribes local motion, while observations at the boundary can "
        "restrict an entire solution. Compare oscillators, population models and heat "
        "flow using integrating factors, eigenvectors and energy estimates.",
    ),
    "Curves": (
        "Curves and Surfaces",
        "A curve bends in space, and a surface normal turns as the point of observation "
        "moves. Calculations on rolling rims, spherical grids and quadrics connect these "
        "changes to measurements made within the surface.",
    ),
    "Fourier": (
        "Fourier Analysis",
        "Which overtones disappear when a string is plucked a third of the way along? "
        "Compare sharp cutoffs with Cesàro means, identify tones that give identical "
        "samples and prove when a noisy filtered signal can be recovered reliably.",
    ),
    "Numerical": (
        "Numerical Analysis",
        "When can an iteration stop with a guaranteed accuracy? Error estimates for "
        "roots, interpolation and quadrature lead to comparisons of algorithms, "
        "including a global convergence proof for a method of computing square roots.",
    ),
    "Operations": (
        "Operations Research",
        "A planner must defend a decision even when measurements change. Work out "
        "resource prices for production, route shipments through a network and compare "
        "sequential decisions in games, inventory models and a single-server queue.",
    ),
    "Inference": (
        "Statistical Inference",
        "Which records should trigger an alarm? Work out exactly how much power a test can buy. "
        "Follow a pair of observations through sufficiency, estimation, testing, "
        "confidence coverage, consistency and the geometry of least squares.",
    ),
    "AlgebraicTopology": (
        "Algebraic Topology",
        "Continuous deformation preserves information that can be recorded in a group. "
        "Follow paths and winding numbers into chains, cycles and boundaries, then "
        "study how maps act on homology and how cochains multiply.",
    ),
    "FunctionalAnalysis": (
        "Functional Analysis",
        "A contraction on a complete metric space has a fixed point. From this "
        "starting point, study bounded operators, extension of functionals and "
        "orthogonal projections before investigating the spectrum of an operator.",
    ),
    "NonlinearDynamics": (
        "Nonlinear Dynamics",
        "A small change in a parameter can create an equilibrium or destroy its "
        "stability. Phase portraits and discrete iterations trace these changes "
        "through bifurcations, periodic orbits and the binary shift.",
    ),
    "SamplingTechniques": (
        "Sampling Techniques",
        "Choosing a sample determines which observations carry the most weight. "
        "Compare simple random, stratified and cluster designs, calculate the variance of "
        "estimators and examine how nonresponse can distort an estimate.",
    ),
    "TopologySeminar": (
        "Topology Proof Seminar",
        "Two ways of joining cubes explain why higher homotopy groups commute. "
        "This five-part seminar builds toward that argument through deformations, "
        "path classes, exact sequences and the evaluation of cochains on chains.",
    ),
    "ComplexAnalysis": (
        "Complex Analysis",
        "What information about an analytic function can a circular contour recover? "
        "Conformal maps, locally uniform convergence and the submean inequality "
        "connect that question to the behavior of functions on discs and periodic lattices.",
    ),
    "MeasureIntegration": (
        "Measure and Integration",
        "A counter moves one box to the right at each tick. Every box eventually "
        "stays empty. Where did the mass go? Follow this question from simple functions "
        "to dominated convergence, then study product measures, densities, "
        "Fourier analysis and the strong law in twelve workshops.",
    ),
    "SmoothManifolds": (
        "Smooth Manifolds",
        "Compatible coordinate charts let us differentiate on a space without "
        "choosing a global coordinate system. Tangent maps, vector fields and "
        "differential forms lead to flows, periods, foliations and symplectic geometry.",
    ),
    "StochasticProcesses": (
        "Stochastic Processes",
        "A stream of arrivals can be studied through the gaps between events or the "
        "number seen by a given time. Compare Poisson processes, renewals and Markov "
        "chains before exploring stopping rules and Brownian bridges.",
    ),
}


_ENTRY = re.compile(
    r"^- \*\*\[([^\]]+)\]\(https://aitobit\.github\.io/math-books/MathBooks/(\w+)/\)\*\* "
    r"\(\[PDF\]\(Year%20(\d+)/Semester%20(\d+)/",
    re.MULTILINE,
)
_HEADING = re.compile(r"^## (\d+)\. (.+)$", re.MULTILINE)


def _chapters(root: Path, module: str, year: int) -> tuple[list[str], list[int], list[int]]:
    source = (root / "MathBooks" / f"{module}.lean").read_text(encoding="utf-8")
    headings = list(_HEADING.finditer(source))
    if not headings or any(int(h[1]) != i for i, h in enumerate(headings, 1)):
        raise ValueError(f"Missing or misnumbered chapter in {module}")
    titles = [h[2].strip() for h in headings]
    lines = [1 + source.count("\n", 0, h.start()) for h in headings]
    if year == 3:
        # Year 3 links are inserted during staging, after Verso renders the source.
        route = root / "tools" / "print-map" / f"{module}.json"
        pages = json.loads(route.read_text(encoding="utf-8"))["chapters"]
    else:
        # Search only inside this chapter and only for the current book. The
        # practice booklets also contain links back to their parent textbooks.
        link = re.compile(r"\(books/" + re.escape(module) + r"\.pdf#page=(\d+)\)")
        pages = []
        for i, heading in enumerate(headings):
            stop = headings[i + 1].start() if i + 1 < len(headings) else len(source)
            page = link.search(source, heading.end(), stop)
            if not page:
                raise ValueError(f"No PDF page for {module} chapter {i + 1}")
            pages.append(int(page[1]))
    if (len(pages) != len(headings) or any(type(p) is not int or p < 1 for p in pages)
            or pages != sorted(set(pages))):
        raise ValueError(f"Invalid chapter page sequence in {module}")
    return titles, pages, lines


def catalogue(root: Path) -> list[dict]:
    """Return one record per README book, with one-based PDF and source positions."""
    readme = (root / "README.md").read_text(encoding="utf-8")
    entries = _ENTRY.findall(readme)
    modules = [entry[1] for entry in entries]
    sources = {p.stem for p in (root / "MathBooks").glob("*.lean")} - {"Verification"}
    if sorted(modules) != sorted(sources):
        raise ValueError("Each Lean volume needs exactly one linked README entry")
    if sources != _COVERS.keys():
        raise ValueError(f"Unmatched reader covers: {sorted(sources ^ _COVERS.keys())}")
    books = []
    for title, module, year, semester in entries:
        short, description = _COVERS[module]
        chapters, pages, lines = _chapters(root, module, int(year))
        books.append({
            "module": module, "title": title, "short": short,
            "year": int(year), "semester": int(semester), "description": description,
            "chapters": chapters, "pages": pages, "lines": lines,
        })
    return books
