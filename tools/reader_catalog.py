"""Join the README reading order to the Lean sources and print editions."""

import json
from pathlib import Path
from algebra_study import BOOKS as ALGEBRA_BOOKS
import re


# These companions use dedicated readers instead of semester and chapter folders.
COMPANION_MODULES = {
    "GroupsStudy2026", "LinearAlgebraStudy2026", "FiniteGroupsBook2026", "LinearSystems"
}


# Independent study editions have their own downloadable reader pages.
STUDY_MODULES = (
    "ElementaryNumberStudy", "AlgebraicNumberStudy", "AnalyticNumberStudy",
    "EllipticCurvesStudy", "LocalFieldsStudy", "RationalApproximation",
    "ArithmeticTranscendence", "DiophantineMethods",
)


# Graduate books have their own curriculum entries and no undergraduate semester.
GRADUATE_MODULES = {
    "ModelTheory": "F8-model-theory",
    "ModelTheoryCourse": "F8-model-theory/edition",
    "Forcing": "F9-forcing",
}


# Chapter previews are linked from the Verso landing page.
PREVIEW_MODULES = {
    "Proofs": "F1/Proofs-Chapter-1",
    "UndergraduateLogic": "F2/Logic",
    "ProbabilityFoundations": "P1/ProbabilityFoundations-Draft",
    "StatisticsFoundations": "P2/StatisticsFoundations-Draft",
    "ProbabilityTheoryFoundations": "P3/ProbabilityTheoryFoundations-Draft",
    "StochasticProcessesFoundations": "P4/StochasticProcessesFoundations-Draft",
    "InformationTheory": "P5/InformationTheory-Draft",
    "StochasticCalculus": "P6/StochasticCalculus-Draft",
    "MathematicalStatistics": "P7/MathematicalStatistics-Draft",
    "HighDimensionalProbability": "P8/HighDimensionalProbability-Draft",
    "CombinatoricsEdition": "D2/CombinatoricsEdition",
    "GraphTheoryEdition": "D3/GraphTheoryEdition",
    "ProbabilisticMethodEdition": "D4/ProbabilisticMethodEdition",
    "CodingTheoryEdition": "D5/CodingTheoryEdition",
    "OlympiadCombinatoricsEdition": "D11/OlympiadCombinatoricsEdition",
    "AlgorithmsStudy": "D12/AlgorithmsStudy",
    "NumericalError": "C1/NumericalError",
    "NumericalLinearAlgebraCertificates": "C3/NumericalLinearAlgebraCertificates",
    "ConvexOptimization": "C4/ConvexOptimization",
    "DataAnalysis": "C5/DataAnalysis",
    "SignalProcessing": "C6/SignalProcessing",
    "ClassicalMechanics": "C8/ClassicalMechanics",
    "Cryptography": "C9/Cryptography",
    "CombinatorialOptimization": "C11/CombinatorialOptimization",
}


# The cover title and introduction are editorial. All navigational metadata
# comes from the same material as the printed books and the Verso edition.
_COVERS = {
    "Discrete": (
        "Discrete Mathematics",
        "Can five possible answers always be distinguished by two yes-or-no questions? "
        "Explore logic, algorithms, counting, graphs and machines in 94 lessons. "
        "The fourth edition includes 520 proofs and 188 exercises with hints and worked solutions.",
    ),
    "LinearAlgebra": (
        "Linear Algebra",
        "How many unknowns can five equations determine? Start with row operations, "
        "then use kernels and rank to explain the answer. Follow seven reading routes "
        "through 120 chapters, 72 workshops, 80 practice labs and 804 exercises with hints, solutions "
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
        "Follow 282 numbered results, including 142 solved exercises, from sampling variation "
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
        "Why does reversing a path change work but leave its length alone? "
        "Build 14 models, then explore 44 units on differentiation, integration, "
        "forms and geometry. Follow the signs from a triangle to a surface patch.",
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
        "Follow the same factory through two simplex pivots, changing budgets and matrix duality. "
        "Test a shipment, certify a maximum flow and compare whole crates with fractional ones.",
    ),
    "Probability": (
        "Probability and Measure",
        "Can two detectors agree at each fixed time and still give different records? "
        "Explore measures, sample means, the central limit theorem and martingales in "
        "Chapters 1–19. Start at Chapter 20 for a first course in models and probability.",
    ),
    "Topology": (
        "General Topology",
        "When does a continuous bijection have a continuous inverse? Follow "
        "the argument from open sets to compactness, quotient maps and the "
        "uniform estimates that make one radius work everywhere.",
    ),
    "Loops": (
        "Loops, Surfaces and Coverings",
        "How can two walks finish at the same point yet differ by a full turn? "
        "Lift a loop to the line, sew a square into a torus and use two winding "
        "numbers to classify its loops. Each chapter pairs a diagram with worked "
        "problems and Lean proofs.",
    ),
    "Equations": (
        "Differential Equations",
        "Can two photographs determine the motion of a spring? Study initial data, "
        "forcing, heat flow and stability, then classify the endpoint readings and "
        "see why even a smooth equation can run out of time.",
    ),
    "Curves": (
        "Curves and Surfaces",
        "Can speed alone distinguish a straight line from a circle? Recover a curve "
        "from its turning, follow a geodesic toward a pole and find out why the "
        "curvature of a ring torus cancels over one full turn.",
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
        "Can a loop shrink to a point? "
        "Follow paths and winding numbers into chains, cycles and boundaries, then "
        "lift continuous loops to the real line and compute the fundamental group of the circle.",
    ),
    "FunctionalAnalysis": (
        "Functional Analysis",
        "How reliable is a numerical approximation? Start with contractions on "
        "nonempty complete spaces. Follow the error through projections, compact "
        "operators and diagonal maps in 17 chapters with 130 Lean proofs.",
    ),
    "NonlinearDynamics": (
        "Nonlinear Dynamics",
        "When can two different histories produce the same observation? Follow one "
        "guided calculation in each of 15 illustrated chapters. Try 30 exercises and "
        "15 workshops with hints, full solutions and links to all 119 Lean proofs.",
    ),
    "SamplingTechniques": (
        "Sampling Techniques",
        "Three farms, two visits and a question about uncertainty. Derive the finite population "
        "correction, plan fieldwork and adjust for missing responses. The final chapter shows "
        "how to estimate variance from one sample and when that is impossible.",
    ),
    "TopologySeminar": (
        "Topology Proof Seminar",
        "When does a round trip count as standing still? "
        "Cancel paths, normalize a triangle and prove that higher loops commute. "
        "Work through fourteen exercises and five workshops with complete Lean proofs.",
    ),
    "ComplexAnalysis": (
        "Complex Analysis",
        "Can values on a circle determine every derivative inside? Follow Cauchy’s "
        "formula from geometric series to residues. Then use the maximum principle "
        "to prove uniqueness from boundary data, then study open images and polynomial roots.",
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
        "How can a curved orbit become a straight line? Follow the velocity of a "
        "parabola through coordinate changes, then use a flow to find a conserved "
        "quantity. Study covectors, periods and symplectic pairings in 22 chapters.",
    ),
    "StochasticProcesses": (
        "Stochastic Processes",
        "How long will the next customer wait? Follow arrivals, service and workload "
        "through ten chapters. Derive conditional Poisson counts, compare queues, "
        "and find when a Brownian bridge has the greatest variance.",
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


def slug(module):
    return re.sub(r"(?<!^)(?=[A-Z])", "-", module).lower()


def catalogue(root: Path) -> list[dict]:
    """Return one record per README book, with one-based PDF and source positions."""
    readme = (root / "README.md").read_text(encoding="utf-8")
    entries = _ENTRY.findall(readme)
    modules = [entry[1] for entry in entries]
    # These selective companions have their own readers in editions/.
    sources = {p.stem for p in (root / "MathBooks").glob("*.lean")} - {"Verification"}
    sources -= COMPANION_MODULES | {module for _, module, _ in ALGEBRA_BOOKS}
    for module, directory in GRADUATE_MODULES.items():
        folder = root / "curriculum" / "05-graduate" / directory
        stem = "ModelTheory" if module == "ModelTheoryCourse" else module
        if module not in sources or not all((folder / file).is_file() for file in (
            "README.md", f"{stem}.pdf", f"{stem}.epub"
        )):
            raise ValueError(f"Incomplete graduate volume {module}")
        sources.remove(module)
    for module, path in PREVIEW_MODULES.items():
        preview = root / "curriculum" / "04-undergraduate" / path
        if module not in sources or not all(preview.with_suffix(ext).is_file() for ext in (".pdf", ".epub")):
            raise ValueError(f"Incomplete undergraduate preview {module}")
        sources.remove(module)
    for module in STUDY_MODULES:
        folder = root / "editions" / "diophantine-2026"
        if module not in sources or not all((folder / (module + ext)).is_file()
                                            for ext in (".pdf", ".epub", ".html")):
            raise ValueError(f"Incomplete number theory study edition {module}")
        sources.remove(module)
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

