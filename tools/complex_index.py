"""Subject index shared by the print edition and its online proof guide."""
from html import escape

TOPICS = [
    ("Argument and polar form", "polarCoordinates"),
    ("Boundary of convergence", "boundarySeries"),
    ("Cauchy integral formula", "cauchyFormula"),
    ("Cauchy–Riemann equations", "commuteTurn"),
    ("Cayley map, distance test", "discTest"),
    ("Cayley map, inverse", "cayleyOnto"),
    ("Chain rule", "squareExponential"),
    ("Circle average", "boundaryMean"),
    ("Complex multiplication", "embedMul"),
    ("Conjugation, derivative test", "conjugationNowhere"),
    ("Conjugation, product", "conjugateProduct"),
    ("Dense image", "denseEntireImage"),
    ("Derivative estimate", "derivativeBound"),
    ("Derivative of a square", "complexSquare"),
    ("Disc integral theorem", "discIntegralZero"),
    ("Exponential function", "exponentialSlope"),
    ("Fourier transform", "parsevalFour"),
    ("Fractional linear map", "fractionalInjective"),
    ("Geometric series, criterion", "seriesCriterion"),
    ("Geometric series, error", "geometricError"),
    ("Geometric series, example", "imaginaryRatio"),
    ("Injective embedding", "embedInjective"),
    ("Laurent coefficients", "primitiveCriterion"),
    ("Laurent monomials", "laurentMoment"),
    ("Liouville’s theorem", "liouville"),
    ("Logarithm, branch cut", "logSlope"),
    ("Logarithm, product rule", "logProductFailure"),
    ("Norm, multiplicativity", "productNorm"),
    ("Parallelogram identity", "parallelogram"),
    ("Period of a function", "differencePeriod"),
    ("Pole, integral", "simplePoleIntegral"),
    ("Pole, obstruction", "noPolePrimitive"),
    ("Polygonal contour", "primitive"),
    ("Quarter turn", "imaginaryUnit"),
    ("Reciprocal", "reciprocalLaw"),
    ("Residue of a derivative", "zeroResidue"),
    ("Roots of unity", "fourthRoots"),
    ("Signed area", "scaleArea"),
    ("Slope factorization", "square"),
    ("Uniform decay", "uniformDecay"),
]
KEY = [
    ("Domains", "C is a pair of rational coordinates. ℂ allows real coordinates. "
     "Statements about a rational pair pass to its image by the embedding laws in lesson 15. "
     "A claim about every complex input needs its own argument."),
    ("Quantifiers", "Read ∀ as “for every” and ∃ as “there exists”. In uniformDecay the "
     "threshold is chosen before the point. In geometricLimit the point comes first. "
     "The order tells you which inputs a choice may depend on."),
    ("Proof steps", "A hypothesis follows its name in parentheses. The arrow → introduces a "
     "conclusion and ↔ asks for both directions. The tactic rw replaces equals, simp reduces "
     "expressions using known rules, and ring checks polynomial identities."),
]


def print_topics(c, at, label, paragraph, color):
    label(c, 50, 745, "Subject index and notation", "title", 26)
    for i, (term, name) in enumerate(TOPICS):
        x, y = 50 + 261*(i//20), 706 - 19*(i % 20)
        label(c, x, y, term, "ui", 11.6)
        label(c, x+237, y, str(at[name]), "bold", 11, color, "right")
        c.linkRect("", f"p{at[name]}", (x, y-5, x+239, y+13), thickness=0)
    y = 321
    for heading, note in KEY:
        label(c, 50, y-11, heading, "bold", 11, color)
        y = paragraph(c, 132, y, note, "text", 11.2, 418, 15) - 13
    if y < 51:
        raise ValueError("Check the complex-plane notation guide")


def guide(entries):
    lessons = {e.name: e.lesson for e in entries}
    key = ''.join(f'<p><strong>{heading}</strong> · {escape(note)}</p>' for heading, note in KEY)
    topics = ''.join(f'<li><a href="#{name}">{escape(term)}</a> · {lessons[name]}</li>'
                     for term, name in TOPICS)
    return (f'<details><summary>Subject index and notation</summary>{key}'
            f'<ul style="columns: 18rem">{topics}</ul></details>')
