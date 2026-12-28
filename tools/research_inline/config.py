"""Call from the repository root with one catalogue code."""
import csv, os, sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
folder = root / "curriculum/06-research"
code = sys.argv[1]
art = {
    "F22": ("Proof Mining", "", "The cost of a quiet interval"),
    "F23": ("Univalent", "Foundations", "Transport, loops and the information in a swap"),
    "F24": ("Large-Scale", "Formalization", "How far does an edit travel?"),
    "F25": ("Tensor Categories", "", "Coherence, duality and fusion rules"),
    "A12": ("Geometric", "Representation Theory", "Relative position on a three-point flag space"),
}
art.update({
    "A22": ("Constraint", "Satisfaction", "From local support to a global solution"),
    "A23": ("Orderable Groups", "", "Positive cones and invariant comparisons"),
    "A24": ("Asymptotic", "Group Theory", "Distances, generators and word growth"),
    "A25": ("Hyperbolic and", "Cubulated Groups", "Geodesic intervals from lines to grids"),
    "A26": ("Representations of", "Finite Groups of Lie Type", "Projective points and permutation actions"),
})
assert code in art
row = next(r for r in csv.DictReader((folder/"volumes.csv").open()) if r["code"]==code)
title = row["title"]
assert " ".join(art[code][:2]).strip()==title
target = int(row["pages"])
area = "ALGEBRA" if code.startswith("A") else "FOUNDATIONS"
destination = folder/code
destination.mkdir(exist_ok=True)
os.chdir(destination)
src = root/"MathBooks"/"Research"/(code+".lean")
