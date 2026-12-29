"""Call from the repository root with one catalogue code."""
import csv, json, os, re, sys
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
assert re.fullmatch(r"[A-Z][A-Z0-9]+", code)
profile_file = Path(__file__).with_name("profiles") / (code + ".json")
profile = json.loads(profile_file.read_text(encoding="utf-8")) if profile_file.exists() else {}
if profile:
    art[code] = profile["cover"]
assert code in art
with (folder / "volumes.csv").open(encoding="utf-8") as stream:
    row = next((r for r in csv.DictReader(stream) if r["code"] == code), None)
if row is None:
    # A research companion has no prescribed page count or curriculum number.
    assert profile.get("companion")
    row = {"title": profile["companion"], "pages": None}
title = row["title"]
assert " ".join(art[code][:2]).strip()==title
target = int(row["pages"]) if row["pages"] else None
area = "ALGEBRA" if code.startswith("A") else "FOUNDATIONS"
area = profile.get('area', area)
destination = folder/code
destination.mkdir(exist_ok=True)
os.chdir(destination)
src = root/"MathBooks"/"Research"/(code+".lean")
