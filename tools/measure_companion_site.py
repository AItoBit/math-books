"""Stage the measure companion and its downloadable editions for GitHub Pages."""
from pathlib import Path
import shutil


def stage(root: Path, out: Path) -> None:
    folder = root / "curriculum/04-undergraduate/N6-measure-companion"
    target = out / "read/measure-integration-companion"
    target.mkdir(parents=True, exist_ok=True)
    for name in ("index.html", "MeasureAndIntegration.pdf", "MeasureAndIntegration.epub",
                 "MeasureAndIntegration.md"):
        shutil.copyfile(folder / name, target / name)
    shutil.copyfile(root / "MathBooks/Studies/MeasureIntegrationCompanion.lean",
                    target / "MeasureIntegrationCompanion.lean")
    if (target / "MeasureAndIntegration.pdf").read_bytes()[:5] != b"%PDF-":
        raise ValueError("Invalid companion PDF")

def stage_calculus(root: Path, out: Path) -> None:
    folder = root / "curriculum/04-undergraduate/N1-calculus-companion"
    target = out / "read/calculus-proof-companion"
    target.mkdir(parents=True, exist_ok=True)
    for name in ("index.html", "Calculus.pdf", "Calculus.epub", "Calculus.md"):
        shutil.copyfile(folder / name, target / name)
    shutil.copyfile(root / "MathBooks/Studies/CalculusProofCompanion.lean",
                    target / "CalculusProofCompanion.lean")
    shutil.copyfile(root / "MathBooks/Studies/CalculusNewton.lean", target / "CalculusNewton.lean")
    shutil.copyfile(root / "MathBooks/Studies/CalculusQuadrature.lean",
                    target / "CalculusQuadrature.lean")
    if (target / "Calculus.pdf").read_bytes()[:5] != b"%PDF-":
        raise ValueError("Invalid calculus companion PDF")

def stage_multivariable(root: Path, out: Path) -> None:
    folder = root / "curriculum/04-undergraduate/N2-multivariable-companion"
    target = out / "read/multivariable-calculus-companion"
    target.mkdir(parents=True, exist_ok=True)
    for name in ("index.html", "MultivariableCalculus.pdf", "MultivariableCalculus.epub",
                 "MultivariableCalculus.md"):
        shutil.copyfile(folder / name, target / name)
    shutil.copyfile(root / "MathBooks/Studies/MultivariableCalculusCompanion.lean",
                    target / "MultivariableCalculusCompanion.lean")
    if (target / "MultivariableCalculus.pdf").read_bytes()[:5] != b"%PDF-":
        raise ValueError("Invalid multivariable companion PDF")
