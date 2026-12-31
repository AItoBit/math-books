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
