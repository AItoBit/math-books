#!/usr/bin/env bash
# Build reading previews of the allocation lesson from the canonical draft sources.
set -euo pipefail

draft=$(cd "$(dirname "$0")/.." && pwd)
out=$(realpath -m "${1:?Supply an output directory for the preview}")
mkdir -p "$out"

# These are references to lessons outside the one-chapter preview.
chapters=https://github.com/AItoBit/math-books/blob/books/n1-calculus/library/04-undergraduate/analysis/N1/draft/chapters
registry=${chapters%/chapters}/quadrature-allocation.tsv
python3 "$draft/checks/allocation_listings.py" |
  sed -e "s|](quadrature-refinement.md|]($chapters/quadrature-refinement.md|g" \
      -e "s|](../quadrature-allocation.tsv)|]($registry)|g" > "$out/Allocation.md"

pandoc_args=(--standalone -f markdown+tex_math_single_backslash-implicit_figures --no-highlight
  -M 'title=Calculus: allocating a panel budget' -M lang=en
  --resource-path "$draft/chapters")

cd "$out"
pandoc "${pandoc_args[@]}" --mathml --embed-resources Allocation.md -o Allocation.html
pandoc "${pandoc_args[@]}" --mathml --toc Allocation.md -o Allocation.epub

inkscape "$draft/figures/quadrature-allocation.svg" \
  --export-type=pdf --export-filename=quadrature-allocation.pdf
sed 's|../figures/quadrature-allocation.svg|quadrature-allocation.pdf|' \
  Allocation.md > Allocation-print.md
cat > lean-listings.tex <<'TEX'
\usepackage{fvextra}
\AtBeginDocument{\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,fontsize=\small}}
TEX
pandoc "${pandoc_args[@]}" -V geometry:margin=26mm -V mainfont='DejaVu Sans' -V monofont='DejaVu Sans Mono' \
  -H lean-listings.tex Allocation-print.md -o Allocation.tex
tectonic Allocation.tex --keep-logs
