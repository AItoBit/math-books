#!/usr/bin/env bash
# Render the existing N1 study edition, including the verified Newton lessons.
set -euo pipefail

draft=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$draft/../../../../.." && pwd)
edition=$root/curriculum/04-undergraduate/N1-calculus-companion
out=$(realpath -m "${1:?Supply an output directory}")
mkdir -p "$out"

python3 "$draft/checks/newton_editions.py" --check
cd "$out"
args=(--standalone -f markdown+tex_math_single_backslash-implicit_figures --no-highlight
  -M title=Calculus -M lang=en --toc --resource-path "$draft/figures")
pandoc "${args[@]}" --mathml --embed-resources "$edition/Calculus.md" -o index.html
pandoc "${args[@]}" --mathml "$edition/Calculus.md" -o Calculus.epub
cp "$edition/Calculus.md" Calculus-print.md
for figure in "$draft"/figures/*.svg; do
  name=$(basename "$figure" .svg)
  inkscape "$figure" --export-type=pdf --export-filename="$name.pdf"
  sed -i "s|](${name}.svg)|](${name}.pdf)|g" Calculus-print.md
done
cat > lean-typography.tex <<'TEX'
\usepackage{fvextra}
\usepackage{needspace}
\makeatletter
\renewcommand*{\@pnumwidth}{2.2em}
\renewcommand*{\@tocrmarg}{3.1em}
\makeatother
\AtBeginDocument{\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,fontsize=\small}}
TEX
pandoc "${args[@]}" -V geometry:margin=26mm -V mainfont='DejaVu Sans' -V monofont='DejaVu Sans Mono' \
  -H lean-typography.tex Calculus-print.md -o Calculus.tex
sed -i '/^\\textbf{Lean 4 · N1-/i\\\Needspace{8\\baselineskip}' Calculus.tex
tectonic Calculus.tex --keep-logs
