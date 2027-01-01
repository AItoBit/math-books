# N31 · Kinetic Theory

[PDF](N31.pdf) · [EPUB](N31.epub) · [HTML](N31.html) · [Verso source](N31.lean) · [Proof index](proofs.md)

This working edition has 25 chapters, 59 named Lean results and 14 PDF pages toward a 400-page target. It develops finite equal-mass collisions, conservation in a population, energy bounds and coordinate counts. Continuous collision operators, entropy production and hydrodynamic limits remain open.

The coordinate marginals are conserved by the specific axis-exchange collision rule. General scattering need not preserve them. The original chapters use general observables and the additional CollisionStudy namespace gives explicit finite-population estimates.

## Rebuild

With Lean 4.36.0, Python 3 and Node.js installed, run `python3 publish.py` here. The script reads `MathBooks/Research/N31.lean`, regenerates the reading formats and checks every theorem's transitive axioms. Independent review remains open.
