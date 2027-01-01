# N31 · Kinetic Theory

[PDF](N31.pdf) · [EPUB](N31.epub) · [HTML](N31.html) · [Verso source](N31.lean) · [Proof index](proofs.md)

This 2026 working edition contains 21 short chapters and 51 named theorems about a discrete equal-mass collision model. It currently has 13 PDF pages toward a 400-page target. The continuous Boltzmann equation, general collision angles, entropy production, equilibrium and analytic estimates remain to be developed.

The model uses integer velocities in two dimensions and collisions along one coordinate axis. Its marginal conservation laws are specific to that restriction. The [axiom audit](check.py) compiles every named theorem and checks its transitive dependencies against the standard Lean axioms.

## Rebuild

With Lean 4.36.0, Python 3 and Node.js installed, run `node publish.js` here. The script reads the canonical `MathBooks/Research/N31.lean` manuscript and regenerates the reading formats, proof index, manifest and axiom report. Independent review remains open.
