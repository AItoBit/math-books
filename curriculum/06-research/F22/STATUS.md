# F22 · Verification and scope

**Working edition 2 for review** · 350 PDF pages · 36 chapters · 117 sections including front and end matter · 72 exercises, each with a hint, a worked argument and associated Lean code.

The catalogue target is 350 pages. The English text extends the prior five chapters, retaining their Lean declarations. The illustrated editions include eighteen diagrams, three calculation tables and a glossary of 49 terms. The source and the native Verso page use the same arguments and complete Lean proofs. Diagrams are supplied by the reading editions. The chapter reader links to the illustrated copy.

## Machine checks

- [Canonical module](../../../MathBooks/Research/F22.lean) and [reading copy](F22.lean) have SHA-256 `7b68ef847b16ce28d36b873bfcc184bcc5ebe49811ed5710102a3545f531ad38`.
- Lean 4.36.0 accepted all 271 named proofs with Verso documentation enabled and warnings treated as errors. The module imports Std. The repository pins Mathlib and Verso at v4.36.0. A successful Lean check concerns the actual declarations in this module.
- [Axiom report](axioms.txt) and [machine-readable report](audit.json) list the results of querying each declaration. No added axioms or proof holes. Of the 271 declarations, 55 use no axioms, 10 use propext alone and 2 use Quot.sound alone. Another 169 use both. One uses Classical.choice alone and 34 use all three.
- [Reading checks](review.py) verify the edition hashes, internal destinations, EPUB manifest, spine, image descriptions, HTML code, exercise and solution links, and full proof identity in PDF and EPUB. Independent finite calculations cover 1,024 runs, 131,072 prefix comparisons and 3,125 duration tables. This is an in-repository audit, without third-party certification.
- [Item register](results.json) identifies 195 numbered items and relates them to the definitions and proofs. Relations include groups of adjacent declarations. Local proof steps count under their enclosing theorem. An item can require several declarations, and one declaration can serve more than one item.

## Review boundaries

The witness calculus covers explicit operations, including an implication rule and contraction. It does not prove general soundness or conservation for an entire theory. The main analytic arguments use a precision scale and explicit hypotheses for covering, approximate points and error control. They include a complete stream instance. The metric examples explain how to read those hypotheses. The module does not implement the entire external literature in Mathlib.

The finite notebook uses equally weighted histories and integer charges. It does not establish a stochastic convergence theorem on arbitrary probability spaces. The fan principle is stated as a premise and characterized by bounded witnesses. No unconditional fan theorem is claimed. The four seminar projects are suggestions for investigation, separate from the solved exercises.

The print, EPUB and HTML builds are checked against one source. Semantic agreement of all explanatory sentences with formal declarations, review by independent mathematicians, testing on dedicated e-readers and deployment of this revision remain outside the automated checks. See [PR 79](https://github.com/AItoBit/math-books/pull/79) for CI and review status.
