# F9 · Preserve the ordinal seed and add literal collectors

Sections 16.230–16.233 strengthen the witness hull construction so its collapse preserves each element of a countable transitive seed. With the finite ordinals and their actual collector as the seed, the displayed theory has a countable transitive reading containing both. The proof uses the membership-well-founded induction in both directions. It does not require the witness hull itself to be transitive.

Sections 16.234–16.237 extend the existing reservation argument to extra presented seeds. The stage-zero list interleaves originals and extras. The reserved roster keeps its fixed first occurrences and retains every extra seed with an admitted value. The local closures and the exact literal search proof use the same roster.

Section 16.238 gives every clause of the existing `FixedClosure` together with literal cuts, under the explicit first-range and presentation hypotheses. The extra seeds in this application are the original `collectOrd` trees at each guard. Section 16.239 reduces the presentation hypothesis to the actual finite ordinal check-name children at guard zero.

Sections 16.240–16.242 introduce countable child-closed support and use it to enumerate every distinct child. A repeated-leaf example shows that a tree can have countable support with uncountably many slots. This gives a route to testing the exact collector through its distinct descendants.

```mermaid
flowchart TD
  A["Seed the ambient witness hull with the ordinals"] --> B["Fix the seed pointwise in the collapse"]
  B --> C["Admit the values of the specified collector trees"]
  D["Present the actual collector children"] --> E["Retain the literal collectors in the roster"]
  C --> E
```

The [canonical literate module](../../../../../../MathBooks/Forcing.lean) contains these arguments. The [master ledger](../obligations.tsv) maps 53 obligations to 30 declarations. Sections 16.238 and 16.242 each have a starred exercise, two hints and a worked solution. See the [authoring record](../README.md) for proof replay and the [edition review](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) for format checks.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | The collapse induction uses transitivity of the seed and coverage by coded points. The ambient witnesses are kept separate from the literal collector condition. |
| Logical architecture | Seed preservation precedes the ordinal application. Extra seed admission precedes literal closure. |
| Pedagogy | The example explains why a transitive set of preserved values still needs name presentations to be listed literally. |
| Proof quality | Both directions of membership in the collapse are justified. The reservation and successor arguments account for the original basis and rejected proposals. |
| Exercises | Sections 16.238 and 16.242 give conceptual and strategy hints before their solutions. |
| Solutions | The exercise verifies the exact `FixedClosure` clauses on one roster, then transfers Separation to cuts. Independent solve-through is pending. |
| Lean | The pinned replay and dependency audit cover every declaration in the inventory. |
| Boundary cases | The seed is nonempty for the witness construction. Failed decodings retain an earlier entry. The zero guard reduction preserves actual pre-set slot types. |
| Editorial | The note distinguishes the seeded ordinal value from the actual check-name presentations and identifies the precise remaining hypotheses. |
| Visual | The diagram gives the order of the construction. Inspect the printed ordinal arguments, both new exercises and the corresponding anchors in all four formats. |
| Bibliography | Sections 10.49, 16.53, 16.122, 16.173–16.175 and 16.214–16.225 supply the required arguments. Mathlib supplies well-founded membership on `ZFSet` and the pullback of a well-founded relation. |
| Publication | This is an author checkpoint. Independent review and the full exact-head CI remain open. |

The [following block](supported-name-closure.md) shows that the literal collector has countable support exactly when its actual children do. It proves preservation by the principal local constructors and builds a single admitted support for the collector family under that hypothesis. Establishing support for the actual check-name inputs, exact first-range admission and the relationship between the source calculus and a suitable reading remains open.
