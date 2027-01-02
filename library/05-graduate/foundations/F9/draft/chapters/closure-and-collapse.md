# F9 · Closure under reindexing and the small membership collapse

Sections 16.160–16.166 investigate the two outstanding hypotheses in Section 16.27. The negative result shows that no renumbering of the reflected roster can supply the literal power tree at an accepted indexed collector. The positive result embeds a small well-founded extensional relation into sets, proves preservation of every formula at corresponding assignments, and obtains a transitive reading of any theory already satisfied by that relation. The Boolean chain and the empty relation on two points test the construction and its extensionality hypothesis.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.160–16.161 | Exhibit a missing literal tree and the explicit code of a failed closure row | 10.39–10.42, 16.26d–f, 16.100, 16.149–16.150 |
| 16.162–16.164 | Use well-founded recursion, characterize membership, recover injectivity and compare two finite examples | 6.4, 6.22 |
| 16.165–16.166 | Transport arbitrary formulas and the entire theory into a transitive domain | 9.1–9.5, 16.1 |

```mermaid
flowchart TD
  A["Reindexed roster"] --> B["Missing power tree"] --> C["Failed closure row"]
  D["Small well-founded extensional relation"] --> E["Collapse with transitive range"] --> F["Preserved theory truth"]
```

The [proposed chapter](ClosureAndCollapse.lean) contains sixteen declarations and two exercises with difficulty ratings, two hints and worked solutions. The [supplemental inventory](closure-and-collapse.tsv) records 35 obligations, including the assignment identity and the two directions of the existential argument. It is separate from the current integrated inventory.

Build the current volume with `lake build MathBooks.Forcing`, then use `lake env lean library/05-graduate/foundations/F9/draft/chapters/ClosureAndCollapse.lean`. The branch's proof workflow checks each inventory row against its section and queries all sixteen declaration dependencies. The first replay identified explicit versus implicit arguments in the induction and equality cases. The revised proofs make those applications explicit where needed. The [replay](https://github.com/AItoBit/math-books/actions/runs/53292013104) then checked all sixteen declarations and audited their dependencies. The integrated print edition still has 510 pages and ends at Section 16.159.

The next construction starts with a countable elementary hull in the ambient membership structure. Verify well-foundedness and extensionality on that hull, then use an encoding of its members to obtain the small index type required in Section 16.162. Such a construction supplies a reading for an explicit source. It leaves the consistency-to-source implication and the comparison with the literal name constructors as separate obligations.
