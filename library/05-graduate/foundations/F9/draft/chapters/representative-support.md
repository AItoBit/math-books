# F9 · Support of exact finite-ordinal names

Sections 16.257–16.258 transport a support by relabelling and reduce the support of the exact ordinal collectors at every guard to their actual check-name children at guard zero. Section 16.263 proves the zero-ordinal case without a hypothesis on its representative.

Sections 16.259–16.262 put two presentations of the ordinal one at optional natural-number slots. Different binary branches then give different trees of value two. A further root ranges over all of them and also includes zero and one, so its value is three. Its uncountably many distinct children rule out countable support. The finite indexed ordinal provides the opposite support property for the same value. The comparison works for every predicate accepting the common guard. It leaves the choice of the actual representative by `ZFSet.out` as a separate question.

Section 16.264 gives a criterion for the roster with the prescribed reserved value sequence. Under the local source and Separation hypotheses, support of the actual check-name children at zero and first-range admission together are necessary and sufficient for fixed closure and literal cuts on that roster.

```mermaid
flowchart TD
  A["Two distinct trees for one"] --> B["Branch-indexed trees for two"]
  B --> C["A tree for three"]
  C --> D["Uncountably many distinct children"]
  E["Finite indexed ordinal"] --> F["Countable support at the same value"]
```

The [literate draft](RepresentativeSupport.lean) contains 18 declarations for 34 [inventoried obligations](representative-support.tsv). The exercise in Section 16.262 has a conceptual hint, a strategy and a complete solution with a kernel-checked proof. The sequence criterion in Section 16.264 is a fixed-closure result. The original output clause of Section 16.27 is still open.

Run the checkpoint using the pins in the [authoring record](../README.md).

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/RepresentativeSupport.lean
```

For the dependency audit, append one `#print axioms MathBooks.Forcing.<name>` per distinct ledger declaration to a temporary copy. Check every report. The allowlist is `propext`, `Quot.sound` and `Classical.choice`.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | The image support proof works for arbitrary label maps. At ordinal three the slots cover zero, one and two, and the branch-indexed children are literally distinct. |
| Logical architecture | Support transport precedes the guard-zero reduction. The singleton shapes and injection precede the large root and the exact criterion. |
| Pedagogy | The example changes one feature at a time: the number of copies, the pattern of choices, then the type indexing distinct children. |
| Proof quality | The injection passes through equality in a fixed root layout. The no-support proof embeds branches into the subtype of any proposed support. |
| Exercises | Section 16.262 asks for opposite support properties at the same value and has two hints that link to the earlier arguments. |
| Solutions | The solution uses the quotient calculation to identify the value under every accepting predicate. Independent solve-through is pending. |
| Lean | The statements distinguish check names, the selected pre-set representatives and the finite indexed alternatives. The ledger maps each argument to replayed declarations. |
| Boundary cases | The empty ordinal gives a singleton closed support. The first-range criterion uses the exact reserved sequence and retains all source closure assumptions. |
| Editorial | The counterexample concerns arbitrary representatives of a class. A claim about the specific representative chosen by the quotient would require a separate argument. |
| Visual | The diagram distinguishes the branch-indexed construction from the finite indexed ordinal. Check typeset proofs once this block is incorporated. |
| Bibliography | Sections 7.2–7.3, 10.45, 12.19, 16.53–16.53a and 16.240 supply the preceding arguments. The proof uses the pinned Mathlib countability theorem for injections. |
| Publication | The separate draft, ledger and audit are ready for manuscript integration. Pagination, format parity, exact-head CI and independent review remain open for this block. |

Next, incorporate Sections 16.257–16.264 and regenerate the four formats. For the source arguments, prove first-range admission for a specified enumeration or present an obstruction with its precise hypotheses. For literal output closure, control the chosen witnesses under enlargement of the roster. Keep the source-calculus premise in Section 16.27 explicit until it is proved for the intended application.
