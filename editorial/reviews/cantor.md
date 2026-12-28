# Cantor’s diagonal argument • independent reading

A second AI reader compared the German text, both translations and the page breaks in [the edition](../historical/cantor1891/edition.json) with the three images of the [printed article](https://uvasrg.github.io/docs/cantor-proof.pdf). No substantive discrepancy was found in the 38 aligned blocks. A separate comparison found identical sequences of inline and displayed formulas in German, English and Spanish, with 104 math spans per language.

| Printed page | Image and blocks | Checks |
| --- | --- | --- |
| 75 | 1, right · C75.01–06 | The article starts below Wiltheiss’s closing equations. The definition of E runs into the next page. |
| 76 | 2, left · C76.01–20 | The three sample rows have diagonal m, w, m. The missing row starts w, m, w. Both subscripts become μ in the contradiction. The final sentence continues onto page 77. |
| 77 | 2, right · C77.01–09 | Both interval endpoints are included. The scan resolves a misleading OCR reading of strict inequalities. The parameter z selects a function and x evaluates it. The last sentence continues onto page 78. |
| 78 | 3, left · C78.01–03 | The argument ends before Meyer’s title page. The historical discussion of all cardinalities is distinct from the diagonal argument. |

Both translations preserve Cantor’s qualification concerning the earlier proof, the quantifier over arbitrary lists and the distinction between a single-valued function and a bijection. The page 76 indices are positive, as the editorial note explains.

## Formal scope

The ten [records](../historical/cantor1891/results.json) match two definitions and eight theorem declarations in [the Lean source](../historical/cantor1891/Diagonal.lean).

- Page 76 corresponds to `missing`, `differentAt`, `omitted` and `sequence`. Lean starts the list at zero. Cantor’s E₀ is the omitted function, separate from every indexed row.
- Page 77 corresponds to `notSurjective`, `point`, `pointInjective`, `noEncoding` and `strictGrowth`. Lean writes `rows z x` for φ(x,z). Decoding by classical choice is a modern extension. Strict growth alone leaves room for intermediate cardinalities.
- `oneLetter` is a modern exercise linked to page 76. The nonempty-domain assumption is essential since there is exactly one function from the empty domain to a singleton.

As a finite check, for each square Boolean array of order 0 through 4, complement each diagonal entry and compare the resulting tuple with every row. All 66,067 arrays passed. This reading did not run Lean, validate the journal imprint independently, or certify the page 78 historical claims as modern set theory. No human review is implied.
