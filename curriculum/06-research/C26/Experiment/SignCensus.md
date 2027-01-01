# Chapter 58 finite census

The integral model in [SignCensus.lean](SignCensus.lean) enumerates all
sixteen strings of four signs. Opposite strings remain separate outcomes.
The reading is the squared norm plus the squared dot product with
(3, 2, 1, 0). The histogram has four occurrences each of 40, 20, 8 and 4.
The sum is 288 and the sum of squared deviations from 18 is 3136.
Deflating the first coordinate gives eight occurrences each of 14 and 22.
The aligned reading is 18 for all sixteen strings.

Run `python3 curriculum/06-research/C26/Experiment/check_sign_census.py`
with the repository's Lean toolchain. The check compiles the declarations
and checks the reported axioms against the standard Lean foundations.
It runs in the books build.

This verifies the finite integer census and its moments. The connection to
the real Euclidean-space expressions in Chapter 58 and the Gaussian
invariance argument remain separate obligations in the book's audit.
The census alone does not establish completion of C26.
