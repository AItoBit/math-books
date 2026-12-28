# A1 review of elimination and rank–nullity

**Scope.** An independent AI reading compared all 28 numbered items in chapters 4 and 17 with their 30 declarations in [the manuscript](../../MathBooks/LinearAlgebra.lean). The [existing index](../../Year%201/Semester%201/linear-algebra/verification.json) agrees on names, lines, roles, numbers and both auxiliary declarations. The manuscript SHA-256 is `236149c98a2a2cedcf2af34ebada93eea9b153b8fa6fe3fed74f765fef0e4d56`. This review concerns the printed arguments and the scope of the Lean statements. It did not run Lean or assess the other 118 chapters.

## Changes recommended before release

1. **Qualify the dimension claim at line 4792.** Write “A proper subspace of a finite-dimensional space has strictly smaller dimension.” Only the domain was assumed finite at line 4790. For the sequence space in line 5200, shifting right identifies the whole space with its proper subspace of sequences starting in zero. The dimension argument for equal finite dimensions remains valid.
2. **Connect Exercise 17.1 to Theorem 17.2.** `f17FiveByEight` at 4951 yields nullity four. For the actual parameterization, choose a solution and specialize `fiveByEightFiber` at 4877 with rank four. The same matrix can have an empty fiber at a different target.
3. **Specify the scalars in Exercise 17.4.** The argument at 4991–4998 works over any field. `f17End` at 5001 quantifies over real spaces. Either specify “real” or generalize the formal scalar type to a field.
4. **Expose the affine line in Theorem 17.4.** The proof of `lineOfSolutions` at 5066 constructs the required affine line. Its type at 5054–5055 exposes only an injection into the fiber. For the zero map, the parabola (t, t², 0, …, 0) also satisfies that predicate. State the existence of a nonzero kernel vector d and the injectivity of t ↦ p + td to retain the geometry.

## Statement concordance

The numbers below denote starting lines in the Lean manuscript. Two entries for one item indicate complementary results.

| Item | Declaration and line | Assessment |
| --- | --- | --- |
| Exercises 4.1, 4.3, 4.4 | `warmup4` 1109, `f04Reverse` 1220, `f04Scale` 1233 | The real warm-up and both field identities agree. Scaling needs a nonzero multiplier. |
| Examples 4.1, 4.2 | `f04Intersection` 1131, `threeRowEquivalence` 1185 | Substitution gives the original totals. Both implications are present. |
| Theorems 4.1, 4.2 | `rowReplace` 1151, `pivotDichotomy` 1166 | The retained residual is explicit. The real pointwise equivalence gives uniqueness for b ≠ 1 and allows arbitrary y exactly when b = 1 and c = a. |
| Exercises 4.2, 4.5, 4.6 | `f04Solve` 1208, `f04Replace` 1246, `transfer4` 1264 | Correct over the reals. The solution gives the row operation for 4.2 and Lean certifies the final equivalence. |
| Examples 17.1, 17.2 | `f17Onto` 4808, `f17Kernel` 4813, `translatedKernelFiber` 4928 | The two parameterizations use opposite generators of the same line. |
| Theorem 17.1, Lemmas 17.1–17.2 | `rankNullity` 4838, `invisibleDirections` 4854, `rankBoundInput` 5037 | Only the domain needs finite dimension for the identity. The real five-output bound uses the codomain dimension. |
| Theorems 17.2–17.3 | `fiveByEightFiber` 4877, `fiveByEightCount` 4906, `fiveByEightOutside` 4913 | Translation and kernel coordinates give a bijection of sets. The two counting cases distinguish attainable and unattainable targets. |
| Exercises 17.1–17.4 | `f17FiveByEight` 4951, `f17Rank` 4968, `f17Impossible` 4984, `f17End` 5001 | Rank four and failure of injectivity follow by the stated dimension bounds. See recommendations 2 and 3. |
| Theorem 17.4, Example 17.3 | `lineOfSolutions` 5054, `fiveFromEight` 5084 | See recommendation 4. Six outputs at rank five still give nullity three. |
| Exercises 17.5–17.6 | `noPlaneInjection` 5101, `flatSensor` 5119 | Dimension rules out the injection. The equivalence exhibits the condition b = 0 and both free parameters. |
| Lemma 17.3, Theorem 17.5, Example 17.4 | `nonemptyFiberKernel` 5143, `finiteFiberCount` 5165, `binaryFiberCount` 5187 | The translation works in arbitrary dimension. The count uses a finite field and an attained value T(p). The empty coordinate tuple gives one solution at full input rank. |

## Reproducible boundary checks

- For every a, b, c, x, y in the integers from −3 through 3, compare the two equations with the right side of `pivotDichotomy` using exact fractions. All 16,807 comparisons agreed.
- For primes 2, 3, 5 and 7, enumerate all triples of residuals and multipliers modulo the prime. Replacement, reversal and scaling by every nonzero multiplier agreed. The real convention at line 107 matters for Exercise 4.2. In characteristic two both equations reduce to y = 0, with x free.
- For each r from 0 through 5, map all 256 binary eight-tuples to their first r entries followed by 5 − r zeros. The counts per attained target were respectively 256, 128, 64, 32, 16 and 8. At rank four, exactly 16 of the 32 targets have empty fibers.
