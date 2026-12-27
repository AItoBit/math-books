# Year 2 proof index

Lean checks **329 named statements** in these six courses. Select a declaration to read its exact hypotheses and proof. Each lesson states the domain of the result. A finite calculation or a result over rational numbers has only the scope specified there.

Run `python tools/year2.py` from the project root. This builds the modules, checks the statement and solution labels, queries `#print axioms` and compares this index with the sources. The table records the transitive foundational dependencies reported by Lean. The check does not assess the English prose or any other collection of exercises.

Toolchain · `leanprover/lean4:v4.36.0`

## Analysis on Manifolds

43 proofs · SHA-256 of UTF-8 source with LF endings `83b2a5721dbeb245bdabcbe940a3ef8b8d0bdcdb4537bef882a8502e9c385b62`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`chartSeparates`](MathBooks/Manifolds.lean#L60) | none |
| 1 | Theorem | [`transitionLaw`](MathBooks/Manifolds.lean#L73) | none |
| 1 | Exercise | [`roundTrip`](MathBooks/Manifolds.lean#L88) | none |
| 2 | Lemma | [`constantContinuous`](MathBooks/Manifolds.lean#L125) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`continuousComposite`](MathBooks/Manifolds.lean#L142) | none |
| 2 | Workshop | [`continuousTransition`](MathBooks/Manifolds.lean#L158) | none |
| 3 | Example | [`affineDerivative`](MathBooks/Manifolds.lean#L193) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`squareDerivative`](MathBooks/Manifolds.lean#L209) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`rightError`](MathBooks/Manifolds.lean#L228) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`increment`](MathBooks/Manifolds.lean#L274) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`graphDerivative`](MathBooks/Manifolds.lean#L289) | Classical.choice, Quot.sound, propext |
| 4 | Exercise | [`tangentSlope`](MathBooks/Manifolds.lean#L308) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`inversePair`](MathBooks/Manifolds.lean#L336) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`parametrization`](MathBooks/Manifolds.lean#L356) | Classical.choice, Quot.sound, propext |
| 5 | Workshop | [`parameterUnique`](MathBooks/Manifolds.lean#L378) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`reverseArea`](MathBooks/Manifolds.lean#L409) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`jacobian`](MathBooks/Manifolds.lean#L423) | Classical.choice, Quot.sound, propext |
| 6 | Exercise | [`shear`](MathBooks/Manifolds.lean#L438) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`evaluation`](MathBooks/Manifolds.lean#L473) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`pullWedge`](MathBooks/Manifolds.lean#L486) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`wedgeArea`](MathBooks/Manifolds.lean#L500) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`reverseDifference`](MathBooks/Manifolds.lean#L533) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`twiceZero`](MathBooks/Manifolds.lean#L546) | Classical.choice, Quot.sound, propext |
| 8 | Exercise | [`gauge`](MathBooks/Manifolds.lean#L561) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`fundamental`](MathBooks/Manifolds.lean#L604) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`fanStokes`](MathBooks/Manifolds.lean#L622) | Classical.choice, Quot.sound, propext |
| 9 | Workshop | [`closedStokes`](MathBooks/Manifolds.lean#L640) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`potential`](MathBooks/Manifolds.lean#L667) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`potentialUnique`](MathBooks/Manifolds.lean#L683) | Classical.choice, Quot.sound, propext |
| 10 | Example | [`triangleArea`](MathBooks/Manifolds.lean#L703) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`areaObstruction`](MathBooks/Manifolds.lean#L718) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`budget`](MathBooks/Manifolds.lean#L758) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`fineExists`](MathBooks/Manifolds.lean#L783) | Classical.choice, Quot.sound, propext |
| 11 | Exercise | [`loosen`](MathBooks/Manifolds.lean#L803) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`constantSum`](MathBooks/Manifolds.lean#L844) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`constantIntegral`](MathBooks/Manifolds.lean#L865) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`addSums`](MathBooks/Manifolds.lean#L885) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`cellEstimate`](MathBooks/Manifolds.lean#L915) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`sumEstimate`](MathBooks/Manifolds.lean#L933) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`twiceIntegral`](MathBooks/Manifolds.lean#L959) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`commonScale`](MathBooks/Manifolds.lean#L991) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`integralUnique`](MathBooks/Manifolds.lean#L1006) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`integralAdd`](MathBooks/Manifolds.lean#L1036) | Classical.choice, Quot.sound, propext |

## Abstract Algebra

109 proofs · SHA-256 of UTF-8 source with LF endings `e8086e966f4911f480d6d504bdc2dbae57e0ea735b2ea837adaa6b238b927a1b`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`undo`](MathBooks/AbstractAlgebra.lean#L56) | none |
| 1 | Theorem | [`cancelL`](MathBooks/AbstractAlgebra.lean#L66) | none |
| 1 | Exercise | [`idempotent`](MathBooks/AbstractAlgebra.lean#L79) | none |
| 1 | Example | [`flipTwice`](MathBooks/AbstractAlgebra.lean#L113) | none |
| 1 | Exercise | [`solveLeft`](MathBooks/AbstractAlgebra.lean#L125) | none |
| 2 | Lemma | [`inverseUnique`](MathBooks/AbstractAlgebra.lean#L146) | none |
| 2 | Theorem | [`reverseProduct`](MathBooks/AbstractAlgebra.lean#L157) | none |
| 2 | Workshop | [`involutionsCommute`](MathBooks/AbstractAlgebra.lean#L172) | none |
| 2 | Example | [`switchCommutes`](MathBooks/AbstractAlgebra.lean#L186) | none |
| 2 | Exercise | [`cancelR`](MathBooks/AbstractAlgebra.lean#L199) | none |
| 2 | Example | [`swapOrder`](MathBooks/AbstractAlgebra.lean#L234) | none |
| 3 | Lemma | [`inverseTwice`](MathBooks/AbstractAlgebra.lean#L270) | none |
| 3 | Theorem | [`subgroupTest`](MathBooks/AbstractAlgebra.lean#L281) | none |
| 3 | Exercise | [`intersection`](MathBooks/AbstractAlgebra.lean#L305) | none |
| 3 | Example | [`emptyTest`](MathBooks/AbstractAlgebra.lean#L320) | none |
| 3 | Exercise | [`testConverse`](MathBooks/AbstractAlgebra.lean#L335) | none |
| 4 | Lemma | [`mapUnit`](MathBooks/AbstractAlgebra.lean#L364) | none |
| 4 | Theorem | [`mapInverse`](MathBooks/AbstractAlgebra.lean#L375) | none |
| 4 | Exercise | [`kernel`](MathBooks/AbstractAlgebra.lean#L390) | none |
| 4 | Theorem | [`kernelNormal`](MathBooks/AbstractAlgebra.lean#L410) | none |
| 4 | Example | [`darkCircuit`](MathBooks/AbstractAlgebra.lean#L424) | none |
| 4 | Example | [`clockReduction`](MathBooks/AbstractAlgebra.lean#L447) | Classical.choice, Quot.sound, propext |
| 4 | Exercise | [`invisibleFactor`](MathBooks/AbstractAlgebra.lean#L464) | none |
| 5 | Theorem | [`fibre`](MathBooks/AbstractAlgebra.lean#L487) | none |
| 5 | Theorem | [`coset`](MathBooks/AbstractAlgebra.lean#L506) | none |
| 5 | Workshop | [`injectivity`](MathBooks/AbstractAlgebra.lean#L526) | none |
| 5 | Exercise | [`commonFibre`](MathBooks/AbstractAlgebra.lean#L546) | none |
| 5 | Example | [`highlightedFibre`](MathBooks/AbstractAlgebra.lean#L559) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`evaluation`](MathBooks/AbstractAlgebra.lean#L596) | none |
| 6 | Theorem | [`faithful`](MathBooks/AbstractAlgebra.lean#L606) | Quot.sound |
| 6 | Exercise | [`uniqueClass`](MathBooks/AbstractAlgebra.lean#L624) | Quot.sound |
| 6 | Lemma | [`descendOne`](MathBooks/AbstractAlgebra.lean#L681) | none |
| 6 | Lemma | [`descendMul`](MathBooks/AbstractAlgebra.lean#L690) | Quot.sound |
| 6 | Lemma | [`descendInv`](MathBooks/AbstractAlgebra.lean#L704) | Quot.sound |
| 6 | Lemma | [`imageSubgroup`](MathBooks/AbstractAlgebra.lean#L751) | none |
| 6 | Theorem | [`firstIsomorphism`](MathBooks/AbstractAlgebra.lean#L770) | Quot.sound, propext |
| 6 | Workshop | [`changeBoth`](MathBooks/AbstractAlgebra.lean#L793) | Quot.sound |
| 7 | Lemma | [`undoMove`](MathBooks/AbstractAlgebra.lean#L824) | none |
| 7 | Theorem | [`stabilizer`](MathBooks/AbstractAlgebra.lean#L835) | none |
| 7 | Workshop | [`transport`](MathBooks/AbstractAlgebra.lean#L858) | none |
| 7 | Theorem | [`orbitFibre`](MathBooks/AbstractAlgebra.lean#L881) | none |
| 7 | Exercise | [`transportedSwap`](MathBooks/AbstractAlgebra.lean#L909) | none |
| 8 | Example | [`principal`](MathBooks/AbstractAlgebra.lean#L943) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`containment`](MathBooks/AbstractAlgebra.lean#L960) | Classical.choice, Quot.sound, propext |
| 8 | Exercise | [`combination`](MathBooks/AbstractAlgebra.lean#L977) | Classical.choice, Quot.sound, propext |
| 8 | Example | [`strictSix`](MathBooks/AbstractAlgebra.lean#L991) | Classical.choice, Quot.sound, propext |
| 8 | Exercise | [`extremeIdeals`](MathBooks/AbstractAlgebra.lean#L1007) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`leastWitness`](MathBooks/AbstractAlgebra.lean#L1029) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`leastDivides`](MathBooks/AbstractAlgebra.lean#L1050) | Quot.sound, propext |
| 8 | Theorem | [`everyIdeal`](MathBooks/AbstractAlgebra.lean#L1078) | Classical.choice, Quot.sound, propext |
| 9 | Example | [`consecutive`](MathBooks/AbstractAlgebra.lean#L1130) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`removeCoprime`](MathBooks/AbstractAlgebra.lean#L1142) | Classical.choice, Quot.sound, propext |
| 9 | Workshop | [`simultaneous`](MathBooks/AbstractAlgebra.lean#L1165) | Classical.choice, Quot.sound, propext |
| 9 | Example | [`residueFourteen`](MathBooks/AbstractAlgebra.lean#L1185) | none |
| 9 | Theorem | [`simultaneousUnique`](MathBooks/AbstractAlgebra.lean#L1201) | Classical.choice, Quot.sound, propext |
| 9 | Exercise | [`repeatedModulus`](MathBooks/AbstractAlgebra.lean#L1224) | Quot.sound, propext |
| 10 | Example | [`twoRoots`](MathBooks/AbstractAlgebra.lean#L1254) | none |
| 10 | Theorem | [`differenceFactor`](MathBooks/AbstractAlgebra.lean#L1268) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`rootTest`](MathBooks/AbstractAlgebra.lean#L1290) | Classical.choice, Quot.sound, propext |
| 10 | Example | [`factored`](MathBooks/AbstractAlgebra.lean#L1306) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`atZero`](MathBooks/AbstractAlgebra.lean#L1320) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`conjugateProduct`](MathBooks/AbstractAlgebra.lean#L1357) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`normProduct`](MathBooks/AbstractAlgebra.lean#L1368) | Classical.choice, Quot.sound, propext |
| 11 | Workshop | [`rightInverse`](MathBooks/AbstractAlgebra.lean#L1383) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`squareBound`](MathBooks/AbstractAlgebra.lean#L1400) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`normZero`](MathBooks/AbstractAlgebra.lean#L1415) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`pairInverse`](MathBooks/AbstractAlgebra.lean#L1436) | Classical.choice, Quot.sound, propext |
| 11 | Example | [`fifths`](MathBooks/AbstractAlgebra.lean#L1451) | Classical.choice, Quot.sound, propext |
| 11 | Exercise | [`noZeroProducts`](MathBooks/AbstractAlgebra.lean#L1466) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`involution`](MathBooks/AbstractAlgebra.lean#L1491) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`conjugateTimes`](MathBooks/AbstractAlgebra.lean#L1502) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`fixedPoints`](MathBooks/AbstractAlgebra.lean#L1517) | Classical.choice, Quot.sound, propext |
| 12 | Example | [`mirror`](MathBooks/AbstractAlgebra.lean#L1534) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`mirrorInverse`](MathBooks/AbstractAlgebra.lean#L1548) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`imageTest`](MathBooks/AbstractAlgebra.lean#L1588) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`split`](MathBooks/AbstractAlgebra.lean#L1603) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`recover`](MathBooks/AbstractAlgebra.lean#L1621) | Classical.choice, Quot.sound, propext |
| 13 | Example | [`slantSplit`](MathBooks/AbstractAlgebra.lean#L1645) | Classical.choice, Quot.sound, propext |
| 13 | Exercise | [`commonVector`](MathBooks/AbstractAlgebra.lean#L1660) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`projectedRemainder`](MathBooks/AbstractAlgebra.lean#L1693) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`exactAtProjection`](MathBooks/AbstractAlgebra.lean#L1705) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`exactAtRemainder`](MathBooks/AbstractAlgebra.lean#L1725) | Classical.choice, Quot.sound, propext |
| 14 | Example | [`slantLine`](MathBooks/AbstractAlgebra.lean#L1746) | Classical.choice, Quot.sound, propext |
| 14 | Workshop | [`zeroComposite`](MathBooks/AbstractAlgebra.lean#L1766) | Quot.sound, propext |
| 15 | Lemma | [`crossedUnit`](MathBooks/AbstractAlgebra.lean#L1810) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`affineAction`](MathBooks/AbstractAlgebra.lean#L1825) | Classical.choice, Quot.sound, propext |
| 15 | Workshop | [`centred`](MathBooks/AbstractAlgebra.lean#L1849) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`multiplierNonzero`](MathBooks/AbstractAlgebra.lean#L1868) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`flipLine`](MathBooks/AbstractAlgebra.lean#L1904) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`reflectionCentre`](MathBooks/AbstractAlgebra.lean#L1922) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`compareTranslations`](MathBooks/AbstractAlgebra.lean#L1951) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`vanishing`](MathBooks/AbstractAlgebra.lean#L1968) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`uniqueCentre`](MathBooks/AbstractAlgebra.lean#L1993) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`sameClassLaws`](MathBooks/AbstractAlgebra.lean#L2023) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`singleClass`](MathBooks/AbstractAlgebra.lean#L2044) | Classical.choice, Quot.sound, propext |
| 16 | Workshop | [`movingOrigin`](MathBooks/AbstractAlgebra.lean#L2090) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`traceSwap`](MathBooks/AbstractAlgebra.lean#L2151) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`classFunction`](MathBooks/AbstractAlgebra.lean#L2165) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`kernelTest`](MathBooks/AbstractAlgebra.lean#L2182) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`matrixInverse`](MathBooks/AbstractAlgebra.lean#L2202) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`matrixAssoc`](MathBooks/AbstractAlgebra.lean#L2218) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`traceCoordinates`](MathBooks/AbstractAlgebra.lean#L2238) | Classical.choice, Quot.sound, propext |
| 17 | Workshop | [`traceTwoOutsideKernel`](MathBooks/AbstractAlgebra.lean#L2266) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`detProduct`](MathBooks/AbstractAlgebra.lean#L2300) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`determinantLaw`](MathBooks/AbstractAlgebra.lean#L2313) | Classical.choice, Quot.sound, propext |
| 18 | Workshop | [`recoverDeterminant`](MathBooks/AbstractAlgebra.lean#L2335) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`turnCheck`](MathBooks/AbstractAlgebra.lean#L2354) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`determinantNonzero`](MathBooks/AbstractAlgebra.lean#L2368) | Classical.choice, Quot.sound, propext |
| 18 | Workshop | [`sameMeasurements`](MathBooks/AbstractAlgebra.lean#L2387) | Classical.choice, Quot.sound, propext |

## Probability

49 proofs · SHA-256 of UTF-8 source with LF endings `84ec029f6d02c50b2c022fae97b496ace176fec24b585d0f09ab74b198380e2f`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`totalAdd`](MathBooks/FiniteProbability.lean#L56) | Classical.choice, Quot.sound, propext |
| 1 | Lemma | [`totalScale`](MathBooks/FiniteProbability.lean#L74) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`totalMono`](MathBooks/FiniteProbability.lean#L95) | Classical.choice, Quot.sound, propext |
| 2 | Lemma | [`meanConstant`](MathBooks/FiniteProbability.lean#L139) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`bounds`](MathBooks/FiniteProbability.lean#L152) | Classical.choice, Quot.sound, propext |
| 2 | Example | [`switchMass`](MathBooks/FiniteProbability.lean#L173) | Classical.choice, Quot.sound, propext |
| 2 | Exercise | [`switchPayoff`](MathBooks/FiniteProbability.lean#L190) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`complement`](MathBooks/FiniteProbability.lean#L215) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`inclusionExclusion`](MathBooks/FiniteProbability.lean#L232) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`unionBound`](MathBooks/FiniteProbability.lean#L250) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`productRule`](MathBooks/FiniteProbability.lean#L280) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`bayes`](MathBooks/FiniteProbability.lean#L294) | Classical.choice, Quot.sound, propext |
| 4 | Workshop | [`totalProbability`](MathBooks/FiniteProbability.lean#L312) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`symmetry`](MathBooks/FiniteProbability.lean#L346) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`unchanged`](MathBooks/FiniteProbability.lean#L362) | Classical.choice, Quot.sound, propext |
| 5 | Exercise | [`independentSelf`](MathBooks/FiniteProbability.lean#L384) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`transfer`](MathBooks/FiniteProbability.lean#L425) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`pushMass`](MathBooks/FiniteProbability.lean#L442) | Classical.choice, Quot.sound, propext |
| 6 | Exercise | [`preimage`](MathBooks/FiniteProbability.lean#L461) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`expandCost`](MathBooks/FiniteProbability.lean#L491) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`varianceFormula`](MathBooks/FiniteProbability.lean#L512) | Classical.choice, Quot.sound, propext |
| 7 | Workshop | [`bestPrediction`](MathBooks/FiniteProbability.lean#L530) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`covarianceSymm`](MathBooks/FiniteProbability.lean#L563) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`varianceSum`](MathBooks/FiniteProbability.lean#L579) | Classical.choice, Quot.sound, propext |
| 8 | Exercise | [`independentCount`](MathBooks/FiniteProbability.lean#L602) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`block`](MathBooks/FiniteProbability.lean#L638) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`tower`](MathBooks/FiniteProbability.lean#L651) | Classical.choice, Quot.sound, propext |
| 9 | Workshop | [`equalBlocks`](MathBooks/FiniteProbability.lean#L672) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`indicatorBound`](MathBooks/FiniteProbability.lean#L700) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`markov`](MathBooks/FiniteProbability.lean#L717) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`sharpBound`](MathBooks/FiniteProbability.lean#L736) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`squareNonnegative`](MathBooks/FiniteProbability.lean#L764) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`chebyshev`](MathBooks/FiniteProbability.lean#L780) | Classical.choice, Quot.sound, propext |
| 11 | Workshop | [`zeroSpread`](MathBooks/FiniteProbability.lean#L798) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`sumMean`](MathBooks/FiniteProbability.lean#L837) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`sumVariance`](MathBooks/FiniteProbability.lean#L859) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`sampleBound`](MathBooks/FiniteProbability.lean#L884) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`dropMass`](MathBooks/FiniteProbability.lean#L928) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`finiteWaiting`](MathBooks/FiniteProbability.lean#L942) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`memoryless`](MathBooks/FiniteProbability.lean#L961) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`validStep`](MathBooks/FiniteProbability.lean#L995) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`balance`](MathBooks/FiniteProbability.lean#L1017) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`stepDifference`](MathBooks/FiniteProbability.lean#L1032) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`validRatio`](MathBooks/FiniteProbability.lean#L1062) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`targetStationary`](MathBooks/FiniteProbability.lean#L1086) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`uniqueStationary`](MathBooks/FiniteProbability.lean#L1104) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`alternating`](MathBooks/FiniteProbability.lean#L1121) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`evenOddMass`](MathBooks/FiniteProbability.lean#L1143) | Classical.choice, Quot.sound, propext |
| 15 | Workshop | [`flipHasNoLimit`](MathBooks/FiniteProbability.lean#L1169) | Classical.choice, Quot.sound, propext |

## Complex Analysis

42 proofs · SHA-256 of UTF-8 source with LF endings `f1cc987a6d389f8ae67f493cd8d793d05ffd10c761835670b8c2fc19bca6103b`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`conjugateProduct`](MathBooks/ComplexPlane.lean#L60) | Classical.choice, Quot.sound, propext |
| 1 | Theorem | [`productNorm`](MathBooks/ComplexPlane.lean#L72) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`parallelogram`](MathBooks/ComplexPlane.lean#L87) | Classical.choice, Quot.sound, propext |
| 2 | Example | [`imaginaryUnit`](MathBooks/ComplexPlane.lean#L117) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`scaleDot`](MathBooks/ComplexPlane.lean#L133) | Classical.choice, Quot.sound, propext |
| 2 | Exercise | [`scaleArea`](MathBooks/ComplexPlane.lean#L148) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`crMultiplier`](MathBooks/ComplexPlane.lean#L178) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`commuteTurn`](MathBooks/ComplexPlane.lean#L192) | Classical.choice, Quot.sound, propext |
| 3 | Workshop | [`noConjugateMultiplier`](MathBooks/ComplexPlane.lean#L213) | Classical.choice, Quot.sound, propext |
| 4 | Example | [`affine`](MathBooks/ComplexPlane.lean#L252) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`square`](MathBooks/ComplexPlane.lean#L272) | Classical.choice, Quot.sound, propext |
| 4 | Exercise | [`translate`](MathBooks/ComplexPlane.lean#L295) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`horizontal`](MathBooks/ComplexPlane.lean#L325) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`vertical`](MathBooks/ComplexPlane.lean#L342) | Classical.choice, Quot.sound, propext |
| 5 | Workshop | [`conjugationNowhere`](MathBooks/ComplexPlane.lean#L362) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`edgePrimitive`](MathBooks/ComplexPlane.lean#L410) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`primitive`](MathBooks/ComplexPlane.lean#L424) | Classical.choice, Quot.sound, propext |
| 6 | Exercise | [`closedIntegral`](MathBooks/ComplexPlane.lean#L443) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`zeroResidue`](MathBooks/ComplexPlane.lean#L476) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`primitiveCriterion`](MathBooks/ComplexPlane.lean#L492) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`simplePole`](MathBooks/ComplexPlane.lean#L520) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`frequencyPair`](MathBooks/ComplexPlane.lean#L553) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`parsevalFour`](MathBooks/ComplexPlane.lean#L567) | Classical.choice, Quot.sound, propext |
| 8 | Workshop | [`shiftFour`](MathBooks/ComplexPlane.lean#L585) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`crossDifference`](MathBooks/ComplexPlane.lean#L616) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`fractionalInjective`](MathBooks/ComplexPlane.lean#L630) | Classical.choice, Quot.sound, propext |
| 9 | Exercise | [`realPole`](MathBooks/ComplexPlane.lean#L656) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`distanceGap`](MathBooks/ComplexPlane.lean#L687) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`discTest`](MathBooks/ComplexPlane.lean#L704) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`cayleyCenter`](MathBooks/ComplexPlane.lean#L731) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`oppositePeriod`](MathBooks/ComplexPlane.lean#L764) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`differencePeriod`](MathBooks/ComplexPlane.lean#L782) | Classical.choice, Quot.sound, propext |
| 11 | Workshop | [`allPeriods`](MathBooks/ComplexPlane.lean#L800) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`lengthNonnegative`](MathBooks/ComplexPlane.lean#L830) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`reciprocalLaw`](MathBooks/ComplexPlane.lean#L853) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`denominatorPositive`](MathBooks/ComplexPlane.lean#L874) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`decayStep`](MathBooks/ComplexPlane.lean#L913) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`powerBound`](MathBooks/ComplexPlane.lean#L929) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`uniformDecay`](MathBooks/ComplexPlane.lean#L959) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`geometricIdentity`](MathBooks/ComplexPlane.lean#L1003) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`geometricError`](MathBooks/ComplexPlane.lean#L1023) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`geometricLimit`](MathBooks/ComplexPlane.lean#L1049) | Classical.choice, Quot.sound, propext |

## Numerical Linear Algebra

47 proofs · SHA-256 of UTF-8 source with LF endings `2fffefd0d125acfc3a5870735db98df93293c75f88687189388657c5ef02ae1e`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`squareNonneg`](MathBooks/NumericalLinearAlgebra.lean#L47) | Classical.choice, Quot.sound, propext |
| 1 | Theorem | [`areaIdentity`](MathBooks/NumericalLinearAlgebra.lean#L63) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`cauchyWithEquality`](MathBooks/NumericalLinearAlgebra.lean#L79) | Classical.choice, Quot.sound, propext |
| 2 | Lemma | [`coordsEnergy`](MathBooks/NumericalLinearAlgebra.lean#L112) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`inverseFrames`](MathBooks/NumericalLinearAlgebra.lean#L125) | Classical.choice, Quot.sound, propext |
| 2 | Example | [`threeFourFive`](MathBooks/NumericalLinearAlgebra.lean#L137) | Classical.choice, Quot.sound, propext |
| 2 | Workshop | [`onAxis`](MathBooks/NumericalLinearAlgebra.lean#L152) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`normalEquation`](MathBooks/NumericalLinearAlgebra.lean#L182) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`fitGap`](MathBooks/NumericalLinearAlgebra.lean#L196) | Classical.choice, Quot.sound, propext |
| 3 | Example | [`pictureFit`](MathBooks/NumericalLinearAlgebra.lean#L210) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`uniqueFit`](MathBooks/NumericalLinearAlgebra.lean#L228) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`flipNormal`](MathBooks/NumericalLinearAlgebra.lean#L256) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`mirrorEnergy`](MathBooks/NumericalLinearAlgebra.lean#L269) | Classical.choice, Quot.sound, propext |
| 4 | Workshop | [`mirrorTwice`](MathBooks/NumericalLinearAlgebra.lean#L288) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`triangularize`](MathBooks/NumericalLinearAlgebra.lean#L321) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`qrAction`](MathBooks/NumericalLinearAlgebra.lean#L333) | Classical.choice, Quot.sound, propext |
| 5 | Exercise | [`zeroPivot`](MathBooks/NumericalLinearAlgebra.lean#L348) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`gainGap`](MathBooks/NumericalLinearAlgebra.lean#L382) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`gainBound`](MathBooks/NumericalLinearAlgebra.lean#L396) | Classical.choice, Quot.sound, propext |
| 6 | Workshop | [`sharpGain`](MathBooks/NumericalLinearAlgebra.lean#L417) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`errorTransport`](MathBooks/NumericalLinearAlgebra.lean#L450) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`smallAxisBound`](MathBooks/NumericalLinearAlgebra.lean#L464) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`hiddenError`](MathBooks/NumericalLinearAlgebra.lean#L480) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`productInterval`](MathBooks/NumericalLinearAlgebra.lean#L510) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`twoStepError`](MathBooks/NumericalLinearAlgebra.lean#L529) | Classical.choice, Quot.sound, propext |
| 8 | Workshop | [`oppositeErrors`](MathBooks/NumericalLinearAlgebra.lean#L546) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`rowReduction`](MathBooks/NumericalLinearAlgebra.lean#L574) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`backSubstitute`](MathBooks/NumericalLinearAlgebra.lean#L593) | Classical.choice, Quot.sound, propext |
| 9 | Exercise | [`pivotTest`](MathBooks/NumericalLinearAlgebra.lean#L612) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`moveAcross`](MathBooks/NumericalLinearAlgebra.lean#L643) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`distinctOrthogonal`](MathBooks/NumericalLinearAlgebra.lean#L658) | Classical.choice, Quot.sound, propext |
| 10 | Workshop | [`repeatedEigenvalue`](MathBooks/NumericalLinearAlgebra.lean#L677) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`powerFormula`](MathBooks/NumericalLinearAlgebra.lean#L710) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`powerDecrease`](MathBooks/NumericalLinearAlgebra.lean#L735) | Classical.choice, Quot.sound, propext |
| 11 | Exercise | [`missedAxis`](MathBooks/NumericalLinearAlgebra.lean#L757) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`halfStep`](MathBooks/NumericalLinearAlgebra.lean#L793) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`richardsonRate`](MathBooks/NumericalLinearAlgebra.lean#L807) | Classical.choice, Quot.sound, propext |
| 12 | Workshop | [`residualCertificate`](MathBooks/NumericalLinearAlgebra.lean#L830) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`radiusStep`](MathBooks/NumericalLinearAlgebra.lean#L861) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`noiseBound`](MathBooks/NumericalLinearAlgebra.lean#L877) | Classical.choice, Quot.sound, propext |
| 13 | Exercise | [`sharpNoise`](MathBooks/NumericalLinearAlgebra.lean#L901) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`lineGap`](MathBooks/NumericalLinearAlgebra.lean#L930) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`bestStep`](MathBooks/NumericalLinearAlgebra.lean#L946) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`flatDescent`](MathBooks/NumericalLinearAlgebra.lean#L964) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`separateCost`](MathBooks/NumericalLinearAlgebra.lean#L997) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`twoSearches`](MathBooks/NumericalLinearAlgebra.lean#L1015) | Classical.choice, Quot.sound, propext |
| 15 | Workshop | [`skewAxes`](MathBooks/NumericalLinearAlgebra.lean#L1043) | Classical.choice, Quot.sound, propext |

## Linear Optimization

39 proofs · SHA-256 of UTF-8 source with LF endings `c683e50e7454dbf336b863e008a5bc5489c21b1948ee11ff7d7b790dfc7f2bc0`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Example | [`plantCandidate`](MathBooks/LinearOptimization.lean#L48) | Classical.choice, Quot.sound, propext |
| 1 | Theorem | [`plantBound`](MathBooks/LinearOptimization.lean#L60) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`plantUnique`](MathBooks/LinearOptimization.lean#L75) | Classical.choice, Quot.sound, propext |
| 2 | Lemma | [`radiusBound`](MathBooks/LinearOptimization.lean#L104) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`midpointOptimal`](MathBooks/LinearOptimization.lean#L116) | Classical.choice, Quot.sound, propext |
| 2 | Workshop | [`midpointUnique`](MathBooks/LinearOptimization.lean#L136) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`crossBounds`](MathBooks/LinearOptimization.lean#L162) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`eliminate`](MathBooks/LinearOptimization.lean#L174) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`projectedInterval`](MathBooks/LinearOptimization.lean#L196) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`mixedLoad`](MathBooks/LinearOptimization.lean#L235) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`feasibleSegment`](MathBooks/LinearOptimization.lean#L249) | Classical.choice, Quot.sound, propext |
| 4 | Workshop | [`extrapolationFails`](MathBooks/LinearOptimization.lean#L269) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`tightAverage`](MathBooks/LinearOptimization.lean#L295) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`faceEndpoints`](MathBooks/LinearOptimization.lean#L308) | Classical.choice, Quot.sound, propext |
| 5 | Exercise | [`plantVertex`](MathBooks/LinearOptimization.lean#L327) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`feasibleRay`](MathBooks/LinearOptimization.lean#L358) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`unboundedProfit`](MathBooks/LinearOptimization.lean#L377) | Classical.choice, Quot.sound, propext |
| 6 | Workshop | [`missingCap`](MathBooks/LinearOptimization.lean#L407) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`columnTotals`](MathBooks/LinearOptimization.lean#L450) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`weightedBound`](MathBooks/LinearOptimization.lean#L470) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`weakDuality`](MathBooks/LinearOptimization.lean#L493) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`farkasExclusion`](MathBooks/LinearOptimization.lean#L523) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`feasibleExclusion`](MathBooks/LinearOptimization.lean#L539) | Classical.choice, Quot.sound, propext |
| 8 | Workshop | [`impossibleContract`](MathBooks/LinearOptimization.lean#L557) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`rowEquality`](MathBooks/LinearOptimization.lean#L589) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`complementary`](MathBooks/LinearOptimization.lean#L605) | Classical.choice, Quot.sound, propext |
| 9 | Exercise | [`certifyOptimal`](MathBooks/LinearOptimization.lean#L631) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`firstPivot`](MathBooks/LinearOptimization.lean#L665) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`secondPivot`](MathBooks/LinearOptimization.lean#L679) | Classical.choice, Quot.sound, propext |
| 10 | Workshop | [`finalDictionary`](MathBooks/LinearOptimization.lean#L695) | Classical.choice, Quot.sound, propext |
| 11 | Example | [`scarce`](MathBooks/LinearOptimization.lean#L730) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`intermediate`](MathBooks/LinearOptimization.lean#L748) | Classical.choice, Quot.sound, propext |
| 11 | Exercise | [`saturated`](MathBooks/LinearOptimization.lean#L767) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`protectLong`](MathBooks/LinearOptimization.lean#L799) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`endpointTest`](MathBooks/LinearOptimization.lean#L815) | Classical.choice, Quot.sound, propext |
| 12 | Workshop | [`nominalFails`](MathBooks/LinearOptimization.lean#L837) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`biasProduct`](MathBooks/LinearOptimization.lean#L867) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`fairSaddle`](MathBooks/LinearOptimization.lean#L880) | Classical.choice, Quot.sound, propext |
| 13 | Exercise | [`uniqueGuarantee`](MathBooks/LinearOptimization.lean#L894) | Classical.choice, Quot.sound, propext |
