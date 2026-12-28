# Year 2 proof index

Lean checks **653 named statements** in these six courses. Select a declaration to read its exact hypotheses and proof. Each lesson states the domain of the result. A finite calculation or a result over rational numbers has only the scope specified there.

Run `python tools/year2.py` from the project root. This builds the modules, checks the statement and solution labels, queries `#print axioms` and compares this index with the sources. The table records the transitive foundational dependencies reported by Lean. The check does not assess the English prose or any other collection of exercises.

Toolchain · `leanprover/lean4:v4.36.0`

## Analysis on Manifolds

232 proofs · SHA-256 of UTF-8 source with LF endings `baf8ba0d392442913c7068eb212751c5ef4ee178663ba3017c93a8f43653cf86`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`chartSeparates`](MathBooks/Manifolds.lean#L92) | none |
| 1 | Theorem | [`transitionLaw`](MathBooks/Manifolds.lean#L105) | none |
| 1 | Exercise | [`roundTrip`](MathBooks/Manifolds.lean#L120) | none |
| 2 | Lemma | [`constantContinuous`](MathBooks/Manifolds.lean#L163) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`continuousComposite`](MathBooks/Manifolds.lean#L180) | none |
| 2 | Workshop | [`continuousTransition`](MathBooks/Manifolds.lean#L196) | none |
| 3 | Example | [`affineDerivative`](MathBooks/Manifolds.lean#L237) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`squareDerivative`](MathBooks/Manifolds.lean#L253) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`rightError`](MathBooks/Manifolds.lean#L272) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`derivativeUnique`](MathBooks/Manifolds.lean#L298) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`increment`](MathBooks/Manifolds.lean#L366) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`graphDerivative`](MathBooks/Manifolds.lean#L381) | Classical.choice, Quot.sound, propext |
| 4 | Exercise | [`tangentSlope`](MathBooks/Manifolds.lean#L400) | Classical.choice, Quot.sound, propext |
| 4 | Workshop | [`tangentCriterion`](MathBooks/Manifolds.lean#L417) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`inversePair`](MathBooks/Manifolds.lean#L461) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`parametrization`](MathBooks/Manifolds.lean#L481) | Classical.choice, Quot.sound, propext |
| 5 | Workshop | [`parameterUnique`](MathBooks/Manifolds.lean#L503) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`reverseArea`](MathBooks/Manifolds.lean#L540) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`jacobian`](MathBooks/Manifolds.lean#L554) | Classical.choice, Quot.sound, propext |
| 6 | Exercise | [`shear`](MathBooks/Manifolds.lean#L569) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`evaluation`](MathBooks/Manifolds.lean#L610) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`pullWedge`](MathBooks/Manifolds.lean#L623) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`wedgeArea`](MathBooks/Manifolds.lean#L637) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`reverseDifference`](MathBooks/Manifolds.lean#L675) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`twiceZero`](MathBooks/Manifolds.lean#L688) | Classical.choice, Quot.sound, propext |
| 8 | Exercise | [`gauge`](MathBooks/Manifolds.lean#L703) | Classical.choice, Quot.sound, propext |
| 8 | Example | [`reversalExample`](MathBooks/Manifolds.lean#L719) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`fundamental`](MathBooks/Manifolds.lean#L769) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`fanStokes`](MathBooks/Manifolds.lean#L787) | Classical.choice, Quot.sound, propext |
| 9 | Workshop | [`closedStokes`](MathBooks/Manifolds.lean#L805) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`potential`](MathBooks/Manifolds.lean#L838) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`potentialUnique`](MathBooks/Manifolds.lean#L854) | Classical.choice, Quot.sound, propext |
| 10 | Example | [`triangleArea`](MathBooks/Manifolds.lean#L874) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`areaObstruction`](MathBooks/Manifolds.lean#L889) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`budget`](MathBooks/Manifolds.lean#L935) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`fineExists`](MathBooks/Manifolds.lean#L960) | Classical.choice, Quot.sound, propext |
| 11 | Exercise | [`loosen`](MathBooks/Manifolds.lean#L980) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`constantSum`](MathBooks/Manifolds.lean#L1027) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`constantIntegral`](MathBooks/Manifolds.lean#L1048) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`addSums`](MathBooks/Manifolds.lean#L1068) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`cellEstimate`](MathBooks/Manifolds.lean#L1104) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`sumEstimate`](MathBooks/Manifolds.lean#L1122) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`twiceIntegral`](MathBooks/Manifolds.lean#L1148) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`twiceOnInterval`](MathBooks/Manifolds.lean#L1169) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`commonScale`](MathBooks/Manifolds.lean#L1209) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`integralUnique`](MathBooks/Manifolds.lean#L1224) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`integralAdd`](MathBooks/Manifolds.lean#L1254) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`fiberCriterion`](MathBooks/Manifolds.lean#L1314) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`rankNullity`](MathBooks/Manifolds.lean#L1328) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`projectionFiber`](MathBooks/Manifolds.lean#L1343) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`dimensionLoss`](MathBooks/Manifolds.lean#L1360) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`compositeDet`](MathBooks/Manifolds.lean#L1382) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`inverseCriterion`](MathBooks/Manifolds.lean#L1396) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`shearDet`](MathBooks/Manifolds.lean#L1410) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`inverseVolume`](MathBooks/Manifolds.lean#L1426) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`innerBall`](MathBooks/Manifolds.lean#L1446) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`metricTest`](MathBooks/Manifolds.lean#L1460) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`annulusOpen`](MathBooks/Manifolds.lean#L1476) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`intersectRadius`](MathBooks/Manifolds.lean#L1492) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`extremePair`](MathBooks/Manifolds.lean#L1512) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`fillInterval`](MathBooks/Manifolds.lean#L1529) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`squareRootTwo`](MathBooks/Manifolds.lean#L1546) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`zeroOnConnected`](MathBooks/Manifolds.lean#L1565) | Classical.choice, Quot.sound, propext |
| 15 | Workshop | [`imageInterval`](MathBooks/Manifolds.lean#L1586) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`normalizedError`](MathBooks/Manifolds.lean#L1636) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`uniqueApproximation`](MathBooks/Manifolds.lean#L1652) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`affineDerivative`](MathBooks/Manifolds.lean#L1666) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`transportLimit`](MathBooks/Manifolds.lean#L1682) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`continuousField`](MathBooks/Manifolds.lean#L1701) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`firstOrderTest`](MathBooks/Manifolds.lean#L1716) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`polynomialSmooth`](MathBooks/Manifolds.lean#L1730) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`secondOrderField`](MathBooks/Manifolds.lean#L1745) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`composeAt`](MathBooks/Manifolds.lean#L1763) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`chainRule`](MathBooks/Manifolds.lean#L1778) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`cubicOfSquare`](MathBooks/Manifolds.lean#L1794) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`stationaryInner`](MathBooks/Manifolds.lean#L1811) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`strictAt`](MathBooks/Manifolds.lean#L1831) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`localInverse`](MathBooks/Manifolds.lean#L1846) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`squareBranch`](MathBooks/Manifolds.lean#L1866) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`inverseUnique`](MathBooks/Manifolds.lean#L1889) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`verticalCriterion`](MathBooks/Manifolds.lean#L1911) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`levelGraph`](MathBooks/Manifolds.lean#L1926) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`parabolaGraph`](MathBooks/Manifolds.lean#L1961) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`circleSlope`](MathBooks/Manifolds.lean#L1979) | Classical.choice, Quot.sound, propext |
| 16 | Workshop | [`circleChart`](MathBooks/Manifolds.lean#L2004) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`sideLength`](MathBooks/Manifolds.lean#L2074) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`constantRectangle`](MathBooks/Manifolds.lean#L2088) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`plateMass`](MathBooks/Manifolds.lean#L2105) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`degeneratePlate`](MathBooks/Manifolds.lean#L2122) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`compactBox`](MathBooks/Manifolds.lean#L2143) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`continuousBox`](MathBooks/Manifolds.lean#L2157) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`saddleIntegrable`](MathBooks/Manifolds.lean#L2172) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`dominatedBox`](MathBooks/Manifolds.lean#L2190) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`separateFactors`](MathBooks/Manifolds.lean#L2214) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`sliceBox`](MathBooks/Manifolds.lean#L2236) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`unitMoment`](MathBooks/Manifolds.lean#L2251) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`exchangeAxes`](MathBooks/Manifolds.lean#L2273) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`clipRegion`](MathBooks/Manifolds.lean#L2296) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`encloseRegion`](MathBooks/Manifolds.lean#L2310) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`unitSquareBound`](MathBooks/Manifolds.lean#L2331) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`removePatch`](MathBooks/Manifolds.lean#L2353) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`eraseBoundary`](MathBooks/Manifolds.lean#L2375) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`boundarySandwich`](MathBooks/Manifolds.lean#L2389) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`squareRim`](MathBooks/Manifolds.lean#L2407) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`omitRim`](MathBooks/Manifolds.lean#L2424) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`truncateTail`](MathBooks/Manifolds.lean#L2443) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`positiveTail`](MathBooks/Manifolds.lean#L2458) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`exponentialTail`](MathBooks/Manifolds.lean#L2476) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`exponentialLimit`](MathBooks/Manifolds.lean#L2497) | Classical.choice, Quot.sound, propext |
| 17 | Workshop | [`quadrantMass`](MathBooks/Manifolds.lean#L2517) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`activeWeight`](MathBooks/Manifolds.lean#L2573) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`subordinateFamily`](MathBooks/Manifolds.lean#L2588) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`recoverValue`](MathBooks/Manifolds.lean#L2604) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`localBound`](MathBooks/Manifolds.lean#L2621) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`chartImage`](MathBooks/Manifolds.lean#L2645) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`jacobianRule`](MathBooks/Manifolds.lean#L2660) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`linearStretch`](MathBooks/Manifolds.lean#L2680) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`unitDistortion`](MathBooks/Manifolds.lean#L2702) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`undoTangent`](MathBooks/Manifolds.lean#L2726) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`reciprocalJacobian`](MathBooks/Manifolds.lean#L2744) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`inverseTriple`](MathBooks/Manifolds.lean#L2764) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`openChart`](MathBooks/Manifolds.lean#L2785) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`imageUpperBound`](MathBooks/Manifolds.lean#L2810) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`imageVolume`](MathBooks/Manifolds.lean#L2825) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`singularImage`](MathBooks/Manifolds.lean#L2842) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`ignoreSeam`](MathBooks/Manifolds.lean#L2859) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`lineSubstitution`](MathBooks/Manifolds.lean#L2884) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`expCoordinates`](MathBooks/Manifolds.lean#L2904) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`reflectedMass`](MathBooks/Manifolds.lean#L2927) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`shiftedRate`](MathBooks/Manifolds.lean#L2948) | Classical.choice, Quot.sound, propext |
| 18 | Workshop | [`powerDensity`](MathBooks/Manifolds.lean#L2969) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`gramIdentity`](MathBooks/Manifolds.lean#L3038) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`planarVolume`](MathBooks/Manifolds.lean#L3053) | Classical.choice, Quot.sound, propext |
| 19 | Example | [`areaOfShear`](MathBooks/Manifolds.lean#L3068) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`gramZero`](MathBooks/Manifolds.lean#L3085) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`speedSquared`](MathBooks/Manifolds.lean#L3103) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`speedScale`](MathBooks/Manifolds.lean#L3116) | Classical.choice, Quot.sound, propext |
| 19 | Example | [`lineSpeed`](MathBooks/Manifolds.lean#L3132) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`regularGraph`](MathBooks/Manifolds.lean#L3150) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`flattenGraph`](MathBooks/Manifolds.lean#L3169) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`graphCoordinates`](MathBooks/Manifolds.lean#L3183) | Classical.choice, Quot.sound, propext |
| 19 | Example | [`parabolaChart`](MathBooks/Manifolds.lean#L3210) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`smoothGraph`](MathBooks/Manifolds.lean#L3228) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`boundaryTest`](MathBooks/Manifolds.lean#L3246) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`productBoundary`](MathBooks/Manifolds.lean#L3261) | Classical.choice, Quot.sound, propext |
| 19 | Example | [`cylinder`](MathBooks/Manifolds.lean#L3277) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`boundaryHit`](MathBooks/Manifolds.lean#L3294) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`constantMass`](MathBooks/Manifolds.lean#L3313) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`speedChange`](MathBooks/Manifolds.lean#L3327) | Classical.choice, Quot.sound, propext |
| 19 | Example | [`massOfWire`](MathBooks/Manifolds.lean#L3346) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`splitWire`](MathBooks/Manifolds.lean#L3366) | Classical.choice, Quot.sound, propext |
| 19 | Workshop | [`threeFourWire`](MathBooks/Manifolds.lean#L3387) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`weightedSlot`](MathBooks/Manifolds.lean#L3442) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`tensorScale`](MathBooks/Manifolds.lean#L3458) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`commonScale`](MathBooks/Manifolds.lean#L3473) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`protectedSlot`](MathBooks/Manifolds.lean#L3490) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`proportionalSlot`](MathBooks/Manifolds.lean#L3509) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`reorder`](MathBooks/Manifolds.lean#L3524) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`twoSwaps`](MathBooks/Manifolds.lean#L3539) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`shear`](MathBooks/Manifolds.lean#L3556) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`wedgeFlip`](MathBooks/Manifolds.lean#L3576) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`wedgeTransform`](MathBooks/Manifolds.lean#L3591) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`sumDifference`](MathBooks/Manifolds.lean#L3609) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`wedgeDependence`](MathBooks/Manifolds.lean#L3626) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`linearVelocity`](MathBooks/Manifolds.lean#L3648) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`sameReading`](MathBooks/Manifolds.lean#L3663) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`stationary`](MathBooks/Manifolds.lean#L3682) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`levelTangent`](MathBooks/Manifolds.lean#L3699) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`signedDifferential`](MathBooks/Manifolds.lean#L3722) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`squareZero`](MathBooks/Manifolds.lean#L3738) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`constantForm`](MathBooks/Manifolds.lean#L3753) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`closedCombination`](MathBooks/Manifolds.lean#L3770) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`rotationFormula`](MathBooks/Manifolds.lean#L3792) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`gradientRotation`](MathBooks/Manifolds.lean#L3811) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`tiltedField`](MathBooks/Manifolds.lean#L3826) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`noPotential`](MathBooks/Manifolds.lean#L3843) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`pullComposition`](MathBooks/Manifolds.lean#L3865) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`pullDifferential`](MathBooks/Manifolds.lean#L3885) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`collapsedPair`](MathBooks/Manifolds.lean#L3901) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`pullPrimitive`](MathBooks/Manifolds.lean#L3920) | Classical.choice, Quot.sound, propext |
| 20 | Workshop | [`detectClosed`](MathBooks/Manifolds.lean#L3943) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`constantAlong`](MathBooks/Manifolds.lean#L4019) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`exactAlong`](MathBooks/Manifolds.lean#L4033) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`backwards`](MathBooks/Manifolds.lean#L4052) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`loopAlong`](MathBooks/Manifolds.lean#L4069) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`swapFrame`](MathBooks/Manifolds.lean#L4090) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`transitionSign`](MathBooks/Manifolds.lean#L4104) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`positiveOverlap`](MathBooks/Manifolds.lean#L4120) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`doubleFlip`](MathBooks/Manifolds.lean#L4138) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`reverseBounds`](MathBooks/Manifolds.lean#L4157) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`joinPaths`](MathBooks/Manifolds.lean#L4171) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`retrace`](MathBooks/Manifolds.lean#L4188) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`reverseClock`](MathBooks/Manifolds.lean#L4204) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`cancelEdge`](MathBooks/Manifolds.lean#L4226) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`polygonTriangle`](MathBooks/Manifolds.lean#L4241) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`triangleExample`](MathBooks/Manifolds.lean#L4257) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`triangulate`](MathBooks/Manifolds.lean#L4274) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`oppositeFaces`](MathBooks/Manifolds.lean#L4294) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`stokesBox`](MathBooks/Manifolds.lean#L4307) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`incompressible`](MathBooks/Manifolds.lean#L4325) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`stokesChain`](MathBooks/Manifolds.lean#L4347) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`rotateField`](MathBooks/Manifolds.lean#L4371) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`green`](MathBooks/Manifolds.lean#L4389) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`areaByRim`](MathBooks/Manifolds.lean#L4416) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`reverseRim`](MathBooks/Manifolds.lean#L4434) | Classical.choice, Quot.sound, propext |
| 21 | Workshop | [`joinRims`](MathBooks/Manifolds.lean#L4454) | Classical.choice, Quot.sound, propext |
| 22 | Lemma | [`triangleWork`](MathBooks/Manifolds.lean#L4510) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`segmentPotential`](MathBooks/Manifolds.lean#L4529) | Classical.choice, Quot.sound, propext |
| 22 | Example | [`uniformWork`](MathBooks/Manifolds.lean#L4552) | Classical.choice, Quot.sound, propext |
| 22 | Exercise | [`normalizedUnique`](MathBooks/Manifolds.lean#L4568) | Classical.choice, Quot.sound, propext |
| 22 | Lemma | [`periodZero`](MathBooks/Manifolds.lean#L4591) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`simplePole`](MathBooks/Manifolds.lean#L4614) | Classical.choice, Quot.sound, propext |
| 22 | Example | [`localLog`](MathBooks/Manifolds.lean#L4638) | Classical.choice, Quot.sound, propext |
| 22 | Exercise | [`stripExact`](MathBooks/Manifolds.lean#L4661) | Classical.choice, Quot.sound, propext |
| 22 | Workshop | [`poleCriterion`](MathBooks/Manifolds.lean#L4687) | Classical.choice, Quot.sound, propext |
| 23 | Lemma | [`continuousMap`](MathBooks/Manifolds.lean#L4744) | Classical.choice, Quot.sound, propext |
| 23 | Theorem | [`localCriterion`](MathBooks/Manifolds.lean#L4757) | Classical.choice, Quot.sound, propext |
| 23 | Example | [`stationary`](MathBooks/Manifolds.lean#L4774) | Classical.choice, Quot.sound, propext |
| 23 | Exercise | [`roundTrip`](MathBooks/Manifolds.lean#L4789) | Classical.choice, Quot.sound, propext |
| 23 | Workshop | [`localReturn`](MathBooks/Manifolds.lean#L4808) | Classical.choice, Quot.sound, propext |
| 24 | Lemma | [`periodDescends`](MathBooks/Manifolds.lean#L4875) | Classical.choice, Quot.sound, propext |
| 24 | Theorem | [`periodSplits`](MathBooks/Manifolds.lean#L4903) | Classical.choice, Quot.sound, propext |
| 24 | Example | [`distinguish`](MathBooks/Manifolds.lean#L4933) | Classical.choice, Quot.sound, propext |
| 24 | Exercise | [`uniqueRemainder`](MathBooks/Manifolds.lean#L4954) | Classical.choice, Quot.sound, propext |
| 25 | Lemma | [`weightedPlane`](MathBooks/Manifolds.lean#L5012) | Classical.choice, Quot.sound, propext |
| 25 | Theorem | [`immersionMetric`](MathBooks/Manifolds.lean#L5039) | Classical.choice, Quot.sound, propext |
| 25 | Example | [`parabolaSpeed`](MathBooks/Manifolds.lean#L5068) | Classical.choice, Quot.sound, propext |
| 25 | Exercise | [`parabolaLength`](MathBooks/Manifolds.lean#L5093) | Classical.choice, Quot.sound, propext |
| 26 | Lemma | [`pullbackCurl`](MathBooks/Manifolds.lean#L5143) | Classical.choice, Quot.sound, propext |
| 26 | Theorem | [`stokesPatch`](MathBooks/Manifolds.lean#L5171) | Classical.choice, Quot.sound, propext |
| 26 | Example | [`projectedArea`](MathBooks/Manifolds.lean#L5200) | Classical.choice, Quot.sound, propext |
| 26 | Exercise | [`gradientLoop`](MathBooks/Manifolds.lean#L5222) | Classical.choice, Quot.sound, propext |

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

## Finite Probability

114 proofs · SHA-256 of UTF-8 source with LF endings `86721ce1d6c971d7f16c5b9a6ea4c64b3259ae86f6e1bbfaf6b8cda8b3c0cbc0`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`totalAdd`](MathBooks/FiniteProbability.lean#L76) | Classical.choice, Quot.sound, propext |
| 1 | Lemma | [`totalScale`](MathBooks/FiniteProbability.lean#L94) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`totalMono`](MathBooks/FiniteProbability.lean#L115) | Classical.choice, Quot.sound, propext |
| 1 | Example | [`shipments`](MathBooks/FiniteProbability.lean#L136) | Classical.choice, Quot.sound, propext |
| 1 | Workshop | [`mergeRows`](MathBooks/FiniteProbability.lean#L152) | Classical.choice, Quot.sound, propext |
| 2 | Lemma | [`meanConstant`](MathBooks/FiniteProbability.lean#L195) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`bounds`](MathBooks/FiniteProbability.lean#L208) | Classical.choice, Quot.sound, propext |
| 2 | Example | [`switchMass`](MathBooks/FiniteProbability.lean#L229) | Classical.choice, Quot.sound, propext |
| 2 | Exercise | [`switchPayoff`](MathBooks/FiniteProbability.lean#L246) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`eventMono`](MathBooks/FiniteProbability.lean#L258) | Classical.choice, Quot.sound, propext |
| 2 | Exercise | [`endpoints`](MathBooks/FiniteProbability.lean#L276) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`complement`](MathBooks/FiniteProbability.lean#L301) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`inclusionExclusion`](MathBooks/FiniteProbability.lean#L318) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`unionBound`](MathBooks/FiniteProbability.lean#L336) | Classical.choice, Quot.sound, propext |
| 3 | Corollary | [`disjointAdd`](MathBooks/FiniteProbability.lean#L349) | Classical.choice, Quot.sound, propext |
| 3 | Example | [`inspectionMass`](MathBooks/FiniteProbability.lean#L367) | Classical.choice, Quot.sound, propext |
| 3 | Workshop | [`defectiveOrFlagged`](MathBooks/FiniteProbability.lean#L387) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`productRule`](MathBooks/FiniteProbability.lean#L414) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`bayes`](MathBooks/FiniteProbability.lean#L428) | Classical.choice, Quot.sound, propext |
| 4 | Workshop | [`totalProbability`](MathBooks/FiniteProbability.lean#L446) | Classical.choice, Quot.sound, propext |
| 4 | Example | [`alarmPosterior`](MathBooks/FiniteProbability.lean#L467) | Classical.choice, Quot.sound, propext |
| 4 | Exercise | [`quietPosterior`](MathBooks/FiniteProbability.lean#L484) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`symmetry`](MathBooks/FiniteProbability.lean#L509) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`unchanged`](MathBooks/FiniteProbability.lean#L525) | Classical.choice, Quot.sound, propext |
| 5 | Exercise | [`independentSelf`](MathBooks/FiniteProbability.lean#L547) | Classical.choice, Quot.sound, propext |
| 5 | Example | [`bitsMass`](MathBooks/FiniteProbability.lean#L568) | Classical.choice, Quot.sound, propext |
| 5 | Workshop | [`parityTrap`](MathBooks/FiniteProbability.lean#L592) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`transfer`](MathBooks/FiniteProbability.lean#L628) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`pushMass`](MathBooks/FiniteProbability.lean#L645) | Classical.choice, Quot.sound, propext |
| 6 | Exercise | [`preimage`](MathBooks/FiniteProbability.lean#L664) | Classical.choice, Quot.sound, propext |
| 6 | Example | [`hitsLaw`](MathBooks/FiniteProbability.lean#L679) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`recode`](MathBooks/FiniteProbability.lean#L695) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`expandCost`](MathBooks/FiniteProbability.lean#L725) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`varianceFormula`](MathBooks/FiniteProbability.lean#L746) | Classical.choice, Quot.sound, propext |
| 7 | Workshop | [`bestPrediction`](MathBooks/FiniteProbability.lean#L763) | Classical.choice, Quot.sound, propext |
| 7 | Corollary | [`optimalIff`](MathBooks/FiniteProbability.lean#L782) | Classical.choice, Quot.sound, propext |
| 7 | Example | [`switchRisk`](MathBooks/FiniteProbability.lean#L803) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`covarianceSymm`](MathBooks/FiniteProbability.lean#L830) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`varianceSum`](MathBooks/FiniteProbability.lean#L846) | Classical.choice, Quot.sound, propext |
| 8 | Exercise | [`independentCount`](MathBooks/FiniteProbability.lean#L869) | Classical.choice, Quot.sound, propext |
| 8 | Example | [`cancellation`](MathBooks/FiniteProbability.lean#L896) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`covSelf`](MathBooks/FiniteProbability.lean#L910) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`block`](MathBooks/FiniteProbability.lean#L937) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`tower`](MathBooks/FiniteProbability.lean#L950) | Classical.choice, Quot.sound, propext |
| 9 | Workshop | [`equalBlocks`](MathBooks/FiniteProbability.lean#L971) | Classical.choice, Quot.sound, propext |
| 9 | Example | [`inspectionMeans`](MathBooks/FiniteProbability.lean#L989) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`indicatorBound`](MathBooks/FiniteProbability.lean#L1016) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`markov`](MathBooks/FiniteProbability.lean#L1033) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`sharpBound`](MathBooks/FiniteProbability.lean#L1052) | Classical.choice, Quot.sound, propext |
| 10 | Workshop | [`signedCounterexample`](MathBooks/FiniteProbability.lean#L1069) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`squareNonnegative`](MathBooks/FiniteProbability.lean#L1096) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`chebyshev`](MathBooks/FiniteProbability.lean#L1112) | Classical.choice, Quot.sound, propext |
| 11 | Workshop | [`zeroSpread`](MathBooks/FiniteProbability.lean#L1130) | Classical.choice, Quot.sound, propext |
| 11 | Example | [`tightChebyshev`](MathBooks/FiniteProbability.lean#L1152) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`sumMean`](MathBooks/FiniteProbability.lean#L1182) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`sumVariance`](MathBooks/FiniteProbability.lean#L1204) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`sampleBound`](MathBooks/FiniteProbability.lean#L1232) | Classical.choice, Quot.sound, propext |
| 12 | Workshop | [`twoReadingTest`](MathBooks/FiniteProbability.lean#L1264) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`dropMass`](MathBooks/FiniteProbability.lean#L1311) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`finiteWaiting`](MathBooks/FiniteProbability.lean#L1325) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`memoryless`](MathBooks/FiniteProbability.lean#L1344) | Classical.choice, Quot.sound, propext |
| 13 | Corollary | [`residualSurvival`](MathBooks/FiniteProbability.lean#L1361) | Classical.choice, Quot.sound, propext |
| 13 | Example | [`threeTrials`](MathBooks/FiniteProbability.lean#L1376) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`validStep`](MathBooks/FiniteProbability.lean#L1406) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`balance`](MathBooks/FiniteProbability.lean#L1428) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`stepDifference`](MathBooks/FiniteProbability.lean#L1443) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`stationaryFormula`](MathBooks/FiniteProbability.lean#L1457) | Classical.choice, Quot.sound, propext |
| 14 | Example | [`balanceCases`](MathBooks/FiniteProbability.lean#L1477) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`validRatio`](MathBooks/FiniteProbability.lean#L1506) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`targetStationary`](MathBooks/FiniteProbability.lean#L1530) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`uniqueStationary`](MathBooks/FiniteProbability.lean#L1548) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`alternating`](MathBooks/FiniteProbability.lean#L1565) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`evenOddMass`](MathBooks/FiniteProbability.lean#L1587) | Classical.choice, Quot.sound, propext |
| 15 | Workshop | [`flipHasNoLimit`](MathBooks/FiniteProbability.lean#L1613) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`samplerThird`](MathBooks/FiniteProbability.lean#L1636) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`expandLocalCost`](MathBooks/FiniteProbability.lean#L1679) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`localPenalty`](MathBooks/FiniteProbability.lean#L1717) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`delayMass`](MathBooks/FiniteProbability.lean#L1735) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`alarmPrediction`](MathBooks/FiniteProbability.lean#L1755) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`uniqueLocalForecast`](MathBooks/FiniteProbability.lean#L1774) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`gapIdentity`](MathBooks/FiniteProbability.lean#L1811) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`totalVariance`](MathBooks/FiniteProbability.lean#L1832) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`delayVariance`](MathBooks/FiniteProbability.lean#L1860) | Classical.choice, Quot.sound, propext |
| 17 | Workshop | [`withinBound`](MathBooks/FiniteProbability.lean#L1878) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`splitTotal`](MathBooks/FiniteProbability.lean#L1925) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`splitMass`](MathBooks/FiniteProbability.lean#L1944) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`freshTrial`](MathBooks/FiniteProbability.lean#L1964) | Classical.choice, Quot.sound, propext |
| 18 | Example | [`switchAndTrial`](MathBooks/FiniteProbability.lean#L1992) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`splitLength`](MathBooks/FiniteProbability.lean#L2006) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`nextMean`](MathBooks/FiniteProbability.lean#L2048) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`pascalMass`](MathBooks/FiniteProbability.lean#L2067) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`noSuccess`](MathBooks/FiniteProbability.lean#L2088) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`impossibleCount`](MathBooks/FiniteProbability.lean#L2111) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`binomialMass`](MathBooks/FiniteProbability.lean#L2149) | Classical.choice, Quot.sound, propext |
| 19 | Example | [`twoOfThree`](MathBooks/FiniteProbability.lean#L2180) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`countMean`](MathBooks/FiniteProbability.lean#L2211) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`shiftedSquare`](MathBooks/FiniteProbability.lean#L2233) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`countVariance`](MathBooks/FiniteProbability.lean#L2255) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`frequencyRisk`](MathBooks/FiniteProbability.lean#L2278) | Classical.choice, Quot.sound, propext |
| 20 | Example | [`fairRisk`](MathBooks/FiniteProbability.lean#L2299) | Classical.choice, Quot.sound, propext |
| 20 | Workshop | [`uniformRisk`](MathBooks/FiniteProbability.lean#L2319) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`largeEnough`](MathBooks/FiniteProbability.lean#L2338) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`bernoulliWeakLaw`](MathBooks/FiniteProbability.lean#L2364) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`affineMean`](MathBooks/FiniteProbability.lean#L2405) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`affineVariance`](MathBooks/FiniteProbability.lean#L2421) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`walkMoments`](MathBooks/FiniteProbability.lean#L2444) | Classical.choice, Quot.sound, propext |
| 21 | Example | [`eightSteps`](MathBooks/FiniteProbability.lean#L2460) | Classical.choice, Quot.sound, propext |
| 21 | Workshop | [`returnMass`](MathBooks/FiniteProbability.lean#L2480) | Classical.choice, Quot.sound, propext |
| 22 | Lemma | [`validTrajectory`](MathBooks/FiniteProbability.lean#L2523) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`equilibrium`](MathBooks/FiniteProbability.lean#L2540) | Classical.choice, Quot.sound, propext |
| 22 | Lemma | [`decayEstimate`](MathBooks/FiniteProbability.lean#L2570) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`twoStateMixing`](MathBooks/FiniteProbability.lean#L2602) | Classical.choice, Quot.sound, propext |
| 22 | Example | [`oscillatingApproach`](MathBooks/FiniteProbability.lean#L2647) | Classical.choice, Quot.sound, propext |
| 22 | Exercise | [`frozenChain`](MathBooks/FiniteProbability.lean#L2664) | Classical.choice, Quot.sound, propext |

## The Complex Plane

77 proofs · SHA-256 of UTF-8 source with LF endings `aa38f0bb4cb57dddcccd2a82f9fcfb03afe3be533ddbdb1c2bfe414fd569568c`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Lemma | [`conjugateProduct`](MathBooks/ComplexPlane.lean#L71) | Classical.choice, Quot.sound, propext |
| 1 | Theorem | [`productNorm`](MathBooks/ComplexPlane.lean#L83) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`parallelogram`](MathBooks/ComplexPlane.lean#L98) | Classical.choice, Quot.sound, propext |
| 2 | Example | [`imaginaryUnit`](MathBooks/ComplexPlane.lean#L130) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`scaleDot`](MathBooks/ComplexPlane.lean#L146) | Classical.choice, Quot.sound, propext |
| 2 | Exercise | [`scaleArea`](MathBooks/ComplexPlane.lean#L161) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`crMultiplier`](MathBooks/ComplexPlane.lean#L196) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`commuteTurn`](MathBooks/ComplexPlane.lean#L210) | Classical.choice, Quot.sound, propext |
| 3 | Workshop | [`noConjugateMultiplier`](MathBooks/ComplexPlane.lean#L231) | Classical.choice, Quot.sound, propext |
| 4 | Example | [`affine`](MathBooks/ComplexPlane.lean#L274) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`square`](MathBooks/ComplexPlane.lean#L294) | Classical.choice, Quot.sound, propext |
| 4 | Exercise | [`translate`](MathBooks/ComplexPlane.lean#L317) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`horizontal`](MathBooks/ComplexPlane.lean#L352) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`vertical`](MathBooks/ComplexPlane.lean#L369) | Classical.choice, Quot.sound, propext |
| 5 | Workshop | [`conjugationNowhere`](MathBooks/ComplexPlane.lean#L389) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`edgePrimitive`](MathBooks/ComplexPlane.lean#L442) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`primitive`](MathBooks/ComplexPlane.lean#L456) | Classical.choice, Quot.sound, propext |
| 6 | Exercise | [`closedIntegral`](MathBooks/ComplexPlane.lean#L475) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`zeroResidue`](MathBooks/ComplexPlane.lean#L512) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`primitiveCriterion`](MathBooks/ComplexPlane.lean#L528) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`simplePole`](MathBooks/ComplexPlane.lean#L556) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`frequencyPair`](MathBooks/ComplexPlane.lean#L595) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`parsevalFour`](MathBooks/ComplexPlane.lean#L609) | Classical.choice, Quot.sound, propext |
| 8 | Workshop | [`shiftFour`](MathBooks/ComplexPlane.lean#L627) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`crossDifference`](MathBooks/ComplexPlane.lean#L658) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`fractionalInjective`](MathBooks/ComplexPlane.lean#L672) | Classical.choice, Quot.sound, propext |
| 9 | Exercise | [`realPole`](MathBooks/ComplexPlane.lean#L698) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`distanceGap`](MathBooks/ComplexPlane.lean#L734) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`discTest`](MathBooks/ComplexPlane.lean#L751) | Classical.choice, Quot.sound, propext |
| 10 | Exercise | [`cayleyCenter`](MathBooks/ComplexPlane.lean#L778) | Classical.choice, Quot.sound, propext |
| 11 | Lemma | [`oppositePeriod`](MathBooks/ComplexPlane.lean#L815) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`differencePeriod`](MathBooks/ComplexPlane.lean#L833) | Classical.choice, Quot.sound, propext |
| 11 | Workshop | [`allPeriods`](MathBooks/ComplexPlane.lean#L851) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`lengthNonnegative`](MathBooks/ComplexPlane.lean#L885) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`reciprocalLaw`](MathBooks/ComplexPlane.lean#L908) | Classical.choice, Quot.sound, propext |
| 12 | Exercise | [`denominatorPositive`](MathBooks/ComplexPlane.lean#L929) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`decayStep`](MathBooks/ComplexPlane.lean#L972) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`powerBound`](MathBooks/ComplexPlane.lean#L988) | Classical.choice, Quot.sound, propext |
| 13 | Workshop | [`uniformDecay`](MathBooks/ComplexPlane.lean#L1018) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`geometricIdentity`](MathBooks/ComplexPlane.lean#L1066) | Classical.choice, Quot.sound, propext |
| 14 | Theorem | [`geometricError`](MathBooks/ComplexPlane.lean#L1086) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`geometricLimit`](MathBooks/ComplexPlane.lean#L1112) | Classical.choice, Quot.sound, propext |
| 15 | Lemma | [`embedAdd`](MathBooks/ComplexPlane.lean#L1163) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`embedMul`](MathBooks/ComplexPlane.lean#L1177) | Classical.choice, Quot.sound, propext |
| 15 | Example | [`embedLength`](MathBooks/ComplexPlane.lean#L1191) | Classical.choice, Quot.sound, propext |
| 15 | Exercise | [`embedInjective`](MathBooks/ComplexPlane.lean#L1208) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`polarCoordinates`](MathBooks/ComplexPlane.lean#L1240) | Classical.choice, Quot.sound, propext |
| 16 | Lemma | [`addAngles`](MathBooks/ComplexPlane.lean#L1254) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`nthTurn`](MathBooks/ComplexPlane.lean#L1269) | Classical.choice, Quot.sound, propext |
| 16 | Workshop | [`fourthRoots`](MathBooks/ComplexPlane.lean#L1287) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`complexSquare`](MathBooks/ComplexPlane.lean#L1322) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`exponentialSlope`](MathBooks/ComplexPlane.lean#L1339) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`squareExponential`](MathBooks/ComplexPlane.lean#L1358) | Classical.choice, Quot.sound, propext |
| 17 | Example | [`originFlat`](MathBooks/ComplexPlane.lean#L1371) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`recoverLog`](MathBooks/ComplexPlane.lean#L1396) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`principalStrip`](MathBooks/ComplexPlane.lean#L1411) | Classical.choice, Quot.sound, propext |
| 18 | Proposition | [`logSlope`](MathBooks/ComplexPlane.lean#L1429) | Classical.choice, Quot.sound, propext |
| 18 | Workshop | [`logProductFailure`](MathBooks/ComplexPlane.lean#L1444) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`complexGap`](MathBooks/ComplexPlane.lean#L1472) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`cayleyDisc`](MathBooks/ComplexPlane.lean#L1489) | Classical.choice, Quot.sound, propext |
| 19 | Exercise | [`cayleyOnto`](MathBooks/ComplexPlane.lean#L1509) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`wholeDiscSeries`](MathBooks/ComplexPlane.lean#L1559) | Classical.choice, Quot.sound, propext |
| 20 | Corollary | [`seriesCriterion`](MathBooks/ComplexPlane.lean#L1573) | Classical.choice, Quot.sound, propext |
| 20 | Exercise | [`boundarySeries`](MathBooks/ComplexPlane.lean#L1588) | Classical.choice, Quot.sound, propext |
| 20 | Workshop | [`imaginaryRatio`](MathBooks/ComplexPlane.lean#L1605) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`simplePoleIntegral`](MathBooks/ComplexPlane.lean#L1643) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`laurentMoment`](MathBooks/ComplexPlane.lean#L1658) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`noPolePrimitive`](MathBooks/ComplexPlane.lean#L1680) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`discIntegralZero`](MathBooks/ComplexPlane.lean#L1726) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`cauchyFormula`](MathBooks/ComplexPlane.lean#L1750) | Classical.choice, Quot.sound, propext |
| 22 | Workshop | [`shiftedExample`](MathBooks/ComplexPlane.lean#L1768) | Classical.choice, Quot.sound, propext |
| 23 | Theorem | [`boundaryMean`](MathBooks/ComplexPlane.lean#L1795) | Classical.choice, Quot.sound, propext |
| 23 | Theorem | [`cauchyDerivative`](MathBooks/ComplexPlane.lean#L1812) | Classical.choice, Quot.sound, propext |
| 23 | Exercise | [`derivativeBound`](MathBooks/ComplexPlane.lean#L1831) | Classical.choice, Quot.sound, propext |
| 24 | Lemma | [`boundedSlopeZero`](MathBooks/ComplexPlane.lean#L1863) | Classical.choice, Quot.sound, propext |
| 24 | Theorem | [`liouville`](MathBooks/ComplexPlane.lean#L1883) | Classical.choice, Quot.sound, propext |
| 24 | Workshop | [`denseEntireImage`](MathBooks/ComplexPlane.lean#L1903) | Classical.choice, Quot.sound, propext |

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

74 proofs · SHA-256 of UTF-8 source with LF endings `f005dc18e6cc0d4f3e62e778d9a25c2c2bf8b16bf6a6f10959dc35723e1dc159`

| Lesson | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | Example | [`plantCandidate`](MathBooks/LinearOptimization.lean#L53) | Classical.choice, Quot.sound, propext |
| 1 | Theorem | [`plantBound`](MathBooks/LinearOptimization.lean#L65) | Classical.choice, Quot.sound, propext |
| 1 | Exercise | [`plantUnique`](MathBooks/LinearOptimization.lean#L80) | Classical.choice, Quot.sound, propext |
| 2 | Lemma | [`radiusBound`](MathBooks/LinearOptimization.lean#L114) | Classical.choice, Quot.sound, propext |
| 2 | Theorem | [`midpointOptimal`](MathBooks/LinearOptimization.lean#L126) | Classical.choice, Quot.sound, propext |
| 2 | Workshop | [`midpointUnique`](MathBooks/LinearOptimization.lean#L146) | Classical.choice, Quot.sound, propext |
| 3 | Lemma | [`crossBounds`](MathBooks/LinearOptimization.lean#L172) | Classical.choice, Quot.sound, propext |
| 3 | Theorem | [`eliminate`](MathBooks/LinearOptimization.lean#L184) | Classical.choice, Quot.sound, propext |
| 3 | Exercise | [`projectedInterval`](MathBooks/LinearOptimization.lean#L206) | Classical.choice, Quot.sound, propext |
| 4 | Lemma | [`mixedLoad`](MathBooks/LinearOptimization.lean#L250) | Classical.choice, Quot.sound, propext |
| 4 | Theorem | [`feasibleSegment`](MathBooks/LinearOptimization.lean#L264) | Classical.choice, Quot.sound, propext |
| 4 | Workshop | [`extrapolationFails`](MathBooks/LinearOptimization.lean#L284) | Classical.choice, Quot.sound, propext |
| 5 | Lemma | [`tightAverage`](MathBooks/LinearOptimization.lean#L310) | Classical.choice, Quot.sound, propext |
| 5 | Theorem | [`faceEndpoints`](MathBooks/LinearOptimization.lean#L323) | Classical.choice, Quot.sound, propext |
| 5 | Exercise | [`plantVertex`](MathBooks/LinearOptimization.lean#L342) | Classical.choice, Quot.sound, propext |
| 6 | Lemma | [`feasibleRay`](MathBooks/LinearOptimization.lean#L373) | Classical.choice, Quot.sound, propext |
| 6 | Theorem | [`unboundedProfit`](MathBooks/LinearOptimization.lean#L392) | Classical.choice, Quot.sound, propext |
| 6 | Workshop | [`missingCap`](MathBooks/LinearOptimization.lean#L422) | Classical.choice, Quot.sound, propext |
| 7 | Lemma | [`columnTotals`](MathBooks/LinearOptimization.lean#L470) | Classical.choice, Quot.sound, propext |
| 7 | Theorem | [`weightedBound`](MathBooks/LinearOptimization.lean#L490) | Classical.choice, Quot.sound, propext |
| 7 | Exercise | [`weakDuality`](MathBooks/LinearOptimization.lean#L513) | Classical.choice, Quot.sound, propext |
| 8 | Theorem | [`farkasExclusion`](MathBooks/LinearOptimization.lean#L543) | Classical.choice, Quot.sound, propext |
| 8 | Lemma | [`feasibleExclusion`](MathBooks/LinearOptimization.lean#L559) | Classical.choice, Quot.sound, propext |
| 8 | Workshop | [`impossibleContract`](MathBooks/LinearOptimization.lean#L577) | Classical.choice, Quot.sound, propext |
| 9 | Lemma | [`rowEquality`](MathBooks/LinearOptimization.lean#L609) | Classical.choice, Quot.sound, propext |
| 9 | Theorem | [`complementary`](MathBooks/LinearOptimization.lean#L625) | Classical.choice, Quot.sound, propext |
| 9 | Exercise | [`certifyOptimal`](MathBooks/LinearOptimization.lean#L651) | Classical.choice, Quot.sound, propext |
| 10 | Lemma | [`firstPivot`](MathBooks/LinearOptimization.lean#L690) | Classical.choice, Quot.sound, propext |
| 10 | Theorem | [`secondPivot`](MathBooks/LinearOptimization.lean#L704) | Classical.choice, Quot.sound, propext |
| 10 | Workshop | [`finalDictionary`](MathBooks/LinearOptimization.lean#L720) | Classical.choice, Quot.sound, propext |
| 11 | Example | [`scarce`](MathBooks/LinearOptimization.lean#L755) | Classical.choice, Quot.sound, propext |
| 11 | Theorem | [`intermediate`](MathBooks/LinearOptimization.lean#L773) | Classical.choice, Quot.sound, propext |
| 11 | Exercise | [`saturated`](MathBooks/LinearOptimization.lean#L793) | Classical.choice, Quot.sound, propext |
| 12 | Lemma | [`protectLong`](MathBooks/LinearOptimization.lean#L825) | Classical.choice, Quot.sound, propext |
| 12 | Theorem | [`endpointTest`](MathBooks/LinearOptimization.lean#L841) | Classical.choice, Quot.sound, propext |
| 12 | Workshop | [`nominalFails`](MathBooks/LinearOptimization.lean#L863) | Classical.choice, Quot.sound, propext |
| 13 | Lemma | [`biasProduct`](MathBooks/LinearOptimization.lean#L893) | Classical.choice, Quot.sound, propext |
| 13 | Theorem | [`fairSaddle`](MathBooks/LinearOptimization.lean#L906) | Classical.choice, Quot.sound, propext |
| 13 | Exercise | [`uniqueGuarantee`](MathBooks/LinearOptimization.lean#L920) | Classical.choice, Quot.sound, propext |
| 14 | Lemma | [`largest`](MathBooks/LinearOptimization.lean#L959) | Classical.choice, Quot.sound, propext |
| 14 | Exercise | [`smallest`](MathBooks/LinearOptimization.lean#L989) | Classical.choice, Quot.sound, propext |
| 15 | Theorem | [`projectWindow`](MathBooks/LinearOptimization.lean#L1025) | Classical.choice, Quot.sound, propext |
| 15 | Corollary | [`conflict`](MathBooks/LinearOptimization.lean#L1054) | Classical.choice, Quot.sound, propext |
| 15 | Workshop | [`missedShift`](MathBooks/LinearOptimization.lean#L1071) | Classical.choice, Quot.sound, propext |
| 16 | Theorem | [`windowDuality`](MathBooks/LinearOptimization.lean#L1106) | Classical.choice, Quot.sound, propext |
| 16 | Exercise | [`noDeadline`](MathBooks/LinearOptimization.lean#L1124) | Classical.choice, Quot.sound, propext |
| 16 | Example | [`latestShift`](MathBooks/LinearOptimization.lean#L1140) | Classical.choice, Quot.sound, propext |
| 17 | Lemma | [`sumPair`](MathBooks/LinearOptimization.lean#L1179) | Classical.choice, Quot.sound, propext |
| 17 | Exercise | [`sumScale`](MathBooks/LinearOptimization.lean#L1196) | Classical.choice, Quot.sound, propext |
| 17 | Theorem | [`exchange`](MathBooks/LinearOptimization.lean#L1214) | Classical.choice, Quot.sound, propext |
| 18 | Lemma | [`accounting`](MathBooks/LinearOptimization.lean#L1272) | Classical.choice, Quot.sound, propext |
| 18 | Exercise | [`dotBound`](MathBooks/LinearOptimization.lean#L1300) | Classical.choice, Quot.sound, propext |
| 18 | Theorem | [`matrixWeakDuality`](MathBooks/LinearOptimization.lean#L1323) | Classical.choice, Quot.sound, propext |
| 19 | Lemma | [`dotTight`](MathBooks/LinearOptimization.lean#L1357) | Classical.choice, Quot.sound, propext |
| 19 | Theorem | [`matrixSlackness`](MathBooks/LinearOptimization.lean#L1383) | Classical.choice, Quot.sound, propext |
| 19 | Workshop | [`bothOptimal`](MathBooks/LinearOptimization.lean#L1408) | Classical.choice, Quot.sound, propext |
| 20 | Lemma | [`matchTest`](MathBooks/LinearOptimization.lean#L1467) | Classical.choice, Quot.sound, propext |
| 20 | Theorem | [`factoryDuality`](MathBooks/LinearOptimization.lean#L1488) | Classical.choice, Quot.sound, propext |
| 20 | Workshop | [`kinkPrices`](MathBooks/LinearOptimization.lean#L1509) | Classical.choice, Quot.sound, propext |
| 21 | Lemma | [`lossIdentity`](MathBooks/LinearOptimization.lean#L1540) | Classical.choice, Quot.sound, propext |
| 21 | Theorem | [`priceRange`](MathBooks/LinearOptimization.lean#L1555) | Classical.choice, Quot.sound, propext |
| 21 | Exercise | [`winningEdge`](MathBooks/LinearOptimization.lean#L1581) | Classical.choice, Quot.sound, propext |
| 22 | Lemma | [`shipmentLine`](MathBooks/LinearOptimization.lean#L1619) | Classical.choice, Quot.sound, propext |
| 22 | Theorem | [`shippingOptimum`](MathBooks/LinearOptimization.lean#L1634) | Classical.choice, Quot.sound, propext |
| 22 | Workshop | [`transportGap`](MathBooks/LinearOptimization.lean#L1655) | Classical.choice, Quot.sound, propext |
| 23 | Lemma | [`fourCuts`](MathBooks/LinearOptimization.lean#L1700) | Classical.choice, Quot.sound, propext |
| 23 | Example | [`fullFlow`](MathBooks/LinearOptimization.lean#L1715) | Classical.choice, Quot.sound, propext |
| 23 | Workshop | [`optimalFlows`](MathBooks/LinearOptimization.lean#L1732) | Classical.choice, Quot.sound, propext |
| 24 | Example | [`ratioTie`](MathBooks/LinearOptimization.lean#L1774) | Classical.choice, Quot.sound, propext |
| 24 | Theorem | [`zeroStep`](MathBooks/LinearOptimization.lean#L1790) | Classical.choice, Quot.sound, propext |
| 24 | Exercise | [`zeroReducedCost`](MathBooks/LinearOptimization.lean#L1808) | Classical.choice, Quot.sound, propext |
| 25 | Lemma | [`relaxCrates`](MathBooks/LinearOptimization.lean#L1843) | Classical.choice, Quot.sound, propext |
| 25 | Theorem | [`fractionalBest`](MathBooks/LinearOptimization.lean#L1860) | Classical.choice, Quot.sound, propext |
| 25 | Workshop | [`wholeBest`](MathBooks/LinearOptimization.lean#L1879) | Quot.sound, propext |
