# A28 · Proof coverage

193 arguments including 84 worked solutions. All 411 Lean theorem declarations appear exactly once. The first link goes to the statement. The remaining links give the formal declarations and the pages where their code begins.

The audit checks the structure and completeness of this map and the Lean dependencies. Correspondence between natural language and a formal specification is a matter for mathematical review. References to outside research are reading notes.

| Argument | Lean 4 declarations and PDF pages |
| --- | --- |
| [Proposition 1.1](A28.lean#L100) | [atomStretch](A28.lean#L107) ([15](A28.pdf#page=15)), [joinFirst](A28.lean#L113) ([15](A28.pdf#page=15)) |
| [Theorem 1.2](A28.lean#L143) | [necessary](A28.lean#L152) ([17](A28.pdf#page=17)), [recover](A28.lean#L159) ([17](A28.pdf#page=17)), [anchorTest](A28.lean#L172) ([17](A28.pdf#page=17)) |
| [Corollary 1.3](A28.lean#L179) | [determined](A28.lean#L186) ([18](A28.pdf#page=18)) |
| [Exercise 1.1](A28.lean#L210) | [shiftWeight](A28.lean#L219) ([20](A28.pdf#page=20)), [twoPresentations](A28.lean#L229) ([20](A28.pdf#page=20)) |
| [Exercise 1.2](A28.lean#L240) | [blindSpot](A28.lean#L252) ([21](A28.pdf#page=21)) |
| [Lemma 2.1](A28.lean#L284) | [single](A28.lean#L291) ([23](A28.pdf#page=23)), [appendValue](A28.lean#L296) ([24](A28.pdf#page=24)), [upperPlus](A28.lean#L308) ([24](A28.pdf#page=24)) |
| [Lemma 2.2](A28.lean#L341) | [rectangleSize](A28.lean#L348) ([25](A28.pdf#page=25)), [stripEntry](A28.lean#L358) ([26](A28.pdf#page=26)) |
| [Theorem 2.3](A28.lean#L378) | [rectangleEntry](A28.lean#L385) ([27](A28.pdf#page=27)), [rectangleBound](A28.lean#L402) ([28](A28.pdf#page=28)) |
| [Exercise 2.1](A28.lean#L426) | [finiteBound](A28.lean#L435) ([30](A28.pdf#page=30)) |
| [Exercise 2.2](A28.lean#L444) | [twice](A28.lean#L453) ([31](A28.pdf#page=31)), [duplicateFailure](A28.lean#L459) ([31](A28.pdf#page=31)) |
| [Proposition 3.1](A28.lean#L488) | [compareBounds](A28.lean#L495) ([33](A28.pdf#page=33)), [uniqueRank](A28.lean#L500) ([33](A28.pdf#page=33)), [exactLength](A28.lean#L505) ([34](A28.pdf#page=34)) |
| [Theorem 3.2](A28.lean#L512) | [rankExists](A28.lean#L519) ([34](A28.pdf#page=34)), [finiteRank](A28.lean#L533) ([35](A28.pdf#page=35)) |
| [Theorem 3.3](A28.lean#L545) | [zeroRank](A28.lean#L554) ([36](A28.pdf#page=36)), [pureZero](A28.lean#L566) ([36](A28.pdf#page=36)), [upperOne](A28.lean#L572) ([36](A28.pdf#page=36)), [rankOne](A28.lean#L585) ([37](A28.pdf#page=37)) |
| [Exercise 3.1](A28.lean#L611) | [rankTwo](A28.lean#L620) ([39](A28.pdf#page=39)), [twinRank](A28.lean#L635) ([39](A28.pdf#page=39)) |
| [Exercise 3.2](A28.lean#L648) | [essential](A28.lean#L657) ([40](A28.pdf#page=40)) |
| [Theorem 4.1](A28.lean#L688) | [stretchValue](A28.lean#L697) ([43](A28.pdf#page=43)), [scaleUpper](A28.lean#L710) ([43](A28.pdf#page=43)), [unscale](A28.lean#L716) ([43](A28.pdf#page=43)), [rankScale](A28.lean#L723) ([43](A28.pdf#page=43)) |
| [Proposition 4.2](A28.lean#L735) | [sumRanks](A28.lean#L746) ([44](A28.pdf#page=44)) |
| [Theorem 4.3](A28.lean#L785) | [pairAtom](A28.lean#L794) ([46](A28.pdf#page=46)), [rowValue](A28.lean#L800) ([46](A28.pdf#page=46)), [gridValue](A28.lean#L813) ([47](A28.pdf#page=47)), [gridSize](A28.lean#L827) ([47](A28.pdf#page=47)), [hadUpper](A28.lean#L837) ([47](A28.pdf#page=47)) |
| [Exercise 4.1](A28.lean#L851) | [cancellation](A28.lean#L860) ([48](A28.pdf#page=48)) |
| [Exercise 4.2](A28.lean#L871) | [strictProduct](A28.lean#L880) ([49](A28.pdf#page=49)) |
| [Theorem 5.1](A28.lean#L917) | [changedList](A28.lean#L924) ([52](A28.pdf#page=52)), [changeUpper](A28.lean#L932) ([52](A28.pdf#page=52)), [changeLower](A28.lean#L938) ([52](A28.pdf#page=52)), [recoveredRank](A28.lean#L944) ([52](A28.pdf#page=52)) |
| [Proposition 5.2](A28.lean#L959) | [rotatedRank](A28.lean#L1004) ([54](A28.pdf#page=54)), [swappedRank](A28.lean#L1008) ([54](A28.pdf#page=54)) |
| [Proposition 5.3](A28.lean#L1017) | [linearRank](A28.lean#L1054) ([56](A28.pdf#page=56)) |
| [Exercise 5.1](A28.lean#L1069) | [selectedRank](A28.lean#L1078) ([58](A28.pdf#page=58)) |
| [Exercise 5.2](A28.lean#L1089) | [shearRank](A28.lean#L1110) ([59](A28.pdf#page=59)) |
| [Lemma 6.1](A28.lean#L1142) | [zeroCoeff](A28.lean#L1151) ([61](A28.pdf#page=61)), [commuteSub](A28.lean#L1156) ([62](A28.pdf#page=62)), [spanZero](A28.lean#L1162) ([62](A28.pdf#page=62)), [spanSub](A28.lean#L1168) ([62](A28.pdf#page=62)), [insertVector](A28.lean#L1188) ([62](A28.pdf#page=62)) |
| [Lemma 6.2](A28.lean#L1201) | [exchangeResidual](A28.lean#L1216) ([64](A28.pdf#page=64)), [exchange](A28.lean#L1247) ([65](A28.pdf#page=65)) |
| [Theorem 6.3](A28.lean#L1272) | [exchangeCount](A28.lean#L1279) ([66](A28.pdf#page=66)) |
| [Exercise 6.1](A28.lean#L1297) | [noTwins](A28.lean#L1306) ([67](A28.pdf#page=67)) |
| [Exercise 6.2](A28.lean#L1319) | [spanVanish](A28.lean#L1328) ([68](A28.pdf#page=68)), [outsideAt](A28.lean#L1340) ([68](A28.pdf#page=68)) |
| [Lemma 7.1](A28.lean#L1365) | [removeRow](A28.lean#L1372) ([70](A28.pdf#page=70)), [rowSpan](A28.lean#L1380) ([71](A28.pdf#page=71)) |
| [Theorem 7.2](A28.lean#L1390) | [flatLower](A28.lean#L1397) ([71](A28.pdf#page=71)), [secondLower](A28.lean#L1409) ([72](A28.pdf#page=72)) |
| [Theorem 7.3](A28.lean#L1429) | [pivotsAfter](A28.lean#L1436) ([73](A28.pdf#page=73)), [pivotIndependent](A28.lean#L1452) ([73](A28.pdf#page=73)), [pivotBound](A28.lean#L1457) ([74](A28.pdf#page=74)) |
| [Example 7.4](A28.lean#L1463) | [boolCover](A28.lean#L1473) ([74](A28.pdf#page=74)), [unitCover](A28.lean#L1476) ([74](A28.pdf#page=74)), [stepRank](A28.lean#L1480) ([74](A28.pdf#page=74)) |
| [Exercise 7.1](A28.lean#L1493) | [diagonalPivots](A28.lean#L1502) ([76](A28.pdf#page=76)) |
| [Exercise 7.2](A28.lean#L1522) | [singletonRows](A28.lean#L1531) ([77](A28.pdf#page=77)), [rotatedExample](A28.lean#L1543) ([77](A28.pdf#page=77)) |
| [Lemma 8.1](A28.lean#L1580) | [diagEntry](A28.lean#L1587) ([80](A28.pdf#page=80)), [diagRows](A28.lean#L1596) ([80](A28.pdf#page=80)), [diagUpper](A28.lean#L1612) ([80](A28.pdf#page=80)) |
| [Theorem 8.2](A28.lean#L1625) | [diagLower](A28.lean#L1632) ([81](A28.pdf#page=81)), [diagRank](A28.lean#L1642) ([82](A28.pdf#page=82)), [filteredRank](A28.lean#L1652) ([82](A28.pdf#page=82)) |
| [Corollary 8.3](A28.lean#L1666) | [viaDiagonal](A28.lean#L1673) ([83](A28.pdf#page=83)), [exactViaDiagonal](A28.lean#L1682) ([83](A28.pdf#page=83)) |
| [Theorem 8.4](A28.lean#L1694) | [noFiniteBound](A28.lean#L1703) ([84](A28.pdf#page=84)), [noFiniteRank](A28.lean#L1711) ([84](A28.pdf#page=84)) |
| [Lemma 8.5](A28.lean#L1728) | [longSupport](A28.lean#L1735) ([85](A28.pdf#page=85)) |
| [Theorem 8.6](A28.lean#L1762) | [finiteSupportTest](A28.lean#L1771) ([87](A28.pdf#page=87)) |
| [Exercise 8.1](A28.lean#L1798) | [diagSum](A28.lean#L1807) ([89](A28.pdf#page=89)), [sumSupport](A28.lean#L1814) ([89](A28.pdf#page=89)) |
| [Exercise 8.2](A28.lean#L1823) | [finitePiece](A28.lean#L1832) ([90](A28.pdf#page=90)) |
| [Lemma 9.1](A28.lean#L1913) | [linZero](A28.lean#L1922) ([94](A28.pdf#page=94)), [linAdd](A28.lean#L1928) ([94](A28.pdf#page=94)), [linScale](A28.lean#L1934) ([94](A28.pdf#page=94)), [linTerm](A28.lean#L1940) ([94](A28.pdf#page=94)) |
| [Theorem 9.2](A28.lean#L1949) | [pullGate](A28.lean#L1958) ([95](A28.pdf#page=95)), [execution](A28.lean#L1971) ([95](A28.pdf#page=95)), [probe](A28.lean#L1978) ([96](A28.pdf#page=96)), [correct](A28.lean#L1983) ([96](A28.pdf#page=96)) |
| [Corollary 9.3](A28.lean#L1996) | [costMeaning](A28.lean#L2003) ([96](A28.pdf#page=96)) |
| [Exercise 9.1](A28.lean#L2015) | [linAppend](A28.lean#L2024) ([98](A28.pdf#page=98)), [mergeInput](A28.lean#L2033) ([98](A28.pdf#page=98)) |
| [Exercise 9.2](A28.lean#L2042) | [zeroCost](A28.lean#L2051) ([99](A28.pdf#page=99)), [positiveWitness](A28.lean#L2063) ([99](A28.pdf#page=99)) |
| [Exercise 9.3](A28.lean#L2068) | [linWeights](A28.lean#L2080) ([100](A28.pdf#page=100)), [inputScale](A28.lean#L2091) ([100](A28.pdf#page=100)) |
| [Theorem 10.1](A28.lean#L2127) | [compiled](A28.lean#L2138) ([103](A28.pdf#page=103)), [transformCost](A28.lean#L2159) ([103](A28.pdf#page=103)) |
| [Lemma 10.2](A28.lean#L2171) | [expansion](A28.lean#L2186) ([104](A28.pdf#page=104)), [substitution](A28.lean#L2196) ([105](A28.pdf#page=105)) |
| [Proposition 10.3](A28.lean#L2202) | [singleRecode](A28.lean#L2209) ([105](A28.pdf#page=105)), [doubleRecode](A28.lean#L2218) ([105](A28.pdf#page=105)), [transformTwice](A28.lean#L2228) ([106](A28.pdf#page=106)) |
| [Exercise 10.1](A28.lean#L2239) | [readCost](A28.lean#L2254) ([107](A28.pdf#page=107)) |
| [Exercise 10.2](A28.lean#L2266) | [recoverCost](A28.lean#L2275) ([108](A28.pdf#page=108)) |
| [Exercise 10.3](A28.lean#L2291) | [scaleCost](A28.lean#L2303) ([109](A28.pdf#page=109)), [undoScale](A28.lean#L2313) ([109](A28.pdf#page=109)), [eraseOutput](A28.lean#L2326) ([110](A28.pdf#page=110)) |
| [Proposition 11.1](A28.lean#L2347) | [appendCoeff](A28.lean#L2354) ([112](A28.pdf#page=112)), [sumCost](A28.lean#L2367) ([112](A28.pdf#page=112)) |
| [Theorem 11.2](A28.lean#L2399) | [padded](A28.lean#L2408) ([114](A28.pdf#page=114)), [blockCost](A28.lean#L2417) ([114](A28.pdf#page=114)), [blockRead](A28.lean#L2424) ([114](A28.pdf#page=114)) |
| [Corollary 11.3](A28.lean#L2448) | [batchCost](A28.lean#L2455) ([116](A28.pdf#page=116)), [unbatch](A28.lean#L2464) ([116](A28.pdf#page=116)) |
| [Exercise 11.1](A28.lean#L2475) | [jointCost](A28.lean#L2492) ([118](A28.pdf#page=118)), [duplicated](A28.lean#L2503) ([119](A28.pdf#page=119)) |
| [Exercise 11.2](A28.lean#L2513) | [cancelSum](A28.lean#L2522) ([119](A28.pdf#page=119)), [independentNonzero](A28.lean#L2529) ([119](A28.pdf#page=119)) |
| [Theorem 12.1](A28.lean#L2574) | [threeTable](A28.lean#L2581) ([122](A28.pdf#page=122)), [polyCost](A28.lean#L2586) ([122](A28.pdf#page=122)), [polynomialProduct](A28.lean#L2589) ([122](A28.pdf#page=122)) |
| [Proposition 12.2](A28.lean#L2612) | [quotientTable](A28.lean#L2621) ([123](A28.pdf#page=123)), [quotientCost](A28.lean#L2629) ([123](A28.pdf#page=123)), [quotientProduct](A28.lean#L2634) ([124](A28.pdf#page=124)) |
| [Theorem 12.3](A28.lean#L2646) | [splitTable](A28.lean#L2657) ([124](A28.pdf#page=124)), [splitCost](A28.lean#L2663) ([125](A28.pdf#page=125)) |
| [Exercise 12.1](A28.lean#L2675) | [oneRelation](A28.lean#L2688) ([126](A28.pdf#page=126)), [notOne](A28.lean#L2700) ([126](A28.pdf#page=126)), [splitExact](A28.lean#L2708) ([126](A28.pdf#page=126)) |
| [Exercise 12.2](A28.lean#L2713) | [evaluationRule](A28.lean#L2722) ([127](A28.pdf#page=127)) |
| [Lemma 13.1](A28.lean#L2778) | [denseProduct](A28.lean#L2785) ([130](A28.pdf#page=130)), [denseUnit](A28.lean#L2793) ([130](A28.pdf#page=130)), [denseProbe](A28.lean#L2799) ([130](A28.pdf#page=130)), [denseEnough](A28.lean#L2804) ([130](A28.pdf#page=130)) |
| [Theorem 13.2](A28.lean#L2831) | [sevenRun](A28.lean#L2842) ([132](A28.pdf#page=132)), [sevenCoeff](A28.lean#L2849) ([132](A28.pdf#page=132)), [sevenCost](A28.lean#L2856) ([132](A28.pdf#page=132)) |
| [Exercise 13.1](A28.lean#L2866) | [dropWitness](A28.lean#L2875) ([134](A28.pdf#page=134)), [dropFirst](A28.lean#L2885) ([134](A28.pdf#page=134)) |
| [Exercise 13.2](A28.lean#L2893) | [exchangeCoeff](A28.lean#L2905) ([135](A28.pdf#page=135)), [exchangeCost](A28.lean#L2915) ([135](A28.pdf#page=135)), [eqFlip](A28.lean#L2923) ([135](A28.pdf#page=135)), [transposeCost](A28.lean#L2928) ([136](A28.pdf#page=136)) |
| [Exercise 13.3](A28.lean#L2943) | [orderingTest](A28.lean#L2952) ([137](A28.pdf#page=137)), [diagonalBlind](A28.lean#L2962) ([137](A28.pdf#page=137)) |
| [Lemma 14.1](A28.lean#L2997) | [partnerRow](A28.lean#L3008) ([140](A28.pdf#page=140)) |
| [Theorem 14.2](A28.lean#L3021) | [gridCoeff](A28.lean#L3034) ([141](A28.pdf#page=141)), [gridLength](A28.lean#L3049) ([141](A28.pdf#page=141)), [kronCost](A28.lean#L3059) ([141](A28.pdf#page=141)), [gridExecution](A28.lean#L3068) ([141](A28.pdf#page=141)) |
| [Corollary 14.3](A28.lean#L3090) | [unitCost](A28.lean#L3097) ([143](A28.pdf#page=143)), [powerCost](A28.lean#L3106) ([143](A28.pdf#page=143)), [polynomialPowers](A28.lean#L3115) ([143](A28.pdf#page=143)) |
| [Exercise 14.1](A28.lean#L3122) | [recoverFactor](A28.lean#L3131) ([144](A28.pdf#page=144)), [zeroPartner](A28.lean#L3144) ([144](A28.pdf#page=144)) |
| [Exercise 14.2](A28.lean#L3154) | [kronFlip](A28.lean#L3163) ([145](A28.pdf#page=145)), [factorSymmetry](A28.lean#L3173) ([145](A28.pdf#page=145)) |
| [Theorem 15.1](A28.lean#L3200) | [pairBit](A28.lean#L3209) ([148](A28.pdf#page=148)), [regroup](A28.lean#L3214) ([148](A28.pdf#page=148)), [matrixProduct](A28.lean#L3223) ([148](A28.pdf#page=148)) |
| [Corollary 15.2](A28.lean#L3235) | [singletonMM](A28.lean#L3250) ([149](A28.pdf#page=149)), [booleanPower](A28.lean#L3259) ([149](A28.pdf#page=149)), [binaryMatrix](A28.lean#L3268) ([149](A28.pdf#page=149)) |
| [Proposition 15.3](A28.lean#L3275) | [cycleValue](A28.lean#L3286) ([150](A28.pdf#page=150)), [cycleCost](A28.lean#L3296) ([150](A28.pdf#page=150)) |
| [Lemma 15.4](A28.lean#L3309) | [injectedBit](A28.lean#L3316) ([151](A28.pdf#page=151)), [axesCost](A28.lean#L3322) ([151](A28.pdf#page=151)) |
| [Theorem 15.5](A28.lean#L3338) | [rotateBack](A28.lean#L3353) ([152](A28.pdf#page=152)), [squareFromRectangle](A28.lean#L3356) ([152](A28.pdf#page=152)) |
| [Exercise 15.1](A28.lean#L3378) | [binaryCount](A28.lean#L3393) ([154](A28.pdf#page=154)), [binaryComplete](A28.lean#L3404) ([154](A28.pdf#page=154)), [binaryDistinct](A28.lean#L3414) ([155](A28.pdf#page=155)) |
| [Exercise 15.2](A28.lean#L3428) | [paddedRectangle](A28.lean#L3437) ([155](A28.pdf#page=155)) |
| [Theorem 16.1](A28.lean#L3477) | [labelReading](A28.lean#L3484) ([158](A28.pdf#page=158)), [hostCost](A28.lean#L3495) ([158](A28.pdf#page=158)) |
| [Lemma 16.2](A28.lean#L3527) | [bitLaws](A28.lean#L3534) ([160](A28.pdf#page=160)), [pairLaws](A28.lean#L3538) ([160](A28.pdf#page=160)), [parityLaws](A28.lean#L3549) ([160](A28.pdf#page=160)), [ordinaryTable](A28.lean#L3552) ([160](A28.pdf#page=160)) |
| [Proposition 16.3](A28.lean#L3570) | [bitTable](A28.lean#L3577) ([161](A28.pdf#page=161)), [pairedTable](A28.lean#L3582) ([161](A28.pdf#page=161)), [trioCost](A28.lean#L3589) ([161](A28.pdf#page=161)) |
| [Theorem 16.4](A28.lean#L3595) | [parityLabels](A28.lean#L3610) ([162](A28.pdf#page=162)), [viaParity](A28.lean#L3615) ([162](A28.pdf#page=162)) |
| [Exercise 16.1](A28.lean#L3627) | [noCollision](A28.lean#L3636) ([164](A28.pdf#page=164)) |
| [Exercise 16.2](A28.lean#L3648) | [intendedOnly](A28.lean#L3660) ([165](A28.pdf#page=165)), [unwantedLabel](A28.lean#L3665) ([165](A28.pdf#page=165)) |
| [Exercise 16.3](A28.lean#L3672) | [parityPower](A28.lean#L3681) ([166](A28.pdf#page=166)), [compareRoutes](A28.lean#L3685) ([166](A28.pdf#page=166)) |
| [Proposition 17.1](A28.lean#L3759) | [weaken](A28.lean#L3766) ([170](A28.pdf#page=170)), [zeroFits](A28.lean#L3771) ([170](A28.pdf#page=170)), [oneFits](A28.lean#L3781) ([171](A28.pdf#page=171)), [oneExact](A28.lean#L3786) ([171](A28.pdf#page=171)) |
| [Theorem 17.2](A28.lean#L3797) | [packAppend](A28.lean#L3804) ([171](A28.pdf#page=171)), [addFits](A28.lean#L3813) ([172](A28.pdf#page=172)), [scaleValue](A28.lean#L3826) ([172](A28.pdf#page=172)), [scalePack](A28.lean#L3831) ([172](A28.pdf#page=172)), [scaleFits](A28.lean#L3840) ([172](A28.pdf#page=172)) |
| [Exercise 17.1](A28.lean#L3854) | [productBudget](A28.lean#L3870) ([174](A28.pdf#page=174)) |
| [Exercise 17.2](A28.lean#L3881) | [combineFirst](A28.lean#L3890) ([175](A28.pdf#page=175)), [deletePair](A28.lean#L3896) ([175](A28.pdf#page=175)) |
| [Exercise 17.3](A28.lean#L3904) | [scaleExact](A28.lean#L3913) ([176](A28.pdf#page=176)) |
| [Theorem 18.1](A28.lean#L3940) | [pullValue](A28.lean#L3955) ([179](A28.pdf#page=179)), [pullPack](A28.lean#L3959) ([179](A28.pdf#page=179)), [pullFits](A28.lean#L3968) ([179](A28.pdf#page=179)), [mutualFits](A28.lean#L3975) ([179](A28.pdf#page=179)) |
| [Theorem 18.2](A28.lean#L3993) | [turnValue](A28.lean#L4008) ([181](A28.pdf#page=181)), [turnPack](A28.lean#L4012) ([181](A28.pdf#page=181)), [turnFits](A28.lean#L4021) ([181](A28.pdf#page=181)), [turnIff](A28.lean#L4027) ([181](A28.pdf#page=181)) |
| [Exercise 18.1](A28.lean#L4037) | [pullTwice](A28.lean#L4046) ([183](A28.pdf#page=183)), [turnPull](A28.lean#L4052) ([183](A28.pdf#page=183)) |
| [Exercise 18.2](A28.lean#L4057) | [sectionExact](A28.lean#L4066) ([184](A28.pdf#page=184)) |
| [Exercise 18.3](A28.lean#L4079) | [singlePick](A28.lean#L4094) ([184](A28.pdf#page=184)), [strictSelection](A28.lean#L4100) ([185](A28.pdf#page=185)) |
| [Lemma 19.1](A28.lean#L4127) | [sweepValue](A28.lean#L4142) ([187](A28.pdf#page=187)), [sweepPack](A28.lean#L4147) ([188](A28.pdf#page=188)) |
| [Proposition 19.2](A28.lean#L4162) | [discard](A28.lean#L4176) ([189](A28.pdf#page=189)) |
| [Lemma 19.3](A28.lean#L4197) | [pivotVanish](A28.lean#L4210) ([190](A28.pdf#page=190)), [sweepAgree](A28.lean#L4218) ([190](A28.pdf#page=190)), [keepDiagonal](A28.lean#L4225) ([190](A28.pdf#page=190)) |
| [Exercise 19.1](A28.lean#L4239) | [omitInactive](A28.lean#L4248) ([192](A28.pdf#page=192)) |
| [Exercise 19.2](A28.lean#L4258) | [zeroPlane](A28.lean#L4267) ([192](A28.pdf#page=192)), [sweepTwice](A28.lean#L4277) ([193](A28.pdf#page=193)), [lostPivot](A28.lean#L4285) ([193](A28.pdf#page=193)) |
| [Exercise 19.3](A28.lean#L4293) | [unchangedPivot](A28.lean#L4304) ([194](A28.pdf#page=194)), [undoSweep](A28.lean#L4310) ([194](A28.pdf#page=194)), [sweepFits](A28.lean#L4317) ([194](A28.pdf#page=194)), [reversibleSweep](A28.lean#L4324) ([194](A28.pdf#page=194)) |
| [Lemma 20.1](A28.lean#L4341) | [rotateDiagonal](A28.lean#L4352) ([196](A28.pdf#page=196)), [spinDiagonal](A28.lean#L4358) ([196](A28.pdf#page=196)), [reduceFirst](A28.lean#L4368) ([197](A28.pdf#page=197)), [reduceOne](A28.lean#L4393) ([197](A28.pdf#page=197)) |
| [Theorem 20.2](A28.lean#L4407) | [emptyTest](A28.lean#L4414) ([198](A28.pdf#page=198)), [diagonalBound](A28.lean#L4422) ([198](A28.pdf#page=198)) |
| [Corollary 20.3](A28.lean#L4443) | [matchingBound](A28.lean#L4454) ([199](A28.pdf#page=199)) |
| [Exercise 20.1](A28.lean#L4466) | [axesInjective](A28.lean#L4475) ([201](A28.pdf#page=201)) |
| [Exercise 20.2](A28.lean#L4493) | [repeatedLabel](A28.lean#L4502) ([202](A28.pdf#page=202)) |
| [Exercise 20.3](A28.lean#L4524) | [replaceWeights](A28.lean#L4533) ([204](A28.pdf#page=204)), [unequalBudgets](A28.lean#L4547) ([204](A28.pdf#page=204)) |
| [Lemma 21.1](A28.lean#L4573) | [maskFirst](A28.lean#L4591) ([207](A28.pdf#page=207)), [maskSecond](A28.lean#L4613) ([207](A28.pdf#page=207)), [maskThird](A28.lean#L4617) ([207](A28.pdf#page=207)) |
| [Theorem 21.2](A28.lean#L4626) | [coverSplit](A28.lean#L4644) ([209](A28.pdf#page=209)), [coverFits](A28.lean#L4667) ([209](A28.pdf#page=209)) |
| [Theorem 21.3](A28.lean#L4678) | [firstSupport](A28.lean#L4685) ([210](A28.pdf#page=210)), [sharpDiagonal](A28.lean#L4691) ([210](A28.pdf#page=210)) |
| [Exercise 21.1](A28.lean#L4701) | [weightedDiagonal](A28.lean#L4714) ([211](A28.pdf#page=211)) |
| [Exercise 21.2](A28.lean#L4727) | [sandwich](A28.lean#L4736) ([212](A28.pdf#page=212)), [meet](A28.lean#L4741) ([212](A28.pdf#page=212)) |
| [Exercise 21.3](A28.lean#L4750) | [missedBit](A28.lean#L4759) ([213](A28.pdf#page=213)), [fullCosts](A28.lean#L4770) ([214](A28.pdf#page=214)) |
| [Lemma 22.1](A28.lean#L4806) | [partTest](A28.lean#L4837) ([217](A28.pdf#page=217)), [scanTotals](A28.lean#L4843) ([217](A28.pdf#page=217)), [partTotals](A28.lean#L4862) ([218](A28.pdf#page=218)) |
| [Theorem 22.2](A28.lean#L4874) | [lightCover](A28.lean#L4886) ([219](A28.pdf#page=219)), [lightFits](A28.lean#L4896) ([219](A28.pdf#page=219)), [catalogueBound](A28.lean#L4903) ([219](A28.pdf#page=219)) |
| [Exercise 22.1](A28.lean#L4916) | [twoAllocations](A28.lean#L4933) ([221](A28.pdf#page=221)) |
| [Exercise 22.2](A28.lean#L4942) | [oddForward](A28.lean#L4953) ([222](A28.pdf#page=222)), [oddException](A28.lean#L4969) ([222](A28.pdf#page=222)), [oddTight](A28.lean#L4974) ([223](A28.pdf#page=223)) |
| [Exercise 22.3](A28.lean#L4998) | [oddCatalogue](A28.lean#L5016) ([224](A28.pdf#page=224)) |
| [Lemma 23.1](A28.lean#L5041) | [wordsSpec](A28.lean#L5053) ([226](A28.pdf#page=226)), [prefixDistinct](A28.lean#L5063) ([226](A28.pdf#page=226)), [wordsDistinct](A28.lean#L5073) ([227](A28.pdf#page=227)) |
| [Proposition 23.2](A28.lean#L5089) | [countDigits](A28.lean#L5110) ([228](A28.pdf#page=228)), [sumAppend](A28.lean#L5121) ([228](A28.pdf#page=228)), [sumPrefix](A28.lean#L5127) ([228](A28.pdf#page=228)), [sumWords](A28.lean#L5134) ([229](A28.pdf#page=229)) |
| [Theorem 23.3](A28.lean#L5148) | [payFilter](A28.lean#L5162) ([230](A28.pdf#page=230)), [tailBound](A28.lean#L5181) ([230](A28.pdf#page=230)) |
| [Exercise 23.1](A28.lean#L5194) | [lightSpec](A28.lean#L5203) ([232](A28.pdf#page=232)), [lightComplete](A28.lean#L5208) ([232](A28.pdf#page=232)) |
| [Exercise 23.2](A28.lean#L5213) | [unitBank](A28.lean#L5222) ([232](A28.pdf#page=232)), [cubeCount](A28.lean#L5229) ([232](A28.pdf#page=232)), [unitTail](A28.lean#L5232) ([233](A28.pdf#page=233)) |
| [Exercise 23.3](A28.lean#L5239) | [ledgerThree](A28.lean#L5248) ([233](A28.pdf#page=233)) |
| [Theorem 24.1](A28.lean#L5265) | [finiteBound](A28.lean#L5280) ([235](A28.pdf#page=235)), [blockBound](A28.lean#L5289) ([236](A28.pdf#page=236)) |
| [Theorem 24.2](A28.lean#L5302) | [sevenBlocks](A28.lean#L5319) ([237](A28.pdf#page=237)), [saving](A28.lean#L5326) ([237](A28.pdf#page=237)), [density](A28.lean#L5340) ([237](A28.pdf#page=237)) |
| [Corollary 24.3](A28.lean#L5350) | [parityFinite](A28.lean#L5357) ([238](A28.pdf#page=238)), [parityDensity](A28.lean#L5362) ([238](A28.pdf#page=238)) |
| [Exercise 24.1](A28.lean#L5370) | [lengthTwentyOne](A28.lean#L5379) ([239](A28.pdf#page=239)) |
| [Exercise 24.2](A28.lean#L5387) | [balanced](A28.lean#L5396) ([240](A28.pdf#page=240)) |
| [Exercise 24.3](A28.lean#L5412) | [threeCredit](A28.lean#L5421) ([241](A28.pdf#page=241)), [compareCredits](A28.lean#L5429) ([241](A28.pdf#page=241)) |
| [Exercise 24.4](A28.lean#L5435) | [parityGap](A28.lean#L5450) ([243](A28.pdf#page=243)) |
| [Lemma 25.1](A28.lean#L5513) | [rightZero](A28.lean#L5520) ([246](A28.pdf#page=246)), [atomCost](A28.lean#L5525) ([246](A28.pdf#page=246)), [costOne](A28.lean#L5529) ([246](A28.pdf#page=246)), [padCost](A28.lean#L5538) ([246](A28.pdf#page=246)) |
| [Theorem 25.2](A28.lean#L5552) | [addCost](A28.lean#L5563) ([248](A28.pdf#page=248)), [scaleCost](A28.lean#L5582) ([248](A28.pdf#page=248)) |
| [Exercise 25.1](A28.lean#L5609) | [visible](A28.lean#L5618) ([250](A28.pdf#page=250)), [atomExact](A28.lean#L5626) ([250](A28.pdf#page=250)) |
| [Exercise 25.2](A28.lean#L5632) | [scaleIff](A28.lean#L5641) ([251](A28.pdf#page=251)) |
| [Proposition 26.1](A28.lean#L5679) | [threeTerms](A28.lean#L5690) ([254](A28.pdf#page=254)), [faces](A28.lean#L5694) ([254](A28.pdf#page=254)), [wDet](A28.lean#L5705) ([254](A28.pdf#page=254)), [singular](A28.lean#L5711) ([254](A28.pdf#page=254)) |
| [Lemma 26.2](A28.lean#L5721) | [outerDet](A28.lean#L5728) ([255](A28.pdf#page=255)), [annihilate](A28.lean#L5733) ([255](A28.pdf#page=255)) |
| [Theorem 26.3](A28.lean#L5747) | [forcedZero](A28.lean#L5754) ([256](A28.pdf#page=256)), [swapTerms](A28.lean#L5761) ([256](A28.pdf#page=256)), [noTwo](A28.lean#L5765) ([256](A28.pdf#page=256)), [exactW](A28.lean#L5775) ([256](A28.pdf#page=256)) |
| [Exercise 26.1](A28.lean#L5788) | [diagonalPencil](A28.lean#L5799) ([258](A28.pdf#page=258)) |
| [Exercise 26.2](A28.lean#L5806) | [oneDet](A28.lean#L5815) ([258](A28.pdf#page=258)), [peaksExact](A28.lean#L5826) ([258](A28.pdf#page=258)) |
| [Theorem 27.1](A28.lean#L5855) | [secant](A28.lean#L5866) ([260](A28.pdf#page=260)), [twoNearby](A28.lean#L5874) ([260](A28.pdf#page=260)) |
| [Proposition 27.2](A28.lean#L5900) | [closePath](A28.lean#L5907) ([262](A28.pdf#page=262)), [smallSquare](A28.lean#L5914) ([262](A28.pdf#page=262)), [arbitrarilyClose](A28.lean#L5926) ([262](A28.pdf#page=262)) |
| [Theorem 27.3](A28.lean#L5935) | [zeroDistance](A28.lean#L5942) ([263](A28.pdf#page=263)), [noBest](A28.lean#L5948) ([263](A28.pdf#page=263)) |
| [Exercise 27.1](A28.lean#L5967) | [cornerBound](A28.lean#L5976) ([264](A28.pdf#page=264)) |
| [Exercise 27.2](A28.lean#L5983) | [firstFace](A28.lean#L5992) ([265](A28.pdf#page=265)), [pathNotOne](A28.lean#L5998) ([265](A28.pdf#page=265)) |
| [Lemma 28.1](A28.lean#L6026) | [degConst](A28.lean#L6035) ([267](A28.pdf#page=267)), [degStep](A28.lean#L6043) ([268](A28.pdf#page=268)), [degLift](A28.lean#L6057) ([268](A28.pdf#page=268)), [degAdd](A28.lean#L6063) ([268](A28.pdf#page=268)), [degScale](A28.lean#L6081) ([269](A28.pdf#page=269)) |
| [Theorem 28.2](A28.lean#L6103) | [degMul](A28.lean#L6114) ([270](A28.pdf#page=270)) |
| [Exercise 28.1](A28.lean#L6148) | [degLine](A28.lean#L6157) ([271](A28.pdf#page=271)), [degEven](A28.lean#L6162) ([271](A28.pdf#page=271)) |
| [Exercise 28.2](A28.lean#L6168) | [sharpLine](A28.lean#L6177) ([272](A28.pdf#page=272)) |
| [Lemma 29.1](A28.lean#L6194) | [vanish](A28.lean#L6203) ([274](A28.pdf#page=274)) |
| [Proposition 29.2](A28.lean#L6239) | [exactToBorder](A28.lean#L6246) ([276](A28.pdf#page=276)), [borderZero](A28.lean#L6251) ([276](A28.pdf#page=276)) |
| [Theorem 29.3](A28.lean#L6264) | [faceDegree](A28.lean#L6271) ([277](A28.pdf#page=277)), [persists](A28.lean#L6289) ([277](A28.pdf#page=277)) |
| [Theorem 29.4](A28.lean#L6302) | [startPath](A28.lean#L6309) ([278](A28.pdf#page=278)), [borderW](A28.lean#L6314) ([278](A28.pdf#page=278)) |
| [Exercise 29.1](A28.lean#L6339) | [combineCost](A28.lean#L6351) ([280](A28.pdf#page=280)), [combineBorder](A28.lean#L6360) ([280](A28.pdf#page=280)), [peaksPersist](A28.lean#L6367) ([280](A28.pdf#page=280)) |
| [Exercise 29.2](A28.lean#L6374) | [padBorder](A28.lean#L6383) ([281](A28.pdf#page=281)) |
| [Lemma 30.1](A28.lean#L6409) | [atomGrouped](A28.lean#L6416) ([283](A28.pdf#page=283)) |
| [Theorem 30.2](A28.lean#L6436) | [groupedCost](A28.lean#L6443) ([284](A28.pdf#page=284)) |
| [Theorem 30.3](A28.lean#L6479) | [powerCost](A28.lean#L6488) ([286](A28.pdf#page=286)), [powerDegree](A28.lean#L6502) ([287](A28.pdf#page=287)) |
| [Exercise 30.1](A28.lean#L6521) | [borderPower](A28.lean#L6530) ([288](A28.pdf#page=288)) |
| [Exercise 30.2](A28.lean#L6538) | [visiblePair](A28.lean#L6547) ([289](A28.pdf#page=289)) |
| [Lemma 31.1](A28.lean#L6589) | [sampleShift](A28.lean#L6598) ([292](A28.pdf#page=292)) |
| [Theorem 31.2](A28.lean#L6618) | [exactExtend](A28.lean#L6625) ([293](A28.pdf#page=293)) |
| [Theorem 31.3](A28.lean#L6645) | [ruleExists](A28.lean#L6654) ([294](A28.pdf#page=294)) |
| [Exercise 31.1](A28.lean#L6692) | [squareNodes](A28.lean#L6703) ([296](A28.pdf#page=296)) |
| [Exercise 31.2](A28.lean#L6711) | [linearNodes](A28.lean#L6720) ([297](A28.pdf#page=297)) |
| [Lemma 32.1](A28.lean#L6750) | [readEntry](A28.lean#L6757) ([299](A28.pdf#page=299)), [recover](A28.lean#L6767) ([299](A28.pdf#page=299)), [recoverCost](A28.lean#L6774) ([300](A28.pdf#page=300)) |
| [Theorem 32.2](A28.lean#L6790) | [specializeCost](A28.lean#L6803) ([301](A28.pdf#page=301)), [specializePower](A28.lean#L6811) ([301](A28.pdf#page=301)) |
| [Theorem 32.3](A28.lean#L6823) | [squareCost](A28.lean#L6832) ([302](A28.pdf#page=302)), [savedPower](A28.lean#L6837) ([302](A28.pdf#page=302)), [strictSaving](A28.lean#L6843) ([302](A28.pdf#page=302)) |
| [Exercise 32.1](A28.lean#L6868) | [twoSamples](A28.lean#L6877) ([304](A28.pdf#page=304)) |
| [Exercise 32.2](A28.lean#L6893) | [uniformDegree](A28.lean#L6902) ([305](A28.pdf#page=305)) |
| [Proposition 33.1](A28.lean#L6950) | [decodeCompile](A28.lean#L6959) ([308](A28.pdf#page=308)), [compileDecode](A28.lean#L6967) ([308](A28.pdf#page=308)), [sizes](A28.lean#L6975) ([308](A28.pdf#page=308)), [compiledEntries](A28.lean#L6980) ([308](A28.pdf#page=308)), [decodedEntries](A28.lean#L6990) ([309](A28.pdf#page=309)), [compiledAnswers](A28.lean#L6994) ([309](A28.pdf#page=309)) |
| [Theorem 33.2](A28.lean#L7003) | [budgetBridge](A28.lean#L7019) ([310](A28.pdf#page=310)), [lowerBridge](A28.lean#L7029) ([310](A28.pdf#page=310)), [optimalBridge](A28.lean#L7042) ([311](A28.pdf#page=311)) |
| [Theorem 33.3](A28.lean#L7061) | [matrixFloor](A28.lean#L7070) ([312](A28.pdf#page=312)), [matrixInterval](A28.lean#L7082) ([313](A28.pdf#page=313)) |
| [Exercise 33.1](A28.lean#L7096) | [diagonalOptimal](A28.lean#L7105) ([314](A28.pdf#page=314)), [noUniformList](A28.lean#L7111) ([314](A28.pdf#page=314)) |
| [Exercise 33.2](A28.lean#L7119) | [splitRank](A28.lean#L7128) ([315](A28.pdf#page=315)) |
| [Proposition 34.1](A28.lean#L7152) | [translateSum](A28.lean#L7164) ([317](A28.pdf#page=317)), [compareUpper](A28.lean#L7174) ([317](A28.pdf#page=317)), [compareExact](A28.lean#L7181) ([318](A28.pdf#page=318)) |
| [Lemma 34.2](A28.lean#L7190) | [testSum](A28.lean#L7210) ([319](A28.pdf#page=319)), [planeLower](A28.lean#L7224) ([319](A28.pdf#page=319)) |
| [Theorem 34.3](A28.lean#L7244) | [panelRanks](A28.lean#L7258) ([321](A28.pdf#page=321)), [everyGap](A28.lean#L7287) ([321](A28.pdf#page=321)) |
| [Exercise 34.1](A28.lean#L7302) | [infiniteGap](A28.lean#L7315) ([323](A28.pdf#page=323)) |
| [Exercise 34.2](A28.lean#L7332) | [sameDiagonal](A28.lean#L7341) ([324](A28.pdf#page=324)) |
| [Exercise 34.3](A28.lean#L7357) | [testIncreases](A28.lean#L7366) ([325](A28.pdf#page=325)) |
| [Theorem 35.1](A28.lean#L7405) | [listCost](A28.lean#L7414) ([327](A28.pdf#page=327)), [costList](A28.lean#L7421) ([328](A28.pdf#page=328)), [equivalent](A28.lean#L7435) ([328](A28.pdf#page=328)) |
| [Corollary 35.2](A28.lean#L7445) | [lowerCosts](A28.lean#L7452) ([329](A28.pdf#page=329)), [rankCosts](A28.lean#L7466) ([329](A28.pdf#page=329)) |
| [Theorem 35.3](A28.lean#L7474) | [rankW](A28.lean#L7485) ([330](A28.pdf#page=330)), [rankPower](A28.lean#L7488) ([330](A28.pdf#page=330)), [strictPower](A28.lean#L7493) ([330](A28.pdf#page=330)), [rankGrouped](A28.lean#L7498) ([330](A28.pdf#page=330)) |
| [Lemma 35.4](A28.lean#L7511) | [firstCopy](A28.lean#L7518) ([331](A28.pdf#page=331)) |
| [Theorem 35.5](A28.lean#L7542) | [extractDrop](A28.lean#L7553) ([333](A28.pdf#page=333)) |
| [Exercise 35.1](A28.lean#L7577) | [pathRanks](A28.lean#L7586) ([334](A28.pdf#page=334)) |
| [Exercise 35.2](A28.lean#L7595) | [strictPair](A28.lean#L7604) ([335](A28.pdf#page=335)) |
