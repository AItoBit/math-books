# X13 · Proof coverage

211 arguments including 90 worked solutions. All 481 Lean theorem declarations appear exactly once. The first link goes to the statement. The remaining links give the formal declarations and the pages where their code begins.

The audit checks the structure and completeness of this map and the Lean dependencies. Correspondence between natural language and a formal specification is a matter for mathematical review. References to outside research are reading notes.

| Argument | Lean 4 declarations and PDF pages |
| --- | --- |
| [Lemma 1.1](X13.lean#L98) | [sideInc](X13.lean#L105) ([16](X13.pdf#page=16)), [countInc](X13.lean#L111) ([17](X13.pdf#page=17)) |
| [Proposition 1.2](X13.lean#L124) | [sideCup](X13.lean#L133) ([17](X13.pdf#page=17)), [sideCap](X13.lean#L137) ([17](X13.pdf#page=17)), [countBalance](X13.lean#L141) ([18](X13.pdf#page=18)) |
| [Theorem 1.3](X13.lean#L160) | [bothInside](X13.lean#L173) ([19](X13.pdf#page=19)), [splitCount](X13.lean#L179) ([19](X13.pdf#page=19)), [projectionBounds](X13.lean#L183) ([19](X13.pdf#page=19)) |
| [Exercise 1.1](X13.lean#L199) | [countFull](X13.lean#L210) ([21](X13.pdf#page=21)), [wordBound](X13.lean#L218) ([21](X13.pdf#page=21)) |
| [Exercise 1.2](X13.lean#L223) | [countPositive](X13.lean#L232) ([22](X13.pdf#page=22)), [projectionExact](X13.lean#L261) ([23](X13.pdf#page=23)) |
| [Lemma 2.1](X13.lean#L296) | [realizeSkip](X13.lean#L303) ([26](X13.pdf#page=26)), [realizeKeep](X13.lean#L319) ([26](X13.pdf#page=26)) |
| [Theorem 2.2](X13.lean#L351) | [skipShadow](X13.lean#L360) ([28](X13.pdf#page=28)), [keepShadow](X13.lean#L364) ([28](X13.pdf#page=28)), [shadowCorrect](X13.lean#L369) ([28](X13.pdf#page=28)) |
| [Corollary 2.3](X13.lean#L412) | [shadowInc](X13.lean#L419) ([30](X13.pdf#page=30)) |
| [Exercise 2.1](X13.lean#L435) | [blankAgreement](X13.lean#L448) ([31](X13.pdf#page=31)), [blankShattered](X13.lean#L457) ([32](X13.pdf#page=32)) |
| [Exercise 2.2](X13.lean#L468) | [constantShatters](X13.lean#L480) ([32](X13.pdf#page=32)), [noSharedSuffix](X13.lean#L489) ([33](X13.pdf#page=33)) |
| [Lemma 3.1](X13.lean#L507) | [bothLeft](X13.lean#L514) ([35](X13.pdf#page=35)), [bothRight](X13.lean#L520) ([35](X13.pdf#page=35)), [shadowBoth](X13.lean#L526) ([36](X13.pdf#page=36)) |
| [Theorem 3.2](X13.lean#L535) | [countShadow](X13.lean#L544) ([36](X13.pdf#page=36)) |
| [Lemma 3.3](X13.lean#L581) | [ballLeft](X13.lean#L588) ([38](X13.pdf#page=38)), [ballRight](X13.lean#L593) ([38](X13.pdf#page=38)), [ballEmpty](X13.lean#L598) ([38](X13.pdf#page=38)), [ballSize](X13.lean#L605) ([38](X13.pdf#page=38)) |
| [Theorem 3.4](X13.lean#L625) | [shadowBudget](X13.lean#L634) ([39](X13.pdf#page=39)), [sauerShelah](X13.lean#L640) ([39](X13.pdf#page=39)) |
| [Exercise 3.1](X13.lean#L651) | [pascalZero](X13.lean#L660) ([40](X13.pdf#page=40)), [pascalOne](X13.lean#L663) ([40](X13.pdf#page=40)), [pascalTwo](X13.lean#L668) ([40](X13.pdf#page=40)), [linearTrace](X13.lean#L673) ([41](X13.pdf#page=41)) |
| [Exercise 3.2](X13.lean#L679) | [weightBound](X13.lean#L688) ([41](X13.pdf#page=41)), [pascalFull](X13.lean#L694) ([41](X13.pdf#page=41)) |
| [Theorem 4.1](X13.lean#L732) | [lowComp](X13.lean#L723) ([43](X13.pdf#page=43)), [highComp](X13.lean#L727) ([43](X13.pdf#page=43)), [sizeCompress](X13.lean#L739) ([44](X13.pdf#page=44)), [compInShadow](X13.lean#L746) ([44](X13.pdf#page=44)) |
| [Lemma 4.2](X13.lean#L759) | [compInc](X13.lean#L766) ([45](X13.pdf#page=45)), [nestedComp](X13.lean#L788) ([45](X13.pdf#page=45)) |
| [Lemma 4.3](X13.lean#L798) | [absorbCup](X13.lean#L805) ([46](X13.pdf#page=46)), [absorbCap](X13.lean#L812) ([46](X13.pdf#page=46)), [fixedShadow](X13.lean#L819) ([47](X13.pdf#page=47)) |
| [Theorem 4.4](X13.lean#L836) | [compressedFixed](X13.lean#L843) ([48](X13.pdf#page=48)), [noNewMasks](X13.lean#L852) ([48](X13.pdf#page=48)) |
| [Exercise 4.1](X13.lean#L864) | [rightBudget](X13.lean#L873) ([49](X13.pdf#page=49)), [ballFixed](X13.lean#L881) ([50](X13.pdf#page=50)) |
| [Exercise 4.2](X13.lean#L895) | [ballBelow](X13.lean#L904) ([50](X13.pdf#page=50)), [sharpTrace](X13.lean#L909) ([51](X13.pdf#page=51)) |
| [Lemma 5.1](X13.lean#L952) | [retainMem](X13.lean#L959) ([54](X13.pdf#page=54)), [traceMem](X13.lean#L964) ([54](X13.pdf#page=54)), [traceSection](X13.lean#L970) ([54](X13.pdf#page=54)) |
| [Theorem 5.2](X13.lean#L985) | [retainSplit](X13.lean#L994) ([55](X13.pdf#page=55)), [traceBound](X13.lean#L1004) ([56](X13.pdf#page=56)) |
| [Theorem 5.3](X13.lean#L1036) | [versionMem](X13.lean#L1045) ([57](X13.pdf#page=57)), [versionAppend](X13.lean#L1055) ([58](X13.pdf#page=58)) |
| [Exercise 5.1](X13.lean#L1066) | [retainTwice](X13.lean#L1075) ([58](X13.pdf#page=58)), [conflict](X13.lean#L1083) ([59](X13.pdf#page=59)) |
| [Exercise 5.2](X13.lean#L1093) | [sameSurvivors](X13.lean#L1102) ([59](X13.pdf#page=59)), [sameFuture](X13.lean#L1107) ([60](X13.pdf#page=60)) |
| [Lemma 6.1](X13.lean#L1147) | [errorsAppend](X13.lean#L1154) ([63](X13.pdf#page=63)), [movesRetain](X13.lean#L1165) ([63](X13.pdf#page=63)) |
| [Proposition 6.2](X13.lean#L1192) | [retainedLength](X13.lean#L1199) ([65](X13.pdf#page=65)), [majorityPays](X13.lean#L1204) ([65](X13.pdf#page=65)) |
| [Theorem 6.3](X13.lean#L1213) | [chargeProduct](X13.lean#L1222) ([66](X13.pdf#page=66)) |
| [Corollary 6.4](X13.lean#L1236) | [survivorLength](X13.lean#L1243) ([67](X13.pdf#page=67)), [halving](X13.lean#L1250) ([67](X13.pdf#page=67)), [strictMistakes](X13.lean#L1260) ([67](X13.pdf#page=67)) |
| [Exercise 6.1](X13.lean#L1279) | [singletonClean](X13.lean#L1288) ([69](X13.pdf#page=69)), [tiedMistake](X13.lean#L1296) ([69](X13.pdf#page=69)) |
| [Exercise 6.2](X13.lean#L1304) | [multipleSurvivors](X13.lean#L1313) ([70](X13.pdf#page=70)), [majorityClean](X13.lean#L1319) ([70](X13.pdf#page=70)) |
| [Lemma 7.1](X13.lean#L1359) | [narrowRetain](X13.lean#L1366) ([73](X13.pdf#page=73)), [treeMono](X13.lean#L1373) ([73](X13.pdf#page=73)), [treeBefore](X13.lean#L1385) ([73](X13.pdf#page=73)), [treeShorter](X13.lean#L1392) ([73](X13.pdf#page=73)) |
| [Proposition 7.2](X13.lean#L1398) | [treeSize](X13.lean#L1405) ([74](X13.pdf#page=74)) |
| [Theorem 7.3](X13.lean#L1426) | [treeForces](X13.lean#L1433) ([76](X13.pdf#page=76)) |
| [Corollary 7.4](X13.lean#L1457) | [noDeepTree](X13.lean#L1464) ([77](X13.pdf#page=77)) |
| [Exercise 7.1](X13.lean#L1480) | [treeOfTrace](X13.lean#L1489) ([78](X13.pdf#page=78)) |
| [Exercise 7.2](X13.lean#L1507) | [fourComplete](X13.lean#L1519) ([79](X13.pdf#page=79)), [fourSharp](X13.lean#L1529) ([80](X13.pdf#page=80)) |
| [Lemma 8.1](X13.lean#L1568) | [testSpec](X13.lean#L1575) ([83](X13.pdf#page=83)) |
| [Lemma 8.2](X13.lean#L1613) | [wrongBranch](X13.lean#L1620) ([84](X13.pdf#page=84)) |
| [Theorem 8.3](X13.lean#L1633) | [livePool](X13.lean#L1642) ([85](X13.pdf#page=85)), [budgetBound](X13.lean#L1647) ([86](X13.pdf#page=86)) |
| [Corollary 8.4](X13.lean#L1674) | [exactBudget](X13.lean#L1681) ([87](X13.pdf#page=87)), [matchCompetitor](X13.lean#L1689) ([87](X13.pdf#page=87)) |
| [Exercise 8.1](X13.lean#L1704) | [samePrediction](X13.lean#L1713) ([88](X13.pdf#page=88)) |
| [Exercise 8.2](X13.lean#L1722) | [uniquePositiveDepth](X13.lean#L1735) ([89](X13.pdf#page=89)), [oneEnough](X13.lean#L1745) ([89](X13.pdf#page=89)) |
| [Lemma 9.1](X13.lean#L1785) | [dotSwap](X13.lean#L1796) ([92](X13.pdf#page=92)), [dotAdd](X13.lean#L1801) ([92](X13.pdf#page=92)), [dotSub](X13.lean#L1807) ([92](X13.pdf#page=92)), [dotScale](X13.lean#L1813) ([92](X13.pdf#page=92)), [dotZero](X13.lean#L1819) ([92](X13.pdf#page=92)), [sqScale](X13.lean#L1824) ([93](X13.pdf#page=93)), [sqAdd](X13.lean#L1829) ([93](X13.pdf#page=93)), [sqSub](X13.lean#L1837) ([93](X13.pdf#page=93)), [squarePos](X13.lean#L1845) ([93](X13.pdf#page=93)), [sqPos](X13.lean#L1852) ([93](X13.pdf#page=93)) |
| [Lemma 9.2](X13.lean#L1862) | [sqPrefix](X13.lean#L1869) ([94](X13.pdf#page=94)), [prefixDot](X13.lean#L1882) ([94](X13.pdf#page=94)), [sqVanish](X13.lean#L1890) ([94](X13.pdf#page=94)), [nullDot](X13.lean#L1894) ([94](X13.pdf#page=94)) |
| [Theorem 9.3](X13.lean#L1900) | [scaledPair](X13.lean#L1909) ([95](X13.pdf#page=95)), [cauchy](X13.lean#L1914) ([95](X13.pdf#page=95)) |
| [Exercise 9.1](X13.lean#L1933) | [polarization](X13.lean#L1942) ([96](X13.pdf#page=96)), [predictionChange](X13.lean#L1948) ([96](X13.pdf#page=96)) |
| [Exercise 9.2](X13.lean#L1955) | [moveDistance](X13.lean#L1968) ([97](X13.pdf#page=97)), [safeMove](X13.lean#L1982) ([98](X13.pdf#page=98)) |
| [Exercise 9.3](X13.lean#L1990) | [lineNormal](X13.lean#L2003) ([99](X13.pdf#page=99)), [lineGap](X13.lean#L2009) ([99](X13.pdf#page=99)), [lineBest](X13.lean#L2017) ([99](X13.pdf#page=99)) |
| [Proposition 10.1](X13.lean#L2044) | [countPos](X13.lean#L2055) ([102](X13.pdf#page=102)), [progress](X13.lean#L2062) ([102](X13.pdf#page=102)), [growth](X13.lean#L2075) ([102](X13.pdf#page=102)) |
| [Theorem 10.2](X13.lean#L2089) | [squareOrder](X13.lean#L2102) ([103](X13.pdf#page=103)), [mistakeBound](X13.lean#L2109) ([104](X13.pdf#page=104)) |
| [Exercise 10.1](X13.lean#L2139) | [deficitProgress](X13.lean#L2161) ([106](X13.pdf#page=106)), [positiveSquare](X13.lean#L2172) ([107](X13.pdf#page=107)), [deficitBound](X13.lean#L2184) ([107](X13.pdf#page=107)) |
| [Exercise 10.2](X13.lean#L2196) | [pairTrace](X13.lean#L2209) ([108](X13.pdf#page=108)) |
| [Exercise 10.3](X13.lean#L2233) | [scaleMargin](X13.lean#L2246) ([109](X13.pdf#page=109)), [scaleCertificate](X13.lean#L2254) ([110](X13.pdf#page=110)) |
| [Lemma 11.1](X13.lean#L2292) | [activeHinge](X13.lean#L2301) ([112](X13.pdf#page=112)), [quietHinge](X13.lean#L2306) ([112](X13.pdf#page=112)), [localRegret](X13.lean#L2311) ([113](X13.pdf#page=113)) |
| [Theorem 11.2](X13.lean#L2352) | [ledger](X13.lean#L2363) ([115](X13.pdf#page=115)), [regret](X13.lean#L2374) ([115](X13.pdf#page=115)) |
| [Exercise 11.1](X13.lean#L2392) | [budgetBound](X13.lean#L2405) ([117](X13.pdf#page=117)), [uniformRegret](X13.lean#L2416) ([117](X13.pdf#page=117)) |
| [Exercise 11.2](X13.lean#L2426) | [balancedRegret](X13.lean#L2435) ([118](X13.pdf#page=118)), [tunedRegret](X13.lean#L2446) ([119](X13.pdf#page=119)) |
| [Exercise 11.3](X13.lean#L2460) | [perfectBench](X13.lean#L2469) ([120](X13.pdf#page=120)), [paidBound](X13.lean#L2481) ([120](X13.pdf#page=120)), [stationaryPlay](X13.lean#L2489) ([121](X13.pdf#page=121)) |
| [Lemma 12.1](X13.lean#L2534) | [pairing](X13.lean#L2545) ([124](X13.pdf#page=124)), [evalScale](X13.lean#L2565) ([124](X13.pdf#page=124)), [evalSub](X13.lean#L2571) ([124](X13.pdf#page=124)) |
| [Proposition 12.2](X13.lean#L2580) | [residualShift](X13.lean#L2589) ([125](X13.pdf#page=125)), [lossGap](X13.lean#L2597) ([125](X13.pdf#page=125)) |
| [Theorem 12.3](X13.lean#L2607) | [normalGap](X13.lean#L2616) ([126](X13.pdf#page=126)), [stepShift](X13.lean#L2625) ([126](X13.pdf#page=126)), [stepLoss](X13.lean#L2632) ([127](X13.pdf#page=127)), [strictStep](X13.lean#L2642) ([127](X13.pdf#page=127)), [optimalNormal](X13.lean#L2658) ([128](X13.pdf#page=128)) |
| [Exercise 12.1](X13.lean#L2686) | [sameFit](X13.lean#L2695) ([130](X13.pdf#page=130)), [sameRows](X13.lean#L2704) ([130](X13.pdf#page=130)) |
| [Exercise 12.2](X13.lean#L2713) | [residualTest](X13.lean#L2722) ([131](X13.pdf#page=131)) |
| [Exercise 12.3](X13.lean#L2729) | [backNull](X13.lean#L2742) ([132](X13.pdf#page=132)), [invisibleShift](X13.lean#L2746) ([132](X13.pdf#page=132)), [invisibleMin](X13.lean#L2754) ([132](X13.pdf#page=132)) |
| [Proposition 13.1](X13.lean#L2788) | [descent](X13.lean#L2799) ([134](X13.pdf#page=134)), [lossOrder](X13.lean#L2808) ([135](X13.pdf#page=135)) |
| [Lemma 13.2](X13.lean#L2817) | [stepDistance](X13.lean#L2830) ([136](X13.pdf#page=136)), [compareStep](X13.lean#L2844) ([136](X13.pdf#page=136)) |
| [Theorem 13.3](X13.lean#L2858) | [lastIterate](X13.lean#L2869) ([137](X13.pdf#page=137)), [lastLoss](X13.lean#L2888) ([138](X13.pdf#page=138)) |
| [Exercise 13.1](X13.lean#L2904) | [designBound](X13.lean#L2917) ([139](X13.pdf#page=139)), [rowCertificate](X13.lean#L2928) ([140](X13.pdf#page=140)) |
| [Exercise 13.2](X13.lean#L2938) | [fitRate](X13.lean#L2951) ([141](X13.pdf#page=141)), [localContraction](X13.lean#L2961) ([141](X13.pdf#page=141)) |
| [Exercise 13.3](X13.lean#L2975) | [scalarUpdate](X13.lean#L2987) ([142](X13.pdf#page=142)), [unitUpdate](X13.lean#L2993) ([142](X13.pdf#page=142)), [failedTest](X13.lean#L2998) ([142](X13.pdf#page=142)), [scalarLoss](X13.lean#L3004) ([142](X13.pdf#page=142)), [alternatingLoss](X13.lean#L3010) ([143](X13.pdf#page=143)) |
| [Theorem 14.1](X13.lean#L3045) | [ridgePair](X13.lean#L3060) ([145](X13.pdf#page=145)), [parameterGap](X13.lean#L3066) ([146](X13.pdf#page=146)), [ridgeGap](X13.lean#L3077) ([146](X13.pdf#page=146)), [ridgeMin](X13.lean#L3086) ([146](X13.pdf#page=146)), [ridgeUnique](X13.lean#L3095) ([147](X13.pdf#page=147)) |
| [Lemma 14.2](X13.lean#L3119) | [residualChange](X13.lean#L3128) ([148](X13.pdf#page=148)), [testedRidge](X13.lean#L3136) ([148](X13.pdf#page=148)), [responseIdentity](X13.lean#L3142) ([149](X13.pdf#page=149)) |
| [Theorem 14.3](X13.lean#L3161) | [responseSplit](X13.lean#L3172) ([150](X13.pdf#page=150)), [responseTwice](X13.lean#L3184) ([150](X13.pdf#page=150)), [fitStable](X13.lean#L3196) ([150](X13.pdf#page=150)), [parameterStable](X13.lean#L3209) ([151](X13.pdf#page=151)) |
| [Exercise 14.1](X13.lean#L3221) | [testStable](X13.lean#L3230) ([152](X13.pdf#page=152)) |
| [Exercise 14.2](X13.lean#L3242) | [penaltyPath](X13.lean#L3255) ([153](X13.pdf#page=153)) |
| [Exercise 14.3](X13.lean#L3270) | [sharpCertificates](X13.lean#L3279) ([154](X13.pdf#page=154)), [sharpCoefficient](X13.lean#L3286) ([155](X13.pdf#page=155)) |
| [Proposition 15.1](X13.lean#L3308) | [gramSwap](X13.lean#L3317) ([157](X13.pdf#page=157)), [gramEval](X13.lean#L3320) ([157](X13.pdf#page=157)), [gramSquare](X13.lean#L3329) ([157](X13.pdf#page=157)), [gramPositive](X13.lean#L3334) ([158](X13.pdf#page=158)) |
| [Lemma 15.2](X13.lean#L3344) | [backAdd](X13.lean#L3355) ([158](X13.pdf#page=158)), [backSub](X13.lean#L3361) ([159](X13.pdf#page=159)), [backScale](X13.lean#L3367) ([159](X13.pdf#page=159)), [backZero](X13.lean#L3372) ([159](X13.pdf#page=159)) |
| [Theorem 15.3](X13.lean#L3377) | [transferDual](X13.lean#L3388) ([159](X13.pdf#page=159)), [dualFit](X13.lean#L3395) ([160](X13.pdf#page=160)), [dualMinimum](X13.lean#L3402) ([160](X13.pdf#page=160)) |
| [Theorem 15.4](X13.lean#L3408) | [represent](X13.lean#L3417) ([161](X13.pdf#page=161)) |
| [Exercise 15.1](X13.lean#L3438) | [kernelStep](X13.lean#L3454) ([162](X13.pdf#page=162)) |
| [Exercise 15.2](X13.lean#L3461) | [shiftedNull](X13.lean#L3470) ([163](X13.pdf#page=163)), [dualUnique](X13.lean#L3483) ([164](X13.pdf#page=164)) |
| [Exercise 15.3](X13.lean#L3503) | [kernelNull](X13.lean#L3512) ([165](X13.pdf#page=165)), [sameQuery](X13.lean#L3526) ([165](X13.pdf#page=165)) |
| [Theorem 16.1](X13.lean#L3550) | [perpendicularBack](X13.lean#L3557) ([167](X13.pdf#page=167)), [conserved](X13.lean#L3562) ([167](X13.pdf#page=167)), [trajectory](X13.lean#L3573) ([168](X13.pdf#page=168)) |
| [Lemma 16.2](X13.lean#L3582) | [splitDistance](X13.lean#L3591) ([168](X13.pdf#page=168)) |
| [Theorem 16.3](X13.lean#L3604) | [selected](X13.lean#L3615) ([169](X13.pdf#page=169)), [nearest](X13.lean#L3624) ([169](X13.pdf#page=169)), [fromZero](X13.lean#L3632) ([170](X13.pdf#page=170)), [leastSize](X13.lean#L3640) ([170](X13.pdf#page=170)) |
| [Theorem 16.4](X13.lean#L3657) | [trajectoryError](X13.lean#L3666) ([171](X13.pdf#page=171)), [restrictedRate](X13.lean#L3675) ([171](X13.pdf#page=171)) |
| [Exercise 16.1](X13.lean#L3694) | [exactNormal](X13.lean#L3703) ([172](X13.pdf#page=172)), [closestExact](X13.lean#L3709) ([172](X13.pdf#page=172)) |
| [Exercise 16.2](X13.lean#L3718) | [separatedRuns](X13.lean#L3731) ([173](X13.pdf#page=173)) |
| [Exercise 16.3](X13.lean#L3743) | [firstStep](X13.lean#L3758) ([175](X13.pdf#page=175)), [firstFit](X13.lean#L3764) ([175](X13.pdf#page=175)), [initializationCost](X13.lean#L3770) ([175](X13.pdf#page=175)), [unitExcess](X13.lean#L3778) ([175](X13.pdf#page=175)) |
| [Theorem 17.1](X13.lean#L3826) | [bagEq](X13.lean#L3833) ([178](X13.pdf#page=178)), [liftValue](X13.lean#L3837) ([178](X13.pdf#page=178)), [factorsBack](X13.lean#L3841) ([178](X13.pdf#page=178)), [liftUnique](X13.lean#L3846) ([179](X13.pdf#page=179)) |
| [Proposition 17.2](X13.lean#L3860) | [encodeOk](X13.lean#L3867) ([180](X13.pdf#page=180)), [encodeList](X13.lean#L3878) ([180](X13.pdf#page=180)), [sizeList](X13.lean#L3881) ([180](X13.pdf#page=180)), [sizeEncode](X13.lean#L3884) ([180](X13.pdf#page=180)), [encodeId](X13.lean#L3890) ([180](X13.pdf#page=180)), [encodeComp](X13.lean#L3897) ([181](X13.pdf#page=181)) |
| [Theorem 17.3](X13.lean#L3911) | [histList](X13.lean#L3922) ([181](X13.pdf#page=181)), [histComplete](X13.lean#L3925) ([182](X13.pdf#page=182)) |
| [Exercise 17.1](X13.lean#L3942) | [noFirst](X13.lean#L3951) ([183](X13.pdf#page=183)) |
| [Exercise 17.2](X13.lean#L3962) | [encodeLeft](X13.lean#L3971) ([184](X13.pdf#page=184)), [encodeInjective](X13.lean#L3977) ([184](X13.pdf#page=184)) |
| [Lemma 18.1](X13.lean#L4023) | [transportBag](X13.lean#L4034) ([187](X13.pdf#page=187)), [transportInbox](X13.lean#L4039) ([188](X13.pdf#page=188)), [transportComp](X13.lean#L4048) ([188](X13.pdf#page=188)) |
| [Theorem 18.2](X13.lean#L4058) | [transportState](X13.lean#L4065) ([189](X13.pdf#page=189)) |
| [Theorem 18.3](X13.lean#L4083) | [inboxLocal](X13.lean#L4095) ([190](X13.pdf#page=190)), [stateLocal](X13.lean#L4101) ([191](X13.pdf#page=191)) |
| [Exercise 18.1](X13.lean#L4124) | [sameImage](X13.lean#L4133) ([192](X13.pdf#page=192)) |
| [Exercise 18.2](X13.lean#L4143) | [reorderState](X13.lean#L4152) ([193](X13.pdf#page=193)) |
| [Exercise 18.3](X13.lean#L4165) | [changedSource](X13.lean#L4174) ([194](X13.pdf#page=194)), [singleSource](X13.lean#L4187) ([194](X13.pdf#page=194)) |
| [Proposition 19.1](X13.lean#L4228) | [colorStep](X13.lean#L4235) ([197](X13.pdf#page=197)), [equalNext](X13.lean#L4240) ([197](X13.pdf#page=197)), [stripRounds](X13.lean#L4254) ([197](X13.pdf#page=197)), [differencePersists](X13.lean#L4264) ([198](X13.pdf#page=198)) |
| [Theorem 19.2](X13.lean#L4284) | [decodeInbox](X13.lean#L4291) ([199](X13.pdf#page=199)), [factorState](X13.lean#L4296) ([199](X13.pdf#page=199)) |
| [Theorem 19.3](X13.lean#L4310) | [colorCriterion](X13.lean#L4323) ([200](X13.pdf#page=200)) |
| [Exercise 19.1](X13.lean#L4338) | [degreeSeparates](X13.lean#L4347) ([201](X13.pdf#page=201)) |
| [Exercise 19.2](X13.lean#L4358) | [coarsenColor](X13.lean#L4367) ([202](X13.pdf#page=202)) |
| [Exercise 19.3](X13.lean#L4377) | [reversibleColors](X13.lean#L4386) ([203](X13.pdf#page=203)) |
| [Theorem 20.1](X13.lean#L4423) | [collectComp](X13.lean#L4430) ([205](X13.pdf#page=205)), [predictTransport](X13.lean#L4435) ([206](X13.pdf#page=206)) |
| [Theorem 20.2](X13.lean#L4449) | [readCriterion](X13.lean#L4464) ([207](X13.pdf#page=207)) |
| [Proposition 20.3](X13.lean#L4482) | [massPerm](X13.lean#L4493) ([208](X13.pdf#page=208)), [sumList](X13.lean#L4505) ([208](X13.pdf#page=208)), [massAppend](X13.lean#L4508) ([208](X13.pdf#page=208)), [sumCopies](X13.lean#L4517) ([209](X13.pdf#page=209)) |
| [Exercise 20.1](X13.lean#L4531) | [squareSeparates](X13.lean#L4540) ([210](X13.pdf#page=210)) |
| [Exercise 20.2](X13.lean#L4554) | [doubledMean](X13.lean#L4563) ([211](X13.pdf#page=211)), [doubledDistinct](X13.lean#L4569) ([211](X13.pdf#page=211)) |
| [Lemma 21.1](X13.lean#L4607) | [collectFlat](X13.lean#L4614) ([214](X13.pdf#page=214)), [inboxFlat](X13.lean#L4619) ([214](X13.pdf#page=214)), [flatState](X13.lean#L4625) ([214](X13.pdf#page=214)) |
| [Theorem 21.2](X13.lean#L4637) | [flatRead](X13.lean#L4644) ([215](X13.pdf#page=215)), [sameRegular](X13.lean#L4652) ([215](X13.pdf#page=215)), [sizeReads](X13.lean#L4662) ([215](X13.pdf#page=215)), [lengthSeparates](X13.lean#L4666) ([215](X13.pdf#page=215)) |
| [Example 21.3](X13.lean#L4706) | [allSites](X13.lean#L4713) ([217](X13.pdf#page=217)), [ringRows](X13.lean#L4720) ([217](X13.pdf#page=217)), [tripleRows](X13.lean#L4727) ([217](X13.pdf#page=217)), [ringDegree](X13.lean#L4734) ([217](X13.pdf#page=217)), [tripleDegree](X13.lean#L4738) ([217](X13.pdf#page=217)), [blindPair](X13.lean#L4742) ([218](X13.pdf#page=218)) |
| [Exercise 21.1](X13.lean#L4758) | [historyBlind](X13.lean#L4767) ([219](X13.pdf#page=219)) |
| [Exercise 21.2](X13.lean#L4777) | [collapseRegular](X13.lean#L4789) ([220](X13.pdf#page=220)) |
| [Theorem 22.1](X13.lean#L4822) | [countCollect](X13.lean#L4829) ([223](X13.pdf#page=223)), [pairCounts](X13.lean#L4839) ([223](X13.pdf#page=223)) |
| [Theorem 22.2](X13.lean#L4856) | [mappedMass](X13.lean#L4866) ([224](X13.pdf#page=224)), [pairTransport](X13.lean#L4875) ([225](X13.pdf#page=225)), [closedTransport](X13.lean#L4895) ([225](X13.pdf#page=225)) |
| [Theorem 22.3](X13.lean#L4907) | [ringReturns](X13.lean#L4914) ([226](X13.pdf#page=226)), [tripleReturns](X13.lean#L4918) ([226](X13.pdf#page=226)), [scorePair](X13.lean#L4922) ([226](X13.pdf#page=226)), [noEmbedding](X13.lean#L4927) ([226](X13.pdf#page=226)) |
| [Exercise 22.1](X13.lean#L4942) | [noOrdinaryCount](X13.lean#L4951) ([228](X13.pdf#page=228)) |
| [Exercise 22.2](X13.lean#L4963) | [shortScores](X13.lean#L4976) ([228](X13.pdf#page=228)) |
| [Exercise 22.3](X13.lean#L4983) | [collapseChangesPair](X13.lean#L4992) ([229](X13.pdf#page=229)) |
| [Lemma 23.1](X13.lean#L5025) | [closeAdd](X13.lean#L5032) ([232](X13.pdf#page=232)), [closeScale](X13.lean#L5038) ([232](X13.pdf#page=232)), [closeGate](X13.lean#L5046) ([232](X13.pdf#page=232)), [closeLarger](X13.lean#L5053) ([232](X13.pdf#page=232)) |
| [Lemma 23.2](X13.lean#L5059) | [addPerm](X13.lean#L5066) ([233](X13.pdf#page=233)), [sumNear](X13.lean#L5078) ([234](X13.pdf#page=234)), [inboxNear](X13.lean#L5095) ([234](X13.pdf#page=234)), [sumConstant](X13.lean#L5104) ([234](X13.pdf#page=234)) |
| [Theorem 23.3](X13.lean#L5143) | [evolveNext](X13.lean#L5136) ([235](X13.pdf#page=235)), [singleGain](X13.lean#L5150) ([236](X13.pdf#page=236)), [depthGain](X13.lean#L5165) ([237](X13.pdf#page=237)) |
| [Exercise 23.1](X13.lean#L5189) | [exactFlat](X13.lean#L5198) ([238](X13.pdf#page=238)), [attainedGain](X13.lean#L5225) ([238](X13.pdf#page=238)) |
| [Exercise 23.2](X13.lean#L5237) | [readGain](X13.lean#L5246) ([239](X13.pdf#page=239)) |
| [Exercise 23.3](X13.lean#L5258) | [unitPower](X13.lean#L5267) ([240](X13.pdf#page=240)), [budgetPreserved](X13.lean#L5273) ([240](X13.pdf#page=240)), [unitStill](X13.lean#L5284) ([240](X13.pdf#page=240)) |
| [Lemma 24.1](X13.lean#L5324) | [mixedNext](X13.lean#L5331) ([243](X13.pdf#page=243)), [affineTotal](X13.lean#L5341) ([243](X13.pdf#page=243)), [affineMean](X13.lean#L5356) ([244](X13.pdf#page=244)) |
| [Proposition 24.2](X13.lean#L5370) | [mixedField](X13.lean#L5377) ([244](X13.pdf#page=244)), [meanPreserved](X13.lean#L5384) ([245](X13.pdf#page=245)) |
| [Theorem 24.3](X13.lean#L5398) | [centeredFormula](X13.lean#L5411) ([246](X13.pdf#page=246)), [gapFormula](X13.lean#L5427) ([246](X13.pdf#page=246)) |
| [Corollary 24.4](X13.lean#L5448) | [energyLaw](X13.lean#L5460) ([248](X13.pdf#page=248)), [quarterEnergy](X13.lean#L5473) ([248](X13.pdf#page=248)) |
| [Exercise 24.1](X13.lean#L5489) | [collapseZero](X13.lean#L5498) ([250](X13.pdf#page=250)), [sameMeanCollapse](X13.lean#L5506) ([250](X13.pdf#page=250)) |
| [Exercise 24.2](X13.lean#L5513) | [cancelPowers](X13.lean#L5522) ([251](X13.pdf#page=251)), [undoMix](X13.lean#L5537) ([251](X13.pdf#page=251)), [positiveDepthInjective](X13.lean#L5550) ([251](X13.pdf#page=251)) |
| [Theorem 25.1](X13.lean#L5608) | [restore](X13.lean#L5596) ([253](X13.pdf#page=253)), [restoreRead](X13.lean#L5600) ([254](X13.pdf#page=254)), [shiftedSum](X13.lean#L5617) ([255](X13.pdf#page=255)), [shiftedRead](X13.lean#L5633) ([255](X13.pdf#page=255)) |
| [Proposition 25.2](X13.lean#L5646) | [constantMoment](X13.lean#L5653) ([256](X13.pdf#page=256)), [sameProduct](X13.lean#L5661) ([256](X13.pdf#page=256)), [constantRead](X13.lean#L5667) ([256](X13.pdf#page=256)), [readInterval](X13.lean#L5673) ([257](X13.pdf#page=257)) |
| [Exercise 25.1](X13.lean#L5698) | [signedOvershoot](X13.lean#L5711) ([259](X13.pdf#page=259)) |
| [Exercise 25.2](X13.lean#L5720) | [attainedShift](X13.lean#L5729) ([259](X13.pdf#page=259)) |
| [Theorem 26.1](X13.lean#L5761) | [tallyAppend](X13.lean#L5768) ([261](X13.pdf#page=261)), [summaryAppend](X13.lean#L5776) ([261](X13.pdf#page=261)), [exactStream](X13.lean#L5781) ([262](X13.pdf#page=262)) |
| [Lemma 26.2](X13.lean#L5794) | [residualMass](X13.lean#L5803) ([263](X13.pdf#page=263)) |
| [Theorem 26.3](X13.lean#L5817) | [tailBound](X13.lean#L5828) ([264](X13.pdf#page=264)), [budgetRead](X13.lean#L5846) ([264](X13.pdf#page=264)) |
| [Exercise 26.1](X13.lean#L5869) | [constantOn](X13.lean#L5878) ([266](X13.pdf#page=266)), [tightTail](X13.lean#L5889) ([266](X13.pdf#page=266)) |
| [Exercise 26.2](X13.lean#L5899) | [lostNormalizer](X13.lean#L5910) ([267](X13.pdf#page=267)) |
| [Theorem 27.1](X13.lean#L5937) | [voteSplit](X13.lean#L5946) ([269](X13.pdf#page=269)), [bitNumerator](X13.lean#L5955) ([269](X13.pdf#page=269)), [signedGap](X13.lean#L5966) ([270](X13.pdf#page=270)), [majority](X13.lean#L5976) ([270](X13.pdf#page=270)) |
| [Theorem 27.2](X13.lean#L5996) | [tallyPerm](X13.lean#L6003) ([271](X13.pdf#page=271)), [readPerm](X13.lean#L6011) ([271](X13.pdf#page=271)) |
| [Proposition 27.3](X13.lean#L6029) | [matchMoment](X13.lean#L6036) ([272](X13.pdf#page=272)), [matchRecall](X13.lean#L6053) ([273](X13.pdf#page=273)) |
| [Exercise 27.1](X13.lean#L6067) | [noLast](X13.lean#L6076) ([274](X13.pdf#page=274)) |
| [Exercise 27.2](X13.lean#L6085) | [tiedRecall](X13.lean#L6094) ([274](X13.pdf#page=274)) |
| [Theorem 28.1](X13.lean#L6128) | [variation](X13.lean#L6137) ([276](X13.pdf#page=276)), [gradShift](X13.lean#L6148) ([277](X13.pdf#page=277)) |
| [Theorem 28.2](X13.lean#L6174) | [queryFactor](X13.lean#L6181) ([278](X13.pdf#page=278)), [oneStep](X13.lean#L6188) ([278](X13.pdf#page=278)) |
| [Theorem 28.3](X13.lean#L6215) | [stackedFit](X13.lean#L6222) ([280](X13.pdf#page=280)) |
| [Exercise 28.1](X13.lean#L6240) | [oneShot](X13.lean#L6249) ([281](X13.pdf#page=281)) |
| [Exercise 28.2](X13.lean#L6258) | [staleValue](X13.lean#L6267) ([282](X13.pdf#page=282)) |
| [Theorem 29.1](X13.lean#L6327) | [checkedRoot](X13.lean#L6334) ([285](X13.pdf#page=285)), [sound](X13.lean#L6346) ([285](X13.pdf#page=285)) |
| [Theorem 29.2](X13.lean#L6364) | [treeModel](X13.lean#L6371) ([286](X13.pdf#page=286)), [certificateIff](X13.lean#L6384) ([287](X13.pdf#page=287)) |
| [Exercise 29.1](X13.lean#L6401) | [badBookWitness](X13.lean#L6412) ([288](X13.pdf#page=288)) |
| [Exercise 29.2](X13.lean#L6425) | [wrongGoal](X13.lean#L6434) ([289](X13.pdf#page=289)) |
| [Lemma 30.1](X13.lean#L6462) | [foundTree](X13.lean#L6469) ([292](X13.pdf#page=292)) |
| [Lemma 30.2](X13.lean#L6496) | [treeFound](X13.lean#L6503) ([293](X13.pdf#page=293)) |
| [Theorem 30.3](X13.lean#L6524) | [eventual](X13.lean#L6531) ([294](X13.pdf#page=294)) |
| [Proposition 30.4](X13.lean#L6549) | [subsearch](X13.lean#L6556) ([295](X13.pdf#page=295)) |
| [Exercise 30.1](X13.lean#L6568) | [moreDepth](X13.lean#L6577) ([295](X13.pdf#page=295)) |
| [Exercise 30.2](X13.lean#L6587) | [lostPremise](X13.lean#L6596) ([296](X13.pdf#page=296)) |
| [Lemma 31.1](X13.lean#L6637) | [failureSpec](X13.lean#L6644) ([299](X13.pdf#page=299)) |
| [Theorem 31.2](X13.lean#L6662) | [synthSound](X13.lean#L6669) ([300](X13.pdf#page=300)) |
| [Theorem 31.3](X13.lean#L6692) | [synthComplete](X13.lean#L6701) ([301](X13.pdf#page=301)) |
| [Exercise 31.1](X13.lean#L6736) | [exhausted](X13.lean#L6745) ([303](X13.pdf#page=303)) |
| [Exercise 31.2](X13.lean#L6755) | [incompleteSuite](X13.lean#L6767) ([304](X13.pdf#page=304)) |
| [Lemma 32.1](X13.lean#L6800) | [pickCount](X13.lean#L6807) ([307](X13.pdf#page=307)) |
| [Theorem 32.2](X13.lean#L6831) | [prependMiss](X13.lean#L6838) ([308](X13.pdf#page=308)), [filterPicks](X13.lean#L6851) ([308](X13.pdf#page=308)) |
| [Corollary 32.3](X13.lean#L6867) | [splitLength](X13.lean#L6881) ([309](X13.pdf#page=309)), [passCount](X13.lean#L6889) ([310](X13.pdf#page=310)) |
| [Exercise 32.1](X13.lean#L6909) | [badRanking](X13.lean#L6918) ([312](X13.pdf#page=312)) |
| [Exercise 32.2](X13.lean#L6925) | [reuse](X13.lean#L6937) ([312](X13.pdf#page=312)) |
| [Lemma 33.1](X13.lean#L6985) | [sumConst](X13.lean#L6994) ([316](X13.pdf#page=316)), [sumAdd](X13.lean#L7001) ([316](X13.pdf#page=316)), [sumMono](X13.lean#L7010) ([316](X13.pdf#page=316)), [trialsConst](X13.lean#L7019) ([316](X13.pdf#page=316)), [trialsAdd](X13.lean#L7027) ([317](X13.pdf#page=317)), [trialsMono](X13.lean#L7036) ([317](X13.pdf#page=317)) |
| [Proposition 33.2](X13.lean#L7075) | [sumScale](X13.lean#L7082) ([319](X13.pdf#page=319)), [consistencyCount](X13.lean#L7089) ([319](X13.pdf#page=319)), [oneRule](X13.lean#L7106) ([319](X13.pdf#page=319)) |
| [Theorem 33.3](X13.lean#L7117) | [flagOr](X13.lean#L7124) ([320](X13.pdf#page=320)), [badCount](X13.lean#L7128) ([320](X13.pdf#page=320)) |
| [Corollary 33.4](X13.lean#L7147) | [wordCount](X13.lean#L7154) ([321](X13.pdf#page=321)), [witnessFailure](X13.lean#L7158) ([321](X13.pdf#page=321)), [learnerBound](X13.lean#L7166) ([322](X13.pdf#page=322)) |
| [Exercise 33.1](X13.lean#L7191) | [tolerance](X13.lean#L7200) ([324](X13.pdf#page=324)), [designCheck](X13.lean#L7209) ([324](X13.pdf#page=324)) |
| [Exercise 33.2](X13.lean#L7213) | [exactSingle](X13.lean#L7222) ([324](X13.pdf#page=324)) |
| [Proposition 34.1](X13.lean#L7274) | [afterTraining](X13.lean#L7281) ([328](X13.pdf#page=328)) |
| [Theorem 34.2](X13.lean#L7302) | [pairCount](X13.lean#L7313) ([329](X13.pdf#page=329)), [trialsScale](X13.lean#L7318) ([329](X13.pdf#page=329)), [varyingBound](X13.lean#L7326) ([329](X13.pdf#page=329)), [uniformBound](X13.lean#L7335) ([330](X13.pdf#page=330)) |
| [Lemma 34.3](X13.lean#L7366) | [remembers](X13.lean#L7375) ([332](X13.pdf#page=332)), [singleTicket](X13.lean#L7380) ([332](X13.pdf#page=332)), [memorySize](X13.lean#L7402) ([333](X13.pdf#page=333)) |
| [Theorem 34.4](X13.lean#L7419) | [trialsAgree](X13.lean#L7427) ([333](X13.pdf#page=333)), [leak](X13.lean#L7435) ([334](X13.pdf#page=334)) |
| [Exercise 34.1](X13.lean#L7453) | [fourTickets](X13.lean#L7466) ([335](X13.pdf#page=335)), [fixedFour](X13.lean#L7468) ([335](X13.pdf#page=335)), [leakedFour](X13.lean#L7475) ([335](X13.pdf#page=335)) |
| [Exercise 34.2](X13.lean#L7481) | [coverCost](X13.lean#L7490) ([336](X13.pdf#page=336)) |
| [Lemma 35.1](X13.lean#L7557) | [totalEq](X13.lean#L7566) ([340](X13.pdf#page=340)), [totalLe](X13.lean#L7575) ([340](X13.pdf#page=340)), [totalZero](X13.lean#L7586) ([340](X13.pdf#page=340)), [totalAdd](X13.lean#L7590) ([341](X13.pdf#page=341)), [totalMul](X13.lean#L7599) ([341](X13.pdf#page=341)), [swapSum](X13.lean#L7605) ([341](X13.pdf#page=341)), [equalMass](X13.lean#L7614) ([341](X13.pdf#page=341)), [costAdd](X13.lean#L7619) ([341](X13.pdf#page=341)), [endpointCost](X13.lean#L7624) ([342](X13.pdf#page=342)) |
| [Theorem 35.2](X13.lean#L7644) | [weakDual](X13.lean#L7664) ([343](X13.pdf#page=343)), [exactCost](X13.lean#L7675) ([344](X13.pdf#page=344)), [optimal](X13.lean#L7687) ([344](X13.pdf#page=344)) |
| [Exercise 35.1](X13.lean#L7703) | [twoBins](X13.lean#L7721) ([346](X13.pdf#page=346)), [twoValue](X13.lean#L7736) ([346](X13.pdf#page=346)), [twoOptimal](X13.lean#L7739) ([347](X13.pdf#page=347)) |
| [Exercise 35.2](X13.lean#L7752) | [sameRanking](X13.lean#L7761) ([347](X13.pdf#page=347)) |
| [Exercise 35.3](X13.lean#L7772) | [gapBound](X13.lean#L7781) ([348](X13.pdf#page=348)) |
| [Theorem 36.1](X13.lean#L7822) | [totalLeft](X13.lean#L7831) ([351](X13.pdf#page=351)), [linkPos](X13.lean#L7835) ([351](X13.pdf#page=351)), [sumLast](X13.lean#L7843) ([352](X13.pdf#page=352)), [sumFirst](X13.lean#L7853) ([352](X13.pdf#page=352)), [glueJoins](X13.lean#L7862) ([352](X13.pdf#page=352)) |
| [Theorem 36.2](X13.lean#L7892) | [directBill](X13.lean#L7907) ([354](X13.pdf#page=354)), [firstBill](X13.lean#L7917) ([354](X13.pdf#page=354)), [lastBill](X13.lean#L7927) ([355](X13.pdf#page=355)), [triangle](X13.lean#L7946) ([355](X13.pdf#page=355)) |
| [Theorem 36.3](X13.lean#L7977) | [scaleRisk](X13.lean#L7986) ([356](X13.pdf#page=356)), [scaleCost](X13.lean#L7990) ([357](X13.pdf#page=357)), [transfer](X13.lean#L8000) ([357](X13.pdf#page=357)) |
| [Exercise 36.1](X13.lean#L8017) | [throughMiddle](X13.lean#L8030) ([358](X13.pdf#page=358)) |
| [Exercise 36.2](X13.lean#L8042) | [marginTransfer](X13.lean#L8055) ([360](X13.pdf#page=360)) |
| [Lemma 37.1](X13.lean#L8129) | [blendMove](X13.lean#L8144) ([364](X13.pdf#page=364)), [blendOne](X13.lean#L8152) ([364](X13.pdf#page=364)), [blendLoss](X13.lean#L8157) ([364](X13.pdf#page=364)), [blendScore](X13.lean#L8167) ([364](X13.pdf#page=364)) |
| [Theorem 37.2](X13.lean#L8179) | [averageError](X13.lean#L8196) ([365](X13.pdf#page=365)), [selfDistance](X13.lean#L8205) ([366](X13.pdf#page=366)), [spreadCenter](X13.lean#L8211) ([366](X13.pdf#page=366)), [spreadPos](X13.lean#L8216) ([366](X13.pdf#page=366)), [committeeBound](X13.lean#L8230) ([366](X13.pdf#page=366)) |
| [Proposition 37.3](X13.lean#L8239) | [floorScore](X13.lean#L8246) ([367](X13.pdf#page=367)), [ceilingAvg](X13.lean#L8259) ([367](X13.pdf#page=367)), [ceilingDistance](X13.lean#L8271) ([368](X13.pdf#page=368)) |
| [Exercise 37.1](X13.lean#L8285) | [symmetricD](X13.lean#L8294) ([369](X13.pdf#page=369)), [avgOffset](X13.lean#L8299) ([369](X13.pdf#page=369)), [doubleAverage](X13.lean#L8307) ([369](X13.pdf#page=369)) |
| [Exercise 37.2](X13.lean#L8319) | [spreadCeiling](X13.lean#L8328) ([370](X13.pdf#page=370)), [negativeSpread](X13.lean#L8337) ([370](X13.pdf#page=370)) |
| [Lemma 38.1](X13.lean#L8368) | [searchSpec](X13.lean#L8375) ([372](X13.pdf#page=372)), [againstTree](X13.lean#L8387) ([373](X13.pdf#page=373)) |
| [Proposition 38.2](X13.lean#L8394) | [unitComparison](X13.lean#L8415) ([373](X13.pdf#page=373)), [oneRound](X13.lean#L8422) ([374](X13.pdf#page=374)) |
| [Lemma 38.3](X13.lean#L8457) | [weightLaw](X13.lean#L8464) ([375](X13.pdf#page=375)), [weightRange](X13.lean#L8469) ([375](X13.pdf#page=375)), [growthLegal](X13.lean#L8480) ([375](X13.pdf#page=375)), [sizeBudget](X13.lean#L8488) ([376](X13.pdf#page=376)), [winnerCost](X13.lean#L8494) ([376](X13.pdf#page=376)) |
| [Theorem 38.4](X13.lean#L8504) | [progressRound](X13.lean#L8519) ([377](X13.pdf#page=377)), [inductionStep](X13.lean#L8530) ([377](X13.pdf#page=377)), [scaledError](X13.lean#L8544) ([378](X13.pdf#page=378)), [sparseRate](X13.lean#L8557) ([378](X13.pdf#page=378)) |
| [Exercise 38.1](X13.lean#L8574) | [gapCertificate](X13.lean#L8587) ([379](X13.pdf#page=379)), [stopSearch](X13.lean#L8598) ([379](X13.pdf#page=379)) |
| [Exercise 38.2](X13.lean#L8607) | [approximateRound](X13.lean#L8616) ([380](X13.pdf#page=380)) |
| [Exercise 38.3](X13.lean#L8631) | [firstWinner](X13.lean#L8640) ([381](X13.pdf#page=381)) |
