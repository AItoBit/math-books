# C29 · Proof index

Every numbered result is paired with its proof in Lean. The left page of each pair presents the statement and mathematical argument. The next page prints the corresponding declarations in source order. The [registry](proofs.json) records locations, direct references to earlier book theorems and transitive axiom dependencies. The [compiler output](checks.txt) gives the elaborated types.

| Result | Topic | Text | Lean | Source |
| --- | --- | ---: | ---: | --- |
| 1.1 | Carrying a signed signal | [12](C29.pdf#page=12) | [13](C29.pdf#page=13) | [`C29.aWire`](../../../MathBooks/Research/C29.lean#L98) |
| 1.2 | A comparison gate | [14](C29.pdf#page=14) | [15](C29.pdf#page=15) | [`C29.aCompare`](../../../MathBooks/Research/C29.lean#L125) |
| 1.3 | The gain of a single channel | [16](C29.pdf#page=16) | [17](C29.pdf#page=17) | [`C29.aGain`](../../../MathBooks/Research/C29.lean#L152) |
| 1.4 | Moving scale across a gate | [18](C29.pdf#page=18) | [19](C29.pdf#page=19) | [`C29.aScale`](../../../MathBooks/Research/C29.lean#L182) |
| 1.5 | Capping the response | [20](C29.pdf#page=20) | [21](C29.pdf#page=21) | [`C29.aCap`](../../../MathBooks/Research/C29.lean#L209) |
| 2.1 | Combining banks of units | [23](C29.pdf#page=23) | [24](C29.pdf#page=24) | [`C29.aAppend`](../../../MathBooks/Research/C29.lean#L254) |
| 2.2 | Before the first switch | [25](C29.pdf#page=25) | [26](C29.pdf#page=26) | [`C29.aBefore`](../../../MathBooks/Research/C29.lean#L277) |
| 2.3 | Beyond the final switch | [27](C29.pdf#page=27) | [28](C29.pdf#page=28) | [`C29.aAfter`](../../../MathBooks/Research/C29.lean#L310) |
| 2.4 | A test for an empty gap | [29](C29.pdf#page=29) | [30](C29.pdf#page=30) | [`C29.aMid`](../../../MathBooks/Research/C29.lean#L341) |
| 2.5 | Turning a hinge around | [31](C29.pdf#page=31) | [32](C29.pdf#page=32) | [`C29.aReverse`](../../../MathBooks/Research/C29.lean#L381) |
| 3.1 | Protecting the previous samples | [34](C29.pdf#page=34) | [35](C29.pdf#page=35) | [`C29.aProtected`](../../../MathBooks/Research/C29.lean#L419) |
| 3.2 | Repairing one residual | [36](C29.pdf#page=36) | [37](C29.pdf#page=37) | [`C29.aRepaired`](../../../MathBooks/Research/C29.lean#L441) |
| 3.3 | Preserving an entire prefix | [38](C29.pdf#page=38) | [39](C29.pdf#page=39) | [`C29.aPrefix`](../../../MathBooks/Research/C29.lean#L476) |
| 3.4 | Fitting every label | [40](C29.pdf#page=40) | [41](C29.pdf#page=41) | [`C29.aInterpolate`](../../../MathBooks/Research/C29.lean#L502) |
| 3.5 | Auditing the width | [42](C29.pdf#page=42) | [43](C29.pdf#page=43) | [`C29.aWidth`](../../../MathBooks/Research/C29.lean#L529) |
| 4.1 | Counting interior thresholds | [45](C29.pdf#page=45) | [46](C29.pdf#page=46) | [`C29.aBudget`](../../../MathBooks/Research/C29.lean#L574) |
| 4.2 | Disjoint charges at a cut | [47](C29.pdf#page=47) | [48](C29.pdf#page=48) | [`C29.aSplit`](../../../MathBooks/Research/C29.lean#L598) |
| 4.3 | Certifying an empty region | [49](C29.pdf#page=49) | [50](C29.pdf#page=50) | [`C29.aClear`](../../../MathBooks/Research/C29.lean#L633) |
| 4.4 | One excursion consumes a knot | [51](C29.pdf#page=51) | [52](C29.pdf#page=52) | [`C29.aCharge`](../../../MathBooks/Research/C29.lean#L670) |
| 4.5 | The accuracy needed to force a switch | [53](C29.pdf#page=53) | [54](C29.pdf#page=54) | [`C29.aPeakCost`](../../../MathBooks/Research/C29.lean#L694) |
| 5.1 | The rising branch | [56](C29.pdf#page=56) | [57](C29.pdf#page=57) | [`C29.aRising`](../../../MathBooks/Research/C29.lean#L735) |
| 5.2 | The falling branch | [58](C29.pdf#page=58) | [59](C29.pdf#page=59) | [`C29.aFalling`](../../../MathBooks/Research/C29.lean#L759) |
| 5.3 | Keeping the state admissible | [60](C29.pdf#page=60) | [61](C29.pdf#page=61) | [`C29.aTentRange`](../../../MathBooks/Research/C29.lean#L784) |
| 5.4 | Forgetting the orientation | [62](C29.pdf#page=62) | [63](C29.pdf#page=63) | [`C29.aMirror`](../../../MathBooks/Research/C29.lean#L810) |
| 5.5 | Stacking without clipping | [64](C29.pdf#page=64) | [65](C29.pdf#page=65) | [`C29.aFoldRange`](../../../MathBooks/Research/C29.lean#L838) |
| 6.1 | Erasing a direction choice | [67](C29.pdf#page=67) | [68](C29.pdf#page=68) | [`C29.aErase`](../../../MathBooks/Research/C29.lean#L875) |
| 6.2 | Producing two traversals | [69](C29.pdf#page=69) | [70](C29.pdf#page=70) | [`C29.aHalves`](../../../MathBooks/Research/C29.lean#L896) |
| 6.3 | Charging the final fold | [71](C29.pdf#page=71) | [72](C29.pdf#page=72) | [`C29.aLastFold`](../../../MathBooks/Research/C29.lean#L936) |
| 6.4 | Doubling the lower bound | [73](C29.pdf#page=73) | [74](C29.pdf#page=74) | [`C29.aFoldCost`](../../../MathBooks/Research/C29.lean#L975) |
| 6.5 | A width lower bound on the unit interval | [75](C29.pdf#page=75) | [76](C29.pdf#page=76) | [`C29.aSeparation`](../../../MathBooks/Research/C29.lean#L1008) |
| 7.1 | Semantics of serial composition | [78](C29.pdf#page=78) | [79](C29.pdf#page=79) | [`C29.aSerial`](../../../MathBooks/Research/C29.lean#L1049) |
| 7.2 | Encoding a single fold | [80](C29.pdf#page=80) | [81](C29.pdf#page=81) | [`C29.aCellEval`](../../../MathBooks/Research/C29.lean#L1074) |
| 7.3 | Unrolling a repeated block | [82](C29.pdf#page=82) | [83](C29.pdf#page=83) | [`C29.aTowerEval`](../../../MathBooks/Research/C29.lean#L1103) |
| 7.4 | Measuring the architecture | [84](C29.pdf#page=84) | [85](C29.pdf#page=85) | [`C29.aTowerSize`](../../../MathBooks/Research/C29.lean#L1129) |
| 7.5 | When depth saves gates | [86](C29.pdf#page=86) | [87](C29.pdf#page=87) | [`C29.aSaving`](../../../MathBooks/Research/C29.lean#L1159) |
| 8.1 | The defect of a chord | [89](C29.pdf#page=89) | [90](C29.pdf#page=90) | [`C29.aGapBounds`](../../../MathBooks/Research/C29.lean#L1203) |
| 8.2 | A refinement identity | [91](C29.pdf#page=91) | [92](C29.pdf#page=92) | [`C29.aRefine`](../../../MathBooks/Research/C29.lean#L1229) |
| 8.3 | An exact remainder at every depth | [93](C29.pdf#page=93) | [94](C29.pdf#page=94) | [`C29.aRemainder`](../../../MathBooks/Research/C29.lean#L1261) |
| 8.4 | A one-sided uniform guarantee | [95](C29.pdf#page=95) | [96](C29.pdf#page=96) | [`C29.aSqError`](../../../MathBooks/Research/C29.lean#L1289) |
| 8.5 | Finding the worst input | [97](C29.pdf#page=97) | [98](C29.pdf#page=98) | [`C29.aSharp`](../../../MathBooks/Research/C29.lean#L1313) |
| 9.1 | Preparing two bounded coordinates | [100](C29.pdf#page=100) | [101](C29.pdf#page=101) | [`C29.aDiffRange`](../../../MathBooks/Research/C29.lean#L1355) |
| 9.2 | Recovering the interaction | [102](C29.pdf#page=102) | [103](C29.pdf#page=103) | [`C29.aPolar`](../../../MathBooks/Research/C29.lean#L1388) |
| 9.3 | Subtracting one-sided errors | [104](C29.pdf#page=104) | [105](C29.pdf#page=105) | [`C29.aProductError`](../../../MathBooks/Research/C29.lean#L1417) |
| 9.4 | Exact zero on the axes | [106](C29.pdf#page=106) | [107](C29.pdf#page=107) | [`C29.aProductZero`](../../../MathBooks/Research/C29.lean#L1448) |
| 9.5 | Changing the dynamic range | [108](C29.pdf#page=108) | [109](C29.pdf#page=109) | [`C29.aRescale`](../../../MathBooks/Research/C29.lean#L1473) |
| 10.1 | Repairing an intermediate output | [111](C29.pdf#page=111) | [112](C29.pdf#page=112) | [`C29.aRepair`](../../../MathBooks/Research/C29.lean#L1512) |
| 10.2 | Propagation through one multiplication | [113](C29.pdf#page=113) | [114](C29.pdf#page=114) | [`C29.aStep`](../../../MathBooks/Research/C29.lean#L1547) |
| 10.3 | A range invariant for arbitrary lists | [115](C29.pdf#page=115) | [116](C29.pdf#page=116) | [`C29.aInvariant`](../../../MathBooks/Research/C29.lean#L1584) |
| 10.4 | A uniform error for any arity | [117](C29.pdf#page=117) | [118](C29.pdf#page=118) | [`C29.aMany`](../../../MathBooks/Research/C29.lean#L1616) |
| 10.5 | Suppressing a whole product | [119](C29.pdf#page=119) | [120](C29.pdf#page=120) | [`C29.aSilent`](../../../MathBooks/Research/C29.lean#L1644) |
| 11.1 | The transpose arrives | [122](C29.pdf#page=122) | [123](C29.pdf#page=123) | [`C29.bAdj`](../../../MathBooks/Research/C29.lean#L1695) |
| 11.2 | Pulling through a coordinate gate | [124](C29.pdf#page=124) | [125](C29.pdf#page=125) | [`C29.bGate`](../../../MathBooks/Research/C29.lean#L1720) |
| 11.3 | The weight signal | [126](C29.pdf#page=126) | [127](C29.pdf#page=127) | [`C29.bOuter`](../../../MathBooks/Research/C29.lean#L1746) |
| 11.4 | One reverse pass for arbitrary depth | [128](C29.pdf#page=128) | [129](C29.pdf#page=129) | [`C29.bChain`](../../../MathBooks/Research/C29.lean#L1784) |
| 11.5 | A shared branch | [130](C29.pdf#page=130) | [131](C29.pdf#page=131) | [`C29.bMerge`](../../../MathBooks/Research/C29.lean#L1805) |
| 12.1 | A rule for multiplying perturbations | [133](C29.pdf#page=133) | [134](C29.pdf#page=134) | [`C29.bJetStep`](../../../MathBooks/Research/C29.lean#L1844) |
| 12.2 | Tracking all layers at once | [135](C29.pdf#page=135) | [136](C29.pdf#page=136) | [`C29.bJetDepth`](../../../MathBooks/Research/C29.lean#L1868) |
| 12.3 | Recovering the response backward | [137](C29.pdf#page=137) | [138](C29.pdf#page=138) | [`C29.bBackSum`](../../../MathBooks/Research/C29.lean#L1898) |
| 12.4 | A nonlinear gate with an exact remainder | [139](C29.pdf#page=139) | [140](C29.pdf#page=140) | [`C29.bJetSquare`](../../../MathBooks/Research/C29.lean#L1926) |
| 12.5 | Reading a centered difference | [141](C29.pdf#page=141) | [142](C29.pdf#page=142) | [`C29.bCentered`](../../../MathBooks/Research/C29.lean#L1953) |
| 13.1 | Moving in a prescribed direction | [144](C29.pdf#page=144) | [145](C29.pdf#page=145) | [`C29.bLine`](../../../MathBooks/Research/C29.lean#L1984) |
| 13.2 | Energy of a displaced residual | [146](C29.pdf#page=146) | [147](C29.pdf#page=147) | [`C29.bEnergy`](../../../MathBooks/Research/C29.lean#L2013) |
| 13.3 | The gradient certificate | [148](C29.pdf#page=148) | [149](C29.pdf#page=149) | [`C29.bQuadratic`](../../../MathBooks/Research/C29.lean#L2044) |
| 13.4 | Stability of a gradient step | [150](C29.pdf#page=150) | [151](C29.pdf#page=151) | [`C29.bDrop`](../../../MathBooks/Research/C29.lean#L2070) |
| 13.5 | An exact line search | [152](C29.pdf#page=152) | [153](C29.pdf#page=153) | [`C29.bLineSearch`](../../../MathBooks/Research/C29.lean#L2096) |
| 14.1 | The total cost of gradients | [155](C29.pdf#page=155) | [156](C29.pdf#page=156) | [`C29.bBudget`](../../../MathBooks/Research/C29.lean#L2130) |
| 14.2 | A small gradient somewhere | [157](C29.pdf#page=157) | [158](C29.pdf#page=158) | [`C29.bSmall`](../../../MathBooks/Research/C29.lean#L2156) |
| 14.3 | A geometric rate under gradient dominance | [159](C29.pdf#page=159) | [160](C29.pdf#page=160) | [`C29.bRate`](../../../MathBooks/Research/C29.lean#L2190) |
| 14.4 | A finite perturbation floor | [161](C29.pdf#page=161) | [162](C29.pdf#page=162) | [`C29.bFloor`](../../../MathBooks/Research/C29.lean#L2224) |
| 14.5 | Reversing a slow descent | [163](C29.pdf#page=163) | [164](C29.pdf#page=164) | [`C29.bInverse`](../../../MathBooks/Research/C29.lean#L2251) |
| 15.1 | Invisible parameter directions | [166](C29.pdf#page=166) | [167](C29.pdf#page=167) | [`C29.bNull`](../../../MathBooks/Research/C29.lean#L2295) |
| 15.2 | An invariant over training time | [168](C29.pdf#page=168) | [169](C29.pdf#page=169) | [`C29.bPersist`](../../../MathBooks/Research/C29.lean#L2324) |
| 15.3 | Interpolants differ invisibly | [170](C29.pdf#page=170) | [171](C29.pdf#page=171) | [`C29.bSame`](../../../MathBooks/Research/C29.lean#L2359) |
| 15.4 | A Pythagorean certificate of selection | [172](C29.pdf#page=172) | [173](C29.pdf#page=173) | [`C29.bSelect`](../../../MathBooks/Research/C29.lean#L2386) |
| 15.5 | Uniqueness without a rank assumption | [174](C29.pdf#page=174) | [175](C29.pdf#page=175) | [`C29.bUnique`](../../../MathBooks/Research/C29.lean#L2421) |
| 16.1 | Reading the round trip by rows | [177](C29.pdf#page=177) | [178](C29.pdf#page=178) | [`C29.bRows`](../../../MathBooks/Research/C29.lean#L2465) |
| 16.2 | Symmetry as a transfer principle | [179](C29.pdf#page=179) | [180](C29.pdf#page=180) | [`C29.bMode`](../../../MathBooks/Research/C29.lean#L2494) |
| 16.3 | Positive energy without diagonalizing | [181](C29.pdf#page=181) | [182](C29.pdf#page=182) | [`C29.bPositive`](../../../MathBooks/Research/C29.lean#L2533) |
| 16.4 | A filter at every horizon | [183](C29.pdf#page=183) | [184](C29.pdf#page=184) | [`C29.bFilter`](../../../MathBooks/Research/C29.lean#L2560) |
| 16.5 | How much motion can be tolerated? | [185](C29.pdf#page=185) | [186](C29.pdf#page=186) | [`C29.bMotion`](../../../MathBooks/Research/C29.lean#L2595) |
| 17.1 | The two-factor response | [188](C29.pdf#page=188) | [189](C29.pdf#page=189) | [`C29.bBilinear`](../../../MathBooks/Research/C29.lean#L2638) |
| 17.2 | The error of freezing features | [190](C29.pdf#page=190) | [191](C29.pdf#page=191) | [`C29.bMixScore`](../../../MathBooks/Research/C29.lean#L2675) |
| 17.3 | The sensitivity also trains | [192](C29.pdf#page=192) | [193](C29.pdf#page=193) | [`C29.bMovingScale`](../../../MathBooks/Research/C29.lean#L2703) |
| 17.4 | What balance retains | [194](C29.pdf#page=194) | [195](C29.pdf#page=195) | [`C29.bImbalance`](../../../MathBooks/Research/C29.lean#L2733) |
| 17.5 | Training at a critical multiplier | [196](C29.pdf#page=196) | [197](C29.pdf#page=197) | [`C29.bBalancePath`](../../../MathBooks/Research/C29.lean#L2756) |
| 18.1 | The diagonal evolves autonomously | [199](C29.pdf#page=199) | [200](C29.pdf#page=200) | [`C29.bDiagonal`](../../../MathBooks/Research/C29.lean#L2797) |
| 18.2 | Preventing an overshoot | [201](C29.pdf#page=201) | [202](C29.pdf#page=202) | [`C29.bSafe`](../../../MathBooks/Research/C29.lean#L2829) |
| 18.3 | Staying above the initial signal | [203](C29.pdf#page=203) | [204](C29.pdf#page=204) | [`C29.bBasin`](../../../MathBooks/Research/C29.lean#L2856) |
| 18.4 | Initialization enters the exponent | [205](C29.pdf#page=205) | [206](C29.pdf#page=206) | [`C29.bSignal`](../../../MathBooks/Research/C29.lean#L2885) |
| 18.5 | Equal lengths and the wrong sign | [207](C29.pdf#page=207) | [208](C29.pdf#page=208) | [`C29.bWrongSign`](../../../MathBooks/Research/C29.lean#L2917) |
| 19.1 | Homogeneity without dividing by a weight | [210](C29.pdf#page=210) | [211](C29.pdf#page=211) | [`C29.bHomogeneous`](../../../MathBooks/Research/C29.lean#L2957) |
| 19.2 | One coefficient per parameter | [212](C29.pdf#page=212) | [213](C29.pdf#page=213) | [`C29.bEuler`](../../../MathBooks/Research/C29.lean#L2988) |
| 19.3 | A finite change at any site | [214](C29.pdf#page=214) | [215](C29.pdf#page=215) | [`C29.bOneSite`](../../../MathBooks/Research/C29.lean#L3028) |
| 19.4 | Sensitivity at an equal initialization | [216](C29.pdf#page=216) | [217](C29.pdf#page=217) | [`C29.bEqualSites`](../../../MathBooks/Research/C29.lean#L3054) |
| 19.5 | A stationary chain at positive loss | [218](C29.pdf#page=218) | [219](C29.pdf#page=219) | [`C29.bDead`](../../../MathBooks/Research/C29.lean#L3083) |
| 20.1 | The cost of one mistake | [221](C29.pdf#page=221) | [222](C29.pdf#page=222) | [`C29.bMistake`](../../../MathBooks/Research/C29.lean#L3125) |
| 20.2 | Total length after many mistakes | [223](C29.pdf#page=223) | [224](C29.pdf#page=224) | [`C29.bMistakeCost`](../../../MathBooks/Research/C29.lean#L3149) |
| 20.3 | Progress toward a separator | [225](C29.pdf#page=225) | [226](C29.pdf#page=226) | [`C29.bProgress`](../../../MathBooks/Research/C29.lean#L3183) |
| 20.4 | A finite mistake bound | [227](C29.pdf#page=227) | [228](C29.pdf#page=228) | [`C29.bMargin`](../../../MathBooks/Research/C29.lean#L3218) |
| 20.5 | A witness against positive margin | [229](C29.pdf#page=229) | [230](C29.pdf#page=230) | [`C29.bWitness`](../../../MathBooks/Research/C29.lean#L3252) |
| 21.1 | Pointwise comparisons survive averaging | [232](C29.pdf#page=232) | [233](C29.pdf#page=233) | [`C29.cMono`](../../../MathBooks/Research/C29.lean#L3305) |
| 21.2 | Calibrating a loss scale | [234](C29.pdf#page=234) | [235](C29.pdf#page=235) | [`C29.cAffine`](../../../MathBooks/Research/C29.lean#L3328) |
| 21.3 | Moving a finite sum through risk | [236](C29.pdf#page=236) | [237](C29.pdf#page=237) | [`C29.cSum`](../../../MathBooks/Research/C29.lean#L3356) |
| 21.4 | Comparing two predictors on paired data | [238](C29.pdf#page=238) | [239](C29.pdf#page=239) | [`C29.cDiff`](../../../MathBooks/Research/C29.lean#L3383) |
| 21.5 | A second moment certificate | [240](C29.pdf#page=240) | [241](C29.pdf#page=241) | [`C29.cSecond`](../../../MathBooks/Research/C29.lean#L3409) |
| 22.1 | Bounding the noise of one observation | [243](C29.pdf#page=243) | [244](C29.pdf#page=244) | [`C29.cUnitVariance`](../../../MathBooks/Research/C29.lean#L3450) |
| 22.2 | A double sum of correlations | [245](C29.pdf#page=245) | [246](C29.pdf#page=246) | [`C29.cPairs`](../../../MathBooks/Research/C29.lean#L3479) |
| 22.3 | Removing the cross terms | [247](C29.pdf#page=247) | [248](C29.pdf#page=248) | [`C29.cAggregate`](../../../MathBooks/Research/C29.lean#L3508) |
| 22.4 | Dividing by the sample size | [249](C29.pdf#page=249) | [250](C29.pdf#page=250) | [`C29.cMeanError`](../../../MathBooks/Research/C29.lean#L3547) |
| 22.5 | A fixed predictor on a test set | [251](C29.pdf#page=251) | [252](C29.pdf#page=252) | [`C29.cFixed`](../../../MathBooks/Research/C29.lean#L3578) |
| 23.1 | Paying for a selected discrepancy | [254](C29.pdf#page=254) | [255](C29.pdf#page=255) | [`C29.cEnvelope`](../../../MathBooks/Research/C29.lean#L3618) |
| 23.2 | A finite selection bound | [256](C29.pdf#page=256) | [257](C29.pdf#page=257) | [`C29.cSelection`](../../../MathBooks/Research/C29.lean#L3646) |
| 23.3 | Comparing empirical and population tasks | [258](C29.pdf#page=258) | [259](C29.pdf#page=259) | [`C29.cCompare`](../../../MathBooks/Research/C29.lean#L3676) |
| 23.4 | A risk bound for approximate training | [260](C29.pdf#page=260) | [261](C29.pdf#page=261) | [`C29.cERM`](../../../MathBooks/Research/C29.lean#L3702) |
| 23.5 | A tight example for selection | [262](C29.pdf#page=262) | [263](C29.pdf#page=263) | [`C29.cAdaptiveExample`](../../../MathBooks/Research/C29.lean#L3744) |
| 24.1 | An error convention at ties | [265](C29.pdf#page=265) | [266](C29.pdf#page=266) | [`C29.cRiskMono`](../../../MathBooks/Research/C29.lean#L3787) |
| 24.2 | Paying once for a perturbation | [267](C29.pdf#page=267) | [268](C29.pdf#page=268) | [`C29.cTransfer`](../../../MathBooks/Research/C29.lean#L3814) |
| 24.3 | A certificate from the last layer | [269](C29.pdf#page=269) | [270](C29.pdf#page=270) | [`C29.cReadError`](../../../MathBooks/Research/C29.lean#L3848) |
| 24.4 | From a compressed certificate to the original | [271](C29.pdf#page=271) | [272](C29.pdf#page=272) | [`C29.cBridge`](../../../MathBooks/Research/C29.lean#L3878) |
| 24.5 | Failure away from the training support | [273](C29.pdf#page=273) | [274](C29.pdf#page=274) | [`C29.cBlindSpot`](../../../MathBooks/Research/C29.lean#L3904) |
| 25.1 | The empty sample and the next draw | [276](C29.pdf#page=276) | [277](C29.pdf#page=277) | [`C29.cDrawConst`](../../../MathBooks/Research/C29.lean#L3949) |
| 25.2 | Ordering two sample statistics | [278](C29.pdf#page=278) | [279](C29.pdf#page=279) | [`C29.cDrawMono`](../../../MathBooks/Research/C29.lean#L3973) |
| 25.3 | Carrying a common multiplier | [280](C29.pdf#page=280) | [281](C29.pdf#page=281) | [`C29.cDrawScale`](../../../MathBooks/Research/C29.lean#L4003) |
| 25.4 | Summing a book of candidates | [282](C29.pdf#page=282) | [283](C29.pdf#page=283) | [`C29.cDrawSum`](../../../MathBooks/Research/C29.lean#L4034) |
| 25.5 | Passing every observed example | [284](C29.pdf#page=284) | [285](C29.pdf#page=285) | [`C29.cClean`](../../../MathBooks/Research/C29.lean#L4064) |
| 26.1 | The risk is a probability | [287](C29.pdf#page=287) | [288](C29.pdf#page=288) | [`C29.cRiskRange`](../../../MathBooks/Research/C29.lean#L4103) |
| 26.2 | An alarm attached to a message | [289](C29.pdf#page=289) | [290](C29.pdf#page=290) | [`C29.cBinary`](../../../MathBooks/Research/C29.lean#L4135) |
| 26.3 | The danger of a fixed message | [291](C29.pdf#page=291) | [292](C29.pdf#page=292) | [`C29.cFixedAlarm`](../../../MathBooks/Research/C29.lean#L4170) |
| 26.4 | Choosing a code from the sample | [293](C29.pdf#page=293) | [294](C29.pdf#page=294) | [`C29.cBook`](../../../MathBooks/Research/C29.lean#L4205) |
| 26.5 | Spending a confidence budget | [295](C29.pdf#page=295) | [296](C29.pdf#page=296) | [`C29.cAllocate`](../../../MathBooks/Research/C29.lean#L4239) |
| 27.1 | Separating two sources of error | [298](C29.pdf#page=298) | [299](C29.pdf#page=299) | [`C29.cDrawAdd`](../../../MathBooks/Research/C29.lean#L4274) |
| 27.2 | Moving a fresh example past the sample | [300](C29.pdf#page=300) | [301](C29.pdf#page=301) | [`C29.cExchange`](../../../MathBooks/Research/C29.lean#L4305) |
| 27.3 | Swapping the evaluation point | [302](C29.pdf#page=302) | [303](C29.pdf#page=303) | [`C29.cHead`](../../../MathBooks/Research/C29.lean#L4332) |
| 27.4 | A rule with a fixed prefix | [304](C29.pdf#page=304) | [305](C29.pdf#page=305) | [`C29.cTail`](../../../MathBooks/Research/C29.lean#L4371) |
| 27.5 | An expected gap for any sample size | [306](C29.pdf#page=306) | [307](C29.pdf#page=307) | [`C29.cGap`](../../../MathBooks/Research/C29.lean#L4400) |
| 28.1 | Splitting a training history | [309](C29.pdf#page=309) | [310](C29.pdf#page=310) | [`C29.cJoin`](../../../MathBooks/Research/C29.lean#L4461) |
| 28.2 | Running a common suffix | [311](C29.pdf#page=311) | [312](C29.pdf#page=312) | [`C29.cSuffix`](../../../MathBooks/Research/C29.lean#L4487) |
| 28.3 | The influence of one position | [313](C29.pdf#page=313) | [314](C29.pdf#page=314) | [`C29.cInfluence`](../../../MathBooks/Research/C29.lean#L4515) |
| 28.4 | From state variation to loss variation | [315](C29.pdf#page=315) | [316](C29.pdf#page=316) | [`C29.cOnlineStable`](../../../MathBooks/Research/C29.lean#L4543) |
| 28.5 | Tuning a rate to the horizon | [317](C29.pdf#page=317) | [318](C29.pdf#page=318) | [`C29.cPlanned`](../../../MathBooks/Research/C29.lean#L4578) |
| 29.1 | Two ways to average a margin | [320](C29.pdf#page=320) | [321](C29.pdf#page=321) | [`C29.cVoteMean`](../../../MathBooks/Research/C29.lean#L4618) |
| 29.2 | Measuring disagreement through the square | [322](C29.pdf#page=322) | [323](C29.pdf#page=323) | [`C29.cVoteSquare`](../../../MathBooks/Research/C29.lean#L4647) |
| 29.3 | A quadratic upper bound on mistakes | [324](C29.pdf#page=324) | [325](C29.pdf#page=325) | [`C29.cTilt`](../../../MathBooks/Research/C29.lean#L4679) |
| 29.4 | A second moment bound for a vote | [326](C29.pdf#page=326) | [327](C29.pdf#page=327) | [`C29.cCantelli`](../../../MathBooks/Research/C29.lean#L4707) |
| 29.5 | Binary voters and disagreement | [328](C29.pdf#page=328) | [329](C29.pdf#page=329) | [`C29.cDisagreement`](../../../MathBooks/Research/C29.lean#L4741) |
| 30.1 | Reweighting a loss | [331](C29.pdf#page=331) | [332](C29.pdf#page=332) | [`C29.cReweight`](../../../MathBooks/Research/C29.lean#L4774) |
| 30.2 | A relative guarantee | [333](C29.pdf#page=333) | [334](C29.pdf#page=334) | [`C29.cRelative`](../../../MathBooks/Research/C29.lean#L4800) |
| 30.3 | An additive guarantee under arbitrary shift | [335](C29.pdf#page=335) | [336](C29.pdf#page=336) | [`C29.cShift`](../../../MathBooks/Research/C29.lean#L4830) |
| 30.4 | Which loss witnesses the shift? | [337](C29.pdf#page=337) | [338](C29.pdf#page=338) | [`C29.cWitness`](../../../MathBooks/Research/C29.lean#L4865) |
| 30.5 | Closing the transfer argument | [339](C29.pdf#page=339) | [340](C29.pdf#page=340) | [`C29.cDeploy`](../../../MathBooks/Research/C29.lean#L4909) |
| 31.1 | A probability row from scores | [342](C29.pdf#page=342) | [343](C29.pdf#page=343) | [`C29.dMass`](../../../MathBooks/Research/C29.lean#L4950) |
| 31.2 | A common change of units | [344](C29.pdf#page=344) | [345](C29.pdf#page=345) | [`C29.dUnits`](../../../MathBooks/Research/C29.lean#L4971) |
| 31.3 | The range of a read | [346](C29.pdf#page=346) | [347](C29.pdf#page=347) | [`C29.dInterval`](../../../MathBooks/Research/C29.lean#L4997) |
| 31.4 | When values are perturbed | [348](C29.pdf#page=348) | [349](C29.pdf#page=349) | [`C29.dValues`](../../../MathBooks/Research/C29.lean#L5027) |
| 31.5 | A bound on changing attention | [350](C29.pdf#page=350) | [351](C29.pdf#page=351) | [`C29.dWeights`](../../../MathBooks/Research/C29.lean#L5060) |
| 32.1 | Combining two reads | [353](C29.pdf#page=353) | [354](C29.pdf#page=354) | [`C29.dCombine`](../../../MathBooks/Research/C29.lean#L5109) |
| 32.2 | Conservation under composition | [355](C29.pdf#page=355) | [356](C29.pdf#page=356) | [`C29.dRouteRow`](../../../MathBooks/Research/C29.lean#L5130) |
| 32.3 | A persistent causal mask | [357](C29.pdf#page=357) | [358](C29.pdf#page=358) | [`C29.dCausal`](../../../MathBooks/Research/C29.lean#L5159) |
| 32.4 | The path followed by a deep read | [359](C29.pdf#page=359) | [360](C29.pdf#page=360) | [`C29.dDeepRead`](../../../MathBooks/Research/C29.lean#L5191) |
| 32.5 | Two paths that cancel | [361](C29.pdf#page=361) | [362](C29.pdf#page=362) | [`C29.dCancel`](../../../MathBooks/Research/C29.lean#L5215) |
| 33.1 | From pairwise bounds to one read | [364](C29.pdf#page=364) | [365](C29.pdf#page=365) | [`C29.dOneSpread`](../../../MathBooks/Research/C29.lean#L5256) |
| 33.2 | Comparing two rows | [366](C29.pdf#page=366) | [367](C29.pdf#page=367) | [`C29.dTwoSpread`](../../../MathBooks/Research/C29.lean#L5279) |
| 33.3 | Removing a common component | [368](C29.pdf#page=368) | [369](C29.pdf#page=369) | [`C29.dCommon`](../../../MathBooks/Research/C29.lean#L5304) |
| 33.4 | A depth-dependent certificate | [370](C29.pdf#page=370) | [371](C29.pdf#page=371) | [`C29.dMixDepth`](../../../MathBooks/Research/C29.lean#L5333) |
| 33.5 | A sharp two-token test | [372](C29.pdf#page=372) | [373](C29.pdf#page=373) | [`C29.dSharp`](../../../MathBooks/Research/C29.lean#L5361) |
| 34.1 | An upper bound for a residual step | [375](C29.pdf#page=375) | [376](C29.pdf#page=376) | [`C29.dUpper`](../../../MathBooks/Research/C29.lean#L5399) |
| 34.2 | A lower bound for the same step | [377](C29.pdf#page=377) | [378](C29.pdf#page=378) | [`C29.dLower`](../../../MathBooks/Research/C29.lean#L5429) |
| 34.3 | No collision at arbitrary depth | [379](C29.pdf#page=379) | [380](C29.pdf#page=380) | [`C29.dNoCollision`](../../../MathBooks/Research/C29.lean#L5455) |
| 34.4 | An error added to the update | [381](C29.pdf#page=381) | [382](C29.pdf#page=382) | [`C29.dLocalError`](../../../MathBooks/Research/C29.lean#L5488) |
| 34.5 | A finite accumulation formula | [383](C29.pdf#page=383) | [384](C29.pdf#page=384) | [`C29.dAccum`](../../../MathBooks/Research/C29.lean#L5513) |
| 35.1 | The centered sum | [386](C29.pdf#page=386) | [387](C29.pdf#page=387) | [`C29.dCentered`](../../../MathBooks/Research/C29.lean#L5549) |
| 35.2 | Changing the origin of every channel | [388](C29.pdf#page=388) | [389](C29.pdf#page=389) | [`C29.dShift`](../../../MathBooks/Research/C29.lean#L5569) |
| 35.3 | The price of another center | [390](C29.pdf#page=390) | [391](C29.pdf#page=391) | [`C29.dPrice`](../../../MathBooks/Research/C29.lean#L5602) |
| 35.4 | Centering contracts differences | [392](C29.pdf#page=392) | [393](C29.pdf#page=393) | [`C29.dCenterBound`](../../../MathBooks/Research/C29.lean#L5635) |
| 35.5 | Two expressions for variance | [394](C29.pdf#page=394) | [395](C29.pdf#page=395) | [`C29.dPairs`](../../../MathBooks/Research/C29.lean#L5674) |
| 36.1 | Energy after rescaling | [397](C29.pdf#page=397) | [398](C29.pdf#page=398) | [`C29.dRadEnergy`](../../../MathBooks/Research/C29.lean#L5721) |
| 36.2 | Canceling the cross term | [399](C29.pdf#page=399) | [400](C29.pdf#page=400) | [`C29.dCross`](../../../MathBooks/Research/C29.lean#L5750) |
| 36.3 | A nonnegative radial surplus | [401](C29.pdf#page=401) | [402](C29.pdf#page=402) | [`C29.dSurplus`](../../../MathBooks/Research/C29.lean#L5779) |
| 36.4 | A uniform bound away from zero | [403](C29.pdf#page=403) | [404](C29.pdf#page=404) | [`C29.dStableRad`](../../../MathBooks/Research/C29.lean#L5814) |
| 36.5 | Returning to a centered layer | [405](C29.pdf#page=405) | [406](C29.pdf#page=406) | [`C29.dLayerBound`](../../../MathBooks/Research/C29.lean#L5842) |
| 37.1 | Sufficient statistics for a read | [408](C29.pdf#page=408) | [409](C29.pdf#page=409) | [`C29.dTotals`](../../../MathBooks/Research/C29.lean#L5874) |
| 37.2 | Two blocks with independent scales | [410](C29.pdf#page=410) | [411](C29.pdf#page=411) | [`C29.dRescale`](../../../MathBooks/Research/C29.lean#L5897) |
| 37.3 | A running change of representation | [412](C29.pdf#page=412) | [413](C29.pdf#page=413) | [`C29.dRunning`](../../../MathBooks/Research/C29.lean#L5926) |
| 37.4 | The final ratio at arbitrary length | [414](C29.pdf#page=414) | [415](C29.pdf#page=415) | [`C29.dOnline`](../../../MathBooks/Research/C29.lean#L5951) |
| 37.5 | Can two block averages be averaged? | [416](C29.pdf#page=416) | [417](C29.pdf#page=417) | [`C29.dAverages`](../../../MathBooks/Research/C29.lean#L5980) |
| 38.1 | Move the query past the sum | [419](C29.pdf#page=419) | [420](C29.pdf#page=420) | [`C29.dFeatures`](../../../MathBooks/Research/C29.lean#L6015) |
| 38.2 | The denominator has its own state | [421](C29.pdf#page=421) | [422](C29.pdf#page=422) | [`C29.dTwoStates`](../../../MathBooks/Research/C29.lean#L6045) |
| 38.3 | Prefix memory for an unseen query | [423](C29.pdf#page=423) | [424](C29.pdf#page=424) | [`C29.dMemory`](../../../MathBooks/Research/C29.lean#L6079) |
| 38.4 | What a compressed state cannot see | [425](C29.pdf#page=425) | [426](C29.pdf#page=426) | [`C29.dUnseen`](../../../MathBooks/Research/C29.lean#L6110) |
| 38.5 | Perfect retrieval from matching features | [427](C29.pdf#page=427) | [428](C29.pdf#page=428) | [`C29.dRetrieve`](../../../MathBooks/Research/C29.lean#L6141) |
| 39.1 | A summary for two consecutive blocks | [430](C29.pdf#page=430) | [431](C29.pdf#page=431) | [`C29.dSequential`](../../../MathBooks/Research/C29.lean#L6181) |
| 39.2 | Regrouping a scan | [432](C29.pdf#page=432) | [433](C29.pdf#page=433) | [`C29.dAssociative`](../../../MathBooks/Research/C29.lean#L6204) |
| 39.3 | A summary for any prefix | [434](C29.pdf#page=434) | [435](C29.pdf#page=435) | [`C29.dPrefix`](../../../MathBooks/Research/C29.lean#L6230) |
| 39.4 | Exactly how much survives | [436](C29.pdf#page=436) | [437](C29.pdf#page=437) | [`C29.dMemoryProduct`](../../../MathBooks/Research/C29.lean#L6255) |
| 39.5 | Splitting old state from a new write | [438](C29.pdf#page=438) | [439](C29.pdf#page=439) | [`C29.dGateRange`](../../../MathBooks/Research/C29.lean#L6283) |
| 40.1 | The correction encoded by residuals | [441](C29.pdf#page=441) | [442](C29.pdf#page=442) | [`C29.dCorrection`](../../../MathBooks/Research/C29.lean#L6326) |
| 40.2 | A gradient step as an attention read | [443](C29.pdf#page=443) | [444](C29.pdf#page=444) | [`C29.dContext`](../../../MathBooks/Research/C29.lean#L6364) |
| 40.3 | A context with orthonormal rows | [445](C29.pdf#page=445) | [446](C29.pdf#page=446) | [`C29.dOrtho`](../../../MathBooks/Research/C29.lean#L6392) |
| 40.4 | Repeating the internal learner | [447](C29.pdf#page=447) | [448](C29.pdf#page=448) | [`C29.dRepeat`](../../../MathBooks/Research/C29.lean#L6418) |
| 40.5 | A query the learner cannot change | [449](C29.pdf#page=449) | [450](C29.pdf#page=450) | [`C29.dBlind`](../../../MathBooks/Research/C29.lean#L6449) |
