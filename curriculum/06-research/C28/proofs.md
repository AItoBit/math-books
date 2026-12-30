# C28 · Proof index

Every numbered result is paired with its proof in Lean. The left page of each pair presents the statement and mathematical argument. The next page prints the corresponding declarations in source order. The [registry](proofs.json) records locations, direct references to earlier book theorems and transitive axiom dependencies. The [compiler output](checks.txt) gives the elaborated types.

| Result | Topic | Text | Lean | Source |
| --- | --- | ---: | ---: | --- |
| 1.1 | A raw objective has units | [12](C28.pdf#page=12) | [13](C28.pdf#page=13) | [`C28.sLoss_nonneg`](../../../MathBooks/Research/C28.lean#L97) |
| 1.2 | A single bad collocation site | [14](C28.pdf#page=14) | [15](C28.pdf#page=15) | [`C28.sSite`](../../../MathBooks/Research/C28.lean#L118) |
| 1.3 | Interpreting exact training | [16](C28.pdf#page=16) | [17](C28.pdf#page=17) | [`C28.sLoss_zero`](../../../MathBooks/Research/C28.lean#L142) |
| 1.4 | Weights that preserve information | [18](C28.pdf#page=18) | [19](C28.pdf#page=19) | [`C28.sWeightFloor`](../../../MathBooks/Research/C28.lean#L173) |
| 1.5 | Residuals evaluated with imperfect physics | [20](C28.pdf#page=20) | [21](C28.pdf#page=21) | [`C28.sLoss_add`](../../../MathBooks/Research/C28.lean#L200) |
| 1.6 | What averaging two predictions saves | [22](C28.pdf#page=22) | [23](C28.pdf#page=23) | [`C28.sMid`](../../../MathBooks/Research/C28.lean#L226) |
| 1.7 | Agreement between minimizers | [24](C28.pdf#page=24) | [25](C28.pdf#page=25) | [`C28.sAgree`](../../../MathBooks/Research/C28.lean#L251) |
| 1.8 | Changing the units of the equation | [26](C28.pdf#page=26) | [27](C28.pdf#page=27) | [`C28.sLoss_scale`](../../../MathBooks/Research/C28.lean#L278) |
| 1.9 | Exercise on nearly optimal residuals | [28](C28.pdf#page=28) | [29](C28.pdf#page=29) | [`C28.sNear`](../../../MathBooks/Research/C28.lean#L302) |
| 2.1 | An affine lift with an adjustable interior | [31](C28.pdf#page=31) | [32](C28.pdf#page=32) | [`C28.sEnds`](../../../MathBooks/Research/C28.lean#L338) |
| 2.2 | Conditioning the adjustable coordinate | [33](C28.pdf#page=33) | [34](C28.pdf#page=34) | [`C28.sLiftGap`](../../../MathBooks/Research/C28.lean#L360) |
| 2.3 | Where the gain is largest | [35](C28.pdf#page=35) | [36](C28.pdf#page=36) | [`C28.sGain`](../../../MathBooks/Research/C28.lean#L386) |
| 2.4 | Solving for a hidden value | [37](C28.pdf#page=37) | [38](C28.pdf#page=38) | [`C28.sInterior`](../../../MathBooks/Research/C28.lean#L411) |
| 2.5 | A polynomial invisible to the sensors | [39](C28.pdf#page=39) | [40](C28.pdf#page=40) | [`C28.sHidden`](../../../MathBooks/Research/C28.lean#L442) |
| 2.6 | Certifying a genuine blind direction | [41](C28.pdf#page=41) | [42](C28.pdf#page=42) | [`C28.sVisible`](../../../MathBooks/Research/C28.lean#L463) |
| 2.7 | The whole loss is unchanged | [43](C28.pdf#page=43) | [44](C28.pdf#page=44) | [`C28.sSameData`](../../../MathBooks/Research/C28.lean#L491) |
| 2.8 | Recovering the adjustable coordinate | [45](C28.pdf#page=45) | [46](C28.pdf#page=46) | [`C28.sRecover`](../../../MathBooks/Research/C28.lean#L517) |
| 2.9 | Exercise on arbitrary hidden discrepancies | [47](C28.pdf#page=47) | [48](C28.pdf#page=48) | [`C28.sBlindShift`](../../../MathBooks/Research/C28.lean#L544) |
| 3.1 | Three moments of a row | [50](C28.pdf#page=50) | [51](C28.pdf#page=51) | [`C28.sMoments`](../../../MathBooks/Research/C28.lean#L581) |
| 3.2 | Why three points leave no freedom | [52](C28.pdf#page=52) | [53](C28.pdf#page=53) | [`C28.sThreePoints`](../../../MathBooks/Research/C28.lean#L613) |
| 3.3 | Examining the first even defect | [54](C28.pdf#page=54) | [55](C28.pdf#page=55) | [`C28.sEvenDefect`](../../../MathBooks/Research/C28.lean#L649) |
| 3.4 | Choosing a correction direction | [56](C28.pdf#page=56) | [57](C28.pdf#page=57) | [`C28.sFourth`](../../../MathBooks/Research/C28.lean#L671) |
| 3.5 | A coefficient chosen by a network | [58](C28.pdf#page=58) | [59](C28.pdf#page=59) | [`C28.sPatchResponse`](../../../MathBooks/Research/C28.lean#L701) |
| 3.6 | Exactness fixes the quartic correction | [60](C28.pdf#page=60) | [61](C28.pdf#page=61) | [`C28.sFixWeight`](../../../MathBooks/Research/C28.lean#L723) |
| 3.7 | The row on arbitrary inputs | [62](C28.pdf#page=62) | [63](C28.pdf#page=63) | [`C28.sRow`](../../../MathBooks/Research/C28.lean#L756) |
| 3.8 | A deterministic noise budget | [64](C28.pdf#page=64) | [65](C28.pdf#page=65) | [`C28.sYoung`](../../../MathBooks/Research/C28.lean#L787) |
| 3.9 | Exercise on accuracy and sensitivity | [66](C28.pdf#page=66) | [67](C28.pdf#page=67) | [`C28.sNoiseCost`](../../../MathBooks/Research/C28.lean#L814) |
| 4.1 | Accumulating a discrete gradient | [69](C28.pdf#page=69) | [70](C28.pdf#page=70) | [`C28.sChain`](../../../MathBooks/Research/C28.lean#L846) |
| 4.2 | A discrete product rule | [71](C28.pdf#page=71) | [72](C28.pdf#page=72) | [`C28.sProductRule`](../../../MathBooks/Research/C28.lean#L872) |
| 4.3 | Summation by parts with traces | [73](C28.pdf#page=73) | [74](C28.pdf#page=74) | [`C28.sParts`](../../../MathBooks/Research/C28.lean#L904) |
| 4.4 | Which Laplacian is positive? | [75](C28.pdf#page=75) | [76](C28.pdf#page=76) | [`C28.sStiffRow`](../../../MathBooks/Research/C28.lean#L935) |
| 4.5 | The weak equation | [77](C28.pdf#page=77) | [78](C28.pdf#page=78) | [`C28.sWeak`](../../../MathBooks/Research/C28.lean#L959) |
| 4.6 | Reciprocity of two test problems | [79](C28.pdf#page=79) | [80](C28.pdf#page=80) | [`C28.sReciprocity`](../../../MathBooks/Research/C28.lean#L984) |
| 4.7 | Energy from a strong residual | [81](C28.pdf#page=81) | [82](C28.pdf#page=82) | [`C28.sGreen`](../../../MathBooks/Research/C28.lean#L1015) |
| 4.8 | Nonuniform conductivity | [83](C28.pdf#page=83) | [84](C28.pdf#page=84) | [`C28.sMaterial`](../../../MathBooks/Research/C28.lean#L1042) |
| 4.9 | Exercise on zero energy | [85](C28.pdf#page=85) | [86](C28.pdf#page=86) | [`C28.sAnchored`](../../../MathBooks/Research/C28.lean#L1072) |
| 5.1 | A cumulative sum estimate | [88](C28.pdf#page=88) | [89](C28.pdf#page=89) | [`C28.sCumulative`](../../../MathBooks/Research/C28.lean#L1110) |
| 5.2 | Extending a prefix | [90](C28.pdf#page=90) | [91](C28.pdf#page=91) | [`C28.sPrefix`](../../../MathBooks/Research/C28.lean#L1134) |
| 5.3 | One pinned endpoint | [92](C28.pdf#page=92) | [93](C28.pdf#page=93) | [`C28.sPinned`](../../../MathBooks/Research/C28.lean#L1162) |
| 5.4 | Discrete Poincaré inequality | [94](C28.pdf#page=94) | [95](C28.pdf#page=95) | [`C28.sPoincare`](../../../MathBooks/Research/C28.lean#L1190) |
| 5.5 | Discarding the unused equation | [96](C28.pdf#page=96) | [97](C28.pdf#page=97) | [`C28.sMaskedGreen`](../../../MathBooks/Research/C28.lean#L1226) |
| 5.6 | A stability argument without division | [98](C28.pdf#page=98) | [99](C28.pdf#page=99) | [`C28.sAbsorb`](../../../MathBooks/Research/C28.lean#L1254) |
| 5.7 | The operator certificate | [100](C28.pdf#page=100) | [101](C28.pdf#page=101) | [`C28.sCertificate`](../../../MathBooks/Research/C28.lean#L1284) |
| 5.8 | Returning to physical units | [102](C28.pdf#page=102) | [103](C28.pdf#page=103) | [`C28.sPhysicalBound`](../../../MathBooks/Research/C28.lean#L1320) |
| 5.9 | Exercise on a reference solution | [104](C28.pdf#page=104) | [105](C28.pdf#page=105) | [`C28.sCompare`](../../../MathBooks/Research/C28.lean#L1341) |
| 6.1 | A telescoping flux budget | [107](C28.pdf#page=107) | [108](C28.pdf#page=108) | [`C28.sBudget`](../../../MathBooks/Research/C28.lean#L1386) |
| 6.2 | Closing the periodic seam | [109](C28.pdf#page=109) | [110](C28.pdf#page=110) | [`C28.sPeriodic`](../../../MathBooks/Research/C28.lean#L1412) |
| 6.3 | Measuring drift over a trajectory | [111](C28.pdf#page=111) | [112](C28.pdf#page=112) | [`C28.sTrajectory`](../../../MathBooks/Research/C28.lean#L1438) |
| 6.4 | An undetectable flux offset | [113](C28.pdf#page=113) | [114](C28.pdf#page=114) | [`C28.sFluxOffset`](../../../MathBooks/Research/C28.lean#L1467) |
| 6.5 | Characterizing the ambiguity | [115](C28.pdf#page=115) | [116](C28.pdf#page=116) | [`C28.sFluxGauge`](../../../MathBooks/Research/C28.lean#L1489) |
| 6.6 | Nonuniform cell volumes | [117](C28.pdf#page=117) | [118](C28.pdf#page=118) | [`C28.sVolumes`](../../../MathBooks/Research/C28.lean#L1524) |
| 6.7 | A mesh with arbitrary connectivity | [119](C28.pdf#page=119) | [120](C28.pdf#page=120) | [`C28.sSkewTotal`](../../../MathBooks/Research/C28.lean#L1559) |
| 6.8 | Projecting raw pair predictions | [121](C28.pdf#page=121) | [122](C28.pdf#page=122) | [`C28.sMeshMass`](../../../MathBooks/Research/C28.lean#L1597) |
| 6.9 | Exercise on local growth | [123](C28.pdf#page=123) | [124](C28.pdf#page=124) | [`C28.sMassGrowth`](../../../MathBooks/Research/C28.lean#L1623) |
| 7.1 | A monotone local rule | [126](C28.pdf#page=126) | [127](C28.pdf#page=127) | [`C28.sMonotone`](../../../MathBooks/Research/C28.lean#L1662) |
| 7.2 | A local maximum principle | [128](C28.pdf#page=128) | [129](C28.pdf#page=129) | [`C28.sInterval`](../../../MathBooks/Research/C28.lean#L1685) |
| 7.3 | The entropy lost at an interface | [130](C28.pdf#page=130) | [131](C28.pdf#page=131) | [`C28.sDissipation`](../../../MathBooks/Research/C28.lean#L1714) |
| 7.4 | Realizing the mixture by a flux | [132](C28.pdf#page=132) | [133](C28.pdf#page=133) | [`C28.sSweepMass`](../../../MathBooks/Research/C28.lean#L1742) |
| 7.5 | Summing the entropy defect | [134](C28.pdf#page=134) | [135](C28.pdf#page=135) | [`C28.sEntropy`](../../../MathBooks/Research/C28.lean#L1769) |
| 7.6 | Global contraction of the squared size | [136](C28.pdf#page=136) | [137](C28.pdf#page=137) | [`C28.sSweepBound`](../../../MathBooks/Research/C28.lean#L1802) |
| 7.7 | Stability of differences | [138](C28.pdf#page=138) | [139](C28.pdf#page=139) | [`C28.sSweepDistance`](../../../MathBooks/Research/C28.lean#L1829) |
| 7.8 | A selector perturbation | [140](C28.pdf#page=140) | [141](C28.pdf#page=141) | [`C28.sSelector`](../../../MathBooks/Research/C28.lean#L1862) |
| 7.9 | Exercise on inadmissible coefficients | [142](C28.pdf#page=142) | [143](C28.pdf#page=143) | [`C28.sUnstable`](../../../MathBooks/Research/C28.lean#L1885) |
| 8.1 | Pushing a proposal through the operator | [145](C28.pdf#page=145) | [146](C28.pdf#page=146) | [`C28.sPhysLinear`](../../../MathBooks/Research/C28.lean#L1919) |
| 8.2 | A residual for every candidate step | [147](C28.pdf#page=147) | [148](C28.pdf#page=148) | [`C28.sResidualMove`](../../../MathBooks/Research/C28.lean#L1950) |
| 8.3 | An exact quadratic loss model | [149](C28.pdf#page=149) | [150](C28.pdf#page=150) | [`C28.sQuadratic`](../../../MathBooks/Research/C28.lean#L1976) |
| 8.4 | The excess from a mistuned step | [151](C28.pdf#page=151) | [152](C28.pdf#page=152) | [`C28.sStepExcess`](../../../MathBooks/Research/C28.lean#L2004) |
| 8.5 | Computing an optimal real step | [153](C28.pdf#page=153) | [154](C28.pdf#page=154) | [`C28.sBest`](../../../MathBooks/Research/C28.lean#L2032) |
| 8.6 | A division-free acceptance condition | [155](C28.pdf#page=155) | [156](C28.pdf#page=156) | [`C28.sAccept`](../../../MathBooks/Research/C28.lean#L2058) |
| 8.7 | A run of accepted proposals | [157](C28.pdf#page=157) | [158](C28.pdf#page=158) | [`C28.sRun`](../../../MathBooks/Research/C28.lean#L2086) |
| 8.8 | What the residual says about the field | [159](C28.pdf#page=159) | [160](C28.pdf#page=160) | [`C28.sFieldBound`](../../../MathBooks/Research/C28.lean#L2123) |
| 8.9 | Exercise on a backward direction | [161](C28.pdf#page=161) | [162](C28.pdf#page=162) | [`C28.sWrongWay`](../../../MathBooks/Research/C28.lean#L2151) |
| 9.1 | A constant current from interior balance | [164](C28.pdf#page=164) | [165](C28.pdf#page=165) | [`C28.sConstantCurrent`](../../../MathBooks/Research/C28.lean#L2178) |
| 9.2 | The resistance measured by the endpoints | [166](C28.pdf#page=166) | [167](C28.pdf#page=167) | [`C28.sSeries`](../../../MathBooks/Research/C28.lean#L2211) |
| 9.3 | A boundary measurement cannot locate a layer | [168](C28.pdf#page=168) | [169](C28.pdf#page=169) | [`C28.sSwapLayers`](../../../MathBooks/Research/C28.lean#L2242) |
| 9.4 | Identifying one illuminated edge | [170](C28.pdf#page=170) | [171](C28.pdf#page=171) | [`C28.sEdgeIdentify`](../../../MathBooks/Research/C28.lean#L2268) |
| 9.5 | Quantitative excitation on a chain | [172](C28.pdf#page=172) | [173](C28.pdf#page=173) | [`C28.sExcited`](../../../MathBooks/Research/C28.lean#L2293) |
| 9.6 | Pooling several experiments | [174](C28.pdf#page=174) | [175](C28.pdf#page=175) | [`C28.sPoolEdge`](../../../MathBooks/Research/C28.lean#L2324) |
| 9.7 | A global certificate from pooled probes | [176](C28.pdf#page=176) | [177](C28.pdf#page=177) | [`C28.sPooled`](../../../MathBooks/Research/C28.lean#L2348) |
| 9.8 | Noisy comparison without a known truth | [178](C28.pdf#page=178) | [179](C28.pdf#page=179) | [`C28.sFitDiameter`](../../../MathBooks/Research/C28.lean#L2381) |
| 9.9 | Exercise on a missing excitation | [180](C28.pdf#page=180) | [181](C28.pdf#page=181) | [`C28.sDarkEdge`](../../../MathBooks/Research/C28.lean#L2407) |
| 10.1 | Balancing a measurement and a prediction | [183](C28.pdf#page=183) | [184](C28.pdf#page=184) | [`C28.sNormal`](../../../MathBooks/Research/C28.lean#L2445) |
| 10.2 | Completing the square at the optimizer | [185](C28.pdf#page=185) | [186](C28.pdf#page=186) | [`C28.sCostGap`](../../../MathBooks/Research/C28.lean#L2471) |
| 10.3 | A certificate over the entire mesh | [187](C28.pdf#page=187) | [188](C28.pdf#page=188) | [`C28.sGlobalGap`](../../../MathBooks/Research/C28.lean#L2504) |
| 10.4 | Uniqueness on the fitted coordinates | [189](C28.pdf#page=189) | [190](C28.pdf#page=190) | [`C28.sOptimal`](../../../MathBooks/Research/C28.lean#L2530) |
| 10.5 | Quantifying the reference bias | [191](C28.pdf#page=191) | [192](C28.pdf#page=192) | [`C28.sReferenceBias`](../../../MathBooks/Research/C28.lean#L2561) |
| 10.6 | A sharp bound on noise transmission | [193](C28.pdf#page=193) | [194](C28.pdf#page=194) | [`C28.sNoise`](../../../MathBooks/Research/C28.lean#L2587) |
| 10.7 | Data perturbations on an arbitrary mesh | [195](C28.pdf#page=195) | [196](C28.pdf#page=196) | [`C28.sMeshNoise`](../../../MathBooks/Research/C28.lean#L2614) |
| 10.8 | When the learned reference also moves | [197](C28.pdf#page=197) | [198](C28.pdf#page=198) | [`C28.sPriorMotion`](../../../MathBooks/Research/C28.lean#L2641) |
| 10.9 | Exercise on the worst excitation | [199](C28.pdf#page=199) | [200](C28.pdf#page=200) | [`C28.sSharp`](../../../MathBooks/Research/C28.lean#L2667) |
| 11.1 | The fiber of a sensor | [202](C28.pdf#page=202) | [203](C28.pdf#page=203) | [`C28.tFiber`](../../../MathBooks/Research/C28.lean#L2705) |
| 11.2 | The cost of two indistinguishable fields | [204](C28.pdf#page=204) | [205](C28.pdf#page=205) | [`C28.tPair`](../../../MathBooks/Research/C28.lean#L2723) |
| 11.3 | A necessary accuracy test | [206](C28.pdf#page=206) | [207](C28.pdf#page=207) | [`C28.tTolerance`](../../../MathBooks/Research/C28.lean#L2745) |
| 11.4 | The midpoint rule on a fiber | [208](C28.pdf#page=208) | [209](C28.pdf#page=209) | [`C28.tMiddle`](../../../MathBooks/Research/C28.lean#L2765) |
| 11.5 | Recovering a quantity exactly | [210](C28.pdf#page=210) | [211](C28.pdf#page=211) | [`C28.tRecover`](../../../MathBooks/Research/C28.lean#L2785) |
| 11.6 | An invisible polynomial | [212](C28.pdf#page=212) | [213](C28.pdf#page=213) | [`C28.tBlind`](../../../MathBooks/Research/C28.lean#L2811) |
| 11.7 | Why a finite tolerance can fail | [214](C28.pdf#page=214) | [215](C28.pdf#page=215) | [`C28.tUnbounded`](../../../MathBooks/Research/C28.lean#L2831) |
| 11.8 | A sensor with finite precision | [216](C28.pdf#page=216) | [217](C28.pdf#page=217) | [`C28.tNear`](../../../MathBooks/Research/C28.lean#L2861) |
| 11.9 | The best constant response | [218](C28.pdf#page=218) | [219](C28.pdf#page=219) | [`C28.tPairRegret`](../../../MathBooks/Research/C28.lean#L2882) |
| 12.1 | The response table | [221](C28.pdf#page=221) | [222](C28.pdf#page=222) | [`C28.tContract`](../../../MathBooks/Research/C28.lean#L2917) |
| 12.2 | One channel and four observations | [223](C28.pdf#page=223) | [224](C28.pdf#page=224) | [`C28.tOneChannel`](../../../MathBooks/Research/C28.lean#L2941) |
| 12.3 | A quantitative separation | [225](C28.pdf#page=225) | [226](C28.pdf#page=226) | [`C28.tPositiveArea`](../../../MathBooks/Research/C28.lean#L2958) |
| 12.4 | A lower bound independent of training | [227](C28.pdf#page=227) | [228](C28.pdf#page=228) | [`C28.tRankBarrier`](../../../MathBooks/Research/C28.lean#L2982) |
| 12.5 | A table on the boundary | [229](C28.pdf#page=229) | [230](C28.pdf#page=230) | [`C28.tBoundaryTable`](../../../MathBooks/Research/C28.lean#L3005) |
| 12.6 | The response of a weighted detector | [231](C28.pdf#page=231) | [232](C28.pdf#page=232) | [`C28.tDetector`](../../../MathBooks/Research/C28.lean#L3026) |
| 12.7 | Hidden basis changes | [233](C28.pdf#page=233) | [234](C28.pdf#page=234) | [`C28.tGauge`](../../../MathBooks/Research/C28.lean#L3045) |
| 12.8 | Exact representation by storing probes | [235](C28.pdf#page=235) | [236](C28.pdf#page=236) | [`C28.tStore`](../../../MathBooks/Research/C28.lean#L3068) |
| 12.9 | A detector no branch can help | [237](C28.pdf#page=237) | [238](C28.pdf#page=238) | [`C28.tSilent`](../../../MathBooks/Research/C28.lean#L3088) |
| 13.1 | Mass of a constant | [240](C28.pdf#page=240) | [241](C28.pdf#page=241) | [`C28.tMass`](../../../MathBooks/Research/C28.lean#L3121) |
| 13.2 | Calibrating the row | [242](C28.pdf#page=242) | [243](C28.pdf#page=243) | [`C28.tCalibrate`](../../../MathBooks/Research/C28.lean#L3139) |
| 13.3 | Coordinate reproduction | [244](C28.pdf#page=244) | [245](C28.pdf#page=245) | [`C28.tAffine`](../../../MathBooks/Research/C28.lean#L3160) |
| 13.4 | An order-preserving layer | [246](C28.pdf#page=246) | [247](C28.pdf#page=247) | [`C28.tOrder`](../../../MathBooks/Research/C28.lean#L3186) |
| 13.5 | Preserving an interval | [248](C28.pdf#page=248) | [249](C28.pdf#page=249) | [`C28.tRange`](../../../MathBooks/Research/C28.lean#L3206) |
| 13.6 | Signed weights and perturbation gain | [250](C28.pdf#page=250) | [251](C28.pdf#page=251) | [`C28.tGain`](../../../MathBooks/Research/C28.lean#L3232) |
| 13.7 | Refining a quadrature cell | [252](C28.pdf#page=252) | [253](C28.pdf#page=253) | [`C28.tSplit`](../../../MathBooks/Research/C28.lean#L3256) |
| 13.8 | A bound for a learned kernel | [254](C28.pdf#page=254) | [255](C28.pdf#page=255) | [`C28.tKernelError`](../../../MathBooks/Research/C28.lean#L3280) |
| 13.9 | A calibrated extrapolator | [256](C28.pdf#page=256) | [257](C28.pdf#page=257) | [`C28.tOvershoot`](../../../MathBooks/Research/C28.lean#L3302) |
| 14.1 | Expanding a grid error | [259](C28.pdf#page=259) | [260](C28.pdf#page=260) | [`C28.tEnergySub`](../../../MathBooks/Research/C28.lean#L3339) |
| 14.2 | Orthogonal error components | [261](C28.pdf#page=261) | [262](C28.pdf#page=262) | [`C28.tPythagoras`](../../../MathBooks/Research/C28.lean#L3362) |
| 14.3 | A certificate of optimal reconstruction | [263](C28.pdf#page=263) | [264](C28.pdf#page=264) | [`C28.tBest`](../../../MathBooks/Research/C28.lean#L3379) |
| 14.4 | What orthonormal columns buy | [265](C28.pdf#page=265) | [266](C28.pdf#page=266) | [`C28.tAnalyze`](../../../MathBooks/Research/C28.lean#L3406) |
| 14.5 | Projecting twice | [267](C28.pdf#page=267) | [268](C28.pdf#page=268) | [`C28.tProject`](../../../MathBooks/Research/C28.lean#L3424) |
| 14.6 | Moving a basis across a pairing | [269](C28.pdf#page=269) | [270](C28.pdf#page=270) | [`C28.tMove`](../../../MathBooks/Research/C28.lean#L3445) |
| 14.7 | The normal equation suffices | [271](C28.pdf#page=271) | [272](C28.pdf#page=272) | [`C28.tNormal`](../../../MathBooks/Research/C28.lean#L3470) |
| 14.8 | A coefficient error with the correct units | [273](C28.pdf#page=273) | [274](C28.pdf#page=274) | [`C28.tIsometry`](../../../MathBooks/Research/C28.lean#L3489) |
| 14.9 | A complete loss decomposition | [275](C28.pdf#page=275) | [276](C28.pdf#page=276) | [`C28.tSplitLoss`](../../../MathBooks/Research/C28.lean#L3509) |
| 15.1 | A finite multiplier | [278](C28.pdf#page=278) | [279](C28.pdf#page=279) | [`C28.tStack`](../../../MathBooks/Research/C28.lean#L3544) |
| 15.2 | The energy budget | [280](C28.pdf#page=280) | [281](C28.pdf#page=281) | [`C28.tFilterBound`](../../../MathBooks/Research/C28.lean#L3562) |
| 15.3 | Testing an individual mode | [282](C28.pdf#page=282) | [283](C28.pdf#page=283) | [`C28.tModeEnergy`](../../../MathBooks/Research/C28.lean#L3588) |
| 15.4 | A necessary and sufficient gain condition | [284](C28.pdf#page=284) | [285](C28.pdf#page=285) | [`C28.tGainIff`](../../../MathBooks/Research/C28.lean#L3606) |
| 15.5 | Measuring the discarded tail | [286](C28.pdf#page=286) | [287](C28.pdf#page=287) | [`C28.tTail`](../../../MathBooks/Research/C28.lean#L3637) |
| 15.6 | Paying for a rough tail | [288](C28.pdf#page=288) | [289](C28.pdf#page=289) | [`C28.tRough`](../../../MathBooks/Research/C28.lean#L3659) |
| 15.7 | When filtering commutes with truncation | [290](C28.pdf#page=290) | [291](C28.pdf#page=291) | [`C28.tCommute`](../../../MathBooks/Research/C28.lean#L3687) |
| 15.8 | Nonlinearity returns unresolved energy | [292](C28.pdf#page=292) | [293](C28.pdf#page=293) | [`C28.tReturn`](../../../MathBooks/Research/C28.lean#L3711) |
| 15.9 | The unresolved-mode obstruction | [294](C28.pdf#page=294) | [295](C28.pdf#page=295) | [`C28.tMissing`](../../../MathBooks/Research/C28.lean#L3728) |
| 16.1 | A learned kick | [297](C28.pdf#page=297) | [298](C28.pdf#page=298) | [`C28.tKickArea`](../../../MathBooks/Research/C28.lean#L3769) |
| 16.2 | A learned drift | [299](C28.pdf#page=299) | [300](C28.pdf#page=300) | [`C28.tDriftArea`](../../../MathBooks/Research/C28.lean#L3792) |
| 16.3 | Composition with two learned coefficients | [301](C28.pdf#page=301) | [302](C28.pdf#page=302) | [`C28.tStepArea`](../../../MathBooks/Research/C28.lean#L3815) |
| 16.4 | A schedule of steps | [303](C28.pdf#page=303) | [304](C28.pdf#page=304) | [`C28.tFlowArea`](../../../MathBooks/Research/C28.lean#L3840) |
| 16.5 | Inverting the step | [305](C28.pdf#page=305) | [306](C28.pdf#page=306) | [`C28.tReverse`](../../../MathBooks/Research/C28.lean#L3861) |
| 16.6 | What simultaneous updates do | [307](C28.pdf#page=307) | [308](C28.pdf#page=308) | [`C28.tEulerArea`](../../../MathBooks/Research/C28.lean#L3887) |
| 16.7 | The modified oscillator energy | [309](C28.pdf#page=309) | [310](C28.pdf#page=310) | [`C28.tInvariant`](../../../MathBooks/Research/C28.lean#L3910) |
| 16.8 | Comparing with the physical norm | [311](C28.pdf#page=311) | [312](C28.pdf#page=312) | [`C28.tControl`](../../../MathBooks/Research/C28.lean#L3928) |
| 16.9 | Long trajectories with a fixed step | [313](C28.pdf#page=313) | [314](C28.pdf#page=314) | [`C28.tOrbit`](../../../MathBooks/Research/C28.lean#L3951) |
| 17.1 | Two routes through the same step | [316](C28.pdf#page=316) | [317](C28.pdf#page=317) | [`C28.tLocal`](../../../MathBooks/Research/C28.lean#L3993) |
| 17.2 | When validation uses the true state | [318](C28.pdf#page=318) | [319](C28.pdf#page=319) | [`C28.tTeacher`](../../../MathBooks/Research/C28.lean#L4012) |
| 17.3 | The unrolled budget | [320](C28.pdf#page=320) | [321](C28.pdf#page=321) | [`C28.tDominate`](../../../MathBooks/Research/C28.lean#L4037) |
| 17.4 | The exact geometric accumulation | [322](C28.pdf#page=322) | [323](C28.pdf#page=323) | [`C28.tSeries`](../../../MathBooks/Research/C28.lean#L4062) |
| 17.5 | A forecast with neutral gain | [324](C28.pdf#page=324) | [325](C28.pdf#page=325) | [`C28.tNeutral`](../../../MathBooks/Research/C28.lean#L4085) |
| 17.6 | A forward invariant tolerance | [326](C28.pdf#page=326) | [327](C28.pdf#page=327) | [`C28.tTube`](../../../MathBooks/Research/C28.lean#L4102) |
| 17.7 | Centering at equilibrium | [328](C28.pdf#page=328) | [329](C28.pdf#page=329) | [`C28.tCenter`](../../../MathBooks/Research/C28.lean#L4125) |
| 17.8 | Feeding learned trajectories into the certificate | [330](C28.pdf#page=330) | [331](C28.pdf#page=331) | [`C28.tForecast`](../../../MathBooks/Research/C28.lean#L4148) |
| 17.9 | A constant defect can attain the budget | [332](C28.pdf#page=332) | [333](C28.pdf#page=333) | [`C28.tAttain`](../../../MathBooks/Research/C28.lean#L4174) |
| 18.1 | Defining an autonomous trajectory | [335](C28.pdf#page=335) | [336](C28.pdf#page=336) | [`C28.tCompose`](../../../MathBooks/Research/C28.lean#L4214) |
| 18.2 | Are long skips free parameters? | [337](C28.pdf#page=337) | [338](C28.pdf#page=338) | [`C28.tRigid`](../../../MathBooks/Research/C28.lean#L4234) |
| 18.3 | From adjacent checks to all splits | [339](C28.pdf#page=339) | [340](C28.pdf#page=340) | [`C28.tAllSplits`](../../../MathBooks/Research/C28.lean#L4255) |
| 18.4 | A physical fixed point | [341](C28.pdf#page=341) | [342](C28.pdf#page=342) | [`C28.tRest`](../../../MathBooks/Research/C28.lean#L4275) |
| 18.5 | The cost of composing two approximations | [343](C28.pdf#page=343) | [344](C28.pdf#page=344) | [`C28.tStage`](../../../MathBooks/Research/C28.lean#L4296) |
| 18.6 | The direct prediction as a third path | [345](C28.pdf#page=345) | [346](C28.pdf#page=346) | [`C28.tSkip`](../../../MathBooks/Research/C28.lean#L4318) |
| 18.7 | Perfect consistency with the wrong velocity | [347](C28.pdf#page=347) | [348](C28.pdf#page=348) | [`C28.tTravelLaw`](../../../MathBooks/Research/C28.lean#L4342) |
| 18.8 | The size of the ambiguity | [349](C28.pdf#page=349) | [350](C28.pdf#page=350) | [`C28.tTravelGap`](../../../MathBooks/Research/C28.lean#L4363) |
| 18.9 | How one measurement breaks the symmetry | [351](C28.pdf#page=351) | [352](C28.pdf#page=352) | [`C28.tIdentify`](../../../MathBooks/Research/C28.lean#L4382) |
| 19.1 | A fidelity ladder | [354](C28.pdf#page=354) | [355](C28.pdf#page=355) | [`C28.uLadder`](../../../MathBooks/Research/C28.lean#L4416) |
| 19.2 | A signed error decomposition | [356](C28.pdf#page=356) | [357](C28.pdf#page=357) | [`C28.uSplit`](../../../MathBooks/Research/C28.lean#L4446) |
| 19.3 | A worst-case budget by level | [358](C28.pdf#page=358) | [359](C28.pdf#page=359) | [`C28.uBudget`](../../../MathBooks/Research/C28.lean#L4470) |
| 19.4 | Defects from unpaired paths | [360](C28.pdf#page=360) | [361](C28.pdf#page=361) | [`C28.uMismatch`](../../../MathBooks/Research/C28.lean#L4501) |
| 19.5 | When a difference is easier to predict | [362](C28.pdf#page=362) | [363](C28.pdf#page=363) | [`C28.uUseful`](../../../MathBooks/Research/C28.lean#L4527) |
| 19.6 | Rescaling a coarse prediction | [364](C28.pdf#page=364) | [365](C28.pdf#page=365) | [`C28.uFitScale`](../../../MathBooks/Research/C28.lean#L4555) |
| 19.7 | Trading precision against sampling work | [366](C28.pdf#page=366) | [367](C28.pdf#page=367) | [`C28.uWork`](../../../MathBooks/Research/C28.lean#L4582) |
| 19.8 | An allocation attaining the lower bound | [368](C28.pdf#page=368) | [369](C28.pdf#page=369) | [`C28.uBalanced`](../../../MathBooks/Research/C28.lean#L4611) |
| 19.9 | Exercise on coherent model bias | [370](C28.pdf#page=370) | [371](C28.pdf#page=371) | [`C28.uCommonBias`](../../../MathBooks/Research/C28.lean#L4652) |
| 20.1 | Sending a test vector backward | [373](C28.pdf#page=373) | [374](C28.pdf#page=374) | [`C28.uAdjoint`](../../../MathBooks/Research/C28.lean#L4696) |
| 20.2 | Residual as an image of the state error | [375](C28.pdf#page=375) | [376](C28.pdf#page=376) | [`C28.uActionGap`](../../../MathBooks/Research/C28.lean#L4724) |
| 20.3 | An exact observable without a full inverse | [377](C28.pdf#page=377) | [378](C28.pdf#page=378) | [`C28.uExactGoal`](../../../MathBooks/Research/C28.lean#L4751) |
| 20.4 | A computable correction with learned weights | [379](C28.pdf#page=379) | [380](C28.pdf#page=380) | [`C28.uRemainder`](../../../MathBooks/Research/C28.lean#L4787) |
| 20.5 | A product estimate for two approximations | [381](C28.pdf#page=381) | [382](C28.pdf#page=382) | [`C28.uProduct`](../../../MathBooks/Research/C28.lean#L4819) |
| 20.6 | An observable certificate from two residuals | [383](C28.pdf#page=383) | [384](C28.pdf#page=384) | [`C28.uTwoResiduals`](../../../MathBooks/Research/C28.lean#L4845) |
| 20.7 | A diagonal stability certificate | [385](C28.pdf#page=385) | [386](C28.pdf#page=386) | [`C28.uDiagonal`](../../../MathBooks/Research/C28.lean#L4876) |
| 20.8 | Noise added to the source | [387](C28.pdf#page=387) | [388](C28.pdf#page=388) | [`C28.uSourceMotion`](../../../MathBooks/Research/C28.lean#L4910) |
| 20.9 | Exercise on an invisible state component | [389](C28.pdf#page=389) | [390](C28.pdf#page=390) | [`C28.uLastGoal`](../../../MathBooks/Research/C28.lean#L4941) |
