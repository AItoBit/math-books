# F16 · Proof correspondence

Each label links to the statement and its hypotheses. The page number gives its location in the PDF. The declaration links open the exact source used in all three editions. The index covers numbered arguments. It does not certify that every informal observation has been formalized.

A **linked** entry identifies a checked declaration for the stated argument. A **partial** entry identifies an additional proof obligation. This is an editorial inventory, not a kernel check of the meaning of English prose. The definitions push, product and liftRel carry proofs in their bodies.

Indexed 115 numbered items, including 46 exercises. At least 32 items need further formalization. The edition remains a draft.

| Statement | PDF | Lean 4 | Review |
| --- | ---: | --- | --- |
| [Proposition 1.1](proofs/F16.lean#L63) | [p. 7](print/F16.pdf#page=7) | [hasPoint](proofs/F16.lean#L68), [noEmpty](proofs/F16.lean#L75) | Linked |
| [Proposition 1.2](proofs/F16.lean#L83) | [p. 7](print/F16.pdf#page=7) | [replaceOn](proofs/F16.lean#L90), [constant](proofs/F16.lean#L98) | Linked |
| [Proposition 1.3](proofs/F16.lean#L108) | [p. 8](print/F16.pdf#page=8) | [both](proofs/F16.lean#L115), [either](proofs/F16.lean#L120) | Linked |
| [Exercise 1.1](proofs/F16.lean#L135) | [p. 9](print/F16.pdf#page=9) | [principalAt](proofs/F16.lean#L151) | Linked |
| [Exercise 1.2](proofs/F16.lean#L161) | [p. 10](print/F16.pdf#page=10) | [twoPoints](proofs/F16.lean#L168), [twoPrincipal](proofs/F16.lean#L177), [noSingletonTail](proofs/F16.lean#L184) | Linked |
| [Theorem 2.1](proofs/F16.lean#L208) | [p. 11](print/F16.pdf#page=11) | [oneColor](proofs/F16.lean#L215), [uniqueColor](proofs/F16.lean#L224) | Linked |
| [Theorem 2.2](proofs/F16.lean#L235) | [p. 12](print/F16.pdf#page=12) | [closedOfColors](proofs/F16.lean#L242) | Linked |
| [Proposition 2.3](proofs/F16.lean#L292) | [p. 15](print/F16.pdf#page=15) | [avoidsRange](proofs/F16.lean#L299), [uniform](proofs/F16.lean#L304) | Partial. Translate the comparison by non-injection into a cardinal equality. |
| [Exercise 2.1](proofs/F16.lean#L315) | [p. 16](print/F16.pdf#page=16) | [strictBound](proofs/F16.lean#L322) | Linked |
| [Exercise 2.2](proofs/F16.lean#L328) | [p. 16](print/F16.pdf#page=16) | [relabel](proofs/F16.lean#L335) | Linked |
| [Theorem 3.1](proofs/F16.lean#L354) | [p. 17](print/F16.pdf#page=17) | [missesUnion](proofs/F16.lean#L361), [noSmallCover](proofs/F16.lean#L367), [regularity](proofs/F16.lean#L374) | Partial. Instantiate the covering argument with cardinal initial segments and cofinality. |
| [Proposition 3.2](proofs/F16.lean#L391) | [p. 19](print/F16.pdf#page=19) | [columnPattern](proofs/F16.lean#L398) | Linked |
| [Theorem 3.3](proofs/F16.lean#L409) | [p. 19](print/F16.pdf#page=19) | [noEncoding](proofs/F16.lean#L416), [strongLimit](proofs/F16.lean#L429) | Partial. Connect the predicate encoding to the ordinal power-set cardinal. |
| [Exercise 3.1](proofs/F16.lean#L436) | [p. 20](print/F16.pdf#page=20) | [diagonalCoding](proofs/F16.lean#L443), [noMatchingRow](proofs/F16.lean#L448) | Linked |
| [Exercise 3.2](proofs/F16.lean#L453) | [p. 21](print/F16.pdf#page=21) | [largeMember](proofs/F16.lean#L460) | Linked |
| [Theorem 4.1](proofs/F16.lean#L495) | [p. 22](print/F16.pdf#page=22) | [pressOfDiagonal](proofs/F16.lean#L502) | Linked |
| [Theorem 4.2](proofs/F16.lean#L513) | [p. 23](print/F16.pdf#page=23) | [diagonalOfPress](proofs/F16.lean#L520) | Linked |
| [Theorem 4.3](proofs/F16.lean#L550) | [p. 24](print/F16.pdf#page=24) | [agreesWithVote](proofs/F16.lean#L559), [homogeneousPairs](proofs/F16.lean#L566) | Linked |
| [Exercise 4.1](proofs/F16.lean#L580) | [p. 25](print/F16.pdf#page=25) | [earlierOnly](proofs/F16.lean#L587) | Linked |
| [Exercise 4.2](proofs/F16.lean#L596) | [p. 26](print/F16.pdf#page=26) | [manyColors](proofs/F16.lean#L603) | Linked |
| [Proposition 5.1](proofs/F16.lean#L655) | [p. 28](print/F16.pdf#page=28) | [liftRel](proofs/F16.lean#L660), [relationTest](proofs/F16.lean#L670) | Linked |
| [Proposition 5.2](proofs/F16.lean#L679) | [p. 29](print/F16.pdf#page=29) | [diagInjective](proofs/F16.lean#L686), [diagRelation](proofs/F16.lean#L690) | Linked |
| [Proposition 5.3](proofs/F16.lean#L695) | [p. 29](print/F16.pdf#page=29) | [representative](proofs/F16.lean#L702), [noNewPoints](proofs/F16.lean#L705) | Linked |
| [Exercise 5.1](proofs/F16.lean#L714) | [p. 30](print/F16.pdf#page=30) | [atPointEvaluation](proofs/F16.lean#L721), [principalRepresentative](proofs/F16.lean#L725) | Linked |
| [Exercise 5.2](proofs/F16.lean#L732) | [p. 30](print/F16.pdf#page=30) | [identityIsNew](proofs/F16.lean#L739), [aboveConstants](proofs/F16.lean#L744) | Linked |
| [Theorem 6.1](proofs/F16.lean#L758) | [p. 31](print/F16.pdf#page=31) | [firstNew](proofs/F16.lean#L765) | Linked |
| [Corollary 6.2](proofs/F16.lean#L785) | [p. 32](print/F16.pdf#page=32) | [segmentAtIdentity](proofs/F16.lean#L799) | Partial. Identify the copied order with the ordinal after collapse. |
| [Exercise 6.1](proofs/F16.lean#L808) | [p. 33](print/F16.pdf#page=33) | [missedPredecessor](proofs/F16.lean#L815) | Linked |
| [Exercise 6.2](proofs/F16.lean#L823) | [p. 34](print/F16.pdf#page=34) | [principalDiagonal](proofs/F16.lean#L830), [principalTail](proofs/F16.lean#L839) | Linked |
| [Theorem 7.1](proofs/F16.lean#L853) | [p. 35](print/F16.pdf#page=35) | [descentTransfer](proofs/F16.lean#L863) | Linked |
| [Lemma 7.2](proofs/F16.lean#L880) | [p. 36](print/F16.pdf#page=36) | [escapeFinite](proofs/F16.lean#L887), [escapes](proofs/F16.lean#L902) | Linked |
| [Theorem 7.3](proofs/F16.lean#L916) | [p. 37](print/F16.pdf#page=37) | [naturalsDescendFinitely](proofs/F16.lean#L925), [countableCriterion](proofs/F16.lean#L936) | Linked |
| [Exercise 7.1](proofs/F16.lean#L955) | [p. 39](print/F16.pdf#page=39) | [noExtraNaturals](proofs/F16.lean#L962) | Linked |
| [Lemma 8.1](proofs/F16.lean#L1041) | [p. 42](print/F16.pdf#page=42) | [chooseRow](proofs/F16.lean#L1048) | Linked |
| [Theorem 8.2](proofs/F16.lean#L1065) | [p. 43](print/F16.pdf#page=43) | [los](proofs/F16.lean#L1074) | Linked |
| [Corollary 8.3](proofs/F16.lean#L1097) | [p. 44](print/F16.pdf#page=44) | [elementary](proofs/F16.lean#L1104) | Linked |
| [Exercise 8.1](proofs/F16.lean#L1112) | [p. 45](print/F16.pdf#page=45) | [successorMeaning](proofs/F16.lean#L1121), [reflectSuccessor](proofs/F16.lean#L1125) | Linked |
| [Lemma 9.1](proofs/F16.lean#L1176) | [p. 47](print/F16.pdf#page=47) | [searchMeaning](proofs/F16.lean#L1181), [extendImage](proofs/F16.lean#L1186) | Linked |
| [Theorem 9.2](proofs/F16.lean#L1192) | [p. 48](print/F16.pdf#page=48) | [absolute](proofs/F16.lean#L1201) | Linked |
| [Proposition 9.3](proofs/F16.lean#L1227) | [p. 49](print/F16.pdf#page=49) | [upward](proofs/F16.lean#L1232) | Linked |
| [Exercise 9.1](proofs/F16.lean#L1244) | [p. 50](print/F16.pdf#page=50) | [pairInitial](proofs/F16.lean#L1255), [failsDownward](proofs/F16.lean#L1266) | Linked |
| [Exercise 9.2](proofs/F16.lean#L1273) | [p. 51](print/F16.pdf#page=51) | [subsetAbsolute](proofs/F16.lean#L1280) | Linked |
| [Theorem 10.1](proofs/F16.lean#L1304) | [p. 52](print/F16.pdf#page=52) | [buildCollapse](proofs/F16.lean#L1323), [collapseInjective](proofs/F16.lean#L1338), [collapseInitial](proofs/F16.lean#L1361), [collapseUnique](proofs/F16.lean#L1387) | Partial. The recursion assumes an operation forming each predecessor image. Derive it and construct the transitive set in a set-theory model. |
| [Proposition 10.2](proofs/F16.lean#L1380) | [p. 55](print/F16.pdf#page=55) | [collapseUnique](proofs/F16.lean#L1387) | Linked |
| [Exercise 10.1](proofs/F16.lean#L1405) | [p. 55](print/F16.pdf#page=55) | [rigid](proofs/F16.lean#L1412) | Linked |
| [Exercise 10.2](proofs/F16.lean#L1424) | [p. 56](print/F16.pdf#page=56) | [twoRoots](proofs/F16.lean#L1431) | Linked |
| [Proposition 11.1](proofs/F16.lean#L1477) | [p. 58](print/F16.pdf#page=58) | [complement](proofs/F16.lean#L1484), [intersectSameTuple](proofs/F16.lean#L1489) | Linked |
| [Theorem 11.2](proofs/F16.lean#L1500) | [p. 59](print/F16.pdf#page=59) | [invariance](proofs/F16.lean#L1507), [transport](proofs/F16.lean#L1528) | Linked |
| [Exercise 11.1](proofs/F16.lean#L1543) | [p. 60](print/F16.pdf#page=60) | [swapInvariant](proofs/F16.lean#L1552), [noNamedPoint](proofs/F16.lean#L1564) | Linked |
| [Exercise 11.2](proofs/F16.lean#L1573) | [p. 61](print/F16.pdf#page=61) | [missingSubset](proofs/F16.lean#L1582), [listedDefinable](proofs/F16.lean#L1647) | Partial. Connect finite enumeration with parameters and prove the countability bound on syntax. |
| [Lemma 12.1](proofs/F16.lean#L1602) | [p. 62](print/F16.pdf#page=62) | [disjunction](proofs/F16.lean#L1614), [listedMeaning](proofs/F16.lean#L1630), [listedDefinable](proofs/F16.lean#L1647) | Linked |
| [Proposition 12.2](proofs/F16.lean#L1662) | [p. 64](print/F16.pdf#page=64) | [successorTransitive](proofs/F16.lean#L1674), [limitTransitive](proofs/F16.lean#L1680) | Partial. Construct the actual hierarchy. Include the rank bounds, finite agreement and separation after the first limit. |
| [Theorem 12.3](proofs/F16.lean#L1691) | [p. 66](print/F16.pdf#page=66) | [matchingStages](proofs/F16.lean#L1702), [noOmissions](proofs/F16.lean#L1721) | Partial. Formalize syntax absoluteness and derive agreement of the successor operation in inner models. |
| [Exercise 12.1](proofs/F16.lean#L1712) | [p. 67](print/F16.pdf#page=67) | [noOmissions](proofs/F16.lean#L1721) | Partial. Supply the hierarchy and internal level inclusion in the intended model. |
| [Lemma 13.1](proofs/F16.lean#L1753) | [p. 69](print/F16.pdf#page=69) | [repair](proofs/F16.lean#L1764) | Partial. The repair calculation is checked. Build the set of codes for all predecessors. |
| [Proposition 13.2](proofs/F16.lean#L1783) | [p. 70](print/F16.pdf#page=70) | [descentTransfer](proofs/F16.lean#L863), [los](proofs/F16.lean#L1074), [collapseUnique](proofs/F16.lean#L1387), [neverDecreases](proofs/F16.lean#L1796), [allOrdinals](proofs/F16.lean#L1802) | Partial. Assemble the global collapse from the set-sized pieces and handle each axiom scheme. |
| [Theorem 13.3](proofs/F16.lean#L1845) | [p. 72](print/F16.pdf#page=72) | [oldPredecessor](proofs/F16.lean#L1837), [firstMovement](proofs/F16.lean#L1854) | Partial. The movement proof uses an initial collapse, ordinal comparison and closure. Construct their set-theoretic instances. |
| [Exercise 13.1](proofs/F16.lean#L1896) | [p. 74](print/F16.pdf#page=74) | [firstGap](proofs/F16.lean#L1903) | Linked |
| [Lemma 14.1](proofs/F16.lean#L1923) | [p. 75](print/F16.pdf#page=75) | [fixed](proofs/F16.lean#L1934), [fixedFormula](proofs/F16.lean#L1939) | Linked |
| [Theorem 14.2](proofs/F16.lean#L1976) | [p. 77](print/F16.pdf#page=77) | [disagreement](proofs/F16.lean#L1968), [omitted](proofs/F16.lean#L1985), [incompatible](proofs/F16.lean#L2051) | Partial. The contradiction is conditional. Encode measurability, the least witness, the class embedding and L. |
| [Exercise 14.1](proofs/F16.lean#L2000) | [p. 78](print/F16.pdf#page=78) | [swapInvariant](proofs/F16.lean#L1552), [movingName](proofs/F16.lean#L2009) | Linked |
| [Exercise 14.2](proofs/F16.lean#L2018) | [p. 79](print/F16.pdf#page=79) | [allSubsets](proofs/F16.lean#L2027) | Partial. Complement closure gives the subsets. Derive the internal witness and contradiction. |
| [Exercise 14.3](proofs/F16.lean#L2044) | [p. 80](print/F16.pdf#page=80) | [incompatible](proofs/F16.lean#L2051) | Partial. The proof takes level inclusion and agreement upon exhaustion as inputs. |
| [Proposition 15.1](proofs/F16.lean#L2072) | [p. 81](print/F16.pdf#page=81) | [push](proofs/F16.lean#L2083), [pushClosed](proofs/F16.lean#L2090), [pushFree](proofs/F16.lean#L2094) | Linked |
| [Lemma 15.2](proofs/F16.lean#L2109) | [p. 82](print/F16.pdf#page=82) | [minimalPoint](proofs/F16.lean#L2116) | Linked |
| [Theorem 15.3](proofs/F16.lean#L2135) | [p. 83](print/F16.pdf#page=83) | [normalize](proofs/F16.lean#L2144) | Linked |
| [Corollary 15.4](proofs/F16.lean#L2166) | [p. 84](print/F16.pdf#page=84) | [countableOfData](proofs/F16.lean#L2173), [normalWitness](proofs/F16.lean#L2183) | Partial. Interpret the type-level normal witness on the cardinal with its ordinal order. |
| [Exercise 15.1](proofs/F16.lean#L2195) | [p. 85](print/F16.pdf#page=85) | [samePush](proofs/F16.lean#L2202), [constantWins](proofs/F16.lean#L2206) | Linked |
| [Exercise 15.2](proofs/F16.lean#L2210) | [p. 86](print/F16.pdf#page=86) | [identityMinimal](proofs/F16.lean#L2217) | Partial. Formalize the nonuniqueness example for the empty relation. |
| [Proposition 16.1](proofs/F16.lean#L2235) | [p. 87](print/F16.pdf#page=87) | [factorRow](proofs/F16.lean#L2247), [factorInjective](proofs/F16.lean#L2250), [factorDiagonal](proofs/F16.lean#L2258), [factorSeed](proofs/F16.lean#L2261) | Linked |
| [Theorem 16.2](proofs/F16.lean#L2267) | [p. 88](print/F16.pdf#page=88) | [factorElementary](proofs/F16.lean#L2274) | Linked |
| [Theorem 16.3](proofs/F16.lean#L2289) | [p. 89](print/F16.pdf#page=89) | [reachesIdentity](proofs/F16.lean#L2303), [undoIffThin](proofs/F16.lean#L2313), [ontoFactor](proofs/F16.lean#L2328) | Linked |
| [Exercise 16.1](proofs/F16.lean#L2340) | [p. 90](print/F16.pdf#page=90) | [constantMiss](proofs/F16.lean#L2347), [constantRange](proofs/F16.lean#L2353) | Linked |
| [Exercise 16.2](proofs/F16.lean#L2363) | [p. 91](print/F16.pdf#page=91) | [constantOrThin](proofs/F16.lean#L2372), [normalFactorOnto](proofs/F16.lean#L2395), [thinExcludesConstant](proofs/F16.lean#L2403) | Linked |
| [Exercise 16.3](proofs/F16.lean#L2412) | [p. 92](print/F16.pdf#page=92) | [twoChanges](proofs/F16.lean#L2419) | Linked |
| [Proposition 17.1](proofs/F16.lean#L2437) | [p. 93](print/F16.pdf#page=93) | [product](proofs/F16.lean#L2444), [firstVote](proofs/F16.lean#L2454), [secondVote](proofs/F16.lean#L2459) | Linked |
| [Theorem 17.2](proofs/F16.lean#L2466) | [p. 94](print/F16.pdf#page=94) | [productClosed](proofs/F16.lean#L2473) | Linked |
| [Proposition 17.3](proofs/F16.lean#L2495) | [p. 95](print/F16.pdf#page=95) | [triangle](proofs/F16.lean#L2500) | Linked |
| [Theorem 17.4](proofs/F16.lean#L2514) | [p. 96](print/F16.pdf#page=96) | [commute](proofs/F16.lean#L2521) | Linked |
| [Exercise 17.1](proofs/F16.lean#L2534) | [p. 97](print/F16.pdf#page=97) | [graphSmall](proofs/F16.lean#L2541), [lostCoordinate](proofs/F16.lean#L2547) | Linked |
| [Exercise 17.2](proofs/F16.lean#L2556) | [p. 98](print/F16.pdf#page=98) | [regainCoordinate](proofs/F16.lean#L2563), [projectionCriterion](proofs/F16.lean#L2572) | Linked |
| [Lemma 18.1](proofs/F16.lean#L2593) | [p. 99](print/F16.pdf#page=99) | [rowTest](proofs/F16.lean#L2603) | Linked |
| [Proposition 18.2](proofs/F16.lean#L2612) | [p. 100](print/F16.pdf#page=100) | [byRowsPack](proofs/F16.lean#L2624), [rowsInjective](proofs/F16.lean#L2627), [rowsOnto](proofs/F16.lean#L2634) | Linked |
| [Theorem 18.3](proofs/F16.lean#L2645) | [p. 101](print/F16.pdf#page=101) | [rowsRelation](proofs/F16.lean#L2652), [rowsDiagonal](proofs/F16.lean#L2660) | Linked |
| [Exercise 18.1](proofs/F16.lean#L2679) | [p. 102](print/F16.pdf#page=102) | [firstRows](proofs/F16.lean#L2686), [secondRows](proofs/F16.lean#L2690), [varyingRows](proofs/F16.lean#L2694) | Linked |
| [Exercise 18.2](proofs/F16.lean#L2702) | [p. 103](print/F16.pdf#page=103) | [turnInjective](proofs/F16.lean#L2718), [turnOnto](proofs/F16.lean#L2728), [turnRelation](proofs/F16.lean#L2733) | Partial. Add the Boolean-array counterexample when commutation fails. |
| [Lemma 19.1](proofs/F16.lean#L2757) | [p. 106](print/F16.pdf#page=106) | [largeStable](proofs/F16.lean#L2769) | Linked |
| [Proposition 19.2](proofs/F16.lean#L2776) | [p. 106](print/F16.pdf#page=106) | [largeAccum](proofs/F16.lean#L2799) | Linked |
| [Corollary 19.3](proofs/F16.lean#L2780) | [p. 106](print/F16.pdf#page=106) | [largeClub](proofs/F16.lean#L2807), [stationaryOfLarge](proofs/F16.lean#L2811) | Linked |
| [Exercise 19.1](proofs/F16.lean#L2819) | [p. 108](print/F16.pdf#page=108) | [stationaryDiagonal](proofs/F16.lean#L2831), [closedDiagonal](proofs/F16.lean#L2836) | Partial. Derive unboundedness from stationarity and the tail examples. |
| [Exercise 19.2](proofs/F16.lean#L2850) | [p. 109](print/F16.pdf#page=109) | [deletingLimit](proofs/F16.lean#L2859) | Partial. Add the singleton and the concrete first limit instance. |
| [Lemma 20.1](proofs/F16.lean#L2909) | [p. 111](print/F16.pdf#page=111) | [fixedLengthSmall](proofs/F16.lean#L2920) | Linked |
| [Theorem 20.2](proofs/F16.lean#L2948) | [p. 113](print/F16.pdf#page=113) | [noShortCofinal](proofs/F16.lean#L2955) | Linked |
| [Theorem 20.3](proofs/F16.lean#L2974) | [p. 113](print/F16.pdf#page=113) | [stationaryStages](proofs/F16.lean#L2985) | Partial. Construct the cardinal size function and prove the recognition hypothesis for strongly inaccessible ordinals. |
| [Exercise 20.1](proofs/F16.lean#L3002) | [p. 114](print/F16.pdf#page=114) | [ownLength](proofs/F16.lean#L3009) | Linked |
| [Exercise 20.2](proofs/F16.lean#L3014) | [p. 115](print/F16.pdf#page=115) | [reflectUnbounded](proofs/F16.lean#L3021) | Partial. Specialize to the set of inaccessibles and prove the contrast with stationarity. |
| [Theorem 21.1](proofs/F16.lean#L3035) | [p. 116](print/F16.pdf#page=116) | [votedUnbounded](proofs/F16.lean#L3065), [votedClosed](proofs/F16.lean#L3097), [reflectStationary](proofs/F16.lean#L3123) | Linked |
| [Lemma 21.2](proofs/F16.lean#L3058) | [p. 117](print/F16.pdf#page=117) | [votedUnbounded](proofs/F16.lean#L3065) | Linked |
| [Lemma 21.3](proofs/F16.lean#L3090) | [p. 118](print/F16.pdf#page=118) | [votedClosed](proofs/F16.lean#L3097) | Linked |
| [Exercise 21.1](proofs/F16.lean#L3151) | [p. 119](print/F16.pdf#page=119) | [commonReflection](proofs/F16.lean#L3158) | Partial. Instantiate the large target by the inaccessible cardinals. |
| [Exercise 21.2](proofs/F16.lean#L3169) | [p. 120](print/F16.pdf#page=120) | [diagonalReflection](proofs/F16.lean#L3176) | Partial. Prove failure of unrestricted simultaneous reflection for the tail sequence. |
| [Proposition 22.1](proofs/F16.lean#L3195) | [p. 121](print/F16.pdf#page=121) | [evaluateRow](proofs/F16.lean#L3207), [assemble](proofs/F16.lean#L3210) | Linked |
| [Theorem 22.2](proofs/F16.lean#L3218) | [p. 122](print/F16.pdf#page=122) | [determined](proofs/F16.lean#L3227), [closedOfDetermined](proofs/F16.lean#L3236) | Linked |
| [Theorem 22.3](proofs/F16.lean#L3258) | [p. 123](print/F16.pdf#page=123) | [assemble](proofs/F16.lean#L3210), [sequenceClosure](proofs/F16.lean#L3271) | Partial. The representative and internal restriction laws are inputs. Derive both in the class ultrapower. |
| [Exercise 22.1](proofs/F16.lean#L3287) | [p. 124](print/F16.pdf#page=124) | [hiddenEntry](proofs/F16.lean#L3294) | Linked |
| [Exercise 22.2](proofs/F16.lean#L3311) | [p. 125](print/F16.pdf#page=125) | [uniqueAssembly](proofs/F16.lean#L3318) | Partial. Establish the small-domain specialization after collapse. |
| [Proposition 23.1](proofs/F16.lean#L3389) | [p. 128](print/F16.pdf#page=128) | [fixedRegion](proofs/F16.lean#L3396) | Partial. Use rank recursion to establish the small-image hypothesis for the entire region. |
| [Theorem 23.2](proofs/F16.lean#L3417) | [p. 128](print/F16.pdf#page=128) | [subsetsInside](proofs/F16.lean#L3428) | Partial. Prove rank absoluteness and construct the internal stage before applying intersection closure. |
| [Exercise 23.1](proofs/F16.lean#L3442) | [p. 130](print/F16.pdf#page=130) | [gainsPoint](proofs/F16.lean#L3449) | Partial. Relate the abstract outside point to the collapsed identity and the large-set test. |
| [Exercise 23.2](proofs/F16.lean#L3456) | [p. 130](print/F16.pdf#page=130) | [sameBoundary](proofs/F16.lean#L3467) | Partial. Formalize transfer of a well-order and the agreement on cardinal bounds. |
| [Theorem 24.1](proofs/F16.lean#L3491) | [p. 132](print/F16.pdf#page=132) | [traceTest](proofs/F16.lean#L3508), [opposite](proofs/F16.lean#L3540), [noPastVote](proofs/F16.lean#L3581), [noRepresentative](proofs/F16.lean#L3597) | Partial. The diagonal contradiction and quotient obstruction are checked. Connect the actual class collapse to the subset coding. |
| [Lemma 24.2](proofs/F16.lean#L3499) | [p. 132](print/F16.pdf#page=132) | [traceTest](proofs/F16.lean#L3508) | Partial. Pass from the coordinate intersection test to the collapsed ordinal κ. |
| [Lemma 24.3](proofs/F16.lean#L3530) | [p. 134](print/F16.pdf#page=134) | [opposite](proofs/F16.lean#L3540), [oppositeUnique](proofs/F16.lean#L3559) | Linked |
| [Exercise 24.1](proofs/F16.lean#L3612) | [p. 137](print/F16.pdf#page=137) | [presentAllowed](proofs/F16.lean#L3622) | Linked |
| [Exercise 24.2](proofs/F16.lean#L3631) | [p. 138](print/F16.pdf#page=138) | [editedVote](proofs/F16.lean#L3638), [alwaysYes](proofs/F16.lean#L3647) | Linked |

## Further arguments to track

The unnumbered arguments also matter. The following list starts the review of those passages.

- Moving into the ordinals and downward closure · [neverDecreases](proofs/F16.lean#L1796), [allOrdinals](proofs/F16.lean#L1802)
- Old predecessors of a small target · [smallTarget](proofs/F16.lean#L1826), [oldPredecessor](proofs/F16.lean#L1837)
- Two successive completeness transfers · [twoSteps](proofs/F16.lean#L2671)
- Bounding a short list by its common upper tail · [boundByTails](proofs/F16.lean#L2898)
- Unions of small sets before a limit stage · [smallUnion](proofs/F16.lean#L3370)
- Recovering subsets by intersection · [recover](proofs/F16.lean#L3346)

Outstanding background includes the construction of ordinals, foundational recursion, the syntax-coding argument, the finite examples and the translation of the proper-class proofs into a precise formal setting.
