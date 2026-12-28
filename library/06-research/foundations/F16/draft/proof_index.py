"""Locate the numbered mathematical arguments. Record editorial gaps explicitly."""
from pathlib import Path
import re
import fitz

# Overrides for delayed proofs, definitions with proof fields and shared demonstrations.
special={
    "Proposition 5.1":"liftRel relationTest",
    "Theorem 10.1":"buildCollapse collapseInjective collapseInitial collapseUnique",
    "Theorem 12.3":"matchingStages noOmissions",
    "Exercise 11.2":"missingSubset listedDefinable",
    "Proposition 13.2":"descentTransfer los collapseUnique neverDecreases allOrdinals",
    "Theorem 13.3":"oldPredecessor firstMovement",
    "Lemma 14.1":"fixed fixedFormula",
    "Theorem 14.2":"disagreement omitted incompatible",
    "Exercise 14.1":"swapInvariant movingName",
    "Proposition 15.1":"push pushClosed pushFree",
    "Proposition 17.1":"product firstVote secondVote",
    "Theorem 18.3":"rowsRelation rowsDiagonal",
    "Proposition 19.2":"largeAccum",
    "Corollary 19.3":"largeClub stationaryOfLarge",
    "Theorem 21.1":"votedUnbounded votedClosed reflectStationary",
    "Lemma 21.3":"votedClosed",
    "Theorem 22.3":"assemble sequenceClosure",
    "Theorem 24.1":"traceTest opposite noPastVote noRepresentative",
    "Lemma 24.3":"opposite oppositeUnique"
}
# A type-level lemma often proves just one step in the surrounding set-theoretic proof.
gaps={
    "Proposition 2.3":"Translate the comparison by non-injection into a cardinal equality.",
    "Theorem 3.1":"Instantiate the covering argument with cardinal initial segments and cofinality.",
    "Theorem 3.3":"Connect the predicate encoding to the ordinal power-set cardinal.",
    "Corollary 6.2":"Identify the copied order with the ordinal after collapse.",
    "Theorem 10.1":"The recursion assumes an operation forming each predecessor image. Derive it and construct the transitive set in a set-theory model.",
    "Exercise 11.2":"Connect finite enumeration with parameters and prove the countability bound on syntax.",
    "Proposition 12.2":"Construct the actual hierarchy. Include the rank bounds, finite agreement and separation after the first limit.",
    "Theorem 12.3":"Formalize syntax absoluteness and derive agreement of the successor operation in inner models.",
    "Exercise 12.1":"Supply the hierarchy and internal level inclusion in the intended model.",
    "Lemma 13.1":"The repair calculation is checked. Build the set of codes for all predecessors.",
    "Proposition 13.2":"Assemble the global collapse from the set-sized pieces and handle each axiom scheme.",
    "Theorem 13.3":"The movement proof uses an initial collapse, ordinal comparison and closure. Construct their set-theoretic instances.",
    "Theorem 14.2":"The contradiction is conditional. Encode measurability, the least witness, the class embedding and L.",
    "Exercise 14.2":"Complement closure gives the subsets. Derive the internal witness and contradiction.",
    "Exercise 14.3":"The proof takes level inclusion and agreement upon exhaustion as inputs.",
    "Corollary 15.4":"Interpret the type-level normal witness on the cardinal with its ordinal order.",
    "Theorem 20.3":"Construct the cardinal size function and prove the recognition hypothesis for strongly inaccessible ordinals.",
    "Exercise 20.2":"Specialize to the set of inaccessibles and prove the contrast with stationarity.",
    "Exercise 21.1":"Instantiate the large target by the inaccessible cardinals.",
    "Theorem 22.3":"The representative and internal restriction laws are inputs. Derive both in the class ultrapower.",
    "Exercise 22.2":"Establish the small-domain specialization after collapse.",
    "Proposition 23.1":"Use rank recursion to establish the small-image hypothesis for the entire region.",
    "Theorem 23.2":"Prove rank absoluteness and construct the internal stage before applying intersection closure.",
    "Exercise 23.1":"Relate the abstract outside point to the collapsed identity and the large-set test.",
    "Exercise 23.2":"Formalize transfer of a well-order and the agreement on cardinal bounds.",
    "Theorem 24.1":"The diagonal contradiction and quotient obstruction are checked. Connect the actual class collapse to the subset coding.",
    "Lemma 24.2":"Pass from the coordinate intersection test to the collapsed ordinal κ.",
    "Corollary 26.3":"Specialize both bounds to ordinal cardinal arithmetic.",
    "Theorem 34.2":"Construct the elementary map of the universe and its transitive target from the measure.",
    "Theorem 35.3":"Relate the checked transport and storage operations to the class collapse, its ordinal lengths and external sequence closure.",
    "Theorem 36.3":"Verify all size bounds and the ordinal interpretation of the mixture in ZFC.",
    "Theorem 55.1":"Interpret the old sequences and genericity interface in a forcing extension.",
    "Theorem 56.2":"Justify all witness choices inside the ground model in the class interpretation.",
    "Theorem 57.1":"Derive the forcing and decision assumptions in the intended models.",
    "Theorem 58.2":"Derive the indexing and recursion from the cardinal saturation bound.",
    "Proposition 58.3":"Construct the disjoint deciding maximal antichain at arbitrary cardinality.",
    "Proposition 59.2":"Prove the needed ordinal club and diagonal intersection laws.",
    "Theorem 60.1":"Identify the ordinal in the transitive collapse of the generic ultrapower.",
    "Theorem 83.2":"Complete the forcing interpretation of the partition criterion in Chapter 57."
}
def index(src,audit):
    declarations={}
    for m in re.finditer(r'^(?:theorem|def|lemma) (\w+)',src,re.M):
        declarations.setdefault(m[1],[]).append((m.start(),src.count('\n',0,m.start())+1))
    checked={name.rsplit('.',1)[1] for name in audit['dependencies']}
    matches=list(re.finditer(r'^\*\*((?:Proposition|Lemma|Corollary|Theorem|Exercise|Example|Counterexample) \d+\.\d+)',src,re.M))
    keys=[m[1] for m in matches]
    assert len(keys)==len(set(keys)) and (gaps.keys()|special.keys())<=set(keys)
    with fitz.open("print/F16.pdf") as pdf:
        pages=[re.sub(r"\s+"," ",p.get_text()) for p in pdf]
    output=["# F16 · Proof correspondence","",
        "Each label links to the statement and its hypotheses. The page number gives its location in the PDF. "
        "The declaration links open the exact source used in all three editions. "
        "The index covers numbered arguments. It does not certify that every informal observation has been formalized.","",
        "A **linked** entry identifies a checked declaration for the stated argument. "
        "A **partial** entry identifies an additional proof obligation. This is an editorial inventory, "
        "not a kernel check of the meaning of English prose. The definitions push, product and liftRel carry proofs in their bodies.","",
        f"Indexed {len(keys)} numbered items, including {sum(k.startswith('Exercise ') for k in keys)} exercises. "
        f"At least {len(gaps)} items need further formalization. The edition remains a draft.","",
        "| Statement | PDF | Lean 4 | Review |","| --- | ---: | --- | --- |"]
    for i,m in enumerate(matches):
        key=m[1]
        block=src[m.end():matches[i+1].start() if i+1<len(matches) else len(src)].split('\n# ')[0]
        names=special[key].split() if key in special else re.findall(r'^theorem (\w+)',block,re.M)
        assert names and set(names)<=checked|{'push','product','liftRel'},(key,names)
        def location(name):
            # A short name may also occur in another chapter under a different namespace.
            if key in special:
                return declarations[name][0][1]
            return next(line for pos,line in declarations[name] if m.end()<=pos<m.end()+len(block))
        links=", ".join(f"[{name}](proofs/F16.lean#L{location(name)})" for name in names)
        line=src.count("\n",0,m.start())+1
        candidates=[j+1 for j,t in enumerate(pages) if re.search(re.escape(key)+r"(?: · |\. )",t)]
        # An earlier paragraph may have a forward reference. Match the leading sentence.
        start=src[m.start():].split("\n",1)[0].replace("**","")
        exact=[j+1 for j,t in enumerate(pages) if start[:min(48,len(start))] in t]
        assert exact or candidates,key
        page=(exact or candidates)[0]
        state="Partial. "+gaps[key] if key in gaps else "Linked"
        output.append(f"| [{key}](proofs/F16.lean#L{line}) | [p. {page}](print/F16.pdf#page={page}) | {links} | {state} |")
    output.extend(["","## Further arguments to track","",
        "The unnumbered arguments also matter. The following list starts the review of those passages.",""])
    for topic,refs in [
        ("Moving into the ordinals and downward closure",["neverDecreases","allOrdinals"]),
        ("Old predecessors of a small target",["smallTarget","oldPredecessor"]),
        ("Two successive completeness transfers",["twoSteps"]),
        ("Bounding a short list by its common upper tail",["boundByTails"]),
        ("Unions of small sets before a limit stage",["smallUnion"]),
        ("Recovering subsets by intersection",["recover"])]:
        output.append("- "+topic+" · "+", ".join(f"[{n}](proofs/F16.lean#L{declarations[n][0][1]})" for n in refs))
    output+=["","Outstanding background includes the construction of ordinals, foundational recursion, "
        "the syntax-coding argument, the finite examples and the translation of the proper-class proofs into a precise formal setting."]
    Path("proof-index.md").write_text("\n".join(output)+"\n")

