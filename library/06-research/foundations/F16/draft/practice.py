"""Link the guided exercises to actual pages, source lines and checked declarations."""
import re
from pathlib import Path
import fitz

warm=set("1.1 1.2 2.1 3.1 4.1 5.1 6.2 8.1 9.2 10.2 13.1 14.1 15.1 16.1 17.2 19.2 20.1 22.1 23.1 24.1".split())
challenge=set("4.2 7.1 10.1 11.2 14.2 16.2 17.1 18.2 19.1 20.2 21.2 23.2 24.2".split())

warm.update("""25.1 26.1 27.2 28.1 29.1 30.2 31.2 32.1 33.1 34.2 35.1 36.2
37.1 38.1 39.1 40.1 42.1 44.1 45.1 46.1 48.1 49.1 50.1 52.1 53.1 54.2
55.1 59.1 61.1 62.1 63.1 65.1 66.1 67.1 69.1 70.1 71.1 73.1 74.1 75.1
76.1 77.1 78.1 79.1 80.1 81.1 82.1 83.1""".split())
challenge.update("""26.2 27.1 28.2 31.1 32.2 33.2 34.1 36.1 38.2 41.2 43.2
44.2 46.2 47.2 48.2 51.2 53.2 55.2 56.2 57.1 58.2 60.1 60.2 61.2 62.2
64.2 66.2 68.2 72.2 74.2 75.2 76.2 77.2 79.2 80.2 81.2 82.2 84.2""".split())

def index(src,audit):
    guide=["# F16 · Practice by chapter","",
        "Try a recognition question to test a definition, then a proof to combine ideas. "
        "A challenge asks you to change a hypothesis or extend an argument. "
        "Each exercise includes a hint and an English solution. The linked declarations "
        "check the indicated calculations or structural implications. Some exercises "
        "also have set-theoretic conclusions developed in prose.","",
        "| Exercise | Level | PDF page | Lean 4 companion |",
        "| --- | --- | ---: | --- |"]
    with fitz.open("print/F16.pdf") as pdf:
        pages=[p.get_text() for p in pdf]
    names={x.rsplit(".",1)[-1] for x in audit["dependencies"]}
    ids=set()
    for ex in re.finditer(r"(?ms)^\*\*Exercise (\d+\.\d+) · (.*?)\*\*(.*?)(?=^\*\*Exercise |^# |\Z)",src):
        n,label,body=ex.groups()
        assert n not in ids
        ids.add(n)
        assert body.count("**Hint.**")==body.count("**Solution.**")==1
        assert body.index("**Hint.**")<body.index("**Solution.**")
        line=src.count("\n",0,ex.start())+1
        level="Recognition" if n in warm else "Challenge" if n in challenge else "Proof"
        decl=[]
        for m in re.finditer(r"^theorem (\w+)",body,re.M):
            name=m[1]
            assert name in names
            ln=src.count("\n",0,ex.start(3)+m.start())+1
            decl.append(f"[{name}](proofs/F16.lean#L{ln})")
        assert decl,n
        found=[i+1 for i,p in enumerate(pages) if re.search(r'Exercise\s+'+re.escape(n)+r'\s+·',p)]
        assert len(found)==1,(n,found)
        j=found[0]
        guide.append(f"| [{n} · {label.rstrip('.?!')}](proofs/F16.lean#L{line}) | {level} | [p. {j}](print/F16.pdf#page={j}) | {', '.join(decl)} |")
    assert warm|challenge <= ids and not (warm&challenge)
    Path("practice.md").write_text("\n".join(guide)+"\n")
    return len(ids)
