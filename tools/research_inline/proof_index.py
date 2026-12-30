"""One English claim, one argument and one checked declaration in that order."""
from pathlib import Path
import re
import fitz
from config import code, title

def index(src, audit, chapters):
    found = []
    exercises = 0
    lines = [f"# {code} · {title}", "", "Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.", "", "[PDF](%s.pdf) · [EPUB](%s.epub) · [Dependencies](axioms.txt)" % (code,code), ""]
    with fitz.open(code+".pdf") as pdf:
        pages = [p.get_text() for p in pdf]
    for i,(chapter,blocks) in enumerate(chapters):
        for j,(kind,t) in enumerate(blocks):
            if kind!="text" or not re.match(r"^\*\*(Theorem|Lemma|Proposition|Exercise|Example|Counterexample|Corollary) ", t):
                continue
            exercise = t.startswith("**Exercise")
            exercises += int(exercise)
            label, statement = t[2:].split("**",1)
            assert label.split()[1].startswith(str(i)+".")
            after=j+1
            while blocks[after][0]=="text" and not blocks[after][1].startswith("**"):
                statement += "\n\n"+blocks[after][1]
                after+=1
            if exercise and blocks[after][1].startswith("**First hint.**"):
                assert blocks[after][0]=="text" and "**Second hint.**" in blocks[after][1]
                after+=1
            assert blocks[after][0]=="text"
            assert blocks[after][1].startswith("**Solution.**" if exercise else "**Proof.**")
            after+=1
            while blocks[after][0]=="text" and not blocks[after][1].startswith("**"):
                after+=1
            k,listing = blocks[after]
            # An omit command can restrict just this theorem. Keep it in the
            # printed signature. Compute line offsets from the theorem itself.
            proof = re.sub(r"^omit(?: \[[^\]\n]+\])+ in\n", "", listing, count=1)
            assert k=="code" and proof.startswith("theorem ")
            assert len(re.findall(r"^theorem ",proof,re.M))==1
            name = proof.split()[1]
            qualified = code+"."+name
            found.append(qualified)
            declaration = re.compile(r"^theorem " + re.escape(name) + r"(?=\s|$)", re.M)
            start = declaration.search(src).start()
            line = src[:start].count("\n")+1
            where = [p+1 for p,s in enumerate(pages) if declaration.search(s)]
            assert len(where)==1, name
            sig = listing.split(" := by",1)[0].rstrip()
            lines += [f"## {label}", "", statement.strip(), "",
                f"Checked inline · {chapter} · PDF code p. {where[0]} · EPUB c{i}.xhtml · [{qualified}]({code}.lean#L{line})", "",
                "```lean", sig, "```", ""]
            for local in re.finditer(r"(?m)^[ \t]*(?:· )?have (\w+) (.*)",proof):
                n = line + proof[:local.start(1)].count("\n")
                label = proof[local.start(2):].split(" :=",1)[0].strip()
                if local[2].startswith(":="):
                    label=local[2]
                    for tail in proof[local.end():].splitlines()[1:]:
                        if len(tail)-len(tail.lstrip()) <= local.start(1)-local.start()-5: break
                        label += " "+tail.strip()
                label=" ".join(label.split())
                lines += [f"- Checked inside [{qualified} / {local[1]}]({code}.lean#L{n}) · `{label}`"]
            lines += [""]
    assert found==list(audit["dependencies"])
    assert len(found)==len(re.findall(r"(?m)^\*\*(?:Proof|Solution)\.\*\*",src))
    Path("proofs.md").write_text("\n".join(lines).rstrip()+"\n", newline="\n")
    return exercises
