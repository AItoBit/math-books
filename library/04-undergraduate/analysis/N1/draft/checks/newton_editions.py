"""Generate the numerical lessons for N1's existing reader and Verso module."""
import argparse
import csv
from pathlib import Path
import re

DRAFT = Path(__file__).resolve().parents[1]
ROOT = DRAFT.parents[4]
EDITION = ROOT / "curriculum/04-undergraduate/N1-calculus-companion"
STUDIES = ROOT / "MathBooks/Studies"
SOURCES = {
    "Newton": STUDIES / "CalculusNewton.lean",
    "Quadrature": STUDIES / "CalculusQuadrature.lean",
}
REGISTRIES = (
    "newton-certificates.tsv", "newton-enclosures.tsv",
    "quadrature.tsv", "quadrature-signed.tsv", "quadrature-composite.tsv",
    "quadrature-refinement.tsv", "quadrature-allocation.tsv", "quadrature-budget.tsv",
)
CHAPTERS = {
    "newton-square-root": "NT",
    "newton-enclosures": "NE",
    "newton-relative-accuracy": "NC",
    "newton-stopping": "NS",
    "quadrature-endpoints": "QE",
    "quadrature-dyadic": "QD",
    "quadrature-signed": "QS",
    "quadrature-composite": "QC",
    "quadrature-refinement": "QR",
    "quadrature-allocation": "QA",
    "quadrature-budget": "QB",
}
MD_MARKER = "<!-- Newton lessons are generated below. -->"
LEAN_MARKER = "-- Newton lessons are generated below."
ID = r"N1-[A-Z]+-E?\d{1,2}[A-Z]?(?:/direct)?"


def obligations():
    register = {}
    for filename in REGISTRIES:
        with (DRAFT / filename).open() as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                names = row.get("declarations") or row["declaration"]
                ident = row.get("id") or row["obligation"]
                if ident in register:
                    raise ValueError(f"Duplicate obligation {ident}")
                register[ident] = [re.sub(r"^MathBooks\.N1\.\w+\.", "", name.strip())
                                   for name in names.split(",")]
    return register


def declarations():
    listings = {}
    for namespace, path in SOURCES.items():
        source = path.read_text()
        bodies = re.findall(
            r"^((?:noncomputable )?(?:def|theorem|structure|inductive) ([\w.]+)\b[\s\S]+?)"
            r"(?=\n\n\S|\Z)", source, re.M,
        )
        for body, name in bodies:
            if name in listings:
                raise ValueError(f"Duplicate declaration {name}")
            if not re.search(rf"^#print axioms (?:MathBooks\.N1\.{namespace}\.)?"
                             rf"{re.escape(name)}$", source, re.M):
                raise ValueError(f"No axiom query for {name}")
            listings[name] = body.rstrip()
    return listings


def heading_id(title):
    return re.sub(r"[^a-z0-9 -]", "", title.lower()).replace(" ", "-")


def lesson(slug, tag, registry, listings, chapter_links):
    def link(match):
        target = match[1]
        path, _, fragment = target.partition("#")
        if path.endswith(".md") and path[:-3] in chapter_links:
            section = f"{path[:-3]}-{fragment}" if fragment else chapter_links[path[:-3]]
            return f"](#{section})"
        if target.startswith("#"):
            return f"](#{slug}-{fragment})"
        if target.startswith("../figures/"):
            return f"]({Path(target).name})"
        return match[0]

    text = (DRAFT / "chapters" / f"{slug}.md").read_text()
    text = re.sub(r"^The \[obligation registry\]\([^)]*\)[^.]*\. *", "", text, flags=re.M)
    text = re.sub(r"(?m)^(\[Figure [^]]+\])\((\.\./figures/[^)]+)\) shows ([^.]+)\.",
                  r"!\1(\2)\n\nThe figure shows \3.", text)
    text = re.sub(r"\]\(([^)]+)\)", link, text)
    text = re.sub(r"^(#{2,4}) (.+)$", lambda m: (
        f"{m[1]} {m[2]} {{#{slug}-{heading_id(m[2])}}}"
    ), text, flags=re.M)
    # Result statements may continue across a displayed formula or a proof
    # paragraph. Solutions extend to the next heading.
    chunks = re.split(r"\n\n(?=\S)", text)
    positions = {}
    for index, chunk in enumerate(chunks):
        ids = re.findall(rf"\*\*\(?({ID})\)?(?=\*\*| ·|\.)", chunk)
        for ident in ids:
            if ident in registry:
                positions[ident] = index
        match = re.match(r"^#{3,4} Solution (?:N1-[A-Z]+-)?(E\d+)\b", chunk)
        if match:
            stop = next((i for i in range(index + 1, len(chunks))
                         if chunks[i].startswith("#")), len(chunks))
            positions[f"N1-{tag}-{match[1]}"] = stop - 1
    for ident, index in list(positions.items()):
        if re.search(r"-E\d+$", ident):
            continue
        while index + 1 < len(chunks) and not re.search(
            r"^(?:#|\*\*N1-|!\[)|\*\*\(N1-", chunks[index + 1]
        ):
            index += 1
        positions[ident] = index
    expected = {ident for ident in registry if ident.startswith(f"N1-{tag}-")}
    if positions.keys() != expected:
        raise ValueError(f"{slug} has unmatched obligations {expected ^ positions.keys()}")
    inserts = {}
    for ident, index in positions.items():
        listing = "\n\n".join(f"~~~lean\n{listings[name]}\n~~~" for name in registry[ident])
        inserts.setdefault(index, []).append(f"**Lean 4 · {ident}**\n\n{listing}")
    return "\n\n".join(
        "\n\n".join([chunk.rstrip(), *inserts.get(index, ())])
        for index, chunk in enumerate(chunks)
    ).rstrip()


def verso(markdown):
    markdown = re.sub(r" \{#[^}]+\}", "", markdown)
    markdown = re.sub(r"\[([^\[\]\n]+)\]\(#[^\n)]+\)", r"\1", markdown)
    markdown = re.sub(r"!\[([^\]\n]+)\]\([^)]+\)", r"*\1*", markdown)
    markdown = re.sub(r"\[nested-endpoints diagram\]\([^)]+\)", "nested-endpoints diagram", markdown)
    markdown = re.sub(r"\\\[\s*(.*?)\s*\\\]",
                      lambda m: "$$`" + " ".join(m[1].splitlines()) + "`", markdown, flags=re.S)
    markdown = re.sub(r"\\\((.*?)\\\)", lambda m: "$`" + m[1] + "`", markdown)
    return "/-!\n" + markdown.replace("~~~lean", "```").replace("~~~", "```") + "\n-/"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    registry, listings = obligations(), declarations()
    if set(listings) != {name for names in registry.values() for name in names}:
        raise ValueError(f"Register and proof source disagree: {set(listings) ^ {name for names in registry.values() for name in names}}")
    chapter_links = {
        slug: heading_id((DRAFT / "chapters" / f"{slug}.md").read_text().splitlines()[0][2:])
        for slug in CHAPTERS
    }
    lessons = [lesson(slug, tag, registry, listings, chapter_links) for slug, tag in CHAPTERS.items()]
    for path, marker, blocks in (
        (EDITION / "Calculus.md", MD_MARKER, lessons),
        (STUDIES / "CalculusProofCompanion.lean", LEAN_MARKER, [verso(ch) for ch in lessons]),
    ):
        old = path.read_text()
        updated = old.split(marker)[0].rstrip() + f"\n\n{marker}\n\n" + "\n\n".join(blocks) + "\n"
        if args.check:
            if updated != old:
                raise ValueError(f"Stale generated lessons in {path}")
        else:
            path.write_text(updated)
    print(f"{len(lessons)} lessons, {len(registry)} obligations, {len(listings)} Lean declarations")


if __name__ == "__main__":
    main()
