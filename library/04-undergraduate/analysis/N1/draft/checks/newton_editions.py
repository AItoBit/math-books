"""Generate the Newton insert for N1's existing reader and Verso module."""
import argparse
import csv
from pathlib import Path
import re

DRAFT = Path(__file__).resolve().parents[1]
ROOT = DRAFT.parents[4]
EDITION = ROOT / "curriculum/04-undergraduate/N1-calculus-companion"
STUDIES = ROOT / "MathBooks/Studies"
SOURCE = STUDIES / "CalculusNewton.lean"
CHAPTERS = {
    "newton-square-root": "NT",
    "newton-enclosures": "NE",
    "newton-relative-accuracy": "NC",
    "newton-stopping": "NS",
}
MD_MARKER = "<!-- Newton lessons are generated below. -->"
LEAN_MARKER = "-- Newton lessons are generated below."
FIGURE = "newton-enclosures.svg"


def obligations():
    register = {}
    for filename in ("newton-certificates.tsv", "newton-enclosures.tsv"):
        with (DRAFT / filename).open() as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                names = row.get("declarations") or row["declaration"]
                register[row["id"]] = [name.split(".")[-1] for name in names.split(",")]
    return register


def declarations():
    source = SOURCE.read_text()
    bodies = re.findall(
        r"^((?:noncomputable )?(?:def|theorem) (\w+)\b[\s\S]+?)(?=\n\n\S|\Z)",
        source, re.M,
    )
    listings = {name: body.rstrip() for body, name in bodies}
    if len(listings) != len(bodies):
        raise ValueError("Duplicate Newton declarations")
    for name in listings:
        if f"#print axioms MathBooks.N1.Newton.{name}\n" not in source:
            raise ValueError(f"No axiom query for {name}")
    return listings


def heading_id(title):
    return re.sub(r"[^a-z0-9 -]", "", title.lower()).replace(" ", "-")


def lesson(slug, tag, registry, listings, chapter_links):
    def link(match):
        target = match[1]
        if target.endswith(".md") and target[:-3] in chapter_links:
            return f"](#{chapter_links[target[:-3]]})"
        if target.startswith("#"):
            return f"](#{slug}-{target[1:]})"
        if target.endswith(FIGURE):
            return f"]({FIGURE})"
        return match[0]

    text = (DRAFT / "chapters" / f"{slug}.md").read_text()
    text = re.sub(r"^The \[obligation registry\][^\n]*\n", "", text, flags=re.M)
    text = re.sub(r"\]\(([^)]+)\)", link, text)
    text = re.sub(r"^(#{2,4}) (.+)$", lambda m: (
        f"{m[1]} {m[2]} {{#{slug}-{heading_id(m[2])}}}"
    ), text, flags=re.M)
    # Result statements may continue across a displayed formula or a proof
    # paragraph. Solutions extend to the next heading.
    chunks = re.split(r"\n\n(?=\S)", text)
    positions = {}
    for index, chunk in enumerate(chunks):
        ids = re.findall(r"\*\*\(?(N1-[A-Z]+-\d\d)\)?(?=\*\*| ·|\.)", chunk)
        for ident in ids:
            if ident in registry:
                positions[ident] = index
        match = re.match(r"^#{3,4} Solution (?:N1-[A-Z]+-)?(E\d+)\b", chunk)
        if match:
            stop = next((i for i in range(index + 1, len(chunks))
                         if chunks[i].startswith("#")), len(chunks))
            positions[f"N1-{tag}-{match[1]}"] = stop - 1
    for ident, index in list(positions.items()):
        if "-E" in ident:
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
        raise ValueError("The Newton register and proof source disagree")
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
