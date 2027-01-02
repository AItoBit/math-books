"""Generate registered lessons for N1's existing reader and Verso module."""
import argparse
import csv
from pathlib import Path
import re

DRAFT = Path(__file__).resolve().parents[1]
ROOT = DRAFT.parents[4]
EDITION = ROOT / "curriculum/04-undergraduate/N1-calculus-companion"
STUDIES = ROOT / "MathBooks/Studies"
COMPANION = STUDIES / "CalculusProofCompanion.lean"
INTRO_LESSONS = {
    "square-derivative": "SQ",
    "quadratic-derivative": "QP",
    "logistic-derivative": "LG",
    "squared-oscillations": "SO",
    "exponential-linear-growth": "EG",
    "exact-remainder": "ER",
    "secants-local-bounds": "SL",
    "controlling-change": "CC",
    "integrating-a-sum": "IA",
    "constant-accumulation": "CA",
    "reversing-endpoints": "RE",
    "differentiating-accumulation": "DA",
}
INTRO_PROOF_START = "-- Introductory proof declarations begin here."
INTRO_PROOF_END = "-- Introductory proof declarations end here."
SOURCES = {
    "CalculusProofCompanion": COMPANION,
    "Newton": STUDIES / "CalculusNewton.lean",
    "Quadrature": STUDIES / "CalculusQuadrature.lean",
}
REGISTRIES = (
    "intro-derivatives.tsv", "local-bounds.tsv", "oriented-integration.tsv",
    "accumulation.tsv", "newton-certificates.tsv", "newton-enclosures.tsv",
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
        if path == COMPANION:
            source = source.split(INTRO_PROOF_START, 1)[1].split(INTRO_PROOF_END, 1)[0]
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


def verso_anchors(markdown_sections):
    """Match the pinned Verso literate renderer's ordered heading IDs."""
    targets, used = {}, set()
    for markdown in markdown_sections:
        for title, anchor in re.findall(r"^#{1,4} (.*?)(?: \{#([^}]+)\})?$", markdown, re.M):
            base = re.sub(
                r"[^A-Za-z0-9_-]",
                lambda m: "-" if m[0].isspace() else "___", title,
            )
            ident = base
            suffix = 1
            while ident in used:
                ident = f"{base}-{suffix}"
                suffix += 1
            used.add(ident)
            targets[anchor or heading_id(title)] = ident
    return targets


def verso(markdown, targets):
    markdown = re.sub(r" \{#[^}]+\}", "", markdown)
    # Verso uses a site-root <base>, so bare fragments resolve to the landing page.
    module_url = COMPANION.relative_to(ROOT).with_suffix("").as_posix() + "/index.html"
    markdown = re.sub(
        r"\]\(#([^\n)]+)\)", lambda m: f"]({module_url}#{targets[m[1]]})", markdown,
    )
    markdown = re.sub(
        r"(!\[[^\]\n]+\]\()([\w-]+\.svg)\)",
        lambda m: f"{m[1]}../../{DRAFT.relative_to(ROOT).as_posix()}/figures/{m[2]})",
        markdown,
    )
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
    chapters = INTRO_LESSONS | CHAPTERS
    chapter_links = {
        slug: heading_id((DRAFT / "chapters" / f"{slug}.md").read_text().splitlines()[0][2:])
        for slug in chapters
    }
    intro = [lesson(slug, tag, registry, listings, chapter_links) for slug, tag in INTRO_LESSONS.items()]
    lessons = [lesson(slug, tag, registry, listings, chapter_links) for slug, tag in CHAPTERS.items()]
    md_path = EDITION / "Calculus.md"
    md = md_path.read_text()
    front, md_tail = md.split("<!-- Introductory lessons begin here. -->", 1)
    _, md_middle = md_tail.split("<!-- Introductory lessons end here. -->", 1)
    md_middle, _ = md_middle.split(MD_MARKER, 1)
    targets = verso_anchors([front, *intro, md_middle, *lessons])
    for path, marker, comment, introductory, numerical in (
        (md_path, MD_MARKER, ("<!-- ", " -->"), intro, lessons),
        (COMPANION, LEAN_MARKER, ("-- ", ""),
         [verso(chapter, targets) for chapter in intro],
         [verso(chapter, targets) for chapter in lessons]),
    ):
        begin = f"{comment[0]}Introductory lessons begin here.{comment[1]}"
        end = f"{comment[0]}Introductory lessons end here.{comment[1]}"
        old = path.read_text()
        before, tail = old.split(begin, 1)
        _, middle = tail.split(end, 1)
        middle, _ = middle.split(marker, 1)
        updated = (
            before + begin + "\n\n" + "\n\n".join(introductory) + "\n\n" + end
            + middle.rstrip() + f"\n\n{marker}\n\n" + "\n\n".join(numerical) + "\n"
        )
        if args.check:
            if updated != old:
                raise ValueError(f"Stale generated lessons in {path}")
        else:
            path.write_text(updated)
    print(f"{len(intro) + len(lessons)} lessons, {len(registry)} obligations, {len(listings)} Lean declarations")


if __name__ == "__main__":
    main()
