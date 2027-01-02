"""Validate the reading plan and build a standalone index alongside the reader."""

import argparse
import csv
from functools import lru_cache
from html import escape
import json
from pathlib import Path
import re
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
LEVELS = ("elementary", "middle", "high", "undergraduate", "graduate", "research")
SHELVES = {
    "S": "School", "F": "Foundations", "A": "Algebra", "N": "Analysis",
    "G": "Geometry and topology", "T": "Number theory", "D": "Discrete mathematics",
    "P": "Probability and statistics", "C": "Computation and applications", "X": "Frontiers",
}


def rows(file, fields):
    with file.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != fields.split():
            raise ValueError(f"{file}: expected {fields}")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError(f"{file}:{reader.line_num}: malformed row")
            yield row


def validate(volumes, paths):
    """Check ordering, including same-level prerequisites and the school exception."""
    done = set()
    active = set()

    def visit(code):
        if code in done:
            return
        if code in active:
            raise ValueError(f"Prerequisite cycle through {code}")
        active.add(code)
        v = volumes[code]
        for dep in v["requires"]:
            if dep not in volumes:
                raise ValueError(f"{code}: unknown prerequisite {dep}")
            other = volumes[dep]
            if (LEVELS.index(other["level"]), other["year"]) > (LEVELS.index(v["level"]), v["year"]):
                raise ValueError(f"{code}: prerequisite {dep} comes later")
            visit(dep)
        active.remove(code)
        done.add(code)

    for code in volumes:
        visit(code)

    for path in paths:
        seen = set()
        for code in path["sequence"]:
            if code not in volumes or code in seen:
                raise ValueError(f"Invalid or repeated code {code} in {path['title']}")
            for dep in volumes[code]["requires"]:
                if dep not in seen and not (path["id"] != "0" and dep.startswith("S")):
                    raise ValueError(f"{path['title']}: {dep} must precede {code}")
            seen.add(code)


def assign_terms(volumes, terms):
    """Keep the original year and code, and verify prerequisite order within terms."""
    expected = {(year, term) for year in range(1, 5) for term in (1, 2)}
    degree = {code for code, v in volumes.items() if v["level"] == "undergraduate"}
    seen = set()
    for row in sorted(terms, key=lambda r: (r["year"], r["semester"])):
        year, semester = int(row["year"]), int(row["semester"])
        codes = row["sequence"].split()
        if not codes or (year, semester) not in expected:
            raise ValueError(f"Unknown, empty or repeated semester {year}/{semester}")
        expected.remove((year, semester))
        for code in codes:
            if code not in degree or code in seen or volumes[code]["year"] != year:
                raise ValueError(f"Invalid or repeated undergraduate placement for {code}")
            for dep in volumes[code]["requires"]:
                if dep in degree and dep not in seen:
                    raise ValueError(f"{dep} must precede {code} in the semester plan")
            volumes[code].update(semester=semester, order=len(seen))
            seen.add(code)
    if expected or degree != seen:
        raise ValueError(f"Incomplete semester plan: {sorted(expected)}, {sorted(degree - seen)}")


def graduate_steps(volumes):
    """Group graduate topics by the longest chain of graduate prerequisites."""
    @lru_cache(None)
    def step(code):
        v = volumes[code]
        if v["level"] != "graduate":
            return 0
        return 1 + max((step(dep) for dep in v["requires"]), default=0)

    for code, volume in volumes.items():
        if volume["level"] == "graduate":
            volume["step"] = step(code)


def load(root, books):
    folder = root / "curriculum"
    volumes = {}
    for index, level in enumerate(LEVELS, 1):
        source = folder / f"{index:02}-{level}" / "volumes.csv"
        for row in rows(source, "code title year pages prerequisites"):
            code = row["code"]
            if (not re.fullmatch(r"[A-Z][1-9]\d*", code) or code[0] not in SHELVES
                    or code in volumes or not row["title"].strip()):
                raise ValueError(f"{source}: invalid or repeated volume {code}")
            year = int(row["year"] or 0)
            if (year not in (range(1, 5) if level == "undergraduate" else (0,))
                    or int(row["pages"]) < 1 or (code.startswith("X") and level != "research")):
                raise ValueError(f"{code}: invalid level, year or page budget")
            volumes[code] = dict(code=code, title=row["title"], level=level, year=year,
                                 pages=int(row["pages"]), requires=row["prerequisites"].split(),
                                 books=[], projects=[])
    paths = list(rows(folder / "paths.csv", "id title sequence"))
    if len({p["id"] for p in paths}) != len(paths):
        raise ValueError("Duplicate path ID")
    for p in paths:
        p["sequence"] = p["sequence"].split()
        if not p["sequence"]:
            raise ValueError(f"Empty path {p['id']}")
    validate(volumes, paths)
    assign_terms(volumes, rows(folder / "04-undergraduate/semesters.csv", "year semester sequence"))
    graduate_steps(volumes)

    available = {b["module"]: b["short"] for b in books}
    linked = set()
    for row in rows(folder / "library.csv", "module topics"):
        name = row["module"]
        if name not in available or name in linked or not row["topics"].split():
            raise ValueError(f"Invalid curriculum mapping for {name}")
        linked.add(name)
        for code in row["topics"].split():
            if code not in volumes:
                raise ValueError(f"{name}: unknown topic {code}")
            volumes[code]["books"].append(name)
    if available.keys() != linked:
        raise ValueError(f"Map new reader books in curriculum/library.csv: {sorted(available.keys() - linked)}")

    projects = {}
    for row in rows(folder / "projects.csv", "id level topic title reading"):
        key = row["id"]
        url = urlsplit(row["reading"])
        if (key in projects or not re.fullmatch(r"E\d+", key) or not row["title"].strip()
                or row["level"] not in LEVELS or row["topic"] not in volumes
                or url.scheme != "https" or not url.netloc):
            raise ValueError(f"Invalid project {key}")
        projects[key] = row
        volumes[row["topic"]]["projects"].append(key)
    return dict(volumes=volumes, paths=paths, projects=projects, shelves=SHELVES,
                levels=LEVELS, books=available)


def directory(record):
    """Stable repository paths depend on codes, never on display titles."""
    level = record["level"]
    entry = f"{LEVELS.index(level) + 1:02}-{level}"
    if "id" in record:
        return f"proposals/{entry}/{record['id']}"
    code = record["code"]
    subject = SHELVES[code[0]].lower().replace(" ", "-")
    return f"{entry}/{subject}/{code}"


def editions(module, slug, base="https://aitobit.github.io/math-books/read/"):
    """Use the same four targets in Markdown and in the web catalogue."""
    root = base.removesuffix("read/") if base.endswith("/read/") else base + "../"
    reader = base + slug(module) + "/"
    return {"Read": reader, "PDF": root + f"books/{module}.pdf",
            "EPUB": reader + module + ".epub", "Verso": root + f"MathBooks/{module}/"}


def preview_links(module, path, site_root):
    """The reading plan and the illustrated shelf share the same staged files."""
    return {"PDF": f"{site_root}previews/{path}.pdf",
            "EPUB": f"{site_root}previews/{path}.epub",
            "Verso": f"{site_root}MathBooks/{module}/",
            "Lean": f"https://github.com/AItoBit/math-books/blob/main/MathBooks/{module}.lean"}


def graduate_editions(root, base="../"):
    """Return graduate editions in curriculum order with their deployed links."""
    folder = root / "curriculum" / "05-graduate"
    volumes = {v["code"]: v for v in rows(folder / "volumes.csv", "code title year pages prerequisites")}
    registered = {}
    for row in rows(folder / "editions.csv", "code files verso status"):
        code, files, verso, status = (row[field] for field in ("code", "files", "verso", "status"))
        if (code not in volumes or code in registered or not status.strip()
                or not all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", name) for name in (files, verso))):
            raise ValueError(f"Invalid graduate edition for {code}")
        reader = f"{base}books/{files}/"
        registered[code] = {
            **volumes[code], "status": status, "links": {
                "Read": reader,
                "PDF": reader + files + ".pdf",
                "EPUB": reader + files + ".epub",
                "Verso": f"{base}MathBooks/{verso}/",
                "Lean": reader + files + ".lean",
            },
        }
    return [registered[code] for code in volumes if code in registered]


def model_theory_draft_links(site_root):
    return {
        "Verso": site_root + "MathBooks/ModelTheory/",
        "PDF": site_root + "books/ModelTheory.pdf",
        "EPUB": site_root + "books/ModelTheory.epub",
        "Lean": "https://github.com/AItoBit/math-books/blob/main/MathBooks/ModelTheory.lean",
    }


def render(root, books, slug, base="../"):
    from reader_catalog import PREVIEW_MODULES

    data = load(root, books)
    for group in ("volumes", "projects"):
        for record in data[group].values():
            record["folder"] = directory(record)
    for module, title in data["books"].items():
        links = editions(module, slug, base)
        data["books"][module] = dict(title=title, href=links["Read"], editions=links)
    import research_reader
    data["research"] = {}
    for book in research_reader.catalogue(root):
        links = research_reader.editions(book, base)
        data["research"][book["module"]] = dict(
            code=book["code"], title=book["title"], href=links["Read"], editions=links,
            pages=book["length"], target=book["target"], companion=book.get("companion", False))
    site_root = base.removesuffix("read/") if base.endswith("/read/") else base + "../"
    import school_editions
    school_editions.add_links(root, data, site_root)
    for module, path in PREVIEW_MODULES.items():
        code = path.split("/")[0]
        volume = data["volumes"][code]
        key = f"preview-{code}"
        links = preview_links(module, path, site_root)
        data["books"][key] = dict(title=volume["title"] + " · Chapter draft",
                                  href=links["Verso"], editions=links)
        volume["books"].append(key)
    for edition in graduate_editions(root, site_root):
        code = edition["code"]
        key = f"graduate-{code}"
        links = edition["links"]
        data["books"][key] = dict(title=edition["title"] + " · " + edition["status"],
                                  href=links["Read"], editions=links)
        data["volumes"][code]["books"].append(key)
        if code == "F8":
            draft = model_theory_draft_links(site_root)
            draft_key = "graduate-F8-draft"
            data["books"][draft_key] = dict(title=edition["title"] + " · opening manuscript (draft)",
                                            href=draft["Verso"], editions=draft)
            data["volumes"][code]["books"].append(draft_key)
    template = (root / "web/curriculum.html").read_text(encoding="utf-8")
    body = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    return template.replace("@@HOME@@", escape(base, quote=True)).replace("@@DATA@@", body)


if __name__ == "__main__":
    from reader_catalog import catalogue
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write a standalone HTML preview")
    args = parser.parse_args()
    books = catalogue(ROOT)
    data = load(ROOT, books)
    print(" · ".join(f"{len(data[k])} {k}" for k in ("volumes", "paths", "projects", "books")))
    if args.output:
        from reader_catalog import slug
        args.output.write_text(render(ROOT, books, slug, "https://aitobit.github.io/math-books/read/"),
                               encoding="utf-8")
