"""Include checked school books in the site without assigning university years."""
import csv
import hashlib
import json
import re
import shutil

LEVELS = ("01-elementary", "02-middle", "03-high")


def books(root):
    for level in LEVELS:
        directory = root / "curriculum" / level
        if not directory.is_dir():
            continue
        with (directory / "volumes.csv").open(encoding="utf-8-sig") as stream:
            for row in csv.DictReader(stream):
                code = row["code"]
                if not re.fullmatch(r"[A-Z][1-9][0-9]*", code):
                    raise ValueError(code)
                folder = directory / code
                manifest = folder / "edition.json"
                if not manifest.is_file():
                    continue
                doc = json.loads(manifest.read_text(encoding="utf-8"))
                if doc.get("publisher") != "school-v1":
                    continue
                if (doc["code"], doc["title"], doc["prerequisites"]) != (
                        code, row["title"], row["prerequisites"].split()):
                    raise ValueError(f"School catalogue mismatch for {code}")
                for name in (f"{code}.lean", f"{code}.html", f"{code}.pdf", f"{code}.epub",
                             "coverage.md", "proofs.md", "axioms.txt"):
                    actual = hashlib.sha256((folder / name).read_bytes()).hexdigest()
                    if actual != doc["sha256"][name]:
                        raise ValueError(f"Stale school edition file {code}/{name}")
                yield code, row["title"], folder


def modules(root):
    return [(f"MathBooks.{code}", title, folder / f"{code}.lean")
            for code, title, folder in books(root)]


def add_links(root, data, site_root):
    for code, title, _ in books(root):
        key = "school-" + code
        base = f"{site_root}read/school/{code.lower()}/"
        links = {"Read": base, "PDF": base + code + ".pdf", "EPUB": base + code + ".epub",
                 "Verso": f"{site_root}MathBooks/{code}/"}
        data["books"][key] = dict(title=title, href=base, editions=links)
        data["volumes"][code]["books"].append(key)


def stage(root, out):
    for code, _, folder in books(root):
        native = out / "MathBooks" / code / "index.html"
        if not native.is_file():
            raise FileNotFoundError(native)
        dest = out / "read/school" / code.lower()
        dest.mkdir(parents=True, exist_ok=True)
        for suffix in ("epub", "lean", "pdf"):
            name = code + "." + suffix
            shutil.copyfile(folder / name, dest / name)
        shutil.copyfile(folder / f"{code}.html", dest / "index.html")
