"""Build, check or resume an editorial preview. No external writes."""
import argparse
import json
import os
import shutil
import time
import xml.etree.ElementTree as ET
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit
from zipfile import ZipFile

import historical as hist
from linear import guide
from registry import HERE, ROOT, SOURCE, STATES, catalogue

BUILD = ROOT / ".lake/build/editorial"
LINEAR = HERE / "linear"
LEDGER = HERE / "queue.json"
A1 = "A1-Linear-Algebra.pdf"


def queue(registry, ledger):
    """The queue concerns new editions, independently of existing library books."""
    jobs = {code:dict(state=STATES[0]) for code,r in registry.items.items()
            if r["kind"] in ("Volume","Historical")}
    for key, event in ledger.items():
        if key not in jobs or event["state"] not in STATES:
            raise ValueError("Unknown job or state " + key)
        if not event.get("next") and event["state"] != "Published":
            raise ValueError("Missing resumption instructions")
        if event["state"] in ("Verified","Published"):
            raise ValueError("Release states are derived from reviewed builds only")
        jobs[key] = event
    return jobs


def check_files(book):
    guide.check()
    report = hist.read(hist.OUTPUT / "audit.json")
    meta = hist.validate(hist.read(hist.EDITION / "edition.json"),hist.read(hist.EDITION / "results.json"))
    if report["inputs"] != hist.fingerprint() or any(report[k]!=v for k,v in meta.items()):
        raise ValueError("Regenerate the historical formats")
    if report["outputs"] != {f: hist.digest(hist.OUTPUT / f) for f in hist.FILES}:
        raise ValueError("Stale historical download")
    with ZipFile(hist.OUTPUT / "Cantor.epub") as epub:
        if epub.testzip() or epub.read("mimetype") != b"application/epub+zip":
            raise ValueError("Invalid EPUB")
        for f in epub.namelist():
            if f.endswith((".xml",".opf",".xhtml")):
                ET.fromstring(epub.read(f))
    with ZipFile(hist.OUTPUT / "Cantor-pdfLaTeX.zip") as archive:
        if archive.read("anc/Diagonal.lean") != hist.check_proofs.SOURCE.read_bytes():
            raise ValueError("Mismatched ancillary file")
        if archive.read("main.tex").decode() != hist.make_tex(hist.read(hist.EDITION / "edition.json"),
                                                              hist.read(hist.EDITION / "results.json")):
            raise ValueError("TeX source mismatch")
    info = hist.read(LINEAR / "audit.json")
    if (info["pages"] != book["target"] or info["source_sha256"] != hist.digest(SOURCE)
            or info["pdf_sha256"] != hist.digest(LINEAR / A1)):
        raise ValueError("A1 needs a new print audit")
    return info, report


class Links(HTMLParser):
    def __init__(self, page):
        super().__init__()
        self.ids, self.links = set(), []
        self.feed(page.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "id" in a:
            if a["id"] in self.ids:
                raise ValueError("Duplicate anchor " + a["id"])
            self.ids.add(a["id"])
        for key in ("href","src"):
            if a.get(key):
                self.links.append(a[key])


def check_links(out, records):
    docs = {f.resolve():Links(f) for f in out.rglob("*.html")}
    home = (out/"index.html").resolve()
    for row in records:
        if row.get("link"):
            docs[home].links.append(row["link"])
    for path, page in docs.items():
        for link in page.links:
            url = urlsplit(link)
            if url.scheme == "https" and url.netloc:
                continue
            dest = (path.parent / unquote(url.path)).resolve() if url.path else path
            if (url.scheme or url.netloc or not dest.is_relative_to(out.resolve()) or not dest.is_file()
                or (url.fragment and dest in docs and unquote(url.fragment) not in docs[dest].ids)):
                raise ValueError(f"Broken link {link} in {path}")


def release_check(code, jobs, evidence, review, fingerprint, proof_checked):
    """A release is specific to these artifacts. Status never follows a checkbox alone."""
    if jobs[code]["state"] != "Formalizing" or not proof_checked:
        raise ValueError("Missing formal evidence")
    for r in [review, evidence]:
        if r.get("code") != code or r.get("fingerprint") != fingerprint:
            raise ValueError("Stale signoff")
    if (not review.get("reviewer") or not review.get("author")
            or review["reviewer"] == review["author"] or review.get("decision") != "approved"
            or review.get("open_issues") != [] or review.get("coverage") != "complete"):
        raise ValueError("Independent full review required")
    jobs[code] = {"state":"Verified", "fingerprint":fingerprint}
    if evidence.get("published_url"):
        if not evidence["published_url"].startswith("https://aitobit.github.io/math-books/read/") or not evidence.get("deployment_run"):
            raise ValueError("Missing deployment record")
        jobs[code].update(state="Published",url=evidence["published_url"])


def build(dest, replay=False):
    start, cpu = time.monotonic(), time.process_time()
    audit = hist.read(BUILD / "axioms.json") if replay else None
    reg = catalogue(audit)
    jobs = queue(reg, hist.read(LEDGER))
    a1, cantor = check_files(reg.items["A1"])
    release_inputs = {"A1":a1["pdf_sha256"],"H-CANTOR":hist.digest(hist.OUTPUT / "audit.json")}
    approvals = HERE / "approvals"
    for code, digest in release_inputs.items():
        review = approvals / (code + ".json")
        if review.is_file() and replay:
            release_check(code, jobs, hist.read(approvals / (code + ".deployment.json")),
                          hist.read(review), digest, replay)
    dest.mkdir(exist_ok=True, parents=True)
    folder = dest / "cantor"
    folder.mkdir(exist_ok=True)
    for name in [*hist.FILES,"audit.json"]:
        shutil.copyfile(hist.OUTPUT / name, folder / name)
    for name in ["edition.json","results.json","Diagonal.lean"]:
        shutil.copyfile(hist.EDITION / name, folder / name)
    for name in [A1, "audit.json", "Guia.md", "Guia.pdf"]:
        shutil.copyfile(LINEAR / name, dest / name)
    if replay:
        hist.save(folder / "axioms.json", audit)
    else:
        (folder / "axioms.json").unlink(missing_ok=True)
    for name in ["linear","cantor"]:
        shutil.copyfile(HERE / "reviews" / (name+".md"), dest / (name+"-review.md"))
    for code in jobs:
        reg.items[code].update(jobs[code])
    reg.database(dest / "catalogue.sqlite")
    records = list(reg.items.values())
    meta = dict(reg.summary(), tasks=dict(Counter(event["state"] for event in jobs.values())),
                historical_pages=cantor["pages"],linear_pages=a1["pages"],
                lean="Replayed in site build" if replay else "Source and stored index only",
                release_fingerprints=release_inputs)
    data = dict(meta=meta,items=records)
    hist.save(dest/"catalogue.json", data)
    hist.save(dest/"queue.json", jobs)
    template = (HERE/"templates/library.html").read_text(encoding="utf-8")
    embedded = json.dumps(data,ensure_ascii=False,separators=(",",":")).replace("<","\\u003c")
    html = template.replace("__DATA__",embedded).replace("__LEAN__",meta["lean"])
    html = html.replace("__AXIOMS__",('<a href="cantor/axioms.json">Lean audit</a>'
                                     '<a href="https://aitobit.github.io/math-books/MathBooks/CantorDiagonal/">Verso</a>') if replay else "")
    html = html.replace("__GUIDE__",'<a href="Guia.pdf">Guía en español</a>' if (dest/"Guia.md").exists() else "")
    (dest/"index.html").write_text(html,encoding="utf-8")
    (dest/"resources.jsonl").touch()
    check_links(dest,records)
    with (dest/"resources.jsonl").open("a",encoding="utf-8") as log:
        log.write(json.dumps(dict(stage="index",seconds=round(time.monotonic()-start,3),
              cpu_seconds=round(time.process_time()-cpu,3),bytes_written=sum(p.stat().st_size
              for p in dest.rglob("*") if p.is_file() and p.name!="resources.jsonl"),
              cost_eur=os.getenv("EDITORIAL_COST_EUR"),run=os.getenv("GITHUB_RUN_ID")))+"\n")
    print(json.dumps(meta))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=BUILD / "preview")
    parser.add_argument("--site", action="store_true", help="Require fresh proof evidence from tools/build.py")
    args = parser.parse_args()
    build(args.out, args.site)
