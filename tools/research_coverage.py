"""Track the requested research reading list and its published drafts."""
from pathlib import Path
import csv
from html import escape

FOLDER = Path("curriculum/06-research")


def rows(root, books):
    root = Path(root)
    with (root / FOLDER / "requested-order.csv").open(encoding="utf-8", newline="") as stream:
        order = list(csv.DictReader(stream))
    with (root / FOLDER / "volumes.csv").open(encoding="utf-8", newline="") as stream:
        topics = {row["code"]: row for row in csv.DictReader(stream)}
    if [int(row["order"]) for row in order] != list(range(1, len(order) + 1)):
        raise ValueError("Research order must be consecutive")
    codes = [row["code"] for row in order]
    if len(codes) != len(set(codes)) or set(codes) - topics.keys():
        raise ValueError("Duplicate or unknown research code")
    editions = {book["code"]: book for book in books if not book.get("companion")}
    result = []
    for row in order:
        code = row["code"]
        book = editions.get(code)
        target = int(topics[code]["pages"])
        if book and book["target"] != target:
            raise ValueError(f"Target mismatch for {code}")
        result.append(dict(order=int(row["order"]), code=code, title=topics[code]["title"],
                           target=target, book=book))
    return result


def stage(root, out, books):
    from library import page, write, LinkCheck
    records = rows(root, books)
    published = sum(row["book"] is not None for row in records)
    entries = []
    for row in records:
        book = row["book"]
        title = escape(row["title"])
        if book:
            from research_reader import editions
            href = editions(book, "../../")["Read"]
            title = f'<a href="{href}">{title}</a>'
            status = f'Working edition · {book["length"]} pages'
        else:
            status = "No linked edition"
        entries.append(f'<tr><td>{row["order"]}</td><td>{escape(row["code"])}</td>'
                       f'<td>{title}</td><td>{status}</td><td>{row["target"]}</td></tr>')
    body = f"""<div class="shelf-heading"><h1>Research reading list</h1>
<p>{published} of {len(records)} titles have linked editions. Page counts describe length and do not certify mathematical coverage.</p>
<nav class="catalogue-links"><a href="../">Research drafts</a><a href="../../?level=research">Search library</a></nav></div>
<table><thead><tr><th>Order</th><th>Code</th><th>Title</th><th>Current edition</th><th>Target pages</th></tr></thead>
<tbody>{''.join(entries)}</tbody></table>"""
    dest = Path(out) / "read/research/coverage/index.html"
    write(dest, page("Research reading list", "Requested research titles and edition status.", body, "library", depth=2))
    LinkCheck(dest)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    result = rows(root, [])
    print(f"Validated {len(result)} research titles")
