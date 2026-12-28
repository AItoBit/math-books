"""Create an English draft in a registered topic or proposal without overwriting files."""

import argparse
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parent


def start(code, root=ROOT):
    matches = [path for path in root.glob("*/*/*/README.md") if path.parent.name == code]
    if len(matches) != 1:
        raise ValueError(f"Expected one library directory for {code}, found {len(matches)}")
    index, = matches
    heading = index.read_text(encoding="utf-8").splitlines()[0]
    prefix = f"# {code} · "
    if not heading.startswith(prefix):
        raise ValueError(f"Unexpected heading in {index}")
    title = json.dumps(heading[len(prefix):], ensure_ascii=False)
    dest = index.parent / "draft"
    shutil.copytree(root / "template", dest)
    (dest / "book.toml").write_text(
        f'code = "{code}"\ntitle = {title}\nlanguage = "en"\nstatus = "draft"\n',
        encoding="utf-8")
    return dest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code", help="Topic or proposal, such as A1 or E05")
    try:
        print(start(parser.parse_args().code.strip().upper()))
    except (ValueError, FileExistsError) as exc:
        parser.error(str(exc))
