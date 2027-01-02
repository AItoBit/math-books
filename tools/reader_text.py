"""Turn the pinned Verso literate renderer's output into portable reading sections."""

from html import escape, unescape
from pathlib import Path
import re


# Verso emits a flat sequence of documentation and command containers. Work
# inside the article only: the sidebar repeats the titles and chapter links.
_ARTICLE = re.compile(r'<section class="code-content"[^>]*>(.*)</section><nav class="page-toc"', re.S)
_CONTAINER = re.compile(r'<div class="(code-box|verso-text mod-doc)"[^>]*>(.*?)</div>', re.S)
_COMMAND = re.compile(r'<code class="hl lean block"[^>]*>')
# An operator's data-binding may contain a literal '>' inside a quoted value.
_TAG = re.compile(r"""<[^<>"']*(?:(?:"[^"]*"|'[^']*')[^<>"']*)*>""")
_DECLARATION = re.compile(
    r"(?m)^\s*(?:@\[[^\n]*?\]\s*)*(?:(?:private|protected|noncomputable|partial|public)\s+)*"
    r"(?:theorem|lemma|def|structure|class|inductive|abbrev|instance|example|alias)\s+([\w.']+)"
)

# Keep the inner HTML of prose blocks intact, especially links, lists and
# <code class="math inline"> expressions. Do not match individual list items.
_BLOCK = re.compile(
    r"<!--.*?-->|</?section\b[^>]*>|"
    r"<(?P<tag>h[1-6]|p|figure|ul|ol|nav|pre)\b[^>]*>(?P<body>.*?)</(?P=tag)>",
    re.S,
)
_LABEL = re.compile(
    r"^(?:<strong>)?(?P<name>Reading note|Reading routes|Route|Prerequisites|Conventions|"
    r"Notation|Scope|Definition|Theorem|Lemma|Proposition|Corollary|Example|Exercise|"
    r"Calculation|Workshop|Hint|Solution|Proof)(?P<suffix> \d+(?:\.\d+)+\.?|(?:, [\w ]+)?\.)"
    r"(?:</strong>)?(?=\s|$)"
)
_ROLES = {"Reading note": "note", "Reading routes": "route"}


def _source(markup: str) -> str:
    """Collect just the command tokens, excluding nested goal states and diagnostics."""
    parts = []
    hidden = 0
    pos = 0
    for tag in _TAG.finditer(markup):
        if hidden:
            if markup.startswith("<span ", tag.start()):
                hidden += 1
            elif markup.startswith("</span>", tag.start()):
                hidden -= 1
        else:
            if pos < tag.start():
                parts.append(markup[pos:tag.start()])
            if markup.startswith(('<span class="tactic-state"', '<span class="hover-info '), tag.start()):
                hidden = 1
        pos = tag.end()
    if hidden:
        raise ValueError("Unclosed Verso tactic or diagnostic")
    parts.append(markup[pos:])
    return unescape("".join(parts)).strip()


def _listing(src: str) -> str:
    match = _DECLARATION.search(src)
    if match:
        name = match[1]
    elif src.startswith("variable "):
        name = "Variables and assumptions"
    else:
        name = src.splitlines()[0]
    return (f'<details class="lean"><summary>Lean 4 · {escape(name)}</summary>'
            f'<pre><code>{escape(src, quote=False)}</code></pre></details>')


def _paragraphs(body: str):
    # Some exercises put the prompt, hint and solution in a single paragraph.
    for text in re.split(r"(?<=\s)(?=(?:Hint|Solution|Proof)\.\s)", body.strip()):
        text = text.strip()
        label = _LABEL.match(text)
        if not label:
            yield "", f"<p>{text}</p>"
            continue
        name, suffix = label.groups()
        role = _ROLES.get(name, name.lower())
        rest = text[label.end():].lstrip()
        if role in {"hint", "proof", "solution"}:
            title = name + suffix[:-1]
            yield role, f'<details class="{role}"><summary>{title}</summary><p>{rest}</p>'
        else:
            yield role, f'<p class="{role}"><strong>{name}{suffix}</strong> {rest}</p>'


def _documentation(markup: str, numbered: bool):
    """Emit (starts_new_chapter, html) pairs, closing practice at semantic boundaries."""
    folding = False
    pos = 0
    for block in _BLOCK.finditer(markup):
        if markup[pos:block.start()].strip():
            raise ValueError(f"Unrecognized Verso block: {markup[pos:block.start()+20][:100]}")
        pos = block.end()
        tag, body = block.groups()
        if (not tag or (tag == "h1" and numbered) or (tag == "nav" and 'class="study-nav"' in block[0])
                or (tag == "p" and 'class="library-link"' in block[0])):
            continue
        if tag == "p":
            for role, paragraph in _paragraphs(body):
                if folding and (role or paragraph.startswith("<p><a ")):
                    yield False, "</details>"
                    folding = False
                yield False, paragraph
                if role in {"hint", "solution", "proof"}:
                    folding = True
            continue
        if folding and tag not in {"ul", "ol"}:
            yield False, "</details>"
            folding = False
        if tag == "h1":
            yield False, block[0].replace("<h1", "<h2", 1).replace("</h1>", "</h2>")
        elif tag == "h2":
            if numbered and re.match(r"\d+\.\s", body):
                yield True, ""
            else:
                # The first-year reference appendix belongs to the final chapter.
                yield False, block[0].replace("<h2", "<h3", 1).replace("</h2>", "</h3>")
        elif tag == "pre":
            # The archived fourth-year edition embeds checked source as plain pre.
            yield False, _listing(_source(body))
        else:
            yield False, block[0]
    if markup[pos:].strip():
        raise ValueError(f"Unrecognized Verso content: {markup[pos:pos+100]}")
    if folding:
        yield False, "</details>"


def sections(path: Path, *, numbered: bool = True) -> list[str]:
    """Return the introduction followed by one fragment per numbered chapter.

    With numbered=False, retain unnumbered headings in one reading fragment.
    Links and images remain relative to the root of the Verso site.
    """
    article = _ARTICLE.search(path.read_text(encoding="utf-8"))
    if not article:
        raise ValueError(f"No Verso article in {path}")
    markup = article[1]
    result: list[list[str]] = [[]]
    pos = 0
    for container in _CONTAINER.finditer(markup):
        if markup[pos:container.start()].strip():
            raise ValueError(f"Unexpected Verso container in {path} at {pos}")
        pos = container.end()
        kind, body = container.groups()
        if kind == "code-box":
            chunks = _COMMAND.split(body)
            if len(chunks) < 2 or chunks[0].strip():
                raise ValueError(f"Unrecognized Verso code box in {path} at {pos}")
            for command in chunks[1:]:
                result[-1].append(_listing(_source(command)))
        else:
            for new_chapter, fragment in _documentation(body, numbered):
                if new_chapter:
                    result.append([])
                else:
                    result[-1].append(fragment)
    if markup[pos:].strip() or (len(result) == 1 and (numbered or not result[0])):
        raise ValueError(f"Incomplete Verso article in {path}")
    return ["\n".join(parts) for parts in result]
