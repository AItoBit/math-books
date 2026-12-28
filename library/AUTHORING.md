# Start a mathematics book

[Browse the library](README.md) · [Inspect the starter files](template/)

A topic gives readers a place to start. A proposal describes one possible book. A published edition has a Lean module, a PDF, a reader and an EPUB. Keep these three records separate even when their titles match.

## Open a draft

From the repository root, run the following command. It also works in the extracted directory kit with Python 3.9 or later.

```sh
python library/start.py E05
```

For a curriculum subject use its code, for example `python library/start.py A1`. Each command prints the destination. A second run refuses to replace an existing draft. The example files illustrate a lesson on left inverses. Replace them together when you write your own lesson. The files inside `draft/` belong to the author.

| Location in the draft | What to put there |
| --- | --- |
| `book.toml` | Code, title, language and working status |
| `chapters/` | English lessons in reading order, with definitions and arguments |
| `proofs/` | Executable Lean 4 and Verso source for each chapter |
| `figures/` | Diagrams, captions, alt text and editable sources |
| `exercises/` | Numbered questions with hints |
| `solutions/` | Full arguments and Lean declaration names |
| `print/` | Print sources and page checks |

Check the starter proof with `lean proofs/Chapter01.lean` from the draft directory using Lean 4.36.0. If you use Mathlib in a manuscript, run the corresponding `lake env lean` command in its pinned project. A draft lives outside the published module list.

## Prepare a release in AItoBit/math-books

1. Check the order of definitions, quantifiers, boundary cases and units. Give every result an English statement and argument. Match every exercise to a hint, solution and declaration. Record any limitations.
2. Integrate the reviewed material into the final module under `MathBooks/`. Register it in `MathBooks.lean`. Keep the authoritative proof in one place. Replay proofs, inspect axiom dependencies and remove unfinished steps.
3. For a degree book, export the reviewed PDF to its actual `Year N/Semester M/` directory. Register the README entry, reader cover, chapter map and build metadata. Add one module row in `curriculum/library.csv`. Keep previous public paths stable. The PDF and Lean module stay in their canonical locations.
4. For school, graduate and research books, first extend the degree-specific publisher with explicit level and edition paths as described in [the publishing notes](https://github.com/AItoBit/math-books/tree/main/curriculum#connect-a-finished-book). All six levels can accept draft manuscripts now.
5. Run the checks below from the full repository. Inspect all four formats and the chapter links. Submit the changes in one pull request. The main branch publishes the built site through GitHub Pages.

```sh
python tools/book_folders.py --write
python tools/book_folders.py --check
python tools/test_curriculum.py
python tools/build.py
```

## Maintain the directory

Edit the CSV files in `curriculum/` to change a title, prerequisite, reading path or proposal. Level and subject names form the path. The last component is the permanent code, so retitling a book preserves its links. Review any directory moves separately when changing a level. The generator updates marked README files only, never removes old paths and leaves authored drafts alone. Keep other notes in separate files. The [catalogue attribution](ATTRIBUTION.md) applies to the adapted metadata.
