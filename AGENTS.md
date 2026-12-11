# Instructions for coding agents

ControlLib is a Lean 4 + Mathlib library for control theory. `CONTRIBUTING.md` explains the
reasons behind each rule below; read it when a rule is unclear.

## Before writing a declaration

- Search Mathlib and this library first (`exact?`, Loogle, LeanSearch, `grep -rn` over
  `ControlLib/`). Use what exists; never restate a Mathlib lemma under a new name.
- Put the result in the existing file for its concept. Definitions go in `Defs*.lean` files;
  general mathematics goes in `ControlLib/Analysis/` or `ControlLib/MatrixAlgebra/`.
- Every file is a Lean module: `module`, imports (`public import` if statements need it),
  module docstring, `@[expose] public section`.

## Writing statements

- State the most general result the proof gives. Delete every unused hypothesis; never
  silence the unused-variable linter with `_`.
- One fact per declaration: split a statement with three or more `∧`-parts.
- No `@` in statements, no `\texttt` in blueprint prose.
- Write numeric binders with their type: `∃ c > (0 : ℝ), …`. If `c` only appears as a
  scalar in `c • x`, Lean otherwise elaborates `c` as `ℕ`.
- Never change the statement of an existing public declaration without saying so in the
  PR description, with its callers updated in the same change.

## Documentation

- Every public declaration gets a docstring and a `@[blueprint "label" …]` node, plus an
  `\inputleannode{label}` line in `blueprint/src/content.tex`.
- Labels: `ctds:<kind>:<name>` only for a numbered item of Bullo's *Contraction Theory for
  Dynamical Systems*; `thm:` / `lem:` / `def:` / `cor:` for everything else.
- Results from a textbook end their docstring and blueprint statement with
  `Reference: <Author>, *<Title>* (<edition>), <item>.` Prose never mentions the book;
  supporting lemmas carry no book reference.

## Editing

- Edit Lean files site by site. Never run `sed`, regex replacements or other bulk
  rewrites over Lean source.
- When several agents work in parallel, give each its own file; two agents never edit or
  build the same file at once.
- No `sorry`, no `admit`, no new `axiom` without the justification `CONTRIBUTING.md` asks for.

## Before opening a PR

```bash
lake build --wfail                                # any warning fails CI
lake exe mk_all                                   # ControlLib.lean lists every file
python3 scripts/check_rules.py --base origin/main # conventions, on the lines you added
python3 scripts/check_blueprint_labels.py         # no dangling or duplicate labels
```

Then fill in `.github/pull_request_template.md`.
