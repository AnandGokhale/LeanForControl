#!/usr/bin/env python3
"""Check the mechanical conventions of `CONTRIBUTING.md` on Lean files.

Usage:
  python3 scripts/check_rules.py [--all] [--base REF] [FILE.lean ...]

Without file arguments, checks the `.lean` files changed relative to HEAD (working tree and
untracked files), or, with `--base REF`, the files changed between the merge base of REF and
HEAD (what a pull request against REF adds).  Only findings on added lines are reported, so old
code does not block new work; `--all` reports findings on every line.

Rules (the tag in brackets is printed with each finding):
  [conjunction] a statement with three or more `∧`-parts: split it
  [metric]      `∃ m : MetricSpace ...` or `.toUniformSpace` in a statement
  [at]          `@`-plumbing in a statement
  [texttt]      `\\texttt` (Lean names) in blueprint prose

Notes (printed, never fail the check):
  [private]     a `private` declaration: fine for a proof step, but a general fact belongs
                public, with a blueprint node

Line length is not checked here: the `longLine` linter fails `lake build --wfail` already.

Exit status 1 if any rule finding is reported.
"""

from __future__ import annotations

import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

DECL_START = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|example)\b"
)
BLUEPRINT = re.compile(r'blueprint\s+"([^"]+)"')
NOTES = {"private"}


@dataclass
class Finding:
    path: Path
    line: int
    tag: str
    msg: str

    def __str__(self) -> str:
        kind = "note" if self.tag in NOTES else "error"
        return f"{self.path}:{self.line}: {kind} [{self.tag}] {self.msg}"


@dataclass
class Decl:
    label: str
    attr: tuple[int, int]  # line range of the @[blueprint ...] attribute
    sig: tuple[int, int]  # line range of the signature, up to `:=` / `where`


def git(*args: str) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def changed_lean_files(base: str | None) -> list[Path]:
    if base is not None:
        files = git("diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD").splitlines()
    else:
        out = git("status", "--porcelain", "--untracked-files=all")
        files = [line[3:].strip().split(" -> ")[-1] for line in out.splitlines()]
    return [Path(f) for f in files if f.endswith(".lean") and Path(f).exists()]


def added_lines(path: Path, base: str | None) -> set[int] | None:
    """1-based line numbers added relative to the base, or None if the whole file is new."""
    if base is not None:
        new = git("diff", "--name-only", "--diff-filter=A", f"{base}...HEAD", "--", str(path))
        if new.strip():
            return None
        diff = git("diff", "-U0", f"{base}...HEAD", "--", str(path))
    else:
        tracked = subprocess.run(["git", "ls-files", "--error-unmatch", str(path)],
                                 capture_output=True).returncode == 0
        if not tracked:
            return None
        diff = git("diff", "-U0", "HEAD", "--", str(path))
    added: set[int] = set()
    for m in re.finditer(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", diff, re.MULTILINE):
        start, count = int(m.group(1)), int(m.group(2) or 1)
        added.update(range(start, start + count))
    return added


def top_assign(line: str) -> int:
    """Index of the first `:=` outside brackets (named arguments `(n := …)` are skipped), or -1."""
    depth = 0
    for i, ch in enumerate(line):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(depth - 1, 0)
        elif ch == ":" and line.startswith(":=", i) and depth == 0:
            return i
    return -1


def sig_ends(line: str) -> bool:
    """Whether a signature line ends the signature: a top-level `:=`, `where`, or a `|` arm."""
    return top_assign(line) >= 0 or bool(re.search(r"\bwhere\b|^\s*\|", line))


def parse_decls(lines: list[str]) -> list[Decl]:
    """Declarations carrying a `@[blueprint "label" …]` attribute."""
    decls = []
    for i, line in enumerate(lines):
        m = BLUEPRINT.search(line)
        if not m or "@[" not in line:
            continue
        # attribute block and signature
        k = i
        while k < len(lines) and not DECL_START.match(lines[k]):
            k += 1
        if k == len(lines):
            continue
        s = k
        while s < len(lines) and not sig_ends(lines[s]):
            s += 1
        decls.append(Decl(m.group(1), (i, k - 1), (k, min(s, len(lines) - 1))))
    return decls


def check(path: Path) -> list[Finding]:
    lines = path.read_text(encoding="utf-8").splitlines()
    decls = parse_decls(lines)
    found: list[Finding] = []

    def add(n: int, tag: str, msg: str) -> None:
        found.append(Finding(path, n + 1, tag, msg))

    for n, line in enumerate(lines):
        if re.match(r"^\s*private\s+(theorem|lemma|def|abbrev)\b", line):
            add(n, "private", "private declaration; a general fact belongs public, with a node")

    for d in decls:
        attr = "\n".join(lines[d.attr[0]:d.attr[1] + 1])
        sig = "\n".join(lines[d.sig[0]:d.sig[1] + 1])
        if "\\texttt" in attr:
            add(d.attr[0], "texttt", f"{d.label}: Lean names in blueprint prose")
        parts = sig.count("∧") + 1
        if parts >= 3:
            add(d.sig[0], "conjunction", f"{d.label}: statement has {parts} ∧-parts; split it")
        if re.search(r"∃\s*\w+\s*:\s*MetricSpace|\.toUniformSpace", sig):
            add(d.sig[0], "metric", f"{d.label}: existential metric; use a named type")
        if re.search(r"(?<![\w\[])@(?!\[)", sig):
            add(d.sig[0], "at", f"{d.label}: `@` plumbing in the statement")
    return found


def main(argv: list[str]) -> int:
    report_all = "--all" in argv
    base = None
    if "--base" in argv:
        i = argv.index("--base")
        base = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    args = [a for a in argv if a != "--all"]
    paths = [Path(a) for a in args] if args else changed_lean_files(base)
    findings = []
    for p in paths:
        new = None if report_all else added_lines(p, base)
        findings += [f for f in check(p) if new is None or f.line in new]
    for f in findings:
        print(f)
    errors = [f for f in findings if f.tag not in NOTES]
    print(f"{len(errors)} finding(s), {len(findings) - len(errors)} note(s) "
          f"in {len(paths)} file(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
