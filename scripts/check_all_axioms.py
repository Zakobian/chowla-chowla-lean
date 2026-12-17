#!/usr/bin/env python3
"""Audit `#print axioms` for every public theorem/lemma across all 16 modules
(plus `chowla_poisson_saddle_expansion`), failing with non-zero exit if any
declaration depends on any axiom outside `{propext, Classical.choice, Quot.sound}`.

Run from the repository root after `lake build`:
    python3 scripts/check_all_axioms.py
"""
from __future__ import annotations

import collections
import pathlib
import re
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

MODULES = [
    "ChowlaChowlaDiffIndep",
    "ChowlaSectorGevrey",
    "ChowlaHankelBorel",
    "ChowlaMultisummation",
    "ChowlaAmplitudeField",
    "ChowlaAnalyticUniqueness",
    "ChowlaPoissonSummation",
    "ChowlaGevreyField",
    "ChowlaGevreyLaplace",
    "ChowlaSaddleGeometry",
    "ChowlaMorseCharts",
    "ChowlaSaddleKernels",
    "ChowlaSaddleContour",
    "ChowlaPoissonSaddle",
    "ChowlaChowlaUnconditional",
    "ChowlaChowlaClassicalForm",
]


def discover_public_decls(src_dir: pathlib.Path) -> list[str]:
    decls: list[str] = []
    seen: set[str] = set()
    for mod in MODULES:
        path = src_dir / f"{mod}.lean"
        for line in path.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^(?:theorem|lemma)\s+([^\s:({\[]+)", line)
            if m:
                full = f"ChowlaChowla.{m.group(1)}"
                if full not in seen:
                    seen.add(full)
                    decls.append(full)
    builder = "ChowlaChowla.chowla_poisson_saddle_expansion"
    if builder not in seen:
        decls.append(builder)
    return decls


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    src_dir = repo_root / "src"
    decls = discover_public_decls(src_dir)
    if len(decls) != 288:
        print(f"ERROR: expected 288 public declarations, discovered {len(decls)}", file=sys.stderr)
        return 1

    lines = [f"import {mod}" for mod in MODULES]
    lines.append("")
    for d in decls:
        lines.append(f"#print axioms {d}")

    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=repo_root, delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = pathlib.Path(tf.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=repo_root,
            capture_output=True,
            text=True,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return proc.returncode

    # Parse multi-line `#print axioms` output
    text = proc.stdout
    pat_dep = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE | re.DOTALL)
    pat_none = re.compile(r"'([^']+)' does not depend on any axioms", re.MULTILINE)

    found: dict[str, tuple[str, ...]] = {}
    for m in pat_dep.finditer(text):
        name = m.group(1)
        axioms = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
        found[name] = axioms
    for m in pat_none.finditer(text):
        found[m.group(1)] = ()

    missing = [d for d in decls if d not in found]
    if missing:
        print(f"ERROR: missing axiom reports for {len(missing)} declarations: {missing[:5]}", file=sys.stderr)
        return 1

    bad = [(d, ax) for d, ax in found.items() if not set(ax).issubset(ALLOWED_AXIOMS)]
    if bad:
        print(f"ERROR: disallowed axioms detected: {bad[:5]}", file=sys.stderr)
        return 1

    counts = collections.Counter(found.values())
    print(f"PASS: audited {len(found)}/{len(decls)} public declarations; 0 disallowed axioms.")
    for ax_tuple, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
        label = ", ".join(ax_tuple) if ax_tuple else "(none)"
        print(f"  {n:3d}  [{label}]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
