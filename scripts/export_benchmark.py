"""Export EinsteinBench JSONL datasets and manifest directly from the Lean 4 corpus.

Python 3 standard library only. Produces two machine-checkable tracks:
  1. benchmark/einstein_proving_v1.6.0.jsonl  (670 targets: 661 Prop statements + 9 E=mc² theorems)
  2. benchmark/einstein_referee_v1.6.0.jsonl  (147 findings: 102 errata + 45 deviations)
  3. benchmark/manifest.json                  (counts, distributions, and SHA-256 checksums)

Usage:
    python3 scripts/export_benchmark.py          # write/refresh benchmark files
    python3 scripts/export_benchmark.py --check  # fail if committed files are out of date
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from collections import Counter
from pathlib import Path
from typing import Dict, List

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from corpus_parser import ROOT, load_corpus  # noqa: E402

BENCH_DIR = os.path.join(ROOT, "benchmark")


def _difficulty_bucket(amortized_loc: int) -> str:
    if amortized_loc <= 40:
        return "short"
    if amortized_loc <= 100:
        return "medium"
    if amortized_loc <= 250:
        return "long"
    return "very_long"


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def build_benchmark_artifacts(root: str = ROOT) -> Dict[str, str]:
    corpus = load_corpus(root)
    ver = corpus["version"]

    proving_rows: List[dict] = []
    for s in corpus["statements"]:
        is_prop = s["kind"] == "prop_statement"
        eval_imports = [s["statement_module"]] if is_prop else ["Mathlib"]
        proving_rows.append(
            {
                "id": s["id"],
                "track": "proving",
                "kind": s["kind"],
                "proof_isolated": is_prop,
                "paper_id": s["paper_id"],
                "paper_title": s["paper_title"],
                "year": s["year"],
                "namespace": s["namespace"],
                "leg": s["leg"],
                "statement_name": s["statement"],
                "statement_module": s["statement_module"],
                "statement_file": s["statement_file"],
                "statement_line": s["statement_line"],
                "statement_end_line": s["statement_end_line"],
                "eval_imports": eval_imports,
                "docstring": s["docstring"],
                "lean_statement": s["lean_code"],
                "reference_theorem": s["theorem"],
                "reference_proof_file": s["proof_file"],
                "reference_proof_line": s["proof_line"],
                "reference_theorem_loc": s["proof_loc"],
                "reference_proof_file_loc": s["proof_file_loc"],
                "reference_proof_file_statements": s["proof_file_statements"],
                "amortized_proof_loc": s["amortized_proof_loc"],
                "difficulty_bucket": _difficulty_bucket(s["amortized_proof_loc"]),
                "linked_findings": s["errata_ids"],
            }
        )

    referee_rows: List[dict] = []
    for f in corpus["findings"]:
        referee_rows.append(
            {
                "id": f["id"],
                "track": "referee",
                "paper_id": f["paper_id"],
                "paper_title": f["paper_title"],
                "year": f["year"],
                "namespace": f["namespace"],
                "code": f["code"],
                "location": f["location"],
                "category": f["category"],
                "kind": f["kind"],
                "gold_verdict": f["gold_verdict"],
                "finding": f["finding"],
                "effect": f["effect"],
                "stated_in_lean": f["stated_in_lean"],
                "has_refutation_witness": f["has_refutation_witness"],
                "lean_declarations": f["lean_decls"],
                "statement_ids": f["statement_ids"],
            }
        )

    proving_name = f"einstein_proving_v{ver}.jsonl"
    referee_name = f"einstein_referee_v{ver}.jsonl"

    proving_text = "\n".join(json.dumps(r, ensure_ascii=False) for r in proving_rows) + "\n"
    referee_text = "\n".join(json.dumps(r, ensure_ascii=False) for r in referee_rows) + "\n"

    diff_counts = dict(sorted(Counter(r["difficulty_bucket"] for r in proving_rows).items()))
    verdict_counts = dict(sorted(Counter(r["gold_verdict"] for r in referee_rows).items()))
    kind_counts = dict(sorted(Counter(r["kind"] for r in referee_rows).items()))

    toolchain = Path(root, "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = {
        "name": "EinsteinBench",
        "version": ver,
        "repo_url": corpus["repo_url"],
        "license": "Apache-2.0",
        "lean_toolchain": toolchain,
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "tracks": {
            "proving": {
                "file": proving_name,
                "count": len(proving_rows),
                "prop_statements_isolated": sum(1 for r in proving_rows if r["proof_isolated"]),
                "indexed_theorems": sum(1 for r in proving_rows if not r["proof_isolated"]),
                "difficulty_buckets": diff_counts,
                "sha256": _sha256(proving_text),
            },
            "referee": {
                "file": referee_name,
                "count": len(referee_rows),
                "errata": sum(1 for r in referee_rows if r["category"] == "erratum"),
                "deviations": sum(1 for r in referee_rows if r["category"] == "deviation"),
                "with_refutation_witness": sum(1 for r in referee_rows if r["has_refutation_witness"]),
                "stated_in_lean": sum(1 for r in referee_rows if r["stated_in_lean"]),
                "gold_verdicts": verdict_counts,
                "kinds": kind_counts,
                "sha256": _sha256(referee_text),
            },
        },
    }
    manifest_text = json.dumps(manifest, ensure_ascii=False, indent=2) + "\n"

    return {
        proving_name: proving_text,
        referee_name: referee_text,
        "manifest.json": manifest_text,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Export or check EinsteinBench JSONL files.")
    ap.add_argument("--out", default=BENCH_DIR, help="Output directory (default: benchmark/)")
    ap.add_argument("--check", action="store_true", help="Fail if files on disk differ from generated output")
    args = ap.parse_args()

    artifacts = build_benchmark_artifacts(ROOT)
    out = Path(args.out)

    if args.check:
        mismatches = []
        for fname, expected in artifacts.items():
            fpath = out / fname
            if not fpath.exists():
                mismatches.append(f"missing {fpath}")
            elif fpath.read_text(encoding="utf-8") != expected:
                mismatches.append(f"stale {fpath}")
        if mismatches:
            print("FAIL: EinsteinBench artifacts out of date:")
            for m in mismatches:
                print("  -", m)
            print("Run: python3 scripts/export_benchmark.py")
            sys.exit(1)
        manifest = json.loads(artifacts["manifest.json"])
        p = manifest["tracks"]["proving"]
        r = manifest["tracks"]["referee"]
        print(
            f"EinsteinBench v{manifest['version']} OK: "
            f"proving={p['count']} ({p['prop_statements_isolated']} strictly isolated), "
            f"referee={r['count']} ({r['errata']} errata, {r['deviations']} deviations)"
        )
        return

    out.mkdir(parents=True, exist_ok=True)
    for fname, content in artifacts.items():
        (out / fname).write_text(content, encoding="utf-8")

    manifest = json.loads(artifacts["manifest.json"])
    p = manifest["tracks"]["proving"]
    r = manifest["tracks"]["referee"]
    print(
        f"Wrote EinsteinBench v{manifest['version']} to {out}: "
        f"proving={p['count']} ({p['prop_statements_isolated']} isolated), "
        f"referee={r['count']} ({r['errata']} errata, {r['deviations']} deviations)"
    )


if __name__ == "__main__":
    main()
