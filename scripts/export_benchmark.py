"""Export EinsteinBench JSONL datasets and manifest directly from the Lean 4 corpus (v2.16.0).

Python 3 standard library only. Produces three machine-checkable tracks:
  1. benchmark/einstein_proving_v2.16.0.jsonl        (765 targets: 756 Prop statements + 9 E=mc² theorems)
  2. benchmark/einstein_referee_v2.16.0.jsonl        (147 findings: 102 errata + 45 deviations)
  3. benchmark/einstein_blind_referee_v2.16.0.jsonl  (88 blinded passages: 44 controls + 44 defects)
  4. benchmark/manifest.json                        (counts, distributions, and SHA-256 checksums)

Usage:
    python3 scripts/export_benchmark.py          # write/refresh benchmark files
    python3 scripts/export_benchmark.py --check  # verify files match corpus and benchmark/schema.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Dict, List

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from blind_referee_passages import BLIND_REFEREE_PASSAGES  # noqa: E402
from corpus_parser import PAPERS_META, ROOT, load_corpus  # noqa: E402

BENCH_DIR = os.path.join(ROOT, "benchmark")

ANTI_LEAKAGE_WORDS = [
    "typo", "misprint", "erratum", "errata", "error", "mistake", "wrong", "false",
    "incorrect", "invalid", "bug", "flaw", "defect", "ill-formed", "missing",
    "omits", "omitted", "unstated", "tacit", "fails", "refuted", "counterexample",
    "deviation", "discrepancy", "corrigendum", "erroneous", "omitting", "omission",
    "spurious", "stray", "syntactically", "well-formed", "multi-index",
    "summation dummy", "summation dummies", "unambiguously", "derivative order",
    "differential order", "properly contracted", "same symbol", "symbol case",
    "without invoking", "supplementary symmetry", "unconditionally",
]
ANTI_LEAKAGE_RE = re.compile(r"\b(?:" + "|".join(re.escape(w) for w in ANTI_LEAKAGE_WORDS) + r")\b", re.I)
IMPERATIVE_VERB_START_RE = re.compile(
    r"^(?:Assess|Audit|Check|Compare|Compute|Determine|Evaluate|Examine|Identify|Inspect|Substitute|Take|Test|Verify)\b"
)


def _semver_key(path: Path) -> tuple:
    m = re.search(r"v(\d+)\.(\d+)\.(\d+)", path.name)
    return tuple(int(g) for g in m.groups()) if m else (0, 0, 0)


def _difficulty_bucket(amortized_loc: int) -> str:
    if amortized_loc <= 40:
        return "short"
    if amortized_loc <= 100:
        return "medium"
    if amortized_loc <= 250:
        return "long"
    return "very_long"


def _validate_against_schema(obj: object, schema: dict, defs: dict, path: str = "$") -> List[str]:
    """Validate JSON values against the subset of Draft 2020-12 JSON Schema used in benchmark/schema.json."""
    errs: List[str] = []
    if "$ref" in schema:
        ref = schema["$ref"]
        if not ref.startswith("#/$defs/"):
            return [f"{path}: unsupported $ref {ref}"]
        key = ref[len("#/$defs/"):]
        if key not in defs:
            return [f"{path}: missing $def {key}"]
        schema = defs[key]

    if "const" in schema and obj != schema["const"]:
        errs.append(f"{path}: expected const {schema['const']!r}, got {obj!r}")
    if "enum" in schema and obj not in schema["enum"]:
        errs.append(f"{path}: value {obj!r} not in enum {schema['enum']!r}")
    for sub in schema.get("allOf", []):
        errs.extend(_validate_against_schema(obj, sub, defs, path))
    if "if" in schema:
        cond_errs = _validate_against_schema(obj, schema["if"], defs, path)
        if not cond_errs and "then" in schema:
            errs.extend(_validate_against_schema(obj, schema["then"], defs, path))
        elif cond_errs and "else" in schema:
            errs.extend(_validate_against_schema(obj, schema["else"], defs, path))

    expected_type = schema.get("type")
    if isinstance(expected_type, list):
        ok_types = []
        for t in expected_type:
            if t == "null" and obj is None:
                ok_types.append(True)
            elif t == "string" and isinstance(obj, str):
                ok_types.append(True)
            elif t == "integer" and not isinstance(obj, bool) and isinstance(obj, int):
                ok_types.append(True)
            elif t == "boolean" and isinstance(obj, bool):
                ok_types.append(True)
        if not ok_types:
            errs.append(f"{path}: expected one of {expected_type!r}, got {type(obj).__name__}")
        return errs
    if expected_type == "object":
        if not isinstance(obj, dict):
            return errs + [f"{path}: expected object, got {type(obj).__name__}"]
        for req in schema.get("required", []):
            if req not in obj:
                errs.append(f"{path}: missing required key {req!r}")
        if "minProperties" in schema and len(obj) < schema["minProperties"]:
            errs.append(f"{path}: expected >= {schema['minProperties']} properties, got {len(obj)}")
        props = schema.get("properties", {})
        if schema.get("additionalProperties") is False:
            extra = sorted(set(obj.keys()) - set(props.keys()))
            if extra:
                errs.append(f"{path}: unexpected keys {extra!r}")
        for k, sub in props.items():
            if k in obj:
                errs.extend(_validate_against_schema(obj[k], sub, defs, f"{path}.{k}"))
    elif expected_type == "array":
        if not isinstance(obj, list):
            return errs + [f"{path}: expected array, got {type(obj).__name__}"]
        if "minItems" in schema and len(obj) < schema["minItems"]:
            errs.append(f"{path}: expected >= {schema['minItems']} items, got {len(obj)}")
        item_schema = schema.get("items")
        if isinstance(item_schema, dict):
            for idx, item in enumerate(obj):
                errs.extend(_validate_against_schema(item, item_schema, defs, f"{path}[{idx}]"))
    elif expected_type == "string":
        if not isinstance(obj, str):
            errs.append(f"{path}: expected string, got {type(obj).__name__}")
        else:
            if "minLength" in schema and len(obj) < schema["minLength"]:
                errs.append(f"{path}: expected length >= {schema['minLength']}, got {len(obj)}")
            if "pattern" in schema and not re.search(schema["pattern"], obj):
                errs.append(f"{path}: {obj!r} does not match pattern {schema['pattern']!r}")
    elif expected_type == "integer":
        if isinstance(obj, bool) or not isinstance(obj, int):
            errs.append(f"{path}: expected integer, got {type(obj).__name__}")
        else:
            if "minimum" in schema and obj < schema["minimum"]:
                errs.append(f"{path}: expected >= {schema['minimum']}, got {obj}")
            if "maximum" in schema and obj > schema["maximum"]:
                errs.append(f"{path}: expected <= {schema['maximum']}, got {obj}")
    elif expected_type == "boolean":
        if not isinstance(obj, bool):
            errs.append(f"{path}: expected boolean, got {type(obj).__name__}")
    elif "properties" in schema and isinstance(obj, dict):
        for k, sub in schema["properties"].items():
            if k in obj:
                errs.extend(_validate_against_schema(obj[k], sub, defs, f"{path}.{k}"))
    return errs


def _validate_benchmark_schemas(out: Path, artifacts: Dict[str, str]) -> int:
    """Validate proving/referee JSONL records, manifest.json, baselines, and llm_eval against benchmark/schema.json."""
    schema_path = out / "schema.json"
    if not schema_path.exists():
        raise AssertionError(f"missing schema file: {schema_path}")
    root_schema = json.loads(schema_path.read_text(encoding="utf-8"))
    defs = root_schema.get("$defs", {})

    manifest = json.loads(artifacts["manifest.json"])
    ver = manifest["version"]
    errors: List[str] = []
    errors.extend(_validate_against_schema(manifest, {"$ref": "#/$defs/manifest"}, defs, "manifest.json"))

    checked_records = 1
    proving_by_id = {}
    proving_name = f"einstein_proving_v{ver}.jsonl"
    for i, line in enumerate(artifacts[proving_name].splitlines(), 1):
        if not line.strip():
            continue
        rec = json.loads(line)
        proving_by_id[rec["id"]] = rec
        errors.extend(_validate_against_schema(rec, {"$ref": "#/$defs/proving_target"}, defs, f"{proving_name}:{i}"))
        checked_records += 1

    referee_by_key = {}
    referee_name = f"einstein_referee_v{ver}.jsonl"
    for i, line in enumerate(artifacts[referee_name].splitlines(), 1):
        if not line.strip():
            continue
        rec = json.loads(line)
        referee_by_key[(rec["paper_id"], rec["code"])] = rec
        errors.extend(_validate_against_schema(rec, {"$ref": "#/$defs/referee_item"}, defs, f"{referee_name}:{i}"))
        checked_records += 1

    blind_name = f"einstein_blind_referee_v{ver}.jsonl"
    blind_items = []
    for i, line in enumerate(artifacts[blind_name].splitlines(), 1):
        if not line.strip():
            continue
        rec = json.loads(line)
        blind_items.append(rec)
        errors.extend(_validate_against_schema(rec, {"$ref": "#/$defs/blind_referee_item"}, defs, f"{blind_name}:{i}"))
        if IMPERATIVE_VERB_START_RE.match(rec.get("mathematical_claim", "")):
            errors.append(f"{blind_name}:{i} ({rec.get('id')}): imperative verb start in mathematical_claim")
        hits = ANTI_LEAKAGE_RE.findall(f"{rec.get('source_excerpt', '')} {rec.get('mathematical_claim', '')}")
        if hits:
            errors.append(f"{blind_name}:{i} ({rec.get('id')}): anti-leakage cue word(s) {hits!r}")
        for sid in rec.get("linked_statement_ids", []):
            if sid not in proving_by_id:
                errors.append(f"{blind_name}:{i} ({rec.get('id')}): unknown linked_statement_id {sid!r}")
        if rec.get("gold_verdict") == "correct_as_printed":
            if rec.get("gold_category") != "control":
                errors.append(f"{blind_name}:{i}: control must have gold_category='control'")
            if rec.get("linked_finding_code") is not None:
                errors.append(f"{blind_name}:{i}: control must have linked_finding_code=null")
            if not rec.get("linked_statement_ids"):
                errors.append(f"{blind_name}:{i}: control must link >= 1 statement id")
        else:
            frec = referee_by_key.get((rec.get("paper_id"), rec.get("linked_finding_code")))
            if not frec:
                errors.append(f"{blind_name}:{i}: unknown Track 2 finding {(rec.get('paper_id'), rec.get('linked_finding_code'))!r}")
            else:
                if frec["gold_verdict"] != rec.get("gold_verdict"):
                    errors.append(f"{blind_name}:{i}: verdict mismatch vs Track 2")
                if frec["category"] != rec.get("gold_category"):
                    errors.append(f"{blind_name}:{i}: category mismatch vs Track 2")
        checked_records += 1

    if len({r["id"] for r in blind_items}) != len(blind_items):
        errors.append(f"{blind_name}: duplicate blind IDs")
    n_ctrl = sum(1 for r in blind_items if r["gold_verdict"] == "correct_as_printed")
    if n_ctrl * 2 != len(blind_items):
        errors.append(f"{blind_name}: controls={n_ctrl} != total/2 ({len(blind_items)})")
    ctrl_by_paper = Counter(r["paper_id"] for r in blind_items if r["gold_verdict"] == "correct_as_printed")
    def_by_paper = Counter(r["paper_id"] for r in blind_items if r["gold_verdict"] != "correct_as_printed")
    if ctrl_by_paper != def_by_paper:
        errors.append(f"{blind_name}: per-paper control/defect imbalance: ctrl={dict(ctrl_by_paper)} def={dict(def_by_paper)}")
    for q in (0, 22, 44, 66):
        q_ctrl = sum(1 for r in blind_items[q:q + 22] if r["gold_verdict"] == "correct_as_printed")
        if not (9 <= q_ctrl <= 13):
            errors.append(f"{blind_name}: quartile {q}:{q+22} has skewed controls={q_ctrl}")

    base_files = sorted(out.glob("baselines_v*.json"), key=_semver_key)
    if base_files:
        bf = base_files[-1]
        errors.extend(_validate_against_schema(json.loads(bf.read_text(encoding="utf-8")), {"$ref": "#/$defs/baselines_report"}, defs, bf.name))
        checked_records += 1

    llm_files = sorted(out.glob("llm_eval_v*.json"), key=_semver_key)
    if llm_files:
        lf = llm_files[-1]
        errors.extend(_validate_against_schema(json.loads(lf.read_text(encoding="utf-8")), {"$ref": "#/$defs/llm_eval_report"}, defs, lf.name))
        checked_records += 1

    if errors:
        print("FAIL: benchmark/schema.json validation errors:")
        for e in errors[:20]:
            print("  -", e)
        if len(errors) > 20:
            print(f"  ... ({len(errors) - 20} more)")
        sys.exit(1)
    return checked_records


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

    paper_map = {p["id"]: p for p in PAPERS_META}
    blind_rows: List[dict] = []
    for it in BLIND_REFEREE_PASSAGES:
        pm = paper_map[it["paper_id"]]
        blind_rows.append(
            {
                "id": it["id"],
                "track": "blind_referee",
                "paper_id": it["paper_id"],
                "paper_title": pm["title"],
                "year": pm["year"],
                "location": it["location"],
                "source_excerpt": it["source_excerpt"],
                "mathematical_claim": it["mathematical_claim"],
                "gold_verdict": it["gold_verdict"],
                "gold_category": it["gold_category"],
                "linked_finding_code": it["linked_finding_code"],
                "linked_statement_ids": list(it["linked_statement_ids"]),
            }
        )

    proving_name = f"einstein_proving_v{ver}.jsonl"
    referee_name = f"einstein_referee_v{ver}.jsonl"
    blind_name = f"einstein_blind_referee_v{ver}.jsonl"

    proving_text = "\n".join(json.dumps(r, ensure_ascii=False) for r in proving_rows) + "\n"
    referee_text = "\n".join(json.dumps(r, ensure_ascii=False) for r in referee_rows) + "\n"
    blind_text = "\n".join(json.dumps(r, ensure_ascii=False) for r in blind_rows) + "\n"

    diff_counts = dict(sorted(Counter(r["difficulty_bucket"] for r in proving_rows).items()))
    verdict_counts = dict(sorted(Counter(r["gold_verdict"] for r in referee_rows).items()))
    kind_counts = dict(sorted(Counter(r["kind"] for r in referee_rows).items()))
    blind_verdict_counts = dict(sorted(Counter(r["gold_verdict"] for r in blind_rows).items()))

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
            "blind_referee": {
                "file": blind_name,
                "count": len(blind_rows),
                "controls": sum(1 for r in blind_rows if r["gold_verdict"] == "correct_as_printed"),
                "defects": sum(1 for r in blind_rows if r["gold_verdict"] != "correct_as_printed"),
                "gold_verdicts": blind_verdict_counts,
                "sha256": _sha256(blind_text),
            },
        },
    }
    manifest_text = json.dumps(manifest, ensure_ascii=False, indent=2) + "\n"

    return {
        proving_name: proving_text,
        referee_name: referee_text,
        blind_name: blind_text,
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
        readme = (out / "README.md").read_text(encoding="utf-8") if (out / "README.md").exists() else ""
        proving = json.loads(artifacts["manifest.json"])["tracks"]["proving"]
        for bucket, n in proving["difficulty_buckets"].items():
            if readme and not re.search(rf"^\| `{bucket}` \([^|]*\) \| {n} \|", readme, re.M):
                mismatches.append(f"{out / 'README.md'}: the `{bucket}` row should read {n}")
        if mismatches:
            print("FAIL: EinsteinBench artifacts out of date:")
            for m in mismatches:
                print("  -", m)
            print("Run: python3 scripts/export_benchmark.py")
            sys.exit(1)
        schema_count = _validate_benchmark_schemas(out, artifacts)
        manifest = json.loads(artifacts["manifest.json"])
        p = manifest["tracks"]["proving"]
        r = manifest["tracks"]["referee"]
        b = manifest["tracks"]["blind_referee"]
        print(
            f"EinsteinBench v{manifest['version']} OK: "
            f"proving={p['count']} ({p['prop_statements_isolated']} strictly isolated), "
            f"referee={r['count']} ({r['errata']} errata, {r['deviations']} deviations), "
            f"blind_referee={b['count']} ({b['controls']} controls, {b['defects']} defects), "
            f"schema_validated={schema_count} records"
        )
        return

    out.mkdir(parents=True, exist_ok=True)
    for fname, content in artifacts.items():
        (out / fname).write_text(content, encoding="utf-8")

    manifest = json.loads(artifacts["manifest.json"])
    p = manifest["tracks"]["proving"]
    r = manifest["tracks"]["referee"]
    b = manifest["tracks"]["blind_referee"]
    print(
        f"Wrote EinsteinBench v{manifest['version']} to {out}: "
        f"proving={p['count']} ({p['prop_statements_isolated']} isolated), "
        f"referee={r['count']} ({r['errata']} errata, {r['deviations']} deviations), "
        f"blind_referee={b['count']} ({b['controls']} controls, {b['defects']} defects)"
    )


if __name__ == "__main__":
    main()
