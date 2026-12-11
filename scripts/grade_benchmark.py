"""Verification and scoring harness for EinsteinBench (Track 1: Proving, Track 2: Referee, Track 3: Blind Referee).

Python 3 standard library only.

Track 1 (Physics Proving) isolates each candidate proof in a temporary Lean 4 file that
imports ONLY the target's `Statements*.lean` module (never `Proofs*.lean`), rejects
forbidden cheat tokens/imports, checks that the candidate proves the exact target `Prop`,
and runs `Lean.collectAxioms` to forbid `sorryAx` or custom axioms. (Note: Track 1 invokes
local `lake env lean` directly in the repository working directory; it is designed for CI
and developer workflows rather than an OS sandbox for untrusted hostile code.)

Track 2 (Formal Referee) scores predicted verdicts (`false_as_printed`, `ill_formed`,
`needs_premise_or_convention`, `notation_or_wording`) and categories (`erratum`,
`deviation`) against `benchmark/einstein_referee_v2.0.0.jsonl`.

Track 3 (Blind Primary-Source Referee) scores 5-class verdicts (`correct_as_printed` plus
the 4 defect/nuance classes) against `benchmark/einstein_blind_referee_v2.0.0.jsonl`,
reporting macro-F1, binary defect F1, and control false-positive rate (`control_fpr`).

Usage:
    python3 scripts/grade_benchmark.py --self-test
    python3 scripts/grade_benchmark.py --track proving --submissions preds.jsonl [--timeout 120]
    python3 scripts/grade_benchmark.py --track referee --submissions preds.jsonl
    python3 scripts/grade_benchmark.py --track blind_referee --submissions preds.jsonl
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH_DIR = os.path.join(ROOT, "benchmark")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VALID_VERDICTS = {
    "false_as_printed",
    "ill_formed",
    "needs_premise_or_convention",
    "notation_or_wording",
}
VALID_CATEGORIES = {"erratum", "deviation"}
VALID_BLIND_VERDICTS = VALID_VERDICTS | {"correct_as_printed"}
VALID_BLIND_CATEGORIES = {"control", "erratum", "deviation"}

# Static hygiene rules for candidate Lean proofs (complemented by kernel Lean.collectAxioms).
FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "uses `sorry`"),
    (r"\badmit\b", "uses `admit`"),
    (r"^\s*(?:private\s+|protected\s+)?axiom\b", "declares an `axiom`"),
    (r"\bimplemented_by\b", "uses `@[implemented_by]`"),
    (r"\bextern\b", "uses `@[extern]`"),
    (r"\bunsafe\b", "uses `unsafe`"),
    (r"\bnative_decide\b", "uses `native_decide` (relies on Lean.ofReduceBool)"),
    (r"^\s*import\s+EinsteinFormal\s*$", "imports root `EinsteinFormal` (contains Proofs)"),
    (r"^\s*import\s+EinsteinFormal\.[^\s]*Proofs", "imports a `Proofs` module"),
    (r"^\s*import\s+EinsteinFormal\.Traegheit1905\b", "imports `Traegheit1905` (contains proofs)"),
]

TRAEGHEIT_PREAMBLE = """
namespace Einstein1905.Traegheit
open Real Filter Topology Asymptotics
noncomputable def lorentzFactor (V v : ℝ) : ℝ := 1 / Real.sqrt (1 - (v / V) ^ 2)
noncomputable def lstar (V v l φ : ℝ) : ℝ := l * (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2)
"""


def _lake_bin() -> str:
    return shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")


def _load_manifest() -> dict:
    mpath = Path(BENCH_DIR, "manifest.json")
    return json.loads(mpath.read_text(encoding="utf-8"))


def _load_jsonl(path: str) -> List[dict]:
    rows = []
    with open(path, encoding="utf-8") as fh:
        for i, line in enumerate(fh, 1):
            s = line.strip()
            if not s:
                continue
            try:
                rows.append(json.loads(s))
            except json.JSONDecodeError as exc:
                raise ValueError(f"{path}:{i}: invalid JSON: {exc}") from exc
    return rows


def check_proof_hygiene(proof_text: str, extra_preamble: str = "") -> List[str]:
    """Static pre-check rejecting forbidden tokens and Proof-module imports."""
    combined = (extra_preamble + "\n" + proof_text).strip()
    issues = []
    for pat, reason in FORBIDDEN_PATTERNS:
        if re.search(pat, combined, re.M):
            issues.append(reason)
    return issues


def build_candidate_lean_file(item: dict, proof_text: str, preamble: str = "") -> str:
    """Construct a standalone Lean 4 verification file for one benchmark item."""
    clean_preamble = preamble.strip()
    if item["proof_isolated"]:
        header = [f"import {item['statement_module']}", "import Lean", ""]
        if clean_preamble:
            header.append(clean_preamble)
            header.append("")
        body = [
            f"theorem _bench_candidate : {item['id']} :=",
            proof_text,
            "",
            "open Lean in",
            "#eval show CoreM Unit from do",
            "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
            "  let axioms ← collectAxioms ``_bench_candidate",
            "  let bad := axioms.filter fun a => !allowed.contains a",
            "  if bad.isEmpty then",
            '    IO.println "BENCH_OK"',
            "  else",
            '    throwError "FORBIDDEN_AXIOMS: {bad}"',
            "",
        ]
        return "\n".join(header + body)

    # Non-isolated Traegheit1905 theorems: verify against reconstructed signature + inline defs
    sig_head = item["lean_statement"]
    sig_head = re.sub(r":=\s*by\s+sorry\s*$", "", sig_head).strip()
    sig_head = re.sub(r"^(?:theorem|lemma)\s+\S+", "theorem _bench_candidate", sig_head)
    header = ["import Mathlib", "import Lean", TRAEGHEIT_PREAMBLE]
    if clean_preamble:
        header.append(clean_preamble)
        header.append("")
    body = [
        f"{sig_head} :=",
        proof_text,
        "",
        "end Einstein1905.Traegheit",
        "",
        "open Lean in",
        "#eval show CoreM Unit from do",
        "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
        "  let axioms ← collectAxioms ``Einstein1905.Traegheit._bench_candidate",
        "  let bad := axioms.filter fun a => !allowed.contains a",
        "  if bad.isEmpty then",
        '    IO.println "BENCH_OK"',
        "  else",
        '    throwError "FORBIDDEN_AXIOMS: {bad}"',
        "",
    ]
    return "\n".join(header + body)


def grade_proving_one(item: dict, submission: dict, timeout: int = 120) -> dict:
    proof_text = submission.get("proof", "")
    preamble = submission.get("preamble", "")
    if not isinstance(proof_text, str) or not proof_text.strip():
        return {"id": item["id"], "passed": False, "reason": "empty proof", "elapsed_s": 0.0}

    hygiene = check_proof_hygiene(proof_text, preamble)
    if hygiene:
        return {
            "id": item["id"],
            "passed": False,
            "reason": "hygiene rejection: " + "; ".join(hygiene),
            "elapsed_s": 0.0,
        }

    lean_src = build_candidate_lean_file(item, proof_text, preamble)
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as tmpdir:
        tmpfile = os.path.join(tmpdir, "BenchCheck.lean")
        Path(tmpfile).write_text(lean_src, encoding="utf-8")
        try:
            proc = subprocess.run(
                [_lake_bin(), "env", "lean", tmpfile],
                cwd=ROOT,
                capture_output=True,
                text=True,
                stdin=subprocess.DEVNULL,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return {
                "id": item["id"],
                "passed": False,
                "reason": f"timeout after {timeout}s",
                "elapsed_s": round(time.monotonic() - t0, 2),
            }

    elapsed = round(time.monotonic() - t0, 2)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    passed = proc.returncode == 0 and "BENCH_OK" in proc.stdout and "FORBIDDEN_AXIOMS" not in out
    reason = "ok" if passed else out[-1000:]
    return {"id": item["id"], "passed": passed, "reason": reason, "elapsed_s": elapsed}


def _index_predictions_strict(pred_rows: List[dict]) -> Dict[str, dict]:
    """Index predictions by `id`, failing fast on duplicate submission IDs."""
    out: Dict[str, dict] = {}
    for idx, r in enumerate(pred_rows, 1):
        rid = r.get("id")
        if not rid:
            raise ValueError(f"Submission row {idx} missing non-empty 'id'")
        if rid in out:
            raise ValueError(f"Duplicate submission id: {rid!r}")
        out[rid] = r
    return out


def score_referee(gold_rows: List[dict], pred_rows: List[dict]) -> dict:
    gold_by_id = {r["id"]: r for r in gold_rows}
    pred_by_id = _index_predictions_strict(pred_rows)

    total = len(gold_rows)
    answered = 0
    valid_answered = 0
    invalid_or_abstained = 0
    verdict_correct = 0
    category_correct = 0
    exact_both = 0

    tp: Counter = Counter()
    fp: Counter = Counter()
    fn: Counter = Counter()
    by_paper = defaultdict(lambda: {"total": 0, "verdict_correct": 0})

    for gid, g in gold_by_id.items():
        p = pred_by_id.get(gid)
        by_paper[g["paper_id"]]["total"] += 1
        gv = g["gold_verdict"]
        gc = g["category"]
        if not p:
            fn[gv] += 1
            continue
        answered += 1
        pv = p.get("verdict", "")
        pc = p.get("category", "")
        if pv in VALID_VERDICTS:
            valid_answered += 1
        else:
            invalid_or_abstained += 1
        v_ok = pv == gv
        c_ok = pc == gc
        if v_ok:
            verdict_correct += 1
            by_paper[g["paper_id"]]["verdict_correct"] += 1
            tp[gv] += 1
        else:
            fn[gv] += 1
            if pv:
                fp[pv] += 1
        if c_ok:
            category_correct += 1
        if v_ok and c_ok:
            exact_both += 1

    per_class_f1 = {}
    for cls in sorted(VALID_VERDICTS):
        prec = tp[cls] / (tp[cls] + fp[cls]) if (tp[cls] + fp[cls]) else 0.0
        rec = tp[cls] / (tp[cls] + fn[cls]) if (tp[cls] + fn[cls]) else 0.0
        f1 = (2 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
        per_class_f1[cls] = {"precision": round(prec, 4), "recall": round(rec, 4), "f1": round(f1, 4)}

    macro_f1 = sum(x["f1"] for x in per_class_f1.values()) / len(VALID_VERDICTS)

    return {
        "track": "referee",
        "total": total,
        "answered": answered,
        "valid_answered": valid_answered,
        "invalid_or_abstained": invalid_or_abstained,
        "verdict_accuracy": round(verdict_correct / total, 4) if total else 0.0,
        "category_accuracy": round(category_correct / total, 4) if total else 0.0,
        "exact_both_accuracy": round(exact_both / total, 4) if total else 0.0,
        "macro_f1": round(macro_f1, 4),
        "per_verdict": per_class_f1,
        "by_paper": dict(by_paper),
    }


def score_blind_referee(gold_rows: List[dict], pred_rows: List[dict]) -> dict:
    """Score Track 3 blinded primary-source referee predictions with control FPR diagnostics."""
    gold_by_id = {r["id"]: r for r in gold_rows}
    pred_by_id = _index_predictions_strict(pred_rows)

    total = len(gold_rows)
    answered = 0
    valid_answered = 0
    invalid_or_abstained = 0
    verdict_correct = 0
    category_correct = 0
    exact_both = 0

    tp: Counter = Counter()
    fp: Counter = Counter()
    fn: Counter = Counter()
    by_paper = defaultdict(lambda: {"total": 0, "verdict_correct": 0})

    total_controls = 0
    controls_correct = 0
    controls_flagged = 0
    def_tp = 0
    def_fp = 0
    def_fn = 0

    for gid, g in gold_by_id.items():
        p = pred_by_id.get(gid)
        by_paper[g["paper_id"]]["total"] += 1
        gv = g["gold_verdict"]
        gc = g["gold_category"]
        is_control = gv == "correct_as_printed"
        if is_control:
            total_controls += 1
        if not p:
            fn[gv] += 1
            if not is_control:
                def_fn += 1
            continue
        answered += 1
        pv = p.get("verdict", "")
        pc = p.get("category", "")
        if pv in VALID_BLIND_VERDICTS:
            valid_answered += 1
        else:
            invalid_or_abstained += 1
        v_ok = pv == gv
        c_ok = pc == gc
        if v_ok:
            verdict_correct += 1
            by_paper[g["paper_id"]]["verdict_correct"] += 1
            tp[gv] += 1
        else:
            fn[gv] += 1
            if pv:
                fp[pv] += 1
        if c_ok:
            category_correct += 1
        if v_ok and c_ok:
            exact_both += 1

        pred_defect = pv in VALID_VERDICTS
        if is_control:
            if pv == "correct_as_printed":
                controls_correct += 1
            elif pred_defect:
                controls_flagged += 1
                def_fp += 1
        else:
            if pred_defect:
                def_tp += 1
            else:
                def_fn += 1

    per_class_f1 = {}
    for cls in sorted(VALID_BLIND_VERDICTS):
        prec = tp[cls] / (tp[cls] + fp[cls]) if (tp[cls] + fp[cls]) else 0.0
        rec = tp[cls] / (tp[cls] + fn[cls]) if (tp[cls] + fn[cls]) else 0.0
        f1 = (2 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
        per_class_f1[cls] = {"precision": round(prec, 4), "recall": round(rec, 4), "f1": round(f1, 4)}

    macro_f1 = sum(x["f1"] for x in per_class_f1.values()) / len(VALID_BLIND_VERDICTS)
    d_prec = def_tp / (def_tp + def_fp) if (def_tp + def_fp) else 0.0
    d_rec = def_tp / (def_tp + def_fn) if (def_tp + def_fn) else 0.0
    d_f1 = (2 * d_prec * d_rec / (d_prec + d_rec)) if (d_prec + d_rec) else 0.0
    control_fpr = controls_flagged / total_controls if total_controls else 0.0
    control_specificity = controls_correct / total_controls if total_controls else 0.0

    return {
        "track": "blind_referee",
        "total": total,
        "answered": answered,
        "valid_answered": valid_answered,
        "invalid_or_abstained": invalid_or_abstained,
        "controls": total_controls,
        "controls_flagged": controls_flagged,
        "control_fpr": round(control_fpr, 4),
        "control_specificity": round(control_specificity, 4),
        "defect_precision": round(d_prec, 4),
        "defect_recall": round(d_rec, 4),
        "defect_f1": round(d_f1, 4),
        "verdict_accuracy": round(verdict_correct / total, 4) if total else 0.0,
        "category_accuracy": round(category_correct / total, 4) if total else 0.0,
        "exact_both_accuracy": round(exact_both / total, 4) if total else 0.0,
        "macro_f1": round(macro_f1, 4),
        "per_verdict": per_class_f1,
        "by_paper": dict(by_paper),
    }


def run_self_test() -> None:
    manifest = _load_manifest()
    proving_path = os.path.join(BENCH_DIR, manifest["tracks"]["proving"]["file"])
    referee_path = os.path.join(BENCH_DIR, manifest["tracks"]["referee"]["file"])
    blind_path = os.path.join(BENCH_DIR, manifest["tracks"]["blind_referee"]["file"])
    proving_rows = _load_jsonl(proving_path)
    referee_rows = _load_jsonl(referee_path)
    blind_rows = _load_jsonl(blind_path)

    assert len(proving_rows) == manifest["tracks"]["proving"]["count"]
    assert len(referee_rows) == manifest["tracks"]["referee"]["count"]
    assert len(blind_rows) == manifest["tracks"]["blind_referee"]["count"]

    # 1. Hygiene checks catch cheats and allow clean tactics
    assert check_proof_hygiene("by sorry"), "Failed to reject sorry"
    assert check_proof_hygiene("by native_decide"), "Failed to reject native_decide"
    assert check_proof_hygiene("by exact foo", "import EinsteinFormal.Nov1915.Proofs"), "Failed to reject Proofs import"
    assert check_proof_hygiene("by exact foo", "axiom cheat : False"), "Failed to reject axiom"
    assert not check_proof_hygiene("by intro x; ring"), "Falsely rejected clean tactic proof"

    # 2. Candidate file generation works for both isolated Prop and Traegheit theorem
    iso_item = next(r for r in proving_rows if r["proof_isolated"])
    tr_item = next(r for r in proving_rows if not r["proof_isolated"])
    src1 = build_candidate_lean_file(iso_item, "by trivial")
    assert f"import {iso_item['statement_module']}" in src1 and "collectAxioms" in src1
    src2 = build_candidate_lean_file(tr_item, "by ring")
    assert "noncomputable def lstar" in src2 and "collectAxioms" in src2

    # 3. Referee scorer gets 1.0 on perfect predictions and < 1.0 on noisy predictions
    perfect = [{"id": r["id"], "verdict": r["gold_verdict"], "category": r["category"]} for r in referee_rows]
    s_perf = score_referee(referee_rows, perfect)
    assert s_perf["verdict_accuracy"] == 1.0 and s_perf["macro_f1"] == 1.0

    half = perfect[: len(perfect) // 2]
    s_half = score_referee(referee_rows, half)
    assert 0.4 < s_half["verdict_accuracy"] < 0.6

    # 4. Track 3 blind referee scorer checks (perfect vs all-defect vs all-control)
    b_perf = [{"id": r["id"], "verdict": r["gold_verdict"], "category": r["gold_category"]} for r in blind_rows]
    sb_perf = score_blind_referee(blind_rows, b_perf)
    assert sb_perf["verdict_accuracy"] == 1.0 and sb_perf["macro_f1"] == 1.0 and sb_perf["control_fpr"] == 0.0
    b_all_def = [{"id": r["id"], "verdict": "false_as_printed", "category": "erratum"} for r in blind_rows]
    sb_all_def = score_blind_referee(blind_rows, b_all_def)
    assert sb_all_def["control_fpr"] == 1.0
    b_all_ctrl = [{"id": r["id"], "verdict": "correct_as_printed", "category": "control"} for r in blind_rows]
    sb_all_ctrl = score_blind_referee(blind_rows, b_all_ctrl)
    assert sb_all_ctrl["control_fpr"] == 0.0 and sb_all_ctrl["defect_f1"] == 0.0
    b_empty = [{"id": r["id"], "verdict": "", "category": ""} for r in blind_rows]
    sb_empty = score_blind_referee(blind_rows, b_empty)
    assert sb_empty["answered"] == len(blind_rows) and sb_empty["valid_answered"] == 0 and sb_empty["invalid_or_abstained"] == len(blind_rows)
    try:
        score_blind_referee(blind_rows, [b_perf[0], b_perf[0]])
        raise AssertionError("Failed to reject duplicate blind submission ID")
    except ValueError:
        pass

    print(
        f"grade_benchmark.py self-test PASS "
        f"(proving={len(proving_rows)}, referee={len(referee_rows)}, blind_referee={len(blind_rows)}, hygiene+scoring verified)"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="Grade EinsteinBench submissions.")
    ap.add_argument("--self-test", action="store_true", help="Run fast unit checks without invoking Lean")
    ap.add_argument("--track", choices=["proving", "referee", "blind_referee"], help="Benchmark track to grade")
    ap.add_argument("--submissions", help="Path to submissions JSONL file")
    ap.add_argument("--timeout", type=int, default=120, help="Per-problem Lean timeout in seconds (Track 1)")
    ap.add_argument("--limit", type=int, default=0, help="Optional cap on number of submissions to grade")
    ap.add_argument("--out", help="Optional path to write full JSON report")
    args = ap.parse_args()

    if args.self_test:
        run_self_test()
        return

    if not args.track or not args.submissions:
        ap.error("--track and --submissions are required unless --self-test is set")

    manifest = _load_manifest()
    if args.track == "referee":
        gold_path = os.path.join(BENCH_DIR, manifest["tracks"]["referee"]["file"])
        report = score_referee(_load_jsonl(gold_path), _load_jsonl(args.submissions))
    elif args.track == "blind_referee":
        gold_path = os.path.join(BENCH_DIR, manifest["tracks"]["blind_referee"]["file"])
        report = score_blind_referee(_load_jsonl(gold_path), _load_jsonl(args.submissions))
    else:
        gold_path = os.path.join(BENCH_DIR, manifest["tracks"]["proving"]["file"])
        gold_by_id = {r["id"]: r for r in _load_jsonl(gold_path)}
        subs = _load_jsonl(args.submissions)
        if args.limit > 0:
            subs = subs[: args.limit]
        _index_predictions_strict(subs)
        results = []
        for sub in subs:
            sid = sub.get("id", "")
            item = gold_by_id.get(sid)
            if not item:
                results.append({"id": sid, "passed": False, "reason": "unknown benchmark id", "elapsed_s": 0.0})
                continue
            results.append(grade_proving_one(item, sub, timeout=args.timeout))
        passed = sum(1 for r in results if r["passed"])
        report = {
            "track": "proving",
            "evaluated": len(results),
            "passed": passed,
            "pass_rate": round(passed / len(results), 4) if results else 0.0,
            "total_benchmark_targets": len(gold_by_id),
            "results": results,
        }

    text = json.dumps(report, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).write_text(text + "\n", encoding="utf-8")
        print(f"Wrote grading report to {args.out}")
    else:
        print(text)


if __name__ == "__main__":
    main()
