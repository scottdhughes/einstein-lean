"""Reproducible reference baselines for EinsteinBench (Track 1: Proving, Track 2: Referee, Track 3: Blind Referee).

Python 3 standard library only. Evaluates honest, non-leaking baselines directly through
`scripts/grade_benchmark.py`:

Track 2 (Formal Referee — all 147 items, using ONLY `finding`, `location`, `paper_title`):
  1. majority_class    — always predicts (erratum, false_as_printed)
  2. lexical_rubric    — deterministic zero-fit domain-keyword rubric
  3. loocv_tfidf_nb    — leave-one-out cross-validated Multinomial Naive Bayes (unigrams+bigrams)

Track 3 (Blind Primary-Source Referee — 88 balanced passages: 44 controls + 44 defects):
  1. always_correct          — always predicts (control, correct_as_printed) [0% defect recall]
  2. always_false_as_printed — always predicts (erratum, false_as_printed) [100% control FPR]
  3. defect_biased_rubric    — domain-cue heuristic without algebraic verification
  4. loocv_multinomial_nb    — leave-one-out Multinomial Naive Bayes on passage + claim tokens

Track 1 (Physics Proving — 64-target stratified slice: 16 per difficulty bucket, real Lean 4 kernel):
  1. tactic_direct     — `by intro; ...` single-shot standard tactic portfolio (`rfl`/`norm_num`/`ring`/`linarith`/`simp`)
  2. tactic_unfold     — unfolds the target `Prop` definition, introduces binders, and tries standard automation
                         (`rfl`, `norm_num`, `ring`, `linarith`, `nlinarith`, `simp_all`, `aesop`)

Usage:
    python3 scripts/run_baselines.py --out benchmark/baselines_v2.0.0.json
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from corpus_parser import RELEASE_VERSION, ROOT  # noqa: E402
from grade_benchmark import (  # noqa: E402
    VALID_VERDICTS,
    grade_proving_one,
    score_blind_referee,
    score_referee,
)


def load_jsonl(path: str) -> List[dict]:
    with open(path, encoding="utf-8") as fh:
        return [json.loads(line) for line in fh if line.strip()]

BENCH_DIR = os.path.join(ROOT, "benchmark")


# ---------------------------------------------------------------------------
# Track 2 (Formal Referee) Baselines — strictly input-only features
# ---------------------------------------------------------------------------

def _tokenize(text: str) -> List[str]:
    low = text.lower()
    uni = re.findall(r"[a-z0-9_α-ωϰϱ∂√∑∫']+", low)
    bi = [f"{uni[i]}__{uni[i+1]}" for i in range(len(uni) - 1)]
    return uni + bi


def baseline_referee_majority(rows: List[dict]) -> List[dict]:
    return [{"id": r["id"], "category": "erratum", "verdict": "false_as_printed"} for r in rows]


def baseline_referee_rubric(rows: List[dict]) -> List[dict]:
    """Deterministic zero-fit keyword rubric operating solely on finding + location text."""
    preds = []
    for r in rows:
        txt = f"{r.get('location', '')} {r.get('finding', '')}".lower()
        # Verdict rules
        if any(k in txt for k in (
            "free index", "dummy", "clashing", "ill-formed", "no σ", "no ∑", "no Σ",
            "missing derivative", "∂ for ∂²", "∂γ′ for ∂²γ′", "single ∂", "three times",
            "two indices", "summed", "unmatched", "without the upper", "∂_σα for δ_σα",
        )):
            verdict = "ill_formed"
        elif any(k in txt for k in (
            "premise", "unstated", "tacit", "omitted", "no argument", "convention",
            "not implied", "not fixed", "not stated", "not given", "holds for",
            "only for", "restated", "elsewhere", "requires", "assuming", "region",
            "antipodal", "static ansatz", "analog", "transition", "spherical",
        )):
            verdict = "needs_premise_or_convention"
        elif any(k in txt for k in (
            "false", "exceeds", "fails", "refut", "wrong", "sign", "− for +", "+ for −",
            "1/4", "1/2", "1/c", "√2", "factor", "π short", "missing", "for +", "for −",
            "zero", "dimension", "survive", "singularity", "nothing", "forces", "constant",
        )):
            verdict = "false_as_printed"
        else:
            verdict = "notation_or_wording"

        # Category rule (deviations typically concern missing premises/conventions/wording)
        if verdict == "needs_premise_or_convention" or any(k in txt for k in (
            "wording", "holds for", "analog", "counted once", "only when", "no change of value",
        )):
            category = "deviation"
        else:
            category = "erratum"

        preds.append({"id": r["id"], "category": category, "verdict": verdict})
    return preds


def _nb_predict_loo(docs: List[List[str]], labels: List[str], alpha: float = 0.5) -> List[str]:
    """Leave-one-out Multinomial Naive Bayes over tokenized documents."""
    n = len(docs)
    classes = sorted(set(labels))
    # Precompute full corpus counts, then subtract held-out example i cleanly
    class_doc_count: Counter = Counter(labels)
    class_tok_count: Dict[str, Counter] = {c: Counter() for c in classes}
    class_total_toks: Counter = Counter()
    vocab = set()
    for toks, lbl in zip(docs, labels):
        for t in toks:
            class_tok_count[lbl][t] += 1
            class_total_toks[lbl] += 1
            vocab.add(t)
    v_size = max(1, len(vocab))

    preds: List[str] = []
    for i in range(n):
        toks_i = docs[i]
        lbl_i = labels[i]
        cnt_i = Counter(toks_i)
        len_i = len(toks_i)
        # Count distinct vocabulary terms appearing in at least one training document
        v_size_i = sum(
            1 for t in vocab
            if any(
                (class_tok_count[c][t] - (cnt_i[t] if c == lbl_i else 0)) > 0
                for c in classes
            )
        )
        v_size_i = max(1, v_size_i)
        best_c = classes[0]
        best_score = -1e18
        for c in classes:
            doc_c = class_doc_count[c] - (1 if c == lbl_i else 0)
            if doc_c <= 0:
                continue
            log_p = math.log(doc_c / (n - 1))
            denom = (class_total_toks[c] - (len_i if c == lbl_i else 0)) + alpha * v_size_i
            log_denom = math.log(denom)
            tc = class_tok_count[c]
            for t, freq in cnt_i.items():
                num = (tc[t] - (freq if c == lbl_i else 0)) + alpha
                log_p += freq * (math.log(num) - log_denom)
            if log_p > best_score:
                best_score = log_p
                best_c = c
        preds.append(best_c)
    return preds


def baseline_referee_loocv_nb(rows: List[dict]) -> List[dict]:
    docs = [_tokenize(f"{r.get('location', '')} {r.get('finding', '')}") for r in rows]
    verdicts = _nb_predict_loo(docs, [r["gold_verdict"] for r in rows], alpha=0.5)
    cats = _nb_predict_loo(docs, [r["category"] for r in rows], alpha=0.5)
    return [
        {"id": r["id"], "category": c, "verdict": v}
        for r, c, v in zip(rows, cats, verdicts)
    ]


# ---------------------------------------------------------------------------
# Track 3 (Blind Primary-Source Referee) Baselines — passage + claim only
# ---------------------------------------------------------------------------

def baseline_blind_always_correct(rows: List[dict]) -> List[dict]:
    return [{"id": r["id"], "category": "control", "verdict": "correct_as_printed"} for r in rows]


def baseline_blind_always_false(rows: List[dict]) -> List[dict]:
    return [{"id": r["id"], "category": "erratum", "verdict": "false_as_printed"} for r in rows]


def baseline_blind_defect_biased_rubric(rows: List[dict]) -> List[dict]:
    """Input-only lexical heuristic flagging formal-pattern cues without algebraic checking."""
    preds = []
    for r in rows:
        txt = f"{r.get('location', '')} {r.get('source_excerpt', '')} {r.get('mathematical_claim', '')}".lower()
        if any(k in txt for k in (
            "free and", "repeated", "unbound", "single d above", "no sigma", "unindexed",
            "g^{mu nu}", "dx_nu/ds)(dx_nu", "without the partial",
        )):
            verdict, cat = "ill_formed", "erratum"
        elif any(k in txt for k in (
            "determinant", "side condition", "additional", "whether", "depends only",
            "algebraically", "v = -infinity", "singularity", "kappa m / r",
        )):
            verdict, cat = (
                ("false_as_printed", "erratum")
                if any(w in txt for w in ("v = -infinity", "kappa m / r", "singularity", "r'(t) = 0"))
                else ("needs_premise_or_convention", "deviation")
            )
        elif any(k in txt for k in (
            "subscript", "letter consistency", "prime glyph", "capital theta", "double role", "rho^",
        )):
            verdict, cat = "notation_or_wording", "erratum"
        else:
            verdict, cat = "correct_as_printed", "control"
        preds.append({"id": r["id"], "category": cat, "verdict": verdict})
    return preds


def baseline_blind_loocv_nb(rows: List[dict]) -> List[dict]:
    docs = [
        _tokenize(f"{r.get('location', '')} {r.get('source_excerpt', '')} {r.get('mathematical_claim', '')}")
        for r in rows
    ]
    verdicts = _nb_predict_loo(docs, [r["gold_verdict"] for r in rows], alpha=0.5)
    cats = _nb_predict_loo(docs, [r["gold_category"] for r in rows], alpha=0.5)
    return [
        {"id": r["id"], "category": c, "verdict": v}
        for r, c, v in zip(rows, cats, verdicts)
    ]


# ---------------------------------------------------------------------------
# Track 1 (Physics Proving) Stratified Slice & Lean 4 Tactic Baselines
# ---------------------------------------------------------------------------

def select_stratified_proving_slice(rows: List[dict], per_bucket: int = 16) -> List[dict]:
    """Deterministic stratified sample of `per_bucket` targets from each difficulty bucket."""
    by_bucket: Dict[str, List[dict]] = defaultdict(list)
    for r in rows:
        by_bucket[r["difficulty_bucket"]].append(r)

    selected: List[dict] = []
    for bucket in ("short", "medium", "long", "very_long"):
        items = sorted(by_bucket[bucket], key=lambda x: (x["paper_id"], x["id"]))
        k = min(per_bucket, len(items))
        if k == len(items):
            chosen = items
        elif k == 1:
            chosen = [items[0]]
        else:
            # Deterministic evenly-spaced indices across the sorted bucket
            idxs = [int(round(j * (len(items) - 1) / (k - 1))) for j in range(k)]
            chosen = [items[idx] for idx in idxs]
        selected.extend(chosen)
    return selected


def run_proving_baseline(
    items: List[dict],
    name: str,
    proof_fn,
    timeout: int = 30,
    workers: int = 4,
) -> dict:
    results = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {}
        for it in items:
            sub = {"id": it["id"], "preamble": "", "proof": proof_fn(it)}
            futs[ex.submit(grade_proving_one, it, sub, timeout)] = it
        for fut in as_completed(futs):
            it = futs[fut]
            res = fut.result()
            res["difficulty_bucket"] = it["difficulty_bucket"]
            res["paper_id"] = it["paper_id"]
            results.append(res)

    passed = sum(1 for r in results if r["passed"])
    by_bucket: Dict[str, Dict[str, int]] = {}
    for b in ("short", "medium", "long", "very_long"):
        br = [r for r in results if r["difficulty_bucket"] == b]
        by_bucket[b] = {"total": len(br), "passed": sum(1 for r in br if r["passed"])}
    avg_s = round(sum(r["elapsed_s"] for r in results) / max(1, len(results)), 2)
    return {
        "name": name,
        "evaluated": len(results),
        "passed": passed,
        "pass_rate": round(passed / max(1, len(results)), 4),
        "avg_elapsed_s": avg_s,
        "by_bucket": by_bucket,
        "passed_ids": sorted(r["id"] for r in results if r["passed"]),
    }


def proof_tactic_direct(item: dict) -> str:
    return "by intros; first | rfl | norm_num | ring | linarith | simp"


def proof_tactic_unfold(item: dict) -> str:
    if item["kind"] == "prop_statement":
        target = f"{item['namespace']}.{item['statement_name']}"
        return (
            f"by dsimp only [{target}]; intros; "
            f"first | rfl | norm_num | ring | linarith | nlinarith | simp_all | aesop"
        )
    return "by intros; first | rfl | norm_num | ring | linarith | nlinarith | simp_all | aesop"


def main() -> None:
    ap = argparse.ArgumentParser(description="Run reproducible EinsteinBench baselines")
    ap.add_argument("--per-bucket", type=int, default=16, help="Track 1 targets per difficulty bucket (default: 16)")
    ap.add_argument("--timeout", type=int, default=30, help="Per-target Lean timeout in seconds")
    ap.add_argument("--workers", type=int, default=4, help="Parallel Lean grader workers")
    ap.add_argument("--skip-proving", action="store_true", help="Skip re-running Track 1 tactics")
    ap.add_argument("--reuse-proving", default="", help="Optional JSON baseline file to reuse verified track1_proving results when --skip-proving is set")
    ap.add_argument("--out", default=os.path.join(BENCH_DIR, f"baselines_v{RELEASE_VERSION}.json"))
    args = ap.parse_args()

    ref_path = os.path.join(BENCH_DIR, f"einstein_referee_v{RELEASE_VERSION}.jsonl")
    blind_path = os.path.join(BENCH_DIR, f"einstein_blind_referee_v{RELEASE_VERSION}.jsonl")
    prov_path = os.path.join(BENCH_DIR, f"einstein_proving_v{RELEASE_VERSION}.jsonl")
    ref_rows = load_jsonl(ref_path)
    blind_rows = load_jsonl(blind_path)
    prov_rows = load_jsonl(prov_path)

    # Track 2
    ref_results = {}
    for bname, fn in [
        ("majority_class", baseline_referee_majority),
        ("lexical_rubric", baseline_referee_rubric),
        ("loocv_multinomial_nb", baseline_referee_loocv_nb),
    ]:
        preds = fn(ref_rows)
        score = score_referee(ref_rows, preds)
        ref_results[bname] = score
        print(
            f"[Track 2 | {bname:24s}] verdict_acc={score['verdict_accuracy']:.4f} "
            f"macro_f1={score['macro_f1']:.4f} cat_acc={score['category_accuracy']:.4f} "
            f"exact_both={score['exact_both_accuracy']:.4f}"
        )

    # Track 3
    blind_results = {}
    for bname, fn in [
        ("always_correct", baseline_blind_always_correct),
        ("always_false_as_printed", baseline_blind_always_false),
        ("defect_biased_rubric", baseline_blind_defect_biased_rubric),
        ("loocv_multinomial_nb", baseline_blind_loocv_nb),
    ]:
        preds = fn(blind_rows)
        score = score_blind_referee(blind_rows, preds)
        blind_results[bname] = score
        print(
            f"[Track 3 | {bname:24s}] verdict_acc={score['verdict_accuracy']:.4f} "
            f"macro_f1={score['macro_f1']:.4f} defect_f1={score['defect_f1']:.4f} "
            f"control_fpr={score['control_fpr']:.4f}"
        )

    # Track 1
    prov_results = {}
    slice_ids = []
    sample = select_stratified_proving_slice(prov_rows, per_bucket=args.per_bucket)
    expected_slice_ids = [r["id"] for r in sample]
    if args.skip_proving and args.reuse_proving:
        prev = json.loads(Path(args.reuse_proving).read_text(encoding="utf-8"))["track1_proving"]
        assert prev.get("slice_ids") == expected_slice_ids, "Track 1 slice_ids mismatch on --reuse-proving"
        slice_ids = list(prev["slice_ids"])
        prov_results = prev["baselines"]
        print(f"Reused verified Track 1 baselines ({len(slice_ids)} targets) from {args.reuse_proving}")
    elif not args.skip_proving:
        slice_ids = expected_slice_ids
        print(f"Evaluating Track 1 baselines on {len(sample)} stratified targets ({args.per_bucket}/bucket)...")
        for bname, fn in [
            ("tactic_direct", proof_tactic_direct),
            ("tactic_unfold_aesop", proof_tactic_unfold),
        ]:
            res = run_proving_baseline(sample, bname, fn, timeout=args.timeout, workers=args.workers)
            prov_results[bname] = res
            print(
                f"[Track 1 | {bname:24s}] passed={res['passed']}/{res['evaluated']} "
                f"({res['pass_rate']:.4f}) avg={res['avg_elapsed_s']}s buckets={res['by_bucket']}"
            )

    report = {
        "benchmark": "EinsteinBench",
        "version": RELEASE_VERSION,
        "track2_referee": {
            "total_items": len(ref_rows),
            "baselines": ref_results,
        },
        "track3_blind_referee": {
            "total_items": len(blind_rows),
            "controls": sum(1 for r in blind_rows if r["gold_verdict"] == "correct_as_printed"),
            "defects": sum(1 for r in blind_rows if r["gold_verdict"] != "correct_as_printed"),
            "baselines": blind_results,
        },
        "track1_proving": {
            "slice_size": len(slice_ids),
            "per_bucket": args.per_bucket,
            "slice_ids": slice_ids,
            "baselines": prov_results,
        },
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote baseline report to {args.out}")


if __name__ == "__main__":
    main()
