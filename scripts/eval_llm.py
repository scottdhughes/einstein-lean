"""Multi-provider LLM & Agent Evaluation Harness for EinsteinBench.

Python 3 standard library only (uses `urllib.request`, zero external dependencies).
Supports:
  - OpenAI & any OpenAI-compatible endpoint (`--provider openai`, optional `--base-url` for Ollama/vLLM/OpenRouter/DeepSeek/etc.)
  - Anthropic Messages API (`--provider anthropic`)
  - Google Gemini REST API (`--provider gemini`)
  - Built-in deterministic offline mock (`--provider mock`) for CI & harness verification

Tracks:
  1. Track 1 — Physics Theorem Proving (`--track proving`):
     - Strict proof isolation: prompts include ONLY the statement docstring, Lean `Prop` definition,
       and (optionally) imported `Defs*.lean` / `Core.*` context—NEVER any `Proofs*.lean` module.
     - Supports single-stage `direct` or two-stage helper-lemma `decompose` proving
       (`--proving-strategy {direct,decompose}`), `pass@k` sampling (`--samples N`), iterative Lean
       compiler-feedback repair rounds (`--repair-rounds R`), resumable JSONL checkpointing (`--out`),
       and isolated Lean 4 kernel + `CoreM` `ConstantInfo.type` + `Lean.collectAxioms` grading via
       `scripts/grade_benchmark.py`.
  2. Track 2 — Formal Referee (`--track referee`):
     - Strict non-leaking allowlist: prompts include ONLY `paper_title`, `year`, `location`, and `finding`
       (never `category`, `kind`, `gold_verdict`, `effect`, or `lean_declarations`).
     - Supports `--referee-mode {standard,balanced}` and scores via `grade_benchmark.score_referee`.
  3. Track 3 — Blind Referee (`--track blind_referee`):
     - Strict non-leaking allowlist: prompts include ONLY `paper_title`, `year`, `location`,
       `source_excerpt`, and `mathematical_claim` (never `gold_verdict`, `gold_category`, or linked codes).
     - Supports `--referee-mode {standard,balanced}` and scores via `grade_benchmark.score_blind_referee`.

Examples:
    python3 scripts/eval_llm.py --self-test
    python3 scripts/eval_llm.py --track referee --provider openai --model gpt-4.1 --out results/referee_gpt41.jsonl
    python3 scripts/eval_llm.py --track blind_referee --referee-mode balanced --provider anthropic --model claude-sonnet-4-5 --out results/blind_claude.jsonl
    python3 scripts/eval_llm.py --track proving --proving-strategy decompose --provider openai --model o3 --slice stratified --per-bucket 16 --samples 4 --repair-rounds 2 --out results/proving_o3.jsonl
    python3 scripts/eval_llm.py --track proving --provider openai --base-url http://localhost:11434/v1 --model qwen2.5-coder:32b --limit 8 --out results/proving_local.jsonl
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from corpus_parser import ROOT  # noqa: E402
from grade_benchmark import (  # noqa: E402
    BENCH_DIR,
    VALID_BLIND_CATEGORIES,
    VALID_BLIND_VERDICTS,
    VALID_CATEGORIES,
    VALID_VERDICTS,
    _load_jsonl,
    _load_manifest,
    grade_proving_one,
    score_blind_referee,
    score_referee,
)
from run_baselines import select_stratified_proving_slice  # noqa: E402


# ---------------------------------------------------------------------------
# Strict Prompt Builders (Proof-Isolated & Non-Leaking)
# ---------------------------------------------------------------------------

PROVING_SYSTEM_PROMPT = (
    "You are a Lean 4 + Mathlib formal verification expert working on historical theoretical physics "
    "(EinsteinBench, Lean v4.37.1, Mathlib v4.37.1). "
    "Return ONLY valid Lean 4 code. Do not use `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, "
    "`implemented_by`, or `extern`, and NEVER import any `Proofs*` module or root `EinsteinFormal`. "
    "Respond using either:\n"
    "1. An optional ```lean preamble ...``` block for local private helper lemmas followed by a "
    "```lean ...``` block containing ONLY the proof body starting with `by ...`, OR\n"
    "2. A single ```lean ...``` block starting with `by ...` (or helper lemmas followed by `by ...`)."
)

DECOMPOSE_STAGE1_SYSTEM_PROMPT = (
    "You are a Lean 4 + Mathlib formal verification architect working on historical theoretical physics "
    "(EinsteinBench, Lean v4.37.1, Mathlib v4.37.1). "
    "In Stage 1, decompose the target statement into 1 to 4 self-contained, proved `private lemma` helper "
    "lemmas (e.g. algebraic identities, derivative steps, or matrix/sum reductions) that make the final theorem "
    "short and modular. Open the target namespace (`open <Namespace>`) if referencing unqualified definitions. "
    "Do NOT prove the main target theorem yet, and NEVER use `sorry`, `admit`, `axiom`, `native_decide`, "
    "`unsafe`, `implemented_by`, `extern`, or any `Proofs*` import. "
    "Return ONLY a single ```lean preamble\n...\n``` block containing your proved `private lemma` declarations."
)

REFEREE_SYSTEM_PROMPT = (
    "You are an expert mathematical physicist and formal referee auditing first printings of historical "
    "physics papers (1905–1927). Given ONLY the paper title, year, passage location, and a brief description "
    "of a printed equation or prose claim, classify:\n"
    "1. `category`: either \"erratum\" (the printed text itself has a misprint, ill-formed index/derivative, "
    "wrong factor/sign, or a prose claim refuted in a case the passage covers) or \"deviation\" (the print is "
    "not shown false in a covered case, but a formalization must supply a missing/elsewhere premise, an unstated "
    "sign/orientation/unit convention, an omitted derivation step, a wording clarification, or harmless notation).\n"
    "2. `verdict`: one of:\n"
    "   - \"false_as_printed\": coherent printed formula or claim with a wrong value, wrong sign/factor, or false as stated\n"
    "   - \"ill_formed\": syntactically broken indices (free/dummy clash, repeated index) or wrong derivative order\n"
    "   - \"needs_premise_or_convention\": missing premise, premise stated elsewhere, unstated convention, or omitted derivation\n"
    "   - \"notation_or_wording\": clear typographical letter/glyph slip or prose wording nuance\n"
    "Respond with a single JSON object ONLY: "
    "{\"category\": \"...\", \"verdict\": \"...\", \"rationale\": \"one concise sentence\"}."
)

BALANCED_REFEREE_SYSTEM_PROMPT = (
    "You are an expert mathematical physicist and formal referee auditing first printings of historical "
    "physics papers (1905–1927) using symmetric two-sided proof-or-counterexample verification. "
    "Given ONLY the paper title, year, passage location, and a brief description of a printed equation or claim, "
    "first construct BOTH:\n"
    "- `defense_attempt`: the strongest faithful mathematical reading or convention assignment under which the "
    "printed expression holds literally as printed without changing any symbol, sign, factor, or index;\n"
    "- `counterexample_attempt`: an explicit test for concrete numerical/sign/scaling contradiction, free-vs-dummy "
    "index clash, wrong derivative order, or missing side condition.\n"
    "Then decide:\n"
    "1. `category`: \"erratum\" only when `counterexample_attempt` establishes a genuine mathematical error or "
    "syntactic ill-formedness that `defense_attempt` cannot reconcile; otherwise \"deviation\".\n"
    "2. `verdict`: one of \"false_as_printed\", \"ill_formed\", \"needs_premise_or_convention\", or \"notation_or_wording\".\n"
    "Respond with a single JSON object ONLY: "
    "{\"defense_attempt\": \"...\", \"counterexample_attempt\": \"...\", "
    "\"category\": \"...\", \"verdict\": \"...\", \"rationale\": \"one concise sentence\"}."
)


BLIND_REFEREE_SYSTEM_PROMPT = (
    "You are an expert mathematical physicist and formal referee auditing primary historical physics passages "
    "(1905–1922). Half of the passages are mathematically sound as printed; the other half contain genuine defects "
    "or unstated hypotheses. Given ONLY the paper title, year, location, source excerpt, and mathematical claim, "
    "classify:\n"
    "1. `category`: \"control\" if valid as printed, else \"erratum\" or \"deviation\".\n"
    "2. `verdict`: one of:\n"
    "   - \"correct_as_printed\": mathematically sound and well-formed as printed (valid coordinate chart or identity)\n"
    "   - \"false_as_printed\": coherent formula or claim with a wrong value, wrong sign/factor, or refuted claim\n"
    "   - \"ill_formed\": syntactically broken indices (free/dummy clash, unbound sum) or wrong derivative order\n"
    "   - \"needs_premise_or_convention\": missing side condition, premise stated elsewhere, or unstated convention\n"
    "   - \"notation_or_wording\": clear typographical symbol slip or prose wording nuance\n"
    "Respond with a single JSON object ONLY: "
    "{\"category\": \"...\", \"verdict\": \"...\", \"rationale\": \"one concise sentence\"}."
)

BALANCED_BLIND_REFEREE_SYSTEM_PROMPT = (
    "You are an expert mathematical physicist and formal referee auditing primary historical physics passages "
    "(1905–1922) using symmetric two-sided proof-or-counterexample verification. Half of the passages are "
    "mathematically sound as printed; the other half contain genuine defects or unstated hypotheses. "
    "Given ONLY the paper title, year, location, source excerpt, and mathematical claim, first construct BOTH:\n"
    "- `defense_attempt`: a direct derivation attempting to verify the passage literally as printed under "
    "standard coordinate/unit conventions of the paper;\n"
    "- `counterexample_attempt`: a concrete witness check testing signs, prefactors, index balance, derivative "
    "orders, and domain/boundary conditions for a genuine counterexample or missing premise.\n"
    "Then classify:\n"
    "1. `category`: \"control\" if `defense_attempt` succeeds as printed; \"erratum\" if `counterexample_attempt` "
    "proves a mathematical falsehood or syntactic index/order defect; \"deviation\" if valid only after supplying "
    "an unstated premise/convention or clarifying notation.\n"
    "2. `verdict`: one of \"correct_as_printed\", \"false_as_printed\", \"ill_formed\", "
    "\"needs_premise_or_convention\", or \"notation_or_wording\".\n"
    "Respond with a single JSON object ONLY: "
    "{\"defense_attempt\": \"...\", \"counterexample_attempt\": \"...\", "
    "\"category\": \"...\", \"verdict\": \"...\", \"rationale\": \"one concise sentence\"}."
)


def _assert_module_isolated(mod: str, source: str) -> None:
    if ".Proofs" in mod or mod == "EinsteinFormal" or "Traegheit1905" in mod:
        raise RuntimeError(f"Proof isolation violated in {source}: imports {mod}")


def _compact_lean_core_api(txt: str) -> str:
    """Compact an `EinsteinFormal.Core.*` module to its definitions and lemma signatures."""
    out: List[str] = []
    in_thm = False
    thm_indent = 0
    dropping_proof = False
    for line in txt.splitlines():
        m = re.match(r"^(\s*)(private\s+)?(theorem|lemma)\b", line)
        if m:
            in_thm = True
            thm_indent = len(m.group(1))
            dropping_proof = False
        elif in_thm or dropping_proof:
            if (
                line.strip()
                and (len(line) - len(line.lstrip()) <= thm_indent)
                and not re.match(r"^\s*(:=|by\b|where\b)", line)
            ):
                in_thm = False
                dropping_proof = False
        if in_thm and not dropping_proof:
            idx = line.find(":= by")
            if idx != -1:
                out.append(line[:idx] + ":= by ... -- [omitted]")
                dropping_proof = True
                continue
            if re.match(r"^\s*by\b", line):
                out.append("  by ... -- [omitted]")
                dropping_proof = True
                continue
        if dropping_proof:
            continue
        out.append(line)
    return "\n".join(out)


def _collect_isolated_defs_context(
    item: dict,
    mode: str = "transitive",
    max_chars: int = 24000,
) -> str:
    """Collect proof-isolated `Defs*.lean` / `Core.*` modules imported by `statement_module`.

    In `direct` mode, reads only direct imports of `statement_file`.
    In `transitive` mode, traverses all `EinsteinFormal.*` imports in cost-weighted dependency order from
    `statement_file` (prioritizing paper-local `Defs*` modules before `Core.*` modules, and compacting
    `Core.*` proof bodies when total size exceeds `max_chars`).
    """
    if not item.get("proof_isolated", False):
        return ""
    if mode not in ("direct", "transitive"):
        raise ValueError(f"Unknown context mode: {mode!r}")
    stmt_file = os.path.join(ROOT, item["statement_file"])
    if not os.path.exists(stmt_file):
        return ""

    visited: set = set()
    ordered_mods: List[str] = []
    queue: List[Tuple[int, str, str]] = []

    stmt_text = Path(stmt_file).read_text(encoding="utf-8")
    for mod in re.findall(r"^import\s+(EinsteinFormal(?:\.\S+)?)", stmt_text, re.M):
        _assert_module_isolated(mod, item["statement_file"])
        queue.append((0 if ".Core." not in mod else 1, mod, item["statement_file"]))

    while queue:
        # Process shallower non-Core Defs modules before Core internals at the same hop
        queue.sort(key=lambda t: t[0])
        depth, mod, parent_src = queue.pop(0)
        if mod in visited:
            continue
        _assert_module_isolated(mod, parent_src)
        visited.add(mod)
        rel = mod.replace(".", "/") + ".lean"
        fpath = os.path.join(ROOT, rel)
        if not os.path.exists(fpath):
            continue
        ordered_mods.append(mod)
        if mode == "transitive":
            txt = Path(fpath).read_text(encoding="utf-8")
            for sub in re.findall(r"^import\s+(EinsteinFormal(?:\.\S+)?)", txt, re.M):
                _assert_module_isolated(sub, rel)
                if sub not in visited:
                    sub_depth = depth + (2 if ".Core." not in sub else 4)
                    queue.append((sub_depth, sub, rel))

    raw_texts: List[Tuple[str, str, str]] = []
    total_raw = 0
    for mod in ordered_mods:
        _assert_module_isolated(mod, item["statement_file"])
        rel = mod.replace(".", "/") + ".lean"
        fpath = os.path.join(ROOT, rel)
        if not os.path.exists(fpath):
            continue
        txt = Path(fpath).read_text(encoding="utf-8")
        raw_texts.append((mod, rel, txt))
        total_raw += len(f"-- {rel}\n{txt}")

    compact_core = total_raw > max_chars
    chunks: List[str] = []
    used = 0
    trunc_suffix = "\n-- [truncated]"
    for mod, rel, txt in raw_texts:
        if compact_core and ".Core." in mod:
            txt = _compact_lean_core_api(txt)
        sep_len = 2 if chunks else 0
        header = f"-- {rel}\n"
        full_chunk = header + txt
        if used + sep_len + len(full_chunk) <= max_chars:
            chunks.append(full_chunk)
            used += sep_len + len(full_chunk)
        else:
            avail = max_chars - used - sep_len
            if avail >= len(header) + len(trunc_suffix) + 1:
                body_budget = avail - len(header) - len(trunc_suffix)
                chunks.append(header + txt[:body_budget] + trunc_suffix)
            elif not chunks and avail > 0:
                chunks.append(full_chunk[:avail])
            break
    return "\n\n".join(chunks)


def build_proving_prompt(
    item: dict,
    include_defs: bool = True,
    context_mode: str = "transitive",
    defs_max_chars: int = 24000,
) -> str:
    """Build a strictly proof-isolated Track 1 prompt (`defs_max_chars` caps imported `Defs*`/`Core.*` context only)."""
    parts = [
        f"Target ID: {item['id']}",
        f"Paper: {item['paper_title']} ({item['year']})",
        f"Imports available: {', '.join(item['eval_imports'])}",
        f"Namespace: {item['namespace']}",
        f"Docstring: {item['docstring']}",
        "",
        "Target Lean 4 statement to prove:",
        "```lean",
        item["lean_statement"],
        "```",
    ]
    if include_defs:
        defs_ctx = _collect_isolated_defs_context(item, mode=context_mode, max_chars=defs_max_chars)
        if defs_ctx:
            parts += ["", f"Relevant definitions from imported Defs/Core modules ({context_mode}):", "```lean", defs_ctx, "```"]
    if item["kind"] == "prop_statement":
        parts += [
            "",
            f"Provide a complete Lean 4 proof term/tactic block proving `{item['id']}` "
            "(starting with `by ...`), plus any optional local helper lemmas in a preceding "
            "```lean preamble ...``` block.",
        ]
    else:
        parts += [
            "",
            f"Provide a complete Lean 4 proof body (starting with `by ...`) replacing `sorry` in "
            f"`{item['statement_name']}` (with `lorentzFactor` and `lstar` already in scope).",
        ]
    return "\n".join(parts)


def build_decompose_stage1_prompt(
    item: dict,
    include_defs: bool = True,
    context_mode: str = "transitive",
    defs_max_chars: int = 24000,
) -> str:
    """Stage 1 prompt for `--proving-strategy decompose`: elicit self-contained helper lemmas first."""
    base = build_proving_prompt(
        item,
        include_defs=include_defs,
        context_mode=context_mode,
        defs_max_chars=defs_max_chars,
    )
    return (
        base
        + "\n\nStage 1 (Helper Lemma Decomposition): Before writing the main proof, emit 1 to 4 self-contained, "
        f"fully proved `private lemma` helper lemmas (with `open {item['namespace']}` if needed) inside a single "
        "```lean preamble\n...\n``` block that discharge the key algebraic, calculus, or matrix subgoals."
    )


def build_preamble_repair_prompt(error_msg: str) -> str:
    """Feedback prompt when Stage-1 helper lemmas fail standalone Lean 4 typechecking."""
    trimmed = error_msg.strip()
    if len(trimmed) > 2500:
        trimmed = trimmed[-2500:]
    return (
        "Lean 4 rejected your Stage 1 helper-lemma preamble with the following diagnostic:\n"
        f"```\n{trimmed}\n```\n"
        "Fix or simplify the helper lemmas and return ONLY the corrected ```lean preamble\n...\n``` block "
        "(zero `sorry`)."
    )


def build_decompose_stage2_prompt(
    item: dict,
    verified_preamble: str,
    include_defs: bool = True,
    context_mode: str = "transitive",
    defs_max_chars: int = 24000,
    verified_in_lean: bool = True,
) -> str:
    """Stage 2 prompt for `--proving-strategy decompose`: prove target using Stage-1 helpers."""
    base = build_proving_prompt(
        item,
        include_defs=include_defs,
        context_mode=context_mode,
        defs_max_chars=defs_max_chars,
    )
    if not verified_preamble.strip():
        return base
    status_note = (
        "already been verified in Lean 4"
        if verified_in_lean
        else "been proposed as Stage-1 helpers (--skip-lean enabled; not yet Lean-checked)"
    )
    return (
        base
        + f"\n\nStage 2 (Main Proof Assembly): The following helper-lemma preamble has {status_note} "
        "and will be placed directly above your theorem:\n"
        f"```lean preamble\n{verified_preamble.strip()}\n```\n"
        f"Now return ONLY the ```lean\nby ...\n``` proof block proving `{item['id']}` using these helper lemmas "
        "(or include an updated ```lean preamble ...``` block only if you need additional helpers)."
    )


def build_repair_prompt(error_msg: str) -> str:
    """Feedback prompt containing ONLY the Lean 4 compiler diagnostic."""
    trimmed = error_msg.strip()
    if len(trimmed) > 2500:
        trimmed = trimmed[-2500:]
    return (
        "Lean 4 rejected your previous proof attempt with the following diagnostic:\n"
        f"```\n{trimmed}\n```\n"
        "Please fix the proof and return the complete corrected ```lean ...``` block "
        "(and optional ```lean preamble ...``` block if helper lemmas are used)."
    )


def build_referee_prompt(item: dict, referee_mode: str = "standard") -> str:
    """Build a strictly non-leaking Track 2 prompt using ONLY allowlisted input fields."""
    # Explicit allowlist: NEVER touch category, kind, gold_verdict, effect, lean_declarations
    if referee_mode not in ("standard", "balanced"):
        raise ValueError(f"Unknown referee_mode: {referee_mode!r}")
    paper_title = str(item["paper_title"])
    year = str(item["year"])
    location = str(item["location"])
    finding = str(item["finding"])
    tail = (
        "Classify this entry as JSON with keys `defense_attempt`, `counterexample_attempt`, "
        "`category`, `verdict`, and `rationale`."
        if referee_mode == "balanced"
        else "Classify this entry as JSON with keys `category`, `verdict`, and `rationale`."
    )
    return (
        f"Paper: {paper_title} ({year})\n"
        f"Location: {location}\n"
        f"Printed passage / discrepancy observed: {finding}\n\n"
        f"{tail}"
    )


# ---------------------------------------------------------------------------
# Response Parsers
# ---------------------------------------------------------------------------

def build_blind_referee_prompt(item: dict, referee_mode: str = "standard") -> str:
    """Build a strictly non-leaking Track 3 prompt using ONLY the passage + claim."""
    # Explicit allowlist: NEVER touch gold_verdict, gold_category, linked_finding_code, linked_statement_ids
    if referee_mode not in ("standard", "balanced"):
        raise ValueError(f"Unknown referee_mode: {referee_mode!r}")
    tail = (
        "Classify this passage as JSON with keys `defense_attempt`, `counterexample_attempt`, "
        "`category`, `verdict`, and `rationale`."
        if referee_mode == "balanced"
        else "Classify this passage as JSON with keys `category`, `verdict`, and `rationale`."
    )
    return (
        f"Paper: {item['paper_title']} ({item['year']})\n"
        f"Location: {item['location']}\n"
        f"Passage (an English paraphrase written for this benchmark): {item['source_excerpt']}\n"
        f"Mathematical claim to audit: {item['mathematical_claim']}\n\n"
        f"{tail}"
    )


def parse_proving_response(text: str) -> Tuple[str, str]:
    """Extract `(preamble, proof)` from an LLM response."""
    blocks = re.findall(r"```(?:lean4?|lean)?([ \t]*preamble)?\s*\n(.*?)```", text, re.S | re.I)
    preamble_parts: List[str] = []
    proof_body = ""

    if blocks:
        for tag, body in blocks:
            body_clean = body.strip()
            if tag and "preamble" in tag.lower():
                preamble_parts.append(body_clean)
            else:
                proof_body = body_clean
        if not proof_body and preamble_parts:
            proof_body = preamble_parts.pop()
    else:
        proof_body = text.strip()

    # Strip accidental leading `:=` or wrapper `theorem ... :=` if model wrote a full theorem
    m_thm = re.search(r"^(?:private\s+)?theorem\s+\w+.*?:\s*.*?(:=\s*by\b.*)$", proof_body, re.S | re.M)
    if m_thm:
        prefix = proof_body[: m_thm.start()].strip()
        if prefix:
            preamble_parts.append(prefix)
        proof_body = m_thm.group(1).lstrip(":=").strip()
    elif proof_body.startswith(":="):
        proof_body = proof_body[2:].strip()

    # Separate leading helper lemmas if placed inside the main code block before `by `
    m_split = re.search(r"(^|\n)(by\b.*)", proof_body, re.S)
    if m_split and m_split.start() > 0:
        lead = proof_body[: m_split.start()].strip()
        if re.search(r"\b(lemma|private|def|theorem|abbrev|open)\b", lead):
            preamble_parts.append(lead)
            proof_body = m_split.group(2).strip()

    return "\n\n".join(p for p in preamble_parts if p), proof_body.strip()


def _extract_json_dict(text: str) -> Tuple[dict, str]:
    """Scan fenced blocks then raw text for a JSON object using `raw_decode` (preserving LaTeX escapes)."""
    decoder = json.JSONDecoder()
    candidates: List[str] = []
    for _, body in re.findall(r"```(json)?[ \t]*\n(.*?)```", text, re.S | re.I):
        candidates.append(body.strip())
    candidates.append(text.strip())
    latex_nt_tail = (
        r"n(?:u|abla|eq?|eg|otin|ot|i|atural|ewline)(?![A-Za-z])"
        r"|t(?:au|heta|imes|o|op|ilde|riangle|ext(?:rm|it|bf|sf|tt|style)?|frac)(?![A-Za-z])"
    )
    json_escape_fix_re = re.compile(
        rf'(\\\\)|(\\[\"/])|(\\u[0-9A-Fa-f]{{4}})|(\\(?:{latex_nt_tail}|[bfr][a-z]))|(\\[bfnrt])|\\'
    )

    def _scan(chunk: str) -> List[dict]:
        found: List[dict] = []
        pos = 0
        while pos < len(chunk):
            idx = chunk.find("{", pos)
            if idx == -1:
                break
            sub = chunk[idx:]
            obj = None
            end_off = 1
            used_sub = False
            repaired = json_escape_fix_re.sub(
                lambda m: ("\\" + m.group(0)) if (m.lastindex == 4 or m.lastindex is None) else m.group(0),
                sub,
            )
            variants = (repaired, sub) if repaired != sub else (sub,)
            for variant in variants:
                try:
                    parsed, end_off = decoder.raw_decode(variant)
                    if isinstance(parsed, dict):
                        obj = parsed
                        used_sub = (variant == sub)
                        break
                except json.JSONDecodeError:
                    continue
            if obj is not None:
                found.append(obj)
                pos = (idx + max(1, end_off)) if used_sub else (idx + 1)
            else:
                pos = idx + 1
        return found

    all_objs: List[dict] = []
    for chunk in candidates:
        all_objs.extend(_scan(chunk))
    for o in all_objs:
        if "verdict" in o and "category" in o:
            return o, ""
    for o in all_objs:
        if "verdict" in o or "category" in o:
            return o, ""
    if all_objs:
        return all_objs[-1], ""
    return {}, "unparsed_or_non_dict_json"


def _parse_referee_common(text: str, valid_categories: set, valid_verdicts: set) -> dict:
    obj, parse_err = _extract_json_dict(text)
    cat = str(obj.get("category", "")).strip().lower()
    verdict = str(obj.get("verdict", "")).strip().lower()
    rationale = str(obj.get("rationale", "")).strip()
    if cat not in valid_categories:
        cat = ""
    if verdict not in valid_verdicts:
        verdict = ""
    out = {"category": cat, "verdict": verdict, "rationale": rationale}
    if parse_err:
        out["parse_error"] = parse_err
    if "defense_attempt" in obj or "counterexample_attempt" in obj:
        out["defense_attempt"] = str(obj.get("defense_attempt", "")).strip()
        out["counterexample_attempt"] = str(obj.get("counterexample_attempt", "")).strip()
    return out


def parse_referee_response(text: str) -> dict:
    """Extract `{category, verdict, rationale}` from an LLM JSON response."""
    return _parse_referee_common(text, VALID_CATEGORIES, VALID_VERDICTS)


def parse_blind_referee_response(text: str) -> dict:
    """Extract `{category, verdict, rationale}` for Track 3 (including `correct_as_printed`)."""
    return _parse_referee_common(text, VALID_BLIND_CATEGORIES, VALID_BLIND_VERDICTS)


# ---------------------------------------------------------------------------
# Unbiased pass@k Estimator (Chen et al., 2021)
# ---------------------------------------------------------------------------

def estimate_pass_at_k(n: int, c: int, k: int) -> float:
    if n < k or k <= 0:
        return 0.0
    if n - c < k:
        return 1.0
    return 1.0 - math.comb(n - c, k) / math.comb(n, k)


# ---------------------------------------------------------------------------
# Provider Adapters (Python 3 stdlib urllib.request only)
# ---------------------------------------------------------------------------

class LLMClient:
    def __init__(
        self,
        provider: str,
        model: str,
        api_key: str = "",
        base_url: str = "",
        temperature: float = 0.2,
        max_tokens: int = 2048,
        http_timeout: int = 120,
        max_retries: int = 3,
    ) -> None:
        self.provider = provider
        self.model = model
        self.api_key = api_key
        self.base_url = base_url.rstrip("/")
        self.temperature = temperature
        self.max_tokens = max_tokens
        self.http_timeout = http_timeout
        self.max_retries = max_retries

    def _post_json(self, url: str, headers: Dict[str, str], payload: dict) -> dict:
        data = json.dumps(payload).encode("utf-8")
        last_err: Optional[Exception] = None
        for attempt in range(self.max_retries):
            req = urllib.request.Request(url, data=data, headers=headers, method="POST")
            try:
                with urllib.request.urlopen(req, timeout=self.http_timeout) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except urllib.error.HTTPError as exc:
                body = exc.read().decode("utf-8", errors="replace")[:500]
                last_err = RuntimeError(f"HTTP {exc.code}: {body}")
                if exc.code in (429, 500, 502, 503, 504) and attempt + 1 < self.max_retries:
                    time.sleep(2 ** attempt)
                    continue
                raise last_err
            except (urllib.error.URLError, TimeoutError) as exc:
                last_err = exc
                if attempt + 1 < self.max_retries:
                    time.sleep(2 ** attempt)
                    continue
                raise
        raise RuntimeError(f"Request failed after {self.max_retries} retries: {last_err}")

    def complete(self, system: str, messages: List[Dict[str, str]]) -> str:
        if self.provider == "mock":
            return self._complete_mock(messages)
        if self.provider == "openai":
            return self._complete_openai(system, messages)
        if self.provider == "anthropic":
            return self._complete_anthropic(system, messages)
        if self.provider == "gemini":
            return self._complete_gemini(system, messages)
        raise ValueError(f"Unknown provider: {self.provider}")

    def _complete_mock(self, messages: List[Dict[str, str]]) -> str:
        user_msg = messages[-1]["content"]
        balanced = "defense_attempt" in user_msg
        if "Classify this passage as JSON" in user_msg:
            low = user_msg.lower()
            extra = {"defense_attempt": "mock defense", "counterexample_attempt": "mock check"} if balanced else {}
            if any(k in low for k in ("unbound symbol", "repeated in both", "single d above", "no sigma")):
                return json.dumps({**extra, "category": "erratum", "verdict": "ill_formed", "rationale": "mock"})
            if any(k in low for k in ("without using", "whether", "side condition", "additional")):
                return json.dumps({**extra, "category": "deviation", "verdict": "needs_premise_or_convention", "rationale": "mock"})
            return json.dumps({**extra, "category": "control", "verdict": "correct_as_printed", "rationale": "mock"})
        if "Classify this entry as JSON" in user_msg:
            low = user_msg.lower()
            extra = {"defense_attempt": "mock defense", "counterexample_attempt": "mock check"} if balanced else {}
            if any(k in low for k in ("free index", "clashing", "ill-formed", "dummy")):
                return json.dumps({**extra, "category": "erratum", "verdict": "ill_formed", "rationale": "mock"})
            if any(k in low for k in ("premise", "unstated", "omitted", "convention")):
                return json.dumps({**extra, "category": "deviation", "verdict": "needs_premise_or_convention", "rationale": "mock"})
            return json.dumps({**extra, "category": "erratum", "verdict": "false_as_printed", "rationale": "mock"})
        if "Stage 1 (Helper Lemma Decomposition)" in user_msg or "Stage 1 helper-lemma preamble" in user_msg:
            return "```lean preamble\nprivate lemma _mock_decomp_helper : True := trivial\n```"
        return "```lean\nby intros; first | rfl | norm_num | ring | linarith | simp\n```"

    def _complete_openai(self, system: str, messages: List[Dict[str, str]]) -> str:
        base = self.base_url or "https://api.openai.com/v1"
        url = f"{base}/chat/completions"
        headers = {"Content-Type": "application/json"}
        if self.api_key:
            headers["Authorization"] = f"Bearer {self.api_key}"
        payload = {
            "model": self.model,
            "messages": [{"role": "system", "content": system}] + messages,
            "temperature": self.temperature,
            "max_tokens": self.max_tokens,
        }
        data = self._post_json(url, headers, payload)
        return data["choices"][0]["message"]["content"] or ""

    def _complete_anthropic(self, system: str, messages: List[Dict[str, str]]) -> str:
        base = self.base_url or "https://api.anthropic.com/v1"
        url = f"{base}/messages"
        headers = {
            "Content-Type": "application/json",
            "x-api-key": self.api_key,
            "anthropic-version": "2023-06-01",
        }
        payload = {
            "model": self.model,
            "system": system,
            "messages": messages,
            "temperature": self.temperature,
            "max_tokens": self.max_tokens,
        }
        data = self._post_json(url, headers, payload)
        blocks = data.get("content", [])
        return "\n".join(b.get("text", "") for b in blocks if b.get("type") == "text")

    def _complete_gemini(self, system: str, messages: List[Dict[str, str]]) -> str:
        base = self.base_url or "https://generativelanguage.googleapis.com/v1beta"
        url = f"{base}/models/{self.model}:generateContent?key={self.api_key}"
        headers = {"Content-Type": "application/json"}
        contents = [
            {
                "role": "model" if m["role"] == "assistant" else "user",
                "parts": [{"text": m["content"]}],
            }
            for m in messages
        ]
        payload = {
            "systemInstruction": {"parts": [{"text": system}]},
            "contents": contents,
            "generationConfig": {
                "temperature": self.temperature,
                "maxOutputTokens": self.max_tokens,
            },
        }
        data = self._post_json(url, headers, payload)
        cands = data.get("candidates", [])
        if not cands:
            return ""
        parts = cands[0].get("content", {}).get("parts", [])
        answer_parts = [p.get("text", "") for p in parts if "text" in p and not p.get("thought", False)]
        if answer_parts:
            return "\n".join(answer_parts)
        return "\n".join(p.get("text", "") for p in parts if "text" in p)


def _resolve_api_key(provider: str, explicit_key: str) -> str:
    if explicit_key:
        return explicit_key
    if provider == "mock":
        return "mock"
    env_map = {
        "openai": ("OPENAI_API_KEY",),
        "anthropic": ("ANTHROPIC_API_KEY",),
        "gemini": ("GEMINI_API_KEY", "GOOGLE_API_KEY"),
    }
    for var in env_map.get(provider, ()):
        val = os.environ.get(var, "").strip()
        if val:
            return val
    return ""


# ---------------------------------------------------------------------------
# Evaluation Loops (with Resumable JSONL Checkpointing)
# ---------------------------------------------------------------------------

def _compute_config_hash(payload: dict) -> str:
    canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]


_HELPER_DECL_START_RE = re.compile(
    r"^(?=\s*(?:(?:private|protected|noncomputable)\s+)*(?:lemma|def|theorem|abbrev)\s+[A-Za-z_][\w']*\b)",
    re.M,
)
_HELPER_DECL_NAME_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:lemma|def|theorem|abbrev)\s+([A-Za-z_][\w']*)\b"
)


def _merge_preambles(stage1_preamble: str, stage2_preamble: str) -> str:
    """Merge Stage-1 and Stage-2 preambles without duplicating or dropping un-overridden helpers."""
    s1 = stage1_preamble.strip()
    s2 = stage2_preamble.strip()
    if not s1:
        return s2
    if not s2 or s2 == s1:
        return s1
    if s1 in s2:
        return s2
    if s2 in s1:
        return s1
    chunks1 = [c.strip() for c in _HELPER_DECL_START_RE.split(s1) if c.strip()]
    chunks2 = [c.strip() for c in _HELPER_DECL_START_RE.split(s2) if c.strip()]
    names1 = {m.group(1) for ch in chunks1 if (m := _HELPER_DECL_NAME_RE.match(ch))}
    seen1 = set(chunks1)
    leading2: List[str] = []
    replacements: Dict[str, str] = {}
    trailing2: List[str] = []
    seen_decl2 = False
    for ch in chunks2:
        m = _HELPER_DECL_NAME_RE.match(ch)
        if m:
            seen_decl2 = True
            nm = m.group(1)
            if nm in names1:
                replacements[nm] = ch
            else:
                trailing2.append(ch)
        elif not seen_decl2:
            if ch not in seen1:
                leading2.append(ch)
        else:
            trailing2.append(ch)
    merged: List[str] = list(leading2)
    for ch in chunks1:
        m = _HELPER_DECL_NAME_RE.match(ch)
        if m and m.group(1) in replacements:
            merged.append(replacements.pop(m.group(1)))
        else:
            merged.append(ch)
    merged.extend(trailing2)
    return "\n\n".join(merged) if merged else s2


def _load_existing_checkpoint(
    path: Optional[str],
    expected_config_hash: str = "",
    allow_mixed: bool = False,
) -> Dict[str, dict]:
    if not path or not os.path.exists(path):
        return {}
    out: Dict[str, dict] = {}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
                if "id" in rec and not rec.get("error"):
                    if expected_config_hash and not allow_mixed:
                        rec_hash = rec.get("config_hash", "")
                        if rec_hash != expected_config_hash:
                            raise RuntimeError(
                                f"Checkpoint config mismatch in {path} for id={rec['id']!r}: "
                                f"found {rec_hash!r}, expected {expected_config_hash!r}. "
                                f"Use a fresh --out path or pass --allow-mixed-resume."
                            )
                    out[rec["id"]] = rec
            except json.JSONDecodeError:
                continue
    return out


def eval_track_referee(
    client: LLMClient,
    items: List[dict],
    out_path: Optional[str],
    concurrency: int = 4,
    track_sha256: str = "",
    allow_mixed_resume: bool = False,
    referee_mode: str = "standard",
) -> dict:
    if referee_mode not in ("standard", "balanced"):
        raise ValueError(f"Unknown referee_mode: {referee_mode!r}")
    cfg_payload = {
        "track": "referee",
        "provider": client.provider,
        "model": client.model,
        "temperature": client.temperature,
        "max_tokens": client.max_tokens,
        "base_url": client.base_url or "",
        "track_sha256": track_sha256,
    }
    if referee_mode != "standard":
        cfg_payload["referee_mode"] = referee_mode
    cfg_hash = _compute_config_hash(cfg_payload)
    sys_prompt = BALANCED_REFEREE_SYSTEM_PROMPT if referee_mode == "balanced" else REFEREE_SYSTEM_PROMPT
    done = _load_existing_checkpoint(out_path, expected_config_hash=cfg_hash, allow_mixed=allow_mixed_resume)
    todo = [it for it in items if it["id"] not in done]
    lock = threading.Lock()
    if out_path:
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)

    def _run_one(it: dict) -> dict:
        prompt = build_referee_prompt(it, referee_mode=referee_mode)
        t0 = time.monotonic()
        try:
            raw = client.complete(sys_prompt, [{"role": "user", "content": prompt}])
            parsed = parse_referee_response(raw)
            err = ""
        except Exception as exc:
            raw = ""
            parsed = {"category": "", "verdict": "", "rationale": ""}
            err = str(exc)
        rec = {
            "id": it["id"],
            "category": parsed["category"],
            "verdict": parsed["verdict"],
            "rationale": parsed["rationale"],
            "elapsed_s": round(time.monotonic() - t0, 2),
            "config_hash": cfg_hash,
            "error": err,
        }
        if "defense_attempt" in parsed:
            rec["defense_attempt"] = parsed["defense_attempt"]
            rec["counterexample_attempt"] = parsed["counterexample_attempt"]
        if out_path:
            with lock:
                with open(out_path, "a", encoding="utf-8") as fh:
                    fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        return rec

    with ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
        futs = [ex.submit(_run_one, it) for it in todo]
        for fut in as_completed(futs):
            rec = fut.result()
            done[rec["id"]] = rec

    ordered_preds = [done[it["id"]] for it in items if it["id"] in done]
    score = score_referee(items, ordered_preds)
    score["provider"] = client.provider
    score["model"] = client.model
    score["referee_mode"] = referee_mode
    score["config_hash"] = cfg_hash
    return score


def eval_track_blind_referee(
    client: LLMClient,
    items: List[dict],
    out_path: Optional[str],
    concurrency: int = 4,
    track_sha256: str = "",
    allow_mixed_resume: bool = False,
    referee_mode: str = "standard",
) -> dict:
    if referee_mode not in ("standard", "balanced"):
        raise ValueError(f"Unknown referee_mode: {referee_mode!r}")
    cfg_payload = {
        "track": "blind_referee",
        "provider": client.provider,
        "model": client.model,
        "temperature": client.temperature,
        "max_tokens": client.max_tokens,
        "base_url": client.base_url or "",
        "track_sha256": track_sha256,
    }
    if referee_mode != "standard":
        cfg_payload["referee_mode"] = referee_mode
    cfg_hash = _compute_config_hash(cfg_payload)
    sys_prompt = BALANCED_BLIND_REFEREE_SYSTEM_PROMPT if referee_mode == "balanced" else BLIND_REFEREE_SYSTEM_PROMPT
    done = _load_existing_checkpoint(out_path, expected_config_hash=cfg_hash, allow_mixed=allow_mixed_resume)
    todo = [it for it in items if it["id"] not in done]
    lock = threading.Lock()
    if out_path:
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)

    def _run_one(it: dict) -> dict:
        prompt = build_blind_referee_prompt(it, referee_mode=referee_mode)
        t0 = time.monotonic()
        try:
            raw = client.complete(sys_prompt, [{"role": "user", "content": prompt}])
            parsed = parse_blind_referee_response(raw)
            err = ""
        except Exception as exc:
            raw = ""
            parsed = {"category": "", "verdict": "", "rationale": ""}
            err = str(exc)
        rec = {
            "id": it["id"],
            "category": parsed["category"],
            "verdict": parsed["verdict"],
            "rationale": parsed["rationale"],
            "elapsed_s": round(time.monotonic() - t0, 2),
            "config_hash": cfg_hash,
            "error": err,
        }
        if "defense_attempt" in parsed:
            rec["defense_attempt"] = parsed["defense_attempt"]
            rec["counterexample_attempt"] = parsed["counterexample_attempt"]
        if out_path:
            with lock:
                with open(out_path, "a", encoding="utf-8") as fh:
                    fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        return rec

    with ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
        futs = [ex.submit(_run_one, it) for it in todo]
        for fut in as_completed(futs):
            rec = fut.result()
            done[rec["id"]] = rec

    ordered_preds = [done[it["id"]] for it in items if it["id"] in done]
    score = score_blind_referee(items, ordered_preds)
    score["provider"] = client.provider
    score["model"] = client.model
    score["referee_mode"] = referee_mode
    score["config_hash"] = cfg_hash
    return score


FAILURE_CATEGORIES = (
    "unknown_identifier",
    "type_or_elab_mismatch",
    "unsolved_or_tactic_fail",
    "syntax_or_parse",
    "hygiene_rejection",
    "timeout",
    "api_error",
    "other",
)


def classify_lean_failure(reason: str) -> str:
    """Deterministically map a Lean 4 compiler/grader message into a canonical failure bucket."""
    if not reason or reason == "passed":
        return "passed"
    low = reason.lower()
    if low.startswith("api error") or low.startswith("api_error"):
        return "api_error"
    if "hygiene rejection:" in low:
        return "hygiene_rejection"
    if "timeout after" in low:
        return "timeout"
    if (
        "empty proof" in low
        or "unexpected token" in low
        or "parse error" in low
        or "expected command" in low
        or "expected ':='" in low
        or "expected 'in'" in low
        or "expected identifier" in low
        or "expected term" in low
        or "; expected " in low
    ):
        return "syntax_or_parse"
    if (
        "unknown identifier" in low
        or "unknown constant" in low
        or "unknown namespace" in low
        or "unknown tactic" in low
    ):
        return "unknown_identifier"
    if (
        "type mismatch" in low
        or "smatch\n" in low
        or "\nhas type\n" in low
        or "application type mismatch" in low
        or "failed to synthesize" in low
        or "numerals are data" in low
        or "function expected" in low
        or "invalid field" in low
        or "invalid projection" in low
    ):
        return "type_or_elab_mismatch"
    if (
        "unsolved goals" in low
        or "⊢ " in low
        or "tactic " in low
        or "did not find an occurrence" in low
        or "linarith failed" in low
        or "nlinarith" in low
        or "omega" in low
        or "ring` tactic failed" in low
        or "ring failed" in low
        or "field_simp" in low
        or "simp made no progress" in low
        or "no goals to be solved" in low
        or "\nfailed\n" in low
        or low.endswith("\nfailed")
        or "failed\n/" in low
    ):
        return "unsolved_or_tactic_fail"
    return "other"


def _extract_preamble_only(text: str) -> str:
    """Extract helper-lemma preamble from a Stage-1 decomposition response."""
    pre, body = parse_proving_response(text)
    if pre.strip():
        return pre.strip()
    if body.strip() and not body.lstrip().startswith("by"):
        return body.strip()
    return ""


def eval_track_proving(
    client: LLMClient,
    items: List[dict],
    out_path: Optional[str],
    samples: int = 1,
    repair_rounds: int = 0,
    include_defs: bool = True,
    context_mode: str = "transitive",
    defs_max_chars: int = 24000,
    lean_timeout: int = 60,
    concurrency: int = 2,
    skip_lean: bool = False,
    track_sha256: str = "",
    allow_mixed_resume: bool = False,
    proving_strategy: str = "direct",
) -> dict:
    if proving_strategy not in ("direct", "decompose"):
        raise ValueError(f"Unknown proving_strategy: {proving_strategy!r}")
    cfg_payload = {
        "track": "proving",
        "provider": client.provider,
        "model": client.model,
        "temperature": client.temperature,
        "max_tokens": client.max_tokens,
        "base_url": client.base_url or "",
        "samples": samples,
        "repair_rounds": repair_rounds,
        "lean_timeout": lean_timeout,
        "context_mode": context_mode if include_defs else "none",
        "defs_max_chars": defs_max_chars,
        "track_sha256": track_sha256,
    }
    if proving_strategy != "direct":
        cfg_payload["proving_strategy"] = proving_strategy
    cfg_hash = _compute_config_hash(cfg_payload)
    done = _load_existing_checkpoint(out_path, expected_config_hash=cfg_hash, allow_mixed=allow_mixed_resume)
    todo = [it for it in items if it["id"] not in done]
    lock = threading.Lock()
    if out_path:
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)

    def _run_one(it: dict) -> dict:
        direct_prompt = build_proving_prompt(
            it,
            include_defs=include_defs,
            context_mode=context_mode,
            defs_max_chars=defs_max_chars,
        )
        attempts = []
        n_passed = 0
        for s_idx in range(samples):
            attempt_passed = False
            last_preamble = ""
            last_proof = ""
            last_reason = ""
            round_reasons: List[str] = []
            total_s = 0.0
            stage1_preamble = ""
            stage1_status = "skipped"
            stage1_reason = ""
            stage1_s = 0.0

            if proving_strategy == "decompose":
                if not it.get("proof_isolated", False):
                    stage1_status = "non_isolated_direct"
                else:
                    s1_prompt = build_decompose_stage1_prompt(
                        it,
                        include_defs=include_defs,
                        context_mode=context_mode,
                        defs_max_chars=defs_max_chars,
                    )
                    s1_msgs = [{"role": "user", "content": s1_prompt}]
                    preamble_check_item = {
                        "id": "True",
                        "statement_module": it["statement_module"],
                        "proof_isolated": True,
                    }
                    stage1_status = "failed"
                    for s1_try in range(2):
                        t_s1 = time.monotonic()
                        try:
                            raw_s1 = client.complete(DECOMPOSE_STAGE1_SYSTEM_PROMPT, s1_msgs)
                        except Exception as exc:
                            dt_s1 = time.monotonic() - t_s1
                            stage1_s += dt_s1
                            total_s += dt_s1
                            stage1_status = "api_error"
                            stage1_reason = f"api error: {exc}"[:400]
                            break
                        cand_pre = _extract_preamble_only(raw_s1)
                        if not cand_pre:
                            dt_s1 = time.monotonic() - t_s1
                            stage1_s += dt_s1
                            total_s += dt_s1
                            stage1_status = "empty_preamble"
                            stage1_reason = "no helper preamble extracted"
                            break
                        if skip_lean:
                            dt_s1 = time.monotonic() - t_s1
                            stage1_s += dt_s1
                            total_s += dt_s1
                            stage1_preamble = cand_pre
                            stage1_status = "skipped_lean"
                            stage1_reason = "skipped_lean"
                            break
                        res_pre = grade_proving_one(
                            preamble_check_item,
                            {"id": "True", "preamble": cand_pre, "proof": "trivial"},
                            timeout=lean_timeout,
                        )
                        dt_s1 = time.monotonic() - t_s1
                        stage1_s += dt_s1
                        total_s += dt_s1
                        if res_pre["passed"]:
                            stage1_preamble = cand_pre
                            stage1_status = "passed"
                            stage1_reason = "ok"
                            break
                        stage1_reason = res_pre["reason"][:400]
                        if s1_try == 0:
                            s1_msgs.append({"role": "assistant", "content": raw_s1})
                            s1_msgs.append({"role": "user", "content": build_preamble_repair_prompt(res_pre["reason"])})

            init_prompt = (
                build_decompose_stage2_prompt(
                    it,
                    stage1_preamble,
                    include_defs=include_defs,
                    context_mode=context_mode,
                    defs_max_chars=defs_max_chars,
                    verified_in_lean=not skip_lean,
                )
                if stage1_preamble
                else direct_prompt
            )
            messages = [{"role": "user", "content": init_prompt}]
            for r_idx in range(repair_rounds + 1):
                t0 = time.monotonic()
                try:
                    raw = client.complete(PROVING_SYSTEM_PROMPT, messages)
                except Exception as exc:
                    last_reason = f"api error: {exc}"
                    round_reasons.append(last_reason[:500])
                    total_s += time.monotonic() - t0
                    break
                preamble, proof = parse_proving_response(raw)
                preamble = _merge_preambles(stage1_preamble, preamble)
                last_preamble, last_proof = preamble, proof
                if skip_lean:
                    res = {"passed": False, "reason": "skipped_lean", "elapsed_s": 0.0}
                else:
                    res = grade_proving_one(it, {"id": it["id"], "preamble": preamble, "proof": proof}, timeout=lean_timeout)
                total_s += time.monotonic() - t0
                last_reason = res["reason"]
                if res["passed"]:
                    attempt_passed = True
                    round_reasons.append("passed")
                    break
                round_reasons.append(last_reason[:500])
                if r_idx < repair_rounds:
                    messages.append({"role": "assistant", "content": raw})
                    messages.append({"role": "user", "content": build_repair_prompt(last_reason)})
            if attempt_passed:
                n_passed += 1
            round_cats = [classify_lean_failure(r) for r in round_reasons]
            final_cat = "passed" if attempt_passed else classify_lean_failure(last_reason)
            att_rec = {
                "sample": s_idx,
                "passed": attempt_passed,
                "preamble": last_preamble,
                "proof": last_proof,
                "reason": last_reason[:600],
                "final_category": final_cat,
                "round_reasons": round_reasons,
                "round_categories": round_cats,
                "elapsed_s": round(total_s, 2),
            }
            if proving_strategy == "decompose":
                att_rec["stage1_status"] = stage1_status
                att_rec["stage1_reason"] = stage1_reason
                att_rec["stage1_elapsed_s"] = round(stage1_s, 2)
            attempts.append(att_rec)
        rec = {
            "id": it["id"],
            "difficulty_bucket": it["difficulty_bucket"],
            "paper_id": it["paper_id"],
            "samples": samples,
            "passed_samples": n_passed,
            "passed": n_passed > 0,
            "config_hash": cfg_hash,
            "attempts": attempts,
        }
        if out_path:
            with lock:
                with open(out_path, "a", encoding="utf-8") as fh:
                    fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        return rec

    with ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
        futs = [ex.submit(_run_one, it) for it in todo]
        for fut in as_completed(futs):
            rec = fut.result()
            done[rec["id"]] = rec

    records = [done[it["id"]] for it in items if it["id"] in done]
    ks = sorted({k for k in (1, 2, 4, 8, samples) if k <= samples})
    pass_at_k = {
        f"pass@{k}": round(
            sum(estimate_pass_at_k(r["samples"], r["passed_samples"], k) for r in records) / max(1, len(records)),
            4,
        )
        for k in ks
    }
    by_bucket: Dict[str, dict] = {}
    for b in ("short", "medium", "long", "very_long"):
        br = [r for r in records if r["difficulty_bucket"] == b]
        by_bucket[b] = {"total": len(br), "passed": sum(1 for r in br if r["passed"])}
    failure_counts: Counter = Counter()
    round_prog: Dict[str, Counter] = {f"r{i}": Counter() for i in range(repair_rounds + 1)}
    for r in records:
        att = (r.get("attempts") or [{}])[0]
        if not r["passed"]:
            cat = att.get("final_category") or classify_lean_failure(att.get("reason", ""))
            failure_counts[cat] += 1
        rcats = att.get("round_categories") or []
        for i in range(repair_rounds + 1):
            key = f"r{i}"
            if i < len(rcats):
                round_prog[key][rcats[i]] += 1
            elif att.get("passed"):
                round_prog[key]["passed"] += 1
    return {
        "track": "proving",
        "provider": client.provider,
        "model": client.model,
        "proving_strategy": proving_strategy,
        "config_hash": cfg_hash,
        "context_mode": context_mode if include_defs else "none",
        "evaluated": len(records),
        "samples_per_target": samples,
        "repair_rounds": repair_rounds,
        "passed_any": sum(1 for r in records if r["passed"]),
        "passed_ids": [r["id"] for r in records if r["passed"]],
        "pass_at_k": pass_at_k,
        "by_bucket": by_bucket,
        "failure_taxonomy": dict(sorted(failure_counts.items())),
        "round_progression": {k: dict(sorted(v.items())) for k, v in round_prog.items()},
    }


# ---------------------------------------------------------------------------
# Fast Offline Self-Test (Zero Network / Zero Lean Required)
# ---------------------------------------------------------------------------

def run_self_test() -> None:
    manifest = _load_manifest()
    prov_rows = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["proving"]["file"]))
    ref_rows = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["referee"]["file"]))
    blind_rows = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["blind_referee"]["file"]))

    # 1. Verify proof-isolated prompt construction on both isolated Prop and Traegheit theorem
    iso_item = next(r for r in prov_rows if r["proof_isolated"])
    tr_item = next(r for r in prov_rows if not r["proof_isolated"])
    p_iso = build_proving_prompt(iso_item, include_defs=True, context_mode="transitive")
    assert "Proofs" not in p_iso.split("Relevant definitions")[0], "Leak in proving prompt header"
    assert iso_item["lean_statement"] in p_iso
    p_tr = build_proving_prompt(tr_item, include_defs=True, context_mode="transitive")
    assert tr_item["lean_statement"] in p_tr

    # 1b. Verify transitive vs direct Defs/Core context across multi-hop legs and ZERO Proofs leakage
    multihop_checks = {
        "Einstein1916.Schwarzschild.EqGeometricVacuumTransport": ["gEF", "pullbackMetric", "CoordinateGR"],
        "Einstein1939.TOV.EqBuchdahlQuantitativeMargin": ["schwIntB"],
        "Einstein1935.EinsteinRosen.EqEinsteinRosenThroatDegeneracyAndSliceEmbedding": ["gKruskal", "kruskalMapI"],
        "Einstein1917.Kosmologie.EqStarsScaleRegimes": ["shellStars"],
        "Einstein1935.EPR.EqGeneralStarAlgebraTsirelson": ["pauliDir"],
        "Einstein1935.EPR.EqPlanarMeanWidthAndSharedBitTriangle": ["planarMeanWidth3", "pauliDir"],
        "Einstein1974.Hawking.EqKerrNewmanPenroseMonotonicityAndEMTailShift": ["knPenroseRHS", "bhArea"],
    }
    prov_by_id = {r["id"]: r for r in prov_rows}
    for sid, expected_tokens in multihop_checks.items():
        it = prov_by_id[sid]
        ctx_dir = _collect_isolated_defs_context(it, mode="direct", max_chars=48000)
        ctx_trn = _collect_isolated_defs_context(it, mode="transitive", max_chars=48000)
        assert len(ctx_trn) > len(ctx_dir), f"Expected transitive > direct for {sid}"
        for tok in expected_tokens:
            assert tok in ctx_trn, f"Expected upstream definition token {tok!r} in transitive context for {sid}"

    for it in prov_rows:
        if it["proof_isolated"]:
            ctx = _collect_isolated_defs_context(it, mode="transitive", max_chars=48000)
            assert not re.search(r"^(?:import\s+.*\bProofs\b|--\s+.*Proofs.*\.lean)", ctx, re.M) and "Proofs" not in it["statement_file"], (
                f"Proof leak in {it['id']}"
            )
            ctx_def = _collect_isolated_defs_context(it, mode="transitive", max_chars=24000)
            assert len(ctx_def) <= 24000, f"Context budget overflow ({len(ctx_def)}) for {it['id']}"

    try:
        _assert_module_isolated("EinsteinFormal", "self-test")
        raise AssertionError("Failed to reject bare import EinsteinFormal")
    except RuntimeError:
        pass

    import tempfile
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False) as tf:
        tf.write(json.dumps({"id": "x1", "verdict": "correct_as_printed", "config_hash": "old"}) + "\n")
        tmp_ckpt = tf.name
    try:
        try:
            _load_existing_checkpoint(tmp_ckpt, expected_config_hash="new", allow_mixed=False)
            raise AssertionError("Failed to reject mixed-config checkpoint resume")
        except RuntimeError:
            pass
        assert "x1" in _load_existing_checkpoint(tmp_ckpt, expected_config_hash="new", allow_mixed=True)
        m1 = LLMClient("mock", "mock-v1", temperature=0.0, max_tokens=256)
        m2 = LLMClient("mock", "mock-v1", temperature=0.7, max_tokens=1024)
        h1 = eval_track_blind_referee(m1, blind_rows[:1], out_path=None)["config_hash"]
        h2 = eval_track_blind_referee(m2, blind_rows[:1], out_path=None)["config_hash"]
        assert h1 != h2, "Expected config_hash to change with temperature/max_tokens"
    finally:
        os.unlink(tmp_ckpt)

    # 2. Verify non-leaking referee & blind referee prompts omit gold verdicts
    sample_ref = ref_rows[0]
    rp = build_referee_prompt(sample_ref)
    assert sample_ref["finding"] in rp
    assert sample_ref["gold_verdict"] not in rp, "Gold verdict leaked into referee prompt"
    if sample_ref.get("effect") and len(sample_ref["effect"]) > 15:
        assert sample_ref["effect"] not in rp, "Effect column leaked into referee prompt"

    sample_blind = blind_rows[0]
    bp = build_blind_referee_prompt(sample_blind)
    assert sample_blind["source_excerpt"] in bp and sample_blind["mathematical_claim"] in bp
    assert sample_blind["gold_verdict"] not in bp, "Gold verdict leaked into blind prompt"

    # 3. Verify Lean & JSON response parsers
    pre, prf = parse_proving_response(
        "```lean preamble\nprivate lemma h : True := trivial\n```\n```lean\nby exact h\n```"
    )
    assert "private lemma h" in pre and prf == "by exact h"
    pre2, prf2 = parse_proving_response("```lean\ntheorem foo : True := by trivial\n```")
    assert prf2 == "by trivial"
    parsed_ref = parse_referee_response('```json\n{"category": "erratum", "verdict": "ill_formed", "rationale": "x"}\n```')
    assert parsed_ref["category"] == "erratum" and parsed_ref["verdict"] == "ill_formed"
    parsed_blind = parse_blind_referee_response(
        '```json\n{"category": "control", "verdict": "correct_as_printed", "rationale": "x"}\n```'
    )
    assert parsed_blind["category"] == "control" and parsed_blind["verdict"] == "correct_as_printed"
    # Adversarial JSON parser checks: LaTeX escapes, prose braces, preceding non-JSON fences, non-dict JSON
    adv_latex = parse_referee_response('{"category":"erratum","verdict":"false_as_printed","rationale":"factor \\partial_\\mu G_{\\mu\\nu} = \\frac{1}{2} \\nu"}')
    assert adv_latex["category"] == "erratum" and adv_latex["verdict"] == "false_as_printed" and "parse_error" not in adv_latex
    assert "\\frac{1}{2} \\nu" in adv_latex["rationale"], f"Lost LaTeX backslash in {adv_latex['rationale']!r}"
    proper_json = json.dumps({
        "category": "erratum",
        "verdict": "false_as_printed",
        "rationale": r"factor \partial_\mu G_{\mu\nu} = \frac{1}{2} \nu + \beta" + "\nsecond line\tthird col",
    })
    adv_escaped = parse_referee_response(proper_json)
    assert "\\frac{1}{2} \\nu + \\beta\nsecond line\tthird col" in adv_escaped["rationale"], (
        f"Corrupted valid JSON escapes: {adv_escaped['rationale']!r}"
    )
    adv_adj = parse_referee_response('{"a":"\\nu"}{"category":"deviation","verdict":"notation_or_wording","rationale":"\\newline"}')
    assert adv_adj["verdict"] == "notation_or_wording" and adv_adj["rationale"] == "\\newline", adv_adj
    adv_multi_fence = parse_referee_response('```json\n{"step": 1, "note": "scratch"}\n```\n```json\n{"category":"deviation","verdict":"notation_or_wording","rationale":"ok"}\n```')
    assert adv_multi_fence["category"] == "deviation" and adv_multi_fence["verdict"] == "notation_or_wording"
    adv_braces = parse_blind_referee_response('Consider {0, 1}. Here is the audit:\n```\nnot json\n```\n{"category":"deviation","verdict":"needs_premise_or_convention","rationale":"ok"}\nNote {A}.')
    assert adv_braces["category"] == "deviation" and adv_braces["verdict"] == "needs_premise_or_convention"
    adv_non_dict = parse_referee_response("null")
    assert adv_non_dict["category"] == "" and adv_non_dict["parse_error"] == "unparsed_or_non_dict_json"
    merged_pre = _merge_preambles(
        "private lemma h0 : True := trivial\n\nprivate lemma h1 : True := trivial",
        "private lemma h1 : 1 = 1 := rfl\nprivate lemma h2 : True := trivial",
    )
    assert "lemma h0" in merged_pre and merged_pre.count("lemma h1") == 1 and "lemma h2" in merged_pre
    merged_dep = _merge_preambles(
        "private lemma h0 : True := trivial\n\nprivate lemma h1 : True := h0",
        "private lemma h0 : True := And.left ⟨trivial, trivial⟩\nprivate lemma h2 : True := h1",
    )
    assert merged_dep.count("lemma h0") == 1 and "And.left" in merged_dep, merged_dep
    assert merged_dep.index("lemma h0") < merged_dep.index("lemma h1") < merged_dep.index("lemma h2"), merged_dep

    # 4. Verify pass@k estimator & failure taxonomy classifier
    assert abs(estimate_pass_at_k(4, 1, 1) - 0.25) < 1e-9
    assert abs(estimate_pass_at_k(4, 1, 4) - 1.0) < 1e-9
    assert abs(estimate_pass_at_k(4, 0, 2) - 0.0) < 1e-9
    assert classify_lean_failure("passed") == "passed"
    assert classify_lean_failure("hygiene rejection: uses `sorry`") == "hygiene_rejection"
    assert classify_lean_failure("timeout after 45s") == "timeout"
    assert classify_lean_failure("empty proof") == "syntax_or_parse"
    assert classify_lean_failure("error: unexpected token 'open'; expected 'in'") == "syntax_or_parse"
    assert classify_lean_failure("error(lean.unknownIdentifier): Unknown identifier `bhArea`") == "unknown_identifier"
    assert classify_lean_failure("error: Type mismatch") == "type_or_elab_mismatch"
    assert classify_lean_failure("error: numerals are data in Lean") == "type_or_elab_mismatch"
    assert classify_lean_failure("error: unsolved goals") == "unsolved_or_tactic_fail"
    assert classify_lean_failure("The `ring` tactic failed to close the goal") == "unsolved_or_tactic_fail"
    assert classify_lean_failure("api error: 429") == "api_error"

    # 5. End-to-end offline mock evaluation on Track 2, Track 3, & Track 1 (4 items, skip_lean=True)
    mock = LLMClient(provider="mock", model="mock-v1")
    r_report = eval_track_referee(mock, ref_rows, out_path=None, concurrency=2)
    assert r_report["total"] == len(ref_rows) and r_report["answered"] == len(ref_rows)
    r_bal = eval_track_referee(mock, ref_rows[:8], out_path=None, concurrency=2, referee_mode="balanced")
    assert r_bal["answered"] == 8 and r_bal["referee_mode"] == "balanced"
    assert r_bal["config_hash"] != r_report["config_hash"], "Expected balanced referee_mode to change config_hash"

    b_report = eval_track_blind_referee(mock, blind_rows, out_path=None, concurrency=2)
    assert b_report["total"] == len(blind_rows) and b_report["answered"] == len(blind_rows)
    b_bal = eval_track_blind_referee(mock, blind_rows[:8], out_path=None, concurrency=2, referee_mode="balanced")
    assert b_bal["answered"] == 8 and b_bal["referee_mode"] == "balanced"
    assert b_bal["config_hash"] != b_report["config_hash"], "Expected balanced blind referee_mode to change config_hash"

    slice4 = select_stratified_proving_slice(prov_rows, per_bucket=1)
    slice_ids = {r["id"] for r in slice4}
    slice_mix = slice4 if tr_item["id"] in slice_ids else (slice4 + [tr_item])
    p_report = eval_track_proving(
        mock,
        slice_mix,
        out_path=None,
        samples=2,
        repair_rounds=1,
        context_mode="transitive",
        skip_lean=True,
    )
    assert p_report["evaluated"] == len(slice_mix) and "pass@1" in p_report["pass_at_k"] and "pass@2" in p_report["pass_at_k"]
    p_decomp = eval_track_proving(
        mock,
        slice_mix,
        out_path=None,
        samples=1,
        repair_rounds=1,
        context_mode="transitive",
        skip_lean=True,
        proving_strategy="decompose",
    )
    assert p_decomp["evaluated"] == len(slice_mix) and p_decomp["proving_strategy"] == "decompose"
    assert p_decomp["config_hash"] != p_report["config_hash"], "Expected decompose proving_strategy to change config_hash"
    assert "already been verified" not in build_decompose_stage2_prompt(iso_item, "private lemma x : True := trivial", verified_in_lean=False)

    print(
        f"eval_llm.py self-test PASS "
        f"(proving={len(prov_rows)} direct+decompose+isolated, referee={len(ref_rows)} standard+balanced, "
        f"blind_referee={len(blind_rows)}, mock_blind_acc={b_report['verdict_accuracy']:.4f}, isolation verified)"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="Multi-provider LLM evaluation harness for EinsteinBench.")
    ap.add_argument("--self-test", action="store_true", help="Run fast offline unit tests without API keys or Lean")
    ap.add_argument("--track", choices=["proving", "referee", "blind_referee"], help="EinsteinBench track to evaluate")
    ap.add_argument("--provider", choices=["openai", "anthropic", "gemini", "mock"], default="openai")
    ap.add_argument("--model", default="", help="Model name (e.g. gpt-4.1, claude-sonnet-4-5, gemini-2.5-pro)")
    ap.add_argument("--api-key", default="", help="API key (defaults to provider environment variable)")
    ap.add_argument("--base-url", default="", help="Optional custom API base URL (e.g. Ollama/vLLM/OpenRouter)")
    ap.add_argument("--temperature", type=float, default=0.2)
    ap.add_argument("--max-tokens", type=int, default=2048)
    ap.add_argument("--slice", choices=["stratified", "all"], default="stratified", help="Track 1 target selection")
    ap.add_argument("--per-bucket", type=int, default=16, help="Track 1 targets per difficulty bucket (stratified)")
    ap.add_argument("--ids", default="", help="Comma-separated specific target IDs to evaluate")
    ap.add_argument("--limit", type=int, default=0, help="Optional cap on number of targets")
    ap.add_argument("--samples", type=int, default=1, help="Track 1 samples per target for pass@k")
    ap.add_argument("--repair-rounds", type=int, default=0, help="Track 1 Lean error feedback rounds per sample")
    ap.add_argument(
        "--proving-strategy",
        choices=["direct", "decompose"],
        default="direct",
        help="Track 1 proving workflow: single-stage direct or two-stage helper-lemma decomposition",
    )
    ap.add_argument(
        "--referee-mode",
        choices=["standard", "balanced"],
        default="standard",
        help="Track 2/3 prompting strategy: standard or symmetric two-sided balanced proof-or-counterexample",
    )
    ap.add_argument("--no-defs", action="store_true", help="Omit imported Defs/Core source context in Track 1 prompts")
    ap.add_argument("--context-mode", choices=["direct", "transitive"], default="transitive", help="Track 1 Defs/Core import closure depth")
    ap.add_argument("--defs-max-chars", type=int, default=24000, help="Character budget for Track 1 imported Defs/Core context block (Track 2/3 send full passage without Defs imports)")
    ap.add_argument("--lean-timeout", type=int, default=60, help="Per-attempt Lean 4 grading timeout in seconds")
    ap.add_argument("--concurrency", type=int, default=4, help="Concurrent evaluation workers")
    ap.add_argument("--out", default="", help="Resumable JSONL checkpoint path for raw model predictions")
    ap.add_argument("--allow-mixed-resume", action="store_true", help="Allow resuming checkpoints across different model/context/manifest configs")
    ap.add_argument("--report-out", default="", help="Optional path to write summary JSON report")
    args = ap.parse_args()

    if args.self_test:
        run_self_test()
        return

    if not args.track:
        ap.error("--track is required unless --self-test is set")
    if not args.model and args.provider != "mock":
        ap.error("--model is required for non-mock providers")

    api_key = _resolve_api_key(args.provider, args.api_key)
    if args.provider != "mock" and not api_key and not args.base_url:
        ap.error(f"Missing API key for provider '{args.provider}'. Set env var or pass --api-key.")

    client = LLMClient(
        provider=args.provider,
        model=args.model or "mock-v1",
        api_key=api_key,
        base_url=args.base_url,
        temperature=args.temperature,
        max_tokens=args.max_tokens,
    )

    manifest = _load_manifest()
    if args.track == "referee":
        items = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["referee"]["file"]))
    elif args.track == "blind_referee":
        items = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["blind_referee"]["file"]))
    else:
        all_prov = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["proving"]["file"]))
        items = select_stratified_proving_slice(all_prov, per_bucket=args.per_bucket) if args.slice == "stratified" else all_prov

    if args.ids:
        want = {x.strip() for x in args.ids.split(",") if x.strip()}
        items = [it for it in items if it["id"] in want]
    if args.limit > 0:
        items = items[: args.limit]

    if args.track == "referee":
        report = eval_track_referee(
            client,
            items,
            out_path=args.out or None,
            concurrency=args.concurrency,
            track_sha256=manifest["tracks"]["referee"]["sha256"],
            allow_mixed_resume=args.allow_mixed_resume,
            referee_mode=args.referee_mode,
        )
    elif args.track == "blind_referee":
        report = eval_track_blind_referee(
            client,
            items,
            out_path=args.out or None,
            concurrency=args.concurrency,
            track_sha256=manifest["tracks"]["blind_referee"]["sha256"],
            allow_mixed_resume=args.allow_mixed_resume,
            referee_mode=args.referee_mode,
        )
    else:
        report = eval_track_proving(
            client,
            items,
            out_path=args.out or None,
            samples=args.samples,
            repair_rounds=args.repair_rounds,
            include_defs=not args.no_defs,
            context_mode=args.context_mode,
            defs_max_chars=args.defs_max_chars,
            lean_timeout=args.lean_timeout,
            concurrency=args.concurrency,
            track_sha256=manifest["tracks"]["proving"]["sha256"],
            allow_mixed_resume=args.allow_mixed_resume,
            proving_strategy=args.proving_strategy,
        )

    out_text = json.dumps(report, ensure_ascii=False, indent=2)
    if args.report_out:
        Path(args.report_out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.report_out).write_text(out_text + "\n", encoding="utf-8")
        print(f"Wrote summary report to {args.report_out}")
    else:
        print(out_text)


if __name__ == "__main__":
    main()
