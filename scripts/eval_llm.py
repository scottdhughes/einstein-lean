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
       and (optionally) imported `Defs*.lean` context—NEVER any `Proofs*.lean` module.
     - Supports `pass@k` sampling (`--samples N`), iterative Lean compiler-feedback repair rounds
       (`--repair-rounds R`), resumable JSONL checkpointing (`--out`), and isolated Lean 4 kernel +
       `Lean.collectAxioms` grading via `scripts/grade_benchmark.py`.
  2. Track 2 — Formal Referee (`--track referee`):
     - Strict non-leaking allowlist: prompts include ONLY `paper_title`, `year`, `location`, and `finding`
       (never `category`, `kind`, `gold_verdict`, `effect`, or `lean_declarations`).
     - Extracts structured JSON `{category, verdict, rationale}` and scores via `grade_benchmark.score_referee`.

Examples:
    python3 scripts/eval_llm.py --self-test
    python3 scripts/eval_llm.py --track referee --provider openai --model gpt-4.1 --out results/referee_gpt41.jsonl
    python3 scripts/eval_llm.py --track referee --provider anthropic --model claude-sonnet-4-5 --out results/referee_claude.jsonl
    python3 scripts/eval_llm.py --track referee --provider gemini --model gemini-2.5-pro --out results/referee_gemini.jsonl
    python3 scripts/eval_llm.py --track proving --provider openai --model o3 --slice stratified --per-bucket 16 --samples 4 --repair-rounds 2 --out results/proving_o3.jsonl
    python3 scripts/eval_llm.py --track proving --provider openai --base-url http://localhost:11434/v1 --model qwen2.5-coder:32b --limit 8 --out results/proving_local.jsonl
"""

from __future__ import annotations

import argparse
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
    VALID_CATEGORIES,
    VALID_VERDICTS,
    _load_jsonl,
    _load_manifest,
    grade_proving_one,
    score_referee,
)
from run_baselines import select_stratified_proving_slice  # noqa: E402


# ---------------------------------------------------------------------------
# Strict Prompt Builders (Proof-Isolated & Non-Leaking)
# ---------------------------------------------------------------------------

PROVING_SYSTEM_PROMPT = (
    "You are a Lean 4 + Mathlib formal verification expert working on historical theoretical physics "
    "(EinsteinBench, Lean v4.35.0, Mathlib v4.35.0). "
    "Return ONLY valid Lean 4 code. Do not use `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, "
    "`implemented_by`, or `extern`, and NEVER import any `Proofs*` module or root `EinsteinFormal`. "
    "Respond using either:\n"
    "1. An optional ```lean preamble ...``` block for local private helper lemmas followed by a "
    "```lean ...``` block containing ONLY the proof body starting with `by ...`, OR\n"
    "2. A single ```lean ...``` block starting with `by ...` (or helper lemmas followed by `by ...`)."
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


def _collect_isolated_defs_context(item: dict, max_chars: int = 12000) -> str:
    """Read strictly proof-isolated `Defs*.lean` files imported by `statement_module`."""
    if not item.get("proof_isolated", False):
        return ""
    stmt_file = os.path.join(ROOT, item["statement_file"])
    if not os.path.exists(stmt_file):
        return ""
    stmt_text = Path(stmt_file).read_text(encoding="utf-8")
    imported_mods = re.findall(r"^import\s+(EinsteinFormal\.\S+)", stmt_text, re.M)
    chunks: List[str] = []
    used = 0
    for mod in imported_mods:
        assert ".Proofs" not in mod and mod != "EinsteinFormal" and "Traegheit1905" not in mod, (
            f"Proof isolation violated in {item['statement_file']}: imports {mod}"
        )
        rel = mod.replace(".", "/") + ".lean"
        fpath = os.path.join(ROOT, rel)
        if not os.path.exists(fpath):
            continue
        txt = Path(fpath).read_text(encoding="utf-8")
        if used + len(txt) > max_chars:
            txt = txt[: max(0, max_chars - used)] + "\n-- [truncated]"
        chunks.append(f"-- {rel}\n{txt}")
        used += len(txt)
        if used >= max_chars:
            break
    return "\n\n".join(chunks)


def build_proving_prompt(item: dict, include_defs: bool = True) -> str:
    """Build a strictly proof-isolated Track 1 prompt (never touches Proofs*.lean)."""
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
        defs_ctx = _collect_isolated_defs_context(item)
        if defs_ctx:
            parts += ["", "Relevant definitions from imported Defs modules:", "```lean", defs_ctx, "```"]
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


def build_referee_prompt(item: dict) -> str:
    """Build a strictly non-leaking Track 2 prompt using ONLY allowlisted input fields."""
    # Explicit allowlist: NEVER touch category, kind, gold_verdict, effect, lean_declarations
    paper_title = str(item["paper_title"])
    year = str(item["year"])
    location = str(item["location"])
    finding = str(item["finding"])
    return (
        f"Paper: {paper_title} ({year})\n"
        f"Location: {location}\n"
        f"Printed passage / discrepancy observed: {finding}\n\n"
        "Classify this entry as JSON with keys `category`, `verdict`, and `rationale`."
    )


# ---------------------------------------------------------------------------
# Response Parsers
# ---------------------------------------------------------------------------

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


def parse_referee_response(text: str) -> dict:
    """Extract `{category, verdict, rationale}` from an LLM JSON response."""
    raw = text.strip()
    fenced = re.search(r"```(?:json)?\s*\n(.*?)```", raw, re.S | re.I)
    if fenced:
        raw = fenced.group(1).strip()
    start = raw.find("{")
    end = raw.rfind("}")
    if start != -1 and end != -1 and end > start:
        raw = raw[start : end + 1]
    try:
        obj = json.loads(raw)
    except json.JSONDecodeError:
        obj = {}
    cat = str(obj.get("category", "")).strip().lower()
    verdict = str(obj.get("verdict", "")).strip().lower()
    rationale = str(obj.get("rationale", "")).strip()
    if cat not in VALID_CATEGORIES:
        cat = ""
    if verdict not in VALID_VERDICTS:
        verdict = ""
    return {"category": cat, "verdict": verdict, "rationale": rationale}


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
        if "Classify this entry as JSON" in user_msg:
            low = user_msg.lower()
            if any(k in low for k in ("free index", "clashing", "ill-formed", "dummy")):
                return json.dumps({"category": "erratum", "verdict": "ill_formed", "rationale": "mock"})
            if any(k in low for k in ("premise", "unstated", "omitted", "convention")):
                return json.dumps({"category": "deviation", "verdict": "needs_premise_or_convention", "rationale": "mock"})
            return json.dumps({"category": "erratum", "verdict": "false_as_printed", "rationale": "mock"})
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

def _load_existing_checkpoint(path: Optional[str]) -> Dict[str, dict]:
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
                    out[rec["id"]] = rec
            except json.JSONDecodeError:
                continue
    return out


def eval_track_referee(
    client: LLMClient,
    items: List[dict],
    out_path: Optional[str],
    concurrency: int = 4,
) -> dict:
    done = _load_existing_checkpoint(out_path)
    todo = [it for it in items if it["id"] not in done]
    lock = threading.Lock()
    if out_path:
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)

    def _run_one(it: dict) -> dict:
        prompt = build_referee_prompt(it)
        t0 = time.monotonic()
        try:
            raw = client.complete(REFEREE_SYSTEM_PROMPT, [{"role": "user", "content": prompt}])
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
            "error": err,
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

    ordered_preds = [done[it["id"]] for it in items if it["id"] in done]
    score = score_referee(items, ordered_preds)
    score["provider"] = client.provider
    score["model"] = client.model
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


def eval_track_proving(
    client: LLMClient,
    items: List[dict],
    out_path: Optional[str],
    samples: int = 1,
    repair_rounds: int = 0,
    include_defs: bool = True,
    lean_timeout: int = 60,
    concurrency: int = 2,
    skip_lean: bool = False,
) -> dict:
    done = _load_existing_checkpoint(out_path)
    todo = [it for it in items if it["id"] not in done]
    lock = threading.Lock()
    if out_path:
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)

    def _run_one(it: dict) -> dict:
        prompt = build_proving_prompt(it, include_defs=include_defs)
        attempts = []
        n_passed = 0
        for s_idx in range(samples):
            messages = [{"role": "user", "content": prompt}]
            attempt_passed = False
            last_preamble = ""
            last_proof = ""
            last_reason = ""
            round_reasons: List[str] = []
            total_s = 0.0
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
            attempts.append(
                {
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
            )
        rec = {
            "id": it["id"],
            "difficulty_bucket": it["difficulty_bucket"],
            "paper_id": it["paper_id"],
            "samples": samples,
            "passed_samples": n_passed,
            "passed": n_passed > 0,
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
            elif r["passed"]:
                round_prog[key]["passed"] += 1
    return {
        "track": "proving",
        "provider": client.provider,
        "model": client.model,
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

    # 1. Verify proof-isolated prompt construction on both isolated Prop and Traegheit theorem
    iso_item = next(r for r in prov_rows if r["proof_isolated"])
    tr_item = next(r for r in prov_rows if not r["proof_isolated"])
    p_iso = build_proving_prompt(iso_item, include_defs=True)
    assert "Proofs" not in p_iso.split("Relevant definitions")[0], "Leak in proving prompt header"
    assert iso_item["lean_statement"] in p_iso
    p_tr = build_proving_prompt(tr_item, include_defs=True)
    assert tr_item["lean_statement"] in p_tr

    # 2. Verify non-leaking referee prompt omits gold_verdict & effect
    sample_ref = ref_rows[0]
    rp = build_referee_prompt(sample_ref)
    assert sample_ref["finding"] in rp
    assert sample_ref["gold_verdict"] not in rp, "Gold verdict leaked into referee prompt"
    if sample_ref.get("effect") and len(sample_ref["effect"]) > 15:
        assert sample_ref["effect"] not in rp, "Effect column leaked into referee prompt"

    # 3. Verify Lean & JSON response parsers
    pre, prf = parse_proving_response(
        "```lean preamble\nprivate lemma h : True := trivial\n```\n```lean\nby exact h\n```"
    )
    assert "private lemma h" in pre and prf == "by exact h"
    pre2, prf2 = parse_proving_response("```lean\ntheorem foo : True := by trivial\n```")
    assert prf2 == "by trivial"
    parsed_ref = parse_referee_response('```json\n{"category": "erratum", "verdict": "ill_formed", "rationale": "x"}\n```')
    assert parsed_ref["category"] == "erratum" and parsed_ref["verdict"] == "ill_formed"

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

    # 5. End-to-end offline mock evaluation on Track 2 (all items) + Track 1 (4 items, skip_lean=True)
    mock = LLMClient(provider="mock", model="mock-v1")
    r_report = eval_track_referee(mock, ref_rows, out_path=None, concurrency=2)
    assert r_report["total"] == len(ref_rows) and r_report["answered"] == len(ref_rows)
    p_report = eval_track_proving(
        mock,
        select_stratified_proving_slice(prov_rows, per_bucket=1),
        out_path=None,
        samples=2,
        repair_rounds=1,
        skip_lean=True,
    )
    assert p_report["evaluated"] == 4 and "pass@1" in p_report["pass_at_k"] and "pass@2" in p_report["pass_at_k"]

    print(
        f"eval_llm.py self-test PASS "
        f"(proving_slice=4, referee={len(ref_rows)}, mock_referee_acc={r_report['verdict_accuracy']:.4f}, isolation verified)"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="Multi-provider LLM evaluation harness for EinsteinBench.")
    ap.add_argument("--self-test", action="store_true", help="Run fast offline unit tests without API keys or Lean")
    ap.add_argument("--track", choices=["proving", "referee"], help="EinsteinBench track to evaluate")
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
    ap.add_argument("--no-defs", action="store_true", help="Omit imported Defs*.lean source context in Track 1 prompts")
    ap.add_argument("--lean-timeout", type=int, default=60, help="Per-attempt Lean 4 grading timeout in seconds")
    ap.add_argument("--concurrency", type=int, default=4, help="Concurrent evaluation workers")
    ap.add_argument("--out", default="", help="Resumable JSONL checkpoint path for raw model predictions")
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
    else:
        all_prov = _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["proving"]["file"]))
        items = select_stratified_proving_slice(all_prov, per_bucket=args.per_bucket) if args.slice == "stratified" else all_prov

    if args.ids:
        want = {x.strip() for x in args.ids.split(",") if x.strip()}
        items = [it for it in items if it["id"] in want]
    if args.limit > 0:
        items = items[: args.limit]

    if args.track == "referee":
        report = eval_track_referee(client, items, out_path=args.out or None, concurrency=args.concurrency)
    else:
        report = eval_track_proving(
            client,
            items,
            out_path=args.out or None,
            samples=args.samples,
            repair_rounds=args.repair_rounds,
            include_defs=not args.no_defs,
            lean_timeout=args.lean_timeout,
            concurrency=args.concurrency,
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
