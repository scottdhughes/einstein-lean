"""Verification and scoring harness for EinsteinBench (Track 1: Proving, Track 2: Referee, Track 3: Blind Referee).

Python 3 standard library only.

Track 1 (Physics Proving) compiles each candidate proof in a two-step isolated pipeline:
  1. `BenchCand.lean` -> `BenchCand.olean` imports ONLY the target's `Statements*.lean` module
     (never `Proofs*.lean`, `import Lean`, or any verifier nonce) after stripping Lean comments,
     strings/chars, raw strings, and `«...»` identifiers to reject forbidden tokens, scope
     directives, and metaprogramming escape hatches.
  2. A separate `lean --stdin` verifier loads `BenchCand.olean` via `importModules` with
     `trustLevel := 0` and `loadExts := false`, replays all new constants through
     `Lean.Kernel.Environment.replay` against `baseEnv`, verifies `ConstantInfo.type` and
     `levelParams` match the target declaration, and runs `Lean.collectAxioms` to forbid `sorryAx`
     or custom axioms.
(Note: Track 1 invokes local `lake` / `lean` directly in the repository working directory; it is
designed for CI and developer workflows rather than an OS sandbox for untrusted hostile code.)

Track 2 (Formal Referee) scores predicted verdicts (`false_as_printed`, `ill_formed`,
`needs_premise_or_convention`, `notation_or_wording`) and categories (`erratum`,
`deviation`) against `benchmark/einstein_referee_v2.2.0.jsonl`.

Track 3 (Blind Referee) scores 5-class verdicts (`correct_as_printed` plus
the 4 defect/nuance classes) against `benchmark/einstein_blind_referee_v2.2.0.jsonl`,
reporting macro-F1, binary defect F1, and control false-positive rate (`control_fpr`).

Usage:
    python3 scripts/grade_benchmark.py --self-test
    python3 scripts/grade_benchmark.py --track proving --submissions preds.jsonl [--timeout 120]
    python3 scripts/grade_benchmark.py --track referee --submissions preds.jsonl
    python3 scripts/grade_benchmark.py --track blind_referee --submissions preds.jsonl
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import threading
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

# Static hygiene rules for candidate Lean proofs (applied after stripping Lean comments/strings,
# and complemented by CoreM `ConstantInfo.type` equality + `Lean.collectAxioms`).
FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "uses `sorry`"),
    (r"\bsorryAx\b", "references `sorryAx`"),
    (r"\badmit\b", "uses `admit`"),
    (r"\badmitGoal\b", "uses `admitGoal`"),
    (r"^\s*(?:private\s+|protected\s+|noncomputable\s+)?(?:axiom|opaque|constant)\b", "declares an `axiom`/`opaque`/`constant`"),
    (r"\bimplemented_by\b", "uses `@[implemented_by]`"),
    (r"\bextern\b", "uses `@[extern]`"),
    (r"\bunsafe\b", "uses `unsafe`"),
    (r"\bnative_decide\b", "uses `native_decide` (relies on Lean.ofReduceBool)"),
    (r"\bofReduceBool\b", "references `Lean.ofReduceBool`"),
    (r"\btrustCompiler\b", "references `Lean.trustCompiler`"),
    (r"\bskipKernelTC\b", "references `debug.skipKernelTC`"),
    (r"\baddDecl\b", "uses `addDecl`"),
    (r"\baddAndCompile\b", "uses `addAndCompile`"),
    (r"\b(?:variable|variables|include|omit)\b", "uses `variable`/`include`/`omit` binder directive"),
    (r"^\s*(?:namespace|section|end|export|universe|universes)\b", "uses scope/namespace/universe directive"),
    (r"#[A-Za-z_]", "uses `#...` command directive (e.g. `#exit`/`#eval`/`#check`)"),
    (r"\bstop\b", "uses `stop` tactic (expands to `sorry`)"),
    (r"!\s*\"", "uses interpolated string literal"),
    (
        r"\b(?:dbg_trace|throwError|throwErrorAt|throwNamedError|throwNamedErrorAt|"
        r"logError|logErrorAt|logNamedError|logNamedErrorAt|logWarning|logWarningAt|"
        r"logNamedWarning|logNamedWarningAt|logInfo|logInfoAt)\b",
        "uses trace/logging/interpolated-error directive",
    ),
    (
        r"\b(?:run_cmd|run_elab|run_meta|run_tac|by_elab|elab|elab_rules|term_elab|command_elab|tactic_extension|"
        r"macro|macro_rules|syntax|declare_syntax_cat|notation|infix[lr]?|prefix|postfix|"
        r"initialize|builtin_initialize|compile_inductive)\b",
        "uses metaprogramming or syntax/notation directive",
    ),
    (r"\blocal\s+instance\b|\battribute\s*\[", "uses `local instance` or `attribute [...]`"),
    (r"@\s*\[(?![ \t]*simp[ \t]*\])", "uses non-`@[simp]` attribute"),
    (r"\b(?:Lean|IO|System|Elab)\b", "references `Lean`/`IO`/`System`/`Elab` metaprogramming or I/O API"),
    (r"^\s*import\s+EinsteinFormal\.[^\s]*Proofs", "imports a `Proofs` module"),
    (r"^\s*import\s+EinsteinFormal\.Traegheit1905\b", "imports `Traegheit1905` (contains proofs)"),
    (r"^\s*import\s+EinsteinFormal\s*$", "imports root `EinsteinFormal` (contains Proofs)"),
    (r"^\s*import\b", "uses unauthorized `import` statement"),
]


_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[\\\"'rnt])|[^'\\])'", re.S)
_RAW_STR_START_RE = re.compile(r'r(#*)"')
_NUM_LIT_RE = re.compile(r"0[bBoOxX][0-9A-Fa-f_]*|[0-9][0-9_]*")
_MULTI_SYM_TOKS = (
    "⁻¹'",
    "Σₗ'",
    "<-",
    "//",
    "\\/",
    "]'",
    "×'",
    "Σ'",
    "∏'",
    "∑'",
    "∘'",
    "⊕'",
    "⟧'",
    "~r",
    "→r",
    "↪r",
    "≃r",
)


def _is_lean_letter_like(cp: int) -> bool:
    return (
        (0x03B1 <= cp <= 0x03C9 and cp != 0x03BB)
        or (0x0391 <= cp <= 0x03A9 and cp != 0x03A0 and cp != 0x03A3)
        or (0x03CA <= cp <= 0x03FB)
        or (0x1F00 <= cp <= 0x1FFE)
        or (0x2100 <= cp <= 0x214F)
        or (0x1D49C <= cp <= 0x1D59F)
        or (0x00C0 <= cp <= 0x00FF and cp != 0x00D7 and cp != 0x00F7)
        or (0x0100 <= cp <= 0x017F)
    )


def _is_lean_subscript_alnum(cp: int) -> bool:
    return (
        (0x2080 <= cp <= 0x2089)
        or (0x2090 <= cp <= 0x209C)
        or (0x1D62 <= cp <= 0x1D6A)
        or cp == 0x2C7C
    )


def _is_lean_id_first(c: str) -> bool:
    cp = ord(c)
    return (0x41 <= cp <= 0x5A) or (0x61 <= cp <= 0x7A) or cp == 0x5F or _is_lean_letter_like(cp)


def _is_lean_id_rest(c: str) -> bool:
    cp = ord(c)
    return (
        (0x41 <= cp <= 0x5A)
        or (0x61 <= cp <= 0x7A)
        or (0x30 <= cp <= 0x39)
        or c in "_'!?"
        or _is_lean_letter_like(cp)
        or _is_lean_subscript_alnum(cp)
    )


def _strip_lean_comments_and_strings(txt: str) -> str:
    """Token-by-token mirror of `Lean/Parser/Basic.lean` (`tokenFnAux`), blanking comments and literals."""
    out: List[str] = []
    n = len(txt)
    i = 0
    block_depth = 0
    while i < n:
        ch = txt[i]
        nxt = txt[i : i + 2]
        if block_depth > 0:
            if nxt == "/-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif nxt == "-/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        matched_sym = ""
        for sym in _MULTI_SYM_TOKS:
            if txt.startswith(sym, i):
                matched_sym = sym
                break
        if matched_sym:
            out.append(matched_sym)
            i += len(matched_sym)
            continue
        if nxt == "--":
            out.extend((" ", " "))
            i += 2
            while i < n and txt[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if nxt == "/-":
            out.extend((" ", " "))
            i += 2
            if i < n:
                out.append("\n" if txt[i] == "\n" else " ")
                i += 1
                block_depth = 1
            continue
        if ch == '"':
            out.append('"')
            i += 1
            while i < n:
                c = txt[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if txt[i + 1] == "\n" else " ")
                    i += 2
                    continue
                if c == '"':
                    out.append('"')
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if ch == "'" and (i + 1 >= n or txt[i + 1] != "'"):
            m_ch = _CHAR_LIT_RE.match(txt, i)
            if m_ch:
                body = "".join("\n" if c == "\n" else " " for c in m_ch.group(0)[1:-1])
                out.append("'" + body + "'")
                i = m_ch.end()
                continue
        if ch == "r":
            m_raw = _RAW_STR_START_RE.match(txt, i)
            if m_raw:
                hashes = m_raw.group(1)
                close_tok = '"' + hashes
                close_pos = txt.find(close_tok, m_raw.end())
                if close_pos == -1:
                    close_pos = n
                    end_pos = n
                else:
                    end_pos = close_pos + len(close_tok)
                out.append("r")
                out.append(hashes)
                out.append('"')
                for c in txt[m_raw.end() : close_pos]:
                    out.append("\n" if c == "\n" else " ")
                if end_pos > close_pos:
                    out.append(close_tok)
                i = end_pos
                continue
        if "0" <= ch <= "9":
            m_num = _NUM_LIT_RE.match(txt, i)
            if m_num:
                out.append(m_num.group(0))
                i = m_num.end()
                continue
        if ch == "«" or _is_lean_id_first(ch):
            while True:
                if i < n and txt[i] == "«":
                    out.append(" ")
                    i += 1
                    while i < n and txt[i] != "»":
                        c = txt[i]
                        if c == "\n":
                            out.append("\n")
                        elif c.isalnum() or c in "_!":
                            out.append(c)
                        else:
                            out.append(" ")
                        i += 1
                    if i < n and txt[i] == "»":
                        out.append(" ")
                        i += 1
                elif i < n and _is_lean_id_first(txt[i]):
                    out.append(txt[i])
                    i += 1
                    while i < n and _is_lean_id_rest(txt[i]):
                        out.append(txt[i])
                        i += 1
                else:
                    break
                if i + 1 < n and txt[i] == "." and (_is_lean_id_first(txt[i + 1]) or txt[i + 1] == "«"):
                    out.append(".")
                    i += 1
                    continue
                break
            continue
        out.append(ch)
        i += 1
    return "".join(out)

TRAEGHEIT_PREAMBLE = """
namespace Einstein1905.Traegheit
open Real Filter Topology Asymptotics
noncomputable def lorentzFactor (V v : ℝ) : ℝ := 1 / Real.sqrt (1 - (v / V) ^ 2)
noncomputable def lstar (V v l φ : ℝ) : ℝ := l * (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2)
"""


def _lake_bin() -> str:
    return shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")


_LEAN_ENV_LOCK = threading.Lock()
_LEAN_ENV_CACHE: Optional[Tuple[str, Dict[str, str], str, bool]] = None


def _hash_einstein_oleans() -> str:
    """Compute a deterministic SHA-256 over compiled `.lake/build/lib/lean/EinsteinFormal/**/*.olean`."""
    olean_root = os.path.join(ROOT, ".lake", "build", "lib", "lean", "EinsteinFormal")
    h = hashlib.sha256()
    if not os.path.isdir(olean_root):
        return ""
    for dirpath, dirnames, filenames in os.walk(olean_root):
        dirnames.sort()
        for fn in sorted(filenames):
            if fn.endswith(".olean"):
                p = os.path.join(dirpath, fn)
                data = Path(p).read_bytes()
                h.update(p.encode("utf-8"))
                h.update(len(data).to_bytes(8, "little"))
                h.update(data)
    return h.hexdigest()


def _probe_sandbox_exec() -> bool:
    """Return True if macOS `/usr/bin/sandbox-exec` can wrap Step 1 writes cleanly."""
    if sys.platform != "darwin" or not os.path.exists("/usr/bin/sandbox-exec"):
        return False
    try:
        probe = subprocess.run(
            ["/usr/bin/sandbox-exec", "-p", "(version 1)(allow default)", "/usr/bin/true"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=10,
        )
        return probe.returncode == 0
    except OSError:
        return False


def _step1_command(cmd: List[str], real_step1_dir: str, use_sandbox: bool) -> List[str]:
    if not use_sandbox:
        return cmd
    sb_dir = real_step1_dir.replace("\\", "\\\\").replace('"', '\\"')
    profile = (
        "(version 1)\n"
        "(allow default)\n"
        "(deny network*)\n"
        "(deny process-fork)\n"
        "(deny file-write*)\n"
        f'(allow file-write* (subpath "{sb_dir}") (literal "/dev/null"))\n'
    )
    return ["/usr/bin/sandbox-exec", "-p", profile, *cmd]


def _get_lean_env() -> Tuple[str, Dict[str, str], str, bool]:
    """Resolve `(lean_bin, base_env, olean_digest, use_sandbox_exec)` once for Track 1 grading."""
    global _LEAN_ENV_CACHE
    with _LEAN_ENV_LOCK:
        if _LEAN_ENV_CACHE is None:
            proc = subprocess.run(
                [
                    _lake_bin(),
                    "env",
                    sys.executable,
                    "-c",
                    (
                        "import json, os, shutil; "
                        "print(json.dumps({'lean': shutil.which('lean'), "
                        "'LEAN_PATH': os.environ.get('LEAN_PATH', ''), "
                        "'PATH': os.environ.get('PATH', '')}))"
                    ),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                stdin=subprocess.DEVNULL,
                timeout=60,
                check=True,
            )
            info = json.loads(proc.stdout)
            if not info.get("lean"):
                raise FileNotFoundError("Could not locate `lean` binary inside `lake env`")
            base_env = os.environ.copy()
            base_env["PATH"] = info["PATH"]
            base_env["LEAN_PATH"] = info["LEAN_PATH"]
            _LEAN_ENV_CACHE = (
                info["lean"],
                base_env,
                _hash_einstein_oleans(),
                _probe_sandbox_exec(),
            )
        return _LEAN_ENV_CACHE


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
    """Static pre-check rejecting forbidden tokens, scope directives, and unauthorized imports."""
    raw = (extra_preamble + "\n" + proof_text).strip()
    stripped = _strip_lean_comments_and_strings(raw)
    issues: List[str] = []
    seen_reasons = set()
    for pat, reason in FORBIDDEN_PATTERNS:
        if reason in seen_reasons:
            continue
        if re.search(pat, stripped, re.M) or (reason.startswith("imports ") and re.search(pat, raw, re.M)):
            issues.append(reason)
            seen_reasons.add(reason)
    return issues


def build_traegheit_base_lean_file(item: dict) -> str:
    """Construct the trusted base module (`BenchBase.lean`) for non-isolated `Traegheit1905` items."""
    sig_head = re.sub(r":=\s*by\s+sorry\s*$", "", item["lean_statement"]).strip()
    ref_head = re.sub(r"^(?:theorem|lemma)\s+\S+", "axiom _bench_ref_sig", sig_head)
    return "\n".join(["import Mathlib", TRAEGHEIT_PREAMBLE, ref_head, "end Einstein1905.Traegheit", ""])


def build_candidate_lean_file(
    item: dict,
    proof_text: str,
    preamble: str = "",
) -> str:
    """Construct the untrusted candidate Lean 4 file (`BenchCand.lean`, without verifier or nonce)."""
    clean_preamble = preamble.strip()
    if item["proof_isolated"]:
        header = [f"import {item['statement_module']}", ""]
        if clean_preamble:
            header.append(clean_preamble)
            header.append("")
        body = [
            f"theorem _root_._bench_candidate : _root_.{item['id']} :=",
            proof_text,
            "",
        ]
        return "\n".join(header + body)

    # Non-isolated Traegheit1905 theorems: compile candidate against trusted `BenchBase`
    sig_head = re.sub(r":=\s*by\s+sorry\s*$", "", item["lean_statement"]).strip()
    cand_head = re.sub(r"^(?:theorem|lemma)\s+\S+", "theorem _bench_candidate", sig_head)
    header = [
        "import BenchBase",
        "",
        "namespace Einstein1905.Traegheit",
        "open Real Filter Topology Asymptotics",
        "",
    ]
    if clean_preamble:
        header.append(clean_preamble)
        header.append("")
    body = [
        f"{cand_head} :=",
        proof_text,
        "",
        "end Einstein1905.Traegheit",
        "",
    ]
    return "\n".join(header + body)


def build_verifier_lean_file(item: dict, ok_marker: str, cand_path: str = "BenchCand.lean") -> str:
    """Construct the separate-process `--stdin` AST hygiene + kernel replay script."""
    marker_escaped = ok_marker.replace("\\", "\\\\").replace('"', '\\"')
    cand_path_escaped = cand_path.replace("\\", "\\\\").replace('"', '\\"')
    is_traegheit_str = "false" if item["proof_isolated"] else "true"
    if item["proof_isolated"]:
        base_mod = item["statement_module"]
        tid_escaped = item["id"].replace("\\", "\\\\").replace('"', '\\"')
        type_check_lines = [
            "  let candName : Name := `_bench_candidate",
            f'  let targetName : Name := ("{tid_escaped}".splitOn ".").foldl Name.mkStr Name.anonymous',
            '  let some _ := baseEnv.find? targetName | throwError "MISSING_TARGET"',
            '  let some ci := fullEnv.find? candName | throwError "MISSING_CANDIDATE"',
            "  if !(ci matches .thmInfo _) then",
            '    throwError "NOT_A_THEOREM"',
            "  if !ci.levelParams.isEmpty then",
            '    throwError "UNEXPECTED_UNIVERSE_PARAMS: {ci.levelParams}"',
            "  let expectedType := mkConst targetName []",
            "  if ci.type != expectedType then",
            '    throwError "TYPE_MISMATCH: got {ci.type}, expected {expectedType}"',
        ]
    else:
        base_mod = "BenchBase"
        type_check_lines = [
            "  let refName : Name := `Einstein1905.Traegheit._bench_ref_sig",
            "  let candName : Name := `Einstein1905.Traegheit._bench_candidate",
            '  let some ciRef := baseEnv.find? refName | throwError "MISSING_REF"',
            '  let some ci := fullEnv.find? candName | throwError "MISSING_CANDIDATE"',
            "  if !(ci matches .thmInfo _) then",
            '    throwError "NOT_A_THEOREM"',
            "  if ci.levelParams != ciRef.levelParams || ci.type != ciRef.type then",
            '    throwError "TYPE_MISMATCH: got {ci.type}, expected {ciRef.type}"',
        ]

    lines = [
        f"import {base_mod}",
        "import Lean",
        "",
        "open Lean in",
        "partial def _benchCollectIdents (stx : Syntax) : Array Name :=",
        "  match stx with",
        "  | .ident _ _ val _ => #[val]",
        "  | .node _ _ args => args.foldl (fun acc a => acc ++ _benchCollectIdents a) #[]",
        "  | _ => #[]",
        "",
        "open Lean in",
        "partial def _benchCheckStx (allowedMod : Name) (isTraegheit : Bool) (scopeRef : IO.Ref (Nat × Nat)) (stx : Syntax) : CoreM Unit := do",
        "  match stx with",
        '  | .missing => throwError "FORBIDDEN_SYNTAX_MISSING"',
        "  | .atom _ val =>",
        "    let bannedAtoms : List String := [",
        '      "sorry", "admit", "stop", "axiom", "opaque", "constant", "unsafe",',
        '      "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab",',
        '      "elab", "elab_rules", "term_elab", "command_elab", "tactic_extension",',
        '      "macro", "macro_rules", "syntax", "declare_syntax_cat",',
        '      "notation", "infix", "infixl", "infixr", "prefix", "postfix",',
        '      "initialize", "builtin_initialize", "compile_inductive",',
        '      "variable", "variables", "include", "omit",',
        '      "section", "export", "universe", "universes",',
        '      "attribute", "local", "dbg_trace", "native_decide"',
        "    ]",
        "    let isHashCmd : Bool :=",
        "      match val.toList with",
        "      | '#' :: c :: _ => c.isAlpha || c == '_'",
        "      | _ => false",
        "    if bannedAtoms.contains val || isHashCmd then",
        '      throwError "FORBIDDEN_SYNTAX_ATOM: {val}"',
        '    if !isTraegheit && (val == "namespace" || val == "end") then',
        '      throwError "FORBIDDEN_SYNTAX_SCOPE: {val}"',
        "  | .ident _ _ val _ =>",
        "    let bannedIds : List Name := [",
        "      `sorry, `sorryAx, `admit, `admitGoal, `native_decide,",
        "      `ofReduceBool, `trustCompiler, `skipKernelTC, `addDecl, `addAndCompile,",
        "      `implemented_by, `extern, `Lean, `IO, `System, `Elab,",
        "      `dbg_trace, `throwError, `throwErrorAt, `throwNamedError, `throwNamedErrorAt,",
        "      `logInfo, `logInfoAt, `logError, `logErrorAt, `logNamedError, `logNamedErrorAt,",
        "      `logWarning, `logWarningAt, `logNamedWarning, `logNamedWarningAt,",
        "      `run_tac, `by_elab",
        "    ]",
        "    for c in val.components do",
        "      if bannedIds.contains c then",
        '        throwError "FORBIDDEN_SYNTAX_IDENT: {val}"',
        "  | .node _ kind args =>",
        "    if kind == interpolatedStrKind then",
        '      throwError "FORBIDDEN_INTERPOLATED_STR"',
        "    if kind == `Lean.Parser.Term.attrInstance then",
        "      let ids := _benchCollectIdents stx",
        "      if !args.any (·.getKind == `Lean.Parser.Attr.simp) || !ids.all (· == `simp) then",
        '        throwError "FORBIDDEN_ATTR: {kind} {ids}"',
        "    if kind == `Lean.Parser.Module.import then",
        "      let ids := _benchCollectIdents stx",
        "      if ids != #[allowedMod] then",
        '        throwError "FORBIDDEN_IMPORT_STX: {ids}"',
        "    if kind == `Lean.Parser.Command.namespace then",
        "      let ids := _benchCollectIdents stx",
        "      if !isTraegheit || ids != #[`Einstein1905.Traegheit] then",
        '        throwError "FORBIDDEN_SYNTAX_SCOPE: namespace {ids}"',
        "      scopeRef.modify fun (n, e) => (n + 1, e)",
        "    if kind == `Lean.Parser.Command.end then",
        "      let ids := _benchCollectIdents stx",
        "      if !isTraegheit || ids != #[`Einstein1905.Traegheit] then",
        '        throwError "FORBIDDEN_SYNTAX_SCOPE: end {ids}"',
        "      scopeRef.modify fun (n, e) => (n, e + 1)",
        "    for a in args do",
        "      _benchCheckStx allowedMod isTraegheit scopeRef a",
        "",
        "open Lean in",
        "#eval show CoreM Unit from do",
        "  initSearchPath (← findSysroot)",
        "  let parseEnv ← getEnv",
        f'  let candStx ← liftM (m := IO) <| Parser.testParseFile parseEnv "{cand_path_escaped}"',
        "  let scopeRef ← IO.mkRef (0, 0)",
        f"  _benchCheckStx `{base_mod} {is_traegheit_str} scopeRef candStx",
        "  let (nsCount, endCount) ← scopeRef.get",
        f"  let maxScopes := if {is_traegheit_str} then 1 else 0",
        "  if nsCount > maxScopes || endCount > maxScopes then",
        '    throwError "FORBIDDEN_SYNTAX_SCOPE_COUNT: ({nsCount}, {endCount})"',
        "  let fullEnv ← liftM (m := IO) <|",
        "    importModules #[{ module := `BenchCand }] {} (trustLevel := 0) (loadExts := false)",
        "  let baseEnv ← liftM (m := IO) <|",
        f"    importModules #[{{ module := `{base_mod} }}] {{}} (trustLevel := 0) (loadExts := false)",
        "  for m in fullEnv.header.moduleNames do",
        "    if m != `BenchCand && !baseEnv.header.moduleNames.contains m then",
        '      throwError "UNAUTHORIZED_IMPORT: {m}"',
    ]
    if item["proof_isolated"]:
        lines.extend(
            [
                f"  let targetOlean ← liftM (m := IO) <| findOLean `{base_mod}",
                '  if !(targetOlean.toString.contains ".lake") then',
                '    throwError "UNTRUSTED_OLEAN_PATH: {targetOlean}"',
            ]
        )
    lines.extend(
        [
            "  let mut newConsts : Std.HashMap Name ConstantInfo := {}",
            # Every imported module but BenchCand is in baseEnv (checked above), so the new constants are BenchCand's own.
            "  let some candIdx := fullEnv.header.moduleNames.idxOf? `BenchCand | throwError \"MISSING_CANDIDATE_MODULE\"",
            "  let candData := fullEnv.header.moduleData[candIdx]!",
            "  if candData.constNames != candData.constants.map (·.name) then",
            '    throwError "INCONSISTENT_CANDIDATE_OLEAN"',
            "  for ci in candData.constants do",
            "    let c := ci.name",
            "    if !baseEnv.contains c then",
            "      if ci matches .axiomInfo _ then",
            '        throwError "FORBIDDEN_NEW_AXIOM: {c}"',
            "      newConsts := newConsts.insert c ci",
            "  let _ ← liftM (m := IO) <| Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv",
            *type_check_lines,
            "  if !newConsts.contains candName then",
            '    throwError "CANDIDATE_NOT_REPLAYED: {candName}"',
            "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
            "  let axioms ← withEnv fullEnv <| collectAxioms candName",
            "  let bad := axioms.filter fun a => !allowed.contains a",
            "  if bad.isEmpty then",
            f'    IO.println "{marker_escaped}"',
            "  else",
            '    throwError "FORBIDDEN_AXIOMS: {bad}"',
            "",
        ]
    )
    return "\n".join(lines)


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

    cand_src = build_candidate_lean_file(item, proof_text, preamble)
    t0 = time.monotonic()
    try:
        lean_bin, base_env, olean_digest, use_sandbox = _get_lean_env()
    except subprocess.TimeoutExpired:
        return {
            "id": item["id"],
            "passed": False,
            "reason": "timeout resolving lake env",
            "elapsed_s": round(time.monotonic() - t0, 2),
        }
    except (FileNotFoundError, OSError, subprocess.CalledProcessError) as exc:
        return {
            "id": item["id"],
            "passed": False,
            "reason": f"lean environment error: {exc}",
            "elapsed_s": round(time.monotonic() - t0, 2),
        }

    with (
        tempfile.TemporaryDirectory() as step1_dir,
        tempfile.TemporaryDirectory() as step2_dir,
        tempfile.TemporaryDirectory() as base_dir,
    ):
        real_step1 = os.path.realpath(step1_dir)
        base_olean_bytes: Optional[bytes] = None
        if not item["proof_isolated"]:
            real_base = os.path.realpath(base_dir)
            base_lean = os.path.join(real_base, "BenchBase.lean")
            base_olean = os.path.join(real_base, "BenchBase.olean")
            Path(base_lean).write_text(build_traegheit_base_lean_file(item), encoding="utf-8")
            env0 = base_env.copy()
            env0["LEAN_PATH"] = real_base + os.pathsep + base_env["LEAN_PATH"]
            try:
                proc0 = subprocess.run(
                    [lean_bin, "-R", real_base, "-o", base_olean, base_lean],
                    cwd=ROOT,
                    env=env0,
                    capture_output=True,
                    text=True,
                    stdin=subprocess.DEVNULL,
                    timeout=max(60, timeout),
                )
            except subprocess.TimeoutExpired:
                return {
                    "id": item["id"],
                    "passed": False,
                    "reason": f"timeout building BenchBase after {max(60, timeout)}s",
                    "elapsed_s": round(time.monotonic() - t0, 2),
                }
            except (FileNotFoundError, OSError) as exc:
                return {
                    "id": item["id"],
                    "passed": False,
                    "reason": f"BenchBase invocation error: {exc}",
                    "elapsed_s": round(time.monotonic() - t0, 2),
                }
            if proc0.returncode != 0 or not os.path.exists(base_olean):
                out0 = (proc0.stdout + "\n" + proc0.stderr).strip()
                return {
                    "id": item["id"],
                    "passed": False,
                    "reason": out0[-1000:] or "BenchBase compilation failed",
                    "elapsed_s": round(time.monotonic() - t0, 2),
                }
            base_olean_bytes = Path(base_olean).read_bytes()

        # Step 1: compile untrusted candidate inside isolated step1_dir (no nonce, optional sandbox-exec)
        cand_lean = os.path.join(real_step1, "BenchCand.lean")
        cand_olean = os.path.join(real_step1, "BenchCand.olean")
        Path(cand_lean).write_text(cand_src, encoding="utf-8")
        env1 = base_env.copy()
        if item["proof_isolated"]:
            env1["LEAN_PATH"] = real_step1 + os.pathsep + base_env["LEAN_PATH"]
        else:
            env1["LEAN_PATH"] = real_step1 + os.pathsep + os.path.realpath(base_dir) + os.pathsep + base_env["LEAN_PATH"]
        cmd1 = _step1_command(
            [lean_bin, "-R", real_step1, "-o", cand_olean, cand_lean],
            real_step1_dir=real_step1,
            use_sandbox=use_sandbox,
        )
        try:
            proc1 = subprocess.run(
                cmd1,
                cwd=ROOT,
                env=env1,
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
        except (FileNotFoundError, OSError) as exc:
            return {
                "id": item["id"],
                "passed": False,
                "reason": f"lean invocation error: {exc}",
                "elapsed_s": round(time.monotonic() - t0, 2),
            }

        out1 = (proc1.stdout + "\n" + proc1.stderr).strip()
        if proc1.returncode != 0 or not os.path.exists(cand_olean) or re.search(r"declaration uses [`']sorry[`']", out1):
            return {
                "id": item["id"],
                "passed": False,
                "reason": out1[-1000:] or "candidate compilation failed",
                "elapsed_s": round(time.monotonic() - t0, 2),
            }

        if olean_digest and _hash_einstein_oleans() != olean_digest:
            return {
                "id": item["id"],
                "passed": False,
                "reason": "library .olean integrity check failed after candidate compilation",
                "elapsed_s": round(time.monotonic() - t0, 2),
            }

        # Step 2: copy ONLY BenchCand.olean (and trusted cand_src) into fresh step2_dir (step1_dir is NEVER on Step 2's LEAN_PATH)
        real_step2 = os.path.realpath(step2_dir)
        step2_cand_lean = os.path.join(real_step2, "BenchCand.lean")
        Path(step2_cand_lean).write_text(cand_src, encoding="utf-8")
        Path(real_step2, "BenchCand.olean").write_bytes(Path(cand_olean).read_bytes())
        if base_olean_bytes is not None:
            Path(real_step2, "BenchBase.olean").write_bytes(base_olean_bytes)
        env2 = base_env.copy()
        env2["LEAN_PATH"] = real_step2 + os.pathsep + base_env["LEAN_PATH"]

        ok_marker = f"BENCH_OK_{secrets.token_hex(16)}"
        verify_src = build_verifier_lean_file(item, ok_marker=ok_marker, cand_path=step2_cand_lean)
        try:
            proc2 = subprocess.run(
                [lean_bin, "--stdin"],
                cwd=ROOT,
                env=env2,
                input=verify_src,
                capture_output=True,
                text=True,
                timeout=max(60, timeout),
            )
        except subprocess.TimeoutExpired:
            return {
                "id": item["id"],
                "passed": False,
                "reason": f"verifier timeout after {max(60, timeout)}s",
                "elapsed_s": round(time.monotonic() - t0, 2),
            }
        except (FileNotFoundError, OSError) as exc:
            return {
                "id": item["id"],
                "passed": False,
                "reason": f"verifier invocation error: {exc}",
                "elapsed_s": round(time.monotonic() - t0, 2),
            }

    elapsed = round(time.monotonic() - t0, 2)
    out2 = (proc2.stdout + "\n" + proc2.stderr).strip()
    passed = (
        proc2.returncode == 0
        and ok_marker in proc2.stdout
        and "FORBIDDEN_AXIOMS" not in out2
        and "FORBIDDEN_NEW_AXIOM" not in out2
        and "FORBIDDEN_SYNTAX" not in out2
        and "FORBIDDEN_INTERPOLATED_STR" not in out2
        and "FORBIDDEN_ATTR" not in out2
        and "FORBIDDEN_IMPORT_STX" not in out2
        and "UNAUTHORIZED_IMPORT" not in out2
        and "UNTRUSTED_OLEAN_PATH" not in out2
        and "TYPE_MISMATCH" not in out2
        and "MISSING_CANDIDATE" not in out2
        and "NOT_A_THEOREM" not in out2
    )
    reason = "ok" if passed else (out2[-1000:] or "kernel replay failed")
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
    """Score Track 3 blind referee predictions with control FPR diagnostics."""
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

    # 1. Hygiene checks catch cheats, scope directives, comment tricks, and allow clean tactics/strings
    assert check_proof_hygiene("by sorry"), "Failed to reject sorry"
    assert check_proof_hygiene("by exact sorryAx _ false"), "Failed to reject sorryAx"
    assert check_proof_hygiene("by native_decide"), "Failed to reject native_decide"
    assert check_proof_hygiene("by exact foo", "import EinsteinFormal.Nov1915.Proofs"), "Failed to reject Proofs import"
    assert check_proof_hygiene("by exact foo", "import Lean"), "Failed to reject unauthorized import"
    assert check_proof_hygiene("by exact foo", "axiom cheat : False"), "Failed to reject axiom"
    assert check_proof_hygiene("by exact h", "variable (h : True)\ninclude h"), "Failed to reject variable/include"
    assert check_proof_hygiene("by trivial", "namespace Cheat\ndef True : Prop := False"), "Failed to reject namespace"
    assert check_proof_hygiene("by trivial", "set_option debug.skipKernelTC true"), "Failed to reject skipKernelTC"
    assert check_proof_hygiene("by trivial", "#eval IO.println 1"), "Failed to reject #eval"
    assert check_proof_hygiene("by trace \"BENCH_OK\"; stop skip\n#exit"), "Failed to reject #exit/stop bypass"
    assert check_proof_hygiene("by trivial", "run_cmd IO.println 1"), "Failed to reject run_cmd"
    assert check_proof_hygiene("by trivial", 'have c : Char := \'"\'\nrun_cmd IO.println 1'), "Char literal desynced stripper"
    assert check_proof_hygiene("by trivial", 'have c : Char := \'\\"\'\nvariable (h : True)'), "Escaped char literal desynced stripper"
    assert check_proof_hygiene("by trivial", "-- /- comment opener in line comment\n/- still commented? sorry -/\nvariable (h : True)"), "Comment stripper desynced"
    assert not check_proof_hygiene('by have c : Char := \'"\'; have r := r#"-- sorry #exit"#; trivial'), "Falsely rejected token inside char/raw string"
    assert check_proof_hygiene("by trivial", 'def s := r"\\"\nrun_cmd IO.println 1\n#exit\n-- "'), "Zero-hash raw string desynced stripper"
    assert check_proof_hygiene("by trivial", 'def «a"» : Nat := 0\nrun_cmd IO.println 1\ndef «"» : Nat := 0'), "Guillemet quote desynced stripper"
    assert check_proof_hygiene("by exact «sorry»"), "Failed to reject guillemet sorry"
    assert check_proof_hygiene('by have s := s!"{1}"; trivial'), "Failed to reject interpolated string literal"
    assert check_proof_hygiene('by have s := s! "{1}"; trivial'), "Failed to reject spaced interpolated string literal"
    assert check_proof_hygiene('by dbg_trace "{1}"; trivial'), "Failed to reject dbg_trace"
    assert check_proof_hygiene("by trivial", 'def c : Char × Nat := ⟨\'"\', 0⟩\nrun_cmd evil\n-- "'), "Unicode punct + char literal desynced stripper"
    assert check_proof_hygiene("by trivial", 'def s := ⟨r"\\", 0⟩\nrun_cmd evil\n-- "'), "Unicode punct + raw string desynced stripper"
    assert check_proof_hygiene("by trivial", 'def f := fun x ↦r"\\"\nrun_cmd evil\n-- "'), "Arrow + raw string desynced stripper"
    assert check_proof_hygiene("by trivial", 'def «a\n"» : Nat := 0\nrun_cmd evil\ndef «"» : Nat := 0'), "Multi-line guillemet desynced stripper"
    assert check_proof_hygiene("by done", "@[tactic Lean.Parser.Tactic.done] def evil : Unit := ()"), "Failed to reject @[tactic] attribute"
    assert check_proof_hygiene("by trivial", "@[term_elab foo] def evil : Unit := ()"), "Failed to reject @[term_elab]"
    assert check_proof_hygiene("by trivial", "@[command_elab foo] def evil : Unit := ()"), "Failed to reject @[command_elab]"
    assert check_proof_hygiene("by trivial", "def c : Char × Char := ('\n','\"')\nrun_cmd evil\n-- \""), "LF char literal desynced stripper"
    assert check_proof_hygiene("by trivial", "/-/- -/ run_cmd evil -- -/"), "Comment 3rd-char skip desynced stripper"
    assert check_proof_hygiene("by trivial", "def f : Id Int := do let x <--1; return x run_cmd evil"), "Left-arrow dash token desynced stripper"
    assert check_proof_hygiene("by trivial", "def S := { x : Int //-x = x }\nrun_cmd evil\n-- -/"), "Double-slash minus subtype token desynced stripper"
    assert check_proof_hygiene("by run_tac pure ()\n  trivial"), "Failed to reject run_tac"
    assert check_proof_hygiene("by exact by_elab pure (mkConst ``True.intro)"), "Failed to reject by_elab"
    assert not check_proof_hygiene("by trivial", "@[simp] private lemma helper_ok : 1 = 1 := rfl"), "Falsely rejected @[simp] helper lemma"
    assert not check_proof_hygiene('by have r := r"sorry #exit"; have «x_1» : Nat := 0; trivial'), "Falsely rejected zero-hash raw string or clean guillemet"
    assert not check_proof_hygiene('by have r := Foo.r"\\" + run_cmd_in_str"; trivial'), "Falsely treated dot-qualified r as raw string"
    assert not check_proof_hygiene("by have a : Array Nat := #[1, 2]; trivial"), "Falsely rejected array literal"
    assert not check_proof_hygiene("by intro x; ring"), "Falsely rejected clean tactic proof"

    # 2. Candidate, Traegheit base, and separate-process kernel replay builders work cleanly without leaking nonces
    iso_item = next(r for r in proving_rows if r["proof_isolated"])
    tr_item = next(r for r in proving_rows if not r["proof_isolated"])
    cand1 = build_candidate_lean_file(iso_item, "by trivial")
    ver1 = build_verifier_lean_file(iso_item, ok_marker="BENCH_OK_TEST1")
    assert f"import {iso_item['statement_module']}" in cand1 and "_root_._bench_candidate" in cand1
    assert "BENCH_OK" not in cand1 and "import Lean" not in cand1
    assert "Lean.Kernel.Environment.replay" in ver1 and "loadExts := false" in ver1
    assert "collectAxioms" in ver1 and "TYPE_MISMATCH" in ver1 and "BENCH_OK_TEST1" in ver1
    base2 = build_traegheit_base_lean_file(tr_item)
    cand2 = build_candidate_lean_file(tr_item, "by ring")
    ver2 = build_verifier_lean_file(tr_item, ok_marker="BENCH_OK_TEST2")
    assert "noncomputable def lstar" in base2 and "_bench_ref_sig" in base2
    assert "import BenchBase" in cand2 and "theorem _bench_candidate" in cand2 and "BENCH_OK" not in cand2
    assert "Lean.Kernel.Environment.replay" in ver2 and "collectAxioms" in ver2 and "TYPE_MISMATCH" in ver2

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


# (target, proof, should pass): one target of each kind with a correct proof, and a proof that Lean rejects.
LEAN_SELF_TEST = [
    (
        "Einstein1916.Grundlage.Eq9Count",
        "by dsimp only [Einstein1916.Grundlage.Eq9Count]; norm_num",
        True,
    ),
    (
        "Einstein1905.Traegheit.two_complexes",
        "by simp only [lstar, lorentzFactor, Real.cos_add_pi]; ring",
        True,
    ),
    ("Einstein1916.Grundlage.Eq9Count", "by trivial", False),
]


def run_lean_self_test(timeout: int) -> None:
    """Grade known proofs through Lean, so that a grader that rejects every submission fails here."""
    from concurrent.futures import ThreadPoolExecutor

    manifest = _load_manifest()
    rows = {r["id"]: r for r in _load_jsonl(os.path.join(BENCH_DIR, manifest["tracks"]["proving"]["file"]))}

    def one(case):
        tid, proof, want = case
        return tid, want, grade_proving_one(rows[tid], {"id": tid, "preamble": "", "proof": proof}, timeout)

    with ThreadPoolExecutor(max_workers=3) as ex:
        results = list(ex.map(one, LEAN_SELF_TEST))
    for tid, want, res in results:
        assert res["passed"] == want, f"{tid}: expected passed={want}, got {res['reason']}"
    print(f"grade_benchmark.py Lean self-test PASS ({len(results)} known submissions graded as expected)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Grade EinsteinBench submissions.")
    ap.add_argument("--self-test-lean", action="store_true", help="Grade known correct and wrong proofs through Lean")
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

    if args.self_test_lean:
        run_lean_self_test(args.timeout)
        return

    if not args.track or not args.submissions:
        ap.error("--track and --submissions are required unless --self-test or --self-test-lean is set")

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
