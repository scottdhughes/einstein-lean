#!/usr/bin/env python3
"""Kernel-Replay Verification, Module-Reachability, and External-Bridge Audit Gate for EinsteinFormal.

Python 3 standard library only.

Gates:
  1. Module Reachability, Source Hygiene & External Statement Bridge:
     - Verifies `EinsteinFormal.lean` transitively imports 100% of `.lean` files under `EinsteinFormal/`
       (ignoring comments and string literals).
     - Verifies zero banned tokens (`sorry`, `sorryAx`, `stop`, `admit`, `admitGoal`, `axiom`,
       `native_decide`, `ofReduceBool`, `trustCompiler`, `skipKernelTC`, `addDecl`, `addAndCompile`,
       `implemented_by`, `extern`, `unsafe`, `#exit`) outside comments, strings, raw strings, and
       `«...»` identifiers across `EinsteinFormal.lean`, `EinsteinFormal/**/*.lean`, and `bridges/*.lean`.
     - Verifies `bridges/InteropAndCHSHBridge.lean` imports zero `Proofs*` modules, typechecks cleanly,
       and uses only standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) via `CoreM`.
     - Verifies `ComparatorChallenges/` and `formalization.yaml` (v0.4) match the live corpus.
  2. Lean 4.37.1 Kernel Type-Pairing & Axiom Audit:
     - Verifies in `CoreM` that each of the 744 `Prop` statements (728 of the corpus, 16 of the supplement) matches its theorem's elaborated
       `ConstantInfo.type` (`levelParams = []`) plus all 9 `Traegheit1905` theorems (753 total), that
       all 753 use only `{propext, Classical.choice, Quot.sound}`, and runs `scripts/Axioms.lean`.
  3. Rust `nanoda-check` Independent Typechecker + Negative Controls:
     - Exports and checks all 753 theorems and their full transitive Mathlib closure, plus a
       `--expect-fail` missing-declaration control and a schema-valid ill-typed NDJSON kernel mutant.
  4. Rocq-Extracted OCaml `con-leche --verified` Kernel + Negative Controls:
     - Verifies the exported `v4.37.1` NDJSON declaration stream (checking all 753 target `thm` records
       are present) in the verified Rocq-extracted kernel and confirms rejection of both a malformed
       NDJSON stream and the schema-valid ill-typed NDJSON kernel mutant.
  5. Wolfram `LeanLink` (`KernelCheck`, a replay through Lean's own kernel, not an independent kernel)
     + Positive & Bad-Proof Controls:
     - Verifies 8 theorems across 6 modules (`EinsteinFormal.Traegheit1905`,
       `Schwarzschild1916.Proofs61b`, `KerrNewman1965.Proofs72`, `EPR1935.Proofs69b`, `EPR1935.Proofs69c`,
       `Hawking1974.Proofs71b`), plus a positive `LeanImportString` + `KernelCheck` control (`GoodStringAccepted`)
       and `LeanImportString` rejection of `theorem mutant_false : (1 : Nat) = 2 := rfl`.

Gates 1-2 need only Lean. Gates 3-5 need tools that are not distributed with this repository: `nanoda-check` and
`con-leche` on the PATH, and for Gate 5 a Wolfram Engine with the `LeanLink` paclet and a runner script, given by
`--leanlink-root` / `LEANLINK_ROOT` and `--wolfram-local` / `WOLFRAM_LOCAL`.

Usage:
    python3 scripts/verify_kernels.py --leanlink-root DIR --wolfram-local FILE
                                                        # run all 5 gates and write docs/MULTI_KERNEL_AUDIT.json
    python3 scripts/verify_kernels.py --skip-leanlink   # run Gates 1-4 (skip Wolfram LeanLink)
    python3 scripts/verify_kernels.py --skip-external   # run Gates 1-2 only (Lean 4 kernel + bridge + hygiene)
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Set, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import export_comparator  # noqa: E402
import lean_audit  # noqa: E402

ROOT = pathlib.Path(lean_audit.ROOT)
DOCS_DIR = ROOT / "docs"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_RE = re.compile(
    r"(?:#exit\b|\b(?:sorry|sorryAx|stop|admit|admitGoal|axiom|native_decide|ofReduceBool|trustCompiler|"
    r"skipKernelTC|addDecl|addAndCompile|implemented_by|extern|unsafe)\b)"
)

BRIDGE_FILE = ROOT / "bridges" / "InteropAndCHSHBridge.lean"
BRIDGE_THEOREMS = [
    "EinsteinFormal.Bridges.bridge_mathlib_tsirelson_and_classical_chsh",
    "EinsteinFormal.Bridges.bridge_mathlib_inner_product_cat0_quadrilateral",
    "EinsteinFormal.Bridges.bridge_textbook_kerr_newman_penrose_inequality",
    "EinsteinFormal.Bridges.bridge_physlib_and_mtw_vacuum_equivalence",
]

LEANLINK_CAPSTONES = [
    "Einstein1905.Traegheit.traegheit",
    "Einstein1916.Schwarzschild.eqKruskalSzekeres",
    "Einstein1965.KerrNewman.eqKerrNewmanEinsteinMaxwell",
    "Einstein1935.EPR.eqGeneralStarAlgebraTsirelson",
    "Einstein1935.EPR.eqPlanarMeanWidthAndSharedBitTriangle",
    "Einstein1935.EPR.eqSquareCutObstructionAndHadamardCAT0",
    "Einstein1974.Hawking.eqKerrNewmanAreaSpinChargeIdentity",
    "Einstein1974.Hawking.eqKerrNewmanPenroseMonotonicityAndEMTailShift",
]


def _find_bin(name: str, fallback: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    expanded = os.path.expanduser(fallback)
    return expanded if os.path.exists(expanded) else ""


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


def collect_corpus_theorems() -> Tuple[List[Tuple[str, str]], List[str], List[str], Dict[str, str]]:
    """Return `(prop_thm_pairs, traegheit_thms, ordered_all_thms, theorem_to_module_map)`."""
    stmts = lean_audit.statements()
    thms_map = lean_audit.proofs(stmts)
    sup_dirs = lean_audit.supplement_dirs()
    sup = lean_audit.statements(sup_dirs)
    thms_map.update(lean_audit.proofs(sup, sup_dirs))
    stmts = stmts + sup
    if lean_audit.failures:
        raise RuntimeError(f"lean_audit reported failures: {lean_audit.failures}")

    dir_by_pfile: Dict[str, str] = {}
    for d, f in lean_audit.lean_files(r"Proofs\d*[a-z]?\.lean$", lean_audit.DIRS + sup_dirs):
        dir_by_pfile[f] = os.path.basename(d)

    prop_thm_pairs: List[Tuple[str, str]] = []
    all_thms: List[str] = []
    thm_to_mod: Dict[str, str] = {}
    for _, ns, prop, _, _ in stmts:
        tname, pfile = thms_map[(ns, prop)]
        fq = f"{ns}.{tname}"
        prop_fq = f"{ns}.{prop}"
        prop_thm_pairs.append((prop_fq, fq))
        all_thms.append(fq)
        thm_to_mod[fq] = f"EinsteinFormal.{dir_by_pfile[pfile]}.{pfile[:-5]}"

    tr_rel, tr_list = lean_audit.TRAEGHEIT
    tr_ns = lean_audit.namespace(lean_audit.read(str(ROOT / tr_rel)))
    tr_mod = tr_rel[:-5].replace("/", ".")
    tr_thms: List[str] = []
    for tname in tr_list:
        fq = f"{tr_ns}.{tname}" if tr_ns else tname
        tr_thms.append(fq)
        all_thms.append(fq)
        thm_to_mod[fq] = tr_mod

    return prop_thm_pairs, tr_thms, all_thms, thm_to_mod


def _count_ndjson_target_thms(ndjson_path: pathlib.Path, target_thms: Set[str]) -> Tuple[int, Set[str]]:
    """Scan lean4export NDJSON declaration records and check which target theorems are exported as `thm`."""
    names: Dict[int, str] = {0: ""}
    thm_names: Set[str] = set()
    total_thms = 0
    with open(ndjson_path, encoding="utf-8") as fh:
        for line in fh:
            if line.startswith('{"in"') or '"in":' in line[:12]:
                d = json.loads(line)
                if "in" in d:
                    if "str" in d:
                        pre = names.get(d["str"]["pre"], "")
                        names[d["in"]] = (pre + "." if pre else "") + d["str"]["str"]
                    elif "num" in d:
                        pre = names.get(d["num"]["pre"], "")
                        names[d["in"]] = (pre + "." if pre else "") + str(d["num"]["i"])
            elif line.startswith('{"thm"'):
                total_thms += 1
                tid = json.loads(line)["thm"]["name"]
                nm = names.get(tid, "")
                if nm in target_thms:
                    thm_names.add(nm)
    return total_thms, thm_names


def _build_and_verify_ill_typed_mutant(
    lake_bin: str,
    exporter_bin: str,
    nanoda_bin: str,
    con_leche_bin: str,
    scratch: pathlib.Path,
) -> Tuple[bool, bool, int, int]:
    """Create a schema-valid NDJSON kernel mutant (Nat-valued proof of True) and verify nanoda + con-leche reject it."""
    mproj = scratch / "ill_typed_mutant_proj"
    mproj.mkdir(parents=True, exist_ok=True)
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    (mproj / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (mproj / "lakefile.toml").write_text(
        'name = "mutantseed"\ndefaultTargets = ["MutantSeed"]\n\n[[lean_lib]]\nname = "MutantSeed"\n',
        encoding="utf-8",
    )
    (mproj / "MutantSeed.lean").write_text(
        "def natVal : Nat := 0\ntheorem goodThm : True := True.intro\n",
        encoding="utf-8",
    )
    r_b = subprocess.run([lake_bin, "build", "MutantSeed"], cwd=mproj, capture_output=True, text=True)
    if r_b.returncode != 0:
        raise RuntimeError(f"Failed to build mutant seed project:\n{r_b.stdout}\n{r_b.stderr}")

    seed_ndjson = mproj / "seed.ndjson"
    with open(seed_ndjson, "w", encoding="utf-8") as fh:
        r_exp = subprocess.run(
            [lake_bin, "env", exporter_bin, "MutantSeed", "--", "natVal", "goodThm"],
            cwd=mproj,
            stdout=fh,
            stderr=subprocess.PIPE,
            text=True,
        )
    if r_exp.returncode != 0 or seed_ndjson.stat().st_size == 0:
        raise RuntimeError(f"Failed to export mutant seed NDJSON: {r_exp.stderr}")

    names: Dict[int, str] = {0: ""}
    nat_val_expr = None
    lines = seed_ndjson.read_text(encoding="utf-8").splitlines()
    mutated_lines: List[str] = []
    mutated = False
    for line in lines:
        d = json.loads(line)
        if "in" in d:
            if "str" in d:
                pre = names.get(d["str"]["pre"], "")
                names[d["in"]] = (pre + "." if pre else "") + d["str"]["str"]
            elif "num" in d:
                pre = names.get(d["num"]["pre"], "")
                names[d["in"]] = (pre + "." if pre else "") + str(d["num"]["i"])
        elif "def" in d and names.get(d["def"]["name"]) == "natVal":
            nat_val_expr = d["def"]["value"]
        mutated_lines.append(line)

    if nat_val_expr is None:
        raise RuntimeError("Could not locate natVal value expression in seed NDJSON")

    bad_lines: List[str] = []
    for line in mutated_lines:
        d = json.loads(line)
        if "thm" in d and names.get(d["thm"]["name"]) == "goodThm":
            d["thm"]["value"] = nat_val_expr
            bad_lines.append(json.dumps(d, separators=(",", ":")))
            mutated = True
        else:
            bad_lines.append(line)
    if not mutated:
        raise RuntimeError("Could not locate goodThm theorem record in seed NDJSON")

    bad_ndjson = mproj / "ill_typed_mutant.ndjson"
    bad_ndjson.write_text("\n".join(bad_lines) + "\n", encoding="utf-8")

    nanoda_seed_cfg = mproj / "nanoda_seed.json"
    nanoda_bad_cfg = mproj / "nanoda_bad.json"
    for cfg_p, exp_p in ((nanoda_seed_cfg, seed_ndjson), (nanoda_bad_cfg, bad_ndjson)):
        cfg_p.write_text(
            json.dumps(
                {
                    "export_file_path": str(exp_p),
                    "use_stdin": False,
                    "permitted_axioms": sorted(ALLOWED_AXIOMS),
                    "unpermitted_axiom_hard_error": True,
                    "unsafe_permit_all_axioms": False,
                    "nat_extension": True,
                    "string_extension": True,
                    "num_threads": 1,
                    "pp_declars": ["goodThm"],
                    "unknown_pp_declar_hard_error": True,
                    "pp_to_stdout": False,
                    "print_success_message": True,
                    "print_axioms": False,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
    r_nd_seed = subprocess.run([nanoda_bin, str(nanoda_seed_cfg)], capture_output=True, text=True)
    r_cl_seed = subprocess.run([con_leche_bin, "--verified", str(seed_ndjson)], capture_output=True, text=True)
    if r_nd_seed.returncode != 0 or r_cl_seed.returncode != 0:
        raise RuntimeError(
            f"Unmodified seed NDJSON failed kernel check: nanoda={r_nd_seed.returncode}, con-leche={r_cl_seed.returncode}"
        )

    r_nd_bad = subprocess.run([nanoda_bin, str(nanoda_bad_cfg)], capture_output=True, text=True)
    nd_bad_out = (r_nd_bad.stdout + "\n" + r_nd_bad.stderr).strip()
    nd_is_type_err = r_nd_bad.returncode != 0 and ("def_eq" in nd_bad_out or "TypeMismatch" in nd_bad_out)
    r_cl_bad = subprocess.run([con_leche_bin, "--verified", str(bad_ndjson)], capture_output=True, text=True)
    cl_is_type_err = r_cl_bad.returncode == 1
    return (nd_is_type_err, cl_is_type_err, r_nd_bad.returncode, r_cl_bad.returncode)


def run_gate1_reachability_hygiene_and_bridge(lake_bin: str) -> Dict:
    print("=== [Gate 1] Module Reachability, Source Hygiene & External Bridge ===", flush=True)
    # 1. Reachability from EinsteinFormal.lean
    all_mods: Set[str] = set()
    for path in sorted((ROOT / "EinsteinFormal").rglob("*.lean")):
        rel = path.relative_to(ROOT).with_suffix("")
        all_mods.add(".".join(rel.parts))

    visited: Set[str] = set()
    queue = ["EinsteinFormal"]
    while queue:
        mod = queue.pop()
        if mod in visited:
            continue
        visited.add(mod)
        fpath = ROOT / (mod.replace(".", "/") + ".lean")
        if not fpath.exists():
            continue
        txt = _strip_lean_comments_and_strings(fpath.read_text(encoding="utf-8"))
        for m in re.finditer(r"^\s*import\s+(EinsteinFormal(?:\.[\w']+)*)", txt, re.M):
            queue.append(m.group(1))

    unreached = sorted(all_mods - visited)
    if unreached:
        raise RuntimeError(f"Unimported modules under EinsteinFormal/: {unreached}")
    print(f"  [PASS] 100% module reachability: EinsteinFormal.lean reaches all {len(all_mods)} library modules.", flush=True)

    # 2. Source hygiene across EinsteinFormal.lean, EinsteinFormal/**/*.lean, and bridges/*.lean
    bridge_files = sorted((ROOT / "bridges").glob("*.lean")) if (ROOT / "bridges").is_dir() else []
    scan_files = [ROOT / "EinsteinFormal.lean"] + sorted((ROOT / "EinsteinFormal").rglob("*.lean")) + bridge_files
    for lf in scan_files:
        stripped = _strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        hits = BANNED_RE.findall(stripped)
        if hits:
            raise RuntimeError(f"Banned token(s) {hits} found in {lf.relative_to(ROOT)}")
    print(f"  [PASS] Source hygiene: scanned {len(scan_files)} Lean files (0 banned tokens).", flush=True)

    # 3. External bridge zero-Proofs import isolation + CoreM ConstantInfo & axiom audit
    if not BRIDGE_FILE.exists():
        raise RuntimeError(f"Missing external statement bridge: {BRIDGE_FILE}")
    bridge_txt = BRIDGE_FILE.read_text(encoding="utf-8")
    bridge_stripped = _strip_lean_comments_and_strings(bridge_txt)
    for imp in re.findall(r"^\s*import\s+(\S+)", bridge_stripped, re.M):
        if ".Proofs" in imp or imp == "EinsteinFormal" or "Traegheit1905" in imp:
            raise RuntimeError(f"External bridge {BRIDGE_FILE.name} imports proof module: {imp}")

    bt_literals = ", ".join(f'"{bt}"' for bt in BRIDGE_THEOREMS)
    bridge_probe = (
        "import Lean\n"
        + bridge_txt
        + "\n"
        + f"""
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let parseName (s : String) : Name := (s.splitOn ".").foldl Name.mkStr Name.anonymous
  for req in [{bt_literals}] do
    let nm := parseName req
    let some (.thmInfo _) := env.find? nm
      | throwError "MISSING_BRIDGE_THEOREM: {{req}}"
    let axs ← collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "FORBIDDEN_BRIDGE_AXIOMS in {{req}}: {{bad}}"
  for (c, _) in env.constants.toList do
    if (env.getModuleIdxFor? c).isNone then
      let axs ← collectAxioms c
      let bad := axs.filter fun a => !allowed.contains a
      if !bad.isEmpty then
        throwError "FORBIDDEN_LOCAL_AXIOMS in {{c}}: {{bad}}"
  IO.println "BRIDGE_AXIOMS_OK"
"""
    )
    r_br = subprocess.run(
        [lake_bin, "env", "lean", "--stdin"],
        cwd=ROOT,
        input=bridge_probe,
        capture_output=True,
        text=True,
    )
    if r_br.returncode != 0 or "BRIDGE_AXIOMS_OK" not in r_br.stdout:
        raise RuntimeError(f"Bridge verification failed:\n{r_br.stdout}\n{r_br.stderr}")
    print(f"  [PASS] External statement bridge: {len(BRIDGE_THEOREMS)} bridge theorems verified via CoreM (0 Proofs imports).", flush=True)

    # 4. ComparatorChallenges & formalization.yaml sync check
    rc_comp = export_comparator.write_or_check(check_only=True)
    if rc_comp != 0:
        raise RuntimeError("ComparatorChallenges / formalization.yaml out of date (run scripts/export_comparator.py)")

    return {
        "library_modules_total": len(all_mods),
        "library_modules_unreached": 0,
        "hygiene_scanned_files": len(scan_files),
        "bridge_file": str(BRIDGE_FILE.relative_to(ROOT)),
        "bridge_theorems": BRIDGE_THEOREMS,
    }


def run_gate2_lean_kernel(
    lake_bin: str,
    prop_thm_pairs: List[Tuple[str, str]],
    tr_thms: List[str],
) -> Dict:
    print("=== [Gate 2] Lean 4.37.1 Kernel Type-Pairing & Axiom Audit ===", flush=True)
    t0 = time.monotonic()
    pair_literals = ", ".join(f'("{p}", "{t}")' for p, t in prop_thm_pairs)
    tr_literals = ", ".join(f'"{t}"' for t in tr_thms)
    probe = f"""import EinsteinFormal
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let parseName (s : String) : Name := (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let pairs : List (String × String) := [{pair_literals}]
  for (propStr, thmStr) in pairs do
    let propNm := parseName propStr
    let thmNm := parseName thmStr
    let some (.thmInfo ciThm) := env.find? thmNm
      | throwError "MISSING_THEOREM: {{thmStr}}"
    if !ciThm.levelParams.isEmpty then
      throwError "UNEXPECTED_UNIVERSE_PARAMS on {{thmStr}}: {{ciThm.levelParams}}"
    if ciThm.type != mkConst propNm [] then
      throwError "PROP_THEOREM_TYPE_MISMATCH: {{thmStr}} has {{ciThm.type}}, expected {{propStr}}"
    let axs ← collectAxioms thmNm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "FORBIDDEN_AXIOMS on {{thmStr}}: {{bad}}"
  let trThms : List String := [{tr_literals}]
  for thmStr in trThms do
    let thmNm := parseName thmStr
    let some (.thmInfo _) := env.find? thmNm
      | throwError "MISSING_TRAEGHEIT_THEOREM: {{thmStr}}"
    let axs ← collectAxioms thmNm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "FORBIDDEN_AXIOMS on {{thmStr}}: {{bad}}"
  IO.println s!"CORPUS_OK: {{pairs.length}} props, {{trThms.length}} traegheit"
"""
    r_core = subprocess.run(
        [lake_bin, "env", "lean", "--stdin"],
        cwd=ROOT,
        input=probe,
        capture_output=True,
        text=True,
    )
    expected_marker = f"CORPUS_OK: {len(prop_thm_pairs)} props, {len(tr_thms)} traegheit"
    if r_core.returncode != 0 or expected_marker not in r_core.stdout:
        raise RuntimeError(f"CoreM corpus Prop<->theorem & axiom verification failed:\n{r_core.stdout}\n{r_core.stderr}")

    r_ax = subprocess.run(
        [lake_bin, "env", "lean", str(ROOT / "scripts" / "Axioms.lean")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    out_ax = (r_ax.stdout + "\n" + r_ax.stderr).strip()
    last_line = out_ax.splitlines()[-1] if out_ax else ""
    m = re.match(r"axioms: (\d+) constants checked, (\d+) dependencies outside", last_line)
    if r_ax.returncode != 0 or not m or m.group(2) != "0":
        raise RuntimeError(f"scripts/Axioms.lean failed:\n{out_ax[-2000:]}")
    elapsed = round(time.monotonic() - t0, 2)
    n_checked = len(prop_thm_pairs) + len(tr_thms)
    print(
        f"  [PASS] Lean 4.37.1 verified all {n_checked} theorems ({len(prop_thm_pairs)} Prop types matched) & "
        f"{m.group(1)} environment constants ({elapsed}s).",
        flush=True,
    )
    return {
        "theorems_checked": n_checked,
        "prop_types_matched": len(prop_thm_pairs),
        "traegheit_theorems_checked": len(tr_thms),
        "environment_constants_checked": int(m.group(1)),
        "axioms_summary": last_line,
        "elapsed_s": elapsed,
    }


def run_gate3_and_4_nanoda_con_leche(
    lake_bin: str,
    nanoda_bin: str,
    con_leche_bin: str,
    scratch: pathlib.Path,
    all_thms: List[str],
    threads: int = 4,
) -> Tuple[Dict, Dict]:
    print("=== [Gate 3] Rust `nanoda-check` Independent Kernel + Negative Controls ===", flush=True)
    nd_out = scratch / "nanoda_export"
    nd_out.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    r_nd = subprocess.run(
        [
            nanoda_bin,
            "-C",
            str(ROOT),
            "-m",
            "EinsteinFormal",
            "--no-build",
            "--threads",
            str(threads),
            "--out",
            str(nd_out),
        ]
        + all_thms,
        capture_output=True,
        text=True,
    )
    nd_elapsed = round(time.monotonic() - t0, 2)
    nd_combined = (r_nd.stdout + "\n" + r_nd.stderr).strip()
    nd_summary_lines = [
        re.sub(r";\s*artifacts\s+\S+", "", l)
        for l in nd_combined.splitlines()
        if "nanoda-check" in l or "Checked" in l
    ]
    if r_nd.returncode != 0:
        raise RuntimeError(f"nanoda-check failed (rc={r_nd.returncode}):\n{nd_combined[-2500:]}")

    rec_path = nd_out / "record.json"
    if not rec_path.exists():
        raise RuntimeError(f"Missing nanoda-check record.json at {rec_path}")
    nd_rec = json.loads(rec_path.read_text(encoding="utf-8"))
    if (
        not nd_rec.get("accepted")
        or nd_rec.get("export", {}).get("exporter_exit") != 0
        or nd_rec.get("export", {}).get("missing_names")
        or nd_rec.get("offending_axioms")
        or set(nd_rec.get("decls", [])) != set(all_thms)
        or len(nd_rec.get("decls", [])) != len(all_thms)
        or int(nd_rec.get("checked", 0)) < len(all_thms)
    ):
        raise RuntimeError(f"nanoda-check record.json failed strict audit checks: {nd_rec}")

    r_nd_neg = subprocess.run(
        [
            nanoda_bin,
            "-C",
            str(ROOT),
            "-m",
            "EinsteinFormal",
            "--no-build",
            "--expect-fail",
            "EinsteinFormal.nonexistent_mutant_theorem",
        ],
        capture_output=True,
        text=True,
    )
    if r_nd_neg.returncode != 0:
        raise RuntimeError("nanoda-check missing-name negative control failed!")

    ndjson_path = nd_out / "export.ndjson"
    exporter_bin = nd_rec["lean4export"]["binary"]
    nanoda_raw_bin = nd_rec["nanoda"]["path"]
    nd_type_rejected, cl_type_rejected, nd_type_rc, cl_type_rc = _build_and_verify_ill_typed_mutant(
        lake_bin=lake_bin,
        exporter_bin=exporter_bin,
        nanoda_bin=nanoda_raw_bin,
        con_leche_bin=con_leche_bin,
        scratch=scratch,
    )
    if not nd_type_rejected or not cl_type_rejected:
        raise RuntimeError(
            f"Ill-typed NDJSON kernel mutant control was not rejected by both kernels: "
            f"nanoda={nd_type_rejected} (rc={nd_type_rc}), con-leche={cl_type_rejected} (rc={cl_type_rc})"
        )

    ndjson_mb = round(ndjson_path.stat().st_size / (1024 * 1024), 2)
    print(
        f"  [PASS] nanoda-check accepted {nd_rec['checked']} declarations ({len(all_thms)} requested, "
        f"{ndjson_mb} MB NDJSON, {nd_elapsed}s) & rejected both missing-name and ill-typed NDJSON mutants.",
        flush=True,
    )

    gate3_info = {
        "theorems_requested": len(all_thms),
        "declarations_checked": int(nd_rec["checked"]),
        "export_ndjson_mb": ndjson_mb,
        "summary": "\n".join(nd_summary_lines),
        "missing_name_control_rejected": (r_nd_neg.returncode == 0),
        "ill_typed_mutant_rejected": nd_type_rejected,
        "ill_typed_mutant_rc": nd_type_rc,
        "elapsed_s": nd_elapsed,
    }

    print("=== [Gate 4] Rocq-Extracted OCaml `con-leche --verified` + Negative Controls ===", flush=True)
    total_nd_thms, found_targets = _count_ndjson_target_thms(ndjson_path, set(all_thms))
    missing_targets = sorted(set(all_thms) - found_targets)
    if missing_targets:
        raise RuntimeError(f"Exported NDJSON missing target `thm` records: {missing_targets[:10]}")

    t1 = time.monotonic()
    r_cl = subprocess.run(
        [con_leche_bin, "--verified", f"--jobs={threads}", str(ndjson_path)],
        capture_output=True,
        text=True,
    )
    cl_elapsed = round(time.monotonic() - t1, 2)
    if r_cl.returncode != 0:
        raise RuntimeError(f"con-leche --verified failed (rc={r_cl.returncode}):\n{r_cl.stdout}\n{r_cl.stderr}")
    m_cl = re.search(r"accepted\s+(\d+)\s+declarations", r_cl.stdout)
    if not m_cl:
        raise RuntimeError(f"Unexpected con-leche stdout format: {r_cl.stdout!r}")

    bad_ndjson = scratch / "corrupted_export.ndjson"
    bad_ndjson.write_text('{"corrupted_record": true}\n', encoding="utf-8")
    r_cl_neg = subprocess.run(
        [con_leche_bin, "--verified", str(bad_ndjson)],
        capture_output=True,
        text=True,
    )
    if r_cl_neg.returncode == 0:
        raise RuntimeError("con-leche corrupted-stream negative control unexpectedly exited 0!")
    print(
        f"  [PASS] {r_cl.stdout.strip()} ({len(found_targets)}/{len(all_thms)} target thms verified in NDJSON, "
        f"{cl_elapsed}s) & rejected corrupted stream (rc={r_cl_neg.returncode}) + ill-typed mutant (rc={cl_type_rc}).",
        flush=True,
    )
    gate4_info = {
        "stdout": r_cl.stdout.strip(),
        "declarations_accepted": int(m_cl.group(1)),
        "target_theorems_present_in_ndjson": len(found_targets),
        "total_thm_records_in_ndjson": total_nd_thms,
        "declaration_count_note": (
            "nanoda counts inductive types, constructors, and recursors individually, whereas con-leche counts "
            "top-level NDJSON declaration records."
        ),
        "stats": r_cl.stderr.strip(),
        "corrupted_stream_rejected": (r_cl_neg.returncode != 0),
        "corrupted_stream_rc": r_cl_neg.returncode,
        "ill_typed_mutant_rejected": cl_type_rejected,
        "ill_typed_mutant_rc": cl_type_rc,
        "elapsed_s": cl_elapsed,
    }
    return gate3_info, gate4_info


def run_gate5_leanlink(
    wolfram_local: str,
    leanlink_root: str,
    scratch: pathlib.Path,
    thm_to_mod: Dict[str, str],
) -> Dict:
    print("=== [Gate 5] Wolfram `LeanLink` (`KernelCheck`) + Negative Mutant Control ===", flush=True)
    # Group capstones by defining Lean module
    batches_map: Dict[str, List[str]] = {}
    for fq in LEANLINK_CAPSTONES:
        if fq not in thm_to_mod:
            raise RuntimeError(f"Capstone theorem {fq} not found in corpus")
        batches_map.setdefault(thm_to_mod[fq], []).append(fq)

    batch_items = list(batches_map.items())
    outputs: List[str] = []
    t0 = time.monotonic()
    for idx, (mod_name, thms_batch) in enumerate(batch_items, start=1):
        ns_prefix = ".".join(thms_batch[0].split(".")[:2])
        check_mutant = idx == len(batch_items)
        wls_path = scratch / f"leanlink_batch_{idx:02d}.wls"
        wl_list = ", ".join(f'"{t}"' for t in thms_batch)
        mutant_block = ""
        if check_mutant:
            mutant_block = """
goodEnv = Quiet[LeanImportString["theorem good_str : (1 : Nat) + 1 = 2 := rfl"]];
goodKC = If[Head[goodEnv] === LeanEnvironment, goodEnv["good_str"]["KernelCheck"], $Failed];
WriteString["stdout", "  GoodStringAccepted=", ToString[Head[goodKC] === Success], "\\n"];
If[Head[goodKC] =!= Success, Exit[1]];
Clear[goodKC, goodEnv];
badEnv = Quiet[LeanImportString["theorem mutant_false : (1 : Nat) = 2 := rfl"]];
WriteString["stdout", "  MutantRejected=", ToString[Head[badEnv] =!= LeanEnvironment], "\\n"];
If[Head[badEnv] === LeanEnvironment, Exit[1]];
"""
        # EinsteinFormal pins Lean v4.37.1; load the given LeanLink by path (a registered paclet of a
        # higher version would win over PacletDirectoryLoad) and its shared-stack adapter.
        wls_path.write_text(
            f"""llRoot = {json.dumps(leanlink_root)};
Get[FileNameJoin[{{llRoot, "bootstrap.wl"}}]];
Get[FileNameJoin[{{llRoot, "upstream", "LeanLink", "Kernel", "LeanLink.wl"}}]];
Get[FileNameJoin[{{llRoot, "shared-stack.wl"}}]];
proj = {json.dumps(str(ROOT))};
env = LeanImport["{mod_name}", "ProjectDir" -> proj, "Filter" -> "{ns_prefix}"];
WriteString["stdout", "LL_Batch[{idx}/{len(batch_items)}, {mod_name}]_Head=", ToString[Head[env]], "\\n"];
If[Head[env] =!= LeanEnvironment, Exit[1]];
thms = {{{wl_list}}};
Do[
  kc = env[nm]["KernelCheck"];
  WriteString["stdout", "  KC[", nm, "]=", ToString[Head[kc]], "\\n"];
  If[Head[kc] =!= Success, Exit[1]];
  Clear[kc],
  {{nm, thms}}
];
Clear[env];
{mutant_block}Exit[0];
""",
            encoding="utf-8",
        )
        r_ll = None
        for attempt in range(1, 4):
            r_ll = subprocess.run(
                [sys.executable, wolfram_local, "--file", str(wls_path), "--timeout", "360"],
                capture_output=True,
                text=True,
            )
            if r_ll.returncode == 0:
                break
            print(f"  [LeanLink batch {idx}/{len(batch_items)} attempt {attempt}/3 rc={r_ll.returncode}; retrying...]", flush=True)
            time.sleep(3)
        assert r_ll is not None
        print(r_ll.stdout.strip(), flush=True)
        if r_ll.returncode != 0:
            raise RuntimeError(f"LeanLink batch {idx}/{len(batch_items)} ({mod_name}) failed:\n{r_ll.stderr}")
        outputs.append(r_ll.stdout.strip())

    elapsed = round(time.monotonic() - t0, 2)
    combined_ll = "\n".join(outputs)
    good_accepted = "GoodStringAccepted=True" in combined_ll
    bad_proof_rejected = "MutantRejected=True" in combined_ll
    if not good_accepted:
        raise RuntimeError("Wolfram LeanLink positive LeanImportString control marker `GoodStringAccepted=True` missing from stdout")
    if not bad_proof_rejected:
        raise RuntimeError("Wolfram LeanLink bad-proof mutant marker `MutantRejected=True` missing from stdout")
    print(f"  [PASS] Wolfram LeanLink verified {len(LEANLINK_CAPSTONES)} theorems across {len(batch_items)} modules & passed string-import positive/mutant controls ({elapsed}s).", flush=True)
    return {
        "capstones_checked": len(LEANLINK_CAPSTONES),
        "capstones": LEANLINK_CAPSTONES,
        "batches": len(batch_items),
        "string_import_positive_control": good_accepted,
        "elaborator_bad_proof_rejected": bad_proof_rejected,
        "stdout": combined_ll,
        "elapsed_s": elapsed,
    }


def _default_wolfram_local() -> str:
    env_p = os.environ.get("WOLFRAM_LOCAL")
    if env_p:
        return env_p
    return shutil.which("wolfram_local.py") or ""


def _default_leanlink_root() -> str:
    return os.environ.get("LEANLINK_ROOT", "")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--no-build", action="store_true", help="Skip running `lake build EinsteinFormal` before auditing (assumes `.olean`s are already current)")
    ap.add_argument("--skip-external", action="store_true", help="Run Gates 1-2 only (Lean 4 kernel, reachability, hygiene, bridge)")
    ap.add_argument("--skip-leanlink", action="store_true", help="Skip Gate 5 (Wolfram LeanLink)")
    ap.add_argument("--threads", type=int, default=4, help="Worker threads for nanoda-check and con-leche")
    ap.add_argument(
        "--wolfram-local",
        default=_default_wolfram_local(),
        help="Path to wolfram_local.py wrapper (or set WOLFRAM_LOCAL)",
    )
    ap.add_argument(
        "--leanlink-root",
        default=_default_leanlink_root(),
        help="Path to LeanLink integration directory (or set LEANLINK_ROOT)",
    )
    ap.add_argument(
        "--out",
        default=None,
        help="Output JSON path (defaults to docs/MULTI_KERNEL_AUDIT.json only when all 5 gates run)",
    )
    args = ap.parse_args()

    lake_bin = _find_bin("lake", "~/.elan/bin/lake")
    if not lake_bin:
        print("FAIL: `lake` not found on PATH or ~/.elan/bin/lake", file=sys.stderr)
        return 1

    # Check the external tools before any gate runs, so a missing tool fails at once.
    nanoda_bin = con_leche_bin = None
    wolfram_local = leanlink_root = ""
    if not args.skip_external:
        nanoda_bin = _find_bin("nanoda-check", "~/.local/bin/nanoda-check")
        con_leche_bin = _find_bin("con-leche", "~/.local/bin/con-leche")
        if not nanoda_bin or not con_leche_bin:
            print(
                f"FAIL: missing external kernel checker(s): nanoda-check={nanoda_bin!r}, con-leche={con_leche_bin!r}. "
                f"Pass --skip-external to run Gates 1-2 only.",
                file=sys.stderr,
            )
            return 1
        if not args.skip_leanlink:
            wolfram_local = os.path.expanduser(args.wolfram_local or "")
            leanlink_root = os.path.expanduser(args.leanlink_root or "")
            if not wolfram_local or not leanlink_root or not os.path.exists(wolfram_local) or not os.path.exists(os.path.join(leanlink_root, "upstream", "LeanLink")):
                print(
                    "FAIL: Wolfram LeanLink (v4.37.1) not found. Pass --leanlink-root / --wolfram-local (or set "
                    "LEANLINK_ROOT / WOLFRAM_LOCAL), or --skip-leanlink to run Gates 1-4.",
                    file=sys.stderr,
                )
                return 1

    scratch = pathlib.Path(tempfile.mkdtemp(prefix="einstein_formal_audit_"))
    try:
        if not args.no_build:
            print("=== [Pre-Check] Building EinsteinFormal ===", flush=True)
            subprocess.run([lake_bin, "build", "EinsteinFormal"], cwd=str(ROOT), check=True)
        prop_thm_pairs, tr_thms, all_thms, thm_to_mod = collect_corpus_theorems()
        g1 = run_gate1_reachability_hygiene_and_bridge(lake_bin)
        g2 = run_gate2_lean_kernel(lake_bin, prop_thm_pairs, tr_thms)

        report: Dict = {
            "lean_toolchain": "leanprover/lean4:v4.37.1",
            "theorems_total": len(all_thms),
            "supplement_theorems": sum(t.startswith(tuple(ns + "." for ns in lean_audit.SUPPLEMENT)) for t in all_thms),
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "gate1_reachability_hygiene_bridge": g1,
            "gate2_lean_kernel": g2,
        }

        if not args.skip_external:
            g3, g4 = run_gate3_and_4_nanoda_con_leche(lake_bin, nanoda_bin, con_leche_bin, scratch, all_thms, threads=args.threads)
            report["gate3_nanoda"] = g3
            report["gate4_con_leche"] = g4

            if not args.skip_leanlink:
                g5 = run_gate5_leanlink(wolfram_local, leanlink_root, scratch, thm_to_mod)
                report["gate5_wolfram_leanlink"] = g5

        out_target = args.out
        if out_target is None and not args.skip_external and not args.skip_leanlink:
            out_target = str(DOCS_DIR / "MULTI_KERNEL_AUDIT.json")

        if out_target:
            out_p = pathlib.Path(out_target)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
            rel_or_abs = out_p.relative_to(ROOT) if out_p.is_relative_to(ROOT) else out_p
            print(f"ALL REQUESTED KERNEL GATES PASSED -> {rel_or_abs}", flush=True)
        else:
            print("ALL REQUESTED KERNEL GATES PASSED (partial run; docs/MULTI_KERNEL_AUDIT.json left untouched).", flush=True)
        return 0
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
