#!/usr/bin/env python3
"""Generate Comparator challenge configs (`ComparatorChallenges/*.json`) and root `formalization.yaml` (v0.4).

Python 3 standard library only.

Usage:
    python3 scripts/export_comparator.py                     # write ComparatorChallenges/*.json, README.md, formalization.yaml
    python3 scripts/export_comparator.py --check             # verify all generated files match the live Lean corpus
    python3 scripts/export_comparator.py --materialize-stubs # emit temporary sorry-stub .lean modules for `lake env comparator`
    python3 scripts/export_comparator.py --clean-stubs       # remove materialized sorry-stub .lean modules
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from typing import Dict, List, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import corpus_parser  # noqa: E402
import lean_audit  # noqa: E402

ROOT = corpus_parser.ROOT
COMPARATOR_DIR = os.path.join(ROOT, "ComparatorChallenges")
FORMALIZATION_YAML = os.path.join(ROOT, "formalization.yaml")

PERMITTED_AXIOMS = [
    "propext",
    "Quot.sound",
    "Classical.choice",
]

WORK_AUTHORS: Dict[str, List[str]] = {
    "lichtquanten-1905": ["Albert Einstein"],
    "brownsche-1905": ["Albert Einstein"],
    "elektrodynamik-1905": ["Albert Einstein"],
    "traegheit-1905": ["Albert Einstein"],
    "schwerkraft-1911": ["Albert Einstein"],
    "nov4-1915": ["Albert Einstein"],
    "nov11-1915": ["Albert Einstein"],
    "nov18-1915": ["Albert Einstein"],
    "nov25-1915": ["Albert Einstein"],
    "schwarzschild-1916": [
        "Karl Schwarzschild",
        "Arthur S. Eddington",
        "David Finkelstein",
        "Martin D. Kruskal",
        "George Szekeres",
    ],
    "reissner-nordstrom-1916": [
        "Hans Reissner",
        "Gunnar Nordström",
        "Jørg Tofte Jebsen",
        "George D. Birkhoff",
    ],
    "grundlage-1916": ["Albert Einstein"],
    "naeherung-1916": ["Albert Einstein"],
    "hamilton-1916": ["Albert Einstein"],
    "kosmologie-1917": ["Albert Einstein"],
    "gravitationswellen-1918": ["Albert Einstein"],
    "prinzipielles-1918": ["Albert Einstein"],
    "desitter-1918": ["Albert Einstein"],
    "energiesatz-1918": ["Albert Einstein"],
    "friedmann-1922": ["Alexander Friedmann", "Albert Einstein"],
    "lemaitre-1927": ["Georges Lemaître"],
    "epr-1935": [
        "Albert Einstein",
        "Boris Podolsky",
        "Nathan Rosen",
        "David Bohm",
        "John S. Bell",
        "John F. Clauser",
        "Michael A. Horne",
        "Abner Shimony",
        "Richard A. Holt",
        "Boris S. Cirel'son",
    ],
    "einstein-rosen-1935": ["Albert Einstein", "Nathan Rosen", "Martin D. Kruskal"],
    "flrw-1935": ["Howard P. Robertson", "Arthur G. Walker", "Ivor M. H. Etherington"],
    "tov-1939": [
        "Richard C. Tolman",
        "J. Robert Oppenheimer",
        "George M. Volkoff",
        "Hans A. Buchdahl",
    ],
    "oppenheimer-snyder-1939": ["J. Robert Oppenheimer", "Hartland Snyder"],
    "adm-1959": ["Richard Arnowitt", "Stanley Deser", "Charles W. Misner"],
    "weyl-penrose-1963": ["Hermann Weyl", "Roger Penrose"],
    "kerr-1963": ["Roy P. Kerr", "Robert H. Boyer", "Richard W. Lindquist"],
    "penrose-1965": ["Roger Penrose", "Amalkumar Raychaudhuri"],
    "kerr-newman-1965": [
        "Ezra T. Newman",
        "E. Couch",
        "K. Chinnapared",
        "A. Exton",
        "A. Prakash",
        "R. Torrence",
    ],
    "hawking-1974": [
        "Demetrios Christodoulou",
        "Remo Ruffini",
        "Stephen W. Hawking",
        "Larry Smarr",
        "James M. Bardeen",
        "Brandon Carter",
        "Jacob D. Bekenstein",
    ],
    "hawking-1975": ["Stephen W. Hawking"],
}


FIRST_PRINT_EINSTEIN_IDS = {
    "elektrodynamik-1905",
    "traegheit-1905",
    "schwerkraft-1911",
    "nov4-1915",
    "nov11-1915",
    "nov18-1915",
    "nov25-1915",
    "grundlage-1916",
    "naeherung-1916",
    "hamilton-1916",
    "kosmologie-1917",
    "gravitationswellen-1918",
    "prinzipielles-1918",
    "desitter-1918",
    "energiesatz-1918",
}

WORK_SLUGS: Dict[str, str] = {
    "lichtquanten-1905": "Lichtquanten1905",
    "brownsche-1905": "Brownsche1905",
    "elektrodynamik-1905": "Elektrodynamik1905",
    "traegheit-1905": "Traegheit1905",
    "schwerkraft-1911": "Schwerkraft1911",
    "nov4-1915": "Nov4_1915",
    "nov11-1915": "Nov11_1915",
    "nov18-1915": "Nov18_1915",
    "nov25-1915": "Nov25_1915",
    "schwarzschild-1916": "Schwarzschild1916",
    "reissner-nordstrom-1916": "ReissnerNordstrom1916",
    "grundlage-1916": "Grundlage1916",
    "naeherung-1916": "Naeherung1916",
    "hamilton-1916": "Hamilton1916",
    "kosmologie-1917": "Kosmologie1917",
    "gravitationswellen-1918": "Gravitationswellen1918",
    "prinzipielles-1918": "Prinzipielles1918",
    "desitter-1918": "DeSitter1918",
    "energiesatz-1918": "Energiesatz1918",
    "friedmann-1922": "Friedmann1922",
    "lemaitre-1927": "Lemaitre1927",
    "epr-1935": "EPR1935",
    "einstein-rosen-1935": "EinsteinRosen1935",
    "flrw-1935": "FLRW1935",
    "tov-1939": "TOV1939",
    "oppenheimer-snyder-1939": "OppenheimerSnyder1939",
    "adm-1959": "ADM1959",
    "weyl-penrose-1963": "WeylPenrose1963",
    "kerr-1963": "Kerr1963",
    "penrose-1965": "Penrose1965",
    "kerr-newman-1965": "KerrNewman1965",
    "hawking-1974": "Hawking1974",
    "hawking-1975": "Hawking1975",
}


def _yaml_quote(text: str) -> str:
    escaped = text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return f'"{escaped}"'


def collect_work_entries() -> List[Dict]:
    stmts = lean_audit.statements()
    thms = lean_audit.proofs(stmts)
    if lean_audit.failures:
        raise RuntimeError(f"lean_audit failures: {lean_audit.failures}")

    stmt_dir_by_file: Dict[str, str] = {}
    for d, f in lean_audit.lean_files(r"(?:Statements|Proofs)\d*[a-z]?\.lean$"):
        stmt_dir_by_file[f] = os.path.basename(d)

    by_ns: Dict[str, List[Tuple[str, str, str, str]]] = {}
    for _, ns, prop, _, sfile in stmts:
        tname, pfile = thms[(ns, prop)]
        dname = stmt_dir_by_file[pfile]
        by_ns.setdefault(ns, []).append((prop, tname, f"EinsteinFormal/{dname}/{sfile}", f"EinsteinFormal/{dname}/{pfile}"))

    tr_file, tr_names = lean_audit.TRAEGHEIT
    tr_text = lean_audit.read(os.path.join(ROOT, tr_file))
    tr_ns = lean_audit.namespace(tr_text)

    works: List[Dict] = []
    for meta in corpus_parser.PAPERS_META:
        wid = meta["id"]
        ns = meta["namespace"]
        slug = WORK_SLUGS[wid]
        if wid == "traegheit-1905":
            assert tr_ns == ns, f"Traegheit namespace mismatch: {tr_ns} vs {ns}"
            thm_names = [f"{ns}.{t}" for t in tr_names]
            results = [(f"{ns}.{t}", tr_file) for t in tr_names]
            stmt_modules: List[str] = []
        else:
            rows = by_ns.get(ns, [])
            if not rows:
                raise RuntimeError(f"No statements found for {wid} ({ns})")
            thm_names = [f"{ns}.{tname}" for _, tname, _, _ in rows]
            results = [(f"{ns}.{tname}", ppath) for _, tname, _, ppath in rows]
            seen_mods: List[str] = []
            for _, _, spath, _ in rows:
                mod = spath[:-5].replace("/", ".")
                if mod not in seen_mods:
                    seen_mods.append(mod)
            stmt_modules = seen_mods

        works.append(
            {
                "meta": meta,
                "slug": slug,
                "config_rel": f"ComparatorChallenges/{slug}.json",
                "config": {
                    "challenge_module": f"ComparatorChallenges.{slug}",
                    "solution_module": "EinsteinFormal",
                    "theorem_names": thm_names,
                    "definition_names": [],
                    "permitted_axioms": PERMITTED_AXIOMS,
                    "enable_nanoda": False,
                },
                "results": results,
                "stmt_modules": stmt_modules,
                "raw_rows": by_ns.get(ns, []),
            }
        )
    return works


def render_comparator_readme() -> str:
    return """# [Comparator](https://github.com/leanprover/comparator) challenges & multi-kernel audit

Each `<Work>.json` file in this directory configures [`leanprover/comparator`](https://github.com/leanprover/comparator)
for one of the 33 formalized works in `EinsteinFormal`, checking all theorem types in `theorem_names`
with zero definition holes (`definition_names = []`, so every `Prop` statement and helper definition referenced
by the challenge must match `solution_module = "EinsteinFormal"` definitionally) under
`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.

Note: Upstream `leanprover/comparator` is deprecated on Lean `v4.37.1` in favor of `lake comparator`, and
`lakefile.toml` omits `ComparatorChallenges` by default so the tracked library has zero `sorry` tokens.
Challenge stub `.lean` files are generated on demand rather than committed. The configurations are not run by the
repository's continuous integration:

```sh
# 1. Materialize temporary challenge stub modules (adds zero changes to EinsteinFormal/)
python3 scripts/export_comparator.py --materialize-stubs

# 2. Check that the 33 stub files elaborate (this checks the stubs only; the comparison with
#    EinsteinFormal is what `comparator` does, after temporarily adding
#    `[[lean_lib]] name = "ComparatorChallenges"` to lakefile.toml)
for f in ComparatorChallenges/*.lean; do lake env lean "$f"; done

# 3. Clean up stub .lean files when finished
python3 scripts/export_comparator.py --clean-stubs
```

For the multi-kernel check without `comparator`/`landrun`, run:

```sh
python3 scripts/verify_kernels.py --leanlink-root DIR --wolfram-local FILE
```

(Gates 3–5 need `nanoda-check`, `con-leche` and a Wolfram Engine with the `LeanLink` paclet and a runner script, which
are not distributed with this repository; `--skip-external` runs Gates 1–2, which need only Lean.)

which checks the 775 corpus theorems and the 16 of the modern supplement `FLRWSingularity` across `Lean 4.37.1` (`CoreM` statement-type pairing and `scripts/Axioms.lean`),
Rust `nanoda-check` (`nanoda_bin 0.4.31`), and Rocq-extracted OCaml `con-leche --verified` (plus schema-valid
ill-typed NDJSON kernel mutants), and replays 8 theorems across 6 modules through Lean's own kernel in Wolfram
`LeanLink` (`KernelCheck`, not an independent kernel) with positive and bad-proof string-import controls, together
with the external statement bridge
(`bridges/InteropAndCHSHBridge.lean`).
"""


def render_formalization_yaml(works: List[Dict]) -> str:
    total_results = sum(len(w["results"]) for w in works)
    total_props = sum(len(w["raw_rows"]) for w in works)
    lines = [
        "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json",
        "# Generated by `python3 scripts/export_comparator.py`; do not edit by hand.",
        'version: "v0.4"',
        "",
        "project:",
        '  name: "Einstein in Lean 4 (EinsteinFormal & EinsteinBench)"',
        "  description: "
        + _yaml_quote(
            f"Proof-isolated Lean 4.37.1 / Mathlib formalization of nearly all displayed equations of 15 papers by Albert Einstein (1905-1918) "
            f"and selected results from 18 further foundational works in relativity, cosmology, black-hole mechanics, "
            f"and quantum correlations (1905-1975): {total_props} Prop statements + 9 E = mc^2 theorems ({total_results} "
            f"proving targets), zero sorry, zero custom axioms, paired with a 147-item source-print discrepancy "
            f"audit and EinsteinBench."
        ),
        '  authors: ["Scott D. Hughes"]',
        '  responsible_maintainers: ["Scott D. Hughes"]',
        '  license: "Apache-2.0"',
        "",
        "sources:",
    ]

    for w in works:
        meta = w["meta"]
        wid = meta["id"]
        authors = WORK_AUTHORS[wid]
        authors_yaml = "[" + ", ".join(_yaml_quote(a) for a in authors) + "]"
        is_first_print = wid in FIRST_PRINT_EINSTEIN_IDS
        rel_kind = "formalizes" if is_first_print else "adapts"
        note_extra = ""
        if not is_first_print:
            note_extra = " Selected results in modern notation (see README.md for scope)."
        if wid == "kerr-newman-1965":
            note_extra = " Formalized in Boyer-Lindquist (1967) coordinates from standard secondary reference formulas; not compared directly against the 1965 J. Math. Phys. print."
        lines.extend(
            [
                f"  - title: {_yaml_quote(meta['title'])}",
                f"    authors: {authors_yaml}",
                f"    id: {_yaml_quote(meta['citation'])}",
                '    type: "article"',
                f'    relationship: "{rel_kind}"',
                '    author_endorsement: "n/a"',
                f"    note: {_yaml_quote('Namespace ' + meta['namespace'] + ' (' + str(len(w['results'])) + ' theorems).' + note_extra)}",
                "",
            ]
        )

    lines.extend(
        [
            "related_formalizations:",
            "  - id: https://github.com/leanprover-community/mathlib4",
            '    relationship: "builds-on"',
            '    note: "Pinned at Mathlib v4.37.1 (Lean 4.37.1)."',
            "",
            "  - id: https://github.com/leanprover/lean4",
            '    relationship: "builds-on"',
            "",
            "  - id: https://github.com/HEPLean/PhysLean",
            '    relationship: "independent"',
            '    note: "EinsteinFormal.Core.Interop provides verified (+,-,-,-) time-first and (-,+,+,+) MTW metric and curvature converters without an external dependency."',
            "",
            "classification:",
            '  arxiv: ["gr-qc", "math-ph", "quant-ph", "physics.hist-ph", "cs.LO"]',
            '  msc2020: ["83C05", "83C57", "83F05", "81P40", "03B35"]',
            "",
            "automation:",
            "  methods:",
            '    - method: "agent"',
            '      models: ["claude-opus-4-6", "claude-opus-4-7", "claude-opus-5-5-high", "gemini"]',
            '      framework: "Claude Code & Antigravity"',
            '      tool_setup: "Lean 4.37.1, Mathlib v4.37.1, Wolfram Engine 15.0 / python-flint CAS cross-checks, scripts/lean_audit.py, and scripts/verify_kernels.py (Lean 4, nanoda_bin 0.4.31, con-leche --verified, Wolfram LeanLink)."',
            "  notes: "
            + _yaml_quote(
                "Strict statement/proof file isolation (`Defs*.lean` -> `Statements*.lean` -> `Proofs*.lean`) "
                "enforced across all 32 multi-file works, with automated anti-leakage checks in `export_benchmark.py` "
                "and multi-kernel verification in `verify_kernels.py`."
            ),
            "",
            "status:",
            "  scope: "
            + _yaml_quote(
                f"All {total_results} statements of the corpus are proved ({total_props} Prop statements + 9 theorems in "
                f"Traegheit1905.lean, 33 works). They are not the whole of the works: for the 15 papers of Einstein nearly "
                f"all displayed equations and some claims made in words, for the 18 further works selected results. "
                f"README.md says for each work what is stated and what is not."
            ),
            "  sorry_count: 0",
            "  sorry_in_definitions: 0",
            '  axioms: ["propext", "Classical.choice", "Quot.sound"]',
            "  main_results:",
        ]
    )

    for w in works:
        cfg_rel = w["config_rel"]
        for decl, fpath in w["results"]:
            lines.extend(
                [
                    f"    - declaration: {_yaml_quote(decl)}",
                    f"      file: {_yaml_quote(fpath)}",
                    "      sorry_count: 0",
                    '      axioms: ["propext", "Classical.choice", "Quot.sound"]',
                    f"      comparator_config: {_yaml_quote(cfg_rel)}",
                ]
            )

    lines.extend(
        [
            "",
            "fidelity:",
            "  divergences: "
            + _yaml_quote(
                "602 statements from equation-by-equation comparison of the 15 Einstein papers against the first prints "
                "(plus 28 statements added later, wholly or in part beyond the print, and 22 on further claims of the prints) and 110 statements across 17 further works (one more, added later, is unprinted) "
                "were compared against the historical journal prints; 147 itemized differences (102 errata and 45 deviations) are catalogued in "
                "docs/ERRATA-AND-DEVIATIONS.md. KerrNewman1965 (3 statements) was formalized from standard Boyer-Lindquist "
                "secondary formulas and has not been compared against the 1965 J. Math. Phys. print."
            ),
            "",
            "review:",
            '  status: "self-assessed"',
            "  notes: "
            + _yaml_quote(
                "Audited via scripts/lean_audit.py --lean (1-to-1 Prop/theorem pairing and Axioms.lean), "
                "bridges/InteropAndCHSHBridge.lean (zero-Proofs external statement bridges into Mathlib and pure-R "
                "formulas), and scripts/verify_kernels.py (100% module reachability from EinsteinFormal.lean; the 775 "
                "theorems and the 16 of the modern supplement FLRWSingularity checked in Lean 4.37.1 CoreM, Rust nanoda_bin 0.4.31, and Rocq-extracted OCaml "
                "con-leche --verified with schema-valid ill-typed NDJSON mutants; plus 8 theorems across 6 modules "
                "replayed through Lean's kernel in Wolfram LeanLink KernelCheck with positive and bad-proof string-import controls)."
            ),
            "",
        ]
    )
    return "\n".join(lines)


def materialize_stubs(works: List[Dict]) -> int:
    os.makedirs(COMPARATOR_DIR, exist_ok=True)
    count = 0
    for w in works:
        slug = w["slug"]
        ns = w["meta"]["namespace"]
        stub_path = os.path.join(COMPARATOR_DIR, f"{slug}.lean")
        if w["meta"]["id"] == "traegheit-1905":
            # Extract lstar/lorentzFactor prelude and every theorem/lemma signature from Traegheit1905.lean
            tr_text = lean_audit.read(os.path.join(ROOT, "EinsteinFormal/Traegheit1905.lean"))
            m_first = re.search(r"^(?:theorem|lemma)\s+energy_ratio_section8\b", tr_text, re.M)
            if not m_first:
                raise RuntimeError("Could not locate energy_ratio_section8 in Traegheit1905.lean")
            # Keep imports, namespace, opens, lorentzFactor, and lstar cleanly from top of Traegheit1905.lean;
            # also include helper lemmas (`radicand_pos`, `lstar_opposite`, `remainder_identity`)? No, theorem types
            # only reference `lorentzFactor` and `lstar`, not proof helper lemmas.
            m_rad = re.search(r"^lemma\s+radicand_pos\b", tr_text, re.M)
            if not m_rad:
                raise RuntimeError("Could not locate radicand_pos in Traegheit1905.lean")
            prefix = tr_text[: m_rad.start()].rstrip()
            stub_lines = [
                "-- Temporary Comparator challenge stub generated by `scripts/export_comparator.py --materialize-stubs`.",
                prefix,
                "",
            ]
            # Parse every top-level `theorem`/`lemma` declaration up to its first top-level `:=`.
            decl_pat = re.compile(r"^(theorem|lemma)\s+(\w+)\b", re.M)
            matches = list(decl_pat.finditer(tr_text))
            emitted: List[str] = []
            want_set = set(lean_audit.TRAEGHEIT[1])
            for idx_m, dm in enumerate(matches):
                kind, name = dm.group(1), dm.group(2)
                if name not in want_set:
                    continue
                block_end = matches[idx_m + 1].start() if idx_m + 1 < len(matches) else len(tr_text)
                block = tr_text[dm.start() : block_end]
                # Match signature up to the `:=` terminating the binder/type header.
                sig_m = re.match(r"^((?:theorem|lemma)\s+" + re.escape(name) + r"\b.*?:=)\s*", block, re.S)
                if not sig_m:
                    raise RuntimeError(f"Could not extract signature for Traegheit1905.{name}")
                header = sig_m.group(1)
                if kind == "lemma":
                    header = re.sub(r"^lemma\b", "theorem", header)
                stub_lines.append(f"{header} sorry\n")
                emitted.append(name)
            if set(emitted) != want_set or len(emitted) != len(lean_audit.TRAEGHEIT[1]):
                raise RuntimeError(f"Traegheit1905 stub mismatch: emitted={emitted}, expected={lean_audit.TRAEGHEIT[1]}")
            stub_lines.append(f"end {ns}\n")
        else:
            stub_lines = [
                "-- Temporary Comparator challenge stub generated by `scripts/export_comparator.py --materialize-stubs`.",
            ]
            for mod in w["stmt_modules"]:
                stub_lines.append(f"import {mod}")
            stub_lines.extend(["", f"namespace {ns}", ""])
            for prop, tname, _, _ in w["raw_rows"]:
                stub_lines.append(f"theorem {tname} : {prop} := sorry")
            stub_lines.extend(["", f"end {ns}", ""])
        with open(stub_path, "w", encoding="utf-8") as fh:
            fh.write("\n".join(stub_lines))
        count += 1
    return count


def clean_stubs() -> int:
    if not os.path.isdir(COMPARATOR_DIR):
        return 0
    removed = 0
    for fn in os.listdir(COMPARATOR_DIR):
        if fn.endswith(".lean"):
            os.remove(os.path.join(COMPARATOR_DIR, fn))
            removed += 1
    return removed


def write_or_check(check_only: bool) -> int:
    works = collect_work_entries()
    expected_files: Dict[str, str] = {}
    for w in works:
        rel = w["config_rel"]
        expected_files[os.path.join(ROOT, rel)] = json.dumps(w["config"], indent=2) + "\n"
    expected_files[os.path.join(COMPARATOR_DIR, "README.md")] = render_comparator_readme()
    expected_files[FORMALIZATION_YAML] = render_formalization_yaml(works)

    if check_only:
        errors: List[str] = []
        actual_dir_entries = set(os.listdir(COMPARATOR_DIR)) if os.path.isdir(COMPARATOR_DIR) else set()
        for path, content in expected_files.items():
            bname = os.path.basename(path)
            if path.startswith(COMPARATOR_DIR) and bname not in actual_dir_entries:
                errors.append(f"Missing generated file (case-sensitive): {os.path.relpath(path, ROOT)}")
                continue
            if not os.path.exists(path):
                errors.append(f"Missing generated file: {os.path.relpath(path, ROOT)}")
            else:
                with open(path, encoding="utf-8") as fh:
                    actual = fh.read()
                if actual != content:
                    errors.append(f"Out-of-date generated file: {os.path.relpath(path, ROOT)}")
        if os.path.isdir(COMPARATOR_DIR):
            expected_json = {os.path.basename(p) for p in expected_files if p.startswith(COMPARATOR_DIR)}
            for fn in actual_dir_entries:
                if fn.endswith(".lean"):
                    errors.append(f"Materialized sorry-stub left in ComparatorChallenges/: {fn}")
                elif fn not in expected_json:
                    errors.append(f"Unexpected file in ComparatorChallenges/: {fn}")
        if errors:
            for e in errors:
                print("FAIL:", e, file=sys.stderr)
            return 1
        print(
            f"Comparator & formalization.yaml check PASS: {len(works)} work configs, "
            f"{sum(len(w['results']) for w in works)} main_results synchronized."
        )
        return 0

    os.makedirs(COMPARATOR_DIR, exist_ok=True)
    # Remove any stale or differently cased files not in expected_basenames BEFORE writing (APFS case-insensitivity)
    expected_basenames = {os.path.basename(p) for p in expected_files if p.startswith(COMPARATOR_DIR)}
    for fn in list(os.listdir(COMPARATOR_DIR)):
        if fn not in expected_basenames:
            os.remove(os.path.join(COMPARATOR_DIR, fn))

    for path, content in expected_files.items():
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(content)

    print(
        f"Wrote {len(works)} Comparator configs in ComparatorChallenges/, ComparatorChallenges/README.md, "
        f"and formalization.yaml ({sum(len(w['results']) for w in works)} main_results)."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="Verify ComparatorChallenges/ and formalization.yaml are up to date")
    ap.add_argument("--materialize-stubs", action="store_true", help="Generate temporary sorry-stub .lean challenge files")
    ap.add_argument("--clean-stubs", action="store_true", help="Remove temporary sorry-stub .lean challenge files")
    args = ap.parse_args()

    if args.clean_stubs:
        n = clean_stubs()
        print(f"Removed {n} temporary .lean stub(s) from ComparatorChallenges/.")
        return 0
    if args.materialize_stubs:
        works = collect_work_entries()
        n = materialize_stubs(works)
        print(f"Materialized {n} temporary .lean stub(s) in ComparatorChallenges/.")
        return 0
    return write_or_check(check_only=args.check)


if __name__ == "__main__":
    sys.exit(main())
