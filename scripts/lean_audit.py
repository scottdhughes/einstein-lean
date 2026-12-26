"""Audit of the Lean formalization in one command (Python 3 standard library only).

    python3 scripts/lean_audit.py                # statement <-> theorem map; STATEMENTS.md up to date (seconds)
    python3 scripts/lean_audit.py --lean         # + lake build, each theorem checked against its statement, and the
                                                 #   axioms of every declaration (scripts/Axioms.lean)
    python3 scripts/lean_audit.py --write-index  # regenerate STATEMENTS.md from the Statements*.lean files

The statements are the `def X : Prop` of `EinsteinFormal/<paper>/Statements*.lean`, each proved by exactly one
`theorem x : X` in a `Proofs*.lean` file of the same directory. The E = mc² paper is one file,
`EinsteinFormal/Traegheit1905.lean`, without a Statements file; its theorems are listed by name below.
"""
import argparse, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# One directory per paper (or group of papers); file names are unique across them.
DIRS = [os.path.join(ROOT, "EinsteinFormal", d) for d in ("Nov1915", "Elektrodynamik1905", "Lichtquanten1905",
                                                              "Brownsche1905", "Grundlage1916",
                                                              "Schwarzschild1916", "ReissnerNordstrom1916",
                                                              "Gravitationswellen1918",
                                                              "Naeherung1916", "Kosmologie1917", "Energiesatz1918",
                                                              "Hamilton1916", "DeSitter1918", "Prinzipielles1918",
                                                              "Schwerkraft1911", "Friedmann1922", "Lemaitre1927",
                                                              "EPR1935", "FLRW1935", "TOV1939", "OppenheimerSnyder1939",
                                                              "Kerr1963", "Penrose1965", "KerrNewman1965",
                                                              "Hawking1974", "Hawking1975",
                                                              "EinsteinRosen1935", "ADM1959", "WeylPenrose1963")]
PAPERS = {
    "Einstein1905.Lichtquanten":
        "Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt (Annalen der Physik 17, 1905)",
    "Einstein1905.Brownsche":
        "Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen (Annalen der Physik 17, 1905)",
    "Einstein1905.Elektrodynamik": "Zur Elektrodynamik bewegter Körper (Annalen der Physik 17, 1905)",
    "Einstein1911.Schwerkraft":
        "Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes (Annalen der Physik 35, 1911)",
    "Einstein1915.Nov4": "Zur allgemeinen Relativitätstheorie (4 November 1915)",
    "Einstein1915.Nov11": "Zur allgemeinen Relativitätstheorie, Nachtrag (11 November 1915)",
    "Einstein1915.Nov18": "Erklärung der Perihelbewegung des Merkur (18 November 1915)",
    "Einstein1915.Nov25": "Die Feldgleichungen der Gravitation (25 November 1915)",
    "Einstein1916.Schwarzschild":
        "Über das Gravitationsfeld eines Massenpunktes & einer Kugel aus inkompressibler Flüssigkeit (Schwarzschild, Sitzungsberichte 1916), with Eddington–Finkelstein and Kruskal–Szekeres coordinates",
    "Einstein1916.ReissnerNordstrom":
        "Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie (Reissner, Ann. Phys. 50, 1916), with a vacuum reduction toward Birkhoff's theorem",
    "Einstein1916.Grundlage": "Die Grundlage der allgemeinen Relativitätstheorie (Annalen der Physik 49, 1916)",
    "Einstein1916.Naeherung": "Näherungsweise Integration der Feldgleichungen der Gravitation (Sitzungsberichte 1916)",
    "Einstein1916.Hamilton": "Hamiltonsches Prinzip und allgemeine Relativitätstheorie (Sitzungsberichte 1916)",
    "Einstein1917.Kosmologie":
        "Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie (Sitzungsberichte 1917)",
    "Einstein1918.Gravitationswellen": "Über Gravitationswellen (Sitzungsberichte 1918)",
    "Einstein1918.Prinzipielles": "Prinzipielles zur allgemeinen Relativitätstheorie (Annalen der Physik 55, 1918)",
    "Einstein1918.DeSitter":
        "Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen (Sitzungsberichte 1918)",
    "Einstein1918.Energiesatz": "Der Energiesatz in der allgemeinen Relativitätstheorie (Sitzungsberichte 1918)",
    "Einstein1922.Friedmann":
        "Über die Krümmung des Raumes & Bemerkung / Notiz (Z. Phys. 10, 11, 16, 1922–1923)",
    "Einstein1927.Lemaitre":
        "Un Univers homogène de masse constante et de rayon croissant (Ann. Soc. Sci. Bruxelles 47A, 1927)",
    "Einstein1935.EPR":
        "Can Quantum-Mechanical Description of Physical Reality Be Considered Complete? (Phys. Rev. 47, 1935), with Bohm 1951, Bell 1964, CHSH 1969, Tsirelson 1980",
    "Einstein1935.FLRW":
        "Kinematics and World-Structure (Robertson 1935–1936; Walker 1937), with luminosity and angular-diameter distances",
    "Einstein1935.EinsteinRosen":
        "The Particle Problem in the General Theory of Relativity (Einstein & Rosen, Phys. Rev. 48, 1935), with a light-cone lemma in Kruskal coordinates",
    "Einstein1939.TOV":
        "Static Solutions of Einstein's Field Equations for Spheres of Fluid & On Massive Neutron Cores (Phys. Rev. 55, 1939), with Buchdahl's 1959 bound under supplied hypotheses",
    "Einstein1939.OppenheimerSnyder":
        "On Continued Gravitational Contraction (Oppenheimer & Snyder, Phys. Rev. 56, 1939)",
    "Einstein1959.ADM":
        "Dynamical Structure and Definition of Energy in General Relativity (Arnowitt, Deser & Misner 1959): lapse and shift algebra only",
    "Einstein1963.WeylPenrose":
        "Asymptotic Properties of Fields and Space-Times (Penrose 1963), with Weyl's 1918 conformal curvature",
    "Einstein1963.Kerr":
        "Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics (Kerr, Phys. Rev. Lett. 11, 1963), in Boyer–Lindquist 1967 coordinates",
    "Einstein1965.Penrose":
        "Gravitational Collapse and Space-Time Singularities (Penrose, Phys. Rev. Lett. 14, 1965): a focusing comparison and trapped round spheres",
    "Einstein1965.KerrNewman":
        "Metric of a Rotating, Charged Mass (Newman, Couch, Chinnapared, Exton, Prakash & Torrence, J. Math. Phys. 6, 1965)",
    "Einstein1974.Hawking":
        "Identities among the Kerr–Newman horizon formulas (Christodoulou–Ruffini 1971; Hawking 1971/1974; Smarr 1973; Bardeen–Carter–Hawking 1973)",
    "Einstein1975.HawkingRadiation":
        "Particle Creation by Black Holes (Hawking, Commun. Math. Phys. 43, 1975): occupation numbers from supplied Bogoliubov relations",
}
# Modern statements that belong to no historical paper: {namespace: (directory, title)}. They are checked like the
# others and indexed in STATEMENTS.md, but are not counted among the 731 statements and are not benchmark targets.
SUPPLEMENT = {
    "EinsteinFormal.FLRWSingularity":
        ("FLRWSingularity", "Initial singularity of Robertson–Walker universes (modern supplement)"),
}
TRAEGHEIT = ("EinsteinFormal/Traegheit1905.lean", ["energy_ratio_section8", "two_complexes", "balance_difference",
             "kinetic_difference", "second_order", "second_order_isBigO", "coeff_eq_zero_of_isBigO", "mass_decrease",
             "traegheit"])
INDEX = os.path.join(ROOT, "STATEMENTS.md")

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL:", msg)


def leg_of(fname):
    m = re.search(r"(\d*)[a-z]?\.lean$", fname)
    return int(m.group(1) or 1)


def lean_files(pattern, dirs=None):
    """[(directory, file)] over DIRS (or the given ones) for the Lean files matching the pattern, in leg order."""
    out = [(d, f) for d in (DIRS if dirs is None else dirs) for f in os.listdir(d) if re.match(pattern, f)]
    return sorted(out, key=lambda df: (leg_of(df[1]), df[1]))


def namespace(text):
    m = re.search(r"^namespace (\S+)", text, re.M)
    return m.group(1) if m else ""


def read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def supplement_dirs():
    return [os.path.join(ROOT, "EinsteinFormal", d) for d, _ in SUPPLEMENT.values()]


def statements(dirs=None):
    """[(leg, namespace, Prop, docstring, file)] from Statements*.lean, in file order."""
    out = []
    for d, f in lean_files(r"Statements\d*[a-z]?\.lean$", dirs):
        text = read(os.path.join(d, f))
        ns = namespace(text)
        for m in re.finditer(r"(?:/--((?:(?!-/).)*)-/\s*)?^def (\w+) : Prop", text, re.S | re.M):
            out.append((leg_of(f), ns, m.group(2), " ".join((m.group(1) or "").split()), f))
    return out


def proofs(stmts, dirs=None):
    """{(namespace, Prop): (theorem, file)}; checks one theorem per statement."""
    found = {}
    for d, f in lean_files(r"Proofs\d*[a-z]?\.lean$", dirs):
        text = read(os.path.join(d, f))
        ns = namespace(text)
        for m in re.finditer(r"^theorem (\w+) : (\w+) :=", text, re.M):
            found.setdefault((ns, m.group(2)), []).append((m.group(1), f))
    result = {}
    for leg, ns, prop, _, f in stmts:
        hits = found.get((ns, prop), [])
        if len(hits) != 1:
            fail(f"{ns}.{prop} ({f}): {len(hits)} proving theorems")
        else:
            result[(ns, prop)] = hits[0]
    if dirs is not None:
        print(f"supplement: {len(stmts)}, each proved by exactly one theorem: {len(result) == len(stmts)}")
        return result
    text = read(os.path.join(ROOT, TRAEGHEIT[0]))
    for name in TRAEGHEIT[1]:
        if not re.search(rf"^(?:theorem|lemma) {re.escape(name)}(?![\w'])", text, re.M):
            fail(f"theorem {name} not found in {TRAEGHEIT[0]}")
    print(f"statements: {len(stmts)}, each proved by exactly one theorem: {len(result) == len(stmts)}")
    return result


def escape_underscores(text):
    """Outside code spans, escape each `_` that does not follow a letter or digit. GitHub reads such an
    underscore as the start of emphasis (as in "A′_{στ} B′^{στ} = A_{μν} B^{μν}") and drops it."""
    parts = text.split("`")
    for i in range(0, len(parts), 2):
        parts[i] = re.sub(r"(?<![^\W_])_", r"\\_", parts[i])
    return "`".join(parts)


def summary(doc, n=170):
    doc = doc.replace("|", "\\|").replace("<", "&lt;")
    if len(doc) <= n:
        return escape_underscores(doc)
    cut = doc[:n].rsplit(" ", 1)[0]
    if cut.count("`") % 2:  # do not leave a code span open
        cut = cut[: cut.rindex("`")].rstrip()
    return escape_underscores(cut + " …")


def index_text(stmts, thm):
    lines = ["# Statements: index", "",
             "Generated by `python3 scripts/lean_audit.py --write-index` from `EinsteinFormal/*/Statements*.lean`;",
             "do not edit by hand. Each statement is a `Prop` in a `Statements*.lean` file; the theorem column names",
             "its proof. A leg is one `Defs`/`Statements`/`Proofs` group of files with the same number. The last",
             "column is only the start of the docstring: where it opens with a quotation of the print, the docstring",
             "may go on to correct that passage (see [`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md)).",
             ""]
    for ns, paper in list(PAPERS.items()) + [(ns, title) for ns, (_, title) in SUPPLEMENT.items()]:
        rows = [s for s in stmts if s[1] == ns]
        if not rows:
            continue
        lines += [f"## {paper}", "", f"Namespace `{ns}`, {len(rows)} statements.", "",
                  "| Leg | Statement | Theorem | File | Docstring (start) |", "|---|---|---|---|---|"]
        for leg, _, prop, doc, f in rows:
            t, pf = thm.get((ns, prop), ("?", "?"))
            lines.append(f"| {leg} | `{prop}` | `{t}` ({pf}) | {f} | {summary(doc)} |")
        lines.append("")
    lines += [f"The E = mc² file `{TRAEGHEIT[0]}` (no Statements file): "
              + ", ".join(f"`{n}`" for n in TRAEGHEIT[1]) + ".", ""]
    return "\n".join(lines)


def lake():
    return shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")


def run(args):
    return subprocess.run(args, cwd=ROOT, capture_output=True, text=True, stdin=subprocess.DEVNULL)


def check_lean(stmts, thm):
    r = run([lake(), "build"])
    if r.returncode != 0 or "Build completed successfully" not in r.stdout:
        fail("lake build: " + (r.stdout + r.stderr)[-2000:])
        return
    print("lake build: " + r.stdout.strip().splitlines()[-1])
    src = ["import EinsteinFormal", ""]
    src += [f"example : {ns}.{p} := {ns}.{thm[(ns, p)][0]}" for _, ns, p, _, _ in stmts if (ns, p) in thm]
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "StatementCheck.lean")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write("\n".join(src) + "\n")
        r = run([lake(), "env", "lean", path])
    out = r.stdout + r.stderr
    if r.returncode != 0 or "error" in out:
        fail("statement check: " + out[-2000:])
    else:
        print(f"statement check: {len(src) - 2} theorems typecheck against their statements")
    r = run([lake(), "env", "lean", os.path.join("scripts", "Axioms.lean")])
    out = (r.stdout + r.stderr).strip()
    last = out.splitlines()[-1] if out else ""
    m = re.match(r"axioms: (\d+) constants checked, (\d+) dependencies outside", last)
    if r.returncode != 0 or not m or m.group(2) != "0":
        fail("axiom audit: " + out[-2000:])
    else:
        print(last)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write-index", action="store_true")
    a = ap.parse_args()
    stmts = statements()
    thm = proofs(stmts)
    sup = statements(supplement_dirs())
    stmts, thm = stmts + sup, {**thm, **proofs(sup, supplement_dirs())}
    idx = index_text(stmts, thm)
    if a.write_index:
        with open(INDEX, "w", encoding="utf-8") as fh:
            fh.write(idx)
        print("wrote STATEMENTS.md")
    elif not os.path.exists(INDEX) or read(INDEX) != idx:
        fail("STATEMENTS.md is out of date: run with --write-index")
    if a.lean:
        check_lean(stmts, thm)
    print("ALL CHECKS PASS" if not failures else f"{len(failures)} FAILURES")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
