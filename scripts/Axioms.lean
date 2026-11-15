import EinsteinFormal
open Lean

/-! Axiom audit of every constant declared in a module under `EinsteinFormal` (theorems, definitions, structures and
the auxiliary constants Lean generates for them): `Lean.collectAxioms`, the function behind `#print axioms`, on each.
Prints every constant that depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, then one
summary line. Run from the repository root after `lake build`: `lake env lean scripts/Axioms.lean`. -/

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array String := #[]
  for (c, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless (`EinsteinFormal).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    n := n + 1
    for a in ← collectAxioms c do
      unless allowed.contains a do
        bad := bad.push s!"{c} depends on {a}"
  for b in bad do
    IO.println b
  IO.println s!"axioms: {n} constants checked, {bad.size} dependencies outside propext, Classical.choice, Quot.sound"
