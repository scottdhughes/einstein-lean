import EinsteinFormal.Hawking1974.Defs71b

/-!
# Statements for Kerr–Newman spin-charge area bound and Penrose functional monotonicity, leg 71b

Strictly proof-isolated statement file (imports only `Defs71b`). Each statement is a `Prop`, proved in `Proofs71b`:

* `EqKerrNewmanAreaSpinChargeIdentity`: Kerr–Newman spin-charge horizon area factorization and lower bound
  for `M > 0`, `a² + Q² ≤ M²`, `J = M a`, `A = bhArea M a Q`, `κ = bhSurfaceGravity M a Q`:
  (1) identities `A² − (knExtremalArea J Q)² = 16 π M √(M² − a² − Q²) A` and
      `A² − 16 π² (Q⁴ + 4 J²) = 4 M κ A²`;
  (2) two-sided horizon area bounds `knExtremalArea J Q ≤ A ≤ 16 π M²`;
  (3) lower-bound equality condition `A = knExtremalArea J Q ↔ a² + Q² = M²` and strict sub-extremal branch
      equivalence `knExtremalArea J Q < A ↔ a² + Q² < M²`.
* `EqKerrNewmanPenroseMonotonicityAndEMTailShift`: algebraic properties of the Kerr–Newman Penrose functional
  `knPenroseRHS A J Q` and its dependence on `A` and on an additive shift `J ↦ J + δJ` (where `δJ : ℝ` is a free real
  parameter; no ADM angular momentum, ADM charge, Maxwell field, or Einstein–Maxwell initial data is formalized):
  (1) for all `A > 0`, `0 ≤ knPenroseRHS A J Q`, `crMass A J Q ^ 2 = knPenroseRHS A J Q`,
      `HasDerivAt (fun α => knPenroseRHS α J Q) ((A² − 16 π² (Q⁴ + 4 J²)) / (16 π A²)) A`, and global minimum
      `knPenroseMinMassSq J Q ≤ knPenroseRHS A J Q`;
  (2) whenever `Q⁴ + 4 J² > 0`, `knExtremalArea J Q > 0`, the minimum is attained at `A = knExtremalArea J Q`, and
      it is the unique minimizer on `A > 0`;
  (3) monotonicity on `A ≥ knExtremalArea J Q` (when `0 < A₁` and `knExtremalArea J Q ≤ A₁ ≤ A₂`:
      `crMass A₁ J Q ≤ crMass A₂ J Q`, strict for `A₁ < A₂`, and upward-bound propagation
      `crMass A₂ J Q ≤ m → crMass A₁ J Q ≤ m`);
  (4) additive parameter-shift identity
      `knPenroseRHS A (J + δJ) Q − knPenroseRHS A J Q = 4 π δJ (2 J + δJ) / A` for `A > 0`, showing that whenever
      `0 < A`, `0 ≤ J`, and `0 < δJ`, `crMass A J Q < crMass A (J + δJ) Q` and every mass `m` with
      `crMass A J Q ≤ m < crMass A (J + δJ) Q` satisfies `knPenroseRHS A J Q ≤ m²` while strictly violating
      `knPenroseRHS A (J + δJ) Q ≤ m²` (with an explicit witness `∃ m > 0`).
-/

namespace Einstein1974.Hawking

/-- Kerr–Newman horizon area-spin-charge factorization
`A² − 16 π² (Q⁴ + 4 J²) = 16 π M √(M² − a² − Q²) A = 4 M κ A²`, lower bound `4 π √(Q⁴ + 4 J²) ≤ A` complementing
`A ≤ 16 π M²` of `EqSmarrAndChristodoulouRuffini`, and extremal equality condition
`A = 4 π √(Q⁴ + 4 J²) ↔ a² + Q² = M²`. In print: the upper bound `A ≤ 16 π M²` is repeated from
`EqSmarrAndChristodoulouRuffini`; for `Q = 0`, `m_ir² ≤ m² ≤ 2 m_ir²` is conclusion (3) of Christodoulou (1970),
p. 1596, which with `A = 16 π m_ir²` of Christodoulou–Ruffini (1971), (4), p. 3553, implies `8 π |J| ≤ A ≤ 16 π M²` with
extremal endpoint `m² = 2 m_ir²`; the extremal Kerr–Newman area `4 π (M² + a²)` follows from Bekenstein (1973), (5)
and (7), p. 2335. Unprinted: the polynomial and surface-gravity factorizations above, the charged lower bound in the
`4 π √(Q⁴ + 4 J²)` form, and the two-way branch equivalences (not compared clause by clause against the 1970–1975 prints
of `Defs71`). -/
def EqKerrNewmanAreaSpinChargeIdentity : Prop :=
  ∀ M a Q : ℝ, 0 < M → a ^ 2 + Q ^ 2 ≤ M ^ 2 →
    let A := bhArea M a Q
    let J := M * a
    let κ := bhSurfaceGravity M a Q
    let s := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
    A ^ 2 - knExtremalArea J Q ^ 2 = 16 * Real.pi * M * s * A ∧
    A ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2) = 4 * M * κ * A ^ 2 ∧
    knExtremalArea J Q ≤ A ∧
    A ≤ 16 * Real.pi * M ^ 2 ∧
    (A = knExtremalArea J Q ↔ a ^ 2 + Q ^ 2 = M ^ 2) ∧
    (knExtremalArea J Q < A ↔ a ^ 2 + Q ^ 2 < M ^ 2)

/-- Unprinted: Equivalence of `crMass A J Q ^ 2` with the expanded Kerr–Newman Penrose functional
`A / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A`, its `A`-derivative, global minimum `(Q² + √(Q⁴ + 4 J²)) / 2`, monotonicity
on `A ≥ 4 π √(Q⁴ + 4 J²)` (giving the upward-bound propagation `A₁ ≤ A₂ → crMass A₂ J Q ≤ m → crMass A₁ J Q ≤ m`), and
the additive parameter shift `knPenroseRHS A (J + δJ) Q − knPenroseRHS A J Q = 4 π δJ (2 J + δJ) / A` with
`∀ m` and `∃ m > 0` on `(crMass A J Q, crMass A (J + δJ) Q)` when `0 ≤ J` and `0 < δJ`. No ADM angular momentum,
ADM charge, Maxwell field, or Einstein–Maxwell initial data is formalized; these clauses were not compared against the
1970–1975 prints of `Defs71`. -/
def EqKerrNewmanPenroseMonotonicityAndEMTailShift : Prop :=
  (∀ A J Q : ℝ, 0 < A →
    0 ≤ knPenroseRHS A J Q ∧
    crMass A J Q ^ 2 = knPenroseRHS A J Q ∧
    HasDerivAt (fun α => knPenroseRHS α J Q)
      ((A ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2)) / (16 * Real.pi * A ^ 2)) A ∧
    knPenroseMinMassSq J Q ≤ knPenroseRHS A J Q) ∧
  (∀ J Q : ℝ, 0 < Q ^ 4 + 4 * J ^ 2 →
    0 < knExtremalArea J Q ∧
    knPenroseRHS (knExtremalArea J Q) J Q = knPenroseMinMassSq J Q ∧
    ∀ A : ℝ, 0 < A → (knPenroseRHS A J Q = knPenroseMinMassSq J Q ↔ A = knExtremalArea J Q)) ∧
  (∀ A₁ A₂ J Q : ℝ, 0 < A₁ → knExtremalArea J Q ≤ A₁ →
    (A₁ ≤ A₂ → crMass A₁ J Q ≤ crMass A₂ J Q) ∧
    (A₁ < A₂ → crMass A₁ J Q < crMass A₂ J Q) ∧
    (∀ m : ℝ, A₁ ≤ A₂ → crMass A₂ J Q ≤ m → crMass A₁ J Q ≤ m)) ∧
  (∀ A J δJ Q : ℝ, 0 < A →
    knPenroseRHS A (J + δJ) Q - knPenroseRHS A J Q =
      4 * Real.pi * δJ * (2 * J + δJ) / A ∧
    (0 ≤ J → 0 < δJ →
      crMass A J Q < crMass A (J + δJ) Q ∧
      (∀ m : ℝ, crMass A J Q ≤ m → m < crMass A (J + δJ) Q →
        knPenroseRHS A J Q ≤ m ^ 2 ∧ m ^ 2 < knPenroseRHS A (J + δJ) Q) ∧
      ∃ m : ℝ, 0 < m ∧ crMass A J Q ≤ m ∧ m < crMass A (J + δJ) Q ∧
        knPenroseRHS A J Q ≤ m ^ 2 ∧ m ^ 2 < knPenroseRHS A (J + δJ) Q))

end Einstein1974.Hawking
