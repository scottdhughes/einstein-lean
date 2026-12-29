import EinsteinFormal.Brownsche1905.Defs65
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Statements: the equilibrium of suspended particles under a force (1905), leg 65e

A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten
suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560. Each statement is a `Prop`, proved in `Proofs65e`:

* `EqForceBalance1905`: § 3 (p. 554), the two forms of `δS`, and the equilibrium condition (1) from `δF = δE − TδS = 0`.
* `EqDiffusionForce1905`: § 3 (pp. 554–555), the diffusion coefficient from `δF = 0` and (2).
* `EqDisplacedColumn1905`: unprinted. The printed `δE` and the first printed form of `δS` are the first variations of the energy and the entropy of the
  displaced substance.
* `EqColumnMinimum1905`: unprinted. For `ν ≥ 0`, `δF = 0` for every virtual displacement if and only if no continuous density `≥ 0` with the same number of
  particles has a smaller free energy.

The liquid has the cross-section 1 at right angles to the X axis and lies between the planes `x = 0` and `x = l`; `ν` is the number of particles per unit
volume, `K` the force on one particle, which depends on the place and not on the time (p. 554). `K` and `ν` are continuous on `0 ≤ x ≤ l` here; the print
says nothing of this. That `ν ≥ 0` is supposed in the last statement only.

A virtual displacement `δx` vanishes here at the two planes, which the substance does not pass. The print says "für eine beliebige virtuelle Verrückung `δx`
der suspendierten Substanz" and does not write this condition; its second form of `δS` is the first one integrated by parts, without a term from the two
planes. The last clause of `EqForceBalance1905` shows what `δF = 0` would mean without the condition. -/

namespace Einstein1905.Brownsche

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- § 3 (p. 554): a virtual displacement `δx` of the suspended substance, here continuously differentiable and zero at the planes `x = 0` and `x = l`. -/
def VirtualDisplacement (l : ℝ) (δx : ℝ → ℝ) : Prop := ContDiff ℝ 1 δx ∧ δx 0 = 0 ∧ δx l = 0

/-- § 3 (p. 554): `δE = −∫₀ˡ Kν δx dx`. -/
noncomputable def energyVariation (l : ℝ) (K ν δx : ℝ → ℝ) : ℝ := -∫ x in (0 : ℝ)..l, K x * ν x * δx x

/-- § 3 (p. 554): `δS = ∫₀ˡ R (ν/N) (∂δx/∂x) dx`, the first of the two printed forms. It does not contain `∂ν/∂x`. -/
noncomputable def entropyVariation (R N l : ℝ) (ν δx : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..l, R * (ν x / N) * deriv δx x

/-- § 3 (p. 554): `δF = δE − TδS`. -/
noncomputable def freeEnergyVariation (R T N l : ℝ) (K ν δx : ℝ → ℝ) : ℝ :=
  energyVariation l K ν δx - T * entropyVariation R N l ν δx

/-- § 3 (p. 554): the equilibrium condition (1), `−Kν + (RT/N)∂ν/∂x = 0`, from `δF = 0` for every virtual displacement. In five parts; in the first two `ν`
has a derivative at every `x` between the planes, and the derivative is integrable.

1. For every continuously differentiable `δx`, zero at the planes or not, `δS = (R/N)(ν(l)δx(l) − ν(0)δx(0)) − (R/N)∫₀ˡ (∂ν/∂x) δx dx`.
2. For every virtual displacement the two printed forms agree: `δS = ∫₀ˡ R (ν/N) (∂δx/∂x) dx = −(R/N)∫₀ˡ (∂ν/∂x) δx dx`.
3. "Die gesuchte Gleichgewichtsbedingung ist also": if `δF = 0` for every smooth `δx` that vanishes near the planes (these are some of the virtual
  displacements), then at every `x` between the planes `ν` has a derivative and (1) holds, `−Kν + (RT/N)∂ν/∂x = 0`, "oder" `Kν − ∂p/∂x = 0`, with
  the osmotic pressure `p = (RT/N)ν`. That `ν` has a derivative is not a hypothesis.
4. If `ν` has a derivative and (1) holds at every `x` between the planes, `δF = 0` for every virtual displacement.
5. Unprinted: `δF = 0` for every continuously differentiable `δx`, without the condition at the planes, if and only if `ν = 0` for all `x` from
  `0` to `l`: there are no particles. -/
def EqForceBalance1905 : Prop :=
  ∀ (R T N l : ℝ) (K ν : ℝ → ℝ), 0 < R → 0 < T → 0 < N → 0 < l → ContinuousOn K (Icc 0 l) → ContinuousOn ν (Icc 0 l) →
    ((∀ x ∈ Ioo 0 l, DifferentiableAt ℝ ν x) → IntervalIntegrable (deriv ν) volume 0 l →
      (∀ δx : ℝ → ℝ, ContDiff ℝ 1 δx →
        entropyVariation R N l ν δx = R / N * (ν l * δx l - ν 0 * δx 0) - R / N * ∫ x in (0 : ℝ)..l, deriv ν x * δx x) ∧
      (∀ δx : ℝ → ℝ, VirtualDisplacement l δx →
        entropyVariation R N l ν δx = -(R / N) * ∫ x in (0 : ℝ)..l, deriv ν x * δx x)) ∧
    ((∀ δx : ℝ → ℝ, ContDiff ℝ ∞ δx → HasCompactSupport δx → tsupport δx ⊆ Ioo 0 l → freeEnergyVariation R T N l K ν δx = 0) →
      ∀ x ∈ Ioo 0 l, DifferentiableAt ℝ ν x ∧ -(K x * ν x) + R * T / N * deriv ν x = 0 ∧
        K x * ν x - deriv (fun y => osmoticPressure R T N (ν y)) x = 0) ∧
    ((∀ x ∈ Ioo 0 l, DifferentiableAt ℝ ν x ∧ -(K x * ν x) + R * T / N * deriv ν x = 0) →
      ∀ δx : ℝ → ℝ, VirtualDisplacement l δx → freeEnergyVariation R T N l K ν δx = 0) ∧
    ((∀ δx : ℝ → ℝ, ContDiff ℝ 1 δx → freeEnergyVariation R T N l K ν δx = 0) ↔ ∀ x ∈ Icc 0 l, ν x = 0)

/-- § 3 (pp. 554–555): "Aus den beiden für das dynamische Gleichgewicht gefundenen Bedingungen (1) und (2) kann man den Diffusionskoeffizienten
berechnen." Here from `δF = 0` for every virtual displacement in place of (1): if `K ≠ 0` at some `x` between the planes and `ν ≠ 0` at some `x` between
them, then (2), `νK/(6πkP) − D ∂ν/∂x = 0`, holds at every `x` between the planes if and only if `D = (RT/N) · 1/(6πkP)`. The print does not state the
two conditions. They take the place of `∂ν/∂x ≠ 0` at one point in `EqStokesEinstein1905`. If `K = 0` everywhere, `δF = 0` makes `ν` constant, and (2)
holds for every `D`. The converse, from `D` to (2), is unprinted. -/
def EqDiffusionForce1905 : Prop :=
  ∀ (R T N l k P D : ℝ) (K ν : ℝ → ℝ), 0 < R → 0 < T → 0 < N → 0 < l → 0 < k → 0 < P →
    ContinuousOn K (Icc 0 l) → ContinuousOn ν (Icc 0 l) → (∃ x ∈ Ioo 0 l, K x ≠ 0) → (∃ x ∈ Ioo 0 l, ν x ≠ 0) →
    (∀ δx : ℝ → ℝ, VirtualDisplacement l δx → freeEnergyVariation R T N l K ν δx = 0) →
    ((∀ x ∈ Ioo 0 l, ν x * stokesVelocity (K x) k P - D * deriv ν x = 0) ↔ D = stokesEinsteinD R T N k P)

/-- Unprinted. The energy of the substance under the force: `−∫₀ˣ K` for a particle at `x`, which is the work done against the force from `0` to `x`. -/
noncomputable def columnEnergy (l : ℝ) (K ν : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..l, -(∫ y in (0 : ℝ)..x, K y) * ν x

/-- Unprinted. The part `−(R/N)∫₀ˡ ν lg ν dx` of the entropy that depends on how the particles are distributed, with
`0 lg 0 = 0`. (For a negative number, which is not a density, Mathlib's logarithm is that of the absolute value.) -/
noncomputable def columnEntropy (R N l : ℝ) (ν : ℝ → ℝ) : ℝ := -(R / N) * ∫ x in (0 : ℝ)..l, ν x * Real.log (ν x)

/-- Unprinted. The free energy `F = E − TS` of the substance, without the parts that do not depend on the distribution. -/
noncomputable def columnFreeEnergy (R T N l : ℝ) (K ν : ℝ → ℝ) : ℝ := columnEnergy l K ν - T * columnEntropy R N l ν

/-- Unprinted. `μ` is the number of particles per unit volume when the substance at `x` has been moved to `x + ε δx(x)`: the layer `dx` becomes
`(1 + ε ∂δx/∂x) dx` and keeps its particles, `μ(x + ε δx(x)) (1 + ε ∂δx/∂x) = ν(x)`. (On p. 555 `μ` is the mass of a particle.) -/
def Displaced (l ε : ℝ) (ν δx μ : ℝ → ℝ) : Prop := ∀ x ∈ Icc 0 l, μ (x + ε * δx x) * (1 + ε * deriv δx x) = ν x

/-- Unprinted; the print gives `δE` and `δS` with the words "Man hat dann" (p. 554). For every virtual displacement `δx` there are such densities `μ ε` of the
displaced substance for all small `ε`, and for all such `μ`:

* between any two displaced planes there are as many particles as before, for all small `ε`;
* `S(ε) − S(0) = (R/N)∫₀ˡ ν lg(1 + ε ∂δx/∂x) dx` for all small `ε`. The term `−(RT/N) n lg V*` of `F` in § 2 (p. 553), applied to each
  layer with `ν dx` for `n` and with `V*` changed in the ratio `1 + ε ∂δx/∂x`, gives the part `−T(S(ε) − S(0))` of the change of `F`;
* at `ε = 0` the derivatives of `E`, `S` and `F` with respect to `ε` are the printed `δE`, the first printed form of `δS`,
  and `δE − TδS`. -/
def EqDisplacedColumn1905 : Prop :=
  ∀ (R T N l : ℝ) (K ν δx : ℝ → ℝ), 0 < R → 0 < T → 0 < N → 0 < l → ContinuousOn K (Icc 0 l) → ContinuousOn ν (Icc 0 l) →
    VirtualDisplacement l δx →
    (∃ μ : ℝ → ℝ → ℝ, ∀ᶠ ε in 𝓝 0, Displaced l ε ν δx (μ ε)) ∧
    ∀ μ : ℝ → ℝ → ℝ, (∀ᶠ ε in 𝓝 0, Displaced l ε ν δx (μ ε)) →
      (∀ᶠ ε in 𝓝 0, ∀ a ∈ Icc 0 l, ∀ b ∈ Icc 0 l, ∫ y in (a + ε * δx a)..(b + ε * δx b), μ ε y = ∫ x in a..b, ν x) ∧
      (∀ᶠ ε in 𝓝 0, columnEntropy R N l (μ ε) - columnEntropy R N l ν =
        R / N * ∫ x in (0 : ℝ)..l, ν x * Real.log (1 + ε * deriv δx x)) ∧
      HasDerivAt (fun ε => columnEnergy l K (μ ε)) (energyVariation l K ν δx) 0 ∧
      HasDerivAt (fun ε => columnEntropy R N l (μ ε)) (entropyVariation R N l ν δx) 0 ∧
      HasDerivAt (fun ε => columnFreeEnergy R T N l K (μ ε)) (freeEnergyVariation R T N l K ν δx) 0

/-- Unprinted. For a continuous `ν ≥ 0` the following are equivalent:

* `δF = 0` for every virtual displacement;
* `ν(x) = ν(0) exp((N/(RT))∫₀ˣ K)` for all `x` from `0` to `l`, the solution of (1);
* the free energy of `ν` is the least among all continuous `μ ≥ 0` with the same number of particles, `∫₀ˡ μ dx = ∫₀ˡ ν dx`.

If they hold, `ν` is the only one of these `μ` with the least free energy. -/
def EqColumnMinimum1905 : Prop :=
  ∀ (R T N l : ℝ) (K ν : ℝ → ℝ), 0 < R → 0 < T → 0 < N → 0 < l → ContinuousOn K (Icc 0 l) → ContinuousOn ν (Icc 0 l) →
    (∀ x ∈ Icc 0 l, 0 ≤ ν x) →
    ((∀ δx : ℝ → ℝ, VirtualDisplacement l δx → freeEnergyVariation R T N l K ν δx = 0) ↔
      ∀ x ∈ Icc 0 l, ν x = ν 0 * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y)) ∧
    ((∀ δx : ℝ → ℝ, VirtualDisplacement l δx → freeEnergyVariation R T N l K ν δx = 0) ↔
      ∀ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 l) → (∀ x ∈ Icc 0 l, 0 ≤ μ x) → (∫ x in (0 : ℝ)..l, μ x) = (∫ x in (0 : ℝ)..l, ν x) →
        columnFreeEnergy R T N l K ν ≤ columnFreeEnergy R T N l K μ) ∧
    ((∀ δx : ℝ → ℝ, VirtualDisplacement l δx → freeEnergyVariation R T N l K ν δx = 0) →
      ∀ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 l) → (∀ x ∈ Icc 0 l, 0 ≤ μ x) → (∫ x in (0 : ℝ)..l, μ x) = (∫ x in (0 : ℝ)..l, ν x) →
        columnFreeEnergy R T N l K μ = columnFreeEnergy R T N l K ν → ∀ x ∈ Icc 0 l, μ x = ν x)

end Einstein1905.Brownsche
